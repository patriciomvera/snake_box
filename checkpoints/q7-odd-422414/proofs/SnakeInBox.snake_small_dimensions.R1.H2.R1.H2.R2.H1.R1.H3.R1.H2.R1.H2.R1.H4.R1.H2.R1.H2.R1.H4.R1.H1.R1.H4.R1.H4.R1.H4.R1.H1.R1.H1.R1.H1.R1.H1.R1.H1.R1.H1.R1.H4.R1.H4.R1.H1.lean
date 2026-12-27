import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2570486 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138554169589866) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 133602945163411) (lf 122610379350219) (lf 3162419)) (node (lf 936845489248256140) (lf 16980091037) (lf 128108608643239) (lf 3342697)) (node (lf 50031738707979) (lf 981896882577490058) (lf 16040911023) (lf 102264782405656)) (node (lf 1400875) (lf 5973385299) (lf 136904835801273) (lf 138550679928886))) (node (node (lf 11208351879) (lf 1396146674501828646) (lf 53332555816989) (lf 3350935)) (node (lf 14161240211) (lf 696393) (lf 108807456308923179341512744) (lf 3539313)) (node (lf 990895282651873428) (lf 8707854109071898132620) (lf 1085498367919587536) (lf 10469531676)) (node (lf 1450155) (lf 1540279456911474758) (lf 139104597278908) (lf 14631329882))) (node (node (lf 2885902347) (lf 16711622839) (lf 995415378645057692) (lf 3457359)) (node (lf 5838659591) (lf 98531217821732469624815622) (lf 131407546245347) (lf 3219847)) (node (lf 6509764625) (lf 62128917192781) (lf 134156727763122) (lf 14630469667)) (node (lf 1360113478899384334) (lf 1777753) (lf 3350935) (lf 131955757547606))) (node (node (lf 1171471) (lf 102816283967642) (lf 128658297348290) (lf 3539291)) (node (lf 972861642219094152) (lf 15638077641) (lf 13429788193594314358860) (lf 102264245534736)) (node (lf 88858040197222780681601030) (lf 63227757748243) (lf 139104933028053) (lf 131953073193006)) (node (lf 11879702673) (lf 136903762043033) (lf 3326245) (lf 16241279072)))) (node (node (node (node (lf 1204363) (lf 136355683172466) (lf 1204363) (lf 1204363)) (lf 133053122240658) (lf 122610245066907) (lf 3473719)) (node (lf 1812127763) (lf 1540280) (lf 1071984270166999238) (lf 3506539)) (node (lf 102814874558603) (lf 5436448843) (lf 62129722695761) (lf 10201333784)) (node (lf 58827831861259) (lf 7852499029) (lf 136904768684216) (lf 119859250413626))) (node (node (lf 13356032135) (lf 101717107957911) (lf 53332555767837) (lf 3227973)) (node (lf 116558434312338) (lf 1679555) (lf 136904835915977) (lf 3539315)) (node (lf 221207) (lf 183623811153990) (lf 1085497268139327664) (lf 10469769244)) (node (lf 1548465) (lf 122610110882003) (lf 1949918) (lf 15704342595))) (node (node (lf 10403045515) (lf 1531963) (lf 14967070935) (lf 3293523)) (node (lf 118209782161559) (lf 963880284776317062) (lf 1071986469458690250) (lf 3473789)) (node (lf 417827) (lf 132505178546321) (lf 68727597867123) (lf 16107044899)) (node (lf 1071953480082866342) (lf 53332287348761) (lf 3547567) (lf 14630518874))) (node (node (lf 3154239499) (lf 68723570810909) (lf 860261) (lf 3514795)) (node (lf 972878684850651272) (lf 8560262142083443769480) (lf 139104127639757) (lf 119856431841296)) (node (lf 100067236438150) (lf 102158438020455122562727954) (lf 138555110105300) (lf 102266795671606)) (node (lf 1974449) (lf 977398781112287384) (lf 3244331) (lf 15704342629)))) (node (node (node (lf 1006706695) (lf 7852171315) (lf 999920078253867162) (lf 3359035)) (node (lf 5570256915) (lf 581699) (lf 1908841) (lf 3342701)) (node (lf 837755303000948874) (lf 7315628109) (lf 13577380161132188991536) (lf 131951596797976)) (node (lf 11745452171) (lf 14832836821) (lf 14020102025498824900668) (lf 128655343566906))) (node (node (lf 110511187370119) (lf 101167352037526) (lf 139103053766869) (lf 3211591)) (node (lf 47830433718291) (lf 1745101) (lf 136355080093896) (lf 3342709)) (node (lf 157231907782670) (lf 1712209) (lf 1666395641519816754) (lf 131951865233436)) (node (lf 1941693) (lf 122609976631447) (lf 8658034801) (lf 16643981379))) (node (node (lf 13624500363) (lf 32439015923739) (lf 6510288977) (lf 3424599)) (node (lf 963870386017198226) (lf 7047028807) (lf 1062978719843958954) (lf 3441023)) (node (lf 1368103) (lf 131955422724240) (lf 68727597867093) (lf 11677491246)) (node (lf 1450033) (lf 66526426865689) (lf 3408159) (lf 131956025983066))) (node (node (lf 385039) (lf 12685107357) (lf 57731273482311) (lf 3359079)) (node (lf 32437539397651) (lf 7181393995) (lf 16980517101) (lf 131951059927056)) (node (lf 3288670247) (lf 133605361361107) (lf 66528305946681) (lf 119858981978166)) (node (lf 32439284441139) (lf 51133398278171) (lf 3408175) (lf 128658296356966)))) (node (node (node (lf 4764917767) (lf 1499191) (lf 1810525) (lf 3522875)) (node (lf 10403111059) (lf 1630403) (lf 66527500755017) (lf 3441009)) (node (lf 121506572230805) (lf 13758980237) (lf 132507192074417) (lf 10469269532)) (node (lf 15771984011) (lf 16443416725) (lf 139104664395965) (lf 138550948364346))) (node (node (lf 1138699) (lf 66524279136297) (lf 139103053766813) (lf 3244363)) (node (lf 47832447000599) (lf 6912811079) (lf 1630362445917470794) (lf 3424633)) (node (lf 204817) (lf 7583965257) (lf 134706483716275) (lf 11677319203)) (node (lf 26941189349415) (lf 999917878962176150) (lf 3187075) (lf 14362083414))) (node (node (lf 13758472331) (lf 1414162721943142426) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 5972893719) (lf 14564270279) (lf 62129722712141) (lf 83572547584016)) (node (lf 30239724199943) (lf 47834460741651) (lf 112434676557187076642734132) (lf 11677728814)) (node (lf 1369155862660448272) (lf 136903762043093) (lf 3277089) (lf 827488))) (node (node (lf 5435957263) (lf 139100906021021) (lf 1612345848116297766) (lf 3539303)) (node (lf 6107127827) (lf 129207314784459) (lf 16175194343) (lf 85772107743256)) (node (lf 3825606697) (lf 8043744303020015894674) (lf 13872528070709319761976) (lf 128655075131446)) (node (lf 63225610002451) (lf 1558296054712647706) (lf 3522863) (lf 138553901154406))))) (node (node (node (node (node (lf 1138823) (lf 133057014022256) (lf 1138823) (lf 1138823)) (lf 133603213598867) (lf 122610379350171) (lf 3359031)) (node (lf 936845489248256136) (lf 12685090993) (lf 128108608413863) (lf 3359083)) (node (lf 85232590957988797898440714) (lf 1053954476615417994) (lf 1080995317913796782) (lf 10201096216)) (node (lf 32438747488267) (lf 6241820755) (lf 136905574121688) (lf 12482797626))) (node (node (lf 13355835527) (lf 1396146674501828630) (lf 68725718605909) (lf 3547567)) (node (lf 14161436819) (lf 696397) (lf 108807751488355205353373736) (lf 3391859)) (node (lf 990895282651873420) (lf 5436432455) (lf 1085498367919587504) (lf 13087506460)) (node (lf 1548459) (lf 1540279456911474710) (lf 139104060407996) (lf 786499))) (node (node (lf 5033385995) (lf 136901614297241) (lf 1135028616763703452) (lf 3490127)) (node (lf 5838921751) (lf 127008023060679) (lf 131407546245323) (lf 3375485)) (node (lf 1297089471120080912) (lf 62128917192777) (lf 1099011914909499570) (lf 786467)) (node (lf 1360112928808026126) (lf 53332287348821) (lf 3449251) (lf 133055269191766))) (node (node (lf 3154255887) (lf 1548349) (lf 133056343859394) (lf 3318163)) (node (lf 972878684850667668) (lf 15638143177) (lf 139104396091627) (lf 9664225296)) (node (lf 127005875364007) (lf 63228026183699) (lf 138555110105330) (lf 133052584837166)) (node (lf 16174686383) (lf 136903762026649) (lf 3211559) (lf 16643981408)))) (node (node (node (node (lf 1597579) (lf 138554706460786) (lf 1597579) (lf 1597579)) (lf 133053390676114) (lf 122610245001371) (lf 3506487)) (node (lf 3422740499) (lf 1540272) (lf 1071984270166999206) (lf 3539307)) (node (lf 120407060603019) (lf 6241755211) (lf 62129722695729) (lf 10201374744)) (node (lf 10994520702000933650442) (lf 14564368595) (lf 2072701) (lf 12483035194))) (node (node (lf 7305658333200028598407) (lf 101717107859607) (lf 68725987057741) (lf 3260741)) (node (lf 116558702747794) (lf 1745091) (lf 136905372803273) (lf 3178869)) (node (lf 221199) (lf 183623811153934) (lf 1990771) (lf 10469810204)) (node (lf 1450125) (lf 119311441748119) (lf 8658067577) (lf 15705071722))) (node (node (lf 13624270987) (lf 33539064487979) (lf 14967062742) (lf 3342675)) (node (lf 118209782145171) (lf 1035937878814244998) (lf 1071986469458690218) (lf 3359103)) (node (lf 811043) (lf 131955422757064) (lf 66528306159701) (lf 16643981347)) (node (lf 1071953480082866318) (lf 66526426882121) (lf 3383707) (lf 14630559834))) (node (node (lf 3154239495) (lf 1423171021246464028) (lf 893029) (lf 3162467)) (node (lf 1269787) (lf 1663051) (lf 16980484331) (lf 9664462864)) (node (lf 126456052433063) (lf 120410953392339) (lf 2039929) (lf 12214362166)) (node (lf 16174686353) (lf 1117012018828214424) (lf 3309867) (lf 16107044965)))) (node (node (node (lf 1543626759) (lf 4094107701) (lf 999920078253801626) (lf 3391803)) (node (lf 5570453523) (lf 614467) (lf 66528037642343) (lf 3285391)) (node (lf 981870491076804746) (lf 14027432139) (lf 13577380161132188794928) (lf 133051108442136)) (node (lf 15772016811) (lf 16443449557) (lf 14020102025498824769596) (lf 131953878499386))) (node (node (lf 110511187435657) (lf 100617260679318) (lf 121510733455517) (lf 3342663)) (node (lf 3691192343) (lf 116561924391106) (lf 136355549880520) (lf 3252619)) (node (lf 237593) (lf 6510223437) (lf 1666395641519685682) (lf 133051376877596)) (node (lf 1941645) (lf 122609976533143) (lf 8658034785) (lf 16644595832))) (node (node (lf 7453250302387237781643) (lf 1414163272303001642) (lf 12987084341976316444752) (lf 3473751)) (node (lf 963870385950048390) (lf 7047094345) (lf 1071985919098699946) (lf 3473791)) (node (lf 30239724216359) (lf 1728595) (lf 68727597867061) (lf 13087653934)) (node (lf 62125695688745) (lf 66526963769417) (lf 3440927) (lf 133055537627226))) (node (node (lf 96216999387275) (lf 16980091067) (lf 57731273482279) (lf 3424615)) (node (lf 32437539397643) (lf 6107521035) (lf 16175177933) (lf 133050571571216)) (node (lf 3825541159) (lf 133605361377491) (lf 13872528070710125199448) (lf 12214599734)) (node (lf 63225610018867) (lf 51133398212635) (lf 3440943) (lf 131956831289446)))) (node (node (node (lf 9597689991) (lf 31339772796967) (lf 53332555817045) (lf 3244349)) (node (lf 12013723795) (lf 1663171) (lf 66527500754985) (lf 3457393)) (node (lf 121506572181645) (lf 14832771277) (lf 132507057856721) (lf 95667980976156)) (node (lf 102816082649227) (lf 1761367) (lf 139104127525053) (lf 14362001475))) (node (node (lf 1812062219) (lf 66524279136281) (lf 139103053717661) (lf 3342667)) (node (lf 3691175955) (lf 6912925767) (lf 1630362445917470762) (lf 3449251)) (node (lf 794649) (lf 7584096337) (lf 134706483585203) (lf 12214255651)) (node (lf 25841409253391) (lf 972895731106496662) (lf 3227907) (lf 14362124374))) (node (node (lf 10537279629) (lf 103366643826858) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 101715094462613) (lf 15638012103) (lf 68726792478797) (lf 85771570872336)) (node (lf 56628540203047) (lf 63228026200147) (lf 139104933028083) (lf 11677769774)) (node (lf 1450159) (lf 119311441764505) (lf 3178789) (lf 15435874400))) (node (node (lf 792713258540826760) (lf 1548445) (lf 1612345848116068390) (lf 3178857)) (node (lf 3959644171) (lf 120410282221707) (lf 16175194287) (lf 10200834072)) (node (lf 7046832169) (lf 8929188018558074372242) (lf 136905641238745) (lf 131953610063926)) (node (lf 63225878437907) (lf 1558296054712582170) (lf 3178801) (lf 131957099724906))))) (node (node (node (node (node (lf 1204359) (lf 136355548954736) (lf 1204359) (lf 1204359)) (lf 102266796662930) (lf 121510733439179) (lf 3408183)) (node (lf 936845489248239752) (lf 12617973936) (lf 131407143526567) (lf 3391851)) (node (lf 102814874558611) (lf 1053962173196812426) (lf 1974385) (lf 117657945423896)) (node (lf 58827831894059) (lf 7852433491) (lf 136905574121656) (lf 13087752250))) (node (node (lf 11208417415) (lf 1396146674501730326) (lf 68725718605853) (lf 3178821)) (node (lf 86321931657363) (lf 11953940565911115726914) (lf 136905372803303) (lf 3424627)) (node (lf 8117414155484147122316) (lf 5436432399) (lf 1085498367919390896) (lf 117658213859356)) (node (lf 1400973) (lf 1540279456911376406) (lf 3129472) (lf 1597536))) (node (node (lf 10403029131) (lf 16711622809) (lf 1135028616763637916) (lf 3162451)) (node (lf 118207768879251) (lf 118210990497927) (lf 130307900334283) (lf 3391869)) (node (lf 319523) (lf 62128917192721) (lf 133605831098546) (lf 15435874339)) (node (lf 97318524477583) (lf 66526426882133) (lf 3482023) (lf 136353804124246))) (node (node (lf 139279) (lf 68723570860085) (lf 133056612294850) (lf 3375457)) (node (lf 7969822186296669536392) (lf 14564270217) (lf 132507057873101) (lf 13087408144)) (node (lf 127005338427527) (lf 102157552558725185994768402) (lf 136355885498580) (lf 136351119769646)) (node (lf 132503030849681) (lf 136903761928345) (lf 3260711) (lf 16912449632)))) (node (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (lf 3825639475) (lf 120410684874907) (lf 3522871)) (node (lf 5570224147) (lf 1507504) (lf 1071984270166769830) (lf 3178861)) (node (lf 120409073885339) (lf 7315497035) (lf 70926084186193) (lf 126454038577176)) (node (lf 10994736874783047434250) (lf 14832804051) (lf 68727329366109) (lf 12483076154))) (node (node (lf 9740205143287027277830) (lf 101167352135846) (lf 68725987057693) (lf 3293509)) (node (lf 1237015) (lf 1679561) (lf 136355549880550) (lf 3277173)) (node (lf 188431) (lf 183623811121166) (lf 64329148555347) (lf 126454307012636)) (node (lf 1941681) (lf 122610110881991) (lf 8658067569) (lf 16107044931))) (node (node (lf 11476885643) (lf 33539064487963) (lf 6510321753) (lf 3359063)) (node (lf 118209782145159) (lf 1646665) (lf 8781713157805590528170) (lf 3383707)) (node (lf 434217) (lf 114912656949392) (lf 66528306159669) (lf 100067235512366)) (node (lf 1071953480082833550) (lf 66526426882073) (lf 3211529) (lf 126458467762266))) (node (node (lf 122887) (lf 1423205656064065564) (lf 958565) (lf 3309923)) (node (lf 3959660571) (lf 6107537483) (lf 15906726093) (lf 126453501706256)) (node (lf 126455515504774) (lf 133605092925651) (lf 66528306077785) (lf 13087719478)) (node (lf 16174686353) (lf 1794139) (lf 3326251) (lf 16643981413)))) (node (node (node (lf 4764852231) (lf 7852204085) (lf 990912328639266970) (lf 3473723)) (node (lf 10403094675) (lf 680003) (lf 62129454243913) (lf 3375473)) (node (lf 981886983751221386) (lf 14832738507) (lf 13577380161131920359472) (lf 136349643374616)) (node (lf 12550758539) (lf 16443482325) (lf 14020102025498287898684) (lf 133053390143546))) (node (node (lf 109960827576454) (lf 1515577) (lf 139103053766861) (lf 3424585)) (node (lf 5838675991) (lf 1630279) (lf 1925227) (lf 3375481)) (node (lf 237585) (lf 7583965261) (lf 1666395090623021106) (lf 136349911810076)) (node (lf 1062952877965000844) (lf 999917878962176198) (lf 8657969249) (lf 16913031292))) (node (node (lf 86321394720907) (lf 1414163272303001626) (lf 1859683) (lf 3490135)) (node (lf 1253401) (lf 99135754527527676485877768) (lf 1941613) (lf 3506559)) (node (lf 56628003282983) (lf 50033618231379) (lf 112434528969722038816768052) (lf 117659421818926)) (node (lf 62125695688721) (lf 66526963769369) (lf 3490079) (lf 136354072559706))) (node (node (lf 79174434898054) (lf 12685107357) (lf 57731273252903) (lf 3457383)) (node (lf 50031738724379) (lf 7181262859) (lf 16980484301) (lf 136349106503696)) (node (lf 2751782921) (lf 120410953375891) (lf 13872528070710125199416) (lf 12214640694)) (node (lf 32439284424723) (lf 50033349713947) (lf 3457327) (lf 133056342933606)))) (node (node (node (lf 11208302727) (lf 31339772698647) (lf 53332555817037) (lf 3277117)) (node (lf 14161207443) (lf 1728707) (lf 66528037642313) (lf 3482023)) (node (lf 846763051944411276) (lf 15906611405) (lf 132507057856689) (lf 100066027552796)) (node (lf 129205167055019) (lf 48934106587207) (lf 139104597410012) (lf 14362894422))) (node (node (lf 2885804043) (lf 11511308765289616048152) (lf 139103053652125) (lf 3359055)) (node (lf 5838659603) (lf 5839052807) (lf 1630362445917274154) (lf 3506553)) (node (lf 794641) (lf 6510223377) (lf 134156727894226) (lf 12482723875)) (node (lf 1360113478899417126) (lf 999917878962077846) (lf 3293443) (lf 126458199326806))) (node (node (lf 13758505101) (lf 103366643826842) (lf 106994141370980030466244642) (lf 3473755)) (node (lf 101715094462601) (lf 13490512009) (lf 68727060930637) (lf 95667175669776)) (node (lf 56628003266567) (lf 63228026216531) (lf 136905641320661) (lf 126455514972206)) (node (lf 11879702673) (lf 136903762043081) (lf 3260709) (lf 15704342624))) (node (node (lf 936828446616682632) (lf 2072765) (lf 1612345298024710182) (lf 3211625)) (node (lf 6107389979) (lf 129206375243915) (lf 16040943847) (lf 95667712540696)) (node (lf 7046897705) (lf 8929206032956583854226) (lf 136905641238713) (lf 133053121708086)) (node (lf 92487031301390908245950482) (lf 1558295504352788506) (lf 3309873) (lf 133056611369066))))) (node (node (node (node (node (lf 1597575) (lf 138554572243056) (lf 1597575) (lf 1597575)) (lf 133053390700723) (lf 122610245066955) (lf 3424567)) (node (lf 1204243) (lf 12617973936) (lf 127008828350631) (lf 3457387)) (node (lf 120407060603027) (lf 1679437) (lf 70926084186217) (lf 119856968712216)) (node (lf 58827026554891) (lf 7852466261) (lf 136905573990584) (lf 117660227125306))) (node (node (lf 13355901063) (lf 1396146124410372118) (lf 68725987057749) (lf 3195205)) (node (lf 117108525703317) (lf 1646787) (lf 132506789404873) (lf 3506547)) (node (lf 990895282651824268) (lf 5033746447) (lf 1085498367650955440) (lf 119857237147676)) (node (lf 1941675) (lf 1540278906820018198) (lf 1958111) (lf 15435874371))) (node (node (lf 13624254603) (lf 136351858475160) (lf 1135028616360984732) (lf 3277139)) (node (lf 118207768879239) (lf 127008023044231) (lf 131407411962059) (lf 3416479)) (node (lf 352291) (lf 132505178579089) (lf 2007157) (lf 15704342563)) (node (lf 792729753094504590) (lf 66526963769431) (lf 3514795) (lf 138552827412566))) (node (node (lf 3154255887) (lf 68723570860061) (lf 827491) (lf 3490145)) (node (lf 972878684850667656) (lf 15638012041) (lf 16175177963) (lf 117657408552976)) (node (lf 127005875298439) (lf 102158438002440724053245970) (lf 138554908754132) (lf 138550143057966)) (node (lf 1450129) (lf 1117012018962530504) (lf 3424553) (lf 15435874405)))) (node (node (node (lf 106662426919046) (lf 4094074931) (lf 999920078253867210) (lf 3277113)) (node (lf 3422773267) (lf 12617973936) (lf 1071983720075411622) (lf 3244397)) (node (lf 120409073868939) (lf 6241787981) (lf 13577380161132188991568) (lf 128653061865496)) (node (lf 12550791339) (lf 16443416787) (lf 14020102025498824900700) (lf 126456320278586))) (node (node (lf 84122371432583) (lf 101167352135830) (lf 68725718491165) (lf 3342661)) (node (lf 30238247673875) (lf 1745097) (lf 131957033582792) (lf 3309941)) (node (lf 1812127759) (lf 183623408467982) (lf 1666395641519816786) (lf 128653330300956)) (node (lf 1548429) (lf 122609976631495) (lf 8658067553) (lf 16107724912))) (node (node (lf 13624369291) (lf 33539064422427) (lf 6510321745) (lf 3408215)) (node (lf 819738705199775878) (lf 5973286983) (lf 1071986469458493610) (lf 3408255)) (node (lf 1315106070263562274) (lf 131955422757008) (lf 68727329415221) (lf 102266258800686)) (node (lf 1071952929991475342) (lf 66526963769429) (lf 3244315) (lf 128657491050586))) (node (node (lf 3154239495) (lf 1548475) (lf 1892455) (lf 3342691)) (node (lf 6107144219) (lf 7181279307) (lf 139104396091597) (lf 128652524994576)) (node (lf 126456052375686) (lf 118211795902611) (lf 66528306077753) (lf 117659958689846)) (node (lf 1466419) (lf 51133398278219) (lf 3359023) (lf 16912449637)))) (node (node (node (lf 2617434119) (lf 7852236853) (lf 999919527894007962) (lf 3506491)) (node (lf 12013707411) (lf 811075) (lf 62129454243881) (lf 3408241)) (node (lf 1286173) (lf 15906480331) (lf 132507192107241) (lf 138548666662936)) (node (lf 15772115115) (lf 14832803989) (lf 139104664527069) (lf 136351925076026))) (node (node (lf 109961364447366) (lf 66524279136309) (lf 121510733389981) (lf 3162443)) (node (lf 47830433718279) (lf 5839069255) (lf 59930564976683) (lf 3408249)) (node (lf 794653) (lf 6510223433) (lf 134706483716307) (lf 138548935098396)) (node (lf 1433647) (lf 8191327264458147414166) (lf 3162371) (lf 119861129461846))) (node (node (lf 10537246859) (lf 1414163272302936090) (lf 63229100089443) (lf 3539287)) (node (lf 3825410071) (lf 14027399367) (lf 68727060930667) (lf 3539327)) (node (lf 56628540153895) (lf 63227757764691) (lf 112434676543674628493180980) (lf 119858445107246)) (node (lf 1369121227842846736) (lf 66526426767385) (lf 3522847) (lf 138553095848026))) (node (node (lf 95667109314694) (lf 16980091067) (lf 1612345848116297798) (lf 3506535)) (node (lf 3959644179) (lf 99740291233316286277107722) (lf 16175194347) (lf 138548129792016)) (node (lf 7046766631) (lf 133605092909203) (lf 13872528070710125068344) (lf 126456051843126)) (node (lf 63225878470707) (lf 1558296054712647754) (lf 3506479) (lf 136354877866086)))) (node (node (node (lf 13355786375) (lf 30239992635415) (lf 68725987057755) (lf 3309885)) (node (lf 12013756563) (lf 1859779) (lf 66528037642281) (lf 3506545)) (node (lf 990878240020267148) (lf 14832738445) (lf 132506789224625) (lf 102265050841116)) (node (lf 129205167022219) (lf 47834326425623) (lf 139104597409980) (lf 14630469699))) (node (node (lf 5033287691) (lf 12416639129) (lf 1135028616763703500) (lf 3440975)) (node (lf 3691175943) (lf 6912794631) (lf 1630361895557480490) (lf 3187075)) (node (lf 6509797401) (lf 7583965201) (lf 134156727894194) (lf 14362001443)) (node (lf 1360113478899417102) (lf 999917328870719638) (lf 3326211) (lf 128657222615126))) (node (node (lf 13758603405) (lf 103366643761306) (lf 133606435250403) (lf 3490139)) (node (lf 119309428007061) (lf 14564335817) (lf 13429788191944845590604) (lf 100065222246416)) (node (lf 56628540137479) (lf 50033618214931) (lf 139104664576213) (lf 128654538260526)) (node (lf 16174686383) (lf 119311441666201) (lf 3309861) (lf 16107044960))) (node (node (lf 7674638247921714299016) (lf 16980091037) (lf 128108608643271) (lf 3309929)) (node (lf 50031738707987) (lf 129207314768011) (lf 16040943791) (lf 100065759117336)) (node (lf 89464347826477860678582280) (lf 1744981) (lf 136905641107641) (lf 136351656640566)) (node (lf 133603213631667) (lf 122610379350227) (lf 3326257) (lf 136355146301546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203e37581d50eb1 0x11da408c33b0651 0x11e2409c291052e 0xaca40ac1450296) (w 0x1b34338481785be 0x17ce35d85f29033 0x124c3f1481b8ce6 0xf54386481d8fb6)) (q (w 0x1f7c1ea8710903f 0x207c3ed4821900a 0x1aec35c481f8fee 0x1ae435d86989047) (w 0x1ae607e878a8d33 0xaca412c45f0911 0x1b342f7482787be 0x20a624985728bdf))) (q (q (w 0x20ae3e680fd0f1d 0x172e2e586cb0b49 0x1b2a416c6cd0d69 0x1694332882f8d9a) (w 0x11dc40c86b49063 0x184240cc4931052 0x171433a46118d9a 0x1ad241ac47d1067)) (q (w 0x20de2d2882f905e 0x1a52301c82d0c05 0xc8415948398d9a 0x175e2e485d69077) (w 0x137c31486b30d1d 0x56c0de483d854a 0x17be2f78694907f 0x1cc2420c1ff04b5)))) (q (q (q (w 0x1692421c7d10842 0x17542e388458daa 0x16942e486d6908f 0xa6c14f84c89093) (w 0x213606383bc9097 0x3a427c185037d 0x1afc30048518406 0x7f60a781fd0bb6)) (q (w 0x16ac2a982650b21 0x74c24f85108c03 0xb5c16f83bc90a7 0x215e41c867090ab) (w 0x124c2bc86990a21 0x148242cc5ab09ae 0xf842c4485b89c6 0x217e2ad854090bb))) (q (q (w 0x218613f82710f31 0x1902431c6690ccd 0xcb436988658d3a 0x94411348678b4a) (w 0x190e334864290d3 0x170c30345f78bee 0x41c085800e8b87 0x21b6366865890d7)) (q (w 0x184a30bc5c70c2d 0x17462e8886f8d8e 0x3a30bc6170cbd 0x21b436147a18f42) (w 0x21ce3da800e90e3 0x3a43ac7a5001d 0x6a414648778f0a 0x8fc43dc28910f3))))) (q (q (q (q (w 0xa942e0862e90fb 0x1b442d2487f8bc2 0x2126424860c9103 0x168c441c1ad0515) (w 0xf6c413488584fa 0x221e2e285f4904f 0x2226005800d0221 0x222e14d829d081d)) (q (w 0x182a446c1ef04a9 0x1aec328488f8b8e 0x224e366864c9123 0x1a822e9c5c30ba5) (w 0x3a350c5150b92 0x1a74369476d8eda 0x7042fac5a50bea 0x225e2e485f8912b))) (q (q (w 0xa2a44cc1910395 0x227613e889b83b6 0x199244fc4350565 0x1b1c36248a19126) (w 0x171e2e385d49147 0xa922eac26f0ed1 0x9f414548a58c4a 0x53c2e085e0914f)) (q (w 0x178602481ce8b83 0x96a454c55b0b0d 0x22ae13782870342 0x22b612e804d04b5) (w 0x22be14c829d077d 0xe92458c19d099d 0x21bc30248b39122 0x22de2ad853e916b)))) (q (q (q (w 0x18f245cc45f0995 0x22f633288bb8d9a 0x201a45fc6c70cb5 0x1f8a460c7f9094a) (w 0x1f8a461c5af0b56 0x1dfa462c5b10b6a 0x1d62463c7730b66 0x181a464c7e5113a)) (q (w 0x7a414545f38be6 0x18fa465c27d0c0f 0x178412f463f8d76 0x3a2f0c5a70336) (w 0x46405548cd8ea6 0x1fda04ac095072e 0xee208cc7db0b66 0x12c21b7c3db06de))) (q (q (w 0x233e292852305c2 0x23463c780ed0e59 0x201236ac6690da9 0x231646287df0b66) (w 0x1d922e2c5c50d35 0x1f22469c755078e 0x235639487e5084a 0x235e0d181b1099d)) (q (w 0x95a341c6cd0d05 0x1a9246cc267030a 0x135429146a58d76 0x23761b583b691b7) (w 0x237e3b8815b0f99 0x16da2f9c5f30385 0x42ed88e18d7e 0x23960c388e3829e)))))) (q (q (q (q (q (w 0x15da473c4910ae9 0x1b1c35148e987aa 0x23b60c281c291d7 0x16de2dc85b70001) (w 0x16422dcc8a30d2d 0x152429946978a8e 0x23c636385f091df 0x6143b248f38c26)) (q (w 0x172430c48f58f2e 0x186611d88e88b93 0x163a308c6110d85 0x13c26948e9885a) (w 0x138c26548f7809a 0x20e641c863c91f3 0x168247dc5470b39 0x22d411048fd84c6))) (q (q (w 0x23fe271859c916b 0x227a480c1f70a69 0x3141db489f8862 0xba2481c00d104e) (w 0x1afc2ed49058922 0x1a8a483c14f0c8a 0x124c3fd46a391e2 0x242634e868691e3)) (q (w 0x6a40e5490b8c2a 0x7dc12a490d8346 0x24460c284bc921f 0x242e25e890b04ad) (w 0x1814342c6c70d09 0x24561c7837a9227 0x94a48bc4d50b45 0x17bc0df49198b92)))) (q (q (q (w 0x24760ad82209237 0x168a48fc4d50a41 0xa7420b4921872a 0x1afc32249238536) (w 0x18da492c6250c8b 0x74428946378d7e 0x24a626b8594924f 0x144a495c373082d)) (q (w 0x1aec339492d89ae 0x24c61c882b2925f 0x1482416c82d0c79 0x1b1c32749338962) (w 0x24de1e68576926b 0x220a49cc4af0b05 0x1a842fc493b8362 0x1a860e8828c8bf3))) (q (q (w 0xa9400088e10c49 0x140427f846091c3 0x7c40fa88e2927b 0x25062cc8568927f) (w 0x15e02b827b0239 0x8ca4a1c2470511 0x12442c2494583fe 0x2526137825e928f)) (q (w 0x167243fc87f029d 0x172412a494b8726 0x110c1588444929b 0x1116334869e8887) (w 0x14f2426c8271099 0xdc4208894f872a 0x254e2d0876692a3 0x104245cc4fd1171))))) (q (q (q (q (w 0x15124aac417062a 0x20bc2bb495783fe 0x25662a4882f8b4a 0xfdc4adc8bf0d9d) (w 0x16bc20f895d8b4a 0xbb417988e092bf 0x258e22f853c92c3 0x1044207804f0605)) (q (w 0x259e0d8859c92cb 0x14f424885470ae5 0x22f422949698912 0x12e245ec33b0656) (w 0xd54470496b89ae 0x1b4c2d2496d86be 0x19d44b8c69d12df 0xbc407783fa8ceb))) (q (q (w 0x1a1c34e865c92e7 0xbc425f83f70d0f 0x5940c8800e92eb 0x1b6409a86f892ef) (w 0x20400d803692f3 0x107c1fd497b810a 0x14bc33486a692fb 0x13a4264497f8cbe)) (q (w 0x111622286669303 0x143a4c1c1ff0a7d 0x12ca1a1c4950686 0x88a4c2c55d09ce) (w 0x261e0f788499092 0x223e111888f0ca9 0x220a4c4c9710c81 0x1b72441c5a711ae)))) (q (q (q (w 0x138c3b3498b827a 0x263e2738938931b 0x16ac4c6c98d0ec1 0x4dc38d49918b62) (w 0x26324cac4331327 0x143a4c6c5b50b5e 0x21ac38d49978676 0x26663a981370896)) (q (w 0x10524cdc3ed0895 0x26564cd8757132a 0x266e336845d08ed 0x1bf24cec27f0511) (w 0x26343ac499f8276 0x268636785a4931b 0x269636289a38d8e 0x49438d49a78b22))) (q (q (w 0x163c2c8842504c6 0x169436586cd0d86 0xe543b287671322 0x151c2ae855f0732) (w 0x13c26287570a7a 0x135444182ff008e 0x169436a86549353 0xeea4d5c3a50dab)) (q (w 0x1d644cf83db018a 0x1d4c4d4800f0596 0x26564ca8758935b 0x26b44ca89990eb1) (w 0x26660d384d2932b 0x117c4ca49af8b4e 0x30c4594995935e 0xaec2d286d111a6))))))) (q (q (q (q (q (q (w 0x1d343ae89ad0eaa 0x26443ac800f0402 0x14f42a2855d0eca 0x26a44ca8753098a) (w 0xb244c284889167 0x14f418088b30892 0x1d4c4d48995098a 0x1c6a459c5a70562)) (q (w 0x10843b3899584f2 0x107c4a989a9883e 0x9c414449538832 0x26be4d2858e935b) (w 0x1bf24d8c62f0549 0x8d406bc0d701c6 0x1adc3278577074a 0x107c2c786c50d8e))) (q (q (w 0xe4c2af83990ece 0x139c3b0464f8a8e 0x1b2c36686b51052 0xe9235bc5470b4a) (w 0x163c05686c5126a 0x157c3b3841f0c9e 0x30c4d5464f8a8e 0xac43a983008d8b)) (q (w 0x157435b8764926b 0x1d6446986b78a7a 0x14f42ae89350892 0xc3ae8883098a) (w 0xa424544c59166 0x117c29e89850912 0x220c4c684c49107 0x11da262c5a71166)))) (q (q (q (w 0x1d8424986758cea 0x130626085a89107 0x24d61c988b38a7a 0x15744594985876a) (w 0x215c23b49ab898a 0x215e249833b0a1e 0x22ca32ac6690ca9 0x234c26a82bb0c9e)) (q (w 0x1b124d9c7650eaa 0x26cc3ac49b58576 0x1d4c16589851356 0x2616262875d0eae) (w 0x169412c85c90dad 0x26ce16583b49357 0x99c12a86110b29 0x27c007810f0e9e))) (q (q (w 0x21ac38d80eb03de 0xe543b385410ea6 0x105c20784190862 0x10c626284d5130a) (w 0x10c426284c30b51 0x20a434c850e8863 0x1a663ae87610926 0xee2306c6230c19)) (q (w 0x24d4311c3b5004e 0x1d7429c86b690d7 0x1adc26085448d6f 0x130626288b3098a) (w 0x21ac469855d131d 0x1d641e084c50862 0x1ade11a85748863 0x1a62218c4310981))))) (q (q (q (q (w 0x114a260c7610676 0xa32222c50f088a 0x13142d44699846a 0x89a218c43109fa) (w 0x16bc3ac44c58c1a 0x2634218486b8ece 0x22ce31189b28863 0x143c34dc9710d35)) (q (w 0x25c641b8828926b 0x8b4117802502d9 0x263627682b2930b 0x24e2218c7530862) (w 0x13b4159838b071e 0x24d24d9c4310ea6 0x124c26a85b50676 0x26324d9c9b30eca))) (q (q (w 0x20dc2bc49b786e2 0x19ac35f86249373 0x13dc2d44625854a 0x18b433186ae9377) (w 0xd0410a82a50aae 0xd0c28785730af2 0x124c2da86950d6a 0x1d844d9875c8687)) (q (w 0x26f624984769367 0xe824d9c9b30eb1 0x4bc1fe46d58daa 0x30405e8961065e) (w 0x196c3288641074e 0x1b4c36386bb0d3a 0xf2c2d286cf0da2 0xaec4c787650daa)))) (q (q (q (w 0xd4c3ad87390ea2 0x1d5c1c7838b06fe 0xacc1b6875506e2 0x10c43a989b309ca) (w 0x263c3b240c18eba 0xe2c1c780c11322 0x1d4c4d984e50566 0xe3c4c640c18862)) (q (w 0x168232dc5870ca3 0xacc1c686c792ce 0x114a367c4e90ab6 0x196436686650676) (w 0x69c26982eb07ee 0x1b4e27e85a88cb3 0x18a415246d58182 0x1d4c32884308c53))) (q (q (w 0x117c1a986588ca3 0x107c3b080c109fa 0x1d4c21886cf0ece 0x259e06182228cb3) (w 0x1bf430582430e9a 0x1d5432f83c90cd2 0xacc175836d07ee 0x7bc0d384ed09a6)) (q (w 0x194432d853f046a 0xd4c20f86590782 0x1d9c06084fd08be 0x1d643a984310d9e) (w 0x19444db87568ca3 0x163a328c4310ea6 0xb222dcc50f0b72 0x1966244848b0052)))))) (q (q (q (q (q (w 0x143a32dc4b30911 0x1a5432c833b0922 0x234c1d0864d0d9a 0x1d4c36a83af0eaa) (w 0x1d84218835309aa 0x13f4328865b056a 0x184a060c0c108be 0x194612b86139346)) (q (w 0x30627380c10eb1 0x26443b286cf10d5 0x30621887530182 0x1672218c83108a5) (w 0x3144cf46cf8ab6 0x10c236ac753001e 0x962418c33b0782 0x91443d498d81fa))) (q (q (w 0x1d6409d86fd131f 0x1254331899a9323 0x4c000896d0b7a 0xe841d282f306be) (w 0x18f43268811065a 0x199433486cd0cee 0xcec15d84530cce 0x268e07e83fa9337)) (q (w 0x22861d288a108a5 0xae44d9c62d0549 0x11542ef84770cc6 0x154c0bc853d029e) (w 0x15e428a85470aa2 0x1af433b869f1052 0x16c422986670cd2 0x103a34fc33b0926)))) (q (q (q (w 0x106420f875705f2 0x1d6445983c10d3e 0x1d743ad87390ea2 0x1d843a982b3060e) (w 0x14f235ec9910eca 0x11dc2a389b788aa 0x1aec35a86731052 0x16c436586d10d9a)) (q (w 0x15a429e49bf8926 0x16c44df85a49383 0x16c415d8674937f 0x1d743b087650926) (w 0x26442c589c108aa 0x137a35ec6bd0eaa 0x151c35f84c10d1a 0x115422e853d0cd6))) (q (q (w 0x14ac3ad87390ea2 0x13063b085b1096a 0x199422984190b39 0x206433885470d9a) (w 0x1d7424985b108ee 0x23ea26fc7610676 0x1ad422988290832 0x172c338c5b10cca)) (q (w 0x1d64459833b0782 0x1d942d887530182 0x1d9c3ae87611322 0x130426f468d8d7a) (w 0x1d7406088d30576 0x1d9c3aa8765060e 0xacc35e868d0eb2 0x75a260c9910ea6))))) (q (q (q (q (w 0x145423c813d02e2 0x1b3435d86950ce6 0x16940ebc6cb0da2 0xa9431686630bfa) (w 0x1a7c22a83d3079e 0x1d442c5841f1382 0x124c2d8875b0e72 0x20f22fec33b0eca)) (q (w 0x19c428783d3079e 0x16c43ad87510d2a 0x1692338c7670926 0x19c436686cb0b62) (w 0x1d7418387610676 0x1d643ab85fd096a 0x1d843b283070892 0x117433a45fd8eba))) (q (q (w 0xa9431686630cda 0xaec4df83cb078a 0x14ac3ad87390ea2 0x124c2d88307096a) (w 0x1d543ae87610eca 0xacc4c884c10bfa 0x1bf21e2c0c10ea6 0xf041ea83b9018a)) (q (w 0x13060f5898a8797 0x14922fec4f70a4a 0x26543a7462d83d2 0x258233ac0fd01de) (w 0x126400b835f06aa 0x11dc23e83290742 0x1b3433b863d0c9a 0x228433386650cd2)))) (q (q (q (w 0x193615d85b308a6 0x24cc1a3898b0eb1 0x1d4c15980c11322 0x262a1e2c3c509ee) (w 0x24941524667868e 0x1af61f185868d1b 0x167a32fc6690cbd 0x25c43b0466984fa)) (q (w 0x107c26e899a8da3 0x23ec4dd876091f7 0x1d5446982bb0c9e 0x1d6c39c87511166) (w 0x1d9425a852b0ea6 0x1d9c1c9875d1322 0x1d72327c3c50abe 0x1b443ae48fb9106))) (q (q (w 0x249627b89328da3 0x20b6408882d1051 0xe9411a80ad01ad 0x1a7435a86530aee) (w 0xca431e86410d9a 0x1d8427b89330662 0x1d5446982bb105a 0x1d5c20782eb1166)) (q (w 0x1d9406087530c9e 0xe4c2a3875d1322 0x1d641e283950732 0x111626e844481af) (w 0x124c3ab841f0d3e 0x131c3b0840f0676 0x1d6c39c875109ee 0x26443b287590b52)))))))) (q (q (q (q (q (q (q (w 0x1d9c1e0853d0eba 0x35c1e283910b3a 0xaec44144c78182 0x11543b2875d0eaa) (w 0x1d4c45984f70a7a 0x16a426380d71322 0x1324028830081af 0x184c12a44c78996)) (q (w 0x1a7c19d84448c7b 0x163440c44458926 0x190615d844510ae 0x1d6231fc63f0ce5) (w 0x137c3b3464f8b66 0x1ce43a887610c82 0x14f422a864f0eb6 0x1d9a26fc75d0576))) (q (q (w 0x19ce20c841f0b3a 0x1d6c39c87510c9a 0x1a7626088ce8c9b 0x1d943ac88d309be) (w 0x193c06b87550b4e 0x137e06089910eca 0x20b422a82eb0991 0x233a320c2bb0c82)) (q (w 0x1d84499834d03d6 0x1d6c39c87510c82 0x1d6446985a70eba 0x137c2a3855f0ece) (w 0x1d9432780d70eaa 0x264406083c50562 0x18bc26e82a489bf 0x17fc34a86210a1e)))) (q (q (q (w 0x1b2c0eb82cf0d9a 0x107c2d288fb088a 0x124c3ad87390ea2 0x75e3b0833b0eba) (w 0x1d9c2ce843b1325 0x1a74327837f03ae 0x1a740eb42cf8eca 0x1154167855f0ece)) (q (w 0x11243ac8757098e 0x193c06b85a709be 0xac41bf89910eca 0x35e0608753078a) (w 0x75e2d2895b07f1 0xaec19442cf81ea 0x234c2488572878b 0x11163b287530cb2))) (q (q (w 0x68c26fc1a10515 0x35c06088b90bff 0x8bc012822c81af 0x190612b874e8c5f) (w 0x118a34ec2410b0d 0x25c0554463853e 0xde614e83788157 0xdf2164c2990591)) (q (w 0xa6c180437d853a 0xdee14e837a8603 0xc0a165c2990595 0xa6c18243038536) (w 0x1a7e224892a860b 0x2502365c29d1229 0x51c0c646cd872a 0x20662d88828831b))))) (q (q (q (q (w 0x155a250c4690941 0xa44160455788da 0xbde14982f68583 0x1562251c4690945) (w 0x11b42aa455988da 0x5860a281608aab 0xda2270c46b09c1 0xa541b24369852a)) (q (w 0xd9e14a836686cb 0x116a0c5c1470315 0x52c22c445b8296 0x11760a5845c88b3) (w 0xdba2eac23f0ba9 0x16cc30c436f818a 0x20a62d888528c33 0x22f20fec14903f9))) (q (q (w 0x51c472482d8b6a 0x215e149896090a7 0x2441c29512d9 0x16fc00045bd8b7a) (w 0x62dd80008b7f 0x53a2ddc5db029d 0x177c0a745db8bba 0x5fe2f3817e829f)) (q (w 0xa922eec6270549 0x18d416a42a58c56 0x169636b85a485ab 0xb520bfc6bb02fd) (w 0x1afc33542d58d76 0x177636085dc8bbf 0x18a2000c6b30001 0x1a4c2f245e78d66)))) (q (q (q (w 0x176e34985da8bcb 0x1922152c6930549 0x198c2de46278cc6 0x18a633189b28b7b) (w 0x16fa2f6c6210bd9 0xa5c22d45bf8c42 0x116614b845888b7 0x116a22ec29708b9)) (q (w 0x119c22c445b88ce 0x1176233845c88b3 0x3a310c29f08c1 0x1c8c007462b8f5e) (w 0x19263d5800e8c6b 0x168a331c6e5001d 0x8a4102466b8346 0x8ec05988488453))) (q (q (w 0x3f417883fc8d27 0x1aee45f89a08d67 0x149235fc2f112b9 0x28c29f46c1863a) (w 0x126c43f437986f2 0x15f414346d78932 0x1c8e4d285928dcb 0x98613081a304b9)) (q (w 0x253a3d5c69b0a25 0xe3c2a248bd871a 0x13e42d448e58a7e 0x24ae07f818a922b) (w 0x25ac4a0c90912dd 0x16da4a7c75f0ec2 0x18a445285eb1256 0xf415e82b70622)))))) (q (q (q (q (q (w 0x12e425f83f707fa 0x242432f832b0652 0x1d6c4b7884510ca 0x17ae17887390ea2) (w 0x16fa495c1b10b41 0x1aec1fd495b817a 0x196a4b6c0f512c3 0xadc470498b856a)) (q (w 0x9ec1454995857a 0x26ce21289729337 0x12e24dfc353136d 0x15a42a049c388aa) (w 0x271e4c4832a938b 0x15024e4c5bf0c95 0xbc43af49cb86a6 0x1eae26b87aa939b))) (q (q (w 0x23324e7c3530745 0x274e1df89d1858e 0xa2a4eac27d0b45 0xd8c42b49d784c6) (w 0x276e17883f693b3 0x168438d83990241 0x2776075867501de 0xa1a493c4d5124d)) (q (w 0x2e41d149df846a 0x127424f887e93c3 0x1a54361850f0c02 0x2796010800e93c7) (w 0x279e195803b07f9 0x27a615e82b710ad 0x1a024f5c6290cfd 0x26446649ed8b7e)))) (q (q (q (w 0x13c04cc3b90c46 0xdac4f7c40f0822 0x240c06388cc93e3 0x27d60f4828c93e7) (w 0xa224fbc4dd10fd 0x9bc14549f984c6 0x219a4fec1e913f7 0x135c28749ff8576)) (q (w 0x280e2b0859c9403 0x148a502c2eb081d 0x25fc1fb4a0789ce 0x282611f828892ff) (w 0x164a505c1d10515 0x15942ce4a0d93f2 0x10644958672941f 0x1d4c159855f1257))) (q (q (w 0xcec3b184311423 0xf44414a138ec2 0x12fc408832b057a 0x1ce43ad82f10bd6) (w 0x190c4d086850676 0x13f422245eb908a 0x116c2f5875f08be 0x127420d86290cda)) (q (w 0x208c431857308a6 0x1d6c3aa8881108a 0xcec3b187650ea2 0x18c41604a1588de) (w 0xcac24e80150bba 0x208c32185731022 0x285e19d8881108a 0x1d843a8875b0836))))) (q (q (q (q (w 0x1d94368846f060e 0x28663ab82f10736 0x192c16082a106cd 0xec04885bf0c66) (w 0x20441fb83fb002a 0x20b433288bb10da 0x1d441788a1908a6 0x284c3b0833b0e72)) (q (w 0x1d94368846f0eae 0xbf44e842a18736 0x13f41bb84c90cb6 0x1d7c06080d708be) (w 0x1d943688a150542 0x284c18387610ec6 0x9fc38d42a18eae 0x218c495845285fb))) (q (q (w 0x27463b0833b108a 0x132233ac67507f5 0x151c4e84a13862a 0x168a150c7570542) (w 0xbf620c842105fa 0xcba50ac4ef0eae 0x13042944a1980c2 0x28542298a1b8662)) (q (w 0x2856422886309de 0x19f4230846f0941 0xccc1a985dd0a7a 0x24ac22983f705a6) (w 0x2854159837f0abe 0x218c2b9849102fa 0x21144178823117e 0x1d7c17888811342)))) (q (q (q (w 0x1d5c3a8875b0ea6 0x2572169c5050ec6 0xcc4326492b85d6 0x117c29b875d1266) (w 0x35c060876508aa 0xbf4495464d89ee 0x13dc1a9864d0992 0x1d9416980c101ae)) (q (w 0xb4e3aa87630eae 0x9541d080ff1329 0x239429e81ef06a6 0x12e4159818908aa) (w 0x13bc3a78263097a 0x19cc4a985a109aa 0x1d4c20c841d0712 0x151c39c87510eb6))) (q (q (w 0x138425c40ff85e2 0x179c22a868f0313 0xd5419b83330a7a 0x3fc1fb845306a6) (w 0x224445f868510c6 0x22044d088450b92 0x1d443ad82f10b4a 0x3fe2a385050ece)) (q (w 0x193447f8a13098d 0x3fc3af80c109ee 0x1d4c3aa82d30a8e 0xb4e3b187670eae) (w 0x13bc326c27f0b45 0x254e210871b0832 0x19cc29e84d51385 0x254c159855f06da))))))) (q (q (q (q (q (q (w 0x7b4294495d8ea6 0x11542af853c932b 0x135427784b90566 0xcc419e86dd132a) (w 0x25741fb845306a6 0x1a1443185730922 0x26844228823117e 0x257617887531102)) (q (w 0xacc2af827f0b41 0x108438d89531387 0x14924a9c7530832 0x167c18d8a138352) (w 0x285627784f90b3a 0x114c332886d0ce9 0x28741988a12943b 0xd9a50ec59f09f2))) (q (q (w 0xcdc1998a1f8d1a 0xfdc1fd84530122 0x12e4344865f10c6 0x25743b14a2189aa) (w 0x24cc18d88fe92bb 0x288e27b845f0a6e 0xbf4511892b0991 0x13dc1a9836d0566)) (q (w 0x25743af80c101ae 0x24ae3b187650ea6 0x22cc3af835313b5 0x26842d384f7117e) (w 0x28542ce831b1266 0x25764a9875309de 0x11841788a211439 0x35c29e875f08aa)))) (q (q (q (w 0x2574159837f06da 0xe6c495854712a6 0x1d6c3a982a105a6 0x1d8c3b387570ea2) (w 0x10644d485a28543 0x10404485be85a7 0x24ae17884bd07fa 0x22c42b89e70b7d)) (q (w 0x135449584590a6a 0x26c438d866d0c9a 0x107420d84210c52 0xaec15b82bd0832) (w 0x218c1d083a308a6 0x1a9445f86850c86 0x22044d088451122 0x1d443ad87610676))) (q (q (w 0x1d54045c35d0e72 0x107449589b092bb 0xe8c1fb82b7057a 0x224445f86850742) (w 0xdfc17888811342 0x13bc27182b30ebe 0x1d443ad875309aa 0x1d641ae82fd0e72)) (q (w 0xfdc19184529257 0x224445f88630742 0x26a644089a1108a 0x1d541ae895d1256) (w 0x54160492b8eb2 0xcec19588110583 0x1d6c2a6814e92bb 0xfbc29749db8e72))))) (q (q (q (q (w 0x2574178845913b6 0x177431486310cda 0x143c249849f093a 0x106c20e87510eb6) (w 0x190c44086a50676 0x276e2e58695108a 0x1d944ed84d50c99 0x108438d84190736)) (q (w 0xf403688e093cf 0xad4194832f066e 0x14b42b984910912 0x13e44ee83fd06c6) (w 0x12f415984570eba 0x1d6c26a84ef0972 0x119417887390ea2 0x28763a9852b096a))) (q (q (w 0xbf4510c4e30ebe 0x208c45f86850c86 0x1d9444089a1108a 0x1d8420d841d0832) (w 0xbf6495875913ce 0x1282218c33b0861 0x24ae417857302fa 0x220441184570a5a)) (q (w 0x179c33e868f0312 0xbc435f835b0bba 0x17f20c4c9a10d0a 0x6243af852d89c6) (w 0x114c19883370666 0x1d443ad884510c6 0x1d9421887610ece 0xa843b3875905fa)))) (q (q (q (w 0x18ca150c7570eb2 0x10417ec0150b7e 0x2044195895d06c6 0xbc435f84bd07f6) (w 0x190c4d08685117e 0xbf22fec33b108a 0xcac4ae83630076 0xcec1fb83fb1022)) (q (w 0xcb400c813085fb 0xd8c1fa885700da 0x18a433684590a5e 0x124c2fe82fd05da) (w 0x1d443ad850f0ada 0xf3c1e383d30e72 0x220435285a50bae 0x211432189a1117e))) (q (q (w 0x1b619d85cb0d2a 0xbf621d843d0565 0x4dc38d827f0b46 0x1b426a83638ea6) (w 0x277421d871a8bfb 0xbc4347c3fb12e6 0x13bc27182b30ebe 0xd4c35f495d8ea6)) (q (w 0x1d844ae836293bb 0x17f64d088bf0bfa 0x124c28a81d1114d 0x11342fe495d8676) (w 0xcaa2fec7650eae 0x22fc32183fb0256 0x279e17889a1108a 0x288e19d80c10ebe)))))) (q (q (q (q (q (w 0xd4c26482eb07ed 0x289606b845f09fa 0x289e3ab8a2306c5 0x12e4344865f0d1d) (w 0x157c1b6853d08aa 0x13bc3af82b305e2 0xd8c3a984d50182 0x234c3ab8a270ec2)) (q (w 0x17f63b385fd0ec6 0x17f2347c1a90b45 0xa863ac82a1089a 0x17f63b088310eb1) (w 0x1d641e0808b13b5 0x283a045c7610eca 0x22c26a86730726 0x22e20c87590a56))) (q (q (w 0x27441a18547142d 0x1d9c3a8875b0b96 0x3043af82f10ec2 0x1d8c1cd876509aa) (w 0x95c0c088b88687 0x172417883f30ebe 0x1d443ad85a5142e 0x1b44237841b083a)) (q (w 0x168c3a7854704c6 0xe6c1a182d30ce6 0x1d8c50882b107ce 0x106420e841b0116) (w 0x1d943ac87610bfa 0x2872045c3c10ece 0x208c34284530666 0x2684321865f10c6)))) (q (q (q (w 0xdfc1c888451102 0x13bc27182b30ebe 0x1d941e087670ea6 0xf9e0f685248687) (w 0x62436e875f09ee 0xcc419b8333067a 0x1d6c422886308a6 0x252a1f9c5050ea2)) (q (w 0xd0c1f945fd8722 0xd0e1e087650eb2 0x268434289b70971 0xacc2af838b05e2) (w 0x135406084ef0ebe 0x289449946738ea6 0x19cc1b146d189ee 0x1d9c3ac83430ec6))) (q (q (w 0xd0e3ab82a10116 0x197c41186851441 0x211444089a10c86 0x19cc2fe8a0e8ce7) (w 0x19ce1e087650a56 0x1d8c3a984ef1385 0x1c6c339864d0ece 0x106420e841b0842)) (q (w 0x1d64150808b0686 0x622045c7670eae 0x62622983370666 0x1d8c150c549135d) (w 0x15d21a1c4d50182 0x19ce24f851502f2 0x14c42ba849308b1 0x19cc0a7820f0426))))) (q (q (q (q (w 0x164c26e86290cda 0x17141e983cf0b1e 0x10c435288231146 0x152444089a112de) (w 0x8dc11148318676 0x215c0a78089011e 0x11e415f817102c2 0x124c22e851511f6)) (q (w 0x18a43ae85e30cda 0xbb451283f90bba 0x22fc2e283d3079e 0x10c44af860d125e) (w 0x169444089a112de 0x35c1a983430676 0x107c3b088310ec6 0x1d7c3ad87510e72))) (q (q (w 0x135c2c743438eca 0x107c2a488311267 0x22a4a5c9a11146 0x1ce43b2894b07da) (w 0x167a4dbc75b0ea2 0x283c220827f0aca 0x1d9c29583ed1387 0x252c26a82af055a)) (q (w 0x26dc3ad87510e72 0x1b63b2843100da 0x144c0e8827f0515 0x17142958a0f09aa) (w 0xcec4db82af12de 0x1b4210871b0832 0x1ce43b2894b0ece 0xdf2036c75b0ea2)))) (q (q (q (w 0x252e1de83b5013a 0x138c15682af1385 0x1ada4dbc7670116 0x1304291828f0922) (w 0x163c2c984d504c6 0x14ac4db85490d6f 0x268445188811046 0x1d7c3b084f70eca)) (q (w 0x13e42538488936f 0x11444f349c38586 0x114603683ed136e 0xfce3b384e307e5) (w 0x15cc2c78491123d 0x220441183f30a92 0x114c19889a11146 0xfce27b884510c6))) (q (q (w 0x164c109817d029d 0x15244ac86290ae6 0x1d7c35f818906b6 0x114c19b833307e6) (w 0x218c41188a308a2 0x1d6c42288811342 0x1d843b287390ea2 0x3240b4418980da)) (q (w 0x11460f6828a87e7 0x4fc36e871b04fe 0x116429849b78282 0x1d9c13f860693a3) (w 0x62420f84210e36 0x1222036c06d0ec2 0x117c27e81898586 0x1244249875d13b7))))))))) (q (q (q (q (q (q (q (q (w 0x279c2e2875f0a1e 0x288c508c33b12de 0xbb433a4a1789aa 0x14540e886710516) (w 0x1d9c22f875d0926 0x17144d088bf0b96 0xcec4f3875f12de 0x25743ae46718ec2)) (q (w 0x19c426384fd0ceb 0x17143af808b055a 0xfb43a9896f13ce 0x1d843b38a170676) (w 0x1d94036876311a6 0x154c11b85748ce3 0x14540b88161029e 0x23ec24982bf08f2))) (q (q (w 0x24bc39c875b0eba 0x25bc2e288811046 0x13f426348fb8ec2 0x19b422e88fb08be) (w 0x13742ee86290bc6 0xd0c1568a1109aa 0x1d6c3a989e70ebe 0xf3c1e983ed0ea2)) (q (w 0x1d94036876311a6 0xd0e33887610676 0xa9407c864706cd 0x279c45f833307f6) (w 0x1d6c17886bf1342 0x117c4e145e38ea2 0xd9e04883668ce3 0xf3c2f184e70ebd)))) (q (q (q (w 0x148247dc3d3078e 0xaca4aec2db05ae 0x35c368836d0cce 0xb8429146678ea6) (w 0x199c26089e78a4a 0x1d8c4d088bf09ee 0xf1c1e785e30ebe 0x234c1a188fb07a6)) (q (w 0x3021a1c76500da 0xd9c1fb44c18ce2 0xb04194436792fa 0xc8c23b42c18656) (w 0x178e27e882487ef 0x149a333c3430861 0xc8c23b849103da 0x191c336836708ba))) (q (q (w 0xcf415286290dba 0x114c2a883310666 0x22fc45188630b1e 0x22044d08845125e) (w 0x3043b3875d059a 0x12d427b84e30982 0xe6c3b187510eb6 0x13bc3b3436789aa)) (q (w 0xdfc1c282b30b1e 0xcba1bfc4d50ea6 0x270c3ae84710256 0x287c1c2837f0ae6) (w 0x24422a83370666 0x218c1fd84b908a6 0x22fc34288a30c86 0x22044d088451046))))) (q (q (q (q (w 0xd9c3af82f10d7e 0xe6c3a8875b09aa 0x114c19886d086cf 0x268442288bf10c6) (w 0x1d8c3b2834306ce 0xdfe333876100da 0x1b7427b81eb13cd 0x21144318453067a)) (q (w 0x199c3b0836706fe 0xdfe3b2806d0686 0xe142b984911329 0xccc19e8a1f0dba) (w 0x114c0488331066e 0x208c45f886307f6 0x1afc44089a1108a 0xd9c1bf875f05e2))) (q (q (w 0x1d943a8875b0736 0x199c3b0834300da 0xdfe22f89c086cf 0x16dc1fd803b065d) (w 0xe9423e801710ae 0x18a4452866d08ba 0x190c43184530666 0x2114448892f117e)) (q (w 0xd541af88811342 0x1d7400bc2bb1352 0x30415782cd06fe 0x1d443ad84b509c6) (w 0x1d8403687630e72 0x1d544d483530cce 0xcba1bfc34306ce 0x1b4615e83a50026)))) (q (q (q (w 0x10419b83331106 0x218c1fd84bd08a6 0x224445f86850c86 0xbc444089a1108a) (w 0x1d6c26a837f0ebe 0xd9c3aa89a90e72 0x117c3ae437f8686 0xab416684c7002e)) (q (w 0x1d4c25a84f701ae 0xfb439c87510eb6 0x5e4d483530ec6 0xcbc25f82bb08b5) (w 0x1b442db803b0082 0xccc31488a50cda 0x218c1fd8453066e 0x224445f86850c86))) (q (q (w 0xbc444089a1108a 0xd541bf80170ebe 0xd9c3aa89a906be 0x1b439c87510eb6) (w 0x5e33387610686 0x132201dc5e30ebd 0x113400b434388be 0x1d7c4ed80c086ab)) (q (w 0x177431882c105e2 0x13542878491093a 0x1d741cd87510eb6 0xab44c5881086bf) (w 0x117c26484c705d6 0xd7c16089cd09fa 0xfb43b287530eba 0x18c43b0833b0736)))))) (q (q (q (q (q (w 0xd7e3a8875b0bba 0xd9e2bc82150aad 0x1ab41af84931032 0x171404582cd054a) (w 0x21144b788230c86 0x1d443ad87611102 0x106c20e83ed0eca 0x1b43b18017083e)) (q (w 0xdb429e408b86aa 0x11544e1895286bf 0x13043af82f10972 0x193420f876709aa) (w 0x1c6c20c89a10d0a 0x1d8c20f87670842 0xdfe00b808b00da 0x15ca1afc55f06bd))) (q (q (w 0x113c194436786ce 0xa94356836708e2 0x12e41af82b3059a 0x13bc3af846105e2) (w 0x1d6c3a984d509c6 0x106c20e87630ea2 0x2204411841f0ece 0x211432189a10d0a)) (q (w 0x22c1bf864d0eba 0x108438d84190eca 0x1b400b841f0ece 0xfbc408408b86aa) (w 0x17ac01d437f8742 0x19b43b1875d08b6 0xaec3a8875b0c52 0xa9435683670922)))) (q (q (q (w 0x190c1bf82b5056e 0x220442288911046 0x107c20e87510eb6 0x3fc222403b8836) (w 0x116c3368629059a 0x1d7c17884b908aa 0x1d443ad84d509c6 0x107c3b3841b083a)) (q (w 0x1d843ae84f90ec6 0xd5404587550076 0x208c3b2806d002e 0x19344d086851102) (w 0x1d9c210871b0832 0x1d7a07fc017083e 0xdfe26a84e3097a 0x168c16982630c81))) (q (q (w 0xcdc441803d06fe 0xfc43688329065e 0x1a1432183a107de 0x268442285c91122) (w 0x3fc15d85a51102 0x22c3aa803b0ec2 0x10643b287390eb6 0x5c20f8767083a)) (q (w 0x58200bc35500da 0x15e40ba8011043a 0x126416a832d08f6 0x1d6c2f282a5066e) (w 0xee411892f0ea2 0x1644036c23513f1 0xda4045c54912b2 0x1d9c215803b0c8e))))) (q (q (q (q (w 0x268445184d509e2 0x2341c188450c86 0x220444883a1074a 0xc2c19440ff8576) (w 0x13dc4b24161861e 0x7ac1a641758b4e 0xac40ba85210a46 0x15cc2488a0f055e)) (q (w 0x1d943a9859d0a8e 0xfc00985be82eb 0x286c10ec32d0652 0x234c1d283a1011a) (w 0x1d4439c87550576 0x15cc24884991362 0x14ac0ba87670a92 0x58401d864706d2))) (q (q (w 0xd4c1c1808d01fe 0x208c32183a1074a 0xaec44088451122 0x1d5c3b287510eb6) (w 0x234c3aa8419002e 0x5f42ab882e8077 0x1abc1b384a1029a 0x208c2ee86290cfa)) (q (w 0x2341b440ff9102 0xd9a0a6c3a1074a 0x177c24486ab0922 0xb4e22a875d08b6) (w 0x2341b4821d0c95 0x4c210ec3a1074a 0x117c3af84b9064e 0xe7c1b489690122)))) (q (q (q (w 0x208c2d285d706a6 0x1d8c4d086851102 0x129c2f142d5856a 0xbd425c40c18182) (w 0x2f42df80c10ebe 0x191422d82d50746 0x18a44d888a50cda 0x87415a82b7057a)) (q (w 0x1ce43a8875b0ec6 0x2204448875d09f2 0x211432189a10d0a 0x10ac213808b09aa) (w 0x1d9422784f10ece 0xec4698755002e 0x22e26a89a11146 0xc8c06084b90ebd))) (q (q (w 0x191422d814d056a 0xcdc31488a50cda 0x13543ae87510eb6 0xadc10e40c18ec6) (w 0x208c4954323866e 0xbd44ad43279102 0xcac17583430ebe 0x163416a83a3025a)) (q (w 0x53415e844f064e 0x19f4336864508b6 0x18a44d888a501fe 0x13e4282875b0bba) (w 0x190c19187630eba 0x1ce44408891108a 0x189c33f40ff8ea2 0x151c1d1832705aa))))))) (q (q (q (q (q (q (w 0xad42ce812d05a6 0xc2c0b087670656 0x3fc2158311061e 0x106439c87510646) (w 0x22443ae84f90a0a 0x211432188811046 0x16741c78a0e81ff 0x19f4193416182ea)) (q (w 0x4b419641758bba 0x5d419b82b7074a 0x5843b3842b0a92 0x1d443ad80ff0a56) (w 0x106400b87570eca 0xec28288d30eaa 0x190c44088231122 0x1d9a01dc08b108a))) (q (q (w 0x10a4213871b0c9a 0xee20c808b0076 0xa92045c68d0299 0xd4c32380d7059a) (w 0x1d443ad83a1029a 0x8340a740ff8ec6 0x18a433684590a62 0x25643398573093a)) (q (w 0x220441186a50a92 0x15ca0a6c96f0b8a 0x178a152c50f0b1a 0x5343b180ff056a) (w 0x1ce43a8875b096a 0x3fe3ae88811122 0x16444f1821304d5 0x62a135c54912b2)))) (q (q (q (w 0x12ec17a814f0c02 0x135c135845b129e 0x1d443ad80ff0ebe 0x228c34285cb0e72) (w 0x124c33687611342 0x179c31485e90c36 0xa94248849f093a 0x1d6c216842b084e)) (q (w 0x171444088230ea2 0x3fe3b0833b12de 0xa963b384191109 0x1d54469803b01fe) (w 0x14f201dc0170eca 0x8d44ce40ff86a6 0x14bc049836485a7 0x19c406b42d58a62))) (q (q (w 0x209c04c430f86e6 0x103c20882ff05f2 0x16a2191c4490ea6 0xe4c4f843558892) (w 0x112427188ff141e 0x256411a89f486ff 0xfbe06383be873f 0x26446683eb058e)) (q (w 0xab415882fb020e 0xc3c4b2840f0822 0x1d4c1cf876306e6 0xec22484190eca) (w 0x10b438d80170eae 0xc3e0f6828c8133 0xcb4194803f05ed 0xb542388457073f))))) (q (q (q (q (w 0x229431c8645089e 0x15242b984990bce 0x208c35287510eb6 0x10ac42286431102) (w 0xfbc37e43f1884e 0x113c194813b056a 0xbac0278107119a 0x10641b9840f0822)) (q (w 0xfbe216871b0892 0xcdc19d83f102e9 0x109c21587510eb6 0xfc43ae41758a92) (w 0x1d8c1cd87650132 0xec422864307de 0x9aa04cc0170eae 0x5342f384d70c36))) (q (q (w 0x2643b08819093a 0x1d8c2a4857302ea 0x10b4215842707de 0x1d9439c87510eb6) (w 0xec1cd80170eae 0x228c44088230b96 0xa9442286431342 0x26627b885a8077)) (q (w 0x53636a80c7133d 0xacc46682c31099 0x11243a982f905fe 0x13bc4e182b282eb) (w 0x1d4c1bf8a0f08ca 0xc4418584b884d7 0xee226803a854b 0xfbe224837313dd)))) (q (q (q (w 0x8d413181ed051d 0x25642a483f18b26 0x1d9c0f588a68853 0x114c19e86dd0852) (w 0x268442288a310c6 0xec21887610eca 0x111610985c08853 0x164c2b9817d0d02)) (q (w 0x2204411882f064e 0xf9a193c9a11146 0x13e419385510182 0x1d9439c875b0eba) (w 0x10c43b08755002e 0x1a1444088910852 0xccc19b83311342 0x218c229833d0dba))) (q (q (w 0x20ba060c03b108a 0xc9e4d088a307e2 0xaec19385510115 0x1d943a8875b0182) (w 0x10c43b08755002e 0xcdc44088910852 0x114c19e86dd0666 0x22e01d884510c6)) (q (w 0x15cc24884f10a41 0x30627c88811046 0x1d8404588cb0ecd 0x274a045c03b0862) (w 0x104417d809f029a 0x11243a98965081e 0xcce224891485f7 0xfc634f810b088d)))))) (q (q (q (q (q (w 0x14f419989bb08c1 0x151c2a4876306e6 0xc9e2248753064e 0x23fc04c84a7113d) (w 0x9ac1ed89f08667 0xccc23289c3113e 0x1d943a980c10a8e 0xcce4db86fd0892)) (q (w 0x1d4c0b084ef12c9 0x10a621c899282c3 0x115c297835302c2 0x15cc24880990ebe) (w 0x208c35284490eca 0x14ac199875d1102 0x151c278866882c3 0x13bc1b1416182c2))) (q (q (w 0x1d4c1f7896507be 0xdcc4db86fd0892 0xccc2cb89948667 0x124404c84610a7a) (w 0x208c3a980c10ae6 0xed2060c3731102 0x227c41383338586 0x150423082fb142a)) (q (w 0x3042a3852d0a7a 0x1bf40b0876306e6 0x1b741938767136e 0x218c2298331067a) (w 0x1d4c2188761108a 0x22c224803b0eca 0x181a045c0170eae 0x228c2a4859304c6)))) (q (q (q (w 0xfc2060c7631342 0x35c17f82ad055e 0x208c35b40d786e6 0x13e44d088a31102) (w 0x15c44c3854082c3 0x22f44e042fb8a8e 0x35c17d816108c2 0x2b406488cd0e9a)) (q (w 0xfbc1e583b90c46 0x1d4c2c580c106e6 0x234c22483c10076 0xf5437e80170eae) (w 0x1232060c7650116 0x129c42683bd07e6 0xdfc44f84350586 0x35e27b84490ea6))) (q (q (w 0x227c4ae89f3076d 0x58622487530cd6 0x5841b58405141d 0x132426582f905fe) (w 0x13dc27180d708c6 0x227c4f8826a81af 0x58622487531386 0x14c416a80931391)) (q (w 0xe42b6815f0a5e 0x23343a6847708fa 0xed431180c9056a 0x1ce43a883cb0772) (w 0x11241e783c70782 0x9ae1ea86fd0eae 0x7e40ab803911c5 0x324063874d119a))))) (q (q (q (q (w 0x11e415a82bf077a 0x14d42b6854d08ee 0x9ac1a983750a5e 0xf0439c87510eb6) (w 0xf5437e87570892 0x1a940b0875d08ae 0x1d7c2328881125e 0xf043a9876301ae)) (q (w 0x22c1ea86fd11a6 0x1d9c00b87570eca 0x10a41f740d78182 0xf04060876701ae) (w 0x22c00b875711a6 0xc8c161889e8183 0x35e2248753076a 0x143c15984910311))) (q (q (w 0x13f426484d509d2 0x13542148a0e82c3 0x1154297856d0a1e 0xdd41b5817502c2) (w 0xf043a980d706a6 0x1d8c3b283d50dfa 0x20c43b3867511a6 0x1ce43a8875b096a)) (q (w 0x1d9404580170eae 0x25bc2e288810d4a 0x3043b0833b0076 0x152449940d78ec6) (w 0x204444f8a0482c3 0x11241da82b50586 0x10e402a812282eb 0x1c6c36e810f04e6)))) (q (q (q (w 0x7dc09b813d0e9e 0x43e064814d0e9a 0x227c15984f5141d 0x14ca135c7530586) (w 0x43c3a688490ae2 0x9ac1de80ad0192 0x1d4c0ba835306d6 0x1d5c46984490782)) (q (w 0x22c1ea86fd002e 0x211432188810d4a 0x35c3af81610ece 0x1d844d088a30ec6) (w 0x19d43b2803b0182 0x35c3af81610ece 0x268445187650ec6 0x1d8401d896f0b8a))) (q (q (w 0x42c34f403b8182 0x204409b82eb0e36 0xee41da814d056a 0x2114321803b06e6) (w 0x11241e080c10ec2 0x22c00b875711a6 0xee175832a802f 0x22e22f89990685)) (q (w 0xb6c24540c189fa 0x9cc12f40c9891e 0x168429d825c81af 0xd0c18a84c6821f) (w 0xb1c1de414d88be 0x5d64ae83b482c3 0x26616f82e30131 0x5d627b84e302ea)))))))) (q (q (q (q (q (q (q (w 0x97a135c5370b3d 0x9ac26342fb8212 0x104c050837a84d7 0x1504075888c8647) (w 0x142c2ba43278822 0xd8e0cb84d28687 0xdee137819704bd 0xcd41bfc4dd0a1d)) (q (w 0xabc16b894a866b 0x10441a9853285af 0xf2e2778a0e876f 0x1d621f7c1ff0459) (w 0x74446d4017802e 0xfce0c0825287e3 0x10a621b84330565 0x229221bc9990991))) (q (q (w 0x5a21cfc39f0c6e 0x111e24584890052 0x2f61b080bd074d 0xaca1b0c4ab0565) (w 0x6221ecc3dd07b2 0xf0c22941898952 0xb6432c4461884e 0xf8c15944718912)) (q (w 0x9ec14444a187ca 0x131e122828c8983 0x205a274c2eb086d 0x103a290c3910636) (w 0x91414443238646 0x15c612285888a5b 0xa3a2f2c245051d 0x26022f3c5a3124e)))) (q (q (q (w 0x27c10445e985f2 0x17ae12d820984be 0x18ea30dc4fd08c5 0x124424446318b7e) (w 0x5e4c880168c6f 0x220231cc35b13b1 0x65c12d463b8d4a 0x16a2323c1ff0c83)) (q (w 0x9042c445038a06 0x1896312845a8ccf 0x1afa334c33b1401 0x74414740ff81fe) (w 0xd6431882f6851f 0xe8401f80130546 0x224c408832d043a 0x114c45086651176))) (q (q (w 0x13c42cf421d8676 0xbde1bc853c8547 0xaca1acc26f050d 0x13ac2cf43798ac2) (w 0xf9e27383e68c63 0x111a335c3c913c1 0xaca121c5890486 0x104a338c89f1406)) (q (w 0x3f409846758852 0x19fe2a485928cfb 0x11e2340c2af0881 0xa220abc49b02ae) (w 0x1abc2aa468d8482 0x79c14545558c52 0x1aae05689ce8d3f 0x1552356c0fd12c1))))) (q (q (q (q (w 0x14f21c3c217070e 0x163a2aac36d0aba 0xaca1c3c595070e 0x26627180990bfa) (w 0x90a35bc1b10515 0x160a121c5a7094a 0x18a435746d18952 0x1224171865a8dab)) (q (w 0x1bf635a85728dbb 0xe8a1e5c2b10795 0x214412e471b86ba 0x185e30b82568e73) (w 0x167a3adc0b90449 0x15ec159827d063a 0x205e1c8875305c6 0x168c2d084ef06f1))) (q (q (w 0xde63a984ab04fa 0x1d84316c4f10c59 0x20662d787670b6a 0xaca412c4f113a9) (w 0x9f418d859f072a 0x1d4c170851b06f2 0x20c60f485228a37 0x1d9440c851b09e2)) (q (w 0x1d9c2da87610b66 0x167a40cc7590b5e 0x145c28c827d0dca 0x167429085828a2f) (w 0x1d942bf828c8a33 0xb5c3aa46e58b66 0xc6c4bf82b306ba 0x1b9413e85a30832)))) (q (q (q (w 0x156c2b0876308ae 0x13c429485190a8e 0x1d7c178851703d2 0x206427c84f70eba) (w 0x16bc3b287610ece 0x1d4c3ac85b30b6a 0x14a216bc0170eae 0xde428cc1e909e2)) (q (w 0xde440b851886f3 0x16d43b085b30eca 0x25921bcc5af0ece 0x13bc27182b30716) (w 0x1aa40fb894c8dcb 0x82c117852f0e9a 0xd4c1ba83ab08ae 0x1d743af874f01d6))) (q (q (w 0x15fc1918413081e 0x1d8c13182730a8e 0x167418984f909ee 0x20c42fe86cf0b46) (w 0x148428d86e50ce2 0x1d843b3837905be 0x16cc2da85af0eca 0x1d6416b80170ea6)) (q (w 0x18b428b851885af 0x16bc3b287610ece 0x5c3ac85b30b6a 0xde6435801686eb) (w 0x7a42c185990515 0xde416b88250a36 0x5c2da876106ea 0x193c3b243758eb2)))))) (q (q (q (q (q (w 0x5a1bac01706ea 0x5e1ba85a71032 0x15f41bac1ad0b3d 0xe4c2b343798512) (w 0x115423c43ab8b0a 0x146e19d85148a2f 0x27da297c2e30965 0xfe22b3c5530aa2)) (q (w 0x117c32d457f81ea 0x9404e800e8b3b 0x18b622f84d28bfb 0xfea327c2670b29) (w 0x127c4fb467185e2 0x23c0fe46a9893a 0x3dc07d85be8dcb 0x1d3e19e86de8e9b))) (q (q (w 0x14f231bc4550c6d 0x72a1c5c3930716 0x6840e7439383be 0xbc425f41cd839a) (w 0x132c18b83008ea7 0x1b541b3475d89a6 0x1b560f3899a86cf 0x1d7e04282e712f5)) (q (w 0x1d860d481ad0b45 0x25aa3b1c56d0b1d 0x27c12d4767937e 0x3d446c481784be) (w 0x209604788529033 0x99c46c86111251 0x215e0fb85309063 0x17f61da85fd0779)))) (q (q (q (w 0x246a2fcc5f90381 0xd3242dc92d030a 0x8142a2434d8626 0x220e1b9854490d7) (w 0x148a450c37310d5 0x5a424748cd834e 0x1e2c0c287dc91a7 0x22d645a825491b7)) (q (w 0x238a479c8f304a5 0x110247dc15d02aa 0x16842cf88ff863a 0x249e0fb85329237) (w 0x882499c8970379 0x119c471494b83ee 0x7a41ac494d852e 0xb8c16d83bc929f))) (q (q (w 0x256e0ad845892a7 0x70a4aec4f7086d 0x8c24748f391e6 0x124428849618042) (w 0x7c4132825292d3 0x25fe26b859092f7 0x130e26184070b51 0x13ac4c0c2730b3d)) (q (w 0x14fc29e80a3040a 0xc5c26949878ab6 0xaec19643178996 0x264619f85149317) (w 0x22524c9c5f50385 0xcfc375489582b6 0x266617184ae932b 0xfa24cfc0c30745))))) (q (q (q (q (w 0x34401543e9848a 0x194c432832f00c2 0xae1e082bb0742 0x2194068c0710655) (w 0x56c19d82210c12 0x1dbc3aa87c10f72 0x19aa015c2350056 0x1ddc38680b9111e)) (q (w 0xac05cc7bd0fb6 0x16a400784ff02d6 0x7bc175840705fe 0x28c11a8353053a) (w 0xb5e48e82d68057 0x874230842b073d 0x1dcc3c085b50676 0x1cec3b587750ef6))) (q (q (w 0x1834432866505ae 0xe8432b86531126 0x1ee210ec3c10576 0x2e410e87050276) (w 0xac1b185a709fe 0xb3416c83e505ca 0x12d41f6837307d2 0xd4c0f789870a56)) (q (w 0x161410282350716 0x14fc29e80a31332 0x2e609d87068057 0x107c10ec13b0e2d) (w 0x16d419d84530172 0x201c2d7888085cb 0x16b444042ff85ca 0x218c17f87df0fca)))) (q (q (q (w 0xf0416b860b0b86 0xfe4075837a85af 0x107c172866510da 0x1dec3b9878105cb) (w 0x1fe217fc2050ee2 0x1f343ed87f305ca 0x16a427f82ff05ae 0xac17b83e10752)) (q (w 0x26642c28235040a 0x28c1a981ef130e 0xe2c1e0853f0a7a 0x1e4c07687308057) (w 0xbdc203808a85af 0x14f436984fd0752 0x812015c02b0716 0xea417b840706c6))) (q (q (w 0xe2c01589bb09ee 0xae29f853d0146 0x22e27b84e70995 0xb9612f804f0601) (w 0xdc426581b109a6 0x8140cb83170566 0x14f414e853f0146 0x14f426182f685ff)) (q (w 0xe7c1b982e4873f 0x132c0d882ff055e 0x8140cb831709a6 0xbfe29f853d0146) (w 0x49a1cfc245019d 0xc42681130152 0x6c412f843f073e 0x9bc0da439f840a))))))) (q (q (w 0xabc1568987073e 0x24e44a9837305b6 0x8140cb808b09fa 0x14f414e80a30b0e) (w 0x169c01585830a7e 0xb9426841b585fe 0xb960cb81ad0352 0x6cc26880470601)) (w 0xab41b982e5036a 0x22c17f84fd1272 0x14f40518205032e 0x23c02b0a7e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(11,1425454),(21,75264635376622553622323382),(29,183632065593358),(35,75264635376622553622306998),(43,86321998758027),(54,499769),(69,132506923581610),(74,14832328853),(76,9335137998014409965762),(85,116560246309013),(92,119856968769626),(94,1540294300318351379),(96,133606435250378),(100,1071983720075436198),(104,183623811153967),(107,139100771664026),(127,73753441131996094210474075),(135,76473524199153047258488986),(140,136354877939814),(166,601710798886883559748635672770),(167,1819509228529057826),(171,13208413748962376736809),(176,8523395679932774531207),(186,76473450479736795956920521),(191,127243279689435022388150280),(196,9187550532427432255689),(197,1342104577880973322),(198,1342130966160039946),(230,130853629116558),(235,576511335945879578),(254,34458075451054643992657938),(260,8929070911221921112234),(270,138548666663009),(276,837771247530205330),(289,616566985868164856487181926553),(304,12550815898),(309,42041764581562445830645806811143749820),(327,12617973809),(336,4722929499351238410332),(337,139104597450940),(338,1630361895557636173),(352,100957333674372041076719688),(356,117661167575174),(357,126457260597382),(359,4722780864068645773341),(361,16979828793),(362,916177787583101432530488442964),(363,1080966175620202523),(379,9003105606939157643476),(381,846779545692643467),(382,1139532215182966941),(383,9003105613537368359094),(384,119860459298954),(385,128656552321162),(386,128657491845258),(391,16174743697),(395,1071985919098724522),(401,73148203431966121018425546),(403,6369280803736230665563365718851643),(409,8523395679932775022793),(410,13577380167729594302541),(417,930969599633468180381940777009),(422,114912589840528),(426,15973703895),(428,12550865072),(431,1139544311555875029),(432,9187564044324886380738),(433,1071985919098699963),(434,12470404365078758055954),(435,4192714342501109059612010883309064809450373186),(436,12470512453668838203410),(439,999917329071677587),(442,139104597016753),(444,1139547610560299185),(445,15772115098),(446,1089990970819895442),(447,111225898334040836526440525),(451,4237315833064303522959802078134545244209348674),(453,133605831155925),(457,1085498363825438862),(469,9298280542513307263160),(475,916142732571723780765325877298),(482,1504258906229702730),(485,9335169527061703000269),(492,1121515618656944322),(499,1085498367852282001),(503,1094477526137757862),(504,1085498367650144305),(505,1414224295265525810),(507,13208337187768711651403),(532,995415927595483293),(536,576522881220706392),(539,130857656139978),(545,138553297944732),(546,15089887045796080451618),(547,8781695141208057626798),(552,16174776465),(556,194620672491619),(557,194621209362531),(558,194621209395299),(561,16242229475),(568,71939646596776410427867330),(592,1121515617918664857),(593,13282196226605859799080),(608,1507485),(610,1950088878576943126),(611,16711549081),(623,1540267),(624,1639378441600868428),(628,130857656139851),(641,1080992568866226350),(651,1612413468148555814),(652,139104396050640),(653,13577380161131920498736),(656,121510599205058),(662,16711647385),(663,136355549880537),(682,1121529913046393045),(683,13724936101522781667380),(684,13724936103172250435636),(691,20771641895413477735266988153133924386),(696,136904768684185),(703,12765561280206010277917),(718,614091710584599346372348018886),(722,3539072),(731,14351864145614343323654),(732,316950433269073898775002185808),(733,1747451634491129890),(734,14942159955973048975366),(735,15089733908562725388294),(736,1842027226665910306),(737,3449143),(738,3481969),(739,3514655),(740,3547451),(741,3383424),(744,2580767),(745,2547999),(746,851282044666724406),(747,3547423),(749,1805998429646946338),(750,14499591248083033849922),(751,3187043),(752,8228094636420488282251),(753,1094503917638443206),(754,136901815566489),(755,911200341589544677946864574544),(756,9335124487216131956941),(757,1089974476467519658),(758,3350827),(759,3023151),(761,1400645325454360590),(762,2482304),(763,2744623),(764,316946806048744545341571121166),(766,67103352950434546278785162),(767,171),(768,14020088512500382261301),(769,3088695),(771,1974460),(774,3547447),(776,3121467),(777,2580608),(779,1562782060006162458),(780,13872496542762679066649),(781,133056947904739),(784,15705358563),(785,999917878962176135),(786,282281160255261593010564563010),(787,3318099),(788,14942313105852063088706),(789,1080944184179867760),(790,8966189605742276329642),(791,101167352135815),(792,139104597401788),(794,702641815480746012),(795,1071983718195601507),(796,284756435538809090376894529542),(797,3039360),(798,576493741612089370),(799,2941263),(800,129205234262194),(801,3514703),(802,3187027),(803,1094503914685292727),(804,1053922586415644778),(806,139104060407965),(807,114852675792881974466011165),(808,576493741612023834),(810,3514711),(812,71939646596776410226426050),(813,74962256325246109491986630),(815,3514715),(817,657604719695413264),(819,136904768684215),(820,111225898334040836727963745),(824,1558304301117038618),(825,931042135440921994812029796393),(826,67103463572353292891824282),(830,1288079525166628878),(831,114852675792889122835365948),(832,995415378108162204),(833,3383659),(834,3416427),(835,2974043),(838,16711647415),(839,139104060407985),(841,576527276448301081),(843,14020628948305098670140),(844,1441849),(845,3022976),(846,136905573990583),(847,1540241),(848,1507377),(849,3039535),(850,3449203),(852,20771641885508748347590385332159676450),(853,1540347081171599447),(854,576511335945814075),(857,1558304301049856059),(859,1941680),(860,102261024579611),(861,2842752),(862,1121530461929537689),(863,576519582350270546),(864,8892402621749313249456),(866,576509136654090295),(867,16980541660),(869,1103514963975757970),(870,136355885326525),(871,1139547611231781084),(872,1121530463137759433),(873,15772475614),(874,1286289),(875,2454431560583631633390943951290402),(878,74962256325246109492125894),(882,34458075451054643992657947),(894,15200693644017212915800),(909,12618090910408166268950),(913,576529479565541436),(924,73449401725068866288173190),(934,15089733922307694616582),(935,819734303528853558),(937,1630361895557619754),(941,11437373169657520111641),(942,8781708649257623699594),(943,8597119583838369095820),(944,16980345009),(945,940873120095347690419899826265),(947,896342341883292443312474710090),(950,819735405792378934),(976,981864992377716826),(981,4722929494952654798896),(1031,783705507583754289),(1032,1504264404458881094),(1033,196819561537603),(1034,196819561537571),(1035,103366643761299),(1036,94905289007702009469853725),(1037,2941231),(1038,1117019159009239136),(1039,1117019161626460249),(1040,1117024659184681049),(1041,3449209),(1042,17780452848007418070235588965379039238),(1043,977399330331181209),(1044,13577348635934796931113),(1045,1035947773545725979),(1046,4169401060405654667278),(1047,576527280542253112),(1048,2596457948433337581042625440620570),(1049,3481959),(1050,1914086473058533414),(1051,3088512),(1052,3023183),(1053,584374197285134641396436189324),(1054,307042076882518956593744773186),(1055,11142297321521979711530),(1056,1094478076094898346),(1057,8855419025868775497821),(1058,3506304),(1059,2351232),(1060,576491542320398358),(1061,130857723322563),(1062,67103316007406802958491783),(1063,11142315338119512449038),(1064,8965991420966902775942),(1065,2170465435547780508135207559380998),(1066,999917328803635350),(1067,13651113095330338922551),(1068,309521583996834513706558095408),(1069,2596457948433337526999429979430926),(1070,1121523864993988761),(1071,1139547611231568050),(1072,103914385932346),(1073,3514721),(1074,3481935),(1075,70374113460238),(1076,93693927983656080322551830),(1077,8966135548799832473746),(1079,3416379),(1080,3121499),(1081,1134987379708313724),(1082,80273610948704),(1083,837749804301860922),(1084,1548472),(1085,184),(1086,1499289),(1087,247613398103517356856889901090),(1088,3440768),(1089,1094498968963571890),(1090,2072796),(1091,3481903),(1092,107214867234971),(1093,122060556427459),(1094,1414228693312036890),(1096,3449175),(1098,4722830383871055749134),(1099,3547439),(1100,1071953480082636939),(1101,1540271),(1102,2072751),(1103,1139532216458084546),(1104,73450582456316567458594962),(1105,3416445),(1106,14315123807345938333762),(1107,2072752),(1108,1139547611231617208),(1109,12550865074),(1110,103366643826827),(1111,122060220686486),(1112,8781713157803979792559),(1113,69521425955105635693035714),(1114,18136064262251954405949466),(1115,1139547611231699122),(1116,1094504467595583658),(1117,3383631),(1118,133605831188693),(1119,3416411),(1120,9298280537558256320614),(1121,16644055165),(1122,16644964481),(1123,136351656714294),(1124,8322285614),(1125,2072817),(1126,1085498367650693291),(1127,9150670558927857172656),(1128,1035930179346415643),(1129,71939609680754869359984774),(1130,1135026963334561885),(1131,130857655943357),(1132,94905289007684416478355482),(1133,1053944573828915243),(1134,67103463635411935287623830),(1135,8486484158686758821927),(1136,2028448957264014187361744988487686),(1137,247607957051741242705001398278),(1138,133605831123122),(1139,13873000952519625441336),(1140,114852675792886373586575389),(1141,3416435),(1142,11142315338119445266446),(1143,13651153631026661179442),(1144,8855491064220957352039),(1145,18136064235225958058344462),(1146,9150422825756194070571),(1147,1071985919098314891),(1148,9335137999664885547178),(1149,2089335797133173826437219128328202),(1150,139104597278781),(1151,1067474622353146012),(1152,13651108582383788974135),(1153,67103316034431699526033555),(1154,7969930299079226622057),(1155,1526775252749975586),(1156,3481963),(1157,32644945066126123295129626),(1158,130854568714382),(1159,11585073225236054728730),(1160,13355929156954310008879),(1161,2974007),(1162,16175128798),(1163,139102986403949),(1164,1950091627960090666),(1165,9335151499467107565724),(1167,1085498367650955373),(1168,1139545411738575036),(1169,122060489121946),(1170,74962293209729256948105416),(1171,13651113095329265180727),(1172,114852675792884724251983932),(1173,7627077366491404415415201427030088),(1174,111225898334040836727767088),(1175,3449191),(1176,995414828352340162),(1177,1950085030084952102),(1178,576522881959002192),(1179,113643749955257344492765209),(1180,9187577558973267247304),(1181,237),(1182,131406874820783),(1183,2028404386284037923460473700827142),(1184,2973824),(1185,136352059801752),(1186,1094477526070509718),(1187,136905573728361),(1188,12550750362),(1189,11437499272096421175334),(1190,29922832677008415867879430),(1191,16174768312),(1192,8966135555399117086874),(1194,999919527894032538),(1195,1094498968359362743),(1196,4722929499351238246456),(1197,13060772240176380764199),(1198,132506923581642),(1199,563003285842837578),(1200,1071983720074961031),(1201,1099011915513651410),(1202,70730351792736862400512194),(1203,1396163716999209010),(1204,13577853047339735679024),(1205,13356005721448725102666),(1206,4722780864068108902429),(1207,3473536),(1208,4722911482203815600216),(1209,1558304301117038621),(1210,3948044635120968810538),(1211,8523269556600267137170),(1212,85772108693528),(1213,11585118260682304167978),(1214,12765709902292852490266),(1215,114852675792886373922201660),(1216,139104597409979),(1217,1099011914909311159),(1218,1035929081647349934),(1219,9335174031210683580598),(1220,2744448),(1221,1504258906229702670),(1222,1414180314733232170),(1223,2039961),(1224,13577380161131920097297),(1225,576486593645559822),(1226,79172421288017),(1227,13577380161132188991585),(1229,1441949),(1230,16980050077),(1231,1540279456911474743),(1232,3408000),(1233,1558296054712582203),(1234,3121280),(1235,576529479565672508),(1237,576493191252230170),(1238,12550865053),(1239,576529479565672540),(1240,15052993570294320398402),(1241,1558314197728321565),(1242,576517383058546743),(1244,576527279736946744),(1245,16175161566),(1246,13208413754460270772294),(1248,9298276039463033012434),(1249,1085494518957662409),(1250,9298276039462093471922),(1251,70374113493006),(1253,134156727500883),(1256,111838699131638170830815282),(1258,16980476124),(1259,1441853),(1262,950329897300754523),(1263,12617908281),(1266,873790146729861258),(1267,1085498367919333552),(1268,247615514129584100224161562642),(1269,13318999627365622546498),(1270,13318846477486608433158),(1275,20771479616325677961960456857401491490),(1276,1507389),(1277,1532080),(1278,1974459),(1279,576517382991380494),(1283,1085498367852478640),(1284,12617965721),(1285,1540145),(1286,14020354228727829135452),(1289,1085498367919390909),(1292,183628039012422),(1295,2312442308819152052944432278290450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570486,get4 s2570486 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570486 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdea0dac33b0655 0xb960518205081a 0x13421cfc5b5132d 0x11c17b82e51276) (w 0xbfc27e8939055e 0xac10281970116 0xae29f853d0146 0x11e26581b104bd)) (q (w 0x722172c9190b49 0x14040b742f78346 0x27920e3c1cb038e 0xbfe0e581c90092) (w 0x63c1f2c25f102e 0x167c1ca856487d3 0x23942b4440d8b46 0x13ec0e444618a7e))) (q (q (w 0x182e01a80e08987 0x123a32bc0c90591 0xad4247466b88be 0x223e13b85ea90db) (w 0x3822b2c9210ac9 0x13ac26548938062 0x16a248cc4ff0326 0x15942b1491d89fe)) (q (w 0x107c21087368ac7 0x248649e853e8acb 0x116a49dc4e30a45 0x265e2e089538cde) (w 0xcba4ccc2f10651 0x13f424649a9856a 0x1c9c21687d6936f 0x13e431049bf8aca)))) (q (q (q (w 0x156c2cf49c989ee 0x272e2a389ca939b 0x110246ac9bf11a9 0xe5417e831b113e) (w 0x274e0c9808a939f 0xd3e1a782ad06a1 0x168a1a8c4930a21 0x148a4e7c59f139e)) (q (w 0x271a4ecc4a509f2 0x13e425849db85e2 0x19c2258c5250a52 0xaca4f0c9a1117e) (w 0x135c49a49e38692 0x160429749358b5a 0x16060c284ba8a5f 0x279617182d90bc5))) (q (q (w 0x4522fbc5f70381 0x16cc40649ef809e 0x25ba4f8c8c30fca 0x12ca41ac457106a) (w 0xf3438449f385c2 0xf243f149f5878e 0x1c121e4c9f50e2a 0x11ea500c7b907aa)) (q (w 0x28043e24a038576 0x1a5428743c98792 0xed416d88b2940b 0x76c13e828685b7) (w 0x8b404d820a941f 0xb2c1dd422d8462 0xb2e28085a88463 0xd2508c2451359))))) (q (q (q (q (w 0x1c40984a1585ba 0x119614f8464942f 0x22c249ec29f1279 0x27d450048b189fe) (w 0x24b62d6892c93eb 0x24a233fc5ab0cfd 0x13dc49d49298b5a 0x25360a5894c9277)) (q (w 0x2592426c0071099 0xa5450f49659116 0x19a62da86689403 0x25c2418c5ad1061) (w 0x16ac4ac49718b62 0x16e62d685b892b3 0x19ca218c5b50861 0x11ac4fb46738b62))) (q (q (w 0x1aa623486a893ef 0x23ea2b3c46b0acd 0x11a436b48fb828a 0x132c02883008daf) (w 0x16b419a40518992 0x53627e814c866b 0x216a2cec4fd0b39 0xa74135485b8b5a)) (q (w 0xd66123835884d7 0x286e3f281370e6d 0x44600180050221 0x117250ec45708f1) (w 0x140b64a1f8cde 0x2842a2416d8416 0x18fe31f832c8417 0x288624580c90965)))) (q (q (q (w 0x2032511c2eb0369 0x2022512c7f90926 0x123a513c7f50926 0x15243e346578cae) (w 0x7fc2304a298f86 0x1a1e34384be9457 0xa8a516c4f10b45 0x96a151c4f10ac6)) (q (w 0x124c4c84563834e 0x1cd421287d49323 0x97c0278112945f 0x124c2ba4a31902e) (w 0xa7c14d83629467 0x28d61b9853c86c7 0x1346267861b09a1 0xefc45782d91261))) (q (q (w 0xb7c2c4461b8772 0x6b420642df85c2 0x22be0d684ca85c3 0x19fa498c0cb045d) (w 0x164a51bc5ab134a 0x1b0c4e5c3f91396 0x28e642285cb0cbe 0xb2251dc1f70445)) (q (w 0x18ec2994a3d8892 0x28fe033884e8c77 0x3b43934a41910e 0x14c435181bc9487) (w 0x291644b884e8d47 0x1f22485c1851215 0x3f45214a4785e2 0x160448982209487)))))) (q (q (q (q (q (w 0x244e0fb845702b6 0x27aa524c27304b5 0x5ec251830d070a 0x12fc29a853105a2) (w 0x244c0de847908fa 0x20cc4438457030a 0x181447586091212 0x18160ad81f70442)) (q (w 0x244e06180b30e09 0x244c37f80b50edd 0x4e409d86ea816b 0x244e0ad894a8dff) (w 0x27ae26a82eb0979 0x1692525c071109d 0x29360ad89339266 0x1042522ca450b49))) (q (q (w 0x11241b989550c36 0x25562d6896e8c37 0x293e15d8071065d 0x238a528c0c30449) (w 0xf60e081bd007a 0x294e04481f5044d 0x11b40b98215029d 0x19f6038867c82e7)) (q (w 0x1ee252ac0690b79 0x70252bc4490186 0xd744934a5982a6 0x15d4239894a924f) (w 0x172c2d286b50c1a 0x297626b858094b7 0xa2a52fc0090409 0xaac4e04a6183c2)))) (q (q (q (w 0x2102531c29f053a 0x1502532c26f032a 0xcfc3d54a6783fe 0x185c1fd433f8b5a) (w 0x20de41b85748c2f 0xdfa534c4270c51 0xcec49643418682 0x26c21bfc5cb0d2a)) (q (w 0x29a2496c42b084e 0x1d8c2294a698856 0x8e411b85c08ec7 0x1f0c514885694d7) (w 0x29b607e836490af 0x20f2537c0fd0f6d 0x258416443118622 0xd92538c0c9091e))) (q (q (w 0x29ac4d84907920e 0x29d607d85b694e7 0x18f253bc0ed0e49 0x5441134a6f94de) (w 0x165425b83fa94f3 0x228c45f89ca94f7 0x29f627d85a89397 0x1c9453fc1db1335)) (q (w 0x17440984a81826e 0x1ee2541c2570ba3 0x9ec3924a819502 0x2a1e05f85b6950b) (w 0x13c42d189e705f9 0x239e2a388e69513 0x5ba545c1ab0239 0xf244174a8d8042))))) (q (q (q (q (w 0x9361268848951f 0x1562548c17b0ae9 0x3ac1db4559870a 0x29bc4d0863d11d6) (w 0x2a4e08089aa876f 0x18f254ac55b0b41 0x135434b4a9783ee 0x18f234bc8b90056)) (q (w 0x169430681f514a6 0x19b422e815694a7 0x2a662db85bd0b76 0x14c234bc45f0d2d) (w 0x19bc0a784590a9e 0x54c04485bf0b7a 0x7dc4a58a3b02b2 0x2a763af85289537))) (q (q (w 0x2fc54fc23911c5 0x117c2304aa18176 0x70c0f7815b0f7a 0x2fc54c4aa384a6) (w 0x2a660f882510262 0x88405f8237153d 0x56c5298a99044e 0x169430688450b8e)) (q (w 0x2a660c18881125e 0x1354195844f0b29 0x13f431688b905d6 0x2a8c0c08a990f7a) (w 0x1cfc3dd879b00e2 0x190c3e287550ede 0x16942e48897108a 0x1ee42d785cb0d86)))) (q (q (q (w 0x113e25a852b0f8e 0x6fc2cac1d11335 0x882316ca810eaa 0x16ec54cc23902a6) (w 0x4c405d80bf0b6e 0x18b40c1824f0496 0x99c132872500e2 0x1cfc3dd879b089e)) (q (w 0x1f1454087550ede 0x183444b88450b8e 0x1f1c3dc85af0b4a 0x54c471444f8f0e) (w 0x3ec03881c302b2 0x1e6c12b80f70c5b 0x6144bd873f0f76 0x6f254fc7c70f7e))) (q (q (w 0x2a8e13181851416 0x2a9607b81f51355 0x169444b8595109d 0x2a9e13387250b5e) (w 0x16dc2dd81531545 0x2a94553806900d6 0x1efc0c2897b153e 0x1cfc3dd879b089e)) (q (w 0x225c54087550ede 0x1ee42d785a50b92 0x89a227c7870f8e 0x2a8e0e18a9f825e) (w 0x2a8c0ac81531299 0x25ec55289ab01f6 0x16942e4860d112e 0xedc2d384ca954f))))))) (q (q (q (q (q (q (w 0x28dc2c8841909aa 0x25321dbc5cb0d86 0x89c11c80bb017e 0x1694306815b14b6) (w 0x54c4a5423983ee 0x11643378a6b0b82 0x12d41db82650472 0x1694306873f0f76)) (q (w 0x2a9c0c1818108aa 0x6143df423983ee 0x215c0fb8aa70472 0x1a9422787c31452) (w 0x1d543b787c51102 0x1ee42d787871502 0x1e6c31642398f8e 0x4c21dbc73f0f76))) (q (q (w 0x26ac03881c3043e 0x2a945408755076e 0x25ec44b88450b8e 0x1dbc2d785a50b92) (w 0x29d210fc7870f8e 0x174412c43b781ee 0x4dc5428284889f 0x1c140e882450f72)) (q (w 0x169444b813b0382 0x1c43dc85af02b6 0x6043b786970f7a 0x172c36181850f7e) (w 0x29622e8c7b90b5e 0x16dc14285bb03a2 0x1c1405d80bf048a 0x1eec3cd813b0262)))) (q (q (q (w 0x99412780710e7e 0x225c2e8862d84c6 0x1dbc42285a50b8e 0x87c0c187c70b5e) (w 0x2a043aa87870f72 0x54c1db85ba843f 0x26ac4bd8aa302b2 0x16942e4860d112e)) (q (w 0x225c2ca81c08ba3 0x172448780ed0e4a 0x5cc4e845958b4a 0x2a6c3a685bd0cde) (w 0x1c42ca815b02b2 0x1724306890f01ee 0x60c44086a50b4a 0x16bc0fb85d1030a))) (q (q (w 0x18b43cd87bb0e7e 0x171c44b85d10306 0x1f0c0fb88450b4a 0x1ee42d78239043e) (w 0x1dbc39f87bb0f36 0x1e1c3e38a810eaa 0x8e605d8a86843f 0x24fa2cac45d08f1)) (q (w 0x18b60c1815902a6 0xb9234bc3d308a5 0x13142d242e5830a 0x215e0e98566898b) (w 0x24fc2df8a1f02ad 0x7bc172497b83ea 0x11544c388b70f7e 0x156c2c2849108f2))))) (q (q (q (q (w 0x1dbc440892f02b6 0x274649d87c08b0b 0x156629885590a69 0x177c50fc6b108b2) (w 0x261a52cc5bb0b82 0x1a449f498788be 0x14fc473848a94b7 0x2a4a473c4fd08be)) (q (w 0x2341b285bd0306 0x23ac29885350a96 0x245a2a5c6271342 0x10c3db84bd0872) (w 0x9fc53b41018202 0x89411a8917850e 0x6f40e181d1025e 0x2a160ad8a7584ae))) (q (q (w 0x744248849313a1 0x4c00c81c108f6 0x7040e8893a88f7 0x124424980150f82) (w 0x19bc22e847908fa 0x25ec23d822514d6 0x1e6c3df8a850306 0x560ad873f0f76)) (q (w 0x238a4bdc18514e9 0x89c0c1823708f6 0x1e6c1298a990442 0x11ee0ad873f0f76) (w 0x1efc23d81f70029 0x225c306892f12f6 0x16944408a5310de 0x22e200ac15b1342)))) (q (q (q (w 0x1efc53a818109d6 0x2684437889712f6 0x543de85a50c1a 0x74448b447b8b66) (w 0x89c11a812f0382 0x9fc080893e91c7 0x239c12b87bf14ee 0x1e6c0f7821b0c5a)) (q (w 0x5443de873f0f76 0x1f0248bc15302b2 0x23e426a84910a22 0x13f422f88b90916) (w 0x1efc0c081b911f3 0x54448b82e504a6 0x21bc00a87bd08f6 0x220441189a10d0a))) (q (q (w 0x11ee2d985cb0d2a 0x238e0fb88e31295 0x53c22c854d0a61 0x3dc2de49178cda) (w 0x60c4718159122e 0x243c17282531532 0x183423d87c303ee 0x169443788eb112e)) (q (w 0x1eec3cd80151342 0x1d543b787870e7e 0x1f142d9821f1502 0x7a449d40158f72) (w 0x11ee24884930f82 0x24fa471c1d10381 0x1e6c11280690026 0x1d5249dc73f0f76)))))) (q (q (q (q (q (w 0x1e6c0e18a5b00de 0x1dbc3c3873f0f76 0x1882037ca810eaa 0x7bc4e688b709d6) (w 0x161411a822104fa 0x1694306815b08de 0x166c14345858ede 0x134426985a70826)) (q (w 0x7040e88a6f1446 0x4bc11a87bf0302 0xb94129822701d6 0x118c0fb890f1296) (w 0x225c30685850f86 0x26842d2864310de 0x1dbc237815b108a 0x161646587c10b6a))) (q (q (w 0x9f42c084d51399 0x28c102459b88aa 0x166c4bdc53d121f 0x7bc12986151212) (w 0x261c3df81850ab6 0x2a043aa8787043e 0x22dc4a0859a93a3 0x16d44c387bf13a2)) (q (w 0x16143de88cb0f82 0x2a043aa821f0f72 0x241a4a0c0150f0e 0x14c429a8215070a) (w 0xfb451184d308aa 0x4bc0e081d314de 0x1eec4a58a53044e 0x2114321863d0e7e)))) (q (q (q (w 0x1694306889711d6 0x94c0c082e50f7e 0x7dc2da89a110de 0x18c613e863089a7) (w 0x1efc22a85310a8e 0x122c26a8968920f 0x5440dc89070996 0x94c27e818109a6)) (q (w 0x21bc47586950f7e 0x7dc4d085cb05ca 0x16143de89410f86 0x2a043aa876f0f0e) (w 0x5446587c10b6a 0x295200ac7b9043e 0xf3c2ab406b80d6 0x16f42ba85790d5e))) (q (q (w 0x4c49d806902f6 0x6f40e889df044a 0x7c40fa824b0386 0x98c2c5873f0f36) (w 0x1ee43e285b30a56 0x1652034c15b1046 0x11ee29584b508f6 0x122e4d5812f0385)) (q (w 0x19bc23d87bf030a 0x1a4110822714d6 0x220444b860d125e 0x1eec3e285b30b4a) (w 0x1a60ad87b90e7e 0x188423dc97b116d 0x1a42ad89cd09d6 0x54131821f0f0e))))) (q (q (q (q (w 0x2a043aa876f08de 0x169444b848a80d3 0x122c0c182388917 0x89c54c82370b76) (w 0x1694306894b09a7 0x1eec3cd87c50b66 0x146a2abc1f70e7e 0x2bc11e45858b6a)) (q (w 0x125c2ed803d0c1e 0x56c0e080130b0a 0x89c11a828f0426 0x225c30686951296) (w 0x1f042da85a50b96 0x7dc2ab856b1196 0x1e6c0ad80690f86 0x1dbc3c3873f0f76))) (q (q (w 0x1ee410f8a810eaa 0x1ba01ec01504c6 0x14fc2a3857502f6 0x7bc440882308be) (w 0x225c5408755037a 0x151c54840698b4a 0x135401f859f127e 0x19b2037c581097e)) (q (w 0x1bc057c45b00d6 0x89400980690f7e 0x70c0de81d113be 0x1eec3cd81f50496) (w 0x268434282630e7e 0x225c44088230c1a 0x1f0c3e285b30b4a 0x5401e87bd0aae)))) (q (q (q (w 0x1dbc54087550f72 0x882009c21f0f0e 0x1eec3cd801309a6 0x2a043aa876f0e7e) (w 0x1f142d985a50c1a 0xd0a009c7870f72 0x167c270884f0a8e 0x12fc26a830d007e)) (q (w 0x177c348845b0b02 0x1efc49f85bb0b82 0x7c4125821b11ce 0x1cfc3dd879b03de) (w 0x5443de82630b16 0xfe295815302b2 0x227c159855f0b41 0x32407e87b70bd2))) (q (q (w 0x1a63ce84fd08be 0x1a442ba850b09c1 0x10c2cf85bf0a8e 0x160425f84d5061a) (w 0x404392406f8b16 0x254c03740f381e6 0x4bc044884f0b7e 0x3cc39f879b0446)) (q (w 0x3c4136406f84c6 0x1b403740f18c3a 0x98c4d580690f7e 0x225c4d086850f7a) (w 0x220441185a50c1a 0x23e43df40698a56 0x1a40c081850372 0x268434287bd007e)))))))) (q (q (q (q (q (q (q (w 0x220441185a5112e 0x5640a885cb0d2a 0x245c07d85bc807f 0x1cfc3dd879b0112) (w 0x7dc4d589a111d6 0x1b412640698b66 0x7dc4d584b500d2 0xf3c53640698b66)) (q (w 0x16ec10b882f0a66 0x2242df85b70c96 0x1cfc3dd879b1476 0x169430689a111d6) (w 0x3cc03681f70b66 0x98c4d580690f7e 0x7dc2d989a10d0a 0x15342e040698f86))) (q (q (w 0x23422c85330cde 0x268447589170a96 0x6ec48b85bd0262 0x1a40c28183049e) (w 0x54c01f87c303ee 0x171c475801302b2 0x1f142d988451342 0x1e1c39f87bb0f36)) (q (w 0x87c54087550ede 0x4e01e80150f72 0x261c45b859b0f7d 0x1dbc0f781f70f86) (w 0x1efc2cd847a807f 0x1d543c389870ab6 0x1ef4009821f1502 0x19bc50f4069807a)))) (q (q (q (w 0x5e40be851a80df 0x122c0c2806f0b82 0x1eec11082270426 0x18344d088eb0e7e) (w 0x16d42e586950b4a 0x7442f280b48113 0x1d3205ac12f037e 0x2532080c73f0f36)) (q (w 0x156407985db01e2 0x84c08086b100de 0x1eec4d580b5049a 0x98c2c5876f0e7e) (w 0x169444b88eb0ad6 0x1ef44d08685007e 0x84c0468a3a80df 0x14cc22c866f0b7e))) (q (q (w 0x60c52c82170a62 0x5640a9806f030a 0xfc03487c30112 0x169434288eb0c1a) (w 0x1cfc3dd879b1342 0x542c5876f0f0e 0x1d5401e856b0f7a 0x232c3e085b51502)) (q (w 0x4e3dc821f0026 0x138c00ac4f70a49 0xfe03881c2807b 0x2a52034c8470261) (w 0x9f4296406f84fa 0x107c07e89ca8113 0x268a05ac0fd111a 0x6b426740f185e2))))) (q (q (q (q (w 0x13cc1b040f38342 0x278a080c5250a4e 0x5e6080812f868e 0x149a0dec18504a5) (w 0x12fa10dc4a70692 0x11da11ec9a10d0a 0xbc4488424b8572 0xc3613e869e849b)) (q (w 0xbea1a1c27d0511 0x173c08142fb8336 0xa541d340018002 0x117c18b41038522) (w 0xd2627684ce868f 0xd860d881a913b1 0x1bc21a4c1970691 0x1f7a23dc33d0676))) (q (q (w 0x107c391448b8b5a 0x63c0ee81ca89a7 0x1824443803e89c3 0x65c04544f3844e) (w 0x2a5447f89cc8a17 0x152e13b85628a37 0x69c363840304bd 0x69c104454d84ee)) (q (w 0x56c15d88348413 0x156613b8a2c8aaf 0x2aa2b1c0710659 0x1afc3d445858732) (w 0x262a2cdc2950f3e 0x18f22d0c15b0bee 0x61432845cf83de 0x11b423485728bcb)))) (q (q (q (w 0x17de12781be8bd3 0x152a2c4c4a50b11 0xa64244460f8412 0xf8c28d461d853e) (w 0x65412f43e39152 0xc0028112832b 0x146e13a81948227 0x1492348c3c712b1)) (q (w 0x39a1a6c9e7069a 0x1408a40e78782 0xd407446af8006 0x10cc053811e8d63) (w 0x1cfe47a87fe8867 0xa7c003829911a5 0x22b4317800e8eab 0xf9e2d383e68c5f))) (q (q (w 0x1e76084810510e9 0x21b22f9c5f3044d 0x291c25f832f08aa 0x11c412147b78b4e) (w 0x1eee2d38a7088e3 0x29323aec5a70eb9 0xcdc34b48478302 0xfec31c83f88d2f)) (q (w 0x21b60ad8a028c73 0x148c0d3820904b5 0xf1c2bc42098b4e 0x1d4e0c287528af3) (w 0x1f2c3a0879f10fd 0x1fac3d6887e911b 0x1b9432848ad8e92 0x169c0d184ca91cf)))))) (q (q (q (q (q (w 0x14f4487853e91f3 0xa7c14d895c91ff 0x12942d384708537 0xfce13183f288e3) (w 0x241e0ad8185007d 0x20a487c5a5112e 0x258400e815111c6 0x24462d388d3091e)) (q (w 0x90e23883e10485 0x5740bb89ed0945 0x20d423b82f5066e 0xaec527898b017a) (w 0x25bc419886508ae 0x23820bbc8811122 0xbbc19b815d06ae 0x2f441a83a105ea))) (q (q (w 0xaec1e38a4f1316 0x2204448896f10ca 0x57620085a2817b 0x70a19bc1851319) (w 0x10844b9425184a2 0x61434389a286af 0x1086438858e8803 0xcda238c1a10bd5)) (q (w 0x241c3fe44a383ee 0x163e3ca877d0fea 0x2872343c1370e3d 0x172419b487182b6) (w 0x115c17884bf0d16 0x13ca345c1f7030a 0x244c3f844f38186 0x12fa483c7910ef2)))) (q (q (q (w 0x6424d82f110a6 0x7e40f9878d0f2e 0x252c11284790522 0x170c0ad88350442) (w 0x26843428881125e 0x1d4c3b4401988ae 0x268434284570032 0x1e3c25187768033)) (q (w 0x170c2c789070032 0x225c4d0886f1102 0x112400940198b4a 0x8943c481f38186) (w 0x4a3a9c15b1296 0x1dfc0388449017a 0x1dc43ba873b0ed6 0x7cc51d40bd8ea6))) (q (q (w 0x2f43c787770f9a 0x225c00c858f120e 0x6644085a50b86 0x2f6139860f0819) (w 0x1f6c3c585c31225 0x6444087730fc2 0x231413e82a28033 0x8d412280bd0032)) (q (w 0x225205ec0170686 0xa340e881f380e2 0x89c061821e8687 0x1e443e781f70892) (w 0x11240bb821e881b 0x12fc178877100e2 0x1e040c2845714ba 0x1da439d876b0ef2))))) (q (q (q (q (w 0x15ac4d086850686 0x5de2d288970b1e 0x1fd40fb89f905c9 0xd0e3c787770fe2) (w 0x152420689f909a5 0x22042e187ff1002 0x12fc1fa85348c1f 0x1a940c281f71356)) (q (w 0xfd64d086851102 0x18e425f88250a61 0xbc411b856f083e 0x1cf43cb8799057e) (w 0x1a1445f86a507ea 0x20d416882911342 0x115c23c817d08d2 0x14d60ad8881125e))) (q (q (w 0x7dc0e18a9f1355 0x225c44085c3030a 0x112410f456f8b4a 0x14d42b787890aae) (w 0xfa29ac15b0c1e 0xbd410681fb11f6 0x115c2a484bf0a62 0x1de43bf8781030a)) (q (w 0x14d43b487750ed6 0x268434288810d4a 0x642c785a5112e 0x169444b834302ee) (w 0x5de09b872e807f 0x5da0fdc3ab0ae1 0x2204497815b143a 0x11244d9877085eb)))) (q (q (q (w 0x115c23b82bb0ede 0xbd43bc87810e3a 0x268445f8881125e 0xd0e09b872c85eb) (w 0x26cc3e942f585ea 0x22fc43687c30892 0x1ccc44089a1125e 0x1df43fa87fd1016)) (q (w 0x28440fd849105ea 0xd5c39b43ab802e 0x61c2df89b109b6 0x12e4048835b028e) (w 0xbc435f83fb097e 0x268434288bf057e 0x61e2b2829108ae 0xd6e0ad8835135a))) (q (q (w 0x23a43e083f11129 0x28a43e3849300e2 0x12442d387c50e4a 0x70c0fc885287e3) (w 0x164c038853104d2 0x1c9c4df849b0a92 0xfc422487d50fae 0x1b0c2348557057e)) (q (w 0x225c44086a50b96 0x20d414884570b4a 0xb441ad826982b6 0x11a44d6815b106a) (w 0x14c40f788aa857f 0xafc3bf87810a92 0x1a9417a83ab08ae 0xfc4d681771102))))))) (q (q (q (q (q (q (w 0x283215fc017017a 0x1fe43968549085a 0x172c36182bf0fee 0x2f401f89ad0756) (w 0x26cc39942bf802e 0xbd64d088bf135a 0x11243e183c71369 0x1ff440582f50fa6)) (q (w 0xafc3be88090fea 0x2f400b803f0756 0x27f44788574807f 0x1ffc3f888010a92) (w 0xa2a15fc5cb0d6a 0xd6e13882f588e2 0x11a441a82d1030d 0x2204497815b08f2))) (q (q (w 0x11e41ad826908ae 0x115c440892f02b6 0x8d41228019057e 0x61e00b80bd007e) (w 0x124424982090ef5 0x15242f585750342 0x61c3bf87810baa 0x91400c8249017a)) (q (w 0x172c35a803f046a 0x247c3f94187802e 0x276c0da89af0662 0x1f3403882f1083e) (w 0xf1c24887bd0892 0x1fe42a489590aea 0x219415f81870fee 0x169c2e5896f0d6a)))) (q (q (q (w 0x8d41228019017a 0x1f0a0c3c017007e 0x19c43e984490186 0x1ccc216826101d6) (w 0x88411281ef06b6 0x22044d085c3117e 0x1fd43fe880b02b6 0x91400c81870efa)) (q (w 0x2f400b803f046a 0x60413885ea8033 0x26cc25f878b0e52 0x1a143e48a4707ea) (w 0x1ee44d08449117e 0x1f6c3f2855708ae 0x643ee87730fc2 0x1e6200cc0bd002e))) (q (q (w 0x87a01fc7810d16 0xfc3eb844909e6 0x56c3cc818503ee 0x284450d403f8f02) (w 0x1fe44058801007e 0xa3201fc9f10b5e 0x19e444b807111c6 0x115c0fd849108f2)) (q (w 0x1dcc3f087db02b6 0x27c4122803f0fba 0x6600b80bd0032 0x4f4131869f0ddd) (w 0x1e440fb80fd0c7a 0x2674397403f8ef2 0x30c51d8137046a 0xfc3e784490026))))) (q (q (q (q (w 0x1e443bc88810b86 0xa2c12282e0817b 0x7ee13f81878512 0x7ec1ab84a30e3d) (w 0x268445f886f002e 0xd5c38e4209817a 0x268445f820903f6 0x10e44424209817a)) (q (w 0x744038884f0f12 0x292a134c27f0516 0xb94131828703a2 0xa8c51042bf83ee) (w 0x914131894b02a2 0x7dc15f82e5046a 0x11942d382690d0e 0x170c10480bd0032))) (q (q (w 0x5c2d288971102 0x9a409b871c85a3 0x225c10480bd05a2 0x28ea05ec0170b4a) (w 0x5a104c2bf046a 0x244437042698946 0xcac15a8331067a 0x5c1788071065e)) (q (w 0x225c4d0886f04d2 0x9a64b788650b4a 0x1e04178841f1345 0x22fc01f82690ed2) (w 0x2f400c84651342 0x7c07383a4807f 0x195c11a82b5004e 0x30c0a88a3b091e)))) (q (q (q (w 0x1f3c224821f081a 0x170c2d387910ef2 0x213a013c8811122 0x98c073c0711416) (w 0x5c0c281f704a6 0x169444b89a110de 0x914348879684d3 0x112410f887b046a)) (q (w 0x9c13487990f12 0x119400c80bd007e 0xcc4041874e843f 0x1eec15a801f065a) (w 0x7440a8848f0cae 0x1c422481bf0386 0x87c3b48771030a 0x25bc44b8865004e))) (q (q (w 0x119400b85a70b4a 0x9e01f80bd0032 0xbd201fc273030d 0x9e013808384de) (w 0x4dc0e8899b0e65 0x169444b8071109e 0x5c01387fd0f2a 0x268445f8356817b)) (q (w 0xd6c09b8732830f 0x1f82013c027017a 0x295c10440bd8946 0x170c3c580bd0f92) (w 0x225c4d0886f1102 0x1dcc00b87dd0b4a 0x9e04180270fc2 0x20e40088cb0ff5)))))) (q (q (q (q (q (w 0x1e4c07a81850c2d 0x232c1f687311086 0x172412c40bd802e 0x3f41ab81f70cc2) (w 0x1dfc3cb873511ea 0x7ec05e82630a5a 0x16cc2d7808305e2 0x217205ec0270b6a)) (q (w 0x2f44f888c1048a 0x6423783ed0896 0x2f601385b50b5e 0x30c4ce82d7089d) (w 0x1c40c281f70026 0x1dec3e887930892 0xa8a0fdc2451196 0x23f4541420984fe))) (q (q (w 0x1cd420a80ed0d96 0xf2c18182090222 0x195c44f8003000a 0x30c2f981510192) (w 0x1c40fb84490026 0x1f543d988c511ea 0x169c0fd877f0f2e 0x16cc2d78083002e)) (q (w 0x6401380bd0b6a 0x90c40340bd88ca 0x16bc2da87b513e2 0x2f446588028223) (w 0x6423285b50222 0x143406840bd804e 0x18544328909049a 0x61417880f504b2)))) (q (q (q (w 0x7ee076844e81a3 0x3443e48a5700e2 0x232c4ce87df0e52 0x3460fb8185048a) (w 0x24240e181510f6d 0xcdc30a888710ca 0x87e0c283ed00e2 0x1c410481fb0e51)) (q (w 0x231410f87c914ae 0x1f840fb818501a2 0x16b412187de81a3 0x3440fdc7e513e2) (w 0x1e943ee87730f16 0x642328017017a 0xfc08840bd804e 0x119400c80bd004e))) (q (q (w 0x1e9401f81fa81a3 0x6401380bd01a2 0x4dc393401988ca 0x1fec51987fe804f) (w 0x28cc3cb403f8fe2 0x1cc205ec78f0f26 0xbc40388357036a 0x25bc43289a1117e)) (q (w 0x1b840c286ee81a3 0x79c03881bf027a 0x225c13e828b03a2 0x1b6a088c0170b4a) (w 0x23120fdc137027a 0x22608888cb0112 0x8840ad86710f99 0x44433887708223))))) (q (q (q (q (w 0x1ad42e188bf007e 0x4462e588811342 0x5a4173802501c1 0x111c510852f0966) (w 0x7bc2a385390222 0x26040758403012a 0x6b44a484191492 0x9144fe88850342)) (q (w 0x169c144828b046a 0xf8a04ac273002e 0x4462ad89cd0a9a 0x25604480950031) (w 0x442104c2730c0d 0x82446282451422 0x640448273012a 0x2560f484c68113))) (q (q (w 0x203439a88190fa9 0x21bc2ba87970ffe 0x4462e589a10d6a 0x151c00288d3147a) (w 0x169c23088ff040a 0x812104c235002e 0x15041dd821f818a 0x9c0bb83c113ba)) (q (w 0x444332854708a6 0x112c46a82350b96 0x1cd407688d88223 0x15e4121c797101a) (w 0x268435a886f02ee 0x44422480130b96 0xcc4248820908fe 0x233c292852313ce)))) (q (q (q (w 0x7a4145827b0362 0x169c04a887b046a 0x4460448019002e 0x224088809513e1) (w 0x44609e86e0812b 0x201a104c1a9098d 0x49a126c5b50b5e 0x48a134c11d0806)) (q (w 0x8144e2840907fe 0x6ac13480a7014a 0x112c4cd84c10506 0xb5c52e8a1a814f) (w 0x5dc34381850ca2 0x93400b89a10d0a 0x21aa134c8ff08aa 0x1dc24680090c42))) (q (q (w 0x21400d81690592 0xac4259834b0102 0x9a42b4838f055e 0xa2c13181af0b4e) (w 0x29c0fd81e703f6 0x22404a898f0032 0x1e4c0c287fa814f 0x11d424687f084d3)) (q (w 0x144c28a84b70922 0xcac19682b504d2 0x21940e081bf02a2 0x16944b78695112e) (w 0x1c4151c5a70b96 0x266c0e881e708f6 0x34401342bf849a 0x29c22482bf02ee))))))))) (q (q (q (q (q (q (q (q (w 0x22404a824d002e 0x1bc2053c9fd012b 0x93437786f706fe 0xf041dd40d1827a) (w 0x7440f380d0857f 0x224053809513f6 0x1ca407686508113 0xa2c4cd89f104c6)) (q (w 0x7a404ac78b098e 0x29e3c581851196 0x273403388c50545 0x79c0d686eb132a) (w 0x1f7c45381d104fa 0x2654033885a81a3 0x7440f382a38dd6 0x1f7c06887e5012a))) (q (q (w 0x5c3c58185014e 0x6604487dd0032 0x19c2018a47138d 0x684375899501ae) (w 0x914462888503ce 0x232c13987df0512 0x203c19f4095914e 0xcfc37540a78dd6)) (q (w 0xa2c0e881e701a3 0x1f944fe87df04de 0x2243ee8017012a 0x8fc14640198032) (w 0x6643e80188113 0xa2204ac18511e5 0xb4611f82c984de 0x1fca09ac1350dd5)))) (q (q (q (w 0x1354289877b112a 0xad40c089b7099e 0xcac19681bf05d6 0x25bc32188970b8a) (w 0xb9e2d388450b4a 0x235a17ac47b00e2 0xc0e2d384e7069a 0x271a01dc03b11ad)) (q (w 0xcc4175833d80e2 0xa2c2d383e711ae 0xc0c145433f83da 0x5c12289f1067e) (w 0x7a400c887b1196 0xc4c019834a8607 0x271219fc08100f6 0xd2c2318407055e))) (q (q (w 0x27cc18989b70602 0x6c0118205010a 0x12c03b80050042 0x6bc46b88f9067e) (w 0x169c145827d0362 0x21ec12283030032 0xcf623d833c8037 0x4d4394433f918a)) (q (w 0x235c175833f026b 0xa2c00b85a704f6 0x91418180190036 0xcf400b401b90f6) (w 0x1f7c4ca89c6867b 0xbac03888c5067a 0x5c12281e701e6 0x169c00d887b0606))))) (q (q (q (q (w 0x9c4145401b8032 0xcf64fe801a8607 0xb9a164c2c90035 0x12b417a87df132a) (w 0x17ac45c807102d6 0x7440cb81ad03ce 0x91413788c50606 0x5c00d833d0592)) (q (w 0x3cc14542c98032 0x65c2d38a3105cf 0xbd420582e685eb 0x169c13782c906f6) (w 0x21e200cc01b0032 0x8fc1448019047e 0x16b44ff40198032 0x1ee43f287db132a))) (q (q (w 0x7ec09a401b8fbe 0xbd6137869e8593 0x4f409d81e70db1 0x4ec09b86f8867b) (w 0x6419e828a867f 0xf54406434b836e 0x9ec19f434d8e2e 0xd2e1a581b70032)) (q (w 0xd6e38b81330e6d 0xdfe09e813b0db1 0x7021d5c0670dd1 0x1f4437483ab03aa) (w 0x1c4409f87308757 0x48c1cb80a8827f 0x266c3974123823a 0x16a44e48a2a872f)))) (q (q (q (w 0xf9e137864687c7 0x15a4158839512c9 0xd140ea885a87e3 0x6ac09243f580c6) (w 0x2a2a1ffc27b050e 0x121c1df440384f6 0x1e6407e87d6880f 0x28ac24286208813)) (q (w 0x7fc11789450482 0x90e12187fe8817 0x103640389591005 0x10563cc81851001) (w 0x26e2206c40d1009 0x1634502442d8926 0x124c4b884310b96 0x137c420444f8676))) (q (q (w 0x3bc3c4447184e6 0x184c12140ef8e3e 0x1c3c1fa86d88487 0xfd638087170e22) (w 0x145223ac13d0db1 0xd16249834503aa 0x5b64c2816d0459 0x181a116c54912fd)) (q (w 0x1b541fa448784f6 0x8fc243834b0da6 0xb21fac13b10f6 0x74c0bf81c10022) (w 0x154c2e6814f02aa 0xd042ba85dd0c52 0x225c1e783d3068a 0x22044dc86950d6a)))))) (q (q (q (q (q (w 0x1c3424985cb0b4a 0x8d4243871107ea 0x1c5438186fb0e16 0x21ec11f87170482) (w 0x21ec11f833f0276 0x282436a84748023 0xcfc008813b04fe 0x135c4d7401190fa)) (q (w 0xcfc36a86d8805b 0x11820bfc13b027a 0x7fc1f785a9090a 0x44168817e8683) (w 0xdcc1f88a348023 0x904531800e87df 0x5ce0a2817287e3 0x86a1fac1090a35))) (q (q (w 0x16c41a8421b89f2 0x11d62d9869686a3 0xc421a2c5b10689 0x524316431188d6) (w 0x128e4918674890b 0x134a256c149127d 0x16cc3b144b78b5e 0xd9e2f483668983)) (q (w 0x5e2269c5ad0f55 0xa04544417983d6 0x2d62d780b483d7 0x1ba43ea83450fa1) (w 0x135c3ee42818f9a 0xa8e15187dc89b7 0x262a279ca4112dd 0x207403385151072)))) (q (q (q (w 0x1f7436989950fb6 0x1bac0db880f09e6 0x1b4c033801a89e7 0x14f200dc6eb1376) (w 0x1a6c1a8450d853a 0x424007435189ae 0x2892289c949102e 0x1c5228dc9b912b2)) (q (w 0x1c5a296c6f50272 0x4e436d452f8272 0x14be29786f68a6b 0x21ea29cc1330e61) (w 0x1f941e48959046a 0x14d21e4c7e30fc2 0x1bd229ac9790266 0x441e4454d8272))) (q (q (w 0x6a434643c990fa 0xf242abc241051a 0xf24170828a8793 0x1a322b7c3c904fa) (w 0xf261e4856f04fa 0xa8a2b7c1a11081 0x1f7c3c581e70036 0x265a00dc1d10fca)) (q (w 0x2974414860108ce 0x264438642a389ae 0x15bc00d45798db2 0x6e00883c90516) (w 0x8ca2b7c2a30fb9 0x6a119c5430d56 0xb943c5401b8c0e 0xb943fd45438fba))))) (q (q (q (q (w 0x40c3cd458d8f26 0x163e0d4801a8207 0x1c7c11f81330e01 0x163c146826f04f6) (w 0x27d442c45cd8036 0x17563ed87e30fba 0x11bc3f187430add 0x172c36186950baa)) (q (w 0x14ac00889a10d0a 0x173413d835b046a 0x163c146823f0792 0xb5c12b456f8036) (w 0x98c13d856f04d2 0x9bc2e689a110de 0x119c0fe42d78036 0x95c52e8601011e))) (q (q (w 0x119e26b82e5030a 0x1aa4314842f0c9d 0x15444dc814f093a 0x1c3c49b83cd0aa6) (w 0x1d1c3d487e9072e 0x1b0c35a84670f7e 0x2684342886f0b96 0x9bc13d8242872f)) (q (w 0x95c10886e48487 0x105438b893705ca 0xe5c3f787c71002 0x14ac10c81d30486) (w 0x1ad411f823504c6 0x9bc4d0886f0b96 0x8461e4801b051a 0x23c4dc817b03f9)))) (q (q (q (w 0x24dc12b83cd0aa6 0x1fac134858d0e22 0x84440288070f82 0x268435a886f05ae) (w 0x14ac10c85cd0b96 0x9bc11f823504c6 0xf2400d858f051a 0x27d440e89b8811f)) (q (w 0x8d400887e303fb 0x1b4c2c7828d047e 0x8d40fe4211811e 0xda4179896c83fb) (w 0x2dc313842f0b6e 0x53c2dd88ad0162 0x154c2a883a50742 0x20bc448849b0932))) (q (q (w 0xaec44087311372 0x1c443f9827b079a 0x1eb43a487eb0f26 0x84440288070f82) (w 0x8fc137808f0da6 0x14ac2c7828d046a 0x6a047c01b0792 0x54411940b190f2)) (q (w 0x6140f785471266 0x1f744fa8543151e 0x220444887e30f72 0x5ec2a988e6816f) (w 0x2dc54781851372 0x1f943ee89f50a86 0x86431087e30fb2 0x6c131852b0022))))))) (q (q (q (q (q (q (w 0xf2404789bb07c6 0x2c411f82350b9a 0x13ca00dc08f122a 0x1ee43ef878b03ce) (w 0x441e484710516 0x23e00d827d0036 0x23a058c5790e21 0x288200dc01b1196)) (q (w 0x1e2a047c1630a02 0xf9205bc787078e 0x5ee27f819d06c6 0x8464dc851b144d) (w 0x8ce00d8a7d002d 0x132a121c1db13f5 0x844206425789fe 0x1c5409987348423))) (q (q (w 0xd8e0ed828c85af 0x74414681fd0fc5 0x1f7440e84d70a22 0xcfa0fec5cb0d2a) (w 0x6c00b81fd14fe 0x7f410e87e483fb 0x7f600d8017123a 0x50409f86d50de1)) (q (w 0x7f409fc7110fbe 0xe5e53f801683fb 0xa2a1d0c5390e21 0x58c28082f785ee) (w 0x8fc1b1416383b6 0x6c00b816303fa 0x58e3108a2a8037 0x1f7200dc2330035)))) (q (q (q (w 0x1f8c0fec7e506a2 0x1f72119c7df0fb6 0x1f843ef87e5045a 0x152440e8836845b) (w 0x4cc39443518fca 0xd443f143c98e12 0x8421a8c7e10fbe 0x172c34a80b101b2)) (q (w 0xdec07581310a5a 0x21142e381d100e2 0x8d428182830d3e 0x2c600b89fb10f6) (w 0x90c05883e702c5 0xd8c0b640b185a2 0x4411941638162 0x5b60e881db002e))) (q (q (w 0x152438983d506a1 0x172c35a85750422 0x8cc1a683508467 0x8d4108823f0926) (w 0x84440f882102c6 0x58e0b1823f046a 0xa941c4854f10fd 0x8ce133864f0b22)) (q (w 0x1254119899b0e69 0x1fb43d8874b092e 0x172c361845709ae 0x24d2119c9551212) (w 0x242425c823307ee 0x255426b84571066 0x20143fb87970ffe 0x5b40b18809101a))))) (q (q (q (q (w 0x151c51a416d8162 0x10942c887cd0467 0x1c42121c2670c9e 0x1fc2141c6f10272) (w 0x1d143fc878f0546 0x1a54361868503fa 0x5c00885cb1342 0x5b429580b103b6)) (q (w 0x9ec46a41fd83a2 0x28d414582631252 0x1ad436185750a8e 0x5b4310801b0b96) (w 0x124c0fe887b046a 0x10b41ea87dc8547 0x8fc11a82a30e1e 0xd343f242a390f6))) (q (q (w 0x8fc11a82a3085a 0x266c39642a390f6 0x135c2e586c30486 0xa8c3fc878f0fe2) (w 0x5b405886210036 0x29ec32841fd83fa 0xfbc3e8842501ea 0x1b0c3fd880704ce)) (q (w 0x90e4d088bf0b96 0x7440ed8a3f002d 0x9ec36a86f10516 0x169444b82430e62) (w 0x6c0fe87fb0f26 0x7f60b680b10c42 0x193c2c88233145d 0x24ca119c73504ce)))) (q (q (q (w 0x5c39f8a5d08e6 0xa2c0e881db0a22 0x2424361823304f6 0x6c4aa85cb0b8a) (w 0x20143ff84d70f2e 0x5b40fe87f7101a 0x143a058c0b10c42 0x20542ba851510ae)) (q (w 0xd420b6c4931026 0x7f643d82350022 0x13341de82eb1351 0x7240d880610456) (w 0x76c0c9828b0396 0x21940fe801709fe 0x8441e0846312aa 0x21ec11a801b0162))) (q (q (w 0x8fc11a82111042 0x21ec11f835b10f6 0x19b40aa859483fb 0x154c4d886290b82) (w 0x20cc35a83350aea 0x172c1eb83d10b8a 0x1e8c3a1842d12aa 0x1f6c3ec8709103a)) (q (w 0x8fc11a84b502ab 0x5c008887b0a56 0x1f7c05881fd123a 0x2c448e80170022) (w 0x247400b80110fca 0x76c14341fd8162 0xe5a115c27b0423 0x5543ef42338022)))))) (q (q (q (q (q (w 0x12d443d8235047e 0x247400b80110a56 0x1bda058c0b102c6 0x8fc38b86d50272) (w 0x2c60fe80b110f6 0x55611f81330e29 0x8fc38a86d50a99 0x1cd40aa887a82c7)) (q (w 0x58c43d41558162 0x8b2058c0b102aa 0x1ca43c58267134a 0x29941f841558fca) (w 0x102c1a080cd0196 0x103a065c6d30b52 0x106446a82eb06e6 0x3b426b88311216))) (q (q (w 0x1ca43c587dd04ce 0x99c076825482c7 0x21ec11f853483fb 0x440aa422d85ea) (w 0x2c4369822d002e 0x1f940b187de82ab 0x1b4c06580170022 0xb2c058801b02aa)) (q (w 0x29c3ef401b8162 0x3443ef40a78fba 0x744504852f0fba 0x1b4c00b80110516) (w 0x6c05886d504e2 0x5c00880a68197 0x1bdc0ea8a44814f 0xa0c05388010f32)))) (q (q (q (w 0x21ec11f801700e2 0x1b5405886d30196 0xccc159401b8036 0x2c4165801a814f) (w 0x1d9400887e28037 0x6e05882cb0036 0x1c2409984870e51 0x5c00d801110fa)) (q (w 0x22604487088163 0x6e00d8a7d0161 0x1bfa058c1ef066d 0x44145870903ce) (w 0x9f400b887b047e 0x2dc3cb40cb8036 0x3460f081fa816f 0x6e00d889d0195))) (q (q (w 0xb82065c23f141d 0x556139828b08e2 0x1bfc09986d50e51 0x80449841638e12) (w 0x80621c841083f7 0x392116c3150601 0x82a072c2d905ba 0xe44459409f813e)) (q (w 0x90e45e843e8417 0x114c4be83090dad 0x199445f85530aa2 0x172c4d0882f1372) (w 0x63c0e74283883e 0xa8e0ed8898839f 0xa9614e82990769 0x21aa147c28f0a21))))) (q (q (q (q (w 0xb4614f829d001a 0x201a16cc4e300a1 0x2012170c5b10b56 0xfe2184c5ab0b5a) (w 0x3f44f0433381fa 0xd3635d83328683 0xd461bf86ff0e11 0xd6e3bc81f30fe1)) (q (w 0x1c3a1bdc3530665 0x99c30b41418282 0x93c494437f81ea 0x197c36184bd0ce2) (w 0x255442285cb1212 0x93e17884d70b5a 0x28e2078c0f10fa1 0xabc21f43898b9e))) (q (q (w 0x3f41c443cd855a 0xf560ad899287a3 0x53422f831d0485 0xf5e18d86c08487) (w 0x1bba1f1c9e10fb9 0x22fc131867108a2 0x3f420c89a10712 0x3f420c83e3027a)) (q (w 0xfbe1a9834c87c7 0x24921f8c4870885 0x8c21fbc31b063a 0x1dc2118c0050136) (w 0x131c3af440b921e 0xc7418d81ed0a52 0x8c4102440d863e 0xe341ca85410d3a)))) (q (q (q (w 0x99c07a8388881f 0x93e12780f084cf 0x26ac09880710319 0x26c4049808d0bda) (w 0xf3c17982ed1402 0x11d407e89a30666 0x1fa43fd87ff0862 0x218c2cd824f0fba)) (q (w 0x268442285d7117e 0xc24295839b0b4a 0x24d2049c3f10832 0xcec218802d0ada) (w 0x1f443ea87cf0f92 0xc2420c8093031b 0xfbc459409387e2 0x10461bb820485db))) (q (q (w 0xf3420c837b1165 0x24c12189a1117e 0xb9a1bdc3f10612 0xe241fd826305d6) (w 0xc244d088bf0832 0x24c1bd85a701fa 0x8cc3ed437b87e2 0x164c10985748467)) (q (w 0x11e40b8856713ee 0xf3c45285df08ba 0x113c1cf84750a2a 0x24bc19a87c90676) (w 0x228c43186950d6a 0x268442285cb1102 0x1e7c25a852b0832 0x1f3424987410f96)))))))) (q (q (q (q (q (q (w 0x1f4418480930486 0x24e1bd87d507e2 0x12e433482b50c6d 0x22ec34185c51332) (w 0x135c19d86c30d92 0x8a219ac2f11252 0x108433842298136 0x504377437b89ae)) (q (w 0x1f7443d86d5048a 0xe2643780b48283 0xfee2c1847f0a79 0x11542e480b10a7d) (w 0xbc433884010cc2 0x4f437740b181fa 0x10641a081408803 0x1b541a841418886))) (q (q (w 0x29fc00c83508843 0x90c0a0442f8daa 0x104429f41418126 0xd6a227c69d0a7a) (w 0xa2c00b81d10682 0x12bc333827b14fe 0xd6c13d82e686b7 0xacc18a82ed0b4e)) (q (w 0x50422183cd081e 0x24c1f882490832 0x5042d7848a8283 0x91419e414187e2) (w 0x24c13d828b0512 0x24e0a087c90886 0x20320a0c3411001 0x1b5437b42e185c2)))) (q (q (q (w 0x110c3f282e7827a 0x136c3ef40938126 0xbc420c86ac85db 0x10341a8433d8fba) (w 0x230c3ef83e10683 0x10fc3e4833d0b5a 0x16bc1f1433d8722 0x1fea1adc093067a)) (q (w 0x268421888bf049e 0xcf41ad824f8b5e 0xd6e20c80930782 0x4f437481ed0961) (w 0x10641ad84310fa2 0xc7418d83cd0782 0x24c19e8391087e 0x10641a0824e86b7))) (q (q (w 0xcf41c8843f0782 0xd6c1f080b907c2 0x50a127c093067a 0x176411c813100ca) (w 0x11540ab85db0b76 0x99417983531382 0xf4407e89a30666 0x220445f85c7125e)) (q (w 0x1f8c3b989a1108a 0x1f643d187430fb6 0x27c400d80d50f92 0xa0c550813081ab) (w 0x268c13282f3064a 0x1fcc3bd80fd016a 0x20143f587490f5a 0x268445f886f0862))))) (q (q (q (q (w 0x211443184530b8e 0x2d421887d0816b 0x27c400d80d5124a 0x2d608b83c107d6) (w 0x1c404081e1002d 0x171c37f813100c2 0x3f43b980b3108a 0x1c2418f831b0aae)) (q (w 0x16b41a087de8103 0x2d41f087c90102 0xc6c18e824f0486 0xe4422183cd087e) (w 0x1c42040c4190126 0x26ec059c4310276 0x20420c83c107c2 0xc6c18e8243016a))) (q (q (w 0xe4422183cd087e 0x20612784190126 0x110c1f58a7f0031 0x24c1c88081079a) (w 0x2d607887fa8103 0x1f2206ac2f112d5 0x110a078c7070276 0x24c04083e10842)) (q (w 0x10c449288068103 0x5043eb41438486 0xf0420c89f10286 0x2043f283cd0a42) (w 0x24c1c8843f063a 0x5041f0821c8283 0x20604980810fca 0x22fc35f857f0e5d)))) (q (q (q (w 0xb1442640939342 0x1cc440887288283 0x19c41da80f5056a 0x24c45f864306a6) (w 0x24e17889a1108a 0x3d63ee8a471345 0x50e435809b0a89 0x1aec07a41578772)) (q (w 0x29406280e081eb 0x138c27b89e6814b 0xc741af8440843b 0x258a127c14d08be) (w 0x10640a6859707de 0xab4340414d8102 0xb1616787288507 0x124c1e7883d073d))) (q (q (w 0x1cc439684750862 0x15fc39a872b0e42 0x211433286950cbe 0x8a442f42cf8b96) (w 0xfec1dd42f38762 0x1f7405887c8864b 0x1f4405887fa867b 0x1f5405880828683)) (q (w 0x6c1adc33d0b66 0x14fc282858b040a 0x2454310853d06ee 0x2041248a7d002e) (w 0x24c3ee43d18832 0x87c2a043e3918a 0x9f448d421f8772 0xcf419f821f071a)))))) (q (q (q (q (q (w 0xcf600d82490832 0x16a445984111241 0x6c19e80170596 0x2041e88249118a) (w 0xfbe0c28974867b 0xfee3ff85b10ff5 0x11763ea85b10fa1 0x188449084110a79)) (q (w 0x33a208c2cb0b52 0x188c2a0821f0136 0x1c4034421f8772 0x2c43ea44679486) (w 0x2b423385b107f6 0x14fc31082c3077a 0xd0410f8377040a 0x2c61248411002e))) (q (q (w 0x14f4053c0a70c41 0x95210fc2af055a 0xccc33085c913ae 0x5a1a0c41901fa) (w 0x14fc490845507de 0x98c1ba834087df 0x17241f781ef04aa 0x117407e83330cc2)) (q (w 0x16a41fd821f06a6 0xf4419e80b10036 0x1f32058c0810832 0x197c19987cf0816) (w 0xdd4145421f908a 0x204058827f067b 0x12c40f682c88163 0x2c43668597139e)))) (q (q (q (w 0x5da1a0c2830102 0x24e46283e30126 0x24c013c0270f91 0x55a049c3410832) (w 0x16cc3ee40a7814e 0x92400b81850e7e 0x1f542d987c88683 0x70c2f888bf0666)) (q (w 0x231c038815b0682 0x270c00b821f0232 0x23141a6411994fa 0x298407380168387) (w 0x169444b813d0dd2 0x23140e187c90f9e 0x29c1a985370232 0x1b342af82490832))) (q (q (w 0x20404982fd087a 0x232c46240938162 0x24e04080930036 0x3241de802511a5) (w 0x2c627e845f0586 0x39e46282cf0589 0x46614085ef0755 0x110418380e7004d)) (q (w 0x93c4598353071a 0x162c20c89bb0506 0x39e0408093096a 0x13dc13581750565) (w 0x171c33e417589c6 0x18fc4de421f908a 0x1f443e680710676 0x115410f87d50f92))))) (q (q (q (w 0xed40ab80ad056a 0x231412480170772 0x9fc15980b102ea 0x2474073843d0876) (w 0xcca0abc0930102 0x1b5408c421f8cbe 0x1dc43e6811982b6 0x55c1a981c30f92)) (q (w 0x9fc0ba82b30162 0x1064073843d0876 0x204049891d002e 0x6c4dd88c481cf) (w 0xf22049c09301ce 0x227404040e7867e 0x70e00c80e682af 0xd42135c09302ae))) (q (q (w 0x644a1428194c2 0x24c13f889d059f 0x8721a0c08104d6 0x12441cf434d83d2) (w 0xf2600c80b88757 0x1f543e485b30021 0x7ae0f181ea87a3 0x10641f1c34b01e9)) (w 0x9ac2d381eb002e 0x1f7c0810126 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(8,100613904670767),(9,117660227911766),(10,1085497268340654256),(11,1425454),(12,14966702233),(13,136354341511296),(19,14631010394),(21,9187577560622870315190),(22,4722929496602325114972),(29,12323497027154595151886),(30,1139543212648169648),(31,7626800101776696917023053826572344),(35,8781708649255543324826),(40,8781713157805590659276),(43,86321998758027),(52,70370489188366),(53,14942159963120948363279),(54,499769),(55,139104933011676),(64,76171292748756839694876731),(65,128651182866538),(68,100617125888024),(69,132506923581610),(71,9150666051479267631279),(73,5030639287668244391348498563874875),(74,32340979549720044529565710),(76,9335137998014409965762),(79,133605830647955),(82,7969961800084342595720),(83,330793345069258682370909842816894053597366),(85,116560246309013),(87,282281160218219465731658104847),(88,4929207435329477451757677033472174),(89,1080947479962943576),(90,104580938887782971285930043),(91,1117010367815032890),(92,119856968769626),(94,7626800101776549144912080545464376),(96,133606435250378),(100,1071983720075436198),(101,139100503269529),(104,97318524387425),(106,13356005721448725102683),(107,139100771664026),(114,7416487435122425118868),(115,1278104),(119,981886983817609243),(120,14630977626),(121,130857655943345),(122,70730203804385479121133627),(127,73753441131996094210474075),(128,75264524673627467636293808),(129,188030850195478),(135,76473524199153047258488986),(136,102264245854266),(137,119857237680263),(140,41210936217155578782105253191390519343),(145,6936682921528885657740),(151,1085484072456175761),(154,10470162528),(159,16107372656),(160,8191322754810601742471),(161,8966135548799832473751),(166,40380067310218777127130959043833323579),(167,1819509228529057826),(170,139104865444023),(171,73450397984372231272521787),(174,9335115473419337556156),(176,8523395679932774531207),(177,1245280),(182,4193041052453414041352769845756149384232763439),(185,222109201014823),(186,344406135513004305246517994179433963471036),(187,128653330301025),(188,9187564047073665368209),(189,1058449279075877039),(191,1245281),(195,576519582685814813),(196,9187550532427432255689),(197,1342104577880973322),(198,614090803668783575692418449498),(202,103366643630219),(218,1504264404458881038),(222,11585037196439035723823),(225,14966702236),(227,6715407572583371096198),(230,130853629116558),(231,1071959527396786318),(235,576511335945879578),(245,9335137999662133665949),(249,576517380843634735),(253,1094492919300546707),(254,1414199006430904349),(256,9335052420824926757018),(260,16711655577),(261,569519521608692809984382664898),(264,12617973935),(269,1085494517279621265),(270,1139543212648112304),(271,1932094823784398907),(276,102266997989527),(277,12349464733),(278,121510666264714),(280,69521204589670402100715667),(281,1035928530146295910),(284,14351864157160289263626),(286,576519582752784426),(289,76171292811814381706494146),(293,1612345848116297801),(294,138554572284001),(295,5132051339615880605609152222871708),(296,91276076326414622486913038),(299,1062978719843737770),(304,12550815898),(307,73446966471072129072193565),(308,8855491099955487432747),(309,5030639287365902246972648592736315),(320,12617900184),(321,121510666248348),(327,111228112209050306628911208),(333,16175161539),(336,4722929499351238410332),(337,130853628919947),(338,122060287959235),(351,968389381894357081),(352,100957333674372041076719688),(354,47152829763849555328778299),(356,1278096),(357,15503966383),(359,1117015315752337582),(360,133603750527158),(361,16979828793),(362,916177787583101432530488442964),(363,136349912072312),(364,76473450493254742402875596),(365,70428415494743934782554306),(367,136903225057464),(368,1135043461646393468),(370,4722848401019082522671),(371,138549002207329),(374,1080992561818869856),(377,626472924476795470514811773079),(378,1532049),(379,130853696299174),(381,846779546028187787),(382,1139532215182966941),(383,71938244396500788295458962),(384,119860459298954),(385,12550799517),(386,128657491845258),(388,136355549028477),(390,2072721),(391,16174743697),(392,37480722275694266527842370),(395,1071985919098724522),(401,73148203431966121018425546),(402,616567893005273939377871536278),(403,6369280803736230665563365718851643),(409,1558296054712647739),(410,4827785451750348715642761887047740),(411,11585037213481465954351),(414,16980541628),(415,10470228065),(416,5030639287365902246972648592949307),(417,126454307012705),(418,111225640025575111036100625),(419,8966189605742276354218),(420,1071985917689413819),(421,14966071343),(422,139104396075209),(423,16107839632),(424,1245328),(426,15973703895),(427,1558304301452582941),(428,1116995524140335256),(429,337600654368647351206749635151727174311983),(431,1139544311555875029),(432,136905372786877),(433,1507503),(434,12470404365078758055954),(435,511805950012342414503419243233543486767170),(436,12470512453668838203410),(439,999917329071677587),(442,139104597016753),(444,1139547610560299185),(445,316950433269073898224441057306),(446,1089990970819895442),(447,37782326473734976247775261),(451,4237315833064303522959802078134545244209348674),(452,126039482375448200147861563),(453,133605831155925),(457,1085498363825438862),(459,1286190),(463,1657386792527921249),(464,131951865561200),(469,1657452763561164897),(475,14351864159359312551942),(482,1504258906229702730),(484,1004422575348785242),(485,9335169527061703000269),(486,138553297944777),(488,1117012566636970031),(490,4722830383870988599310),(491,1085498366912733360),(492,1121515618656944322),(497,579423344043358411702590201903),(498,71938244450550581296488618),(499,133606434889911),(500,8781523980780100255919),(503,2765623199126184425840152419302111072253337659),(504,138554640146650),(505,1414234198319259698),(506,12550643851),(507,74962293205222907937661128),(509,1117024664687747178),(511,990893083628617876),(512,128652524994657),(513,97317316411540),(515,69823841904471627846181014),(516,1135026965348057115),(518,1121528813199138961),(519,5050921699689747691993955019849914),(522,9298212957725321977899),(528,1286296),(532,995415927595483293),(534,4722911480553876947000),(535,1826973),(536,62128917282904),(537,8080633257327412322444),(539,130857656139978),(545,138553297944732),(546,15089887045796080451618),(547,8781695141208057626798),(551,75264635376617605148893370),(552,16174776465),(556,194620672491619),(557,194621209362531),(560,1135043461848514738),(561,16242229475),(562,16242262243),(570,1585333595798208585),(573,131951059804241),(578,247607957310063223079140941863),(579,1974429),(581,131950053400672),(592,1121515617918664857),(593,8191340768109532520602),(598,247607957310063223078670909446),(600,9150670557826466250928),(603,563013731606028348),(608,7708187196958688130282974519984208),(609,1085464278964977830),(610,576490992228941846),(611,16711549081),(616,1090000867967975594),(617,563012083009585200),(623,1540267),(624,1071959527396614286),(628,130857656139851),(645,132506923581627),(646,134156727894211),(649,7158183480144998670470),(651,1612413468148555814),(652,139104396050640),(656,121510599205058),(677,139104127246514),(682,1121529913046393045),(683,2039991),(684,139104395952315),(689,183623811121199),(690,1134992874514653275),(696,136904768684185),(704,13355929156955920621615),(706,134702188167317),(708,1121528813870317752),(718,74962367014719950362837190),(720,31133049948863736691679246),(722,3539072),(731,14351864145614343323654),(732,37783212016548400826384464),(733,1747451634491129890),(734,14942159955973048975366),(735,15089733908562725388294),(736,1842027226665910306),(737,3449143),(738,3481969),(739,3514655),(740,3547451),(741,3383424),(744,21270183481367067735327128900281384994),(745,2547999),(747,3547423),(751,3187043),(752,8228094636420488282251),(753,1094503917638443206),(754,4722848401019082498074),(755,911200341589544677946864574544),(757,1089974476467519658),(758,3350827),(761,16624574905800796888285198),(762,2482304),(763,91276150149420264703877134),(764,316946806048744545341571121166),(766,67103352950434546278785162),(767,171),(769,3088695),(770,163354646046384696539016463816118745096239),(771,1974460),(773,65289373645952675547840646),(774,3547447),(776,3121467),(780,13872496542762679066649),(781,1094495120403939478),(782,130857454854339),(784,15705358563),(785,999917878962176135),(786,282281160255261593010564563010),(788,14942313105852063088706),(789,1080944184179867760),(791,58639839069355527435075730),(792,16980541675),(794,702641815480746012),(797,576524531696025650),(798,576493741612089370),(800,129205234262194),(801,3514703),(802,3187027),(804,1053922586415644778),(806,139104060407965),(808,576493741612023834),(810,3514711),(812,71939646596776410226426050),(813,74962256325246109491986630),(815,3514715),(817,657604719695413264),(820,13577366650333239771233),(821,8966189605742276296870),(824,1558304301117038618),(825,113652604392412726822567977),(831,14020088512500852293692),(833,3383659),(834,3416427),(835,102265051160634),(839,139104060407985),(841,576527276448301081),(844,1441849),(846,136905573990583),(847,1540241),(848,1507377),(849,287236849347309189185243791398),(850,3449203),(852,2535600816102142132265419658395682),(855,119859250946183),(856,65289373785565913263767686),(857,1558304301049856059),(859,1941680),(860,102261024579611),(862,1121530461929537689),(863,576519582350270546),(866,576509136654090295),(867,16980541660),(871,1139547611231781084),(872,1121530463137759433),(873,15772475614),(874,1286289),(878,74962256325246109492125894),(894,15200693644017212915800),(909,12618090910408166268950),(913,576529479565541436),(924,73449401725068866288173190),(934,15089733922307694616582),(938,1071983717994905774),(941,11437373169657520111641),(942,8670987650769452613770),(944,16980345009),(947,896342341883292443312474710090),(950,819735405792378934),(974,842259452384034912),(976,981864992377716826),(1032,1504264404458881094),(1035,103366643761299),(1037,2941231),(1038,1117019159009239136),(1041,3449209),(1043,977399330331181209),(1045,1035947773545725979),(1046,4169401060405654667278),(1047,576527280542253112),(1049,3481959),(1053,584374197285134641396436189324),(1055,11142297321521979711530),(1057,8855419025868775497821),(1058,3506304),(1059,6309362990589510287407),(1060,576491542320398358),(1061,130857723322563),(1063,11142315338119512449038),(1064,8965991420966902775942),(1066,999917328803635350),(1072,103914385932346),(1073,3514721),(1074,3481935),(1075,70374113460238),(1076,93693927983656080322551830),(1077,8966135548799832473746),(1078,13208337187767973240879),(1079,3416379),(1080,108203104088588605979025455),(1081,1134987379708313724),(1082,80273610948704),(1083,837749804301860922),(1085,184),(1086,1499289),(1088,3440768),(1089,1094498968963571890),(1090,2072796),(1092,107214867234971),(1093,122060556427459),(1094,65889777961274712714018856),(1095,1139543759182545066),(1097,7969898747490334834823),(1098,4722830383871055749134),(1099,3547439),(1101,1540271),(1102,2072751),(1103,1139532216458084546),(1104,73450582456316567458594962),(1105,3416445),(1106,14315123807345938333762),(1107,2072752),(1108,1139547611231617208),(1109,12550865074),(1111,1071985919098495146),(1112,1062978718233223343),(1113,69521425955105635693035714),(1114,18136064262251954405949466),(1115,1139547611231699122),(1116,1094504467595583658),(1117,3383631),(1118,133605831188693),(1119,3416411),(1122,16644964481),(1124,8322285614),(1125,2072817),(1126,1085498367650693291),(1127,9150670558927857172656),(1128,1035930179346415643),(1129,71939609680754869359984774),(1130,138553096110173),(1131,130857655943357),(1133,1053944573828915243),(1134,67103463635411935287623830),(1135,8486484158686758821927),(1136,2028448957264014187361744988487686),(1138,133605831123122),(1141,3416435),(1142,11142315338119445266446),(1143,13651153631026661179442),(1147,1071985919098314891),(1148,1062978719844131005),(1151,1099011914909302966),(1152,13651108582383788974135),(1153,67103316034431699526033555),(1154,7969930299079226622057),(1156,3481963),(1158,130854568714382),(1162,16175128798),(1163,67133518578307852735244229908847984674),(1164,139103993348271),(1165,9335151499467107565724),(1166,15772401839),(1169,122060489121946),(1170,74962293209729256948105416),(1171,111829918476942290041921591),(1172,14020088508102268911676),(1173,7627077366491404415415201427030088),(1174,123315045737123898500644930),(1175,3449191),(1178,563012083009781840),(1180,9187577558973267247304),(1182,16040878255),(1185,136352059801752),(1186,1094477526070509718),(1187,136905573728361),(1189,11437499272096421175334),(1191,16174768312),(1192,8966135555399117086874),(1193,224308023312483),(1194,28455182449),(1195,1094498968359362743),(1196,563016481593032760),(1197,13060772240176380764199),(1199,563003285842837578),(1202,8634076146574324023500),(1203,1396163716999209010),(1205,13356005721448725102666),(1207,3473536),(1208,544999334170386520),(1209,1558304301117038621),(1211,8523269556600267137170),(1216,139104597409979),(1217,1099011914909311159),(1220,2744448),(1223,2039961),(1226,79172421288017),(1228,1504261105521393734),(1230,16980050077),(1231,1540279456911474743),(1232,3408000),(1235,576529479565672508),(1237,576493191252230170),(1238,12550865053),(1239,576529479565672540),(1240,15052993570294320398402),(1241,1558314197728321565),(1245,16175161566),(1248,9298276039463033012434),(1249,1085494518957662409),(1250,9298276039462093471922),(1252,16175194339),(1254,1139547611231781052),(1255,9335115465721481019580),(1257,132506923581615),(1258,16980476124),(1259,1441853),(1260,1121528814205984944),(1263,12617908281),(1266,1094503917571219657),(1267,1085498367919333552),(1268,247615514129584100224161562642),(1269,1630433370859986986),(1271,981896331680506002),(1272,16913465473),(1277,1532080),(1278,1974459),(1280,282280555275775397087943393298),(1283,1085498367852478640),(1284,12617965721),(1285,1540145),(1287,16980050095),(1288,136901748301977),(1289,1085498367919390909),(1290,109411071762566),(1291,157233317101590),(1292,183628039012422),(1293,16912711804),(1305,113643749955257346237980728),(1307,563016481593065532),(1309,11437499272096421175318),(1313,119857236893723),(1315,119853948862539),(1316,139100771729578),(1320,1396163716999208998),(1326,109412398870107956040917039),(1327,102266796662923),(1328,12617900177),(1329,138555110088899),(1331,1099011913835569335),(1332,122408351372412926619615298),(1333,15089981642828732096546),(1337,2454419175439955638654474631176226),(1340,1396207697397170198),(1342,16175055023),(1343,1433757),(1350,126456052375695),(1355,4722884429816101527578),(1358,72846488431829688402452620),(1361,767614100285683728870908674075)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570486 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf44f381ed06a1 0x10641f7835b0b2e 0x5c2828a090b16 0x9fc2d3834103d6) (w 0xd6e040809304d6 0xf421a6c34d05f9 0x7ac00b834d06b6 0xd0404985a70102)) (q (w 0xf8c00b41eb84d6 0x7ac462841902ae 0x282414041578126 0x10b21a6c08104fe) (w 0x175c11a813101b2 0x53411985a50512 0x1f7c38480fd00e2 0xd3400b834b0fc6))) (q (q (w 0x9ac13f8a0902ae 0x7ac46280810682 0x9fc50480f10126 0x24e040834104d6) (w 0xe341da82f30775 0xc74254847f0566 0x9f431889cd0c42 0x156c4548583089e)) (q (w 0x24e04082490126 0x366141824f07ed 0x12c207ac41901e9 0xa0c220831d03d2) (w 0x53604983910a42 0xacc29082e30a31 0x24c1c8814d087a 0x231407a41578102)))) (q (q (q (w 0x10f406c40f582ae 0x115412540998132 0x1ad4497853d06ce 0x172c4408547070a) (w 0x2074183835312e2 0x93c22082c50fb6 0xf042c5852b0832 0x23143d187e30722)) (q (w 0x24c07a80990fbe 0x135414740d98102 0x151c11a86950b3e 0x20744b8842d0b96) (w 0x9fc17e89e50fb6 0x26446287df01b2 0x24c1e080f50fc6 0x10c439840998102))) (q (q (w 0xf0420c814d026e 0xd4206cc0990126 0x1c5207ac27f08a2 0x3d406c414d8276) (w 0x20421e88270102 0x209c059809301b2 0xf0420c80d9087a 0x26604c80810126)) (q (w 0x209c07840d9804e 0x20404980d9087a 0xf8407340998132 0xf7417e80930132) (w 0x20604080930132 0x24e15482ab087d 0x445048281002d 0x156c3d987a50b66))))) (q (q (q (q (w 0xb4429e80930b32 0x924040829f053a 0x2662b489828103 0x1afc34285470ecd) (w 0xb617889a1005a 0xb8206cc0eb03ad 0x25cc40040f18612 0x16b44d740f58e6e)) (q (w 0x1c41ea415789ae 0x7ae03383d483af 0x97a119c2fb0e71 0x2144130424b831e) (w 0x59c0668944849f 0x98635f8790819b 0x7ce3ed81f30ee5 0x1a5436184c10cd1))) (q (q (w 0x135c344868310c6 0x594247426b8676 0x3a147c501058e 0xbec11982c5820a) (w 0xb8617687e48467 0x1e4a162c1090589 0x3c43c88799005a 0xb140ca824e85c7)) (q (w 0xe40c5419584e2 0x19bc1bb85ed10ee 0x116c45e89c1051e 0x9ac4b584bd08aa) (w 0x1e5c3c582f109ae 0x10643c887990f26 0xe60db846f0a56 0xb1c0b284b30919)))) (q (q (q (w 0x140401c82710466 0xfc40ca82e28073 0x59622184190102 0xefc1c880c707d5) (w 0x3c406c418b8c46 0xb1c0c583530832 0x137c12f40d9879a 0xb8c13880d90317)) (q (w 0xfc422184190102 0x59406682cf02ca 0xf3401c82e304e2 0xfc422180810832) (w 0x3360c687d68073 0xfc420c80f10072 0x98c53081108073 0xeaa06cc501066a))) (q (q (w 0x22ec1e085710d2a 0x4ec0da882d0e02 0x135c06c801700e2 0x1e643c9878b05e2) (w 0x284421040d98f22 0x5960f383508223 0x36620c811101b1 0x2e63e48a110171)) (q (w 0x20401c80d90f12 0x98201cc3f10886 0x92a06cc0f10832 0x268445f83f901d6) (w 0x1de20c6c27101e2 0x1afc03887f107aa 0xfe4075825f0302 0x26400b89a1117e)))))) (q (q (q (q (q (w 0x106406c8271031a 0xfc407884430102 0x188445e89c106a6 0x106407880cd0072) (w 0x1064016409987e2 0x1e643c985ad0f22 0x22cc29d8938805b 0x204088802c819b)) (q (w 0xb604c83f10886 0x24d44518495070d 0x1f2c3cf89a10862 0xc1c19d84d70b5a) (w 0x14ac20c843f0f92 0x1f3c3eb856b117a 0xb43e683f10fa2 0xb601c86210132))) (q (q (w 0x1c0201cca7f0885 0x36600c80998276 0x1e2c1c683911166 0x5b41e78a728223) (w 0x24943c9833b0862 0x10fc183831b063a 0x1ad449784750222 0x172c44088630d2a)) (q (w 0x1e3c0088769108a 0x5c1e682430f16 0x1e643cb85ab0072 0x106439e878d0f06) (w 0x22c201cc02d0102 0xf92088c31d062a 0x67427f81db04e2 0x5b601c802d0886)))) (q (q (q (w 0x26ea0c6c38d0415 0xe42218271059e 0x27120cac02d02da 0x97407583f906a6) (w 0x82e0c682710832 0x56c0f9813d0dd9 0x92e44085c30442 0x1dec3b983450eed)) (q (w 0x79c12586df0efe 0x26b4145823503a2 0x22fc34a820b03de 0x9c44f889a10b96) (w 0x90c0ca83cd002e 0x5b42218039005a 0x82e1388942832b 0xe422181950032))) (q (q (w 0xe54533416d82da 0xf9c0b64195871a 0x211a01cc02d0072 0xf5c267801703a2) (w 0xc5418e84f714fa 0xa24122812282db 0xfe42c980eb04c6 0x24e41a983770a8e)) (q (w 0xf0445f88a31166 0x5b43c984311342 0x1e3c3b4878b0b5e 0x110c04084190f32) (w 0x90c0c6843f063e 0x48e0168039079a 0x9c44dd80cd0c81 0x2cc50581f2819b))))) (q (q (q (q (w 0x122c3f240b384e2 0xf04059816d849a 0x28444dd8017019a 0x110c20c891d0246) (w 0xb412183cd0072 0xf641ca89388167 0x103a066c3cd087e 0xf3401c843f07b2)) (q (w 0x5a091c02d0486 0x10340f186e103d6 0x12bc2b8418d87ae 0x10c41e0813b0e02) (w 0x133c0c0818d0f26 0x16bc091831d062a 0x1e643c787690f16 0xf3401c80810832))) (q (q (w 0x2cc2d3802d0486 0x33418a83488247 0x2cc2d38123090e 0xb412180390886) (w 0x4411580168167 0x9043cc878b0b5e 0x7fc138862e819b 0x2cc12081fb019a)) (q (w 0xe622180810072 0x24744dd81190ead 0x29fc1e440b38f9a 0x110c12187c90166) (w 0x2e401c8771005a 0x20401c87890886 0x1d5c2d780108167 0x6543e4843f0222)))) (q (q (q (w 0xe43eb87890166 0x18c2016c081005a 0x188407f40398ab6 0x61c38f40b38f22) (w 0x1e5c2d987910f12 0x26205cc0810f16 0x1afc1a980a7104e 0x29e3cb85b30f22)) (q (w 0x4f43708a6101b1 0x10ec13f80a7019b 0x1e2c20c80b9087a 0x29e01680810f12) (w 0x2ca05cc0810d0d 0x10f417e83d90da2 0x232c3c985b50172 0xb420c80a70ab6))) (q (q (w 0x29e040878b0f12 0x20438f81370f15 0x2c64f280b08167 0x215402480db0239) (w 0x744142808500f6 0x29443b80550bf2 0x50409e86e10066 0x1c409d870107be)) (q (w 0x2c43c7815b0926 0x5d400b87930676 0x16cc0538769123a 0x10ec21e878b0f2e) (w 0x2cc13f808105fa 0x2cc13f80cd005a 0xe4040878b005a 0x226a01cc02d014e))))))) (q (q (q (q (q (q (w 0x9cc4a1405584e6 0xb418682c8814f 0xe4053802c8163 0xa2c0d08512814f) (w 0xbf405382730282 0xb401c80b1087a 0x2ce0f183e88163 0x29c00c81db07d1)) (q (w 0x169c016803904e6 0x76c1f240a78162 0xc9408980ce8163 0xa0c48d8939071a) (w 0x9140d380d7102e 0x260418e83d91152 0x156c01c88cb04e6 0xcf205cc02d014e))) (q (q (w 0x29c2ad80b904f2 0x1e2a01cc02d0072 0x29e3cb801b0b66 0xd2c00b80cb0131) (w 0xe401680a70f16 0x55401640a78102 0x2732053c039014e 0x1a741ec831d04fa)) (q (w 0xb401c80a70ab6 0x20bc05682be805b 0x11042d982d31092 0x151c2ad87b30f4a) (w 0x151429e876d03de 0xaa43c2809312ae 0xa64155800b001a 0xb414f8007053a)))) (q (q (q (w 0x184433f402d8102 0xa7c286403984aa 0x24e212837e8103 0x142053c1a30509) (w 0x7a408040b989ce 0x33644489228197 0x35e2618a8d0395 0xe4a06cc41b0621)) (q (w 0x24447040ff89f6 0x13c450940918706 0x1bcc36a87328203 0x4463f0813d026e) (w 0x2942089c1851355 0x6a40ae41198b86 0x3ce2d384eb01e6 0x212091c07309c1))) (q (q (w 0x3fa0a0c1a9035e 0x1a8a07fc1df119a 0x18720aac15b03ee 0x22d20aec4a509f2) (w 0x7dc113417583ee 0x129430e8658830f 0x138c42589ce831b 0x13241898050832b)) (q (w 0x2ce27d80b283bf 0xd1a0f5c42504cd 0x52c25f41f38b4e 0x12040e4414b828e) (w 0x21f438241fb8a3e 0x1b5439280130266 0x4f43dc401385ea 0x97a009c0130dce))))) (q (q (q (q (w 0x9bc058422b84e2 0xd840594243831e 0x135c2d689a68167 0x6c40d6817a8497) (w 0x72c54681c882f7 0x6b44e685ea849f 0x1d7212fc1a104bb 0x424315426188be)) (q (w 0x3f43c94105820a 0x20cc43641098fa2 0x9ae27888ce84cf 0xda2141c1f71355) (w 0xaa61d283a70702 0xafe3ed813b0e19 0x2a2162c38f06f9 0x1f7a167c1250032))) (q (q (w 0x11a169c47b132a 0x11e2d3819f11ee 0xb20cfc19d04ad 0xa3212bc5a706aa) (w 0x29fc19f823f01a2 0x1ca4099808881a3 0xa2c06881db04f6 0xbac049408983b6)) (q (w 0x169c26584c90302 0xd440f3828c8127 0x34604482410032 0x2314008801902c5) (w 0x8fe044801701a2 0x4cc228827b0e51 0x64384823f06a2 0x640a6423f8112)))) (q (q (q (w 0x5c11f80110b66 0xdd2008c0d10112 0x79429340898ab6 0xdcc203862081a3) (w 0x156c29e414d9106 0x90621a83ca847f 0x67a171c2a50bf9 0x574059417b82f6)) (q (w 0x57615282da8167 0x8c206bc4fb01ad 0x6a412f40a38146 0x7ee27c81fa8463) (w 0xb62048c2950121 0x16ac150425f89ee 0xfe1fd803e8543 0xcd2152c5ad06f5))) (q (q (w 0x232c4f842d9883e 0x6a16dc0110036 0x4616d88c50022 0x6e0d781b11539) (w 0x1bc2008c5570021 0x16b439842db80ce 0x7ac39442f38e6e 0x7ae3f2878b0f92)) (q (w 0x150217dc12f00e9 0x297c23043098452 0x64c0bd891904c2 0x23e22f89d3011e) (w 0x98609b8a7f0e5d 0x13940ef81a10a49 0x4940e1430d862e 0xc040d888f7011e)))))) (q (q (q (q (q (w 0x155412b80c10366 0x1441b6853d0732 0x23e2d382b10892 0x11c092c0110409) (w 0x112402881a70eba 0x23c05185a70562 0x11e1c582af11ca 0x203438b86190f01)) (q (w 0x1a4c3f1408f8fca 0xa40e741b38e12 0x8e06383bb0046 0x1f5a0e1c16f0bc1) (w 0x9c446a859301ea 0x8c00781c304c6 0x1b0c05185a70032 0x1124422865f0b96))) (q (q (w 0x9c446a402393e2 0x23c4f882630b26 0x1ad436180231286 0x27c4155886b0b96) (w 0xdb429e85470aaa 0x28c1af8449008e 0x441c582af11ca 0x91c1ff80e68047)) (q (w 0x14f41cc855504ae 0xdb4008886b013e 0x98c3918a1a811f 0x6416489f114c2) (w 0x23c00c8a7f11aa 0x151c2aa835f0892 0x1ca2047c36d0a7a 0xa3c4d9887507ea)))) (q (q (q (w 0x6cc42280190cbe 0x1f943ee87c90ee6 0x11c2aa89f103de 0x7fc10180230892) (w 0x3d61af88e5011e 0x169c25b82630161 0x8ca0d9c8510336 0x20041ab873710c2)) (q (w 0x27c4422865f0366 0x169c05841b38492 0xfd446a40b18336 0x1b0c05882630b26) (w 0x21440d987d70b96 0x15544f882ab051e 0x11c1b6853d0a8e 0x239404780230892))) (q (q (w 0xcfa011c0f506be 0x8c00c80478416 0x155404781ff01ea 0x7fc023402391ca) (w 0xb0c36e83ba808f 0x169c36382b30a76 0x15ec1dd408f84ae 0xa6430e80810163)) (q (w 0x14f2040c5a7053a 0xfd419f40b18162 0x33c023808110a2 0x182a023c20303fe) (w 0xecc1fa85850246 0x6430e848910a2 0x2061f085a70312 0xfd409185850d61))))) (q (q (q (q (w 0x16e207ac0190b4e 0x18ac26b833b083e 0x3d432487a110e6 0x151c04084910afa) (w 0x80c224853d047e 0x5ec1f085a70312 0x20602380190166 0xfd409180ab0c15)) (q (w 0x20414e83b110a2 0x8c2d3818907c2 0x90a040c0470032 0x2ae00c85a70016) (w 0xa6453185590cb5 0x169c0558851054e 0x11e040804704ae 0x641fa81230269))) (q (q (w 0x80c02388750b4e 0x21d41fa80e68103 0x11e02380810406 0x9d4093805b06a1) (w 0x8c0548257067e 0xa3c00c81630406 0x152c2d14047808e 0x15f4455408184ee)) (q (w 0x15141d784890a7e 0x14fc04085690b4e 0x11e0118257008e 0x7740d6834f0641) (w 0x234c0c8804505fe 0x2ae35789ef022a 0xa1a025c04b0545 0x1cc1a783210362)))) (q (q (q (w 0x234c0258053038a 0x12e247800300b2 0x174029c11f067d 0x12c007405986a2) (w 0x8bc055828f12ee 0xacc1d8853f0afa 0x122425280230312 0xa741bb83af091e)) (q (w 0x112412b80470a8a 0x2a402c400f8b4e 0x8bc055800f0032 0xacc1d8853f0afa) (w 0x122425280230312 0x151414e8377075e 0x169c2248257008e 0x68c1678728801f))) (q (q (w 0x13b404983190326 0x1892025c0c103e6 0x242428780d50672 0xff4211865d0b8a) (w 0xbb43ee8a47054a 0x1f943ef80fd0096 0x1f643d187c90f16 0x8bc18380ab001e)) (q (w 0x12942be82b302da 0x11242958189116e 0x11c237802304ae 0xddc1d88353053a) (w 0x1224248853f0a8e 0x3e2d38545075e 0x2682025c4f513a9 0xacc45f84a7118a)))))))) (q (q (q (q (q (q (q (w 0x3f4523804b07fa 0x12243e4878b0fba 0x136444640598b4e 0x19cc1cf8237079e) (w 0x1f442ba85730676 0x17635987d50ee2 0x1fec19980d9073d 0x22fc02e87a90f9e)) (q (w 0x1a5444088231342 0x29ac319405d8b96 0xbc42ba833b0582 0x1e443cb87690f26) (w 0x1743c4873d0f1a 0x211444086431046 0x11bc16684a7118a 0x12c159405d8922))) (q (q (w 0x162c1cd805d00e7 0xebc2d3848900b2 0x44224829d06a6 0x13ac47c85a280b3) (w 0x151c007846100b2 0x8c12b85450a7e 0xddc092400f808e 0x122202cc047001e)) (q (w 0x324039405d8162 0xb4401182570b4e 0x2432039c0470022 0x168c0b4810105f6) (w 0x24e4e182b309de 0x1cc049804b011d 0x8c12b85a70ab6 0x2400282d10a7a)))) (q (q (q (w 0x164008886b0136 0x172025c00f008e 0x9ec073405d8b4e 0x15c40b480738502) (w 0xbda047c3ad0906 0x169c0e6807503ba 0x39c02f811e80eb 0x23c12b80750032)) (q (w 0x27040c482b300ba 0x27c04b809b0096 0xb4443580050012 0x11c00780590022) (w 0x1dca007c0230b4e 0x93a023c7db03ae 0x1662d3804b8326 0x14a02ec00f03b6))) (q (q (w 0x112400286af0152 0x14e00c802304ae 0x1dc01b807f06a1 0x77c02882ad00a6) (w 0x6640d281a7008e 0x169c0c081970342 0x5c00c816d001e 0x22bc35b40378892)) (q (w 0x169c02e80370996 0xc3405c40378022 0xde2d38449006e 0x90a023c2e91075) (w 0xd3c02340518b4e 0x14e0d581ad03ba 0xd3a02ec5a701fd 0x69c0d2804700f6))))) (q (q (q (q (w 0x169c02e8053049e 0x15f4108404784ae 0x1443583a9008e 0xc1402888ff0ad2) (w 0x1c00e80290006 0x24340118449006e 0x5ac2d3816f0042 0x722002c00f0022)) (q (w 0x6412281db014e 0x14073801d8b4e 0x8c00888ff0ad2 0x23fc2b4801d0842) (w 0x1600280230022 0x1400ec2f506a1 0x63c0ed824e8043 0x169c00280210032))) (q (q (w 0x1a3a002c011001e 0x23fc2ad826b09e2 0x1400782570b4e 0xec40a140218022) (w 0x28cc22680b48047 0x268445f80bd105e 0x21aa014c8811046 0x1f8a01bca01010e)) (q (w 0x19c2023c7db1466 0x28cc3e680fd089a 0x208c4d088bf105e 0x107401b40539102) (w 0x19c41a983830572 0x1f5407e86b31332 0xcec02987f70fda 0x268445f852b008e)))) (q (q (q (w 0x220441188450c86 0x1fcc0148804806f 0xfc05e80370fbe 0xa646288811046) (w 0x1e4c05a899d1085 0x283c00c40378fbe 0x151c2ad8029046a 0x124c1a1403f91fe)) (q (w 0x179c13f86a10a2a 0x23142e586950676 0x3940514047846a 0x21ac1dd899d0b0a) (w 0xd4c1e087090a8a 0x1e2c35989710476 0x1f243ed87dd0ee6 0xdc0118257008e))) (q (q (w 0x22fc1cd8029046a 0x151c2ad88c51342 0x9fc16b40238892 0x1f8c19d803f0bce) (w 0x172c34a82570046 0xe6c0148235006e 0x231400789a1117e 0x4447f85470ab6)) (q (w 0x8622480050042 0x250a011c9190031 0x84011833f04fe 0x8c3844029800a) (w 0x22044118a330476 0x1f6c3b987df0fc6 0x8400288c50052 0x8e47f8547001e)))))) (q (q (q (q (q (w 0x8a014c30d04bd 0x1401080290022 0x95c03785a70892 0x95c0374021800a) (w 0x6845244023800a 0x2040ff83588053 0x93a01bc0190ec2 0x63c0ff85a3035a)) (q (w 0x8c01b808104ee 0x169c00780050042 0xa7c028400584ae 0x6400e400f800a) (w 0x117c02c400f801e 0x1c9c16c8730803b 0x148c0f5813704c2 0x93c0e489f10902))) (q (q (w 0x39c00c8245003a 0xa2c13181a30362 0xb2450d887b03ce 0x1422485a7085e) (w 0x95c4428011001e 0x3e41380a4800b 0x1e4a00ec4a10ae1 0x16843f940218676)) (q (w 0x75403885a08047 0x684008888e806f 0x3ba01fc1ad139a 0x174c09840479486) (w 0x14e22f809e80a3 0x141b683db0771 0x279417180c880b3 0x13f422f80050586)))) (q (q (q (w 0x1be00285a880bb 0x19aa03ac185107d 0x1214328407789fa 0x16bc041407f8c7a) (w 0x10c4535892c8103 0x172c35a8573093a 0x114c28482a08107 0x1642043c5cb0cca)) (q (w 0x83448b408f888a 0x29a404784d70d52 0x15cc0be849d125a 0x1c8438c872b12e2) (w 0x1b0c35a84270a92 0x16c444086a50b96 0x44535871c811f 0x23c1e9892d0127))) (q (q (w 0x23e39087190e56 0x24e38c872b0125 0xd9204bc9590e69 0x1c744778223011a) (w 0x92c2e08011041e 0x183435282d508b2 0x28cc24f85a51102 0x19142e586b50aea)) (q (w 0x24b453488a50cda 0x23c04b83c707a6 0x1cac2b284270856 0x162c2d887210e32) (w 0x23639487350a92 0x127c354820f122d 0x15242d885751466 0x13744d886290126))))) (q (q (q (q (w 0x220451b82a10d4a 0x16c439087190e56 0x172c35a854902ae 0x1cd42d883cf07a6) (w 0x1bf2047c08d0e52 0x23404785cb010e 0x1cd42a485b10e52 0x213c41f80ae810f)) (q (w 0xf5422d408d830a 0x16ec0a785df00d6 0x61452e808d03a6 0xee41848586811b) (w 0x23e002836d0aba 0x652049c38506d1 0x35a01ec03d043a 0xdcc19340978a3a))) (q (q (w 0x92a051c1110a8e 0x1dc08840a58a92 0xf6404782b280ef 0x29e0c285d0811f) (w 0x7dc0f881f50119 0x25bc05388971212 0x220c088408d8b4a 0x16d446587108157)) (q (w 0x16ea057c5af0e2e 0xe2408840b18426 0x1dec2da87728167 0x2be0578708816b) (w 0x4414582311285 0x4f43f140b984e6 0x180c4b340bd8dea 0x4f41e386df0aee)))) (q (q (q (w 0x30c03180508183 0x3043b986eb12ce 0x167c0f78547017a 0x6b4075825b118a) (w 0xbd426f8235048a 0xa2414589fd0316 0x4400b82730026 0x1f22028c0b900aa)) (q (w 0x1f7a02ac7d10b6a 0x1f6c3b986eb006e 0x236a01bc2d30eb2 0x5c46582690b6a) (w 0x1f742da808080c7 0x1e2c2d784148103 0x2040c281b700c6 0x1bc4033802280c7))) (q (q (w 0x16b437840238ef6 0x97414540678dee 0x27f40b688c504e6 0x18e0c0801100c6) (w 0x2e63ed85af0ff1 0x30641f881b10e1 0x443b985af0f01 0x3664a380c081ab)) (q (w 0x4cc1d085ad0e2d 0x7a40b640e585e6 0x22401f820681df 0x3bc0f48011118a) (w 0x3be13e803f8516 0x2540ad83610171 0x25606a89f104c6 0x3d63c585af0f31))))))) (q (q (q (q (q (q (w 0x3d207fc26f007d 0x1c407780ff012a 0x256040803f03de 0x254077c27d02d9) (w 0x121c073403f807e 0x2564f886070412 0x25207fc4610221 0x16d43c540959196)) (q (w 0x16d439441018f26 0x15410081158e62 0x3ac1a9833701da 0x4040fb82590a66) (w 0x231405a80890222 0x151c2d380110102 0x23ac437809506ea 0x18c0e881bf0be2))) (q (q (w 0x47e01f828b0052 0x47c091c09502d9 0x4962568252823f 0x1c408f827d0245) (w 0x48e453816c823f 0x55411a854701b1 0x12ec14985070c0a 0x17c42348685097e)) (q (w 0x15ac41f84570182 0x1f6c2da87f28183 0x3641bc844681b3 0x18c00881010182) (w 0x119408881d1023e 0xfc01480950112 0xa6040828b036e 0xa400880950169)))) (q (q (q (w 0x1ebc2da87a48053 0xa613e8028807f 0xa4031c0951189 0xa2c13d80e48053) (w 0xa4040c0f1098e 0x9343ef4089812a 0x1c5a060c029012a 0x79c0338139131e)) (q (w 0x3c404480c10b5a 0xf2014c0950052 0x182201ec1e904fa 0x16bc3da406784ce) (w 0x23e44dd40898f4a 0x7a42738463050e 0x12942be82b30aba 0x232c04480290956))) (q (q (w 0x13dc0f48a06812b 0x25601480950183 0x15f418988d7050d 0x13dc0f480c10196) (w 0x22401480950562 0x68c04540959196 0x22e0f48029050e 0x19dc00986430789)) (q (w 0x11542318479011e 0x133c17583130116 0x2244a782870346 0x30424884f713ce) (w 0x2e40ad80150662 0xa427381e913b2 0x4a044c8cb01aa 0x19e4002860d0eb6))))) (q (q (q (q (w 0x115423184791376 0x444033894a8117 0x3d404a80110056 0x914057808b0a16) (w 0x30424880b902b6 0x35427381e913b2 0x22411a88cb0052 0x77c22489ba80cf)) (q (w 0x2bc04580670026 0x56c0448235048a 0x276400a84910172 0x3540f484e70182) (w 0x19e01484f71196 0xb436740898246 0x5b427580288117 0x2a4201408f80ce))) (q (q (w 0x1104162815d003a 0xc54004804f07b2 0x168c2b084d1045a 0x22c13e86310342) (w 0xfc3698089011e 0x13e033802902da 0x13c0db801902c9 0x5b413f80e68113)) (q (w 0x64044828b00ce 0x452027c1b7009e 0x13ac2d184390266 0x5b41438245015e) (w 0x226033804f0052 0xd42045c06701dd 0x1344202815d003a 0x10d40f383dd0342)))) (q (q (q (w 0x23c2d189cd113e 0x1124369808b0112 0x19c0b6803f009e 0x16d4011401d8052) (w 0x7440f382d3006e 0x740098067036e 0x5b413e828b0022 0x3cc145402380ce)) (q (w 0xa413e80230da6 0x1a9a011c06702da 0x1541ae8927043e 0x168c08884190046) (w 0x18c427585470ab6 0x4c01480b504fa 0x7402881010022 0x27c200ec06702da))) (q (q (w 0x231401484f7007a 0x227400b401d803a 0xd841274023803a 0x440f184fb0516) (w 0x204031801d002e 0x7400b81db0046 0x464440401d8bfe 0x744224023803a)) (q (w 0x5240a285f28053 0x744334037828e 0xfe0438730807b 0xcaa01ec0710079) (w 0x6ec262404f93d2 0x14600e828303ee 0x44202ac8b90221 0x117c088406386e6)))))) (q (q (q (q (q (w 0x206295846480cf 0x442043c3710221 0x1574088408986ee 0x23e00e85148117) (w 0x44204ac52b08c5 0x270408840a992a2 0x2d600e8848815f 0x44205cc01d0d89)) (q (w 0x742e540c18bc6 0x35600e892a8197 0x220206cc01d0b49 0x744d040e5803a) (w 0x3c600e896e81df 0xc8a079c01d0d7d 0x43c08840f58a56 0x43e2ce81108203))) (q (q (w 0x44208ac8a10221 0x21ac088402b8056 0x47e00e863c8233 0xb92091c61b0221) (w 0x7444a4131803a 0x4d600e86508267 0x90209cc01d152d 0x27c08841438a56)) (q (w 0xb60168110813f 0x17aa0a7c01d07a9 0x742fa41558a56 0x57600e828282af) (w 0x1a20b1c01d0479 0x5340884069803a 0x59600e863a829b 0x442089c01d0225)))) (q (q (q (w 0x1bc0884005800a 0x17602e811080df 0x1fa0b4c01d0bc9 0x14c088407f803a) (w 0x16602c811080a7 0x2622041c01d0105 0x740534111803a 0x7600e808c814f)) (q (w 0x1b0a046c5c301c9 0x1954014416b8196 0x5be0fb811282db 0x1c6a0bdc1370ee5) (w 0x4f43b9416d82da 0x5f436a86de82fb 0x1c720bec17b0e3a 0x1c4034417b82f6))) (q (q (w 0x5ee53f817a8313 0x4e2078c83301e1 0xcc258418b81da 0x6e0d4801b0282) (w 0x18d2007c00d001d 0x198a0a0c875026e 0x1a20c7c875027a 0x340a0405180a2)) (q (w 0x7020a0c0070016 0x8e42dd815303a6 0x84c136412d825a 0x11640b985308323) (w 0x187c0c8813102e7 0x56c0ac85bd0cda 0x2d411380fb01ee 0x36430681f700a2))))) (q (q (q (q (w 0x14c2098c0e50d4a 0x84c10b894b12b6 0x60c2de812d0cda 0x4a4089813902ba) (w 0x1a9409880bf0176 0x36407288970c1a 0x26c09140bb83ee 0x26e08a80ab013e)) (q (w 0x24a204fc6a501c9 0x36c43d40ab82d6 0x4400180cf00ae 0x3ac056806880af) (w 0x76c0e340bf80ae 0x2fa067c0030022 0x134067801700e2 0x3d2024c0570092))) (q (q (w 0x1ca026c2b105f2 0x62c3c54057848a 0x15e02b836280e7 0x3fa05fc1db05ed) (w 0x291c4b540cf913a 0x140a680cf08aa 0x89400981ef015a 0x2fc0a88a510442)) (q (w 0x3942e187e5046a 0x15c44e80ef0d0a 0x1f743ef80110ee6 0x7bc0fe878a817f) (w 0x29fc07f826f0e52 0x76c05f893d0516 0x227406c85c90fca 0x275c05240bf80ae)))) (q (q (q (w 0x76c44e87e5017e 0x15c3f187dd0fbe 0x7dc07f40a590f6 0x1ca407688b503de) (w 0x1dcc4678a7f03f6 0x1e2c11a82630022 0x14940db88c90b16 0x130c0a881b10a46)) (q (w 0x13ec14689fd0346 0x2fe05281e30516 0x68c05f89d901ad 0x2940f1828b0362) (w 0x13c19640a58022 0x5c0c28162809f 0x2fe3c182970526 0x190c0c08a190395))) (q (q (w 0x2fc0f1802902c6 0xa5c149829113fa 0xca2067c4f9017f 0xa4321832f00f2) (w 0x79437182930522 0x29fc09b872080f3 0x4ec38140d78f46 0x35e3d180d70032)) (q (w 0x35c06789bb0f51 0xa5414b8900819f 0x344371409f813e 0x11dc03283310922) (w 0x2194419832f0652 0xa4406181030ca6 0x1e9c3cd82970526 0x4441944065819e))))))))) (q (q (q (q (q (q (q (w 0x19627b806481a3 0x196032800514f9 0x1e4293409f813e 0x1e0c0ce819f012e) (w 0x25427b8219013e 0x342032c0cf00ca 0x19419882930522 0x56c078847c80cb)) (q (w 0xa4403280798ea2 0x19606787a7052e 0x13ec03280bf0f51 0xa4406787a700f2) (w 0x20443d14065852e 0x1943d682930522 0x1daa032c0290c86 0x112a032c0650022))) (q (q (w 0xdac1594079800a 0x25e48a810e812b 0x59c04b857b0055 0xb1c02e80c100ee) (w 0x19c002800302c2 0xae27e806e8007 0xc01282c700ed 0x96063813e8007)) (q (w 0xff413c80eb0201 0xa4079865f1086 0xefc1a9895f100e 0xbc41638005004a) (w 0xb400187fb0fa2 0x4f437840038fbe 0x1fcc16d8132800b 0x4140868003002e)))) (q (q (q (w 0x744115815503b6 0x1dec138828b09be 0x65c0aa40038022 0x55c427402584ea) (w 0x1be131825280bb 0x1de0e483f30509 0x13e0148643009d 0x16fa04bc0650b79)) (q (w 0x194452409f80ca 0x30603285b6817f 0x1aa067c0650e99 0x194256406b80ca) (w 0x35e03283b681a3 0x1fa000c0650001 0x194041407f80ca 0x76032801c8107))) (q (q (w 0x29a06dc0650249 0x19409640a780ca 0x19603280ba81e3 0x12205dc1ef0169) (w 0x13e40c640098012 0x12e27f804a8093 0x3ce3f282e71435 0x106129804104a9)) (q (w 0x33207ac0670231 0x39a066c88b0872 0x227446a41018842 0x3f40fb8039085e) (w 0x1e2c13187e31192 0x1f244fd828b098e 0x1e40808019036e 0x443b940398892))))) (q (q (q (q (w 0x40400c81db0072 0x40e44d80188073 0x5443438a4302e9 0x8d413d81a30392) (w 0x98c2d389fb051a 0x640ed801102f6 0xe422480790206 0x3fa01cc03902fe)) (q (w 0x1b405a40799392 0x3c2036c1f70272 0x57444b82650306 0x19402880d90272) (w 0x16ea032c01102fa 0x60c29880c108da 0x1cda060c14703ee 0x224057403f807e))) (q (q (w 0xe407f820506de 0x2be0bb87dc8113 0x4a43068a790985 0x29c08f80d9002e) (w 0x1a1c38c872b03ee 0x3c6008817d026e 0x3c4039c0730e51 0x3c6008817d015e)) (q (w 0xa409586430075 0xcc403986870272 0x98c07884f7002a 0x9bc0f3801102fa) (w 0x1b5450d81b10346 0xfa00ac69f04fa 0x1b540808137098e 0x5434f827d03ce)))) (q (q (q (w 0x440be826f00e6 0x5634f82630daa 0x784052802b0095 0x145c3ed402b8022) (w 0x24bc02a8089103a 0x7403f80e50fba 0x68c0d884c71436 0x440be81e704fa)) (q (w 0x3b43ec874304c6 0xac00b87290f16 0x40436a869f002a 0xf841da402b8fbe) (w 0x11f424982b50e6a 0x26c031845508f2 0x56c41980b3004e 0x1cb400b895501de))) (q (q (w 0x5f401c8055123a 0x4dc39881010022 0x106405188d4804f 0x364055824b0b92) (w 0x6c450d8027015e 0x98c01c827d0346 0xac09b87310d0e 0x9bc00a869f0daa)) (q (w 0x11c03440278d3e 0x1ec03c806106aa 0x16405680dd0452 0xc3c263801b025e) (w 0x27f40f680150282 0x6c40d78101004e 0x5636a869f04fa 0x1c005800d031d)))))) (q (q (q (q (q (w 0x314004818e800f 0x2600a82c90202 0xc0a005c27b0591 0x240a006c6af0356) (w 0x28402f800f142a 0x49c022800d031e 0xb2408080390242 0x54164827b002a)) (q (w 0x42c083818e801b 0x54005400f8592 0x7c46e82b28037 0x17c41380e10062) (w 0x484093800f018e 0x40401c800d0036 0x3600a80070592 0x6e1ef80c71125))) (q (q (w 0x3c00584030515 0xb2408084290036 0x3e0068015000e 0xe41ef82dd0779) (w 0x2400a8101006a 0x54005828a803f 0x5c032802c804f 0x1e743ef81db0f16)) (q (w 0x3c08b87430fb2 0x209c18f811d01d6 0xb24006800701c2 0x7c01381e90016) (w 0x2e00a81010012 0x7a400584310009 0x7c07083c1004e 0x106400a81010012)))) (q (q (q (w 0x134c2004005801a 0xb2401682d3004a 0xa8401282e08017 0xc05e802d0016) (w 0x7a408e86af1422 0x106400881d10356 0xbf4079827b001e 0xb24003800d0036)) (q (w 0xa2c0808005002a 0xe00a82c904f6 0x1600a84870591 0x1e08080c70011) (w 0xef415a82d30079 0x1406f80070072 0xc43d8a7f002e 0xe00a82c90202))) (q (q (w 0x163ee805d0f15 0xcb404782b51209 0x1f4042806103a2 0x5dc36a8400800f) (w 0x2e12285888013 0x1b82006c42f01cd 0x20c4ac400f8daa 0x6e00487dc802b)) (q (w 0x7e00881db0095 0x61a012c6b90f91 0x29fc16440278186 0x7240a880228057) (w 0x298414682350346 0x4c015817d03c2 0xe42d380190022 0x743e7400d801a))))) (q (q (q (q (w 0x8e00689148033 0x29f2015c00d1239 0x274069402d801a 0xbe07480e3005e) (w 0x2a4043805301e9 0x2592018c00d00ce 0x340668143012a 0x267a01ac0811386)) (q (w 0x25940098353078e 0xd60068143006a 0x160201cc00d0595 0xee3c587e505da) (w 0x254a01ec08b0d79 0x6140a58163013e 0x1201fc0ef0d0a 0x302002c84f0012))) (q (q (w 0x1a940df884f08b2 0x2606c889701ca 0x7440dc806f0509 0x116410a8530808b) (w 0x19bc022884f0012 0x9c0ac8153019e 0x225c2e48235006e 0x4ac07b85c30d4a)) (q (w 0x62407280d9016a 0x5f4061846f03ee 0x2600180130022 0xaf44cf830b0121) (w 0x195405c8431056e 0x592025c0430052 0x42c381f90a8e 0x2dc1ce82bd048a)))) (q (q (q (w 0x10c02585630782 0x6240148643036a 0x1e2c19d81370132 0x1e3439e879300e2) (w 0x440be80c30012 0xd8a000c0030026 0x30c0fb80b5046a 0xc009801102fa)) (q (w 0x1e642a480148087 0x1e2c3cb80b7113a 0x10c3c6873d0f26 0x56008817d0006) (w 0x5b407c83c3009d 0x1cf4038878b0042 0x2400081890f1a 0x4c008817d0186))) (q (q (w 0x15c00a40018006 0x5ca000c001002e 0x3dc06780970cde 0x7dc09c81bd0082) (w 0x3642e480e50d4a 0x17da004c159028a 0x11400480510256 0x9c1b180170013)) (q (w 0x170c44b85c9046a 0x30c07280d9016a 0x5f40fb80030026 0x256200ac46f0022) (w 0x2dc01a87990d32 0x195404080490f2e 0x1e140f6821b0852 0xc014813d0dc2))))))) (q (q (q (q (q (q (w 0x1e2c343801102fa 0x10ca010c001002a 0x8402682b300b6 0x30c2148a1701d6) (w 0x26453f80170f0a 0x4f437081ed0436 0x1a1c01485c70002 0xc00980150f16)) (q (w 0x86006801102fa 0x2e1e0800b016d 0x30c010816d0f11 0x2c009801102fa) (w 0x400a878b0132 0x225c00440018006 0x2d411a80d90b92 0x170c01381f70186))) (q (q (w 0x5f4001801301ca 0x2c44b340098022 0x56406880db01ae 0x6fc476872b02e2) (w 0x4ac07680fb006e 0x225c07285c30186 0xc00980d90b92 0x1f2c00c400b830a)) (q (w 0x3f40848409006e 0xc00980c30256 0x34411a8966802b 0x7440e98159050a) (w 0x1447687cb04fe 0x3f407d8109002a 0x225c07285c30256 0x5f4001801301b2)))) (q (q (q (w 0x2fa002c01b0022 0x267c177846b0786 0xd4c01d8581056e 0x192c20b845b0552) (w 0x35c06782eb0cde 0xdc4768159007e 0x3ac09580fb01ee 0xa432a801b0186)) (q (w 0x3bc34280d9112e 0x341f680030026 0xa42e380c3142e 0x2a00ac0030026) (w 0xfc17584130872 0x3ec07b88ed02b2 0x36444b80eb0256 0x5450b800b801a))) (q (q (w 0x5c00080c308de 0x4c01485c70036 0x56008817d0006 0x285c002c005008d) (w 0x30c01485c7002a 0xc009801102fa 0x9441134015802e 0xbe415980c902a2)) (q (w 0x13f4061812b086e 0x36444b80e50b86 0x30c50b80030026 0xa42e38067002e) (w 0x1d540be80030026 0x400a803109fa 0x13a40da40198022 0x13f40958109004a))))) (q (q (q (q (w 0xa42e38643142e 0x4c008817d0186 0x5403380170006 0x1da000c0190002) (w 0x2d4113823502a2 0x3642e480e50b86 0x8c01c8000802b 0x1a1c09e800e8003)) (q (w 0x6000800f8f16 0x9a00cc4390c99 0x4c0be800902b6 0x3942e180110006) (w 0x1f9c00e87f88013 0x644f58412803b 0x1fca00cc00d0872 0x53c01b801d803a))) (q (q (w 0x277c1124021830a 0x8e03a815b03a2 0x5a40a48263003a 0x170c010812b0226) (w 0x5f406c889701ca 0x53c005401d8022 0x7450b81850256 0xa42e3817d0186)) (q (w 0x1884008809b0026 0x5c004801b0002 0x1f6c09b826c8017 0x162c03580230c3e) (w 0x7d413185c3112e 0x74034814903e2 0x44c0b480e501b2 0x4c0be80050186)))) (q (q (q (w 0x4400b800b0006 0x2342002c01b0002 0xaa2005c00114fe 0x57c067864b0576) (w 0x294451d81490016 0x3dc1b1823512ce 0x4c061800501fa 0x170c014865502fa)) (q (w 0x2e008800301ca 0x3fa00ec0c300d9 0x8d44b381ef00ae 0x5f4001801306c6) (w 0x3942e186210022 0x440be800b003a 0x400280030026 0xac002c005113a))) (q (q (w 0x2600480168017 0x1fdc1e3804b0369 0x763f387450fe6 0xcc16f811b000d) (w 0x104c25183c1005e 0x6d4175804b082e 0x234437682450676 0x4c3f387f3057e)) (q (w 0x32c34a813d02fa 0x4400180290c86 0x3409580eb0002 0x56c434814e800f) (w 0x4c003801c801b 0xc014864302fa 0x3409580010022 0x4c061812b006e)))))) (q (q (q (q (q (w 0x3942e1801702fa 0x1e00880030016 0x1c00ec0c30311 0xc009800b002e) (w 0x32003c01102fa 0xc00980c30256 0xac00b81890017 0x1c3ed80e50b86)) (q (w 0x4c0618001000a 0x1e008817d0006 0x11c415800d072d 0x5f400980c30256) (w 0xc07285c3000e 0x5a003c0010022 0x14003802b003a 0x440be80030026))) (q (q (w 0x29c00c87f8800b 0x237c0ad87e711a2 0x3ac07e8aa3028a 0x614008816f03ee) (w 0x36444b80e50b86 0x5c00080ef0d0a 0x360f18014800f 0x4c061800509f6)) (q (w 0x1c008817d0006 0x440be81f70036 0x4c061800c800f 0x24008817d0006) (w 0x13dc008817d03ee 0x93a003c005000e 0x13ec0f1828b0346 0x762004c0010022)))) (q (q (q (w 0x54c0ac80d70bf6 0x4ac01b81bf11da 0x6140be80130186 0x4400180d9112e) (w 0x5c01485c7142e 0x14282801b0012 0x5f400180130186 0x5e2004c13d0022)) (q (w 0x3627b8245007a 0x19ec325809301a9 0xaf415b80d7019e 0x2e41d180f701fa) (w 0x1bb400687f7078e 0x19542e1800b057e 0xa407280370d6a 0x4c06185050196))) (q (q (w 0x4f4008817d0006 0x400f829b002e 0x4ac00280070012 0xc00e8012800f) (w 0x1c006c01102fa 0x4004801f002e 0x8c1318134800f 0x170c44b81850016)) (q (w 0x29407280d9002e 0xc00980c30036 0x263ed801102fa 0xb400b808d0015) (w 0x1f6c008817d000a 0x5a002c001000e 0x24002801f001a 0x60078001000e))))) (q (q (w 0x2001c0030025 0x96c000400584e2 0x617a8000800f 0xb22004c2350175) (w 0x2400340018002 0x1406184df0512 0x44001817d0002 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h79 h86 h95 h96 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2570486 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4161,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1277,Z2304,Z3553⟩,⟨(R Z403 u80 80),(R u86 Z1546 86),Z2624,Z3800⟩,⟨Z638,(R Z1900 u103 103),(R u127 Z2850 127),Z3924⟩,⟨Z1023,(R u34 Z2119 34),Z3117,Z4049⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1363 u31 31) u59 59),Z2333,Z3613⟩,⟨(R u65 Z450 65),(R u34 Z1720 34),Z2670,Z3832⟩,⟨(R Z720 u80 80),Z1955,(R Z2906 u128 128),Z3947⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z2191 u47 47) u59 59),(R (R Z3226 u125 125) u128 128),Z4084⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1427 96),(R Z2377 u112 112),Z3684⟩,⟨(R u15 Z530 15),Z1770,Z2727,Z3868⟩,⟨(R u16 Z795 16),Z2025,(R (R Z2961 u123 123) u125 125),Z3997⟩,⟨(R (R Z1154 u31 31) u55 55),Z2223,Z3328,Z4120⟩⟩,⟨⟨Z300,(R (R Z1499 u95 95) u125 125),(R (R Z2537 u81 81) u114 114),Z3741⟩,⟨(R Z613 u80 80),(R u98 Z1837 98),(R Z2779 u22 22),Z3902⟩,⟨Z938,Z2080,Z3003,Z4030⟩,⟨(R u96 Z1216 96),Z2259,Z3496,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4165,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1285 u81 81) u90 90),Z2315,Z3577⟩,⟨(R u1 Z417 1),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z2641 u123 123),Z3808⟩,⟨Z652,(R u34 Z1906 34),Z2871,(R Z3931 u112 112)⟩,⟨Z1043,(R u34 Z2134 34),(R (R Z3122 u123 123) u128 128),Z4055⟩⟩,⟨⟨(R u65 Z130 65),Z1370,Z2342,Z3635⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1731 98),Z2681,Z3841⟩,⟨(R u16 (R u15 Z725 15) 16),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z2911 u128 128),(R Z3952 u112 112)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2197,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4093⟩⟩,⟨⟨(R u65 Z231 65),Z1447,(R u127 Z2420 127),Z3704⟩,⟨Z548,(R Z1794 u103 103),(R Z2747 u125 125),Z3877⟩,⟨(R u18 (R u1 Z838 1) 18),Z2056,Z2966,Z4009⟩,⟨(R Z1177 u95 95),Z2230,Z3339,(R Z4124 u112 112)⟩⟩,⟨⟨(R u15 Z314 15),Z1519,(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨(R Z617 u80 80),Z1850,Z2787,Z3908⟩,⟨(R (R Z964 u81 81) u84 84),Z2089,(R (R Z3017 u90 90) u114 114),Z4034⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z2271 u112 112),Z3521,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1297 18),(R Z2325 u125 125),Z3589⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1663 1) 34),Z2647,Z3817⟩,⟨(R Z665 u79 79),(R u34 Z1922 34),(R Z2881 u55 55),Z3936⟩,⟨(R u86 Z1052 86),(R u98 Z2154 98),(R Z3199 u61 61),Z4060⟩⟩,⟨⟨Z176,(R (R Z1392 u95 95) u123 123),Z2361,Z3644⟩,⟨Z516,(R u98 Z1739 98),(R (R Z2697 u84 84) u114 114),Z3849⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2011,(R (R Z2934 u59 59) u61 61),Z3957⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2209,(R u63 Z3269 63),Z4099⟩⟩,⟨⟨(R u65 Z239 65),Z1464,(R u16 Z2453 16),Z3719⟩,⟨(R Z561 u79 79),(R u34 Z1802 34),(R Z2751 u125 125),Z3883⟩,⟨Z917,(R (R Z2062 u103 103) u112 112),Z2977,Z4020⟩,⟨Z1182,Z2239,Z3462,Z4129⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u96 Z1529 96),Z2597,Z3784⟩,⟨Z624,(R u39 Z1866 39),(R u86 Z2794 86),Z3914⟩,⟨(R u18 Z971 18),Z2096,Z3087,Z4040⟩,⟨Z1236,Z2283,Z3538,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1341,Z2329,Z3596⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1689 65) 98),Z2655,Z3828⟩,⟨Z704,(R u98 Z1938 98),Z2892,Z3941⟩,⟨(R u86 Z1059 86),(R u98 Z2163 98),Z3222,Z4064⟩⟩,⟨⟨Z194,Z1403,Z2365,Z3665⟩,⟨Z522,(R u39 Z1752 39),(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨(R u16 (R u15 Z782 15) 16),(R u39 Z2017 39),Z2947,Z3981⟩,⟨Z1130,(R Z2219 u123 123),Z3318,(R Z4115 u112 112)⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z1473 u31 31) u61 61),Z2511,Z3733⟩,⟨(R u16 Z572 16),(R u98 Z1827 98),Z2756,Z3895⟩,⟨Z934,Z2068,Z2991,(R Z4025 u112 112)⟩,⟨(R (R Z1208 u22 22) u32 32),Z2252,Z3472,(R Z4133 u112 112)⟩⟩,⟨⟨(R u16 Z362 16),Z1536,(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨(R u15 Z631 15),Z1886,(R u127 Z2837 127),Z3918⟩,⟨(R u18 Z981 18),Z2112,(R Z3096 u59 59),Z4045⟩,⟨Z1251,(R (R Z2299 u47 47) u61 61),Z3543,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4162,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1280,Z2306,Z3572⟩,⟨(R Z404 u80 80),(R u96 Z1643 96),Z2630,Z3801⟩,⟨Z643,(R Z1901 u103 103),(R Z2855 u103 103),Z3926⟩,⟨Z1037,(R u34 Z2122 34),(R (R Z3118 u123 123) u128 128),Z4051⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1364 u31 31) u59 59),Z2335,Z3620⟩,⟨(R u65 Z452 65),(R u34 Z1723 34),Z2673,Z3835⟩,⟨(R Z721 u80 80),(R u39 Z1959 39),(R Z2907 u128 128),Z3948⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2193 u47 47) u59 59),(R (R Z3227 u125 125) u128 128),(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1430,(R Z2378 u112 112),Z3686⟩,⟨(R u15 Z531 15),Z1780,Z2729,Z3873⟩,⟨(R (R u16 Z803 16) u32 32),Z2028,(R Z2962 u123 123),(R Z3999 u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2224,Z3333,Z4121⟩⟩,⟨⟨(R u15 Z308 15),Z1500,(R (R Z2538 u81 81) u114 114),Z3756⟩,⟨(R Z614 u80 80),(R u98 Z1839 98),Z2781,Z3904⟩,⟨Z961,Z2083,(R (R Z3013 u90 90) u114 114),Z4031⟩,⟨(R u96 Z1217 96),Z2265,Z3500,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4166,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1286 u81 81) u90 90),Z2317,Z3578⟩,⟨(R u1 Z420 1),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R Z2642 u123 123),Z3809⟩,⟨Z653,(R u34 Z1910 34),Z2872,Z3932⟩,⟨(R Z1044 u22 22),(R u98 Z2145 98),Z3177,(R Z4056 u112 112)⟩⟩,⟨⟨Z139,Z1375,Z2343,Z3637⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1732 98),Z2690,Z3842⟩,⟨(R u16 (R u15 Z726 15) 16),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2912,Z3953⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2200,(R u63 Z3265 63),Z4094⟩⟩,⟨⟨(R u65 Z233 65),Z1452,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3706⟩,⟨Z554,(R Z1795 u103 103),(R Z2748 u125 125),Z3880⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2058 u103 103) u112 112),Z2968,Z4013⟩,⟨(R Z1179 u95 95),Z2231,Z3341,Z4125⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1521 u22 22) u32 32),(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨Z618,Z1852,(R u86 Z2788 86),(R Z3909 u112 112)⟩,⟨(R (R Z965 u81 81) u84 84),Z2091,Z3071,Z4036⟩,⟨(R u86 Z1224 86),(R Z2275 u112 112),Z3524,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1299 18),(R Z2326 u125 125),Z3591⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1666 1) 34),Z2652,Z3823⟩,⟨(R Z666 u79 79),(R u98 Z1932 98),(R Z2883 u55 55),Z3937⟩,⟨(R u86 Z1053 86),(R u98 Z2157 98),(R Z3200 u61 61),Z4061⟩⟩,⟨⟨Z185,(R (R Z1393 u95 95) u123 123),Z2362,Z3651⟩,⟨(R u15 Z518 15),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2699 u84 84) u114 114),Z3854⟩,⟨(R u16 (R u15 Z778 15) 16),(R u39 Z2013 39),(R (R Z2935 u59 59) u61 61),Z3958⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2214,(R u63 Z3270 63),Z4100⟩⟩,⟨⟨Z244,(R (R Z1469 u31 31) u61 61),(R Z2456 u47 47),Z3721⟩,⟨(R Z564 u79 79),(R u34 Z1811 34),(R Z2752 u125 125),Z3884⟩,⟨Z922,Z2064,Z2978,Z4021⟩,⟨Z1189,Z2240,Z3463,Z4130⟩⟩,⟨⟨Z329,(R u96 Z1530 96),Z2598,Z3787⟩,⟨Z626,(R u39 Z1867 39),(R u86 Z2795 86),Z3915⟩,⟨(R u18 Z972 18),Z2102,(R Z3092 u59 59),(R Z4041 u112 112)⟩,⟨Z1239,Z2285,Z3539,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1343,Z2330,Z3601⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1692 65) 98),Z2656,Z3829⟩,⟨Z715,(R u98 Z1942 98),Z2897,Z3943⟩,⟨Z1063,Z2170,Z3223,Z4081⟩⟩,⟨⟨(R u1 Z205 1),Z1404,Z2374,Z3670⟩,⟨(R u15 Z524 15),(R u39 Z1763 39),(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨(R u16 (R u15 Z784 15) 16),(R u39 Z2019 39),Z2948,Z3983⟩,⟨Z1141,(R Z2220 u123 123),Z3321,Z4116⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1495 u95 95) u125 125),Z2512,Z3735⟩,⟨Z594,(R u98 Z1828 98),Z2761,Z3896⟩,⟨Z935,Z2070,Z2992,Z4026⟩,⟨(R u96 (R u86 Z1210 86) 96),Z2253,Z3488,(R Z4135 u112 112)⟩⟩,⟨⟨(R Z400 u80 80),(R u96 (R u86 Z1540 86) 96),(R (R Z2619 u55 55) u59 59),Z3793⟩,⟨(R u15 Z632 15),Z1887,(R u127 Z2841 127),Z3920⟩,⟨(R u18 Z983 18),Z2114,Z3111,Z4046⟩,⟨Z1254,(R (R Z2300 u47 47) u61 61),Z3545,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4163,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1282 u81 81) u90 90),Z2307,Z3574⟩,⟨(R Z405 u80 80),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2633,Z3803⟩,⟨Z650,(R Z1904 u103 103),Z2859,Z3929⟩,⟨Z1038,(R u34 Z2125 34),(R (R Z3119 u123 123) u128 128),Z4052⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1366 u31 31) u59 59),Z2339,Z3632⟩,⟨Z486,(R u34 (R Z1729 u2 2) 34),Z2678,Z3837⟩,⟨Z722,(R u39 Z1962 39),(R Z2909 u128 128),Z3950⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z2195 u47 47) u59 59),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1439 96),(R Z2379 u112 112),Z3697⟩,⟨Z542,Z1781,Z2732,Z3874⟩,⟨(R u18 (R u1 Z833 1) 18),Z2031,(R (R Z2964 u123 123) u125 125),Z4005⟩,⟨Z1161,Z2226,Z3335,Z4122⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1507,(R (R Z2539 u81 81) u114 114),Z3758⟩,⟨Z615,(R u98 Z1840 98),Z2782,Z3905⟩,⟨Z962,Z2086,(R (R Z3015 u90 90) u114 114),Z4032⟩,⟨Z1218,Z2269,Z3503,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4167,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1290 18),Z2320,Z3579⟩,⟨(R u1 Z421 1),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R Z2645 u123 123),Z3810⟩,⟨Z654,(R u34 Z1911 34),Z2873,Z3934⟩,⟨(R Z1046 u22 22),(R u98 Z2148 98),Z3194,Z4057⟩⟩,⟨⟨(R Z163 u2 2),(R (R Z1389 u95 95) u123 123),Z2345,Z3639⟩,⟨Z512,(R u98 Z1735 98),(R (R Z2695 u84 84) u114 114),Z3847⟩,⟨(R u16 (R u15 Z729 15) 16),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2920,Z3955⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2201,(R u63 Z3266 63),Z4095⟩⟩,⟨⟨(R u65 Z237 65),Z1453,(R u16 Z2448 16),Z3716⟩,⟨Z558,Z1799,Z2749,Z3881⟩,⟨(R u18 Z891 18),(R (R Z2059 u103 103) u112 112),Z2969,Z4017⟩,⟨(R Z1180 u95 95),Z2233,Z3352,Z4127⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1526 u22 22) u32 32),(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨(R u15 Z621 15),(R u39 Z1854 39),(R u86 Z2789 86),Z3912⟩,⟨(R (R Z966 u81 81) u84 84),Z2093,Z3085,Z4037⟩,⟨(R u96 Z1228 96),Z2276,Z3525,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1303 18),(R Z2327 u125 125),Z3594⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1668 1) 34),Z2653,Z3826⟩,⟨(R Z670 u79 79),(R u98 Z1936 98),(R Z2884 u55 55),Z3938⟩,⟨(R u86 Z1057 86),(R u98 Z2160 98),(R Z3201 u61 61),Z4062⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1394,Z2363,Z3654⟩,⟨(R u15 Z519 15),Z1746,Z2700,Z3858⟩,⟨(R u16 (R u15 Z779 15) 16),(R u39 Z2014 39),(R (R Z2938 u59 59) u61 61),Z3959⟩,⟨(R u86 Z1126 86),(R Z2217 u123 123),(R u63 Z3272 63),Z4102⟩⟩,⟨⟨Z275,(R (R Z1470 u31 31) u61 61),Z2488,Z3722⟩,⟨Z565,Z1824,Z2753,Z3885⟩,⟨Z924,Z2065,Z2989,Z4023⟩,⟨Z1192,Z2242,Z3465,Z4131⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u86 Z1534 86),Z2604,Z3789⟩,⟨Z628,(R u39 Z1868 39),(R u86 Z2799 86),Z3916⟩,⟨(R u18 Z973 18),Z2103,(R Z3093 u59 59),Z4042⟩,⟨Z1247,Z2294,Z3540,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1349,Z2331,Z3602⟩,⟨(R u65 Z447 65),(R u98 (R u65 Z1694 65) 98),Z2664,Z3830⟩,⟨(R Z718 u80 80),(R u98 Z1948 98),Z2898,Z3944⟩,⟨Z1064,Z2172,(R (R Z3224 u125 125) u128 128),Z4082⟩⟩,⟨⟨(R u1 Z206 1),(R Z1420 u32 32),Z2375,Z3680⟩,⟨(R u15 Z525 15),(R u39 Z1764 39),(R (R Z2724 u55 55) u61 61),Z3863⟩,⟨(R u16 (R u15 Z786 15) 16),(R u39 Z2020 39),(R (R Z2959 u123 123) u125 125),Z3985⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2221 u123 123),Z3325,Z4118⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z1496 u95 95) u125 125),Z2513,Z3738⟩,⟨Z599,(R u98 Z1829 98),Z2767,Z3900⟩,⟨Z936,Z2076,Z2994,Z4028⟩,⟨(R u86 Z1211 86),Z2257,Z3493,(R Z4136 u112 112)⟩⟩,⟨⟨(R Z401 u80 80),(R u96 (R u86 Z1541 86) 96),(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨(R u15 Z634 15),Z1888,(R u127 Z2843 127),Z3922⟩,⟨(R u18 Z985 18),Z2115,Z3112,Z4047⟩,⟨Z1259,(R (R Z2302 u47 47) u61 61),Z3550,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4164,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1283 u81 81) u90 90),Z2313,Z3575⟩,⟨Z406,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2636,Z3806⟩,⟨Z651,Z1905,Z2870,Z3930⟩,⟨Z1039,(R u34 Z2131 34),(R (R Z3120 u123 123) u128 128),Z4054⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1367 u31 31) u59 59),Z2341,Z3633⟩,⟨Z498,(R u98 Z1730 98),Z2679,Z3840⟩,⟨(R Z723 u80 80),(R u39 Z1971 39),(R Z2910 u128 128),Z3951⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z2196 u47 47) u59 59),(R u127 Z3260 127),Z4091⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1444 u84 84) u90 90),(R Z2381 u112 112),Z3703⟩,⟨Z547,Z1792,Z2738,Z3875⟩,⟨(R u18 (R u1 Z836 1) 18),Z2053,Z2965,Z4007⟩,⟨(R Z1176 u95 95),Z2229,Z3337,Z4123⟩⟩,⟨⟨(R u39 Z310 39),Z1510,(R u34 (R u18 Z2551 18) 34),Z3762⟩,⟨(R Z616 u80 80),(R u98 Z1841 98),(R u86 Z2783 86),Z3907⟩,⟨Z963,Z2088,(R (R Z3016 u90 90) u114 114),Z4033⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z2270 u112 112),Z3510,Z4141⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u18 Z1293 18),(R Z2323 u125 125),Z3585⟩,⟨(R u1 Z423 1),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z2646 u123 123),Z3813⟩,⟨Z664,(R u34 Z1916 34),(R Z2880 u55 55),Z3935⟩,⟨(R u86 Z1051 86),(R u98 Z2151 98),(R Z3198 u61 61),Z4059⟩⟩,⟨⟨Z172,(R (R Z1390 u95 95) u123 123),Z2349,Z3641⟩,⟨Z515,(R u98 Z1736 98),(R (R Z2696 u84 84) u114 114),Z3848⟩,⟨(R u15 Z735 15),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2933 u59 59) u61 61),Z3956⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2207,(R u63 Z3267 63),Z4096⟩⟩,⟨⟨(R u65 Z238 65),Z1455,(R u16 Z2450 16),Z3718⟩,⟨(R Z559 u79 79),(R u34 Z1801 34),(R Z2750 u125 125),Z3882⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R Z2061 u103 103) u112 112),Z2972,Z4018⟩,⟨(R Z1181 u95 95),Z2235,Z3445,Z4128⟩⟩,⟨⟨(R u39 Z319 39),(R u96 (R u86 Z1528 86) 96),Z2594,Z3774⟩,⟨(R u15 Z622 15),(R u39 Z1855 39),Z2793,Z3913⟩,⟨(R (R Z967 u81 81) u84 84),Z2094,Z3086,Z4039⟩,⟨Z1235,Z2281,Z3536,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1306 18),(R Z2328 u125 125),Z3595⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1669 1) 34),Z2654,Z3827⟩,⟨Z671,(R u98 Z1937 98),Z2886,Z3939⟩,⟨(R u86 Z1058 86),(R u98 Z2161 98),Z3220,Z4063⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1398,Z2364,Z3661⟩,⟨Z521,(R u39 Z1751 39),Z2710,Z3859⟩,⟨(R u16 (R u15 Z781 15) 16),(R u39 Z2016 39),Z2946,Z3960⟩,⟨Z1129,Z2218,Z3317,Z4114⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1471 u31 31) u61 61),Z2499,Z3724⟩,⟨(R u16 Z571 16),(R u98 Z1826 98),Z2755,Z3886⟩,⟨Z926,Z2067,Z2990,Z4024⟩,⟨(R (R Z1203 u22 22) u32 32),Z2243,Z3467,Z4132⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u86 Z1535 86),(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨(R u15 Z630 15),Z1877,(R u127 Z2834 127),Z3917⟩,⟨(R u18 Z974 18),Z2106,(R Z3094 u59 59),Z4044⟩,⟨Z1248,(R (R Z2297 u47 47) u61 61),Z3542,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1355,Z2332,Z3603⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1695 65) 98),Z2665,Z3831⟩,⟨(R Z719 u80 80),(R u98 Z1949 98),Z2904,Z3945⟩,⟨Z1069,Z2185,(R (R Z3225 u125 125) u128 128),Z4083⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1426 96),(R Z2376 u112 112),Z3683⟩,⟨(R u15 Z529 15),(R u39 Z1765 39),(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨(R u16 Z790 16),(R u39 Z2021 39),(R (R Z2960 u123 123) u125 125),Z3995⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2222 u123 123),Z3327,Z4119⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1497 u95 95) u125 125),Z2525,Z3739⟩,⟨Z607,(R u98 Z1836 98),(R Z2778 u22 22),Z3901⟩,⟨Z937,Z2077,Z2997,Z4029⟩,⟨(R u86 Z1212 86),Z2258,Z3495,(R Z4137 u112 112)⟩⟩,⟨⟨Z402,(R u96 Z1542 96),Z2623,Z3799⟩,⟨Z637,Z1898,(R u127 Z2847 127),Z3923⟩,⟨Z995,Z2117,Z3113,Z4048⟩,⟨Z1274,Z2303,Z3551,Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
