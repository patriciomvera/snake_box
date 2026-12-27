import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2577228 : Store4 := (node (node (node (node (node (lf 155655) (lf 92487031319405306755432466) (lf 122610379350171) (lf 1179715)) (node (lf 113811198697611) (lf 68723570860085) (lf 16712016103) (lf 117659958689846)) (node (lf 6107127827) (lf 1044953874296258696) (lf 1990771) (lf 136354072559706)) (node (lf 1908913) (lf 102158438020455122562727954) (lf 3195139) (lf 1908913))) (node (node (lf 10134610055) (lf 31339772796967) (lf 139103053766813) (lf 12483493946)) (node (lf 5570256915) (lf 581699) (lf 130307900137643) (lf 138550948364346)) (node (lf 981886983818403978) (lf 129207314800843) (lf 66528306159669) (lf 981886983818403978)) (node (lf 129204361715851) (lf 14564368595) (lf 3178801) (lf 129204361715851))) (node (node (lf 2885902347) (lf 171527639580724) (lf 133606435250403) (lf 1573020)) (node (lf 116558434312338) (lf 116561924391106) (lf 110016382146554406048989228) (lf 14362894422)) (node (lf 221199) (lf 15906480269) (lf 8121122920) (lf 221199)) (node (lf 26391433527334) (lf 122610110882003) (lf 3342661) (lf 26391433527334))) (node (node (lf 112710479093899) (lf 33539064422427) (lf 1071984270166999238) (lf 14630469667)) (node (lf 118209782145159) (lf 127008023109831) (lf 16040943823) (lf 128656685744206)) (node (lf 11745419399) (lf 647245) (lf 68727262249020) (lf 11745419399)) (node (lf 132504104607919) (lf 119311441764505) (lf 3309933) (lf 132504104607919)))) (node (node (node (lf 1597575) (lf 133603213598867) (lf 122610245001371) (lf 14630912090)) (node (lf 927837190414786694) (lf 139101174472891) (lf 16712016073) (lf 131953610063926)) (node (lf 50031738707979) (lf 58829979639883) (lf 63779392602162) (lf 16241279077)) (node (lf 1044936280432230536) (lf 133605361361107) (lf 3326211) (lf 1044936280432230536))) (node (node (lf 13355901063) (lf 30790016876566) (lf 995415378645057692) (lf 13825671246)) (node (lf 12013707411) (lf 1630403) (lf 1071986469458690250) (lf 14362869846)) (node (lf 121508719730843) (lf 8043708269824413548682) (lf 112434676543674628493180980) (lf 121508719730843)) (node (lf 128654538793098) (lf 14832836821) (lf 3162419) (lf 128654538793098))) (node (node (lf 10403029131) (lf 136902151184567) (lf 827491) (lf 14631010394)) (node (lf 5838659603) (lf 56630687948871) (lf 132507057873101) (lf 15436636262)) (node (lf 319523) (lf 5302214671) (lf 136905641238745) (lf 319523)) (node (lf 792729753094504590) (lf 122610110881943) (lf 3342667) (lf 792729753094504590))) (node (node (lf 1171471) (lf 32989308600346) (lf 1071983720075411622) (lf 16912449571)) (node (lf 119307280507029) (lf 7896134315035445444742) (lf 16040714415) (lf 119861129461846)) (node (lf 15503515783) (lf 925769) (lf 139104664395965) (lf 15503515783)) (node (lf 16174686353) (lf 136903762026649) (lf 3309941) (lf 16174686353)))) (node (node (node (lf 106662426919046) (lf 3825639475) (lf 999920078253867162) (lf 16107307120)) (node (lf 79724123619464) (lf 138551351550138) (lf 58830516477995) (lf 113262180548666)) (node (lf 102814874558603) (lf 99739700883462732043010058) (lf 134706483585203) (lf 138553901154406)) (node (lf 58827831877675) (lf 133605092909203) (lf 3195173) (lf 58827831877675))) (node (node (lf 10268778631) (lf 100617327796375) (lf 14967070927) (lf 15436284006)) (node (lf 12013756563) (lf 630857) (lf 1071985919098699946) (lf 15705047146)) (node (lf 121508719730829) (lf 630859) (lf 139104664576213) (lf 121508719730829)) (node (lf 7315234859) (lf 14832803989) (lf 3277113) (lf 7315234859))) (node (node (lf 11476787339) (lf 12953526425) (lf 1892455) (lf 16107405424)) (node (lf 5838921751) (lf 98530627489893313900199942) (lf 131957302051020) (lf 16107724912)) (node (lf 1315106070263595042) (lf 122609439694991) (lf 136905574121688) (lf 1315106070263595042)) (node (lf 1071952929991475342) (lf 118211661586583) (lf 3318163) (lf 1071952929991475342))) (node (node (lf 3154239495) (lf 103916399583387) (lf 66527500755017) (lf 113261375242286)) (node (lf 828746454143238280) (lf 598087) (lf 7584194609) (lf 131955757547606)) (node (lf 127005875298439) (lf 63228026200147) (lf 139104597278908) (lf 127005875298439)) (node (lf 32439284441139) (lf 1117012018828214424) (lf 3219847) (lf 32439284441139)))) (node (node (node (lf 2617434119) (lf 7852204085) (lf 139103053766869) (lf 1278104)) (node (lf 96766755176584) (lf 12953551032) (lf 58830449360938) (lf 126456320278586)) (node (lf 120409073868939) (lf 113813212455051) (lf 133605831098546) (lf 133057014022256)) (node (lf 90068884478223274941366282) (lf 8929188018558074372242) (lf 3326245) (lf 90068884478223274941366282))) (node (node (lf 13490135177) (lf 101167352037526) (lf 63229100089443) (lf 16644243576)) (node (lf 1220629) (lf 1745091) (lf 68726792478797) (lf 16913006716)) (node (lf 990895282651873420) (lf 15906480331) (lf 138554908754132) (lf 990895282651873420)) (node (lf 1433647) (lf 5839142982) (lf 3350935) (lf 1433647))) (node (node (lf 13624500363) (lf 1116998273120780440) (lf 57181517430822) (lf 1572899)) (node (lf 100615582834823) (lf 127007486189767) (lf 16175194343) (lf 117661569302606)) (node (lf 56628003266567) (lf 1071970524325265550) (lf 136904768684216) (lf 56628003266567)) (node (lf 12953460911) (lf 972895731106496662) (lf 3178857) (lf 12953460911))) (node (node (lf 113809185431691) (lf 103366643761306) (lf 136905372803303) (lf 12886392886)) (node (lf 972878684850667656) (lf 15638012103) (lf 1085498367919587504) (lf 14630559834)) (node (lf 1368201) (lf 63227757748243) (lf 1958111) (lf 1368201)) (node (lf 32439284424723) (lf 6107578394) (lf 11678122030) (lf 32439284424723))))) (node (node (node (node (lf 9518817198302440800262) (lf 102816619585683) (lf 121510733439179) (lf 1597584)) (node (lf 113811198697607) (lf 68723570860077) (lf 136905372803273) (lf 119858981978166)) (node (lf 3959644171) (lf 1663051) (lf 63228563054643) (lf 138553095848026)) (node (lf 1515657) (lf 120410953392339) (lf 3227907) (lf 1515657))) (node (node (lf 11208351879) (lf 30239992635415) (lf 139103053717661) (lf 1573016)) (node (lf 5570453523) (lf 614467) (lf 131407411962027) (lf 1572931)) (node (lf 981886983751221386) (lf 120410416439435) (lf 68727329415221) (lf 981886983751221386)) (node (lf 129205167022219) (lf 14832804051) (lf 3211569) (lf 129205167022219))) (node (node (lf 5033385995) (lf 171531867463732) (lf 128658297348290) (lf 1597596)) (node (lf 116558702747794) (lf 1630279) (lf 110016824868412175078228012) (lf 14631329882)) (node (lf 188431) (lf 1062970472097464460) (lf 66528238960696) (lf 188431)) (node (lf 26391433527310) (lf 119311441748167) (lf 3211591) (lf 26391433527310))) (node (node (lf 112710479126669) (lf 32439015923739) (lf 1071984270166999206) (lf 15435874339)) (node (lf 819738705199775878) (lf 118211393151111) (lf 16040943791) (lf 131955220676686)) (node (lf 15503581351) (lf 647241) (lf 8389558332) (lf 15503581351)) (node (lf 132503030849681) (lf 136903762043081) (lf 3342701) (lf 132503030849681)))) (node (node (node (lf 1204363) (lf 102266796662930) (lf 120410684874907) (lf 1179749)) (node (lf 927837190347636870) (lf 139100906021021) (lf 1117024664621465800) (lf 12886425658)) (node (lf 10404369013426299748362) (lf 50033081278475) (lf 63228495937586) (lf 128658296356966)) (node (lf 1400875) (lf 120410819158163) (lf 3350935) (lf 1400875))) (node (node (lf 13356032135) (lf 30239925518358) (lf 1135028616763703452) (lf 14362542166)) (node (lf 10403111059) (lf 1663171) (lf 1071986469458690218) (lf 14631305306)) (node (lf 103914386137229) (lf 8634004080183119200394) (lf 112434676557187076642734132) (lf 103914386137229)) (node (lf 128655344099466) (lf 16443449557) (lf 3277107) (lf 128655344099466))) (node (node (lf 11476770955) (lf 12416639129) (lf 860261) (lf 1278053)) (node (lf 47832446984211) (lf 47834057990151) (lf 139104127639757) (lf 15704342595)) (node (lf 352291) (lf 43435743043599) (lf 136905641238713) (lf 352291)) (node (lf 1071953480082866342) (lf 119311441649815) (lf 3162451) (lf 1071953480082866342))) (node (node (lf 3154239499) (lf 32438948806682) (lf 1908841) (lf 12886327342)) (node (lf 101715094462601) (lf 8486430125394151096454) (lf 1974385) (lf 14362124374)) (node (lf 100617059360903) (lf 1728595) (lf 139104127525053) (lf 100617059360903)) (node (lf 132504104607889) (lf 136903761928345) (lf 3342709) (lf 132504104607889)))) (node (node (node (lf 1105927) (lf 4094074931) (lf 999920078253801626) (lf 16241524850)) (node (lf 792713258540826760) (lf 138551351550108) (lf 59380809351242) (lf 117660227125306)) (node (lf 120407060603019) (lf 99740291179273090748661770) (lf 134156727894226) (lf 131957099724906)) (node (lf 32438747488267) (lf 133605361344659) (lf 3227941) (lf 32438747488267))) (node (node (lf 10268844169) (lf 101167352135846) (lf 14967038159) (lf 15704719466)) (node (lf 14161240211) (lf 11953940565911115726914) (lf 1941613) (lf 16107700336)) (node (lf 846763051944411276) (lf 7315497035) (lf 139104933028053) (lf 846763051944411276)) (node (lf 4094042157) (lf 16443416725) (lf 3309881) (lf 4094042157))) (node (node (lf 13624270987) (lf 16711688377) (lf 57731273482311) (lf 16644276344)) (node (lf 47832446984199) (lf 98531217785703672605851654) (lf 138554371817676) (lf 16241942642)) (node (lf 1368103) (lf 131405532684431) (lf 136905574121656) (lf 1368103)) (node (lf 1450033) (lf 122609976533143) (lf 3162467) (lf 1450033))) (node (node (lf 43433863536647) (lf 102816351084699) (lf 13282160193960349040712) (lf 117659421818926)) (node (lf 972861642219094152) (lf 7047028807) (lf 62129655578672) (lf 133055269191766)) (node (lf 1035927981531652230) (lf 63227623530515) (lf 139104060407996) (lf 1035927981531652230)) (node (lf 63225610018867) (lf 1794139) (lf 1245328) (lf 63225610018867)))) (node (node (node (lf 4764917767) (lf 7852236853) (lf 121510733455517) (lf 1245219)) (node (lf 1812127763) (lf 12953551024) (lf 131407546245323) (lf 128655343566906)) (node (lf 837755303000948874) (lf 129207314784459) (lf 2007157) (lf 136355548954736)) (node (lf 90068884532266470469812234) (lf 8929206032956583854226) (lf 3211559) (lf 90068884532266470469812234))) (node (node (lf 1138699) (lf 100617260679318) (lf 106993846205060452603936802) (lf 16912679036)) (node (lf 86321931657363) (lf 1679561) (lf 68726792478765) (lf 13825065027)) (node (lf 8117414155484147122316) (lf 13758980237) (lf 138555110105300) (lf 8117414155484147122316)) (node (lf 26941189349415) (lf 5839142934) (lf 3178821) (lf 26941189349415))) (node (node (lf 7453250302387237781643) (lf 1531963) (lf 56631426072614) (lf 1597475)) (node (lf 118207768879239) (lf 113812943986823) (lf 16175194319) (lf 119860592590926)) (node (lf 10847144907794593103878) (lf 1071978770998050958) (lf 1121530463204868280) (lf 10847144907794593103878)) (node (lf 11879702673) (lf 999917878962077846) (lf 3342697) (lf 11879702673))) (node (node (lf 96216999387271) (lf 846779546229620890) (lf 132506789404873) (lf 12214362166)) (node (lf 972878684850651272) (lf 13490512009) (lf 132507124990128) (lf 126458467762266)) (node (lf 1908903) (lf 63228026183699) (lf 1949918) (lf 1908903)) (node (lf 63225878470707) (lf 6107512858) (lf 12214992950) (lf 63225878470707))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 121510733439131) (lf 13825605710)) (node (lf 783705509597364358) (lf 1423205656064065580) (lf 16712081641) (lf 126456051843126)) (node (lf 6107127819) (lf 50033081294923) (lf 63779392733266) (lf 15435874405)) (node (lf 1908921) (lf 133605092925651) (lf 3285391) (lf 1908921))) (node (node (lf 13355835527) (lf 30790016974886) (lf 139103053652125) (lf 1245251)) (node (lf 10134659219) (lf 680003) (lf 131407411765419) (lf 1597632)) (node (lf 121506572230805) (lf 129206509461643) (lf 68727597867093) (lf 121506572230805)) (node (lf 102266259726474) (lf 16443416787) (lf 3244337) (lf 102266259726474))) (node (node (lf 5033517067) (lf 12953526455) (lf 133056343859394) (lf 13825704014)) (node (lf 1237015) (lf 47834058006599) (lf 110016824881924623227781164) (lf 1597541)) (node (lf 1812127759) (lf 1695823) (lf 8121122872) (lf 1812127759)) (node (lf 26391433494542) (lf 119311441748119) (lf 3342663) (lf 26391433494542))) (node (node (lf 112159850864778) (lf 32989308665898) (lf 8781695141208057757862) (lf 15704342563)) (node (lf 963870385950048390) (lf 127007486173319) (lf 16040911055) (lf 136353267253326)) (node (lf 12282290311) (lf 925775) (lf 8389492796) (lf 12282290311)) (node (lf 12953460881) (lf 119311441666201) (lf 3285391) (lf 12953460881)))) (node (node (node (lf 1597579) (lf 133053122240658) (lf 999920078253867210) (lf 15436218470)) (node (lf 79724190736521) (lf 139101174472861) (lf 1925227) (lf 12482797626)) (node (lf 102814874558611) (lf 58829174300683) (lf 134706483716307) (lf 131956831289446)) (node (lf 32438747504683) (lf 133605361377491) (lf 3244315) (lf 32438747504683))) (node (node (lf 7305658333200028598407) (lf 101717107957927) (lf 1135028616763637916) (lf 14630977626)) (node (lf 12013723795) (lf 1728707) (lf 1071986469458493610) (lf 1572965)) (node (lf 121506572181645) (lf 8634058123378647646346) (lf 139104933028083) (lf 121506572181645)) (node (lf 3288703019) (lf 14564368533) (lf 3309875) (lf 3288703019))) (node (node (lf 13624254603) (lf 16711622839) (lf 893029) (lf 15436316774)) (node (lf 3691175943) (lf 56630151012359) (lf 139104396091597) (lf 15705071722)) (node (lf 417827) (lf 43435675926542) (lf 136905641107641) (lf 417827)) (node (lf 1071953480082866318) (lf 122609976631495) (lf 3293523) (lf 1071953480082866318))) (node (node (lf 5301723147) (lf 103916399648939) (lf 66528037642343) (lf 11677491246)) (node (lf 119307280507017) (lf 8486466154191170060422) (lf 7584194665) (lf 126458199326806)) (node (lf 127005875364007) (lf 50033618231379) (lf 139104597410012) (lf 127005875364007)) (node (lf 1080969475564880016) (lf 1117012018962530504) (lf 3252619) (lf 1080969475564880016)))) (node (node (node (lf 1543626759) (lf 7852171315) (lf 990912328639266970) (lf 16644178040)) (node (lf 96766755192972) (lf 106115490054320) (lf 59380809351210) (lf 119859250413626)) (node (lf 120409073885339) (lf 120410416455883) (lf 134156727894194) (lf 136355146301546)) (node (lf 58827831894059) (lf 8929206034056162730178) (lf 3260709) (lf 58827831894059))) (node (node (lf 110511187435657) (lf 101167352135830) (lf 122610177982670) (lf 16107372656)) (node (lf 14161436819) (lf 1646787) (lf 68727060930667) (lf 16241918066)) (node (lf 990878240020267148) (lf 893005) (lf 138555110105330) (lf 990878240020267148)) (node (lf 7315267629) (lf 9003002018649834406036) (lf 3277117) (lf 7315267629))) (node (node (lf 11476885643) (lf 136902151184537) (lf 57181517660230) (lf 16912711804)) (node (lf 100615582834835) (lf 98531217821732469624815622) (lf 138554573168844) (lf 16644595832)) (node (lf 30239724199943) (lf 1071978770998051014) (lf 136905573990584) (lf 30239724199943)) (node (lf 62125695688749) (lf 999917878962176198) (lf 3309923) (lf 62125695688749))) (node (node (lf 5301985295) (lf 103366643826858) (lf 13282196222757368004680) (lf 131953073193006)) (node (lf 972878684850667668) (lf 860233) (lf 132507057856689) (lf 136353804124246)) (node (lf 1450151) (lf 63228026216531) (lf 1139544861982818492) (lf 1450151)) (node (lf 63225878454323) (lf 50033349713947) (lf 1278096) (lf 63225878454323)))) (node (node (node (lf 10134560903) (lf 4279914871868140961812) (lf 139103053766861) (lf 11678187566)) (node (lf 5570224147) (lf 12953518256) (lf 131407546245291) (lf 131953878499386)) (node (lf 981870491076804746) (lf 120410282221707) (lf 68727597867123) (lf 138554572243056)) (node (lf 102816082649227) (lf 1744981) (lf 3309867) (lf 102816082649227))) (node (node (lf 2885804043) (lf 1515577) (lf 106994141352965631956762658) (lf 1277987)) (node (lf 117108257235091) (lf 1745097) (lf 68727060930637) (lf 13826023502)) (node (lf 990895282651824268) (lf 15906611405) (lf 2039929) (lf 990895282651824268)) (node (lf 26941189349391) (lf 5839044630) (lf 3227973) (lf 26941189349391))) (node (node (lf 86321394720907) (lf 33539064487979) (lf 128108608643239) (lf 13825064995)) (node (lf 118209782161559) (lf 127008023060679) (lf 16175194287) (lf 13825253454)) (node (lf 10847144912192639614982) (lf 1071978770998018190) (lf 2072701) (lf 10847144912192639614982)) (node (lf 16174686383) (lf 999917328870719638) (lf 3178861) (lf 16174686383))) (node (node (lf 113809185431687) (lf 102816283967642) (lf 16175145191) (lf 13087719478)) (node (lf 1269787) (lf 15638143177) (lf 132507124957360) (lf 128657491050586)) (node (lf 1515697) (lf 102157552558725185994768402) (lf 3162371) (lf 1515697)) (node (lf 63225610002451) (lf 50033282596890) (lf 12483428410) (lf 63225610002451))))) (node (node (node (node (lf 1204359) (lf 133602945163411) (lf 122610245066955) (lf 14362476630)) (node (lf 927837190414786698) (lf 106115557187741) (lf 16175145161) (lf 128655075131446)) (node (lf 6107389979) (lf 58829174317131) (lf 63779392733234) (lf 16107044965)) (node (lf 1908873) (lf 118211795902611) (lf 3293443) (lf 1908873))) (node (node (lf 11208417415) (lf 30790016974870) (lf 1135028616763703500) (lf 1597592)) (node (lf 10403094675) (lf 811075) (lf 129207851638955) (lf 13825998926)) (node (lf 103914386186381) (lf 129207314768011) (lf 68727597867061) (lf 103914386186381)) (node (lf 128655344124075) (lf 14295916693) (lf 3309873) (lf 128655344124075))) (node (node (lf 9597722763) (lf 106115288719513) (lf 133056612294850) (lf 14362574934)) (node (lf 3691175955) (lf 56630687899719) (lf 139104396091627) (lf 15435874371)) (node (lf 1745010702) (lf 5302214727) (lf 8121024568) (lf 1745010702)) (node (lf 25841342136334) (lf 122610110881991) (lf 3244363) (lf 25841342136334))) (node (node (lf 112160656171146) (lf 32989308665882) (lf 1071984270166769830) (lf 16107044899)) (node (lf 84122774184073) (lf 127008023044231) (lf 16040911023) (lf 138552290541646)) (node (lf 15503646887) (lf 925773) (lf 139104664527037) (lf 15503646887)) (node (lf 16174817457) (lf 136903762043033) (lf 3277173) (lf 16174817457)))) (node (node (node (lf 1597587) (lf 133053390676114) (lf 8191345281055680184474) (lf 15704653930)) (node (lf 792713258540826760) (lf 105565801365660) (lf 59930565173291) (lf 13087752250)) (node (lf 120407060603027) (lf 58829979607051) (lf 134706483716275) (lf 136354877866086)) (node (lf 58827026571307) (lf 120410953375891) (lf 3178789) (lf 58827026571307))) (node (node (lf 84122371432583) (lf 101717107957911) (lf 14967070935) (lf 1245285)) (node (lf 14161207443) (lf 1859779) (lf 1062978719843958954) (lf 15436611686)) (node (lf 121508719730837) (lf 1679437) (lf 136905641320661) (lf 121508719730837)) (node (lf 4094009387) (lf 16443482325) (lf 3211577) (lf 4094009387))) (node (node (lf 10403045515) (lf 136901614297241) (lf 958565) (lf 15704752234)) (node (lf 5838659591) (lf 56630687883271) (lf 138554573168874) (lf 16107044931)) (node (lf 811043) (lf 113813078204559) (lf 136904835801273) (lf 811043)) (node (lf 1071953480082833550) (lf 122609976631447) (lf 3342675) (lf 1071953480082833550))) (node (node (lf 43433863536651) (lf 103916399648923) (lf 62129454243913) (lf 13087653934)) (node (lf 119307280490633) (lf 1646665) (lf 62129722695729) (lf 128657222615126)) (node (lf 127005338427527) (lf 63227757764691) (lf 139104597409980) (lf 127005338427527)) (node (lf 1466419) (lf 977398781112287384) (lf 3187075) (lf 1466419)))) (node (node (node (lf 4764852231) (lf 4094107701) (lf 999919527894007962) (lf 16912613500)) (node (lf 96766755192968) (lf 106115490054320) (lf 59380809154602) (lf 12483076154)) (node (lf 120409073868947) (lf 129206509478091) (lf 134156727763122) (lf 138554169589866)) (node (lf 58827026554891) (lf 8043744303020015894674) (lf 3309861) (lf 58827026554891))) (node (node (lf 13490069641) (lf 828762948696850582) (lf 1859683) (lf 16241590386)) (node (lf 7748434236364146507923) (lf 1679555) (lf 62129722712109) (lf 16644571256)) (node (lf 990895282651873428) (lf 14832738507) (lf 136355885498580) (lf 990895282651873428)) (node (lf 7315365933) (lf 1761367) (lf 3309885) (lf 7315365933))) (node (node (lf 13624369291) (lf 16711622809) (lf 57181517660198) (lf 12482723875)) (node (lf 118207768879251) (lf 118211393167559) (lf 16175194347) (lf 16913031292)) (node (lf 56628540203047) (lf 999912930287337614) (lf 1121530463204868280) (lf 56628540203047)) (node (lf 167133284016172) (lf 999917878962176150) (lf 3342691) (lf 167133284016172))) (node (node (lf 96216999387275) (lf 103366643826842) (lf 13282196226605860028488) (lf 102266795671606)) (node (lf 7969822186296669536392) (lf 14564270279) (lf 132507124990184) (lf 138552827412566)) (node (lf 1515687) (lf 50033618214931) (lf 1139544861982818492) (lf 1515687)) (node (lf 63225475784723) (lf 6107578442) (lf 1179683) (lf 63225475784723)))) (node (node (node (lf 13355786375) (lf 1499191) (lf 121510733389981) (lf 12215058486)) (node (lf 3422773267) (lf 106115490054320) (lf 130307900334251) (lf 136351925076026)) (node (lf 981886983818403986) (lf 129206375243915) (lf 66528306159701) (lf 138555109113976)) (node (lf 129205167055019) (lf 7852433491) (lf 3326251) (lf 129205167055019))) (node (node (lf 5033287691) (lf 66524279136309) (lf 106994141370980030466244642) (lf 12483526714)) (node (lf 117108525703317) (lf 1745101) (lf 68727060930605) (lf 14362001475)) (node (lf 221207) (lf 14832738445) (lf 66528306077753) (lf 221207)) (node (lf 25841409253391) (lf 47834259308566) (lf 3293509) (lf 25841409253391))) (node (node (lf 112709673787531) (lf 33539064487963) (lf 127008828350631) (lf 14362001443)) (node (lf 118209782145171) (lf 118210990497927) (lf 16040943847) (lf 126457662455886)) (node (lf 12282355879) (lf 8781650092016033906830) (lf 8389558380) (lf 12282355879)) (node (lf 106114751783057) (lf 136903762043093) (lf 3244397) (lf 106114751783057))) (node (node (lf 113811198713999) (lf 1548349) (lf 136904835915977) (lf 113261912113206)) (node (lf 3959644179) (lf 14564270217) (lf 132506990739632) (lf 131956025983066)) (node (lf 1450121) (lf 102158438002440724053245970) (lf 3187075) (lf 1450121)) (node (lf 92487031301390908245950482) (lf 122610379350227) (lf 1573008) (lf 92487031301390908245950482))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b92261c44d0985 0x1c8e38d872186ca 0x1c9615082a708a9 0x1c9e0a4814f08ad) (w 0x212394c05106b5 0x841ae472b80a2 0x1cbe22084608e5b 0x1502398c3e50581)) (q (w 0x41c34c473388da 0x17442cb47358df6 0x1cde15981510b7e 0x103239cc1770469) (w 0xb841aa473b8642 0x1cfe029835c8e7b 0xb023a0c3430581 0x13c1ad47438632))) (q (q (w 0x1d1e18b835a8e8b 0x7023a4c19f03a1 0x62c13c474b82ae 0x1d3e0e180fd0e9b) (w 0x1d4606c816b0471 0x8d23a9c20504e9 0x36c1ed4755818a 0x1d660ca81c28eaf)) (q (w 0x16a23adc2090021 0x7fc2c785a98bde 0x131c27b475d82a2 0x1d8614681388ebf) (w 0x15623b1c16d08c5 0x14b428b476587ce 0x1da626384a88ecf 0x1dae35c82870d41)))) (q (q (q (w 0x1dac146828b0d15 0x1db614582768ed7 0x423b7c25101f5 0x92c07847718d82) (w 0x1dd6131822a8ee7 0x423bbc1e70539 0x1a3c34a810f0226 0x1dee36180108ef3)) (q (w 0x1de408a810d0222 0x1df636b80108ef3 0x423bfc6a50021 0xc5420947818d1e) (w 0xf843984783883a 0x1e1611e82288e63 0x47e090800b023d 0x48635384e90cd5))) (q (q (w 0x46e006800f0235 0x1e1e15582ad0819 0x423c4c1ef04cd 0x5b411d478b8cfa) (w 0x1e3e20e82c08f1b 0x16aa3c8c24f0469 0x16162ca82010b0a 0x16622d5c5bb0565)) (q (w 0x7422c5c1510b16 0x14b42aa4599809e 0x1e560bd85588f27 0x9d23cbc28904ed) (w 0xf723ccc27700aa 0x12b23cdc2a9055a 0x13a42bd479d833e 0x1e8629685148f3f))))) (q (q (q (q (w 0x15423d1c4410955 0x11e437647a58a5a 0xaa417647a78de2 0x1adc23686b28f53) (w 0x1aac1ba86b48f57 0xaa415784688f5b 0x1ec623684588f5f 0x15e40ce859904f1)) (q (w 0x19be33780108b33 0x7323d9c6bd0021 0xe1c1eb47b5833a 0x5ec27e438787c2) (w 0x8d23dcc1750f6f 0x13f23ddc0d50406 0xb941ae47bd85fa 0x12c028808e8f7f))) (q (q (w 0x1f0e0c284fc8f83 0x1bea3e2c2e306b9 0xc023e3c68302ae 0x17bc2be47c9830a) (w 0x544001858f0f97 0x1f3e0c781970f9b 0x71a3e8c46b0a85 0x12cc27b47d3832a)) (q (w 0x1f5e18184928fab 0x15f62bf857d0005 0x1d322bfc51b0ac1 0x55c0e3474d84fe) (w 0x1f6e28e85628fb3 0x12c23eec15708b5 0xd7a3efc05500ae 0x14c25847e18642)))) (q (q (q (w 0x11b42a347e380a2 0x1f9e26384aa8fcb 0x142a3f4c51b0ad9 0x10643c747eb83f6) (w 0x1fb616b83548f1f 0x5442e585ef0b1d 0x141425987e88fdf 0x101620282788fd3)) (q (w 0x99a3f8c1750399 0x65424b47f383f6 0x1fde25985728feb 0xbfc0c447f984fe) (w 0x1ff623d84f68ff7 0x105a3ffc1570449 0x172a400c2ab055a 0x15c22e5c5bb0bde))) (q (q (w 0xbe40c448038512 0x12d42b2480585f6 0x13a42728172900f 0x20261c6841682e7) (w 0xd7a405c4e906b5 0x1cf2406c4e505c2 0xea4160473d89ca 0x8c0158356901f)) (q (w 0x13dc0c084fa9023 0xeac17f82c09027 0x205e26d857a902b 0x1ac240cc5390aa1) (w 0x124a40dc6af0872 0x6142aa47e98fd2 0x136c1aa45518aa2 0x207e39c823a903b)))))) (q (q (q (q (q (w 0x16ea410c6270021 0x16ee15980030f96 0x1f2e27384e30885 0x208e0f881f90f99) (w 0x15a429d482582aa 0xa6c0be8298904f 0x20ae102823a9053 0xa62416c20504f9)) (q (w 0xeac2b6482f848a 0xde01b82c09063 0x10ae21582bf0859 0x144a216c7310ead) (w 0xe242088757875e 0x138419083549067 0x16162c28150906b 0x10423d1c4df0f45))) (q (q (w 0x146241bc417066e 0x14742a24839840a 0xc1418585ba9077 0x103402b832a907b) (w 0x144429b483f8822 0x210e19e84d29083 0x211624c82630a15 0x13f2423c4b50925)) (q (w 0xdb42dd484988f2 0x210c27b484b86ee 0x213e1848498909b 0x214621982e107b9) (w 0x1fc627487f103a1 0x15123a2c0570e89 0x16e42e44853847a 0xc4e00183130b12)))) (q (q (q (w 0xc5c2e4c4cb0951 0x215e102851490ab 0xd6233ac3650ce9 0x17402d485980d2) (w 0x21760d1882c90b7 0x217e0b3847d08c5 0x242430c1e50539 0xa3414c486380ba)) (q (w 0xd662bc835890cb 0x79c433c2450539 0x21ae128886090d3 0x17e630e85f90cd6) (w 0x594436c24b0471 0x21c6143829890df 0xa722e0c5c10565 0xef2439c0970306))) (q (q (w 0xac231487581a2 0x21e621b84b090ef 0xd6a43dc4e10af5 0x68c3ad487d80f2) (w 0x82c00581a490ff 0x220e128829c9103 0x22161ea802907ad 0x221e1ad802506a9)) (q (w 0x79c3e1c7c3052d 0x222e11e829c9113 0xa6a446c1850539 0x79c14b488f83ce) (w 0x221417583d49123 0xd5444382ec9127 0x2256083826a85db 0x8e244bc46d08a9))))) (q (q (q (q (w 0x137c2bd489982fa 0x22760b384629137 0x16f4159489f8902 0x228606882268b7b) (w 0x1184231802b05d1 0x229617284689147 0x229e230817b08d1 0x8d2454c52d0ad9)) (q (w 0xc5c176454d8a9a 0x19d433842ed89c2 0x19d608383fa8ce3 0x144a2dfc5bf0565) (w 0x14ec28948ab886e 0x22be26b857a915b 0x1552159c5cb0565 0x46420b45cb87d2))) (q (q (w 0x22ce26b88129163 0x15b21dac0bf0769 0x16419448b58832 0x9da45bc4ab0952) (w 0x61414b48b9850e 0x22f617083d49177 0x155245fc47909ed 0xabc22248c18492)) (q (w 0x230e05480c2888b 0xba21cbc2ad072d 0xab41cd42e98552 0xca615583288737) (w 0xe621cac2ad0729 0xaa41754399855a 0xcb6155832c85d7 0x1e0a195c2ab0655)))) (q (q (q (w 0x10bc40447838862 0x1cf6219873c9013 0x662413c3af104d 0x112c23941998296) (w 0x14a6227852888e7 0xc4216ac2a105a9 0x52c0cd43118546 0x11d622584748337)) (q (w 0x14aa23bc44b08ed 0x534100452b889e 0x7fe0a681fe8403 0x1302262c44d0989) (w 0xa941c044c1889a 0xdf6152837c8703 0x5721bfc2a506fd 0x5240ad415d8292))) (q (q (w 0xb4e15082d282b7 0x10f2168c2a105a1 0x53c21d443d829e 0x10fe0a7843e8877) (w 0x21ba1c3c0d7070d 0x10c439d486f81b2 0x1d760a6875c8e77 0x1f3a189c2a30625)) (q (w 0xa8c41e47cf8296 0x212e152884a907b 0xa2c3c5870005 0x160400145898b12) (w 0xe2c180028b03 0x5422c1c58f02a1 0x164c0a8458f8b22 0x164e2ca81508b23))))))) (q (q (q (q (q (q (w 0x174a0a8c59702a1 0x17c42c045958bde 0x163e2f8858e8b03 0x1642001c5ed0005) (w 0x17b42de45918bda 0x164e2f285928b2f 0x161a2dec5d10b99 0x17442df45878ba2)) (q (w 0x167e2dc859e8b7f 0x10f22c4c5b90b11 0xa9c21d443d854e 0x10fe153843e8877) (w 0x10ea21ec4490879 0x112421f443b8892 0x110e1578442887f 0x422dcc3a51081))) (q (q (w 0x196c00845cd855e 0x174e36280108ba3 0x422f2c6c90021 0x1b4400845ed8da6) (w 0x17c632180108bdf 0x42321c6d50021 0x180c008465b8d9a 0x1b26117820a8d8b)) (q (w 0x13ea366c30907ed 0x2d428a46d3867a 0x11c439b4841872e 0x231e02a81a8918b) (w 0x207a464c1770475 0x15408e48cb815e 0x6a413e48cd84ee 0x234600580b3119f)))) (q (q (q (w 0x1d5a469c4cd1025 0xe9428c47578746 0x13642bd48d58a2a 0xd54029832c91af) (w 0x13942bd48d986ba 0x237626984f691b7 0x22aa46fc30306b5 0x2bc1cb48ab86d6)) (q (w 0x238e2c485d691c3 0x1440d448e5887a 0x23a61b5851691cf 0x15ca426c4791099) (w 0xdac20848eb8512 0x6a441648ed81fa 0xdee1bd883c91df 0x20f616180c5077d))) (q (q (w 0x12a2478c23d0531 0x8f414b48f389aa 0x23de011801091eb 0x176a3aac1ef0ea9) (w 0x12f439b48f98b12 0x9fc14c44bf897e 0x16242e282d28e6f 0x23f6268856c91f7)) (q (w 0xc8447948ff8a66 0x232e05a88ca9203 0xf72481c1d30535 0x14dc2b64905804a) (w 0xace159837e920f 0xdfe21184250581 0x178a484c18701f1 0xea4418490b8b16))))) (q (q (q (q (w 0x243625a855e9063 0x243e161836b07a9 0xf6c1ea80af0735 0x158c0db84c09223) (w 0x11ec23044c18abe 0x245616e84d91227 0xa6a3eac46b0fa9 0x2466146891783d6)) (q (w 0x13da48dc43b0a0d 0x137c397491d85f2 0x247e22084a88e5f 0x14a62a382190a51) (w 0x248629883850a25 0x8e2294c5290a81 0xb0c230492382ce 0x249e19c832a924b))) (q (q (w 0x12a2239c4730a81 0x242494c4c90636 0x135c3af492b8676 0x24b616e83d48ebf) (w 0x1302497c42f0af5 0x2432260c5bf0bc2 0xcc0c449318a3a 0x11a417c84629267)) (q (w 0x24de1448278926b 0x22da49cc11504ed 0x24ee220891f066e 0xf5249ec20d04f9) (w 0xbf43af493f923a 0x135c263893f1283 0x250e286856e927f 0x2da4a2c11104f1)))) (q (q (q (w 0x250c45b49478176 0x104c0598398916f 0x145c07e87889287 0x13bc2a149498822) (w 0x253625984fe9297 0x23424a7c2c90771 0x231c13b48d1816a 0x149c29284be918f)) (q (w 0x2536235894c897f 0xaec26c847b11b9 0x254e266890692a3 0x30a4aac2050465) (w 0x29607c80fb014a 0x255e20f841b0581 0x2566254833d09a9 0x22fe26f84c7117d))) (q (q (w 0x104c1b583030fd1 0x83c11d47e98822 0x213626c884c92b7 0x25761bc80c9077d) (w 0xf7e1f183df0581 0x228a4afc47f08c1 0xb024b0c46105ee 0xa724b1c3eb07d2)) (q (w 0x120c40c496584aa 0x250c2064819857a 0x259e12a85589287 0xa7a4b4c10f0821) (w 0xa342b9429f84aa 0x172618d85c892d7 0x13f24b6c4df0889 0x80c11d496f82fa)))))) (q (q (q (q (q (w 0x25ce235845892e3 0x3e24bac24d0ab1 0x136427e49778066 0xdee1b8837a92f3) (w 0x14524bdc375129d 0xe4c28c454d8a9a 0xcf419c840c92fb 0x2106420851292ff)) (q (w 0xd524c0c437095d 0xafc4a14983862e 0xfe2480c90112b2 0x146c2a94985827e) (w 0x1cee1d0873a930f 0xb024c4c3151285 0xac4169498b862e 0xb8c39683da8563))) (q (q (w 0x263629985508e5b 0xd52299c5330581 0x23fc160498f8646 0x262615f898891ff) (w 0x104a480c3211201 0xcd4260499192ae 0xb5c48844c18abe 0x1ca42584993857a)) (q (w 0x1cea4cac4e1064a 0xb641aa473b8752 0x15d62dc8574932f 0x9d24ccc2bd0851) (w 0x1a41ae499b8512 0x267e19b880e933b 0xd6a4d0c2510531 0x37c1eb49a3864a)))) (q (q (q (w 0x45c20b49a58722 0xce427b49a78726 0xbb615d82ec9353 0x131c4a088310581) (w 0xaec15f83ec9063 0x26ae17e83ec9283 0x145a46ec9a911b9 0x82413e49a98a36)) (q (w 0x17a62df85e8935b 0x26be26d84310af5 0xe6a4b4c39312d1 0x2bc45e49b18742) (w 0x26ce170843307b6 0x26d605980ab10a1 0x15624a9c2bf12a5 0x257a4dbc48104ae))) (q (q (w 0x236a4afc4e505b2 0xafc26849b98862 0x26f61ba83ba9377 0x124a4dfc3750771) (w 0x9da3eac4550faa 0x7bc11949c18eb6 0x271612985529387 0x94c2a98567052d)) (q (w 0x12140f384ff03ce 0x27260c0829c938f 0x154c4e5c3ab0a71 0x9c0578010939b) (w 0x27461b28688939f 0x12c24e9c19f04f9 0x40c2c449d58882 0x4142c349d781fe))))) (q (q (q (q (w 0x45413c49d98202 0x2166181885893b7 0x27761d583a10a25 0x27724efc07b039d) (w 0x2041af49e18882 0x2796218835a93c7 0x15ea4f3c3a1072d 0x6ac0e849e98866)) (q (w 0x104c059840c93d7 0x27be0b1846293db 0xca2470c3a111c1 0x27c625884ab0672) (w 0x4f22f4c5e90a51 0x2624f9c139014e 0x135448f49f5830e 0x258417e82c0923f))) (q (q (w 0x278622084df13c2 0x72a455c8ab108d 0x2c413a49f782c6 0xb6416049f984f2) (w 0xd724fec78313f7 0x1f41ab49ff89d2 0x7ec2834a0185c6 0x281629c85509407)) (q (w 0xf6a2abc51b0aad 0x229a503c3d5139e 0x2b40084a0989ca 0x283610585189417) (w 0xf741eb82f705d5 0x28461c68518941f 0x28320d7c1af0f99 0x5b411c4a13871a)))) (q (q (q (w 0x1efe27287be942b 0x11a250bc1a50961 0xb0c22d4a1985c2 0x287617088a69437) (w 0x268a50fc1590f99 0x7ec11249a389c2 0x288e1e1835c9443 0x289615384490f99)) (q (w 0xd72513c3030931 0x55c21d4a298796 0x28b626b8a169457 0x12ba517c5690a71) (w 0x28c618d8413067a 0x28ce011802508d1 0xd6a51ac46b09e5 0xe8c2094a3789ca))) (q (q (w 0x270a458c8b10732 0xe8c1cc49c382a6 0x7c414082649473 0x28f617b87a89477) (w 0x82a51fc4390a0d 0x15bc19b84af04da 0x12ba520c4cb0ada 0x15b42b7840304da)) (q (w 0x10162b584049487 0x291625885790825 0x126e24d84070af5 0x10142b8826f1489) (w 0x15ec1ff8570880b 0x126c202849d04da 0xf7c420820b1486 0x144c05a8a41055a)))))))) (q (q (q (q (q (q (q (w 0x15444ee852d0a2a 0xce425843ff8a5a 0xf0442043398956 0x144c252831b0af6) (w 0xd94353440593ba 0x127603a86048937 0x10c404c849b0c21 0x12a41e083411082)) (q (w 0xab44ee82c10af6 0xbf40c081870a26 0x290624d86b2894b 0x10142528a4389c2) (w 0xb042a7826d052e 0x82c0c082ad13ba 0x145428980b505fa 0x4d414e8292880b))) (q (q (w 0x12960ab81c48527 0x291619e83410525 0xa4a523c3650d65 0x291425783370676) (w 0x9e442083e70182 0x6042a783ff1462 0x15e428a80b50416 0x277417e82c10672)) (q (w 0xeea149c513055a 0x18c04c4a3181a2 0x9bc14b8a42948b 0x145405a820b0526) (w 0x101419c854f0302 0xab44ee82fd0582 0x95c1f742938a26 0xab416083ef8576)))) (q (q (q (w 0x253c1b286f0880b 0xc8431886290a9f 0x21ec3144a4386d6 0x1ffe3ff85f89493) (w 0x15e4318854f1491 0x10141f58a4311e6 0xdac1ff838d07de 0x144c149855313ba)) (q (w 0x10164e8867e87df 0x153e36f83650e19 0x21ec27184050ffe 0xfbc42083c10af6) (w 0x7bc1498553047a 0xa4e4ee85150a26 0x2104218848112c1 0xab444d84df0782))) (q (q (w 0xa4e14989dd0a26 0x12243de817d0aa5 0xf0442089290582 0x277414988af09ae) (w 0x17fa149c513055a 0xa4c2a843ef8132 0xce426a84aa8527 0x1ffe03a86a6880b)) (q (w 0x7340e5804f11ed 0x274613c89f911ef 0x15cc2b783af0a6d 0x145446a853a93f3) (w 0x292626e81ca9487 0x105a525c4dd09f9 0x24d41744a4d816a 0x29462208468949f))))) (q (q (q (q (w 0x294e35782c90d51 0x72a52ac44108c5 0x1ad252bc17d02ee 0xe5a52cc36b0a32) (w 0x5dc0e44a5b8746 0xd943224a5d82fa 0xd9437f4a5f8ca2 0x136c27e4a618db6)) (q (w 0x299626384f894c7 0x283a533c5d70879 0xd943084a698722 0x105c41b832a94d7) (w 0x29b60b5823a8657 0x119a537c4e313e1 0x14743094a7189be 0x14b42b74a738c2e))) (q (q (w 0x29de164867e94eb 0x29e618583051095 0x25a53dc33d09a1 0x29ba53ec07f0066) (w 0x138c3a44a6f833e 0x29fe0cf84b08e93 0x1812474c51b11d1 0xbf43fd4a6b94d6)) (q (w 0x1fee129829c85fb 0x29ee2b78a7b0ae1 0x2a061eb888501c5 0x73a541c16113bd) (w 0x15e4542c021004e 0x2a1e11c82331416 0x1e52544c17b0aa5 0x1e5654485390756)))) (q (q (q (w 0xc9c545c1130825 0x73c02881aa951b 0x5f40bb8a57151f 0x2a4e23684f29523) (w 0x276a54ac03501e5 0xa2414b4a978516 0x1ff626c87fc9533 0x2a6e23c84d909f1)) (q (w 0x13f254ec2531531 0xc241fd4a9f890a 0x2a8e08a84109543 0xe6c488800705d5) (w 0x2a9e0ca8494954b 0xd5a2d4c5a90b05 0x10e422d435786b2 0x2aa6124855886b3))) (q (q (w 0x224a433c1d910cd 0x18d2555c3d505f2 0x110c28c4aad86ca 0x2ac602881ca955f) (w 0x8e411980ad041d 0x2ad6271857a9567 0x282a558cab1039d 0x2ade13b8279033a)) (q (w 0x21c255cc4e70af5 0x31407c4abb84aa 0x111e1578446957b 0x273a3e5c2af0f95) (w 0xf1447049cf855a 0x28be1d78a2e91c3 0x1e72494c4d71251 0x10cc406479d89c6)))))) (q (q (q (q (q (w 0x267e155899e901b 0x22d245ec4331179 0x13844c148b58a62 0x1fb621987ec9307) (w 0x27da500c4331401 0x135c53249f789ce 0x28662728a1894cb 0x1cb2536c0e114d9)) (q (w 0x10cc4c9472d8866 0x28960a78a249327 0x20fa216c0090859 0xa94159483f8f0e) (w 0x28762728a1c8567 0x24024fec2a913f9 0x113425f490189c2 0x287e0a48a1e897f))) (q (q (w 0x15ea462c44b1189 0x140444abf89ba 0x1641944087810e 0x20d2044c4a90956) (w 0x136c3f643298862 0x20d61f189928fdb 0x288a48fc4df123d 0x137c49d49938782)) (q (w 0x240621889009277 0x22da3e2c4330f89 0xa2429d48b7855a 0x241601089049447) (w 0xba24adc16b12b5 0xba6397844110ee 0x2792397c43908ad 0x2a3c0e548778642)))) (q (q (q (w 0x2b062eb843e951f 0x8e2561c2eb07b5 0x12d424a4ac58042 0xd6a564c6b9158f) (w 0x16bc1204acb80b2 0x10cc3cf4acd8b1e 0x12a402c81a4959f 0xb1c4254ad18956)) (q (w 0x293e527846895a7 0xff256ac32313c9 0x147437b4ad78612 0xc844434ad98de6) (w 0x2b76055811c95b7 0x8d256fc0ab04ed 0x135c27d4ae181ba 0x2b961028a4295c7))) (q (q (w 0x255452181670885 0xdd42824ae7840a 0x2bae24384fc95d3 0x1c62576c17512a9) (w 0xa5a577c71d0a3a 0x2bce1298af183b2 0x281244bc439112d 0x11b42a14af5875e)) (q (w 0x45c526827695ef 0xaac15b88f2949b 0x2cc28c48f3855e 0x2bee218841695f3) (w 0x74257ec1150825 0x25b42574aff80f6 0xda425f496d895a 0x2c0e055827c9603))))) (q (q (q (q (w 0x8144aa80270469 0x1e6c17b880e960b 0x14da583c3d707ba 0x14de53d89f91376) (w 0x110c3e582e708cd 0x27e60118ac49377 0x742562c2db06ad 0x261c2834b0982d6)) (q (w 0x2c2e1818416930f 0x8ca586c0df0469 0x9b414b4b0f82da 0x2c4e0b38a4e9623) (w 0x23a61fc88e90ac5 0x13f24e6c9cd1551 0x2c560f38aa988fa 0x2c5e2a989cb0ab1))) (q (q (w 0x89a58cc2530902 0x57c11c4b1b83f6 0x55c33f4b1d8496 0x14b42a94b1f8dbe) (w 0x2c8e08386489643 0x192592c0d10c55 0x2c9e09e81370092 0x187a594c1ab0399)) (q (w 0x55c3184b25964a 0x2cb618184969657 0x2c1c2084b2f8966 0x2cc6217838d106e) (w 0xb24599c0750699 0x2cde0688228966b 0x7140e0803d035d 0x6be0ba81d0807b)))) (q (q (q (w 0x8e20e8c18b0381 0x7e41154b3982ca 0x54259ec09b1677 0x4259fc44f0432) (w 0xdfa5a0c0d701b6 0x18c21347fd8ffa 0x161a5a1c1370266 0x55c3854b4580d6)) (q (w 0x1a1e0e287590d0e 0x242385c4b5154d 0xa6a5a3c09502fe 0xae44564b4983be) (w 0x145a5a5c2af055a 0x128c0d44b4d840a 0x138443b4b4f8f96 0x2d460b081ce90ef))) (q (q (w 0x14625a9c3210db1 0xc9c25848d191a2 0x2d5e06c823896ab 0x14045594b5982e2) (w 0x2d761b28b5296b7 0x13cc1b381b10985 0x2d7e11f858a8987 0x280a5b0c3270ee1)) (q (w 0x21f2501c6f315b2 0x1f43df4ad98646 0x2d960d081cc96c7 0x27b23dac0770f69) (w 0x28cc52749ed8642 0x1fbe3f7837c9467 0x154a5b3c1030af9 0x132427d4b6988f2))))))) (q (q (q (q (q (q (w 0xc8433a86e896d7 0x1edc5244b6d8606 0x2dc609f822696df 0x2dce374810704cd) (w 0x2dd628c88d5072d 0x220a5bbc1530455 0x1aa43158b7983b2 0x2df623d84fc96f7)) (q (w 0x29925bfc0cd0af9 0x146c3e84b8188fa 0x2e0e12f82268fa3 0x14aa5c2caeb0581) (w 0x1a40e6452b873e 0x2e26084826a970f 0x156a5c5c52d0ae1 0x1e9c4bc455b8912))) (q (q (w 0x15fa3d3c6ed0de2 0x15fe3d182930966 0xc8450b87e313c9 0x116c179847692f3) (w 0x2cf41334b8d88ae 0xcf41604b3d83f2 0x15fa5c7c4fb0f7a 0x148c283457f8882)) (q (w 0x161c2eb81510876 0x2c6c0aa809b0b12 0x1f325c8c1fb1442 0x2e560638b93819a) (w 0x1f325cbc1eb14c5 0x71c2b28155036a 0x1ba44f280690386 0x9a40fc81070206)))) (q (q (q (w 0x1bac35f82651476 0x12cc2b24b998cbe 0x2e640c584ad1737 0x290a5cec4e116da) (w 0x7bc0ab86ed0882 0x51a5cfc265038e 0x2e4e0f882631726 0x894066823f0f99)) (q (w 0x55c59e8b930456 0x1e8a5c9c18d0326 0x62c5c986ed1736 0x2e7436c8075173e) (w 0x1a0432f86eb0d7e 0x2e4e37b86f50ce6 0x1bb40ab89030381 0x240e5bd86730d02))) (q (q (w 0xe5c1d387570275 0x1540258a0d13ca 0x275450b800b0fc6 0x1562708b7b0882) (w 0x64c12e8b950455 0x154376890302ae 0x197c37586bf16da 0x1aa45bd86730d02)) (q (w 0x191c140828304fe 0x220a09dc6930dee 0x19cc0e1890383a6 0x51a5cdc6a916f6) (w 0x64c1308b9d972a 0x1b6403a862b1736 0x2e4c14182810276 0x1a0432f86eb0d7e))))) (q (q (q (q (w 0x1a4c37b8b7b0ce6 0x51444582288277 0x55c0e081c703a6 0x25441604b938dda) (w 0x12d421b86f111aa 0xc0c18a84970932 0x7bc36084e51732 0x41c37486f704ca)) (q (w 0x2e66377819504d2 0x160c21e81b5154d 0x5544eb857d0bae 0x1b6403a8759038e) (w 0x40c5c984511732 0x1bac35f826901fe 0x65451d85010cbe 0x9aa5c9c6f70dde))) (q (q (w 0x18aa5cdc0ff03f2 0x2e7e3ac81d31106 0x2e8603580710f99 0x2e4c1418b9b173e) (w 0x4ec37781951476 0x1a0432f86eb0d7e 0x1bdc3548b7b0ce6 0x514115413b8d26)) (q (w 0x5545124b93838e 0x99408182831726 0x2e7e51d8b9b04d6 0x8ac06380cd1449) (w 0x175a512c1fb02ae 0xa04512843b0b16 0x197c375848d0fb6 0x7ec5cf818d0326)))) (q (q (q (w 0x28940ca86ee944b 0x1bcc50181fb173e 0x19cc34086f50276 0x4ee37b869316f6) (w 0x1b642708b6d13c9 0x41c374806900ea 0x160c0ea87a69407 0x55c3d3c1550afa)) (q (w 0x280c0e181c703a6 0x197c37586bf0206 0x2e7e5d081c6944b 0x2db402a4ba182ae) (w 0x88c0a340558d26 0x1b6403a81c70447 0x191c5d086ed00aa 0x9ac134827f0506))) (q (q (w 0x197c37586bf144a 0x28ec5cd8b7b0ce6 0x15634986f70d02 0x168c25a84bb03ad) (w 0x1c428d85810ac2 0x110c0e081c70a2a 0x1e9a2d1c45102ae 0x1d43ac81c703a6)) (q (w 0x168c3768b990db2 0x9a4132810303de 0x28ec32f86eb0d7e 0x2e7a2d1c6ef0dee) (w 0x1e9e32f86eb0d7e 0x40c035822304d5 0x1e9c0aa85830afa 0x28ec02a85a30506)))))) (q (q (q (q (q (w 0x197c37586bf1736 0x1a4c5bd86730d02 0x3fc5b340558dee 0x51c06688228447) (w 0x197c37586bf04c6 0x115c2778b8c8b47 0x175410c843f0ac2 0x15f42c385d90b06)) (q (w 0x168c1158225019a 0x197c37586bf038a 0x6340c981950a7a 0x99a2d1c157167a) (w 0x168c0388a031046 0x1bac35f857f0dda 0x62c28086810cbe 0x654377818d0326))) (q (q (w 0x1bac35f8b9c8aff 0x31c01e45a38cbe 0x6f403881bf0456 0xa04130825d0b46) (w 0x197c37586bf0afe 0x6340c986f70d02 0x2dec339869300aa 0x6f6111858280ab)) (q (w 0x28ec5c9828302aa 0x7122bfc26b04ca 0x2cfc48d47a79206 0x2e444eb85870bae) (w 0x18ac3d3815702aa 0x64c3f980ff1406 0x15fc0ca86ef031a 0x1afc375865f03f6)))) (q (q (q (w 0x6fc4788a208f4f 0x9fc14082610b46 0x15fc0c9818d0f4e 0x4ec02a86f303f6) (w 0x1a0432f86eb0d7e 0x1a4c37b8b7b0ce6 0x31c5bf40558d52 0x168e21f84568277)) (q (w 0x1bde0c681931049 0x2b8a3d3c19504c9 0x23c63788825898e 0x1e8437781ef0f4d) (w 0x11ac22b843707fe 0x1a040ab852d0aa6 0x280e53286f09237 0x14ae283852b0a15))) (q (q (w 0x162c2ca85eb0876 0x1f442314a258b06 0x1f4626f84410a2a 0xdf42c381931711) (w 0x141c285851f013a 0x10843fb437d8b7a 0x42402186e9092e 0xa5c14686468213)) (q (w 0x514114823d0b7b 0x9a40e081c703a6 0x280a51dc1570fef 0x11640e9846b08da) (w 0x280e00a801b038a 0x1bc40e281d314c9 0x116c235846d002e 0x2d7c2eb843f08ae))))) (q (q (q (q (w 0x6344118a030452 0x1afc3778a3b0326 0x28ee0ab865f0dd6 0x1f325b3c1950fed) (w 0x64c0c6823f1406 0x1afc13282250456 0x1f360ab865f0dd6 0x1bbc3e681fb1475)) (q (w 0x1f360ab8b3d16ce 0x1ba40b4839316c1 0xc0c16083fd126a 0x62c13189d50672) (w 0x146446a836b0fee 0x110426f86c103de 0x1f343768b670dde 0x7140e985bc8fef))) (q (q (w 0x16f6115823d028a 0x1fde3fb8267044a 0x12dc2b987fd0de1 0x175421e8aa70966) (w 0xa3408485871046 0x1f4413486ef0c8e 0x7bc0fc82210dee 0x1b0432f86eb0d7e)) (q (w 0x5540a986ed0a02 0x11ac27986f08ffb 0x1e8c23187e70966 0x6ec3d1c4df0882) (w 0x1e9c13286ef0316 0x1bb43fb81530ffa 0x16f451047f78f9a 0x148428345bd83f6)))) (q (q (q (w 0x1ff62ea81510876 0x5543fe80ff0b0d 0x9940c9818d0b7a 0x1bcc0fd87f30f4e) (w 0x1bac35f87cd0fee 0x19cc34086930cbe 0x1bd4354805516f6 0x74c0ea88f08b7b)) (q (w 0x1bc40f38a648f9b 0x238a3fbc46b08da 0x115c22c843f0036 0x238e270897888b3) (w 0x8a403580151045 0x23c632f86eb0d7e 0x1cc45382d90db1 0x2d4c50b40738ce6))) (q (q (w 0x1cc411803b00de 0x1afc0e381c10f9a 0x1a04349865f0dd6 0x23541608b7b0ce6) (w 0x15426f85c903de 0x246a039c6c10882 0x15ac14b46d984a6 0x25b425885790826)) (q (w 0x7140e98b7316ba 0x51411e86ef0316 0x1e9c132822b01fa 0x11140fd87f31442) (w 0x11440ab86d90de6 0x15ae4e386f10d02 0x1b6629684811389 0x1523e6c0b50415))))))))) (q (q (q (q (q (q (q (q (w 0x1b64376491b8db2 0x19cc02a86a90ad6 0x25e62de869316f6 0x142c10c839f0fdd) (w 0x2d7425884370a0e 0x288459e8b7307e6 0x1e9c377865f0dd6 0x7ec132818d0316)) (q (w 0x130c23589c48fdf 0x146c05085870bc2 0x1afc21b85070a16 0x271c378855d0cbe) (w 0x118c2598a348987 0x5540dd84c30956 0x62c0c987ef02a6 0x99c377826509be))) (q (q (w 0x25e437981fb0f4e 0x1a04349856b0dda 0x271c3788b7b0ce6 0x130e35480550b7a) (w 0x7022b5c0711689 0x23c22dec1b3031a 0x71c0e081d311ea 0x55c2de827f04ba)) (q (w 0x12343fb85a28bc3 0x5140e347ef8a02 0x1bbc0ca87f784d6 0x8ac5af85d70fde) (w 0x1bd42de85e1044a 0x17860ab865f0dd6 0x115c23582531641 0xcf426883ff086e)))) (q (q (q (w 0x17844e38a751716 0x9fc35480550d26 0x19cc34081570986 0x64c09d425396f6) (w 0x8ac11f85830fee 0x1bd42de8a210bc3 0x7ec32f86eb0d7e 0x164c2d882428fdf)) (q (w 0x16f4510821711e3 0x94c37987ef0a7a 0x1a4c32f86eb02ae 0x130c5bd86730d02) (w 0x1ba401f83fc84a7 0x14641b580731046 0x197c37586bf0882 0x1a04114801503de))) (q (q (w 0x1a4c5bd8673038e 0x126401f882280e7 0x10f42b585d492f3 0x1cc3778979138b) (w 0x74c47a8229002a 0x97c12e81c70382 0x197c37586bf03f2 0x1fbc37985bd04fe)) (q (w 0x1aa426182530dda 0x1a4c3408b7b0ce6 0x542f08224802b 0x197c37586bf0b7a) (w 0x130c5bd86730d02 0x239200ac6930dea 0x1d6424b8aa7007e 0x252a039c1b3036e))))) (q (q (q (q (w 0x15bc26287590a36 0x12642598333007e 0x16542f1843d154e 0x1cc41185830b16) (w 0x97411087d10dde 0x1afc0f781f103f2 0x9fc2ae865f0dd6 0x14040aa81530dda)) (q (w 0x1786298857084bf 0x1ba42e4878f0582 0x137c2208935020e 0x13bc26246c18d82) (w 0x162428d85e30a86 0x12cc19980430ade 0x10e2ae8aa70932 0x10a084c1090c8d))) (q (q (w 0x1d64039858914ce 0x1afc11381450136 0x10e13f81090cbe 0x1cda039c5b50509) (w 0x1bbc0218543847a 0x1bb413f826b0d82 0x1e8c37740438a02 0x10c0c581950376)) (q (w 0x5540a986ed04be 0x1ff408185868087 0x51404d81c30366 0x9ac32f86eb0d7e) (w 0x150c5c1425f83f6 0x7ec135848d04be 0x160c10d854484bf 0x26c3ac857d0366)))) (q (q (q (w 0x1bac35f8b1b028a 0x1bbc08485430cbe 0x7ec13f826b04be 0x14842c5409b8de6) (w 0x27421d85090bae 0x161c0a387fd06fa 0x63413081bf0ffa 0x7ec04d81950326)) (q (w 0x540aa80430de6 0x197c37586bf0dea 0x2dec33986810d26 0x94c26186a900aa) (w 0x7ec36c86f2802b 0x246c35440438d02 0x26e12986ed002a 0x85c3fb81951449))) (q (q (w 0x1bac2de82250456 0xa7c59241098cbe 0x97e0a281c303a6 0xa7e32f86bf13ad) (w 0x6dc27982f508e9 0x164c039437d8366 0xa7c2ed837d00e7 0x9ac12f8b83042e)) (q (w 0x1574340865f0dd6 0x271c378853d04fe 0x2c6a12fc6ed0086 0x175c2c48217013a) (w 0x86c28385090876 0x6540c9818d144a 0x1bcc084815504be 0x1bac35f80430136)))))) (q (q (q (q (q (w 0x157434086930cbe 0x94c29e86ed0986 0x15400a8b7b0ce6 0xea45c740158d52) (w 0x15608388e88087 0x15204dc441149d 0x42608380558f12 0x13ea129c3090ce9)) (q (w 0x2a14505425f83c6 0x5b450a82331562 0xdf65588a86853f 0x131223ac1851139) (w 0xc0c1ab44c39216 0x162e21c84988adf 0x1fd22dac4870581 0x57c55945e38612))) (q (q (w 0x5412286a88cbf 0x251200ac6a910c2 0x11f45314673833a 0xc2c6810a8d03) (w 0x163602b83568217 0x1a4e15082a5077d 0x1f72360c2c306ad 0x7a454f46d98592)) (q (w 0x1bb60ed8b508dd3 0x1562377c19f15fd 0x7bc5bb46f18912 0x123e24785068de7) (w 0x116c181818b10f1 0x55c1648b35038e 0x1cde24084668deb 0x1c743c4c3650dcd)))) (q (q (q (w 0x76c0af81ce8f47 0x1fbe29688408fa3 0x1fd625482ab1315 0x9d23fbc2c3137d) (w 0x100413b47fd918e 0x7a427c44018ae6 0x6a2420c579090a 0x16e420a80590942)) (q (w 0x4542b882770ae6 0x21e654b84210516 0x128602c84a1124d 0x227612780d91671) (w 0xf62461c3b31185 0xd842dd48c785d6 0x23a62bc84fa91cb 0x1d9406e817b0471))) (q (q (w 0x1edc11c490b849e 0x246e2bc824b03d2 0x1502493c1671565 0x70a4a2c44f0896) (w 0x1e642e6494b84c2 0x1e661028b0516ea 0x14b43c989e71699 0xabc154846092f3)) (q (w 0x279e19883fa9317 0x15641f582e91395 0xba623c857916d2 0x81458285cd16e9) (w 0x17403c809087d7 0x280e02e80989397 0x4d250ac0510121 0x74c04c4a2580c6))))) (q (q (q (q (w 0xb042418558946b 0x29d62bc88129477 0x4d2543c0350131 0x14ca57fc41b017e) (w 0x258c2ac85550912 0x5ec5594b39849e 0x3c23c9c5590f26 0x92c4914ab382f2)) (q (w 0x25de1258976967b 0xabc5a2c2a9114d 0x66c3ec82d496a3 0x27642c4859d0b8a) (w 0x4061508101020a 0x1e416ac05d168d 0x1a060f4868096a7 0xdfc0f4848714c5))) (q (q (w 0x8d406a8b7496bb 0x99c3aa814696c3 0x1e9c4e181c696cf 0x54c43649c3832a) (w 0x2da606e891a90db 0x15e40c2817708c5 0x26de1f389b696db 0x27c2519c5791465)) (q (w 0xd9434e49f18af2 0xfec1bd83f896e7 0x2dae2bc8b6a86f7 0x1b8a5bdc2c908b5) (w 0x2625bfc6e1096a 0x2dcc3484b838066 0x95c24085529713 0x3d25c7c52d171b)))) (q (q (q (w 0x1ba25c8c3e9017e 0xdd42854b998af2 0x1a404a4b9b83f6 0x1f3428a4b9f83a6) (w 0xaac51647cd8a26 0x1eca5d0c2af001a 0x2e3c2234ba386ca 0x22fe45f8a46971f)) (q (w 0x8ac13485bd1045 0x1aa435580d1020e 0x1ffc03584330862 0x1ab40ca81c700e2) (w 0x2e960ab86a30cb2 0x2cd436c8491038d 0x12460ab86a70ffe 0x1aac51889bd14b1))) (q (q (w 0x8ac0f784910862 0x16d252cc15701a2 0x124c21c86b51242 0x13ec27e84b3099a) (w 0x12941b281d30d66 0x1a9c3ff86ab0612 0x29643548433085e 0x2dd22dac6a50af2)) (q (w 0x1aac4de86b511a2 0x1244115843103de 0x1a2c0ab83b701a2 0x124633586b1174a) (w 0x16ac13f839f0ac5 0x3f41b0857d04f2 0xb340c581970142 0x71c1fb83fb05e2))))))) (q (q (q (q (q (q (w 0x1ffc3558309069a 0x1aa4219842f0d4e 0x1a2c2da86b90922 0x1a8c32c86ad174a) (w 0x110c358866b02ae 0x1ffc37a44918d5e 0x1fd22dac5790d4e 0x1aaa37ac2c10996)) (q (w 0x234621887f5937a 0x146452cc36b0775 0x7bc46886b5174b 0x11b43af86b291a3) (w 0x115c2358b210d6e 0x8ac4688437088a 0x1abc59b823d01a2 0x6dc2c9475f8cf2))) (q (q (w 0x146c2d8855f0ac6 0x8f429e85530486 0x28c41b684c08b63 0x16c435b846d0a7e) (w 0x115c22d846b05e6 0x26f435a8ba5086e 0x10c4355875f0d72 0x8ac0f782110b6a)) (q (w 0x196435680d1166e 0x19e424681570d46 0x1f9c52345b18d5e 0xf9c3d245b58af2) (w 0x1d7c53287aa8ebf 0x10dc222845708d6 0x10cc35386af0b6a 0xd8c16681008ebf)))) (q (q (q (w 0x4061fd834d0cea 0x12c421b834708b5 0x62c0d681010606 0x1ffc35584a5038e) (w 0x1aa4219842f0d4e 0x55c32c85790b62 0x124424686790d5e 0x229a080c6790cd6)) (q (w 0x21d4166c2c30af2 0x10540ca8a268923 0xdac43c84210d16 0x51c1dd864101fa) (w 0x10bc354866b0ffe 0xb36166834c8b63 0x10bc354834710e9 0x19e416683090d56))) (q (q (w 0x19ac3ff86a70202 0x12cc23e84f68f57 0xc241b284930d66 0x13de21b86a70af2) (w 0x12640ca81970215 0xeec16580a1068e 0x1aa4068814710ea 0x10dc27b86ab085e)) (q (w 0x196435387ff0f56 0x1ac408086790d46 0x7bc115410b8cd6 0x11a43798518832f) (w 0x26f4161836b0d6a 0x4042bc88750776 0x1aac33c86a901a2 0x13de08584330862))))) (q (q (q (q (w 0x62c0df819704e9 0x201c345849504fe 0x2e64359870b096a 0x3442ff8b8f0d72) (w 0x1ac421986790d52 0xa2c53d4275886e 0x1252379c4470a5a 0x1d3625a88070e9a)) (q (w 0x1a2c35986f30d72 0x3f408386411732 0x34413a81470bfe 0x10c435586790d52) (w 0x9d621b86b10866 0x16042e182f105a5 0x89a169c07100d6 0x1704379c1ef16be))) (q (q (w 0x6c40c582f104fa 0x1a2c2498499066a 0x51c07e810707ea 0xeec1b6837705a6) (w 0x10dc13a86b710ea 0x1aa435580d109ee 0x42c1a284330862 0x1a8c32c86ad0d62)) (q (w 0x40422886790cd6 0x9d645f86a68217 0x4041f989b70869 0x9d613a810085a7) (w 0x9d4523825705d1 0x1a9c16986ab085e 0x1aca13ac10b0202 0x54c231849b08fa)))) (q (q (q (w 0xc0c258818b038e 0x1a9c3358579059a 0x2e040f485fe859b 0xdea169c6a7148e) (w 0x9dc07e8147019a 0x14742b1836304fe 0xb141b284c085d3 0x10bc354836f10ea)) (q (w 0x7ec34582e90d56 0x1474283850503de 0x110435a82d30d72 0x196435682cd086e) (w 0x1a9c24686790d46 0x9d435b866b0ffe 0x28c213ac10b0202 0xb3621886ab06ea))) (q (q (w 0x9d433c84330d52 0xb36166867885a7 0xb4c35a84410921 0x42c13a84330d52) (w 0x11da080c1010cf2 0xc341b1815911f2 0x2cd44ae835908aa 0x1aa2085c4390592)) (q (w 0x1964275810b1216 0x404353853d0d46 0x42e3538a470cd6 0x51a13ac7ff0cd5) (w 0x8e42d080c50446 0x6cc0a9815903ae 0x6544e18759038e 0x1a2c5768a9e85a7)))))) (q (q (q (q (q (w 0x15e41b286b305a6 0x1abc35886a30cb2 0x42c35a82750cd6 0x1ac43578101049e) (w 0xdbc2dd410b8d4e 0xc34183836302b2 0x2cd44ae83590772 0x2da42ff41598592)) (q (w 0xba635483650d66 0x1a8c32c86ad02b2 0xb4a0acc6a70cd6 0x144c345851b10a6) (w 0xee41b2836b1072 0x9d416486a30cb2 0x40422181590d6a 0x1ac4353810b0d6e))) (q (q (w 0x1a9c17486af0cd6 0x2a24119410b8202 0x279c2e04159849e 0x1ac03881450b12) (w 0xb3c3e781c684eb 0x32411d815304ea 0x26fc4de82c7018a 0x8540ac86b70a3e)) (q (w 0x1414285851b03de 0x1964356843906ea 0x856357866b0d46 0x1a2c13ac1951129) (w 0xba60f782d3840a 0xba428c88cb16e9 0x1aa435582150d6a 0x110c08584330862)))) (q (q (q (w 0x42e33581010d62 0x17fc1b28b990d65 0x246c35942158d4e 0xef42ff8365018a) (w 0xc1e35386af0592 0x12cc186c51d0abd 0x16d425586b907eb 0x21b40e344778af2)) (q (w 0x3743ff84770316 0x85435b83070d52 0x19ac08086b5088a 0x16d2248c6a70216) (w 0x40227bc1c70316 0x14942af4307860e 0x27425682b30966 0xd8c1fc8303060a))) (q (q (w 0x51c3af86b907f6 0x71c08381d30316 0x8140a9868b038a 0x1ab42bc8ae10472) (w 0x10bc35580dd0a02 0x1a9c335824b0d52 0x85435b87ff060e 0x42c080866b0922)) (q (w 0xc1e1ba83f8813b 0x51618381451379 0x12462bc88551671 0x26f406287950471) (w 0x1114352824f0922 0x1aa421886ab0d6a 0x2b342a344918866 0x71c2298521035a))))) (q (q (q (q (w 0x54c2858509038a 0x87c11a823903de 0x26fc4de80c50496 0xdd40a284910d6e) (w 0x19ac32c86ad0d6a 0x10cc35484310d56 0xcc433a41458d5e 0xeec56983bc88a7)) (q (w 0x1246038806b0286 0x1246248814113cd 0x1aac33586590d5a 0xc4a28fc6af0d52) (w 0x7bc135819308a6 0x33c064823507f6 0x19640838147018a 0x114e127866b091a))) (q (q (w 0x9fc28d85630d71 0x1eec3cc815912f2 0x93c229868b040a 0x75a0acc6a90d56) (w 0x161c22c85a708da 0x9ac0e285bd0326 0x8d411c81ef02a6 0x92c0a380c516ce)) (q (w 0x41c0a380cf0192 0x114e24686a30cb2 0xfac0a380fd10b9 0x81411a87bb018a) (w 0x1adc229868b0496 0x1aa4355866b02b2 0x51428f85010d5e 0x2741a284330862)))) (q (q (q (w 0x71a04ec1010216 0x20f411c410b84c6 0x227a0a2c57908d2 0x9d20acc579088e) (w 0x8cc345826383de 0x5641f5c16712aa 0x19ac080809d049e 0x85421886ab0d62)) (q (w 0xdd44c289bc82b3 0x1aa422cc6b508a7 0x147c220889e8a3f 0x85421886ab02b2) (w 0x27408085791216 0x2d642bc8b1282b3 0x248c06285b0842b 0x40421a8215086e))) (q (q (w 0x8560ac86b1013a 0x1454235822d08c5 0x15e42a2851b0a8e 0x92c10a422d847a) (w 0x248c04e42158202 0x854125810101ba 0x2af41de42158202 0x228c23082c305f6)) (q (w 0x14742a0846b12c2 0x1a942bc86b5088e 0xb2c0de451f8d52 0xef40a382810506) (w 0x1a2c06281ef0f4e 0x59c57382390466 0x1ae435186590d5a 0x4043ff851f0d62)))))))) (q (q (q (q (q (q (q (w 0x1adc35486a7013a 0x85435c81590cd6 0x71a0dec1010496 0x1ad428e855f091e) (w 0x7bc0a982d30d6e 0x1aac06e8ae10472 0x6f43ff824b085e 0x1ae433581590202)) (q (w 0x11620dec6b1042a 0x10cc35486b107d6 0x26fa10ac4310d56 0x15e435a8447124a) (w 0x41418783fc85a7 0xfac17988fa87d7 0xeec1dc80cf0192 0xb4c174851706d6))) (q (q (w 0x15142a3851b08d6 0x1aa43558215047a 0x6f41a284330862 0x19ac35186590d62) (w 0x1adc04e84510202 0x108420a41bd82b2 0xdac07e83270c82 0x3541dd81470efe)) (q (w 0x85633587ff018a 0x11740e98a65148d 0x8e40a984f7038a 0x1aa435381bd042a) (w 0x2d6433584350ffe 0x239210ac101013a 0xdbc16582c50082 0xef40a381c706f2)))) (q (q (q (w 0x8cc06281530776 0xbec07c42d3846a 0x118445189610462 0x7bc2838437149e) (w 0x14742a0846b05a6 0x1ab42bc82150d72 0x1a9c35286a30cb2 0x56435b86a90d6a)) (q (w 0x2745ac866b0ffe 0x856080824b0202 0x132c483899f0959 0x1ae439883e107ca) (w 0x141c1b5851d07b2 0x11dc21b845f0a16 0x7bc0a981c70316 0x1a942bc8ae10472))) (q (q (w 0x92c35a86b701ba 0x40433582150ffe 0x1a9c0de8159013a 0xb4e1038010842b) (w 0x275420383270a32 0x10d43ff81c70316 0x293c0a986a50cd6 0x11042bc810116b2)) (q (w 0x8b404e81bd042a 0x11040ac86b70202 0x8560de809d042a 0x8541b7c0dd1679) (w 0x71a10ac09d0202 0x161c2b583fd008a 0x142c21d85d513b2 0x314064823503de))))) (q (q (q (q (w 0x26fc4de81530036 0x19641ba8451028a 0x1aa4246866b0d46 0x6e21886ab0866) (w 0xdd44de87550a15 0x10cc354801b086e 0x92c21886ab0d6a 0x116088877e8037)) (q (w 0x2740de801b0429 0x62c135401b8202 0x1dfc083832513aa 0x7bc10282070d16) (w 0x10cc2bc8b5916c2 0x8b422084310d56 0x6f410a801b0882 0x40404e81590d6e))) (q (q (w 0x2760ab87d28037 0xa6a080c1570e5d 0xa1c4d0414583ca 0x6f60c0846282b3) (w 0x6c10ac2510eed 0x8d64358a6a845b 0x70a116c22d0036 0x1d4348432580ea)) (q (w 0x101e143829a87d7 0x116612888650be9 0x185a22ec01b10d6 0x154c28d845f8ac6) (w 0xa643fd827f0302 0x29ca230c86b04a2 0x185c30a845f0212 0xa6413f85fd0c12)))) (q (q (q (w 0x10c423085f510e2 0x6c4358251045a 0x7943fd401b88ba 0x6044aa89cc845b) (w 0x17ca22ec24502ea 0x6c122845f90c2 0x6e400d86230372 0x4e41d880c088c3)) (q (w 0x13b42a043b18266 0x131c56844778abe 0x84415448f89ae 0x1a84083870289ef) (w 0x37c07085cc8a3f 0x169e191873c8a43 0x5422d8c2e107b5 0x21ec53545b583aa))) (q (q (w 0x16ee4308461115e 0x7bc2fe87a70c1d 0xa7413f81750466 0x16ee2dd88610532) (w 0x1c643898aef147d 0x16ee12285ba8b7b 0x16ea38cc4390fd1 0x91630c824510e2)) (q (w 0x420dec1670379 0x21c42fa47558346 0x21842dd8245048e 0x1d72122c245048e) (w 0x52459f42478426 0x1d7e26c885e8b77 0x1f823cac4df13a9 0x139c3b147998862)))))) (q (q (q (q (q (w 0x1eae26c8b7c8ec7 0x1ba23a3c4e10e8d 0xadc17646e989b6 0x1f860568ade85db) (w 0xa7a3f3c7cb14ad 0x15e41be429f89ce 0x1bde0a686f686fb 0x130a3c9c24d0f25)) (q (w 0x20044c844c3889a 0x208e0a688228fd3 0x1e622f4c9450bd1 0x138c377479989c2) (w 0x20f647987548ddf 0x16f638d85bd0e19 0x144a42ac1151171 0xa1c4ed485f855a))) (q (q (w 0x26f416486fa90db 0x1a4c35f4879877a 0x225610180108d27 0x5b427387af053d) (w 0x227e0ec829c853f 0x20a245fc8670bf1 0x91445f48cb850e 0x23460ef85f4917f)) (q (w 0x290a255c4e30955 0x110c52147cb8f96 0xb462e282d091cb 0x5722e2c92d0581) (w 0x163c3ae859b0002 0x11345534001829a 0x6cc10980010892 0x1d6413a8269038e)))) (q (q (q (w 0x2e8c2f74001832a 0x9fc0c5826482bb 0x1d761018b0c8b1f 0x2d9247cc15f1561) (w 0x5e411c48fb80ee 0x1f2e10287ca920f 0x2396102885d11c9 0x242e10287391055)) (q (w 0x3543dd817712e1 0x248e08886409237 0x2a4a472c77f11ca 0x1c9439387331602) (w 0x1e44d1472588da 0x249608987e88e4f 0x13c0af8a5d12a9 0x24b6102819d04fa))) (q (q (w 0x1904022c10d0089 0xb5c3c182c092c3 0x25e644a827692e3 0x17fc3208b530935) (w 0xcc3b94985917e 0x35432089918176 0x22fc3bf86230bfe 0x2ec0784985930a)) (q (w 0x22fc4c286b29343 0x138c0d08b54930b 0x268e274835e8343 0x26de0cf820304f9) (w 0x10423d6c7ad0775 0xa2c4bc49bf8842 0x1aac56b86a69387 0xd404849cd8d62))))) (q (q (q (q (w 0x25f6103897c93ab 0x2b0a47dc4e311f5 0x276e1cd82bd0742 0x42394c0590e51) (w 0x26dc0cf84b10556 0x1ad41ac86b0936f 0x276c50749e78d5e 0x289e17486b093b7)) (q (w 0x23e2469c8d30581 0x57c0e548f983ba 0x1ac252ec4dd03ba 0x2c4584a65915e) (w 0x20044bc827900b2 0x1c6638c86b092f3 0x2a2616081dd15d5 0x1c6635787190d69))) (q (q (w 0x2af617b82fb01ed 0xc02561ca530d4d 0x4201bc487006e 0x2c457c4ad18f0e) (w 0x1eb63d686a895a7 0x1aa435a84530d55 0xcc0484453917e 0x2b9e02e807915bf)) (q (w 0x19042ff877f13b6 0x2642575c62301ba 0x19042298aeb01ba 0x114e45f86230bfe) (w 0x81448d876d11c9 0x2dd23b6c6410c46 0x23963558443144e 0xee459a847114f1)))) (q (q (q (w 0x10fc56186a708aa 0x1754472848d0e4e 0x51c06480cf0b0e 0x1a2c3558491020e) (w 0xec28086a30cb2 0x1abc2ff86a9128a 0x136c43e4471917e 0xfe4181836b141e)) (q (w 0xdac1fc449187f6 0x110c513851910fb 0x21f450748e5820e 0x1aac08388e50e4e) (w 0x1dfc23880dd0d16 0x21f645f85ff0c46 0x21f410380d5103d 0x22fc2fc86230eda))) (q (q (w 0x1244355476d88a6 0x11c406e8985117e 0x17fc31180fd0efe 0x8da238c8bf12c2) (w 0x2ac05388c91566 0x188c2fc84710162 0x29e45f84530eda 0x25e413f87db0ed5)) (q (w 0xc743f4423784b6 0x341f2873108a7 0x1ad411b80dd12ee 0x190431185ff0efe) (w 0x2b0c26d898e846f 0xa043ed44718586 0x1ae2120c83b0482 0x16042d78241137e))))))) (q (q (q (q (q (q (w 0x11c41de895d019e 0x1a8c01d86a90732 0x90634586b50cb2 0x87c12080dd103d) (w 0x188c02e8aff130a 0x1dfc11b820f0c82 0x83e45f80a70bfe 0x1c6211bc91b0c45)) (q (w 0x9062228421091e 0x20ec11e89071341 0x35435a82410d72 0x83c11b86410c46) (w 0x83e45f8985014e 0x108419384431159 0xee211bc411082e 0xdac1c686a908e2))) (q (q (w 0x188c02e8aff046e 0x251a11bc6410bfe 0x1dfc1c9820701aa 0x188c4c2820f046e) (w 0x83e45f80a70c82 0x44c11bc10f0efd 0x29c320820f0483 0x10e442740a7917e)) (q (w 0x11c63ab8426841f 0x29e4c28abf014d 0x14941fd83311189 0x12462a285470a4e) (w 0x1ada2d7c07f06b9 0x2b6238cc0a7117e 0xb94222476d89b6 0xc842708799142e)))) (q (q (q (w 0x13944524799800a 0x5f40e7417182e2 0x21f62058356909f 0x81c452c3910a31) (w 0x2c08c88b0918b 0xab415483d49163 0x239617c82ea9193 0x26cc50385cd1431)) (q (w 0x11d4493490785c2 0x249e57a85509237 0x251e27e817f0601 0xabc156800f1419) (w 0x64c0c6882292bb 0x26462638088931f 0x1c5c3738aa10e05 0x9401083da9367))) (q (q (w 0x289e08383f8940f 0x201a559c3650bdd 0x12d424b8aa104c2 0x79404c4ad98612) (w 0x2bbe12986fe95d7 0x2bd615d82bd084d 0x1ac257cc36b0d99 0x1ec1694b0184a6)) (q (w 0x2c0435342d38476 0xcf42384b018d56 0x9aa238c93b0882 0x1704051859f0332) (w 0x2dac213839d0566 0x224c00d81b903c6 0xd8c185830506d6 0x1541418675144e))))) (q (q (q (q (w 0x123457a8501076e 0x17fc311810708e2 0x2c0435686a70d46 0x9fc48b40a38d56) (w 0x183a0ccc60500aa 0x15413f8aa1122e 0x6660838199020e 0x22ca2cfc36b144d)) (q (w 0x223427c4b0d867a 0x15413f888e89f3 0x231a447c1070146 0x82a463c007015a) (w 0x2c4e28b88c710d2 0x272590c4d91629 0x22fc2fc868300ea 0x109c19e881309ba))) (q (q (w 0x2c8422186fb0eae 0x13fa341c6fd0db6 0xcfc19e81eb13ea 0x2ce6463820a93eb) (w 0x109c1d183af0a2e 0x2bd4434c869161a 0x28c447868308e2 0x12144ba40a384b6)) (q (w 0x223e05186b88d07 0x2bd44d9847110d1 0x223c0518703020e 0x230459c40a384b6) (w 0x21a61d183af0a2e 0x2bba447caa10d61 0x28c52048c195b2 0x15413f882892eb)))) (q (q (q (w 0x29824bac975020e 0x1b224bac9750146 0x25d43d146c9815a 0x235c52340a38146) (w 0x88422d47a38d4e 0x19d457083470cf2 0x1244135823d03de 0x196435186af020e)) (q (w 0x10dc0c581090506 0x1adc26b84a9095a 0xcdc19e86a7148e 0x2c0435583a907e2) (w 0x28c1d4842715ea 0xf9c31142218f46 0x88605182210f47 0x17ca4bac1d90ff5))) (q (q (w 0x4ec37949b393ea 0xda42d585c10a2e 0x146c292830f06d6 0xa0c23b8675144e) (w 0x41c0cc80550dc6 0x197437286e10cfe 0x109c19786dd0d76 0x28c11083a9117e)) (q (w 0x6660cc8220865f 0x11de1b288c10e25 0x2e0a0ccc32f0332 0xd9437f860903d6) (w 0x2bd41f881990db6 0x28c1d48427067e 0x26cc23b41998442 0xf9c1d484270c52)))))) (q (q (q (q (q (w 0x28c0cc83e70c5a 0x1c9437141998442 0x8f414a81d303d6 0x9fc14186050922) (w 0x41c32e86bb00aa 0x2e7202ac6e50dbe 0xa04141830b0692 0x1a2408381090cea)) (q (w 0xd9438386670d9e 0x22fc4598a6100aa 0x18a44578aac80ab 0x11c402a83e7065f) (w 0x28c1d48427067a 0x17fa02ac2210332 0x1a9c523804303c6 0x2bd41f8801b0af2))) (q (q (w 0x2de405183a900aa 0x15457a83f10036 0x17ca02ac0a30752 0x2bbc3894199845a) (w 0x28c3d180548443 0x11de5568628867f 0x1541f3833f1366 0x15605183a9084e)) (q (w 0x1c7219fcaf91159 0x1c5a248c3651166 0x1244373870304a6 0x109c19e80550dce) (w 0x10b202ac0a30752 0x2b428c40a385be 0x374129c3d7141a 0x289c248c36b07ae)))) (q (q (q (w 0x96c31188d70886 0x167c2e245ab8d56 0x188a2e2c423084a 0x110c12d8a270922) (w 0x298432080550b8a 0x78c0e744918b56 0x171606e8b1c8b57 0x76c04746678036)) (q (w 0x36c3bf805d00ee 0x289c1b583d901ae 0xd400d864105ba 0x97a33ac5ff0c46) (w 0x35c079425f8af2 0x3744bb467f8176 0xdac33f8a0d0dc3 0xd433a8443144e))) (q (q (w 0x96c02a862306fe 0x1aac24886410bfe 0x19d615d89988923 0x10a2379c4c71165) (w 0x19d44498b0d0746 0x124452f84c71276 0x3ec311470780aa 0x22dc097817d02fe)) (q (w 0x135c160893f104a 0x4be2118425098e 0x2902389c0770efd 0x1542488707025e) (w 0x291c263825e8e0f 0x1a9c2ff86230036 0x97e02a84910e0e 0x13fa248c52d0aa1))))) (q (q (q (q (w 0x21ac2fa47079176 0x1c7612f87178c32 0x20a2392cb490be5 0x97c38e87a3851a) (w 0x1cc4311425f80aa 0x15412f8641084a 0x245c2b485128e3b 0x110c51385f506d6)) (q (w 0x22de02a871d11ae 0x15e400d81e10085 0x19d41f8871d116e 0x19d652f825f0752) (w 0x22de14689170be5 0x1cc438e80550cea 0x97c33a8055084a 0x19d4212873108ee))) (q (q (w 0x297a33ac05504be 0x97c1d48429161a 0x1cc423b471d8cea 0x19d438e84251062) (w 0x192433ac25f00aa 0x1094398862c8e3b 0x19d402a825f0e3a 0x19d41f386188ceb)) (q (w 0x19d41f1837f04be 0x109a02ac05504be 0x1dfa12fc2b70572 0x3c1f1c00d0012) (w 0x97c2b4882f0ceb 0xabc156895d0a26 0x215a02ac25b00aa 0x146c45545698a76)))) (q (q (q (w 0x1c76184890d0d9a 0x2d22417c88d09fd 0x2dfc2af483184fe 0x22ae03a87d8911b) (w 0x22ee30681570bf5 0x1ffc35787d90cf1 0x24ee26c8aa89183 0x1a2a49fc6731381)) (q (w 0x5bc4ef499980aa 0x270608680109367 0xe4428b49df8222 0x27dc558826d0022) (w 0x210c54d882702c6 0x78c4d989df127e 0x10ac26c89990bfe 0x277e02e81a89087))) (q (q (w 0x297e2b1827f1685 0xf741ce852501d2 0xd8416182b307aa 0xd8c1a680fd0142) (w 0xc24366836b1542 0x1ab435b86b10ffe 0x17fc311801b0d72 0x1a9c28083b70bf2)) (q (w 0x2134355842b1086 0x2a6e36686b09087 0x1d5c456836b0d4e 0x2a6a554c8430886) (w 0x188c1f3889306d6 0x2bd42ff88410d4e 0x1d5c5548427067a 0x1532420c8430886)))))))))) (w 0x54d91c2 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663473045342135730190),(1,14647012050793696149510),(10,117660227608662),(13,14966702233),(27,596752388752150814567853211793),(30,16616688737389692021116073640659664902),(33,8892402621749917139120),(34,864793943329693830),(42,8966113035201688485947),(57,4575242923781300518946),(67,113261375783055),(68,71939794188743398680805580),(77,601710798849972047855851192454),(78,3948067134974747598862),(81,8191322754810601742471),(82,7969948304129068834952),(83,9150621010532305518713),(128,4243233079294842822703),(132,1094443435035164731),(133,2176945510119796596750),(141,107214867234971),(143,119859250954395),(144,131404525060142),(151,23112704508907776152210491092018125942963050119325),(157,14351864157160289263626),(162,12953550993),(168,1819509228529090594),(172,106115422724249),(173,1324114368627269638),(174,1080977170065604742),(184,1040455772629557383),(185,1076474122610204806),(203,98409981984790),(204,16711688344),(205,10994736881380184383498),(208,1058470171944280203),(215,1071954029838680206),(222,1071983720075288753),(232,94011465785382),(255,11289920813158069854226),(256,11289920815357093109778),(263,4243233078744281899050),(266,16174817433),(272,8855491117547673739323),(273,14351864159359312551942),(278,16711688337),(282,131955221340313),(283,8080538681735304528006),(288,986393882047766662),(290,12953509935),(291,34458075482580940895911954),(297,601707171592830304607492587702),(303,138553297944771),(305,806203163278794799),(314,481935191867539503),(329,9187577560622870315190),(335,1040432681274704047),(344,12027736546106740891654),(345,282280555275775397087943393298),(358,8228180207562656735319),(360,15052930516600733884422),(361,4929105909737411996040937256116362),(362,86321394729099),(372,73449327915570172112101423),(373,1035941177416278150),(374,8671005664617938149581),(382,977391632407462054),(387,63228026216474),(390,68727597850732),(392,12175256455500821782538),(393,262466865186225991416331452422),(402,43433930907690),(404,129207314800838),(405,70730351788228314701971594),(406,1053962173263995018),(407,129207516119192),(412,1071985919098724522),(415,623996742166783315452032147535),(427,113813011087502),(428,517972787932479526),(439,127008022913177),(445,284756435538791074326567403526),(446,67404772608979124358602918),(447,1139532215182966941),(448,12470512453668838203410),(451,999917329071677587),(458,1089990970954121427),(459,981902380739747986),(460,1089988771796639890),(461,1089990970819895442),(472,6936682921528885657740),(474,73752592536779443454320793),(495,1121515618656944322),(497,13087801490),(501,927843781712404495),(503,105564928573576),(506,130300517490803),(511,9335174031210683580598),(512,76473265958251212253388978),(514,9298240007917839073450),(515,106115422879901),(533,138553297944732),(534,8191322754810400415879),(541,194620672491619),(542,194621209362531),(543,194621209395299),(545,15705358563),(546,16242229475),(547,16242262243),(553,67103463585864089290883211),(556,139101174177936),(558,9298280515572252205233),(559,12953518232),(560,14966775855),(568,623995230714383414939600142530),(569,13282200732404980432968),(570,1071983720075305143),(571,16107815064),(583,9335137998015013798062),(584,139104933011672),(589,13825998961),(590,113259361722383),(592,130305953980587),(594,463901001410535438),(597,1062978719843737770),(607,309521584144435491191459954722),(608,309520072802662002023507492930),(609,37480832969660159670714402),(610,13429788193594314162220),(635,8965959893569615552647),(636,1085498367919268016),(655,1135026965348057115),(656,1022435325195247754),(660,13724936103721805086804),(661,112434676557185976996626482),(665,9335174032308114620610),(667,9335169527061636006076),(673,12952510521),(678,616567590146571190968784445618),(679,131956832059494),(680,16712106200),(683,1121523865061097589),(685,1121530462131003576),(692,76171477315281166437671095),(693,14942159963120948363279),(695,113812742193227),(698,76473708738656327737770163),(702,14351864145614343323654),(703,2535548808413768866215935795871778),(704,14499438098204019736582),(705,1747451634491162658),(706,282280554242613596177798807570),(707,14942159955973048975366),(708,15089733908562725388294),(709,517972787932512298),(710,932353984919879819),(711,103915324923954),(712,1787984031137497122),(713,1805998429646979106),(714,3187043),(715,14647165200672710262850),(716,8228094636420488282251),(719,14160715835),(721,13060808272824979218470),(723,1040451924875927691),(724,1382660064674152482),(725,8892402596457726746766),(727,8781650092015765282961),(728,8523395679932774998166),(730,122105677195626758332080162),(732,136355885244595),(733,1819518574713471015),(734,623996742129952889802278699058),(735,14942313105852063088706),(736,15052993570294320398402),(738,118209782341785),(740,9335124487216131956941),(741,1121530461929537689),(742,124804368777350),(744,80273610948643),(745,80273610948709),(752,1139544311153205436),(753,3984978655114472939567),(754,1035908187906162790),(756,307045703955143720059131199554),(758,1089951383434608754),(759,1080944184179867760),(760,85771705991302),(764,1425454),(801,1116972981198831736),(813,1053922586415644778),(815,1089973376754573487),(819,122609976402073),(823,783706608773414958),(824,131955221184558),(825,846779546028187787),(826,1597632),(831,7969961800084342595720),(832,132506654990481),(833,136905372663991),(835,70730646769417284110114830),(841,14361845782),(864,113813010628679),(866,80274013634694),(868,102266997989527),(870,58829979664463),(873,1085498366912733360),(876,3800470679781707800623),(880,972895729294188689),(884,136905372590225),(886,1071952928313557127),(887,8670811983992216232071),(888,136903694819512),(889,16980517099),(890,626469599635657134256252584130),(891,247607957310063223079140941863),(899,1085497265521918128),(901,4612194984015730008111),(905,7084337934513338441862),(907,1581212),(908,1117019166324744326),(910,8965680631905851760719),(912,136353267253361),(913,136355549659256),(914,106115489980568),(915,1058467972115472523),(916,1071978770997797003),(917,783720353071489158),(918,1071975473000079495),(919,517972787999858726),(920,977399330331181209),(921,66528239034471),(922,1035947773545725979),(923,1121527164602728614),(924,100617260687510),(925,1058466323519676623),(926,127008023109834),(927,8781650092016101015691),(928,71334740879529738610688140),(929,7822351843989569159307),(930,1071978770997665931),(931,1058467972115964046),(932,1058448728514674830),(933,463901001410535466),(934,6899775906637048275042),(935,6936817971236543094798),(936,828762948495417479),(937,1094478076094898346),(938,8670843515787013144710),(939,133605831188693),(940,481917598943272974),(941,8965991420966902775942),(942,968376736571383955),(943,132506655146167),(944,9335043399328464060556),(945,1044962122311065775),(946,1121523864993988761),(947,1139547611231568050),(948,9335137999664885547210),(949,103914385932346),(950,8892330563055696093323),(951,972883632652976264),(952,963850593868234838),(953,824242854515867784),(954,2176963522319282823190),(955,16174817464),(956,707150362641645626),(957,981864992377716826),(958,1134987379708313724),(959,105562915291270),(960,837749804301860922),(961,1139531116141191322),(962,101708516868118),(963,122060556427459),(964,138552290541681),(965,819735405792378934),(966,1040432131183337622),(967,1139532216458084546),(968,1121496924475826326),(969,1139547609419432119),(970,1094503917571096746),(971,1139516821147631770),(972,599234011486632664189098901639),(973,122060220686486),(974,1062978718233223343),(975,14899863727),(976,1139547611231699122),(977,16980123805),(978,1139547611231748312),(979,481918149437308975),(980,1035945575462789254),(981,132506654941360),(982,1089990970953957398),(983,130857387450534),(984,544997684231585830),(985,927821796849270862),(986,8781492448984833335435),(987,132507124498599),(988,16175186087),(989,842274297670213779),(990,1085498366644265136),(991,1040453573605965959),(992,792727552393306248),(993,1085498365033545904),(994,1071974922706862215),(995,8486484158686758821927),(996,972888033719689352),(997,76171477315288311585497263),(998,1099011914909302966),(999,264949393987766175309473398790),(1000,1071957328373358734),(1001,481917598876090382),(1002,72846561763902285077364806),(1003,111607678853218),(1004,463901001343385614),(1005,68727597850684),(1006,463924642386993199),(1007,1071985919098314891),(1008,103366643605651),(1009,1071985919098216587),(1010,66528037625912),(1011,124806986326186),(1012,8191340768109532520602),(1013,517967838720778295),(1014,1085485721589465289),(1015,76473745663672971553325268),(1016,113811198918798),(1017,517946946456313882),(1018,981890279601266710),(1019,109409125228631),(1020,139102985756733),(1021,16711688368),(1022,1053945679448522926),(1023,113262582947855),(1024,122060489121946),(1025,1139544860908855483),(1026,905332938857906342),(1027,68727060914236),(1028,1094495120404332698),(1029,999912930287149198),(1030,1040449725315760270),(1031,995414828352340162),(1032,999912930287083655),(1033,16175186156),(1034,1103501219409182857),(1035,16175055055),(1036,9298280542513911234761),(1037,1053968769527734371),(1038,1085489569880162502),(1039,12282380438),(1040,83572682735750),(1041,247607957310063223078939344902),(1042,139104396075184),(1043,136355885326525),(1044,1581244),(1045,1094477526070509718),(1046,1094477526070542490),(1047,132506990420144),(1048,106114617319485),(1049,8966135555399117086874),(1050,9187568539678377894089),(1051,999919527894032538),(1052,1094498968359362743),(1053,68727597850680),(1054,623994324130717164113633624198),(1055,70730351792736862400528588),(1056,343045006045318075210354470082200592711771),(1058,34760565358550211042435099),(1059,563012083009732682),(1060,1121528814340202672),(1061,2028466291749516060052333485178886),(1062,9298280541963685781725),(1063,1071958427885158542),(1064,1040449725517127830),(1065,12416131188),(1066,986394433817034909),(1067,1099011914909311159),(1068,1071970524055822351),(1069,61057026490673648194666635),(1070,8966176068551893532811),(1071,134156727894211),(1072,12953518225),(1073,707144865620779144),(1074,139101174431901),(1075,12953510063),(1076,338961617419128120056336216252524655026362),(1077,12953264273),(1078,986394433816969373),(1079,12282175623),(1080,106115422945437),(1081,106114684428430),(1082,5839044663),(1083,129207314800782),(1084,8486484121852918226966),(1085,15772401871),(1086,8080624277618901082254),(1087,73450914385104509913620614),(1088,837769598262952107),(1089,12953452697),(1090,999917878962176135),(1091,1071978770998050951),(1092,132507124637884),(1093,12953452601),(1094,8855491110951476691022),(1095,1053947872028516378),(1096,132504104698040),(1097,569519521424225367597751271618),(1098,7158178974346951868550),(1099,4464630041924447559750),(1100,100617193570454),(1101,15772475614),(1102,136901479833735),(1103,12953518255),(1104,47832514355250),(1105,589329584920792352575284904130),(1106,1094498968694833299),(1107,130857387704518),(1108,1139547611231781084),(1109,463914196019830826),(1110,9298276039463033012434),(1111,16175161566),(1112,73148203427459771806474379),(1113,16175169771),(1114,1139544312226996437),(1115,1139543209829179544),(1116,869297544366366874),(1117,1035927979517403175),(1118,1040450275608510671),(1119,1581239),(1120,8486430120994962530346),(1121,134702188167317),(1122,1094498968694874259),(1123,569517707998579937309007175827),(1124,122060287959235),(1125,12953542813),(1126,65893393987040003142942866),(1127,8633918497494601515146),(1128,106114751783068),(1129,9335137999663341830338),(1130,133605831123122),(1131,16175128798),(1132,71939720343215909902057670),(1133,15503966415),(1134,9298244511517399384267),(1135,1071978770997559371),(1137,8670987648569691291822),(1138,1049465170840576134),(1139,128654538793103),(1140,132506990665904),(1141,1139540462862344379),(1142,999920078252826651),(1143,73450877460088965743984778),(1144,4427668968992600850466),(1145,1135039063466533059),(1146,106115489988665),(1147,71938244396500788295458962),(1148,1085498364362350731),(1149,1058442681200550027),(1150,9335151511563212128460),(1151,626472924366164548418442690754),(1152,623994928667413969166757707983),(1153,12953264177),(1154,999917328870269063),(1155,571995401502796126497476264070),(1156,1049457472782409878),(1157,133603213631638),(1158,68727262290027),(1159,999917878961135687),(1160,73148203422957272563351750),(1161,8892402627248079315142),(1162,1085494518957662409),(1163,132504104698001),(1164,1139543209829179537),(1165,8929296115395498295479),(1166,1085498367919333575),(1167,76171292834334579537576138),(1168,1139544311555875029),(1169,105565666893963),(1170,8191340768109532520587),(1171,1135044011537178840),(1172,1085496717980950733),(1173,923349533773119624),(1174,1094477526070583435),(1175,15973703895),(1176,563016481593237611),(1177,8560118009300832690321),(1178,1071983720075436198),(1179,1139516821147566234),(1180,986391685037965469),(1181,16175128752),(1182,8929066404872709161106),(1183,601697498931764164178862096518),(1184,136354006221005),(1185,73148203431966121018425546),(1186,991333),(1187,8892402627797164040390),(1188,604188189606152443928815042619),(1189,2250768515762013560846),(1190,132502963200105),(1191,56630687973455),(1192,1135039612953878729),(1193,9335169527061703000269),(1194,1094477526137757862),(1195,995415927595483293),(1196,76171182144862937690120394),(1197,73146875099735434166681735),(1198,133603750527158),(1199,1121523315976560841),(1200,105565666893958),(1201,1121515617918664857),(1202,136902151110809),(1203,1121523865061171353),(1204,8966117539901095518355),(1205,1139540462862344349),(1206,1090000867967975594),(1207,132507124957369),(1208,626463856500081148675191488666),(1209,128100017422374),(1210,16711688367),(1211,972878135094853777),(1212,4908892835657731628581331590660230),(1213,517970588104056911),(1214,1094498968963309715),(1215,1067475172176052429),(1216,1062978718233084003),(1217,1058467972115964102),(1218,16107626630),(1219,9187523484983694737458),(1220,73148203431966121018384589),(1221,130857454854339),(1222,139104932790485),(1223,247607957310063223079140941830),(1224,626470506440742849764356899020),(1225,8781627578416547618958),(1226,1058470172145868939),(1227,8781690632659353026761),(1228,73450397984372232077967546),(1229,1139516821147631786),(1230,1071978770998018063),(1231,121510599155912),(1232,6789108968389319221384),(1233,8191286724913870004366),(1234,8966117537701804040339),(1235,8966117539350199099539),(1236,133604757094517),(1237,1117020815256895700),(1238,1094477525197996179),(1239,16175030479),(1240,1089990971155439762),(1241,8781690607368437637255),(1242,1040449725315375251),(1243,4827795385798770404393713549787270),(1244,15503941839),(1245,70730720759141332610760839),(1246,63228026216470),(1247,9335052420824926757018),(1248,7158178960051690094726),(1249,626456299680560257235109888134),(1250,282281160218219465731658104847),(1251,139104932995265),(1252,15637946552),(1253,932331444260397192),(1254,8634058124477420159002),(1255,116009685147786),(1256,71938244450550581296488618),(1257,1058448728716075162),(1258,905307647472943244),(1259,15089733922307694616582),(1260,14942272563556993163270),(1261,4908912643605202254936924618899590),(1262,133605831155925),(1263,8633859946850014077069),(1264,601709892007970333899510874306),(1265,71939277553795349765021835),(1266,1071977121730609294),(1267,8929278100444950347814),(1268,15973671119),(1269,71939720181062681064751242),(1270,8670969634721743102099),(1271,1071984270166999215),(1272,71032730835103358228185226),(1273,990895282651816076),(1274,1085489019990057105),(1275,127005405601962),(1276,101167351849095),(1277,8523350638987960705218),(1278,76473081472792229632860314),(1279,999912930018713742),(1280,968387732895309959),(1281,792719855811911816),(1282,1135044011537137876),(1283,999917878961627271),(1284,127008761307334),(1285,873796744135131270),(1286,8966135548799832473746),(1287,69521425950599287017750662),(1288,1094498968963571890),(1289,73450582456316567458594962),(1290,770195260269748360),(1291,71939757254709658328088714),(1292,1040455773166624934),(1293,109408319979558),(1294,127008761372879),(1295,2089335797133173826439968242941962),(1296,517946396499173414),(1297,9150688559029829476539),(1298,8117490716677812420753),(1299,6107578427),(1300,71939277598838493468090510),(1301,13060772240176380764199),(1302,72846451619420630209118346),(1303,134706416558269),(1304,5839142967),(1305,69823805015486530030190735),(1306,79723989368881),(1307,1040453573606457486),(1308,1089992620221554834),(1309,75264524574548275565707448),(1310,1035947225669755014),(1311,522480785875066930),(1312,16107815104),(1313,1135043461848514738),(1314,923334691171475592),(1315,16107700303),(1316,1085464278964977830),(1317,132506721845423),(1318,8191340768108727459987),(1319,71939609680763667063554182),(1320,8966189605742276296870),(1321,1035945574924935239),(1322,8966189605742343676070),(1323,130854300278954),(1324,14160683030),(1325,995415378779332754),(1326,132503433502890),(1327,5111707026056210783484770608193652),(1328,131956026753114),(1329,132506722099376),(1330,132506050887786),(1331,224308023312483),(1332,601708380518645410685210747014),(1333,16107815056),(1334,968374537145409671),(1335,71032730812578761746538634),(1336,1058473471284658342),(1337,1135040156668993653),(1338,16175169759),(1339,7600878270131204579382),(1340,2028466291749516073564784185065478),(1341,1139544862251368636),(1342,932341891634241681),(1343,8781708649256550097071),(1344,67103352950441142543122578),(1345,1071953480082661511),(1346,1071953480082710663),(1347,905320292393558156),(1348,8892402616801242398895),(1349,8191345281055142944907),(1350,8670969634721742692491),(1351,8781704123664945242278),(1352,1071985366658392239),(1353,544997684567400496),(1354,7969898747490334834833),(1355,1139531114798727325),(1356,1139516821147680944),(1358,1139547607875936432),(1359,136905372844208),(1360,58829979639834),(1361,8191345281055680061597),(1362,40213812376413816909377341111314006216),(1363,486447590205251631),(1365,576949579732942313738684973250),(1366,16107372623),(1367,1094503367748239538),(1368,1071953480082833547),(1369,1080944184179867727),(1370,15772401839),(1371,58639839069350577686372486),(1372,15503966383),(1373,1121502422637977753),(1374,7416487435122425118868),(1375,16175055023),(1376,224308023345251),(1377,1035945575865385031),(1378,932356187030143111),(1379,563012083009732650),(1380,9298023766407657570346),(1381,8781650092013953073291),(1382,3689605549610974412834),(1383,14430101679),(1384,8191345281051384692870),(1385,133605830647955),(1386,1071977121730117771),(1387,481935193411280922),(1389,8781708647058667856007),(1390,981870491076845706),(1391,84122371473548),(1393,132506990764208),(1394,9298276039463032807607),(1395,932331444797317259),(1396,522480785270988887),(1397,106112604012680),(1398,1094477526137757873),(1400,106115490054319),(1401,136902151209135),(1402,138553297944777),(1403,544999334170386488),(1405,986403781008244890),(1406,8191345281055143190685),(1407,8080633257327412322444),(1409,842270998262898835),(1410,1094477526137757831),(1411,8191349782456284315798),(1412,8781474434036232470663),(1413,999919527893614667),(1415,1040432681274720431),(1416,7121285486749288890539),(1417,332155970303838139347944222101458357067962),(1418,132507124949185),(1419,1135044011537268920),(1420,1135044011537260737),(1421,517946396499173398),(1422,100617059246230),(1423,8486430115490425069607),(1424,16175128769),(1425,119857236893723),(1426,117659959230487),(1427,8117486230120816607376),(1428,71939720181063231424544906),(1429,1035911480870297639),(1430,111607678853162),(1431,130305751867434),(1432,1094495120403939478),(1433,43435675926575),(1434,463918595677175855),(1435,47832514355238),(1437,265742617134940179),(1440,968380582781444234),(1442,130857387704515),(1443,9731948684),(1444,106115489980561),(1445,138555110088899),(1446,1099011913835569335),(1447,131406874632330),(1448,15973802179),(1451,828762947891437703),(1453,837770698042949747),(1454,76473450416678153426804881),(1455,123617129618052973334986786),(1457,1040453573605990535),(1462,127008761438393),(1463,1085498363892588714),(1464,30790016974875),(1465,131953878229050),(1466,8966135553199758000274),(1467,91812912316438),(1468,12953444505),(1469,463924643528040486),(1473,96767292088460),(1474,8892402616801242398896),(1475,1071953480082866191),(1476,131955221282874),(1477,1139547611231649980),(1478,136905574113433),(1480,9187437916593593720982),(1481,2029367053930761338907),(1482,247607957162475755841419141130),(1483,1085495067438227601),(1484,136905372721297),(1485,4243192539750297198647),(1487,79723988656143),(1488,1085496715900305582),(1489,927821796849270897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577228,get4 s2577228 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577228 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110a420c8410d55 0x1b4c2138757162a 0x124a421c1e109ba 0x1d5c15984370972) (w 0x7ac3698427073a 0x2a841b185fd0142 0x14041db84d907ee 0x1a6c18488410d2e)) (q (w 0x28602a86a10d22 0x2842218757067d 0x28602a86910d36 0x17e424e874f07f1) (w 0xcf438381d303d6 0x1d5c456836b084e 0x2841438b210886 0x28621588411086))) (q (q (w 0x109c159c9f50bf9 0x27d455d85f2873b 0x110c3ab839d084e 0x10ac0508055109a) (w 0x7ac30440a19082 0x1d5c213833d0e0e 0x1a541438b210886 0x10ac42080550142)) (q (w 0xe7608685cc8143 0x1ae4358871d0d65 0x154225cc0a10d4e 0x58c39b46978a1a) (w 0x5bc234470789ce 0x24fa0b7c4e705ce 0xe7239bc6731382 0x6c311439d8222)))) (q (q (q (w 0x8142a688388e9f 0x28425c8a608a9b 0x1a8438e869c8973 0x28446586910d36) (w 0x298421584b900aa 0x243c1a640a18142 0x2c4a25cc3090d9a 0x11c41d183af0752)) (q (w 0x784369842715ea 0x2dcc05084e31332 0x188238ec0550d22 0xe8c1d488930036) (w 0xcf44598b728eaf 0x2bd42388757084e 0x28402a86910e3a 0xcf419b879c8e3b))) (q (q (w 0x1e760ee8b6e8eaf 0xa1c4e8484189c6 0x138c4208a4103b2 0x1c74050842b033e) (w 0x210e45780a09083 0xea61d183a91125 0x232c420874f1085 0x290a421c71d0856)) (q (w 0x115a426c27d0946 0x11b40ab818b1302 0x1abc35b86791182 0xcf419b85f90d66) (w 0x11c457a83a9084e 0x1d3c42088430142 0x10ac38e88cb1082 0x68c290890a9083))))) (q (q (q (q (w 0x4a43a94843895a 0xcdc421884d0946 0xea42138569067a 0x2842388af50856) (w 0xebc5a64569840a 0xf3c48548438746 0x14ec5a68569109b 0x15a638e88411086)) (q (w 0x1b4c25681d303a1 0x2dcc19b833d09ae 0x1a4455a85f902ae 0x109c02a86770d32) (w 0x2bd405084710752 0x12bc0c588c083a3 0x143644985510a1a 0x14341f38aad0d4d))) (q (q (w 0x1a5c449450d8bf2 0x15a4457850c8d2f 0x7443ab8337067a 0x2bd423883a9084e) (w 0x22ac344450d8142 0xcba344c3650e1a 0x10ac28681d11576 0x15420e8c0a10ad2)) (q (w 0x109c1ef832f875e 0xc92420c7570a1b 0x12b40c586d303a6 0xcbc213833d066e) (w 0xcf453a43258d4e 0x21042fc832507be 0x15a40e885790d16 0x1a9a192c0550142)))) (q (q (q (w 0x12b42fc818b0d12 0x143419e83370eae 0x15a402a868b064a 0x7442bc80a108e2) (w 0x109c1ef8868864b 0x2842388af50ad2 0xacc5b9450d864a 0xc9402a86910a1a)) (q (w 0x14360f386d28567 0xcbe286832f084d 0x15e419781e70085 0xc941598abb08ee) (w 0x7462b4842b03a2 0x135c369824d15d9 0x3843aa84ae8567 0xc964858697134a))) (q (q (w 0x128c3a981291059 0x10ac2bd83250a9a 0x109c19b833d15ea 0x15a423881d11086) (w 0x1d7441e41298142 0x15e4256824d160a 0xcf419b82b30252 0x15a438e8843084e)) (q (w 0x18fa050c1d10142 0x245c5b9412980aa 0x1a44094828d0bfa 0x156050899900aa) (w 0x291a094cab10eb5 0x1ffc25c86b1025e 0xf9405187370bf2 0x1aac353837f0c46)))))) (q (q (q (q (q (w 0x190402a828b084a 0x1ec37640a38142 0x4be14585790e6e 0x1d3a0e8c1db0bfd) (w 0x190405185ff025e 0x20a2051c0a100aa 0x154051812f8512 0x23344cd40558142)) (q (w 0x23c2ff40a18512 0xace11e88648147 0x1b5435284290a8a 0x97c289851b0a5a) (w 0xabc15682b9056e 0xea4552405580aa 0x2c2212fc0551126 0xabc42f43258042))) (q (q (w 0x46e08d8800865f 0x4d219ec17b1491 0x10cc1eb442780ba 0x5f432f4429918e) (w 0x11c61c788508857 0x24ca251c4d91091 0x12b60b3847d0496 0xa52257c4330b61)) (q (w 0x184a25cc1e504a2 0x143635a863710d6 0x18c09a80ef0131 0x15a609383428a9b) (w 0xca22d8c19504d5 0x80c58142f785ee 0x18de03b85fe8c27 0x1ada344c27f100d)))) (q (q (q (w 0x25bc2ac4697814e 0xdd41fe43df87be 0x6a402c88b08da7 0x1b56145864080b3) (w 0x1bb60db81b104d1 0xe5238ec1fb0455 0x262c4514395954a 0x1640d3447988f2)) (q (w 0x1a64252867680b3 0x6c2f941a78d0e 0x1d561918afa8d0f 0x11523abc15f06f9) (w 0x53c24c475d858e 0xdd4366483d8296 0x210e03a81469083 0x2bea424c2871691))) (q (q (w 0xbc04b485f8642 0xa1c323486980f6 0x1aa400a81e50536 0x1dca303c607002b) (w 0x2623b9c03101b2 0x137404548a382fa 0x231e4ea82c09157 0x1582466c28704f1)) (q (w 0xc544fd4561896a 0xca2470c35b06ba 0x10c44c4490f85b2 0x24fe0bd8a629267) (w 0x125a4b7c17508c9 0xb241de49818612 0x262e42583b89313 0x18d435988490035))))) (q (q (q (q (w 0x1aca4ccc6110ca2 0x41c34e499b917e 0x7ec13549a58dfe 0x92422e829c9383) (w 0x117625a8b2c8493 0x138c0e681750e91 0xbfc40749d5833e 0x1bd2407c0f101ea)) (q (w 0x1dc5d146f589c2 0x266c43380210bfe 0x2c5c0bd8239090a 0x214027893690cf) (w 0x92454e81e50e56 0x13a443340858042 0x2bcc54c826d0396 0x80c102808503b2))) (q (q (w 0x18dc042c231045e 0x219e2718a7e8e57 0x27d610180850efd 0x80c524c01b1041) (w 0x10e40c0898694eb 0x29d443381cf0cb6 0x7bc2bc87af0bca 0x17b42e68231045e)) (q (w 0x80c00882ab040a 0x80c3bf45ed93ea 0x916101866f048a 0x1ecc2bd84dd1565) (w 0xaac15482451346 0x17b44fa82030022 0x17cc4308622848b 0x91406c822f0bdb)))) (q (q (q (w 0x76458881c8848b 0x1fd63fa86a88cdf 0x261e0f489c70bfd 0x62440a84cd09fd) (w 0x12143418553130e 0x8bc122800d0462 0x13fc2428b1689ff 0x1b6a27fc22f040a)) (q (w 0xe941cd455390f2 0x21433786708737 0x21611784ff0462 0x2c5c39581810391) (w 0x674118822f040a 0x19cc32041c9848a 0x1b5404285f9048a 0x21604285f90392))) (q (q (w 0x146c28483750d55 0x25e409980e90aaa 0x44400a805d0a1a 0x19042ff80dd0036) (w 0x8140f782990bda 0x6e41178245000a 0x1bc41bf4015810a 0x4cc09c83b101d2)) (q (w 0x7261e98468810b 0x8c64d8839b0aa9 0x19021cdc31f12d9 0xa2432043a58492) (w 0x17fa1d2c015074a 0x2c5c0c381811406 0x541d282870516 0x56102822f048a))))))) (q (q (q (q (q (q (w 0x19042ff8111084d 0x61c0c0808e874b 0xec632085ff00ba 0x2c5c0c381810145) (w 0x9140258051040a 0x21432044ff845e 0x80c139804b09fe 0x8bc14c8245001a)) (q (w 0x12c49182788097 0x12e11782450532 0x2c5c2ff80790761 0x54122822f040a) (w 0x92200ac04b0daa 0x9b41378015126e 0x68c20240158096 0x67c255404b8af2))) (q (q (w 0x24bc4f48054810b 0x57c54742458af2 0x5600a82388493 0x22fc2bd84db0d4d) (w 0xac014882a84df 0x12ae01184f68763 0x442e682ad1071 0x2bc5a7883889ef)) (q (w 0x13fe485800b0c26 0x17b641c887d16e9 0x2612309c8bf0efd 0x22fc353426f84de) (w 0x110c2f688ee8cdf 0x81433784e109ca 0x12ac1d8800509fe 0xec40dc81208763)))) (q (q (q (w 0x15ec45f826f01c2 0x28fc35a40e19216 0x24ca137c6b10d5e 0x77449d43b1883a) (w 0x5600a823289ff 0x52119c4851495 0x1902242c165049a 0xa2c49c45ed937e)) (q (w 0x19c626e88f88cdf 0x144a341c4310ed9 0x137c52a46f18a5a 0x1db627489e28e57) (w 0x26ca20ec41d12a5 0x7a4256481589ce 0x21e627389ee895b 0x2aaa43ec8c91125))) (q (q (w 0x10cc48348939192 0x23e6154897091df 0xea2483c4e3136d 0x2d421443a9857a) (w 0xde15e8036816b 0x25ba12fc8c904bd 0x14f4053442989ca 0xea615c83a8814f)) (q (w 0x2d2491c4d71321 0x41c00040b5815a 0x24be16d82c08003 0x75a245c2bb0915) (w 0x17e22c8c5910b4a 0x22fc32045a582be 0x29bc3f189d49267 0x25b65bc86309273))))) (q (q (q (q (w 0x12c537496f8d5e 0x25e626a808892e3 0x24ea4c3c4c91025 0x135423e872b02ea) (w 0x10cc21780891242 0x135223ec579057e 0x10cc21780891242 0xf62044c579057e)) (q (w 0xdf4008822f004a 0x7740af8671039e 0xe1415c84610bf2 0xaf446a847d016a) (w 0x13562bc808913ba 0x9cc4c8c1370c81 0x27c43ef82789363 0x22244d849b38af2))) (q (q (w 0xf62444c5791366 0x27c400282eb01c6 0x24e400d888904da 0x2d404484d5141a) (w 0x10bc219857908fa 0x23544ee82bd048a 0x2261c285130766 0x94015884f01ed)) (q (w 0x7e06d83d9003e 0x15e42cc817513a1 0xa1c1d2447d833a 0x13542b1865489ab) (w 0x7c008847d04fe 0x135605a85790036 0x213e31d827f0ac5 0x213c444c8290c45)))) (q (q (q (w 0xae41228a0d09aa 0xe1428983b30a36 0xaf446a80b51242 0x144f544d593ba) (w 0xf6417580250056 0x814311801b01ba 0x10cc2bc84d5117e 0xe1446a89dd057a)) (q (w 0xdbe1b782bd8112 0x1356231818501e9 0x2b426a817701e9 0x27742bc836f141a) (w 0xe1428983b311aa 0x4f21b7c623057a 0x126091811f0092 0x117a08fc291026d))) (q (q (w 0xece1b782bd16da 0x6c0ec81ab13ed 0x22fc506800b0766 0xaf4044838506de) (w 0x9fc0b185988113 0x1cda1b7c75b0ac6 0x96c1b786550ed6 0x144c28d82b902de)) (q (w 0x235404482bd070a 0x232c30c416f9242 0xdbe00d82bd8c46 0x4a2044c08902de) (w 0x58c43c81810f5e 0x5be14587368253 0x15e415e81290035 0x21e40c089f68253)))))) (q (q (q (q (q (w 0xb9c0b484688767 0x229a094c1290af2 0x4a4173c519079a 0x4d430c41298af2) (w 0x1dae0838ad689ab 0x11a2173c57905cd 0xe441e6820b02ce 0x1ebe17381290af2)) (q (w 0x2db40b381c90471 0xa7431141c98af2 0x6040c380f7109f 0x11a41e3818508c6) (w 0x2b4054857908c6 0xb9c09481c9141a 0x6c42740f78f5e 0x3dc5b6817502c6))) (q (q (w 0x4a63fd862281ef 0x4a20e4c01b0302 0x30a173c5f303b6 0x3e2061c8c3114a) (w 0x25c44ae82e71682 0x61c5588433085e 0x152c0e4818102f6 0x5ee14985790a92)) (q (w 0x15e41a0833b0951 0x7260ed85f2830f 0xb9a149c76505cd 0x4a2149c29304ae) (w 0x30426a42e782fa 0x1464440820904e6 0x61c17385590782 0x10cc2bc840512f2)))) (q (q (q (w 0x6c0448245085e 0xdba0bdc17b0526 0x5ec29d87cd12e2 0x5ee044842f0866) (w 0x215c00884850a75 0x12e2bc804b11e6 0x69414887df1321 0x30445f82450af2)) (q (w 0x5ec462804b0036 0x12e2bc84050112 0x26420c3c7df0245 0x61c04482450182) (w 0x25c41488579118a 0x22fc0258433085e 0x5ec02585c502f6 0xe4410485188097))) (q (q (w 0x27c415e81a482f7 0x61e00d842f0866 0x121c1e083cd128d 0x261c044800d0582) (w 0xa4e0c385790096 0x121c14983df1159 0x2240c3800d0582 0x61e0258579130e)) (q (w 0x2243e682330a75 0x12c0c3893903ba 0xa4e2bc8433085e 0x44125807b0be5) (w 0x73c33888c506fa 0x61c0ee829302be 0x22fc33a85790096 0x5d444c404b8526))))) (q (q (q (q (w 0xf3c09488ac830f 0x4a6044823901ba 0xa4e45f824b0c45 0x10bc14880491321) (w 0x20e2173c8bf048a 0x6c06082e7109a 0xb9e04488c502be 0x8bc2ac81810251)) (q (w 0xf241e78519115a 0x8e2094c2e70112 0x4a617381290526 0x48a117c3010e81) (w 0x10cc5354293809e 0x30405488a485cf 0x774119833e8153 0x306302860f0c12))) (q (q (w 0x12c044843305ce 0x1dfa119c01b085e 0x21ac0e78ab100f6 0x8cc00d857903b6) (w 0x1ec410423382f6 0xcfe0ed81cf1562 0xdac31a8a9f1159 0x18cc18483f706ca)) (q (w 0x12940e986290c5a 0xdbe21784330af2 0x10cc1b780750c51 0x17e430f836f8c62) (w 0x8cc0bd8089067e 0x15e407b804b0252 0x17e40608a6a867f 0x10cc19f85fb06de)))) (q (q (q (w 0x10bc02580f70112 0x1ee2060c2330252 0xa7424d42338af2 0x2664219817502ee) (w 0x2232060c0c10466 0x1b8a119c78906ca 0x8cc110c69d0442 0x1a1a119c42f0866)) (q (w 0x15e454f81dd03d2 0x1f3428d853b0466 0x22402581290182 0x3065bc801a8097) (w 0x18843d387f90bc5 0x6ac3ce801b0bf2 0x146450681ef0016 0x4a62bc86cd06d6))) (q (q (w 0x2a4432288650d4d 0x15e409486290036 0x193c43286b08253 0x4a4319801b1522) (w 0x1edc55841298af2 0x7745b781dd0356 0x15e4094862d0036 0x12c2178433048a)) (q (w 0x189c2bc8b848253 0x92400d88e9099a 0x4a402580890af2 0x7a406e85f28467) (w 0x4a60948233030e 0x11842fc81c90491 0x1e4a0c3c6670af2 0x4e432042338782)))))))) (q (q (q (q (q (q (q (w 0x1adc39986b2867f 0x2bdc372436f8d5e 0x146c1b743cd8dbe 0x61c3e6852d01ee) (w 0xf321efc1290096 0x151438d43cd86ca 0xd9411043cd879a 0x886219842f0252)) (q (w 0x8f411088650c89 0x146c29683df079a 0x10cc09481870f9a 0x1862094c04b01ee) (w 0x12c4328433046a 0x8863d18618830f 0xdbc025818704a2 0x61e3e6851b01ee))) (q (q (w 0x188a1b7c9871245 0x61c33383cd917e 0x10bc025812906de 0xffa0c3c5790866) (w 0x4a40c386f10466 0xf042a841298096 0x61e025852d0de2 0x91440186d50ae1)) (q (w 0x23da119c04b0252 0x9f408e804f035e 0x4401880f2835f 0x15e406181af033a) (w 0x4a40bd8089085e 0x8cc28883cf055a 0x3f44e641af8036 0x12c0d7828b04ee)))) (q (q (q (w 0x4a400d893906d6 0x14442bc8433085e 0x56405041af8466 0x5ec025842f035e) (w 0x28611985110252 0x13341608037164d 0x4a405082bc806f 0x96452b801a8143)) (q (w 0x15e42b988eb04da 0x13440d189b282b3 0x6be00282eb0576 0xd04219809314d5) (w 0x1d6c16f80250582 0x15e415484fd035e 0x10cc21780f70112 0x12c2b381290a32))) (q (q (w 0x20a412c40938a26 0x4a441c80db030e 0xf64289804b0ace 0x9443bf42338126) (w 0x20e40bd823301c6 0x8ce04983d90252 0x142cc801b01c5 0x159c04983d90466)) (q (w 0x5dc0c2818302b2 0x5ec025824502fa 0x20e42898519030e 0x292049c1290142) (w 0x1664558828b02fe 0xa5a0acc01b0af2 0x1d6c35281d91446 0x146409481870112))))) (q (q (q (q (w 0xa2c05242338a26 0x340ac847d02f2 0x22400d80db0466 0x24c09480a10096) (w 0xdc24584d0814b 0xde0d4827915ba 0x15cc01b89b11365 0x2a640e781890daa)) (q (w 0x10bc02582450af2 0x3dc0c385190866 0x22405483d30126 0x840138009000a) (w 0x20e405280e3003a 0xde094817b0142 0x234c1a08b4703d9 0x2242bc83010582))) (q (q (w 0x20a4122804b0ae6 0x74010800907a6 0x5ec41c80a501c6 0x28401b81810252) (w 0x7b614486d482b3 0x724094804b02b2 0x2a2201bc0a5006e 0x2222052c2a9099a)) (q (w 0x566094804b03da 0x940e781db14d5 0x2940d7875b0056 0x15e407b82450ae6) (w 0xf6415481590036 0x4a40508519006e 0x224219842f0096 0x2af400f82ea814b)))) (q (q (q (w 0x6c052828b0186 0x24c01b83d902b2 0x2242bc80a10a26 0x4a4219804b01ee) (w 0x4a40f6804a803f 0x474006847c806f 0x8cc42986428127 0x146c094818702f6)) (q (w 0x1c8a050c3c10a26 0x1334078823d0a8a 0x28400480310e62 0x15cc0c3851b0792) (w 0x30c21982450096 0x9e40ce80890a26 0x5ec00f83c10126 0x24e0948037085e))) (q (q (w 0x17fa052c25115e1 0x58401680c380f6 0x24c33980a10062 0x7c1e383c9014a) (w 0x1ef2049c129006e 0xfc415d84d103ba 0x10cc2bc89390126 0x61c0948089085e)) (q (w 0x12c01b8573003e 0x20a44c84093848a 0x1ef426889b304e6 0x4a4219842f0af2) (w 0x91402580370ae6 0xaec05483c10a32 0x224049801b07e2 0x2642050c01f030e)))))) (q (q (q (q (q (w 0x9cc016808703ca 0x5d426889b310fe 0x21c0f38622810f 0xad415d82ff0142) (w 0x24c00d80a907e2 0xf1c28c80370ae6 0x91400f83c10792 0x10cc217804b0112)) (q (w 0xb4a00fc1870252 0x15e40af87d10a42 0x2a0a01bc01f055e 0xbaa025c1db0af2) (w 0xbf41f84087900a 0x10cc12c808707b2 0x2dc2b48730810f 0x21c01980bb0cfe))) (q (q (w 0x21e2b981db0096 0x14c404380d70c45 0x22a42b6828f0a1e 0x67c24f84a70ae6) (w 0x110412285790396 0x12c0088391006e 0x76c47d801f055e 0x21e06b89a0806f)) (q (w 0x12c00886230c82 0xdc0bb8179055e 0xde0ed88fb003e 0x2260cf839d1359) (w 0x27cc33f80630e61 0x22414886230066 0x12c00882450c82 0x76c47d801f055e)))) (q (q (q (w 0x127c19e4037806e 0x2262bc8ae309fa 0xb9a049c7310cfd 0x7740444037806e) (w 0xde3a7801f006e 0x1562050c6670c45 0x2962408707078e 0xcc55880870021)) (q (w 0x190431181db102a 0xabc0b185790bfe 0x2a600f80370886 0xf1c2e6867f0c81) (w 0x96455884671376 0x2a40be81850306 0x110c0b180a10af2 0x188a050c01f006e))) (q (q (w 0xdc22180a504ae 0xde3a7801f0142 0x24ea050c0750dc5 0x24ec22140a583d2) (w 0x2a601b801f03ce 0x13e425985650c75 0x9fc01b857903ce 0xdc2bc81e70f86)) (q (w 0x6a07bc0a90de6 0x79c05480f70112 0x8d400fc037003e 0x11da01bc433006e) (w 0x7e01b801f0866 0x2da01bc9171559 0x12409b408981ae 0x104c51c84168093))))) (q (q (q (q (w 0x2de19189248153 0x17fa07bc0d10d09 0x841ab411d96f2 0x28c453b80f68253) (w 0x1a9a07bc3bb0772 0x1fb20acc6af1312 0x5de26d82d70e7e 0x17ca0bdc1dd0ead)) (q (w 0x136c46f411d823a 0x6be27089e8830f 0x18fa0e4c2c9112d 0x65413441dd9646) (w 0x1acc3f286ae83db 0xd7402988ee8467 0x29a211ac72d0e7a 0x2062122c007003e))) (q (q (w 0x1bc3ec42598a02 0x32c59d406f8326 0xcc419a84928197 0xa5e2208ad2851f) (w 0x15ea15ac4230bc1 0x6543a542d3803e 0x1cec17b82c085cf 0x35c06d877e85ef)) (q (w 0xbfe529834c85fb 0x17e2198c4df14a1 0x66a19ac4610186 0x4144ec81070b3a) (w 0x1f642528147035a 0x34406185f90337 0x123403483350cf2 0x1aac00986590d46)))) (q (q (q (w 0x9419886af0d52 0x20ac34540c38046 0x66c0a38679020e 0x91a0cdc6590d46) (w 0x9a40e1826b0366 0xc141b1898a848f 0x1f43538ac305fe 0x41c12381930bfe)) (q (w 0x32433c882b0d16 0x1a42fc819b01a2 0x1964356848d0a02 0x1aa435580210026) (w 0x8c01283310d5e 0x2ad2061c0c3156a 0x66a064c0c3003e 0x123403486ab027e))) (q (q (w 0x3242fc80210026 0x8c01283310d5e 0x24141b586ab07f2 0x2412009c0c3003e) (w 0x253a061c42f071a 0xbfc181840d06d6 0x6c35386af0d52 0x188c2ff807d00f6)) (q (w 0x9419880130186 0x1dca064c0690046 0xbfc1818417024a 0x21d433c41258d4e) (w 0x3244a7836b024a 0x1ec3538ac30036 0x17fc320862300fa 0x1abc00980c30d52))))))) (q (q (q (q (q (q (w 0x1a401180250662 0x8e02782368027 0x217c353806905fd 0x4c01184170606) (w 0x30e4a786a6804b 0x1dfc06180790bfd 0x4c012836b0726 0x963208451076e)) (q (w 0x78c06280431529 0x10544ab8a4102b2 0xedc35282ff0606 0xe4c05d84510d4e) (w 0x188c00d80770efe 0x10c432080230bfe 0x4c03480250af2 0x7bc0688b76804b))) (q (q (w 0x217c28c8679149e 0x1dfc1c9829712fa 0x1abc26f84410fc6 0x9600983b7004a) (w 0x202402982fd0c45 0x9601286a91662 0x4c01280230c81 0x1ac418482fe8027)) (q (w 0x1bdc13440238d56 0x93c5ab402584ce 0x3261ba8a268187 0x17e2092ca830eb5) (w 0x1f42bc84610fa2 0x22fc3bf857b02b3 0x13b43eb83568337 0x10e401581530e5e)))) (q (q (q (w 0x22fc35886b30d6a 0x108430c423780fa 0x3643d683b111fa 0x147411c86b9018a) (w 0x1f94399823d0a36 0x136c35984e50d5e 0x91e45f86b509c2 0x91c35b80c30799)) (q (w 0x139426d86af046e 0x22fc3bf819b09c2 0xc0c27884968187 0x1acc0a988110382) (w 0x1a2c358819509b6 0x66e1a284e10242 0x15b435b851b0e65 0x108432042379152))) (q (q (w 0x1ae411b8337065a 0xc0c24b84b3096a 0x190211bc8bf0d62 0x16c435580fd0fd2) (w 0xa411d81ef05d2 0x1abc11b8357158a 0x65426d86b309ca 0x1384090868b0d62)) (q (w 0x66c45f834501c2 0xd140ac80e100fa 0x29941194121917e 0x1234311824f0d6e) (w 0xac11c823d0f7e 0x4840ac835d0052 0x30c45f877f00fa 0x17e407e85b08337))))) (q (q (q (q (w 0x110c19689eb1066 0x1a2c15f819b0d62 0x221c3df834501c2 0xa4015823b03de) (w 0x30c090815906ba 0x66e45f877f00fa 0x27ac35582e90bf1 0xb0418b83150d62)) (q (w 0xac014823b0336 0x484443835d05b6 0xd140ac80c301c2 0x22fc3bf807d0d4a) (w 0xae45f85fe8053 0x10c456d40298052 0xe8407940c389c2 0x56627488d88243))) (q (q (w 0x1be43848ae90dd5 0x8e20cdc44f0892 0xeb44974233830a 0x1dcc4bb802d1282) (w 0xbc06c809702ea 0xf34015800900fa 0x256a11bc3cd113a 0x22741e6423b800e)) (q (w 0x10b44958a00848f 0xbc03e82e30866 0x2fc16d83ec84d7 0x5943b98977005a) (w 0x1f4017826b0c82 0x36412388bf0056 0x4861d38120805b 0x242a016c02d0799)))) (q (q (q (w 0x81441c8b75015e 0x17c394805a84d7 0x17e03c87450632 0xc3211dc0d90475) (w 0x194c28e854109da 0x1d643a589c485b7 0x1f6421e42e3832a 0x160c0a885950ad6)) (q (w 0x65438582e303aa 0x82c413851685c7 0xbf6145875285d3 0x3c417fc17f0539) (w 0xc5e1438916860b 0x9fc11e80250451 0xe02012c29b053a 0x108457e429b873e))) (q (q (w 0xd0650589d2866b 0x16ba1c0c4dd0b55 0x5b4053439d89d2 0x13d419e43c182d6) (w 0xf1e3e5857a867b 0x72a1e4c7e7161d 0x67c0b684e702fa 0x27e431b8010879f)) (q (w 0x1d243528203079e 0x1dfa101c8bf02da 0xf2405583250fbe 0x67c101878d13a6) (w 0x19ac21584e7117e 0x92c14f4203917e 0x22fc33586230406 0x6040c2829e8407)))))) (q (q (q (q (q (w 0x19ac101816d0e56 0x139c48d4185917e 0x22fc3358185088e 0x2adc0de8a848407) (w 0x80c13682730466 0x1d8c273816d0d4a 0x22fc3358185088e 0x2c3c2738474837b)) (q (w 0x19ac0c28447037a 0x19ac22383b3117e 0x19aa0c2c8bf030a 0x6f601588bf03b6) (w 0x81c3c680d50c45 0x6f455888150efe 0x5b427381850056 0x26a015c8bf0cd6))) (q (q (w 0xc0c422409b89be 0x7dc1b9850a82db 0x17742ef857d0b2e 0x6d427784c50986) (w 0x704179803f002e 0x1264199872f038e 0xe344a440178872 0x6d628e8560807f)) (q (w 0x6f627282e10469 0x14320fbc3310a19 0x10843b0420387fe 0xa7e0ca857e8467) (w 0x7ec0f881f905c5 0x284428642e3853e 0x2704476850885e7 0xa340a2432583f6)))) (q (q (q (w 0xeac4b48a808663 0x8b429d8535070a 0x188c2178331117e 0x51411688268663) (w 0x1fca0a2c6230662 0x2c1a198c1fb16e2 0xfc28b841f0d92 0x8f4198850d071a)) (q (w 0xa1c310827f085e 0x79414e88bf0c3e 0x17cc31181451112 0x85c2c1403f8c32) (w 0x4ec1338225028b 0x1f640d681931046 0x21443188b2b094a 0x186c0a380c5019a))) (q (q (w 0x2aba112c62f0c4a 0x7ec1ad850d09c2 0x18c40ab822b03de 0x8940348143101a) (w 0xfe41b583fb0606 0x41c31188bf0c3e 0xd94314803f0c5a 0x99c4c78268844b)) (q (w 0x245c012827f019a 0x1894112863503d6 0x188c45f861f0c5e 0x9601f862d020e) (w 0x18ec084c1090a19 0x1c9413f828d0fe6 0x186401f862d020e 0x187431188bf0c3e))))) (q (q (q (q (w 0xaac4334025804a 0x290c286403f855e 0xcc628c850c844b 0xcc2199c82304c9) (w 0xdce1b584370a06 0x14321d5c8bb038d 0x25d42fc43b38ece 0xf3e28a850c8793)) (q (w 0x18521e9c7cd0a19 0x14321ecc7f100fe 0x7640e84245848a 0x1a943da812483a3) (w 0x15e40e889650bfe 0x7460cc8622824b 0x6c0e84125824a 0x26a2092c12507bf))) (q (q (w 0x9fc4d08561015e 0x1ed439b86b30efe 0x76c019804b1732 0x1ac435c86a504ae) (w 0x4942bc85ff0c82 0x259455d88d087db 0x21242f943ed87da 0xfb61f686230c32)) (q (w 0x1d3c30c82870ff9 0x49609283ed0036 0x4940ed85790491 0xfb645f85ff07be) (w 0x25921f8c11d07bd 0x76c1f843ff83be 0x15e454f440587be 0x54c3ba8146881b)))) (q (q (q (w 0x62c0e681cb00d2 0x146c48641cd8af2 0x73456384370f9a 0x1a2c068840d0d66) (w 0x101435886790d72 0xfb4092801f0c0e 0xf7c0e883f107fe 0x6c03f8434824b)) (q (w 0x5340a4822a839b 0xf7e25e855e83a3 0x216a0bdc24b02f5 0x6fc11543ed80ee) (w 0x1af20dfc9c103f6 0xe3428643f180ea 0xffe289850c871b 0x1432202c5170a19))) (q (q (w 0x140429c440d8882 0x10b63ad850c8857 0x832220c501088d 0x14b4286420d8a02) (w 0xe161c2850c888f 0xe621c4c3890a19 0xe4c28643998a02 0xe461c8850c8727)) (q (w 0x1432102c2050a19 0x82428644638a5e 0x81e103850c8413 0x111223ac8090a19) (w 0x20cc28644458a02 0x11f6456850c88ef 0x1432240c85d0a19 0x20ac286448b9152))))))))) (q (q (q (q (q (q (q (q (w 0x129e2808910893f 0x1432254c8d50a19 0x14044a144bd916a 0x13164d3850c8987) (w 0x143226ac50112a5 0x140441a44ed93ba 0x13c6280890089df 0x143227aca130a19)) (q (w 0x140450244f9923e 0x1426280893c8a07 0x1432287c501145d 0x1e84286451193c2) (w 0x14562808a728a27 0x143228bcae50a19 0x1d4c2864519960a 0x14be4aa850c8a5b))) (q (q (w 0x2c62298cb4b0a19 0x283428645358a02 0x1526598850c8a73 0x14322a5cb8b0a19) (w 0x1e54286456196ea 0x15a628085bc8acf 0x279a2cac5010cbd 0x25f428645978a02)) (q (w 0x1076280841c8b33 0x1e622cec50113b5 0x24b428645ab8a02 0x16f628088b08b5f) (w 0x14322e2cad30a19 0x1cdc286405580aa 0x94e129850c8bbb 0x14322efc501124d)))) (q (q (q (w 0x140402c45e1905a 0xe56280839480b3 0x1432302c7ef0a19 0x1e94286432f865e) (w 0x386070850c8c3b 0x9ba118c5010461 0x13dc286426f8a02 0xec628083b089ef)) (q (w 0x14321cdc5010735 0x140405444ab8956 0x5be0b7850c8153 0x1432248c4910a19) (w 0xb4c286401f803e 0xad615a850c85a7 0x143217ec2fd0a19 0x4c2864297852e))) (q (q (w 0xba6174850c8027 0x8ea0cdc5010335 0x9ac286423b8a02 0xf1e1e3850c84d7) (w 0x14320c2c5010309 0x140429b409b8136 0x496092850c8a03 0x1aac34582750d61)) (q (w 0xdee1b1837a8a1b 0x4e229bc4390929 0x1cba091c9f30246 0x40433b463788da) (w 0x16c232fc69b0d32 0x8f441d466783f6 0x19ce07780908cd7 0x203a33bc86b0cf1))))) (q (q (q (q (w 0x19dc2fd468584a2 0x1a1e0f784048cef 0x187a354c36b07fd 0x24fc0e746b58cee) (w 0x244a364c4e900fe 0x3c04946cd923a 0x3c5ae85fe8127 0x25c45584fc8dab)) (q (w 0xd436a81e9090e 0x1c2ff862306fe 0x1a12243c00b001e 0x4cc0558685801e) (w 0x24642f980650176 0x2c2128487051a 0x7ac54382c080cb 0x18fc06484048157))) (q (q (w 0x35c0578647025e 0x2c00780071416 0x121c05e8684890f 0x2ac1d784190c92) (w 0x19e005800f00ce 0x2ae0f584cd105d 0x17d405580670c31 0x3ea032c0650c82)) (q (w 0x1862033c251005e 0x19042fa81eb1106 0xa3412888908157 0x22dc05540bd8156) (w 0xf9401140bd817a 0x1f401086a7152a 0x4b402e80690efe 0x1eac41283ef012e)))) (q (q (q (w 0xd4055842100ca 0x17fc0f485ff0c46 0x19405e83e30582 0x8e05584250846) (w 0x51a032c2210c45 0x3c2f840ab837e 0x70a05ec009001a 0x98410b82850366)) (q (w 0x10ec2dd8506825b 0x9943d3818d04c3 0x161c2ea85b7025a 0x50407f815702aa) (w 0x2ac113822b0206 0x28ac283412d83f6 0x175410b821b1442 0x6340c98587172a))) (q (q (w 0x4fc2d887f31382 0x7ec09680cd018e 0x1944358640825b 0x2b42a440658bea) (w 0x2b627a82f30b8a 0xb0210bc51b0d0d 0x24a426384bd0d9a 0xbd43ae421b881a)) (q (w 0xc601880f085e7 0x28ca078c4610055 0x72c0e7819f0882 0x12d429b41cf8af2) (w 0xebe3cf85f885eb 0x1dfa1f7c1070fe5 0x207220cc5ff00f2 0x5de21981770e86)))))) (q (q (q (q (q (w 0xf32230c07906ad 0x2bc01443cd81ba 0x10641ab4487879a 0x12f600288bf0646) (w 0x17fc02e858d0269 0x22fc32080050832 0x13402b8134899b 0xe5c1d384cc80af)) (q (w 0xf3424384bd14b6 0xdac1df4397815e 0x31430382c3079b 0x183a1cbc39707a2) (w 0x121e2fd860d0202 0xeea25ec1a90a11 0x1336303836b018a 0x8400841af835e))) (q (q (w 0xd5c27ac0af055a 0x18522a4c4cd07a2 0x18dc23585050aae 0x55c30784870872) (w 0x183435a81570f0a 0x1db42fc8a1d0c22 0x31440e854908c2 0xf14219839706d6)) (q (w 0x13341c6844107a2 0x21143334487835e 0x196c2f287810872 0x7ec595822a8a93) (w 0x36c180846b0cbe 0x12f42fc8549003a 0x1ad427a835d09d2 0x10cc057836b018a)))) (q (q (q (w 0x102c18183d1078a 0xab41c183150582 0x121c19189cf1432 0xe341cb81af0882) (w 0xf1411a401d899a 0x10cc15684e507a2 0x9c0b988d8846b 0x129c15f81af072e)) (q (w 0x133421983c507a2 0x15c3204027803a 0x15c023835682e7 0xfe43244057826a) (w 0x1a52180c05703ba 0x51c35a81bf07f2 0x5642fc830101fa 0xe9c15f836b018a))) (q (q (w 0xf141e884a70746 0x6bc266801d0866 0x10e43f54159872e 0x1e2c32d85e50f02) (w 0xdac0ac832d0252 0xf4425382bf015e 0x286400e8433078a 0x6bc22084cd004e)) (q (w 0x4a40084027872e 0xafc05782ad065a 0x10cc1e283d1094e 0x4a60d784cd003a) (w 0xfda02bc11100ad 0x17d432480790ade 0xe8c013812900ae 0x10cc1b584a7074e))))) (q (q (q (q (w 0x133400e83d1078a 0x183c1718616804f 0x17f4300860b0bee 0x4a604089fe80af) (w 0x55c11482b300ad 0x4a42fc860d0c22 0x231a094c5ff0bea 0x1e42308319009a)) (q (w 0x3140de8129009b 0x5dc0d783c50866 0x13341e88027070a 0x2bc00280e3055a) (w 0x17d2094c3970d6a 0x13409485ff1196 0x2bc156800501c6 0x9c1c283d1072e))) (q (q (w 0x36c2f94027899a 0x133401380af0d8a 0x24ac0bf8094809b 0xf441ab832d0676) (w 0x1340d78027003a 0x23343c0401d899a 0x1f640a3819501fa 0x106432d85e50be2)) (q (w 0x74034802111ce 0x6bc05780c50bf2 0x1ad42668027046a 0x10cc026839d072e) (w 0xefa00ec4cd07a2 0xb542ff40218d82 0x2324198842d1196 0x13842218253110a)))) (q (q (q (w 0x741ea8353117a 0x55c1ac40278866 0x1363c585e50cb6 0x9c0268ae71501) (w 0x13a42fc83d50586 0x22f42708433110a 0xd6430740af803a 0x2bc30686b502ae)) (q (w 0xf542fc82c3004e 0x22f421984e909c2 0x2b2c3f84027803a 0x4a62198a28815f) (w 0x10cc2748081015d 0x8ac0fd85fc815f 0x56630686b502ae 0x10cc45f80270af5))) (q (q (w 0x9e45f800501ca 0xa1c39e815905d1 0x17e445f8133026a 0x14e20bbc0610632) (w 0x203427081590886 0x5dc02781110252 0xf9c398831908c2 0x17e401383cb01d2)) (q (w 0x34062801d015e 0x22fc00280e301ca 0x1845758a6a804f 0x39400680ed0e62) (w 0x9c45f800501c6 0x38c07582fe80c3 0x38c3b788bf000a 0x18603088bf000a))))))) (q (q (q (q (q (q (w 0x38c01384b914d5 0x29aa057c8bf000a 0x2bc0958aeb004e 0x14071806101ce) (w 0x12740a34027917e 0x9a057c5f900c3 0x22fc00280e3042a 0xafc18d84c2804f)) (q (w 0xd1c06983bc81c7 0xd8c1fc83fb14f2 0x4a6487895681d3 0x1a4a095c3c31479) (w 0x12ba0acc6bf01a2 0xd320bbc8bd003a 0xa8424c818b170e 0x18020bfc2a70546))) (q (q (w 0x13640bf81af83c6 0xa8c1508b3282ff 0x1aec0bf85f9037b 0x1afc06883be82ff) (w 0x5fc46b8433046b 0x18920bfc2a50542 0x4da129c6a316f2 0x1892159c957021e)) (q (w 0x94e12982d58036 0x1faa174c8af0d95 0xba2180c2a5054e 0x1aea0bfc25302fe) (w 0xb4c0ac41bd837a 0x94e180815989ae 0x21419e81af09f9 0x135c129868d033e)))) (q (q (q (w 0x2160bf8159088a 0x2140acc7dd0cd9 0x5fc36382a70542 0xa9c15087dc810b) (w 0xa8c15087d4833f 0x1b2c0bf86c7054e 0x1b1c0ac84dd010a 0x21615382a102fe)) (q (w 0x7da032c42100c9 0x13940de415982d2 0xb542bd819f0d8e 0xa8411a8acf0cda) (w 0xd9435d4169854a 0x21604286cf02d2 0x21433d88bf0d45 0x5a63f38516810b))) (q (q (w 0xfc48381170021 0x10d208bc16b0342 0x8dc030401f803e 0x127c04780c50a42) (w 0x5940be81830bf2 0x146424281690a2e 0x22fc02240618956 0x14b417e812700c2)) (q (w 0xb02022c11101fa 0xb5c12240618706 0x29f2047c39107ba 0x6c00f811d03b6) (w 0xb8443a8606824f 0x37c23841698586 0x5f62b783fa82d7 0x5240a78b7b0cc5))))) (q (q (q (q (w 0x60e125859482ff 0x18420cfc1df0d65 0x6be359863510d6 0x1f4a0dec40313c9) (w 0x35c58341f780d2 0x94e13f8264846b 0xa860e5858f0529 0x1044071838b0581)) (q (w 0x270a151c00f12ae 0x2c0078007021a 0x2860508146854b 0xa9e06a82070f21) (w 0x1f3a044c3910111 0x21400142d3810a 0xb5604285868007 0x16fa170c0850b11))) (q (q (w 0x2142e042e9810a 0xc06042857c85fb 0x12fa18cc0850b01 0x2144eb432d810a) (w 0xcf604285e88677 0xf21a3c085143d 0x2142bf403d810a 0xe0e042856a86a7)) (q (w 0x208a09dc0850275 0x2141114385810a 0xe5e04286f68447 0xb8a1e2c0850981) (w 0x21400b42e3810a 0xcce0428332802f 0x2e5214fc085053d 0x21409643cb810a)))) (q (q (q (w 0x11602285e0810b 0x4b62a28217044d 0x82a013c00b004d 0x22fc2844217917e) (w 0xf5626c847887a3 0x202a1eec4db15a9 0x20619184310102 0x100e4d780051309)) (q (w 0x23e402bc0570c21 0xe8c04085f906ae 0x21dc2fd800b0152 0x136c2188413082e) (w 0x102e201832313ca 0x11c630684390c1d 0xd5a23cc5150c29 0xe8c23c85030786))) (q (q (w 0x105c00580a90826 0x7bc3cb83230862 0x102c23885050a16 0x13941b585ff10ee) (w 0xc8c218841713ca 0x17ec06880208747 0xdac1d1838d0c0e 0xc8c21884170806)) (q (w 0x177c49886528043 0x1954328864f0256 0x255c3c784e508c2 0x1d541918005037a) (w 0x3443b80210d06 0x4ae19184310826 0x4ac23082d70151 0x84191800b0862)))))) (q (q (q (q (q (w 0x181c1b583b88257 0x118423a84170586 0xc8c21880210256 0x39412880f88043) (w 0x2c00284190806 0x4ae01080790be6 0x89205bc431016d 0x110c05488cd042e)) (q (w 0xe409582f712c6 0x17d411980b70576 0x1421884190be6 0x1e4191800b001a) (w 0xe6010804700a2 0x13942fa8997016d 0x1e419184310072 0x240c0d340398042))) (q (q (w 0xf442d3844511c6 0x2c00284190be6 0x1e403480810bf2 0xe423a802100a2) (w 0x21da002c4030646 0xf72010c005009e 0xd6201cc005009e 0x55c170846f05a2)) (q (w 0x1a7434c86570cbe 0x11842fa40478cce 0x14e41b583bf0586 0x2c056860701a2) (w 0x1ad422181130646 0x100c00281190042 0x344055863e816f 0x17e407e86b50c0e)))) (q (q (q (w 0x2dc08984030102 0x8aa095c0050232 0x1c40ab804703fa 0x2ac0a386990d36) (w 0x334023864e834f 0x4ac1db81a7018e 0x8401c86b5016e 0x17e4201803b068a)) (q (w 0x46408980fd0102 0x140278a37000a 0x2b42002c4310646 0x86002843113da) (w 0x1ae201cc0d11311 0xee30b863b10d6 0xe02023c38d0821 0x146c354404f80f6))) (q (q (w 0x99a040c733129e 0x1592020c2650082 0x67a05bc2830dda 0x103429c40c783c6) (w 0x1ee03d8712819b 0x3ee12b896301f5 0x254434805d0efd 0x17fc03d86410c46)) (q (w 0x46625a898080f7 0x2d12095c0fd1381 0x6a20cfc0110b9a 0x67e0cf84df09ce) (w 0x3143cd80d10ee1 0x69e2bc81570456 0x196c3d981190bdd 0x17e401f84e909ba))))) (q (q (q (q (w 0x15e4400877b034e 0x1b5c09786a48233 0xcc40f782730232 0x67c2f284f70f16) (w 0x442e682ad0316 0x69e43d83f08233 0x5c29b41a98af2 0x15740d4865b009a)) (q (w 0x1f6410f85d30ba2 0x5e2f285f902ae 0x1b441a584db0d79 0x13421c82f50932) (w 0x1df40d385e50cb6 0x62c10f87d9002e 0x17e40cf85e50af2 0x19f200bc0110232))) (q (q (w 0x5e00880170c26 0x13627484dd02b9 0x1340d24017802e 0xfc42fc4017802e) (w 0xd7a026c5f90fb2 0x1343ec80691492 0x1794154818b0f16 0xaac00b85f9033e)) (q (w 0x22fc1f1404d8022 0x180a026c011009a 0x4402686bd00fe 0x1af415582a906ae) (w 0x12cc29b41198022 0x9c413984010662 0xab40c58787082a 0x108408d415d8556)))) (q (q (q (w 0x1da40d5411b8f0e 0xaac2e683650da2 0x6960088119002e 0x12cc2b288310d49) (w 0x1b4430181e309f6 0x4640d2877d06ca 0x6960088017009a 0x1b4427d81e30c05)) (q (w 0xfc15b84d306ca 0x57421080bc834f 0xfc32d85cd034e 0x4400b804d034a) (w 0x5e0cf85e50232 0x1dfa0aec2c90699 0x180c368826d122e 0x126421c83650662))) (q (q (w 0xc240c582ad0b9a 0x196c08c819f0bca 0x1dec0268011007e 0x184c29c404d802e) (w 0x4402682ad0b9a 0x270445f867c8233 0x1e0408c81070efe 0x5c3bd818b009a)) (q (w 0x41c345404d8022 0x132416041198d56 0x17fc025877e833f 0x78c52341a58036) (w 0x2de42ff84330d4e 0x1f6c35b41a78036 0x6ae01980928353 0x6942ff864100c6)))))))) (q (q (q (q (q (q (w 0x17fc5c1801b16f2 0x6960d3801b16f2 0x69c0d2800b00f5 0x1ea0d2c01b16f2) (w 0xfbc310407b83c6 0x186401b827f050e 0x22fc35a85f30c5a 0x18a4311842f003e)) (q (w 0x89a00fc1a50866 0xde0fd87f30a86 0x270414081930795 0x1ad404280ab0fe6) (w 0xa0c3f941a5917e 0x22fc35a8085034a 0x188400f8024834b 0x160a012c5f3057a))) (q (q (w 0x64c2838301089e 0x69e0a581fb031a 0x9a40c681930709 0x8f444f41bd84ce) (w 0x6342c142179636 0x7ec0d283530446 0x21645f86b5010a 0x69632a82db0ca1)) (q (w 0x89605583eb028d 0x8ce06d80270021 0x9209dc13b028d 0x88c09d426790d6) (w 0x64c0c681550b06 0x1b1209dc1c3038a 0x64e004800d001e 0xc606d82510061)))) (q (q (q (w 0x9406b80270d89 0xc12013c2670bea 0x94018802704a2 0x79c44180248063) (w 0x954119890884d3 0x2ec0c983e712ce 0x99c2fa80250062 0x9406d80268327)) (q (w 0x9c17f80f8804f 0xa0410e4027804a 0x6fc2fe421d8a4e 0x264c0a18141080a) (w 0x6fe034849d09c2 0x4ec1cb823f0439 0x70c0a581c50bfa 0x74c4a28057037e))) (q (q (w 0x82c14e855d0c2a 0x157405f853b0176 0x64c01388bf0d6a 0x17d443880310172) (w 0x945bc85f904ce 0x9e012825104d2 0x99c01384590c2d 0x7a43594027804a)) (q (w 0x24403e86a706ca 0x2439880630132 0x17fc311802f0c82 0xb7c3e44031804e) (w 0x15e00480630582 0x2fc02b8a070121 0xbc01880f301f2 0x188c32085ff01b6))))) (q (q (q (q (w 0x262018c027003e 0x43c207405783d2 0x1dfa05cc01f071e 0xc400f80b91516) (w 0x29c205cc0270c82 0x1abc358847b05ba 0x74c0ba84a50eb2 0x24404c85f900d2)) (q (w 0xc43bf805d00f6 0x17fc31180350c82 0x1a9c3458a47004e 0x1b8435a407b804e) (w 0x255c20f873100f6 0x142ff862307c6 0x1904018877f0172 0x1cc454a407b804e))) (q (q (w 0x36e06b80bb12ae 0x2e420f807b001e 0x9c2ff86410c46 0x2e62f6803a80f7) (w 0x190400f838f021e 0x2fc46340f3804e 0x1740b98053063a 0x3cc35c877f0842)) (q (w 0x17fc32086230062 0x3ce03d82ab004e 0x4e602e82910271 0x14c18e8aff118d) (w 0x17fc320862300ba 0x36a0b9c2ab004e 0x1dfc05d811f083e 0x1904311803102e6)))) (q (q (q (w 0x157415580270bfe 0x190403d80f30482 0x71203dc031004e 0xcc33f40db946a) (w 0x47e05f842681e7 0x17e20b9c0270bfd 0x2d440f419380fe 0xc40798418816b)) (q (w 0x6fe01381730c82 0x28840e2c39107ad 0x3d435a823d02ae 0x7c06b80bb016a) (w 0x98c40f40b58bf2 0x74c173867701ba 0x17439380950d62 0x17e40df80b50efe))) (q (q (w 0x5cc018801f159e 0x1ec355868b0c82 0x1dfa05ac0270d5e 0xaec01a89cb0126) (w 0xc40138641016a 0x37411c40b582e6 0x40431b867702a6 0x1ccc11e851b07fe)) (q (w 0x17e4359846d0fca 0x13a426d86b10886 0x3d601386af09c2 0x1adc018801f014d) (w 0x10dc19c4101804e 0xb0c3ec845b0316 0x55c3a3898300d2 0xb9c5cf87d2837f)))))) (q (q (q (q (q (w 0x1ad40ab81bf0d62 0x1a2c00f85f90202 0xf8416080630d5e 0x19040b9867507ca) (w 0x2d401386b701ea 0x3d403f8ade81eb 0xf941f082c100c6 0x2d432081730cea)) (q (w 0x1a2c355859f004e 0x9c311807b004e 0x147439986ae816b 0x1aca07ac0270d6e) (w 0xc3425980f51166 0x3d601386b70d72 0x83c283825d0ac5 0x1adc28e86b10872))) (q (q (w 0x1abc35c80f5004e 0x1ec35580b50d4e 0x126a07ac0270d16 0x9c3598027016a) (w 0x17e426e88128203 0x83c24981950966 0x248c35884390612 0x1aac222802309aa)) (q (w 0x3d408086a70d5e 0x2d403d80270d16 0x40606b824481eb 0xc7c1a184c9148d) (w 0x5cc3b586b082e7 0x17fc02e86750e62 0x228c07c4173804e 0x5cc1ed82eb05f6)))) (q (q (q (w 0x15400f8a0f06d6 0x1a9c03d86ab0d16 0x94080877f00ba 0x3d43208031016a) (w 0x17e20b9c0270bfe 0x74c0ed8069094a 0x17407380990122 0xff41a4814681cf)) (q (w 0x6fe01386ab06d6 0xd40df80ed10f9 0x4d407e82930122 0x31406e86b501ce) (w 0x1abc3bf805d02e6 0xc400f85ff0d4e 0x1ec02a80270c82 0x2d401280f50202))) (q (q (w 0x19045738622804b 0x35c0e240b58bfe 0x7c02a80b50efe 0x9c31183e70062) (w 0x13bc1bf85de816b 0x188c1f386750c82 0x1ad2076c0b5004e 0x31406e823d1636)) (q (w 0x24c472859d0ab2 0xea415d8035094e 0x7c05a80ed04be 0xf9c2ff86410062) (w 0x1d92049c0270c46 0x2c6c11e82311126 0x167406280dd0d6a 0x2d61f38031003e))))) (q (q (q (q (w 0xe1c5078a950729 0x7c05a80d70176 0xf9c2ff86410062 0x289205ac0270c46) (w 0xe1c1eb82c10166 0x3b600f80d70176 0x3b407acae70efd 0x190401880b509de)) (q (w 0x188c1f386750bfe 0x94013868b0126 0x3d431140b580f6 0x4062ff864101eb) (w 0x7c06b808f01d9 0x1261488048811f 0x37606e80e70d69 0xbec04882930271))) (q (q (w 0x12406e83db05d6 0x23c3bf810100ba 0x7c04980b50922 0x17fc320807b0062) (w 0xf9c35786750d16 0x9601280270c46 0xd9435981e30085 0x9c39e86a709ce)) (q (w 0x1ffc09d8acc8087 0x11340db82810cb2 0x20ec18687db03a6 0x10c2fc808b012a) (w 0x15407983e70d6e 0x1ae403183370e7a 0x9c1bf82c10d16 0x2c007807b0062)))) (q (q (q (w 0x10e00f8025070e 0x223a024c3e51529 0x1a9c35580fd052e 0x1e340458b46811f) (w 0x9fc01887f30d6a 0x2c44da868b011e 0x18c09a813d01fa 0x9c02482c10086)) (q (w 0x35c005800f00f6 0x2ec00f8025070e 0x9c32080270bfe 0x5dc0138a408087) (w 0x76c2fc4049804a 0x17fc0528048811f 0x19ca024c025004e 0x190419f813d0526))) (q (q (w 0xd8c1e240938bfe 0xc24226837106ca 0x3f41fd830d07f2 0x1cf435380ef0266) (w 0xdfc35c851d133e 0x1adc320867507ca 0x36a058c02707ce 0x464421837b0032)) (q (w 0x17e4186844d0cb2 0x2c4048806900ee 0x1cf435c86a700aa 0x94049899f06fe) (w 0x19d403d86ab07ca 0x1dfc02e83e70d6e 0x17fc32080310086 0xcc0270092)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287045049480241166),(1,1787947744971800582),(2,14698537099),(9,1058466321841381490),(10,1121499123901980838),(11,986382336437338246),(12,118210117976217),(13,14966702233),(14,14161666199),(15,1827031),(16,1058466873409659014),(17,16980517085),(18,15436800186),(19,1761473),(20,963884131992879242),(21,15503646766),(22,13893034119),(24,1761415),(27,7120961158848318750742),(28,56630687948855),(29,2064508),(30,2028392004767766612899593699082246),(31,129205704024239),(32,32989308665867),(33,118209983488147),(34,842273747042017394),(35,8191345281056015335538),(36,14497276090),(37,122607291736199),(38,94018043199622),(39,1085463728604979335),(42,995415378846400626),(43,132500883079304),(44,70730351788230511577882739),(47,8781650092016234799243),(48,8080642294216836841666),(50,16980353243),(51,7969862718693181628551),(55,3800385095994014294027),(57,4575242923781300518946),(61,14698602682),(64,68308773433764872922521679),(66,477879615471085262410216652806),(67,7932928700348475007112),(68,64986330538815023928729714),(71,11879456814),(77,71032915262005098922950770),(78,3948067134974747598862),(80,8855364958479628582934),(81,864787895008985224),(82,16175128721),(83,1035949972367917177),(84,67103463626397585247453299),(85,4243016879570935824406),(86,8338914727845095194738),(87,927837190413828118),(91,68723436527642),(92,8191340772507042136188),(94,1597596),(96,14966857881),(97,129207314800775),(99,97318524297328),(100,63228026216507),(101,391845606865551379),(102,71032915243979706371031154),(109,5350186360093546954766),(112,999901933895303246),(113,71032583247640519962632307),(116,30226503189643746487844890),(120,15503974583),(122,7637816823965671366790),(123,1035941176207401042),(125,9187397389694237048968),(132,563012631691493435),(133,2176945510119796596750),(139,71032730817071915745009831),(140,119859653853211),(141,1139532766213857466),(142,1433744),(143,66498779098929819039178891),(144,959382729375531144),(145,66498963705999737037619338),(146,1135044011000324210),(147,122610177482866),(148,71032915293537445892079773),(149,698121168120897578),(150,7748177509188844838934),(151,16980123835),(156,623988277804297943310924914827),(162,14315123794700279316514),(168,1819509228529090594),(172,1058472919313735794),(173,1324114368627269638),(174,463918595677175822),(180,127007486173239),(181,8523382168583600005267),(182,61357228578518425515024411),(183,76471716269595242729095282),(184,1040455772629557383),(189,8892335052909817749657),(190,932353984047046682),(191,126449676312611),(193,837770147750158451),(194,127005874872366),(195,1085489569879670859),(201,113809185431598),(203,98409981984790),(204,16711688344),(205,119861129666661),(207,8892398125846535667906),(208,1058470171944280203),(210,1135043461646614643),(211,2332719758501327248664724536180742),(212,1116998269093699644),(213,7933018772341022417041),(215,1966192),(218,4612231017211802509372),(222,30225359365397192252801030),(228,36574249303445074409611343),(230,8228229759251239805071),(231,4685788804386189397745348325458035),(232,3691274262),(238,119859250954267),(246,481918149437284378),(251,644073574545874982),(255,11289920813158069854226),(256,11289920815357093109778),(257,9335174026812032729202),(258,102816619585650),(259,100617327632498),(260,102816350888050),(262,100067571810419),(263,4243233078744281899050),(266,16174817433),(267,7121231405612555231254),(269,626470506440742852513202978930),(272,16980123800),(273,1751932692922064902),(274,62266542416893019322269718),(278,16711688337),(279,39216931939441972540356498213867454600),(282,67103537417881881115041939),(283,117661637206151),(285,6863013050369298194547),(290,8486470661086043594866),(291,16711606407),(292,8781704123665415012527),(297,103907808657450),(300,9298280541962477576307),(304,8194969976183617383572034726232103),(309,8338910223695779127410),(311,8634112159971267207218),(314,481935191867539503),(327,7181451341),(329,981886983751221391),(331,1058472916428152946),(333,12470525977662262501394),(335,309517352276634317415055220770),(336,589317796159831965587602890802),(337,4766915968432169989640401739473011),(338,1139513522344140947),(339,1121496922798055538),(344,12027736546106740891654),(345,66196068195332123476000915),(346,1139527816330846322),(358,8228180207562656735319),(361,32342455257719094366060550),(362,1823976541990764550),(368,1841990940500246534),(369,309519165923802806174831992866),(371,3948067134974747607087),(372,1824012830304206920),(374,8671005664617938149581),(377,56631426211913),(378,4612203994514123972650),(382,1837523629186318408),(387,63228026216474),(392,12175256455500821782538),(393,262466865186225991416331452422),(395,1085473625619013777),(396,1769933346462318598),(402,549711876442984031727257051178),(404,129207314800838),(405,70730351788228314701971594),(406,37783396502006285545832482),(407,16376160370),(408,124258908258418),(409,247606143921333797286752370694),(410,9335052420824390131869),(413,1842004685469474822),(414,37481165033586879890030664),(415,990897483755503756),(416,581890458266250536892253683846),(419,255045873156951779398740230154),(428,517972787932479526),(439,76473450493254742402875598),(441,97863179329587),(446,67404772608979124358602918),(447,1139532215182966941),(449,1823983689890152463),(450,30225322453892447099502598),(452,120410819158130),(454,120410953375858),(457,120410684416114),(460,963886882650996851),(461,8707921661414691922035),(462,999912930018713745),(466,990897483688345739),(469,8486322008206566834190),(471,14899863598),(472,9335038907277064642675),(473,1139547609016713330),(474,73752592536779443454320793),(480,999899734335611001),(483,76171477220684131839893618),(484,16711688238),(486,116004315774998),(487,134155586650226),(489,1099002566376079474),(490,75264524642109967228846280),(492,1117006518786801784),(495,68727262289997),(497,13087801490),(502,61057211016662830317445259),(506,130300517490803),(514,134154512908402),(515,106115422879901),(518,129208120270962),(524,932350685781024902),(526,9335169526510470668403),(532,8560329705973861630129),(533,138554908508275),(534,7158178972145177116786),(541,194620672491619),(542,194621209362531),(543,194621209395299),(544,15705333875),(545,15705358563),(546,15436898419),(547,139104933027954),(553,67103463585864089290883211),(558,914299451417124906),(559,12953518232),(561,136905641074802),(569,13282200732404980432968),(570,986406529451376754),(571,8338928240844812271730),(574,9298276030116244635762),(576,8670811988389457387634),(581,1139547610761887858),(583,9335137998015013798062),(584,139104932790386),(589,13825998961),(590,113259361722383),(591,842273746773524594),(592,130305953980587),(593,136905372786864),(594,463901001410535438),(596,124259109585010),(598,1085494516071473297),(604,106115489800337),(610,8191340768108660023410),(630,124259378307186),(632,623994324019996184869802205299),(635,6899906522572792053874),(636,76171182131349938308202610),(639,16175128751),(640,9335169525961721348211),(646,8634058116780435849263),(647,134705007009907),(648,581901641937062285611019812978),(649,1139547610090455154),(655,1135026965348057115),(656,1022435325195247754),(660,13724936103721805086804),(661,112434676557185976996626482),(663,842274297670320242),(664,138555109695602),(665,9335174032308114620610),(666,1135044010798751859),(667,517973337956999210),(677,1139547609687883890),(678,544759209075239204665674637457),(679,131956832059494),(680,16712106200),(681,69521278336062066107539478),(685,1121530462131003576),(688,8338910223695174844530),(691,1058472919582457970),(692,623996742056138889702935494706),(698,76473708738656327737770163),(706,282280554242613596177798807570),(709,517972787932512298),(712,4132521061064267628578),(713,1805998429646979106),(715,8634112159971199729702),(716,1017933924591100018),(721,13060808272824979218470),(722,12282290222),(724,1382660064674152482),(725,581898014790542441863391010931),(727,842273747377414258),(728,481917599077490714),(730,122105677195626758332080162),(732,136355885244595),(734,67103463626397587461988467),(740,9335124487216131956941),(741,1121530461929537689),(742,124804368777350),(750,58639839069350577887559794),(753,3984978655114472939567),(758,9335052420824927043738),(760,85771705991302),(764,1425454),(770,76473745587107379573063794),(771,1753174),(782,1139547610493419634),(801,1116972981198831736),(819,4243233054552609906714),(821,101713215168627),(823,1139531114798792861),(824,132503433502859),(826,1597632),(832,132506654990481),(836,103912238358635),(843,9150621010532909899910),(858,1490998),(868,1085481321462358161),(873,517963990765748250),(876,3800470679781707800623),(884,136905372590225),(887,8670811983992216232071),(890,76473229078270016700874946),(907,1581212),(908,1117019166324744326),(910,517946396431925270),(912,136353267253361),(920,977399330331181209),(921,66528239034471),(922,1035947773545725979),(924,100617260687510),(933,463901001410535466),(934,6899775906637048275042),(936,828762948495417479),(940,481917598943272974),(943,132506655146167),(953,100615582810247),(954,2176963522319282823190),(955,16174817464),(956,707150362641645626),(959,105562915291270),(960,837749804301860922),(961,1139531116141191322),(967,1139532216458084546),(979,481918149437308975),(980,1035945575462789254),(981,132506654941360),(984,544997684231585830),(986,8781492448984833335435),(989,842274297670213779),(992,792727552393306248),(994,1071974922706862215),(995,8486484158686758821927),(1000,1071957328373358734),(1001,481917598876090382),(1004,463901001343385614),(1005,68727597850684),(1008,103366643605651),(1010,66528037625912),(1012,8191340768109532520602),(1017,517946946456313882),(1018,981902379396784150),(1019,109409125228631),(1022,1053945679448522926),(1023,113262582947855),(1027,68727060914236),(1035,16175055055),(1037,1053968769527734371),(1039,12282380438),(1044,1581244),(1051,999919527894032538),(1053,68727597850680),(1054,7181254691),(1055,70730351792736862400528588),(1056,517972787127312463),(1057,43433863626774),(1059,563012083009732682),(1061,2028466291749516060052333485178886),(1064,1040449725517127830),(1066,986394433817034909),(1068,1071970524055822351),(1071,1058466323049865370),(1072,12953518225),(1073,707144865620779144),(1075,1058470170803527855),(1077,12953264273),(1078,986394433816969373),(1079,12282175623),(1081,106114684428430),(1082,5839044663),(1083,129207314800782),(1085,15772401871),(1093,12953452601),(1098,7158178974346951868550),(1101,15772475614),(1103,12953518255),(1104,47832514355250),(1105,101714557501576),(1107,130857387704518),(1111,16175161566),(1116,869297544366366874),(1119,1581239),(1120,8486430120994962530346),(1126,869297543829495962),(1127,8633918497494601515146),(1131,16175128798),(1132,71939720343215909902057670),(1133,15503966415),(1134,9298244511517399384267),(1136,589329282357264529294383136910),(1137,8670987648569691291822),(1144,4427668968992600850466),(1146,106115489988665),(1149,1058442681200550027),(1150,9335151511563212128460),(1151,626472924366164548418442690754),(1158,68727262290027),(1162,1085494518957662409),(1170,8191340768109532520587),(1172,1085496717980950733),(1176,563016481593237611),(1177,1499292),(1178,1071983720075436198),(1179,1139516821147566234),(1189,2250768515762013560846),(1190,132502963200105),(1191,56630687973455),(1192,1135039612953878729),(1195,995415927595483293),(1196,76171182144862937690120394),(1199,1121523315976560841),(1200,105565666893958),(1201,1121515617918664857),(1205,1139540462862344349),(1206,126456790638694),(1207,15436472422),(1209,128100017422374),(1210,16711688367),(1211,972878135094853777),(1213,517970588104056911),(1215,1067475172176052429),(1220,56630687948822),(1222,139104932790485),(1226,1058470172145868939),(1227,8781690632659353026761),(1229,16107626608),(1230,1071978770998018063),(1232,6789108968389319221384),(1233,8191286724913870004366),(1234,1080983769819512859),(1237,1117020815256895700),(1244,15503941839),(1246,63228026216470),(1247,9335052420824926757018),(1252,15637946552),(1255,116009685147786),(1258,129205167054990),(1263,8633859946850014077069),(1270,8670969634721743102099),(1277,8523350638987960705218),(1278,76473081472792229632860314),(1284,127008761307334),(1290,770195260269748360),(1291,71939757254709658328088714),(1293,109408319979558),(1294,127008761372879),(1302,72846451619420630209118346),(1304,5839142967),(1309,75264524574548275565707448),(1312,16107815104),(1314,923334691171475592),(1315,16107700303),(1318,8191340768108727459987),(1324,14160683030),(1326,132503433502890),(1327,5111707026056210783484770608193652),(1328,131956026753114),(1329,132506722099376),(1331,224308023312483),(1333,16107815056),(1334,968374537145409671),(1340,2028466291749516073564784185065478),(1341,1139544862251368636),(1350,8670969634721742692491),(1351,8781704123664945242278),(1352,1071985366658392239),(1353,544997684567400496),(1355,1139531114798727325),(1360,58829979639834),(1361,8191345281055680061597),(1363,486447590205251631),(1370,15772401839),(1372,15503966383),(1373,1121502422637977753),(1375,16175055023),(1376,224308023345251),(1377,1035945575865385031),(1379,563012083009732650),(1380,9298023766407657570346),(1391,84122371473548),(1405,986403781008244890),(1413,999919527893614667),(1421,517946396499173398),(1422,100617059246230),(1423,8486430115490425069607),(1426,117659959230487),(1428,71939720181063231424544906),(1431,130305751867434),(1434,463918595677175855),(1435,47832514355238),(1444,106115489980561),(1448,15973802179),(1453,837770698042949747),(1455,123617129618052973334986786),(1457,1040453573605990535),(1468,12953444505),(1476,131955221282874),(1478,136905574113433),(1480,9187437916593593720982),(1481,2029367053930761338907),(1483,1085495067438227601),(1485,4243192539750297198647),(1488,1085496715900305582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577228 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19041bf87db0d71 0x178c35840938cea 0xd0c09c84b30996 0x190402e868b0126) (w 0x74c3ac40938bfe 0x1542b3854d0d62 0xa4c35385f90126 0x1064029805100ee)) (q (w 0x1aac345802500d2 0xf841f282c100f6 0x1dfc1f386b70cea 0x17fc32080310086) (w 0x6413f80270092 0x17fc3bf805d15be 0xc401380430c82 0x218a00cc0270c46))) (q (q (w 0x255c3bf803500a6 0x11c23a8837046a 0xc400f8115071a 0x19d42ff86410c46) (w 0x222012c019004e 0x1dfc216810d0176 0x190431180190062 0x36a021c0270cea)) (q (w 0x17e403486af02ae 0x1741f6805b0ace 0x242023c5ff0c82 0x188c019804700a6) (w 0x1ad40d185ff00ba 0x190402181110902 0x1aba023c019004e 0xb04252822f05ba)))) (q (q (q (w 0xd0c0e981810e62 0x11435a86750132 0x2fc03483ed0bf2 0x106402a8033074a) (w 0x94005803100b6 0x1904021805d0222 0x9c2ff86230032 0xcfc1458047099e)) (q (w 0xc402d841900aa 0x17408880250016 0x190400c85ff0086 0x188c0198057004e) (w 0x17fc320804300ba 0x14456f4025804e 0x190402185ff00ba 0x2b7a023c0270c46))) (q (q (w 0x174023802500a6 0x17fc32086230086 0x9e400c4025804e 0x11e0f48a448087) (w 0x6d435883f50735 0x1adc02386b30093 0x9433a83e70e62 0x9fc2ff86230066)) (q (w 0x190400c828b0d72 0x154435b4051804e 0x11c35980250092 0x19042ff86230066) (w 0x1ae415f842b004e 0xe92023c027004a 0x188c287842b017e 0x6a2024c6410516))))) (q (q (q (q (w 0x188c019867501f6 0x1f6c01240538bfe 0x1adc12b855a80ab 0x14c05f82c100aa) (w 0x1ae402880470092 0x19d4021827f0516 0x188c3208111004a 0xcc50a8019004e)) (q (w 0x6601385ff0c46 0x1dfc01988a3010d 0x190431180310032 0x1dfa00cc0270bfe) (w 0x6402e80630356 0x9c31186410bfe 0x132c24540198062 0x5440d98564804b))) (q (q (w 0xd9c19682e909e6 0x8fc2a083690a4a 0x21ac35840278a8e 0x1aaa018c60f0c66) (w 0xdca021c119060e 0x55c36c822b03de 0x126206836e808f 0xbca028ca590259)) (q (w 0x14e53c82e11582 0x17cc31d866b10c1 0x15631186390442 0x18e4028823d08bd) (w 0x2c9402a861f0c56 0x14600f8623117e 0x156433835113a9 0x14202bc9bd0aa5)))) (q (q (q (w 0x51a028c6230332 0x166c18c806d0206 0x16e0fd822b02b6 0x58c0e78365018d) (w 0xb2c1bc805b0d16 0x19e406888751462 0x6c0dc865901e2 0x181c2ff845100a2)) (q (w 0x19e2036c01f0d4e 0x7c3038a3101e2 0x1b421886ab06ea 0x29aa036c01f0c0e) (w 0x5c258407b89fe 0x142043c00f0556 0x15e411d808702f6 0x1c72043c1a100a2))) (q (q (w 0x1bbc1a0408981a2 0x219c08b8b1d0812 0x21c0d08051007e 0xaac02684b0807f) (w 0x60c0284087801e 0xfc523405580aa 0x6c21a85ff0d4e 0x7c036844500a2)) (q (w 0x1114028801b00aa 0x92c1be403f80da 0xb241ac815303b6 0x1abc2ff86750d4e) (w 0x181c03680510036 0xfe01f86b1003e 0x10c42ff81cd0fa1 0x14400d8579007e)))))) (q (q (q (q (q (w 0x21d435a403f803e 0x181c35382c9007e 0x15603686af003e 0x1b61ba8a310d69) (w 0xb3402a40938d56 0xfe00f803f0c0e 0x6c01f8b7900a1 0x304028403f80a2)) (q (w 0x297406a804c80ab 0x14458e886f0ce2 0x2662368026809b 0x2c635986590d5a) (w 0x2d6028803f024d 0x76c025809b151d 0xfc00f857902c6 0x2d421880510036))) (q (q (w 0x10c4028801b00f6 0x5c0e5407b816a 0x6c2bc81db11f6 0x35453580b500a2) (w 0x2c74437804d02be 0x2d421880510036 0x1a9c01c86ae809b 0x181c21880398d6a)) (q (w 0x2d4026807b003e 0x15e40f18248809b 0x14400d80810d66 0x17fc01f84430c0e) (w 0x13435786a70d6e 0x1ec00f80b50862 0x10c400f86070072 0x1f4200fc07b016a)))) (q (q (q (w 0x1d44008857900ee 0x6c01f824f0b32 0xf4a01cc0b500a2 0x49401f8077888e) (w 0x7c2ff86750072 0xfc03d804d0886 0x9fc28d8562803f 0x17741c984050076)) (q (w 0x1ed43bf842d02de 0x17fc2bc81db0096 0xfc05a86410cea 0x154028801b003e) (w 0x10fc17085d68037 0xe6082884a803f 0x12201dc2e30df9 0x6c46b403f89b2))) (q (q (w 0x12e00d8ab48093 0x1362fc801b157d 0xd52028c01b1135 0xe0c2d640558fee) (w 0x21ea040c1ff00f7 0x54c0fb409b8036 0x2d600d846906ba 0x51a05fc1e30d91)) (q (w 0x236a060c169133a 0x15430340c78036 0xc0c00d84e50032 0x6430381190da6) (w 0x124359849b0d56 0x35e00d8ab880ab 0x30206dc0491481 0x20206ec01b09ca))))) (q (q (q (q (w 0x50c10983bb06ee 0xac00085b103da 0x643038451043e 0x1ad406880c08003) (w 0x139435586590002 0x6c00c86070d62 0x46434580db00a2 0x6c2bd400180aa)) (q (w 0x20602585f880ab 0x11dc1c482970199 0x265a060c01b081a 0xbc09040e78036) (w 0x1074030883e81db 0x110448a801b0236 0x3be220875e80c3 0x181c078c36b1461))) (q (q (w 0x6c20e8061107e 0xa7c07e80b880c3 0xde4165805b0cce 0x344518887506d6) (w 0x6c00c860703f6 0x1ad40778a4080b7 0x1a2c35886a700b6 0x422886590d5a)) (q (w 0x5ac008405b80a2 0x298a05cc171000a 0xb044fe847b0852 0x6c08789bf0716) (w 0x9fc0f640ef883a 0xef4159813f01e7 0x61405a82c305b2 0x6430384e50882)))) (q (q (q (w 0x2fc14f85f8816b 0x1ad407781fb0d72 0x2d8c3bf80bb016a 0x110431186410bfe) (w 0x1a94000805b000a 0x1ac434586ad0cb2 0x2d2077c01b00a2 0xa431186410176)) (q (w 0x110450e86a5000a 0x108447e40b58d62 0x150435c851b0762 0x54c232846b004e) (w 0x19e40b480890c82 0x1acc50e8607016a 0x1ab434586b701de 0x110402d84e50cb2))) (q (q (w 0x214202dc0510002 0x141c680b90a42 0x2e606b85f8816b 0x3be00d811b0a61) (w 0xc0c57d810f0c81 0xe4c2cc84370932 0x36c00280b50052 0x16c077802b032a)) (q (w 0x144358868b0002 0x65421b84988053 0xd542fc8303114e 0x6c27286b1017e) (w 0x17b407e80dc8057 0x28c41b580d10002 0x36c33c80190c0e 0x157a000c01b0052))))))) (q (q (q (q (q (q (w 0x2d625a80270a7e 0xac35980010d72 0x5a4518836b025a 0x1a2c356865900b6) (w 0x17fc06d80510d62 0x6430380d10d6e 0x2382000c0290cf2 0xa600d84e500fe)) (q (w 0xe72015c36b02d9 0x12ec24a405b8036 0x6c45740bf8322 0x3f4209811881b7) (w 0x10844df802b0036 0x1a2c07e81190c82 0x6c1ae402b8036 0x3be00d881681bb))) (q (q (w 0x2622009c01310ed 0x64303815d0286 0xc2c067805281f7 0xddc0bf8aa11312) (w 0x1dfa029c0190c0e 0x14c07d40cf81da 0x64303897b129e 0x6c016869680a7)) (q (w 0x3ee161817c81db 0x3440a3887500d2 0x14c35380ed0cf2 0x1abc35686ab0232) (w 0x14e00c86070002 0x25dc1d689ab0311 0x1dcc0f4824b02ca 0x1ad434b8a41005e)))) (q (q (q (w 0x1abc4c48875018a 0x1a9c30385ff0c46 0x31600d80191586 0x16c2fc41018002) (w 0x1a2c0448157020b 0x6430385ff0d5e 0xb0c00080ed0cf2 0x17e4034809c821b)) (q (w 0xca402d835d0d62 0xcf202dc01b09b6 0x11b4399839f06ce 0x43402d86b30162) (w 0x21d416182c71462 0x1adc2ff86af0d16 0x19e402980190c0e 0x6000810101da))) (q (q (w 0x104a029c0df0489 0x44c229405b92b2 0x25fc2b6409d8036 0x142c28d836b11fa) (w 0x2b1c33440b18a0e 0x37e0a5814f0cca 0x299a076c4630b95 0x65441e849905c2)) (q (w 0x27615d809c8203 0x1a52086c7590061 0x69c0954113937a 0xdac1bc821910be) (w 0x224285850702aa 0x45e06881fb044e 0x46e35a81690651 0x1192090c07d0b55))))) (q (q (q (q (w 0x8f404481531392 0x6430380d11636 0x212092c8bf0d6a 0x49421b85070432) (w 0x22458d814902aa 0x181c0cd80d103f6 0x21645f86b50032 0x1394220816908d1)) (q (w 0x64303808902a6 0x45a092c8bf0d6a 0x181c09288e3086e 0x17e445f86b50032) (w 0x22fc0b486b4822f 0x4843bc41259412 0x110419080e70fd2 0x45c31f85fd024a))) (q (q (w 0x45e00d83f309ca 0x17e427281690109 0x44c45f86b5022e 0x181c45f86b501a2) (w 0x85a042c1170032 0x181c45f86b501a2 0x48604281178032 0x17f40ef807f1651)) (q (w 0x139445f81210236 0x44a03fc005010a 0x22fc35a80d1042e 0x1fc04280190c0e) (w 0x1d6421d81a680ff 0x94c14a40858386 0x141a08dc1d30376 0x1d64042843b0432)))) (q (q (q (w 0x55419d85d70236 0x3fc11e81d10112 0x7ec11282270282 0x22fc35a80d108a2) (w 0x2e2403f80190c0e 0x45c5c4408580fe 0x1fe04285f900fe 0x63416a85d704c1)) (q (w 0x10413280ff0676 0x5240fd87f30f4e 0x5044a5404182aa 0x10608d80410156) (w 0x8f4044889f0bf2 0x6430380d1044e 0x114445f86b503f6 0x1a84445883a810b))) (q (q (w 0x11041ea869f00c2 0x1a3c0f587ab12ae 0x1ad400c85fd0d02 0x1fc042863f117e) (w 0xe841d3806680c3 0xa8c20882c10f02 0x3f40308a8d01c6 0x255c34086911086)) (q (w 0x2de42fc868f01a2 0x17f40f587ab0c42 0x181c042863f00fe 0x6c45f86b50032) (w 0x22fc35a80d10226 0x18600c80850c0e 0x344113823d0081 0x64303808903f6)))))) (q (q (q (q (q (w 0x2282020c8bf0d6a 0xe141998223028a 0x1f4c32581d502aa 0x50408181d10386) (w 0x65400c860701a2 0x74437c803a80cf 0x34408389a50a3e 0x228201dc0190c0e)) (q (w 0x55414a8385047a 0x1be414681d303aa 0x269401d810d0fa6 0x181c0a081070206) (w 0xc445f86b50032 0x1fe08386088077 0x40418180f1082d 0x40c07f87d302aa))) (q (q (w 0x181c01880fd0282 0x1b9a042c01b0032 0x210c06f86dd05c6 0xc406880850142) (w 0x1942042c0190c0e 0xc0c209842100ce 0x3fc3e981550202 0x6c07e81410206)) (q (w 0x9fc25c862880cf 0x2ae057884303da 0x344228808500ce 0xc42fc80c700c2) (w 0x22fc35a80190c0e 0xee01d81dc810b 0x34401880850156 0x6430388bf0d6a)))) (q (q (q (w 0x16a042c5f9018e 0x42c115405b8036 0xc6c160893502a6 0x34407e814100b6) (w 0x16e00c860709be 0x8f419889cf01f1 0x54c115822903de 0x14441608935006a)) (q (w 0x103426f83270636 0x13e404e8a168157 0x127432286290156 0x34402d81471086) (w 0x181c20684df0bf2 0xb0c453405b8032 0x7bc198836b077e 0xb0449a81530456))) (q (q (w 0x1ad4068805b0b92 0x2d4420680190c0e 0x21406380c109be 0x298202dc8bf00c2) (w 0x2c066409d820e 0xfe4181836b142e 0x1b6c20684df07f6 0x1ad4068809d1086)) (q (w 0x31c00c8607117e 0x16c03080850bf2 0x8f40a982a08017 0x2a02dc2270456) (w 0x17f2005c04901ae 0x2c030c62110d6 0x216210896a8017 0x1ad402081570111))))) (q (q (q (q (w 0x10645f80190c0e 0x27638282e30e21 0x10840428b2f0825 0x27438640858036) (w 0x6543ec81d1013b 0x74c47a82288157 0x274057c2e702ae 0x16c40f6814d04fe)) (q (w 0x22fc35a80ab0282 0x5043ec8066813b 0xac41884067832a 0x171c2e18101077a) (w 0x9fc0018319015e 0x1c4035814d03f2 0x210c0a385b103da 0x1ad4068809d00ce))) (q (q (w 0x22fc1f980ad0c0e 0x104018800b0886 0x12dc14240038bf2 0x16dc386843d154e) (w 0x15741c180af0baa 0x5340f881f904fe 0x16c40f6809d028e 0x181c35a803b01a2)) (q (w 0x17e402080030032 0xe018800b117e 0x18d201bc0d1006d 0x18e201dc89f04a2) (w 0xec11e87e516f2 0xc4b6889f12ea 0xee02580038016 0x16a00fc14f003d)))) (q (q (q (w 0x138c45f86b503b2 0x7ec00c860701a2 0x17e2033c8bf0d6a 0x19e033809d8082) (w 0x1f62055c00b0a9d 0x1732056c1570eea 0x21dc42f807d0726 0x183405588e3000a)) (q (w 0x34407e8141015a 0xc03386b50c0e 0x22fc00c803b0bf2 0x11b4121407d8016) (w 0xe0c00f85b308ae 0x8ac11480cb03e2 0x28436f865d163e 0x1ac0388843117e))) (q (q (w 0x21dc050c0d1028e 0x17e403e814700d2 0xc24680670076 0x6430380d10016) (w 0x2b201dc8bf0d6a 0x6430380d10282 0x16c0ef807e80cf 0x1042fc84e3006e)) (q (w 0x181c068800303f6 0x22fc00c803b0d6a 0x1065bc85f8806f 0x41c39a80ad0c5a) (w 0x1ad430380d10282 0x2c45f80190076 0x1bec07d887480fb 0x181c068814700d2)))))))) (q (q (q (q (q (q (q (w 0x1fe45f86b50032 0xe1401ec1b30079 0x7c22b844b037a 0x8ac065814d03e2) (w 0x1c4035807f02ae 0x51c02585f90142 0xc246803700fa 0x6430380d10016)) (q (w 0xe01d88bf0d6a 0x193414f80850e21 0x5243e381570e0a 0x7ec07e81071726) (w 0x2c0ca88bf0cce 0x78402d40378bf2 0x34400184dd0077 0x22fc35a80190c0e))) (q (q (w 0x1ad40fd8031006e 0x34401d4037917e 0x22fc35a80190c0e 0x22fc35a81fb013a) (w 0xde001803709ae 0xee26e8a91113d 0x175c0eb843d017d 0x88c19d87110b42)) (q (w 0x193439a8155010a 0x19c0e881c30fa6 0x181c06880fd0282 0x22fc00c81950d6a) (w 0x61c36f404b8016 0x1c403580af0202 0x210c0fc827f00d2 0x12c2d881ed028e)))) (q (q (q (w 0x13ac018803b0bf2 0x181c068800b0006 0xdc45f86b50032 0x2624314403b8036) (w 0x47412886c90097 0x3440f0889f12de 0x22fc35a80190c0e 0x13ec241819e80b7)) (q (w 0x135c12a80ed09fa 0xa6c239407d83d6 0x88c19d85d90b9e 0x3fc08382cb058a) (w 0x1fc42f86de80ff 0x1c3c43a83bb06d6 0x18c439a860d00fa 0x34427581d100ce))) (q (q (w 0x22fc35a80190c0e 0x2c02d8ba10bf2 0x3f400180370076 0xa5413f81bc80fb) (w 0x2c7c0f58229047a 0x1fe45f849d0dba 0x25c17c802f0f51 0x18340f58b9706ba)) (q (w 0x21600d80190c62 0x112c0a8803d0379 0x5340f884570706 0x55c065822b003e) (w 0x1c4035807f010a 0x3440a3806900ea 0x22fc35a80190c0e 0x135c02d85f900fa))))) (q (q (q (q (w 0x2c01b803b091a 0x7cc16940038006 0xc030400b83fa 0x8040d685a88007) (w 0x50404f87d9094a 0x240068086806f 0xf600d83ae8077 0x7c0698047077d)) (q (w 0xb2436c806f0196 0x2c200fc48d02ae 0x2c2c24c40478036 0x16e00d850b06d6) (w 0x104a030c01b06a9 0x6c20b406f8036 0x1fe00d835a80fb 0xbb2042c01b1329))) (q (q (w 0x6c26240878036 0x27600d88d8812f 0xcaa04fc01b1545 0x6c52640a18036) (w 0x2b600d8b628157 0x29a057c01b0fd1 0x6c4d140a78036 0x30600d87188163)) (q (w 0x16f2065c01b137d 0x6c02c40cd8036 0x34e00d80e080b3 0x2382054c01b0151) (w 0x6c02f40d78036 0x37e00d83c680bf 0xf02070c01b0649 0x6c4f640e38036)))) (q (q (q (w 0x3ee00d833481f3 0x18d200dc01b1249 0x11b431a40ff8f62 0x20e04185f88203) (w 0x17e2081c1610bf1 0x6e4045410b833a 0x44e27485f88117 0x285a08bc1b91459)) (q (w 0x29b42fc411b8372 0x4860dc88e2823b 0x17e2058c0b10bf1 0x6e4247412594ba) (w 0x4ae5a485f8824f 0x277a099c1b9119d 0x6e402c41398372 0x4ee0dc87fc80b3))) (q (q (w 0x17e206fc0df0bf1 0xf642fc413d8b5e 0x38e07185f8827f 0x17e2027c04f0bf1) (w 0x6430340298052 0xee157803a8283 0x1b9432e80990dcd 0x18e20a1c6dd0dc6)) (q (w 0x5040a182c901fe 0x11fc299855481ff 0x600180008287 0x3720a2c0031481) (w 0x1094012414b8586 0xfda012c49112c6 0x53e00186ab06ea 0x56e22784490a0d)))))) (q (q (q (q (q (w 0x21408d8303029d 0x1114090814109c2 0x258c311411b8102 0x55c22b414f8c3a) (w 0x10dc0a7846b0d5e 0xec08d8203010e 0x410f800309c2 0xee0a280190102)) (q (w 0xc8406189590041 0x50406486aa8043 0x21c2788a40810f 0xec001868b0032) (w 0x286c1944087888a 0x23c2061c121086e 0x42459b80b70502 0x50432c86ad00ce))) (q (q (w 0x1a9c06186ab02ae 0x1a2c35c8157003e 0xec29e80030d5e 0x2040008141010e) (w 0x258c0768a3a803f 0x7e06d801e8077 0x7a033c0030d15 0x4a407c401f80a2)) (q (w 0x2de19080a8810f 0x30e4b181430ab1 0x23c2021c0030085 0x50404488a10292) (w 0x2fc29181fb02b6 0x7ec21c85070a3a 0x1ae403280468113 0x7ec5cd86ab0112)))) (q (q (q (w 0x1ac435780670872 0x11e00f80030282 0x1961d8878f11fd 0x382023c0b9008d) (w 0x190421085710a36 0x1e9c28686b904fe 0x1ac40fd82e3032a 0x1a2c32c86ad0d66)) (q (w 0x11e00f80470006 0x4dc1d380bb0731 0x1da044c4210196 0x2e3205fc047043e) (w 0x31c22140c9888e 0x290400f8001017e 0x4142ff40bf8006 0x21d41618ac30006))) (q (q (w 0x38600180190282 0x106c1f483890769 0xa601480f988c6 0xfec18181690161) (w 0x64c01486ab0232 0x19043528001008e 0xc2ff862301c2 0xb8a014c0031482)) (q (w 0x1acc03386ad0cb2 0x2fc35c801f0d62 0x35a014c0290006 0x992023c4e501f2) (w 0x164c0c88537036e 0x206c10c852b0bce 0x1964358826f0d5e 0x22840a040b182b6))))) (q (q (q (q (w 0x7ec058806703f6 0x14f42ae800300ce 0x110c03b801f0002 0x124000801f043e) (w 0x25cc46e40678052 0x136c06e807f0586 0x1a40ab821f1182 0x3840ca86af0fb2)) (q (w 0x19c01480030d16 0xa200fc01f0062 0x17aa00fc01f0092 0x7c35a402985c2) (w 0x1de12780c280cf 0x542058c4ed1319 0x2fe1a387d30706 0x4410383930765))) (q (q (w 0x111c1978247000a 0x37402f89fa8187 0x1ca06bc00d09ca 0xac2d881ed03ea) (w 0x10e42ae80030cb2 0x65429b84b7089a 0x54c5ad402b807a 0x1ac401586ae80e7)) (q (w 0xc359809b0d16 0x41c07981228057 0xdfc03186ab00be 0x13944af807700ca) (w 0x6401e80010056 0x19d431180671266 0xc358868b0bfe 0x1aca015c09b0882)))) (q (q (q (w 0x1a2c358819505ea 0xc35c803d0136 0x4d4046807e80bf 0x35405d810f1342) (w 0x91c00289570efe 0x188c12785ff0cea 0x10e021814080cb 0x10c032845d035d)) (q (w 0x17c35784e512be 0x4220802b0d72 0x1ac40ca80671266 0xc345803d0136) (w 0x30c05886048057 0x142cc877e80bf 0xfe41bb80be80cb 0xa0c35683fb061e))) (q (q (w 0x9d40f6814d0426 0x1ae403286ab020e 0x91c22186af00be 0x17e35881410032) (w 0x91c31182a70efd 0x19600180670002 0x19403c80ed01ad 0x4311824f0bfe)) (q (w 0xac02f800300ce 0x401e80030d16 0xae07780670136 0x1cc1ac405f828a) (w 0x188c12780810d62 0xc35786a70592 0x1ad4000802b0282 0xc2ff4065803e))))))) (q (q (q (q (q (q (w 0x1ce001867480cf 0x13e05380e3009d 0x2a9c0e9894d08a9 0x17c358810d0872) (w 0x6a03bc0030d16 0x24a408b896304b2 0x10c02f81270002 0x2cd4164830300ee)) (q (w 0x111431186410d5e 0xc35380750282 0x17c052802b00ca 0x6c017808a8087) (w 0x74c3558a45012a 0x36c358810d0612 0x13403a8b350606 0xac35381410d5e))) (q (q (w 0xec03182bb0d16 0xc3208623049e 0x17c021801f0d6a 0x188c256800100ce) (w 0x7c00186b500ce 0x96c000c07300be 0x6e09780008007 0x7e00082890a01)) (q (w 0x1e0c2dc84d10aed 0xa2c33784210196 0x15d2015c001022a 0x19bc21080cb0942) (w 0x408a828b01f6 0x20400f86410056 0x454b86408057 0x20400f802b005f)))) (q (q (q (w 0x1c3c4988710803f 0x7bc2b4805b0872 0xae000811510aa 0x1c6c38782f50e3d) (w 0xc401581a48077 0x724359402b8316 0xec0a086a70d5e 0x62c01e802b0d62)) (q (w 0xee43680008057 0x20400f802b034a 0x1a9c0e486ae803f 0xae39086b10282) (w 0x20400f803d0d66 0x68c000401f8792 0x17e21680008087 0x2031c1150001))) (q (q (w 0xa1c00040658222 0x1ce13c800080cf 0x203bc27b0001 0xa2c000407984ee) (w 0x23613e800080ff 0x204ac0030401 0x42c000409b840a 0x2fe10480008163)) (q (w 0x2061c26d0001 0x1eec00040cb84e2 0x38624f800081bb 0x204bc0970001) (w 0x27c00040e3926e 0x3b654b8000813f 0x2077c7e10001 0x14bc00040f39576))))) (q (q (q (q (w 0x2ae055800081f3 0x2082c9610001 0x4cc00040cd819a 0x4264668000820f) (w 0x2085c8b90001 0x34c000410d8276 0x43e337800081a7 0x200ac0150001)) (q (w 0xc2c2411189ee 0x45e18b8000822b 0x208cc26b0001 0x37c000411b8e9a) (w 0x48609e800081bf 0x2091c4070001 0x1140004127912a 0x3ee07d8000808b))) (q (q (w 0xda000c2a50001 0x3ec35c40038006 0x1abc2c582f50606 0x62c35980310c82) (w 0x46a01bc01f0102 0x1abc35c80630872 0xbc35980310c82 0x7e040801f006e)) (q (w 0x111c28980c314f5 0x2841b580f6805f 0x4ac2fa40378162 0x50401b80cb00c6) (w 0xf3201bc03d0102 0x18c16480a101a2 0xdc32086af0d4e 0x20435a81410162)))) (q (q (q (w 0x192c04c4037807a 0x1954329864d0c7a 0x31400d803b0ca2 0xde35a803d006e) (w 0x5c24481030311 0x125c1818097015e 0x95c0478033096a 0x188c2ff86b300c6)) (q (w 0xbc1e486b90c82 0x5e018818b0162 0x3b435c868900e5 0xf2432086b300c6) (w 0x7c0188037002e 0x1f1200bc0810886 0x7e08982370106 0x52017c13f014e))) (q (q (w 0x37a019c24d0b4a 0x1e435c827f036a 0x1904031899b021e 0xba01bc8bf0d6e) (w 0x72402d86a70316 0xdc0f7809b0872 0x18c018899b0d6e 0x22fc35781410c82)) (q (w 0x5c0198081002e 0x29c3214017809a 0xde28e8732805f 0x643188b250095) (w 0x104520404b8282 0xf6026803d0096 0x7e01e801f0181 0xae45f802b1335)))))) (q (q (q (q (q (w 0x1c54107818b0249 0x10638787010dca 0xac020804f0bfd 0x20401e88bf002e) (w 0x484017401f803e 0x4641a2811d00a6 0x110c00f80d30136 0xcc01e80170102)) (q (w 0x1ac200bc0b9007a 0x12741d5401f9592 0xbe04588728057 0x21ac106810b0c31) (w 0x5c0c584e10056 0x1c017403380aa 0x138401581e50066 0x1540c580170086))) (q (q (w 0xbe08581a48057 0x6c01780c31051 0x17d407985f2805f 0xbd430b4033845a) (w 0x8b401886110c1a 0xac00d818b005e 0x38c08481a48057 0x8b42fa402f8056)) (q (w 0xae015802f0212 0x16d2010c4e10041 0x55c3ec81c10706 0xbc0c5808c805f) (w 0x8ac0f781fd03e6 0x1abc32c86ad02ae 0x5c35a814101a2 0xb3c005402f8d66)))) (q (q (q (w 0x55c17a83590456 0x1abc35686b90d62 0x1ad40a0801701a2 0xae015802e8017) (w 0xaa017c07f0111 0x52c2cb403181b6 0x1ab42c8403d89b6 0xa7425287d9035a)) (q (w 0x8f427584a503a6 0x1ddc01e86a68083 0x7cc020806900ea 0x8a4115823d029a) (w 0x50435a80d102ae 0x854318403d802e 0xac018803d0d5e 0x1ac449886b28057))) (q (q (w 0x26f438140318d6e 0x9340b38014807b 0x1409381068097 0x3bc40f404d802e) (w 0xba027c1270022 0x19c414402f80c6 0x15606887f480a7 0x64320802f0c45)) (q (w 0x16e00d8534805f 0xc435c40699482 0x16401d4031805e 0x1a4018801b034a) (w 0xc600b80510032 0x191432788410c91 0x7bc086403b8282 0xa6411e822700b3))))) (q (q (q (q (w 0xc402a803b00ce 0x50435a80d10032 0xc60248051002e 0xee38b81e70245) (w 0x15606887ff028d 0x6c2fa822d0349 0xc4034c02b00c6 0x50435a80d100ae)) (q (w 0x15435a40578062 0xac07e80170282 0xec02b40318062 0x22fc52040318062) (w 0x93c00a40558062 0x1260248054802b 0x1abc353897b0d55 0x24202ac141117e))) (q (q (w 0x2ac01a808b0262 0x2a406680af000e 0x18c0ae830300de 0x50400c86410c46) (w 0x124357801700ea 0xc445f86a70bfe 0x1e018804900aa 0x139403180e7015d)) (q (w 0xe2c00e80ce8063 0x144ab82c1013e 0x1631186410bfe 0x13200ec9b9000d) (w 0x11140158021005a 0x1c3208063003a 0x21c05b4021805e 0x1a201ac0630032)))) (q (q (q (w 0x7601088bf003a 0x860a3885907f9 0x74024c0930281 0x108c08f404b8096) (w 0x10643bf80d700ca 0x188c32085ff0002 0x24c435c404d805a 0x12402886b1009a)) (q (w 0x7402586b70d66 0x14c0d2404b800e 0x12e025801b00b6 0x861df82c30041) (w 0x28a026c06d0281 0x5e40ba841900ba 0x54000804f00ab 0x1c03f804d005a))) (q (q (w 0x7435586230bfe 0x3f4010404f8c82 0x2c01580d109c2 0x1acc02580070d6a) (w 0x50400e86ab06ea 0x154008400b809e 0xb4127801501ba 0x19042ff80070016)) (q (w 0x407a400b8c46 0x17fc003804d005a 0x6320801d0d56 0x1adc00080370d71) (w 0x12c35786b30016 0x1bfc04c87008003 0xf44de86610df6 0x6400d819b0066))))))))) (q (q (q (q (q (q (w 0x50445f86b501a2 0x600e804b0002 0xd418a89510009 0x4003802f0062) (w 0x17fc25680490c82 0x82002c6230002 0x3f403186ab06ea 0x50435a802b01a2)) (q (w 0x14320800709b6 0x29c35b400b8002 0x14005802d0dd2 0xec00085ff000e) (w 0x86c01f40018002 0x229a002c4d70002 0x103425486f505b2 0x562003c4e10002))) (q (q (w 0x1c042805f05ca 0x4a003c001081a 0x55c07f400b8002 0x1ad400b80510c62) (w 0xcc08b801b117e 0x4631186190be6 0x79414e823d044d 0x5c008810d03de)) (q (w 0x22fc00c8b250d6a 0x188c30c85f300ce 0x18d408080268023 0x18c4317861b0c76) (w 0x22fc35a801b018e 0x18e430c85f3022e 0x4600886230066 0x4e00880010049)))) (q (q (q (w 0x1600380051481 0x45af85d70b45 0x1e00b81570a8e 0x75454981b10e95) (w 0x1e00b846d000e 0x5626380230ae5 0x1ab400280070d5d 0x4c35b848d0cb2)) (q (w 0x190403f80150d66 0xb2c01c40058d6a 0x21d41dd836106c6 0x196406886a701d2) (w 0xf7a003c1410d5a 0xddc18984050a36 0xfec038806b06d6 0x844001814707f2))) (q (q (w 0x1aac59b822b03de 0x123424d83450016 0x50406880050d72 0x1abc0ab86ad0cb2) (w 0x400b86b500a2 0xc06d86b28007 0x35406c81108007 0x382002c0110002)) (q (w 0x11402180050e72 0x190400180010136 0x2e0f484a28007 0x4e03f84210a95) (w 0xad406484430c09 0x44000801300fe 0x10dc45340138032 0x11c181834f108e))))) (q (q (q (q (w 0x1acc52084e50062 0x17fc35880110016 0x432080130d72 0x3c419840158006) (w 0x1abc0ab822b03de 0x406880150886 0x50435a8003002e 0x10dc0c5801e802b)) (q (w 0x2e4200ec3cf00ee 0x106407280d7047a 0x7bc05f805f1142 0x9fc28d8105003a) (w 0x2904403890d015a 0x64008800b0d66 0x1ae40a085ff0d62 0x432086b50026))) (q (q (w 0x2ec52f400b8006 0x12a42b0851b0166 0x8ac0f783cf0662 0x2c22186af02ae) (w 0x4400986b9002a 0x5c2ff86410032 0x50406880010006 0x4e4076400b8d6a)) (q (w 0x5c03f8421067e 0x190403185ff0006 0xbf429284728027 0xa3c0c78b5f0bb6) (w 0x11f421b8499108e 0x400b8451025a 0xcc40ab8196802b 0xbbc00a84430d5e)))) (q (q (q (w 0x1f420d89570606 0x1ab4518836b013e 0x2c35b86b10cb2 0x1ad4001801701a2) (w 0x432080630282 0xa2009c0130d72 0x11ac24c8529061e 0x54c0aa846705a6)) (q (w 0x70200cc001002e 0x8ac08a81d5031e 0x139450484370032 0x196435886b31482) (w 0xddc43a82c30d5a 0x8fc00986ab06da 0x4518836b025a 0x5040688003002e))) (q (q (w 0x29400586b70d6a 0x8aa00cc55d0bfe 0x64357815700b2 0x1ad4001801701a2) (w 0x66320807f0282 0x27418182bf0029 0x1acc00384d900c2 0x1ac4000812d016a)) (q (w 0xbc4356865901a2 0x6435c80130d56 0x28c41b588750586 0x504001800b0d6e) (w 0x1ec02040038d6a 0x8ac359823f012a 0x1abc0ab8099166e 0x1ab451883770006)))))) (q (q (q (w 0x2c35b80010cb2 0x50435a801701a2 0x6435c80130d56 0x3ac3e080048007) (w 0x54c0e980e101f2 0x400b81c70386 0x11403a818b0022 0x19042ff800301a6)) (q (w 0x21ac000c001002e 0x14c2fa40038022 0xabc000c0010006 0x1600480008007) (w 0x2003c2ad0001 0x3400040098572 0x3600780008017 0x17c2007c2ab0001))) (q (w 0x34002807d00c6 0x16003800f0016 0x19f406889bd08f9 0xf8c07988bf0036) (w 0x143618627017a 0x1c00480030282 0xd0002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h40 h48 h55 h59 h61 h79 h84 h86 h95 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u14 := (R u48 (R u16 (R u15 Z781 15) 16) 48)
  have u12 := (R u48 (R u16 (R u15 Z784 15) 16) 48)
  have u8 := (R u48 (R u16 (R u15 Z786 15) 16) 48)
  have u32 := (R u48 (R u16 (R u15 Z787 15) 16) 48)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u48 (R u40 (R u16 Z2444 16) 40) 48)
  have u46 := (R u48 (R u40 (R u16 Z2450 16) 40) 48)
  have u44 := (R u48 (R u40 (R u16 Z2453 16) 40) 48)
  have u64 := (R u48 (R u40 (R u16 Z2455 16) 40) 48)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2577228 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1260,Z2306,(R Z3904 u8 8)⟩,⟨Z342,Z1507,(R u84 Z2682 84),Z4039⟩,⟨(R u15 Z631 15),(R Z1850 u104 104),Z2912,Z4131⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2089,Z3319,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u65 Z125 65),Z1343,Z2365,(R Z3924 u12 12)⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1663 1) 34),Z2736,Z4064⟩,⟨(R Z668 u79 79),Z1892,Z2969,(R Z668 u79 79)⟩,⟨Z1065,(R u98 Z2145 98),Z3545,Z1065⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1415 u12 12) u20 20) u32 32),Z2525,(R (R Z3946 u14 14) u32 32)⟩,⟨(R (R Z509 u66 66) u90 90),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2776,Z4082⟩,⟨(R u16 (R u15 Z726 15) 16),(R u98 Z1950 98),(R (R (R (R Z3092 u44 44) u59 59) u64 64) u188 188),(R u16 (R u15 Z726 15) 16)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2197,Z3641,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z282,Z1455,(R Z2641 u123 123),Z3997⟩,⟨Z558,Z1789,(R u127 Z2846 127),Z4109⟩,⟨(R u84 Z949 84),(R u48 (R u40 Z2013 40) 48),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u84 Z949 84)⟩,⟨Z1217,Z2253,Z3816,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1280,Z2317,(R Z3908 u8 8)⟩,⟨(R Z351 u79 79),Z1530,(R u84 Z2693 84),Z4046⟩,⟨Z638,Z1866,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4147⟩,⟨(R u84 Z1021 84),Z2096,Z3327,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2377 u112 112),(R Z3928 u12 12)⟩,⟨(R u65 Z440 65),(R u98 (R u65 Z1689 65) 98),(R Z2747 u125 125),(R Z4068 u32 32)⟩,⟨Z707,Z1900,Z2990,Z707⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2154 98),Z3553,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z225 65),Z1427,(R u34 (R u18 Z2551 18) 34),(R Z3951 u14 14)⟩,⟨(R u15 Z525 15),Z1763,Z2782,Z4092⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z1962 40),Z3111,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1176 u95 95),Z2203,Z3670,(R Z1176 u95 95)⟩⟩,⟨⟨Z300,(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2646 u123 123),Z4015⟩,⟨Z595,Z1794,(R u127 Z2852 127),Z4114⟩,⟨(R u84 Z953 84),(R u48 (R u40 Z2028 40) 48),Z3222,(R u84 Z953 84)⟩,⟨(R u84 Z1227 84),Z2265,Z3848,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u18 Z1290 18),(R Z2325 u125 125),(R Z3914 u8 8)⟩,⟨(R (R Z401 u80 80) u104 104),(R (R Z1548 u86 86) u90 90),Z2719,Z4053⟩,⟨Z652,Z1874,Z2948,Z4157⟩,⟨Z1032,Z2106,Z3489,Z1032⟩⟩,⟨⟨(R u84 Z175 84),Z1381,(R u127 Z2422 127),(R Z3934 u12 12)⟩,⟨(R u65 Z449 65),(R u34 Z1719 34),(R Z2752 u125 125),(R Z4074 u32 32)⟩,⟨Z717,(R u40 (R u34 Z1906 34) 40),Z2997,Z717⟩,⟨(R u18 Z1083 18),(R u98 Z2161 98),Z3585,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u84 Z1437 84),Z2594,(R Z3957 u14 14)⟩,⟨(R u15 Z531 15),Z1768,(R (R Z2802 u86 86) u114 114),Z4096⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z1999,(R (R Z3118 u123 123) u128 128),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R Z1181 u95 95),Z2211,Z3756,(R Z1181 u95 95)⟩⟩,⟨⟨(R u15 Z317 15),Z1481,Z2655,Z4022⟩,⟨(R Z612 u80 80),(R u40 (R u34 Z1800 34) 40),(R u40 Z2875 40),Z4120⟩,⟨Z963,Z2070,(R (R Z3226 u125 125) u128 128),Z963⟩,⟨Z1236,(R Z2275 u112 112),Z3868,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1303 18),Z2361,(R (R Z3918 u12 12) u14 14)⟩,⟨(R (R Z405 u80 80) u104 104),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4059⟩,⟨Z664,Z1882,(R (R Z2964 u123 123) u125 125),Z4162⟩,⟨Z1046,Z2114,Z3496,Z1046⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1392 u95 95) u123 123),Z2499,(R Z3938 u12 12)⟩,⟨Z459,(R u98 Z1732 98),Z2761,(R Z4078 u32 32)⟩,⟨(R Z721 u80 80),(R u98 Z1937 98),(R (R Z3016 u90 90) u114 114),(R Z721 u80 80)⟩,⟨Z1129,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3613,Z1129⟩⟩,⟨⟨(R u65 Z239 65),(R Z1443 u90 90),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3987 u32 32)⟩,⟨Z546,Z1778,(R u127 Z2837 127),Z4103⟩,⟨Z936,(R Z2007 u104 104),(R (R Z3122 u123 123) u128 128),Z936⟩,⟨(R u84 Z1213 84),(R Z2220 u123 123),Z3793,(R u84 Z1213 84)⟩⟩,⟨⟨Z330,(R (R Z1497 u95 95) u125 125),Z2678,(R Z4035 u32 32)⟩,⟨(R Z616 u80 80),(R u98 Z1828 98),(R Z2907 u128 128),Z4125⟩,⟨(R u84 (R u82 Z999 82) 84),Z2080,(R u127 Z3260 127),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1247,(R (R (R (R Z2299 u46 46) u47 47) u61 61) u173 173),(R Z3900 u8 8),Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1273,Z2307,(R Z3905 u8 8)⟩,⟨Z345,Z1509,Z2690,Z4040⟩,⟨(R u15 Z632 15),Z1852,Z2932,Z4132⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2091,Z3321,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u65 Z126 65),Z1355,Z2374,(R (R Z3925 u12 12) u32 32)⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1666 1) 34),Z2739,(R Z4065 u32 32)⟩,⟨(R Z670 u79 79),Z1893,Z2972,(R Z670 u79 79)⟩,⟨Z1069,(R u98 Z2148 98),Z3546,Z1069⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R Z2537 u81 81) u114 114),(R Z3948 u14 14)⟩,⟨(R (R Z510 u66 66) u90 90),Z1746,Z2778,Z4084⟩,⟨(R u16 (R u15 Z729 15) 16),(R Z1955 u104 104),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u16 (R u15 Z729 15) 16)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2198,Z3644,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z288,Z1464,(R Z2642 u123 123),Z4005⟩,⟨(R Z559 u79 79),Z1790,(R u127 Z2847 127),Z4110⟩,⟨(R u84 Z950 84),(R u48 (R u40 Z2016 40) 48),(R (R (R (R Z3200 u46 46) u61 61) u64 64) u190 190),(R u84 Z950 84)⟩,⟨Z1218,Z2257,Z3817,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1282 u81 81) u90 90),Z2320,(R Z3910 u8 8)⟩,⟨(R Z352 u79 79),Z1536,(R Z2694 u114 114),(R Z4050 u32 32)⟩,⟨(R Z643 u14 14),Z1867,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4153⟩,⟨Z1023,Z2097,Z3328,Z1023⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2378 u112 112),(R Z3929 u12 12)⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1692 65) 98),(R Z2748 u125 125),(R Z4069 u32 32)⟩,⟨Z714,Z1901,Z2991,Z714⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2157 98),Z3559,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z226 65),(R u84 Z1428 84),(R u34 (R u18 Z2557 18) 34),(R Z3953 u14 14)⟩,⟨Z528,Z1764,Z2787,Z4093⟩,⟨(R u18 (R u1 Z836 1) 18),Z1971,Z3112,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1177 u95 95),Z2205,Z3697,(R Z1177 u95 95)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2647,(R Z4019 u32 32)⟩,⟨Z599,Z1795,Z2859,Z4116⟩,⟨Z960,Z2064,Z3223,Z960⟩,⟨Z1228,Z2269,Z3849,Z1228⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1293 18),(R Z2326 u125 125),(R Z3915 u8 8)⟩,⟨(R Z402 u104 104),(R (R Z1552 u86 86) u90 90),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4054⟩,⟨Z653,Z1875,(R (R Z2959 u123 123) u125 125),Z4158⟩,⟨Z1037,Z2109,Z3491,Z1037⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1389 u95 95) u123 123),(R u127 Z2425 127),(R Z3935 u12 12)⟩,⟨(R u65 Z450 65),(R u34 (R Z1729 u2 2) 34),Z2753,(R Z4075 u32 32)⟩,⟨(R Z718 u80 80),(R u34 Z1911 34),Z3003,(R Z718 u80 80)⟩,⟨(R u18 Z1087 18),(R u98 Z2163 98),Z3586,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u84 Z1438 84),Z2597,(R Z3959 u14 14)⟩,⟨Z532,Z1769,(R (R Z2804 u86 86) u114 114),Z4098⟩,⟨Z917,Z2003,(R (R Z3119 u123 123) u128 128),Z917⟩,⟨Z1182,Z2214,Z3765,Z1182⟩⟩,⟨⟨Z319,Z1490,(R Z2670 u20 20),Z4023⟩,⟨(R Z613 u80 80),(R u34 Z1802 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4121⟩,⟨(R Z969 u81 81),Z2074,(R (R Z3227 u125 125) u128 128),(R Z969 u81 81)⟩,⟨Z1239,Z2276,(R (R Z3895 u8 8) u12 12),Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1306 18),Z2362,(R Z3920 u12 12)⟩,⟨(R u1 Z417 1),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2729,Z4060⟩,⟨(R Z665 u79 79),Z1886,Z2965,Z4163⟩,⟨Z1048,Z2115,Z3500,Z1048⟩⟩,⟨⟨Z194,(R (R Z1393 u95 95) u123 123),Z2511,(R Z3939 u12 12)⟩,⟨Z486,(R u98 Z1735 98),Z2762,Z4079⟩,⟨Z722,(R u98 Z1938 98),(R (R Z3017 u90 90) u114 114),Z722⟩,⟨Z1130,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3632,Z1130⟩⟩,⟨⟨Z244,Z1447,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3990⟩,⟨Z547,Z1779,(R u127 Z2840 127),Z4104⟩,⟨(R Z940 u20 20),(R Z2008 u104 104),(R Z3123 u128 128),(R Z940 u20 20)⟩,⟨(R u84 Z1214 84),(R Z2221 u123 123),Z3800,(R u84 Z1214 84)⟩⟩,⟨⟨Z332,(R Z1498 u125 125),Z2679,Z4036⟩,⟨(R Z617 u80 80),(R u98 Z1829 98),(R (R Z2909 u104 104) u128 128),Z4127⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2083,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1248,(R (R (R (R Z2300 u46 46) u47 47) u61 61) u173 173),(R Z3901 u8 8),Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,Z2309,(R Z3906 u8 8)⟩,⟨(R Z347 u79 79),(R (R Z1526 u14 14) u32 32),(R u84 Z2691 84),Z4044⟩,⟨(R u15 Z633 15),Z1854,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4141⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2093,Z3324,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2375,(R Z3926 u12 12)⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1668 1) 34),Z2742,(R Z4066 u32 32)⟩,⟨Z704,Z1894,Z2977,Z704⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2151 98),Z3547,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z213 1),(R u84 Z1425 84),(R (R Z2538 u81 81) u114 114),(R Z3949 u14 14)⟩,⟨Z512,Z1751,Z2779,Z4089⟩,⟨(R u15 Z735 15),Z1958,(R (R (R (R Z3094 u44 44) u59 59) u64 64) u188 188),(R u15 Z735 15)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2200,Z3651,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2643,Z4007⟩,⟨(R Z564 u79 79),Z1791,(R u127 Z2849 127),Z4112⟩,⟨(R u84 Z951 84),(R u48 (R u40 Z2019 40) 48),(R (R (R (R Z3201 u46 46) u61 61) u64 64) u190 190),(R u84 Z951 84)⟩,⟨(R u84 Z1225 84),Z2258,Z3823,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1285 u81 81) u90 90),(R Z2323 u125 125),(R Z3912 u8 8)⟩,⟨Z380,Z1542,Z2700,Z4051⟩,⟨Z650,Z1868,Z2946,Z4154⟩,⟨Z1025,Z2102,Z3445,Z1025⟩⟩,⟨⟨Z139,Z1369,(R Z2379 u112 112),(R Z3930 u12 12)⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1694 65) 98),(R Z2750 u125 125),(R Z4071 u32 32)⟩,⟨Z715,Z1903,Z2992,Z715⟩,⟨(R u18 Z1077 18),(R u98 Z2158 98),Z3560,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u84 Z1429 84),(R u34 (R u18 Z2560 18) 34),(R Z3955 u14 14)⟩,⟨(R u15 Z529 15),Z1765,Z2793,Z4094⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3113,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1179 u95 95),Z2207,Z3704,(R Z1179 u95 95)⟩⟩,⟨⟨(R u15 Z315 15),Z1478,Z2652,Z4020⟩,⟨Z600,Z1796,(R u40 Z2871 40),Z4118⟩,⟨Z961,Z2065,(R (R Z3224 u125 125) u128 128),Z961⟩,⟨(R Z1232 u86 86),(R Z2270 u112 112),Z3854,(R Z1232 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1297 18),(R Z2327 u125 125),(R Z3916 u8 8)⟩,⟨(R (R Z403 u80 80) u104 104),(R (R Z1653 u80 80) u95 95),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4055⟩,⟨Z654,Z1880,(R (R Z2960 u123 123) u125 125),Z4160⟩,⟨Z1038,Z2111,Z3493,Z1038⟩⟩,⟨⟨Z185,(R (R Z1390 u95 95) u123 123),(R (R Z2430 u79 79) u112 112),(R Z3936 u12 12)⟩,⟨(R u65 Z452 65),(R u98 Z1730 98),Z2755,(R Z4076 u32 32)⟩,⟨(R Z719 u80 80),(R u40 (R u34 Z1917 34) 40),(R (R Z3013 u90 90) u114 114),(R Z719 u80 80)⟩,⟨(R u18 Z1089 18),Z2166,Z3602,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1439,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z3960 u14 14)⟩,⟨Z541,Z1770,(R (R Z2805 u86 86) u114 114),Z4100⟩,⟨Z934,(R Z2005 u104 104),(R (R Z3120 u123 123) u128 128),Z934⟩,⟨Z1186,(R Z2217 u123 123),Z3773,Z1186⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1495 u95 95) u125 125),(R Z2671 u20 20),Z4030⟩,⟨(R Z614 u80 80),(R u40 (R u34 Z1811 34) 40),Z2898,Z4122⟩,⟨(R u84 (R u82 Z997 82) 84),Z2076,(R Z3228 u125 125),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1242,Z2294,(R (R Z3896 u8 8) u14 14),Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1311 u154 154),Z2363,(R Z3922 u12 12)⟩,⟨(R u1 Z421 1),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2730,Z4061⟩,⟨(R Z666 u79 79),Z1887,Z2966,Z4164⟩,⟨Z1063,Z2117,Z3524,Z1063⟩⟩,⟨⟨(R u1 Z206 1),Z1394,Z2512,(R Z3941 u14 14)⟩,⟨Z489,(R u98 Z1736 98),Z2767,Z4080⟩,⟨(R Z723 u80 80),(R u98 Z1948 98),Z3071,(R Z723 u80 80)⟩,⟨Z1132,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3635,Z1132⟩⟩,⟨⟨Z275,Z1452,Z2624,Z3993⟩,⟨Z548,Z1780,(R u127 Z2841 127),Z4106⟩,⟨(R Z941 u20 20),(R Z2009 u104 104),Z3177,(R Z941 u20 20)⟩,⟨(R u84 Z1215 84),(R Z2222 u123 123),Z3810,(R u84 Z1215 84)⟩⟩,⟨⟨Z333,(R (R Z1499 u95 95) u125 125),(R u84 Z2680 84),Z4037⟩,⟨Z618,(R u98 Z1839 98),(R (R Z2910 u104 104) u128 128),Z4128⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2086,Z3317,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1251,(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z3902 u8 8),Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1277,Z2313,(R Z3907 u8 8)⟩,⟨(R Z350 u79 79),Z1529,(R u84 Z2692 84),Z4045⟩,⟨(R u15 Z634 15),Z1855,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4145⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2094,Z3325,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2376 u112 112),(R Z3927 u12 12)⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1669 1) 34),Z2745,(R Z4067 u32 32)⟩,⟨Z705,Z1898,Z2978,Z705⟩,⟨(R (R Z1071 u81 81) u86 86),(R u98 Z2152 98),Z3550,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z221 65),Z1426,(R (R Z2539 u81 81) u114 114),(R Z3950 u14 14)⟩,⟨(R u15 Z524 15),Z1754,Z2781,Z4091⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u40 Z1959 40),(R (R (R (R Z3096 u44 44) u59 59) u64 64) u188 188),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2201,Z3665,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2645 u123 123),Z4009⟩,⟨Z593,Z1792,(R u127 Z2850 127),Z4113⟩,⟨(R u84 Z952 84),(R u48 (R u40 Z2025 40) 48),Z3221,(R u84 Z952 84)⟩,⟨(R u84 Z1226 84),Z2259,Z3847,(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1286 u81 81) u90 90),Z2324,(R Z3913 u8 8)⟩,⟨(R Z400 u80 80),(R (R Z1547 u86 86) u90 90),Z2707,Z4052⟩,⟨Z651,Z1872,Z2947,Z4156⟩,⟨Z1027,Z2103,Z3488,Z1027⟩⟩,⟨⟨Z172,Z1370,(R u127 Z2420 127),(R Z3932 u12 12)⟩,⟨(R u65 Z447 65),(R u98 (R u65 Z1695 65) 98),(R Z2751 u125 125),(R Z4073 u32 32)⟩,⟨Z716,Z1905,Z2994,Z716⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3582,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1430,(R u34 (R u18 Z2561 18) 34),(R Z3956 u14 14)⟩,⟨(R u15 Z530 15),Z1766,(R (R Z2801 u86 86) u114 114),Z4095⟩,⟨(R u18 (R u1 Z840 1) 18),Z1997,Z3117,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1180 u95 95),Z2209,Z3706,(R Z1180 u95 95)⟩⟩,⟨⟨Z316,Z1479,Z2653,Z4021⟩,⟨Z606,Z1799,Z2872,Z4119⟩,⟨Z962,Z2067,(R (R Z3225 u125 125) u128 128),Z962⟩,⟨Z1235,(R Z2271 u112 112),Z3866,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1299 18),(R Z2328 u125 125),(R Z3917 u8 8)⟩,⟨(R (R Z404 u80 80) u104 104),(R (R Z1654 u95 95) u128 128),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4057⟩,⟨Z663,Z1881,(R (R Z2961 u123 123) u125 125),Z4161⟩,⟨Z1039,Z2112,Z3495,Z1039⟩⟩,⟨⟨(R u84 Z186 84),(R Z1391 u123 123),Z2488,(R Z3937 u12 12)⟩,⟨Z455,(R u98 Z1731 98),Z2757,(R Z4077 u32 32)⟩,⟨(R Z720 u80 80),(R u98 Z1936 98),(R (R Z3015 u90 90) u114 114),(R Z720 u80 80)⟩,⟨(R u18 Z1094 18),Z2170,Z3603,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u84 Z1440 84),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3985⟩,⟨Z542,Z1777,(R u127 Z2834 127),Z4102⟩,⟨Z935,(R Z2006 u104 104),(R Z3121 u123 123),Z935⟩,⟨(R (R (R Z1208 u8 8) u20 20) u32 32),(R Z2219 u123 123),Z3774,(R (R (R Z1208 u8 8) u20 20) u32 32)⟩⟩,⟨⟨Z329,(R (R Z1496 u95 95) u125 125),(R Z2673 u20 20),Z4034⟩,⟨Z615,(R u98 Z1827 98),(R (R Z2906 u104 104) u128 128),Z4123⟩,⟨(R u84 (R u82 Z998 82) 84),Z2077,(R Z3229 u128 128),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1245,(R (R (R (R Z2297 u46 46) u47 47) u61 61) u173 173),(R Z3898 u8 8),Z1245⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1341,Z2364,(R Z3923 u12 12)⟩,⟨(R u1 Z423 1),(R (R Z1658 u80 80) u128 128),Z2733,Z4063⟩,⟨(R Z667 u79 79),Z1888,Z2968,Z4167⟩,⟨Z1064,(R u34 Z2125 34),Z3525,Z1064⟩⟩,⟨⟨(R u1 Z207 1),Z1398,Z2513,(R Z3945 u14 14)⟩,⟨Z498,(R u98 Z1739 98),Z2768,Z4081⟩,⟨(R u16 (R u15 Z725 15) 16),(R u98 Z1949 98),Z3086,(R u16 (R u15 Z725 15) 16)⟩,⟨Z1141,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3639,Z1141⟩⟩,⟨⟨Z277,Z1453,Z2636,Z3995⟩,⟨Z554,Z1781,(R u127 Z2843 127),Z4108⟩,⟨(R u84 Z948 84),Z2010,(R (R (R (R Z3198 u46 46) u61 61) u64 64) u190 190),(R u84 Z948 84)⟩,⟨Z1216,Z2252,Z3813,Z1216⟩⟩,⟨⟨Z336,Z1500,Z2681,Z4038⟩,⟨(R u15 Z630 15),(R u98 Z1840 98),(R (R Z2911 u104 104) u128 128),Z4129⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2088,Z3318,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1259,Z2303,(R (R Z3903 u8 8) u32 32),Z1259⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
