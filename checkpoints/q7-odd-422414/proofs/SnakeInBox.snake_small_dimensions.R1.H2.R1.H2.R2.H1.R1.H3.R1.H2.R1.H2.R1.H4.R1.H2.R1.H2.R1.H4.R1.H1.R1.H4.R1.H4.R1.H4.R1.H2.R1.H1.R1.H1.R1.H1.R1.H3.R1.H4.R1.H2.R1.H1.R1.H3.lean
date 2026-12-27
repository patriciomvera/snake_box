import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 100617327796375) (lf 860261) (lf 1876120)) (node (lf 3422740499) (lf 56630687883271) (lf 16175169768) (lf 1491011)) (node (lf 10335993998) (lf 6510206993) (lf 3162391) (lf 126458467762266)) (node (lf 8633859947400709554314) (lf 977398781112287384) (lf 3359083) (lf 8633859947400709554314))) (node (node (lf 10134610055) (lf 103366643826858) (lf 15504007367) (lf 126454307012636)) (node (lf 954862087519248530) (lf 14564270279) (lf 2007157) (lf 119859250413626)) (node (lf 1400995) (lf 102157552558725185994768402) (lf 3326259) (lf 16107044965)) (node (lf 15906349229) (lf 53332555817037) (lf 3252619) (lf 15906349229))) (node (node (lf 13624254603) (lf 139100906021037) (lf 1630362445917274154) (lf 14362632278)) (node (lf 14429905047) (lf 129207314800843) (lf 133056343752886) (lf 1876035)) (node (lf 1324114368157466630) (lf 14564368595) (lf 3227973) (lf 1324114368157466630)) (node (lf 3288719405) (lf 121510733455517) (lf 3506559) (lf 3288719405))) (node (node (lf 113809185431687) (lf 1859779) (lf 110016382146554406048989228) (lf 12215238702)) (node (lf 14698111123) (lf 15906611405) (lf 139104597410012) (lf 128656685744206)) (node (lf 58827026571307) (lf 14430134471) (lf 3359067) (lf 58827026571307)) (node (lf 63225878437907) (lf 6376087639) (lf 131951059927056) (lf 63225878437907)))) (node (node (node (lf 1597575) (lf 100617260679318) (lf 1908965) (lf 16241590386)) (node (lf 5570453523) (lf 113812943986823) (lf 1990771) (lf 14631223386)) (node (lf 1253521) (lf 7584096329) (lf 3195173) (lf 138553095848026)) (node (lf 3288703019) (lf 12765570287955625001034) (lf 3309933) (lf 3288703019))) (node (node (lf 13355901063) (lf 102816283967642) (lf 7584161895) (lf 138548935098396)) (node (lf 100615582834835) (lf 14564270217) (lf 139104664576213) (lf 126456320278586)) (node (lf 1384611) (lf 118211795902611) (lf 3506491) (lf 16913309820)) (node (lf 1360113478899384334) (lf 68725987057749) (lf 3187075) (lf 1360113478899384334))) (node (node (lf 11476885643) (lf 851282596235411612) (lf 129758144512202) (lf 15033720928)) (node (lf 32437539397643) (lf 8043708269824413548682) (lf 860249) (lf 15436636262)) (node (lf 100617059360903) (lf 16443449557) (lf 3162443) (lf 100617059360903)) (node (lf 3288702993) (lf 139103322218709) (lf 10939924496) (lf 3288702993))) (node (node (lf 11745222795) (lf 1745091) (lf 132507057873101) (lf 113261375242286)) (node (lf 120409073868947) (lf 12322848423038629232654) (lf 1139544861982818492) (lf 119861129461846)) (node (lf 58827026554891) (lf 972895731106496662) (lf 3244381) (lf 58827026554891)) (node (lf 100617462112403) (lf 6510321753) (lf 1245219) (lf 100617462112403)))) (node (node (node (lf 1335443) (lf 1414163272303001626) (lf 57731273482279) (lf 12215091228)) (node (lf 12013723795) (lf 127007486173319) (lf 1666395641519816754) (lf 15436529766)) (node (lf 15100780697) (lf 12396716473472743178256) (lf 3326245) (lf 128657893703776)) (node (lf 3288702989) (lf 121510733373595) (lf 3457393) (lf 3288702989))) (node (node (lf 110511187370119) (lf 8389107771) (lf 132506789404841) (lf 1491107)) (node (lf 14429659287) (lf 58829174317131) (lf 1103514964915290292) (lf 138550948364346)) (node (lf 1876137) (lf 133605361344659) (lf 3375425) (lf 138553901154406)) (node (lf 97318524477583) (lf 68725987057693) (lf 3416479) (lf 97318524477583))) (node (node (lf 1171471) (lf 1597507) (lf 129207784521898) (lf 15436374118)) (node (lf 12550643867) (lf 6241755211) (lf 68726792364093) (lf 16241279043)) (node (lf 8486322021408760414342) (lf 1761367) (lf 3244369) (lf 8486322021408760414342)) (node (lf 132503030849709) (lf 139103053717661) (lf 13087408144) (lf 132503030849709))) (node (node (lf 13892706439) (lf 1745101) (lf 139104396091565) (lf 11677769774)) (node (lf 10478164998020038606868) (lf 13893189774) (lf 3326211) (lf 126458199326806)) (node (lf 129204361732267) (lf 5973401673) (lf 3490145) (lf 129204361732267)) (node (lf 133602945163411) (lf 1859683) (lf 12483493946) (lf 133602945163411)))) (node (node (node (lf 2617368583) (lf 103916399648923) (lf 1612345298024710182) (lf 117658213859356)) (node (lf 14161436819) (lf 598087) (lf 16443662547) (lf 16912924796)) (node (lf 352291) (lf 63228026200147) (lf 3408175) (lf 15435874405)) (node (lf 12684992683) (lf 120960977551514) (lf 3424627) (lf 12684992683))) (node (node (lf 1138699) (lf 8389107741) (lf 1925227) (lf 1335363)) (node (lf 14429642899) (lf 99739700883462732043010058) (lf 1990839) (lf 14630469699)) (node (lf 1026919682631073954) (lf 5973385299) (lf 3506497) (lf 133057014022256)) (node (lf 96768768688270) (lf 123709890977997) (lf 3383707) (lf 96768768688270))) (node (node (lf 96216999387275) (lf 811075) (lf 62129722712109) (lf 16241279011)) (node (lf 102814874558603) (lf 630797) (lf 1711436585126035516) (lf 119860592590926)) (node (lf 15637749897) (lf 12617996333166656798742) (lf 3408215) (lf 15637749897)) (node (lf 132503030800529) (lf 9298167940976408625308) (lf 123154966773776) (lf 132503030800529))) (node (node (lf 1187857) (lf 1630279) (lf 1974385) (lf 131953073193006)) (node (lf 14832607389) (lf 5302231057) (lf 3514795) (lf 138552827412566)) (node (lf 129205167055019) (lf 119311441666201) (lf 3424615) (lf 129205167055019)) (node (lf 8929061900174174208146) (lf 8929260084949279064226) (lf 14362542166) (lf 8929061900174174208146))))) (node (node (node (node (lf 1138823) (lf 12282388647) (lf 893029) (lf 15436284006)) (node (lf 5570224147) (lf 98531217785703672605851654) (lf 132506990739632) (lf 1597622)) (node (lf 1286297) (lf 7583948817) (lf 3375389) (lf 128657491050586)) (node (lf 8633913990596238000266) (lf 1794139) (lf 3391851) (lf 8633913990596238000266))) (node (node (lf 11208351879) (lf 103366643826842) (lf 15503777959) (lf 128653330300956)) (node (lf 1237015) (lf 15638012103) (lf 8389566579) (lf 123157785346106)) (node (lf 1466531) (lf 102158438002440724053245970) (lf 3359035) (lf 16108003440)) (node (lf 1433647) (lf 68725987057755) (lf 3375481) (lf 1433647))) (node (node (lf 10403045515) (lf 139100906021021) (lf 1630361895557480490) (lf 14630469667)) (node (lf 7896026202252887867526) (lf 120410416439435) (lf 7852597337) (lf 1597541)) (node (lf 100617059377319) (lf 14832804051) (lf 3293509) (lf 100617059377319)) (node (lf 3288719377) (lf 139103053766861) (lf 3539327) (lf 3288719377))) (node (node (lf 11745239183) (lf 11953940565911115726914) (lf 110016824868412175078228012) (lf 102266258800686)) (node (lf 12550627467) (lf 1695823) (lf 139104597409980) (lf 131955220676686)) (node (lf 58827831877675) (lf 118211661586583) (lf 3391835) (lf 58827831877675)) (node (lf 1378133375235407890) (lf 6376087631) (lf 133050571571216) (lf 1378133375235407890)))) (node (node (node (lf 1204363) (lf 1531963) (lf 1941733) (lf 16912679036)) (node (lf 12013707411) (lf 118210990497927) (lf 64329148424243) (lf 15033876576)) (node (lf 1843353) (lf 6510157841) (lf 3227941) (lf 15033213024)) (node (lf 4094009387) (lf 12765570287955625000986) (lf 3342701) (lf 4094009387))) (node (node (lf 13356032135) (lf 1548349) (lf 7047274569) (lf 11677319203)) (node (lf 118207768879251) (lf 15638012041) (lf 139104664576181) (lf 128655343566906)) (node (lf 1482915) (lf 133605361361107) (lf 3522875) (lf 128658296356966)) (node (lf 1360112928808026126) (lf 53332555767837) (lf 3219847) (lf 1360112928808026126))) (node (node (lf 13624369291) (lf 1135011022027194524) (lf 129758144512170) (lf 1876003)) (node (lf 50031738724379) (lf 8634004080183119200394) (lf 206715971502168) (lf 15705071722)) (node (lf 127005875364007) (lf 16443482325) (lf 3457359) (lf 127005875364007)) (node (lf 7583703085) (lf 139103322218701) (lf 95667175669776) (lf 7583703085))) (node (node (lf 13892706443) (lf 1679561) (lf 132507057873069) (lf 117659421818926)) (node (lf 120409073868939) (lf 113813078204559) (lf 1139544861982818492) (lf 123159664394326)) (node (lf 58827831861259) (lf 1777753) (lf 3318163) (lf 58827831861259)) (node (lf 133603213615283) (lf 1585320401457348696) (lf 1335448) (lf 133603213615283)))) (node (node (node (lf 1597587) (lf 1414163272302936090) (lf 1612345848116297798) (lf 102265050841116)) (node (lf 14161207443) (lf 8486466157489772093634) (lf 1666395641519685682) (lf 15704965226)) (node (lf 123155772539024) (lf 1728595) (lf 3162407) (lf 131956428636256)) (node (lf 7315267629) (lf 120410684874907) (lf 3482023) (lf 7315267629))) (node (node (lf 92919001391241) (lf 68723570860061) (lf 132506789159081) (lf 12482723875)) (node (lf 100615582834823) (lf 58829979639883) (lf 1135041811574325428) (lf 13826023502)) (node (lf 1482925) (lf 8929206034056162730178) (lf 3408193) (lf 131957099724906)) (node (lf 96218744414351) (lf 68725718491165) (lf 3441021) (lf 96218744414351))) (node (node (lf 43433863553039) (lf 581699) (lf 1941613) (lf 15704809578)) (node (lf 14698127515) (lf 7315497035) (lf 1711436585663037532) (lf 16241942642)) (node (lf 11879653543) (lf 52232641470535) (lf 3162451) (lf 11879653543)) (node (lf 97318524493969) (lf 139103053652125) (lf 113259361976336) (lf 97318524493969))) (node (node (lf 113811198697607) (lf 1876173) (lf 8855504637150434525356) (lf 15369355310)) (node (lf 10478164998020038606860) (lf 13893157006) (lf 3350935) (lf 128657222615126)) (node (lf 102815948431499) (lf 6510288981) (lf 3514795) (lf 102815948431499)) (node (lf 133603213598867) (lf 63229100089443) (lf 1245251) (lf 133603213598867)))) (node (node (node (lf 2617434119) (lf 103916399583387) (lf 15638257891) (lf 119857237147676)) (node (lf 7748434236364146507923) (lf 5973286983) (lf 16443662515) (lf 13087752250)) (node (lf 417827) (lf 63228026216531) (lf 3457327) (lf 15436914790)) (node (lf 15906218155) (lf 120410617757850) (lf 3539315) (lf 15906218155))) (node (node (lf 5033287691) (lf 11658900734477227884572) (lf 59930565173323) (lf 1597603)) (node (lf 118209782145171) (lf 120410416455883) (lf 1892567) (lf 14631329882)) (node (lf 1368103) (lf 6241820755) (lf 3522881) (lf 138554572243056)) (node (lf 96768768655502) (lf 139103322218715) (lf 3408255) (lf 96768768655502))) (node (node (lf 113809185431691) (lf 1630403) (lf 68726792478765) (lf 16241680498)) (node (lf 120407060603019) (lf 7315628109) (lf 139104664527069) (lf 123159127523406)) (node (lf 1044931881915957384) (lf 12617996332616565440534) (lf 3424599) (lf 1044931881915957384)) (node (lf 797232803100295312) (lf 6510338139) (lf 15369109520) (lf 797232803100295312))) (node (node (lf 3288473613) (lf 56630687899719) (lf 7584194665) (lf 133052584837166)) (node (lf 8117414155484147122316) (lf 6510207049) (lf 3547567) (lf 123159932829786)) (node (lf 129204361715851) (lf 123709622493337) (lf 3457383) (lf 129204361715851)) (node (lf 12685058227) (lf 8929278099347788546210) (lf 14630977626) (lf 12685058227))))) (node (node (node (node (lf 1204359) (lf 12282388631) (lf 958565) (lf 15704719466)) (node (lf 3422773267) (lf 118211393167559) (lf 16175169712) (lf 13825917006)) (node (lf 1286289) (lf 7584096333) (lf 3490077) (lf 131956025983066)) (node (lf 8633913991695749628042) (lf 51133398278219) (lf 3457387) (lf 8633913991695749628042))) (node (node (lf 13355835527) (lf 103366643761306) (lf 1044962122311188646) (lf 131951865233436)) (node (lf 152833659912198) (lf 13490512009) (lf 7852679253) (lf 12483076154)) (node (lf 1859747) (lf 102158438020455122562727954) (lf 3391803) (lf 16241279077)) (node (lf 1360113478899417126) (lf 53332555816989) (lf 3424633) (lf 1360113478899417126))) (node (node (lf 11476787339) (lf 139100905971869) (lf 130307900137643) (lf 14631067738)) (node (lf 972861642219094152) (lf 129206509461643) (lf 958569) (lf 1876163)) (node (lf 96218610196615) (lf 16443416787) (lf 3342661) (lf 96218610196615)) (node (lf 7583703087) (lf 121510733389981) (lf 10201726992) (lf 7583703087))) (node (node (lf 13892722831) (lf 1646787) (lf 110016824881924623227781164) (lf 11677491246)) (node (lf 14698111115) (lf 5302214727) (lf 139104597278908) (lf 133054732320846)) (node (lf 32438747488267) (lf 14430134423) (lf 3473755) (lf 32438747488267)) (node (lf 1378164161560985618) (lf 6376054863) (lf 138548129792016) (lf 1378164161560985618)))) (node (node (node (lf 1335435) (lf 32439015923739) (lf 2007269) (lf 10940022812)) (node (lf 14161191059) (lf 127008023109831) (lf 63228563054643) (lf 1491045)) (node (lf 1843345) (lf 7584096273) (lf 3260709) (lf 15369764960)) (node (lf 7315234859) (lf 12765570287955624935450) (lf 3285391) (lf 7315234859))) (node (node (lf 7305658333200028598407) (lf 4094124077) (lf 13282160193960349040712) (lf 11678277678)) (node (lf 10268893319) (lf 1663051) (lf 139104664330421) (lf 131953878499386)) (node (lf 1417385) (lf 120410819158163) (lf 3277117) (lf 131956831289446)) (node (lf 97318524510375) (lf 68725987057741) (lf 3375485) (lf 97318524510375))) (node (node (lf 13624500363) (lf 499761) (lf 1062978719843958954) (lf 1335397)) (node (lf 10537361555) (lf 8634058123378647646346) (lf 2072701) (lf 16107044931)) (node (lf 6715398561535624495238) (lf 16443416725) (lf 3490127) (lf 6715398561535624495238)) (node (lf 7583703057) (lf 123709890863261) (lf 12214992912) (lf 7583703057))) (node (node (lf 113811198697611) (lf 1745097) (lf 139104127639725) (lf 119858445107246)) (node (lf 8043618171440365453450) (lf 13893189830) (lf 3129438) (lf 14362124374)) (node (lf 102816082665643) (lf 5973401685) (lf 3375457) (lf 102816082665643)) (node (lf 102816619585683) (lf 15101305049) (lf 11678187566) (lf 102816619585683)))) (node (node (node (lf 873787397950750854) (lf 1414162721943142426) (lf 1612345848116297766) (lf 13087506460)) (node (lf 12013756563) (lf 8486466154191170060422) (lf 1666395090623021106) (lf 16107618416)) (node (lf 1335331) (lf 50033618231379) (lf 3211559) (lf 133055940280416)) (node (lf 7315365933) (lf 120960977617098) (lf 3359091) (lf 7315365933))) (node (node (lf 900812294115631238) (lf 4094009373) (lf 1080992019110461640) (lf 12483584058)) (node (lf 118209782161559) (lf 50033081278475) (lf 1990887) (lf 14362001475)) (node (lf 1876141) (lf 8929188018558074372242) (lf 3440961) (lf 133056611369066)) (node (lf 792729753094504590) (lf 105181121517887267174711324) (lf 3539325) (lf 792729753094504590))) (node (node (lf 9961593089371192508422) (lf 614467) (lf 68727060930667) (lf 16107044899)) (node (lf 102814874558611) (lf 761933) (lf 1711436585663037500) (lf 16913031292)) (node (lf 15637749927) (lf 12617996333166656897094) (lf 3293523) (lf 15637749927)) (node (lf 132503030849705) (lf 8265136760400524181660) (lf 117657408552976) (lf 132503030849705))) (node (node (lf 13892968591) (lf 1876181) (lf 9298226494919463764140) (lf 126455514972206)) (node (lf 12684861595) (lf 113813011087502) (lf 3416479) (lf 131955757547606)) (node (lf 129205167038635) (lf 6510288969) (lf 3359079) (lf 129205167038635)) (node (lf 6863008549520194945170) (lf 133606435250403) (lf 1597592) (lf 6863008549520194945170)))) (node (node (node (lf 4764917767) (lf 102816351084699) (lf 15638257831) (lf 123155772080156)) (node (lf 99516071190675) (lf 729161) (lf 133605898215603) (lf 113262180548666)) (node (lf 811043) (lf 50033618214931) (lf 3522863) (lf 15704342629)) (node (lf 12685025453) (lf 1810525) (lf 3309941) (lf 12685025453))) (node (node (lf 2885902347) (lf 139100906021045) (lf 1630362445917470794) (lf 13825761358)) (node (lf 12282159239) (lf 129206509478091) (lf 1892535) (lf 15033172035)) (node (lf 56628003266567) (lf 5973385237) (lf 3178821) (lf 138554706460786)) (node (lf 96218677297294) (lf 123709890977949) (lf 3441023) (lf 96218677297294))) (node (node (lf 9731956871) (lf 1663171) (lf 68727060930637) (lf 16912449571)) (node (lf 120409073885339) (lf 14832738507) (lf 139104664395965) (lf 15369617486)) (node (lf 1400875) (lf 14564384967) (lf 3490135) (lf 1400875)) (node (lf 1080961228892078224) (lf 6510338135) (lf 126453501706256) (lf 1080961228892078224))) (node (node (lf 792713258540826760) (lf 56630687948871) (lf 7584194609) (lf 138550143057966)) (node (lf 1269903) (lf 5302198289) (lf 3383707) (lf 14630559834)) (node (lf 129205167022219) (lf 123709622395033) (lf 3211625) (lf 129205167022219)) (node (lf 16443154611) (lf 1876069) (lf 15033630816) (lf 16443154611))))) (node (node (node (node (lf 1335431) (lf 12282290327) (lf 1876195) (lf 16107372656)) (node (lf 5570256915) (lf 127007486189767) (lf 16175136944) (lf 14362787926)) (node (lf 1843357) (lf 6510190609) (lf 3178789) (lf 133055537627226)) (node (lf 1417261) (lf 51133398212635) (lf 3244397) (lf 1417261))) (node (node (lf 11208417415) (lf 846779546229620890) (lf 1908841) (lf 133051376877596)) (node (lf 10268893331) (lf 15638143177) (lf 13724936101522781798484) (lf 15369453626)) (node (lf 160535408902178) (lf 120410953392339) (lf 3473723) (lf 16242221170)) (node (lf 1360113478899417102) (lf 68725718605853) (lf 3449251) (lf 1360113478899417102))) (node (node (lf 13624270987) (lf 139100905906333) (lf 129207851638955) (lf 15033172003)) (node (lf 1269787) (lf 129207314768011) (lf 958553) (lf 15435874371)) (node (lf 100616656707719) (lf 14832836821) (lf 3162439) (lf 100616656707719)) (node (lf 62125695688721) (lf 139103053766813) (lf 85771570872336) (lf 62125695688721))) (node (node (lf 113811198713999) (lf 1679555) (lf 139104396091627) (lf 13087653934)) (node (lf 14698373275) (lf 5302214671) (lf 139104060407996) (lf 138552290541646)) (node (lf 58827831894059) (lf 14430036119) (lf 3490139) (lf 58827831894059)) (node (lf 102816619602099) (lf 1843297) (lf 10470227996) (lf 102816619602099)))) (node (node (node (lf 1597579) (lf 1414163272303001642) (lf 1892455) (lf 95667980976156)) (node (lf 10403111059) (lf 118211393151111) (lf 1666395641519816786) (lf 1876150)) (node (lf 10537345169) (lf 12396716463577138528272) (lf 3309861) (lf 126458870415456)) (node (lf 4094042157) (lf 12765570287405265141786) (lf 3375473) (lf 4094042157))) (node (node (lf 92918464454791) (lf 4094124061) (lf 132506789404873) (lf 1490979)) (node (lf 12282175639) (lf 50033081294923) (lf 1135041812513980596) (lf 133053390143546)) (node (lf 1482921) (lf 120410953375891) (lf 3350935) (lf 133056342933606)) (node (lf 97318524510351) (lf 53332555702301) (lf 3391869) (lf 97318524510351))) (node (node (lf 918828892453707914) (lf 21475328048) (lf 129758144315562) (lf 15435874339)) (node (lf 10537361547) (lf 630859) (lf 68727329366109) (lf 16107724912)) (node (lf 8486285992611741450374) (lf 9003002018649834406036) (lf 3211601) (lf 8486285992611741450374)) (node (lf 97318524526737) (lf 139103322218653) (lf 102264245534736) (lf 97318524526737))) (node (node (lf 11745222791) (lf 1876169) (lf 139104396091597) (lf 123156980039726)) (node (lf 1286173) (lf 113813011087502) (lf 3162371) (lf 15369683030)) (node (lf 96218878664843) (lf 6510288983) (lf 3408225) (lf 96218878664843)) (node (lf 133603213631667) (lf 15101296856) (lf 1491096) (lf 133603213631667)))) (node (node (node (lf 1105927) (lf 103916399648939) (lf 1612345848116068390) (lf 113260167282716)) (node (lf 14161240211) (lf 1646665) (lf 16443662563) (lf 16241836146)) (node (lf 319523) (lf 63227757764691) (lf 3359023) (lf 138553498501216)) (node (lf 11879686315) (lf 120960977617050) (lf 3391859) (lf 11879686315))) (node (node (lf 900812294652559497) (lf 8389107757) (lf 1049465172316979368) (lf 1597475)) (node (lf 12282159251) (lf 58829979607051) (lf 1990871) (lf 14362894422)) (node (lf 1876149) (lf 1744981) (lf 3473729) (lf 138554169589866)) (node (lf 96768768688294) (lf 123709890978005) (lf 3359103) (lf 96768768688294))) (node (node (lf 9731956875) (lf 680003) (lf 62129722712141) (lf 16107462768)) (node (lf 120407060603027) (lf 893005) (lf 1711436585662906428) (lf 117661569302606)) (node (lf 15637815465) (lf 12617996333166656897046) (lf 3359063) (lf 15637815465)) (node (lf 132503030849681) (lf 9298154428528259072156) (lf 119856431841296) (lf 132503030849681))) (node (node (lf 7600842263877932630150) (lf 1026937276964864194) (lf 9298240007367613317292) (lf 128654538260526)) (node (lf 14832345243) (lf 6510207053) (lf 3482023) (lf 133055269191766)) (node (lf 102816082649227) (lf 119311441764505) (lf 3408231) (lf 102816082649227)) (node (lf 8929043885775664726162) (lf 8634112179769926238370) (lf 13825671246) (lf 8929043885775664726162)))) (node (node (node (lf 4765048839) (lf 846779546229620890) (lf 128108608413863) (lf 15369207836)) (node (lf 117108525670547) (lf 860233) (lf 1099011914909499570) (lf 117660227125306)) (node (lf 1368227) (lf 63228026183699) (lf 3162419) (lf 15705350250)) (node (lf 15906250925) (lf 53332555817045) (lf 3342709) (lf 15906250925))) (node (node (lf 11476770955) (lf 103916399599773) (lf 1630362445917470762) (lf 14362001443)) (node (lf 14429642887) (lf 129207314784459) (lf 1761463) (lf 15033983072)) (node (lf 1324083581831888902) (lf 7852499029) (lf 3195205) (lf 1324083581831888902)) (node (lf 1450033) (lf 139103053766869) (lf 3473791) (lf 1450033))) (node (node (lf 96216999387271) (lf 1728707) (lf 68727060930605) (lf 16912769148)) (node (lf 12550627475) (lf 15906480331) (lf 139104127525053) (lf 126457662455886)) (node (lf 32438747504683) (lf 119311441649815) (lf 3539287) (lf 32438747504683)) (node (lf 1466419) (lf 6510338127) (lf 128652524994576) (lf 1466419))) (node (node (lf 1204243) (lf 56630151012359) (lf 1657386792527921200) (lf 12483739706)) (node (lf 1237135) (lf 7584096335) (lf 3293455) (lf 15369715802)) (node (lf 6862972516324592599178) (lf 1008925627905638600) (lf 3309929) (lf 6862972516324592599178)) (node (lf 16443220149) (lf 827491) (lf 1245285) (lf 16443220149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfe0e681c50b95 0x1d0612982590825 0x1d0e08b811d0829 0x1c3a3a2c04505e1) (w 0x16e429847478852 0x14ee27d853a8e93 0x14d42d2c5a70b49 0xde61bc82768a6b)) (q (w 0x13b23a5c4290995 0x16da3a6c4fd0b6e 0x13b42b6874f8b72 0x1d4e2dc85228ea3) (w 0x1d56396830d0bb9 0x49c2a1856b0a1d 0x13dc2bd475784c6 0x168a3acc4190af7))) (q (q (w 0x1d3e3a584ed0e9e 0xe523adc7490a2d 0xa34176475d8582 0x1d8602182f08ebf) (w 0x161a3b1c2c30732 0x118e231850b0b42 0xbca3b2c1790379 0xe9431247678046)) (q (w 0x170427647698e0a 0x1db613c82f48ed7 0x1ba23b7c27905e5 0x1bea3b8c3db07ba) (w 0x1dc63b886eb07c2 0x523b9c167034d 0x147a3bac12303e6 0x49c0f285070b52)))) (q (q (q (w 0x147e060810083cb 0x107e151841f086d 0x12023bbc7530a61 0xb04311477988ce) (w 0x11223bdc61b0c2e 0x16c42b7477d88ce 0x190400a477f8b5e 0x15cc2b847818d6e)) (q (w 0x152a29cc5390ae3 0x15cc2a6454b8b26 0x16bc2d885328a9b 0x35c06d80148f07) (w 0x15862dc856081b7 0x13e429447858ada 0x191400a44f98ace 0x15842d645298d76))) (q (q (w 0x197c36a80148c8b 0x192435f80148f0f 0x1a6c31a80148f13 0x1a6e19780148c6b) (w 0x9da2dec5bd09d9 0xde21e4c3cb0792 0xf94374437786ee 0x13dc28d437987c6)) (q (w 0x1e2e29b81a90a37 0x1e363c4806b0db5 0x190436b806b0029 0x1e363c683dd0d6e) (w 0x1e3e1ef83e50dd5 0x1d4337478d8f1a 0x1a6c1cd47918db6 0x1b5c03a866a8d37))))) (q (q (q (q (w 0x523c8c79107ba 0xe523c9c0e101ca 0x1bfa3cac25d04be 0x13823cbc70d07b6) (w 0x156a3ccc40b081a 0x16e42ab455b8b4e 0x1e6e31880148aaf 0x13ec28e479d8d06)) (q (w 0x1e7e1e182768a3b 0x1e86345836f0d0d 0x4023d1c5b10b5d 0x190409c47a580ea) (w 0x14f413147a78dde 0x102c20684e28f53 0x1ca432f81388f57 0x49c27985108cbf))) (q (q (w 0x1446049839689e7 0x40229cc539049d 0xf7434f47ad81ce 0x37c29447af8d46) (w 0x6da3d8c0e701c6 0x1a408047b382f2 0x523dbc0e30f6b 0x49a3dcc0e301be)) (q (w 0xfd4225446388c6 0x1e2e3c5824e8f77 0x15642b1c5b10ac5 0x1ef612d82948ab3) (w 0x1efe397831b0e01 0x1f06118822f0c51 0x13b412787490b6d 0x18823a4c2390b6f)))) (q (q (q (w 0x1aba3e1c6a9045e 0x105a3e2c627045e 0x199c00a47c78852 0x18f400a47c98c5a) (w 0xfcc38847cb8d66 0x1b40bb81b88f9b 0x53e08f814e8f9f 0x121a2e0c5730b81)) (q (w 0x13dc2c847d1854e 0x1f561b7866a8fa7 0x187438b83a70df5 0x6640d0844e8faf) (w 0x16062dc85808fb3 0xa4417945b98b46 0x1f7621384868fb7 0x12122ccc5a70b31))) (q (q (w 0x114c24147df88a6 0x1f8e14782f28fc3 0x1f96382830d0bad 0x1f9e12d825d05d9) (w 0xda23f4c0710029 0xe6c15d82eb06ee 0xe6a055c32f0156 0xbd2175c2ed06c2)) (q (w 0xdde00a8369851e 0x1e541cd80d307b1 0x97412f826704d2 0x1fb618686f48fd7) (w 0x1fbe05f80b90029 0x1fc61cd81010586 0x1cba3f9c40b08e9 0x1bda3fac4bb096e)))))) (q (q (q (q (q (w 0x1fd63fa86f1096a 0x10dc242826b08e9 0xbca23ac4870812 0xd943f847f78052) (w 0xab43b647f18202 0x1fe63bb82108edb 0x88c11481990301 0x1ac03887b90ff7)) (q (w 0x1b6c1f186fa8f73 0x13be2d484ee8ffb 0x1ffe09380010a0e 0x173a0b0c16102d2) (w 0x165a400c69d00ca 0x121438948038b62 0x201e0df8484900b 0x1062404c4a30df1))) (q (q (w 0x77c1a982090276 0x15d42ca8491091e 0x8e4081861c8aeb 0x16560e1824f0bfa) (w 0x16523dcc1ed0f71 0x2dc2ba84fd0a62 0x1c4424483f30982 0x1942ec87910dd6)) (q (w 0x1b6c03580710f12 0x1a2a2cac40f0f1e 0x165438a880b8972 0x165640587150946) (w 0x1c3c405c4bd0d15 0x1a2a2cac595101b 0x1c5c2ca880f897e 0x1a1c25c86f68b2b)))) (q (q (q (w 0x12fc25b86969023 0x17ba408c8111027 0x1ac00a80e10156 0x18c4344868500e2) (w 0x205625f86830d1e 0x1d6e0d3875b049d 0x82240bc1c30462 0x59c40b481983be)) (q (w 0x17543dc87af102f 0x1c4032806b0f02 0x1b5c3c8868700ea 0x1bcc32086b70df2) (w 0xf6c1ef83dd102a 0xbc22cac0510b2a 0x2dc00a48158586 0xac179481b817a))) (q (q (w 0x3842888100903b 0x207e25184928a23 0x1462410c1970305 0x205440d48238b62) (w 0x114c22a88049037 0x8c412784d5037e 0x13f435185310b5a 0x206c080857501ce)) (q (w 0x1c5438784a307e6 0x1b6c34584b9097a 0x192438b87110dd6 0x1dc43f5878f0b2a) (w 0x6fc0dc866a8aeb 0x84c12781c302ba 0x42429185330baa 0x16bc2fc84fd09ea))))) (q (q (q (q (w 0x204425184d70b5a 0x148e1d8823107ba 0x20160de88210375 0x34c3d785230c31) (w 0xf7437c80c701ce 0x148e3b885950aea 0x404410c81b0d0d 0x190436b8523104b)) (q (w 0x1dc43f5857507ba 0x6f2291c5950f1e 0x20142bac11f0242 0x1dde3bb8212900b) (w 0x39407087e30f35 0x1fac29184bf0b2a 0x209c31887f0904f 0x1fac29184bf0b2a))) (q (q (w 0x1a2c1ef86848b2b 0x20a60738396904f 0x148c2ca84bf104d 0xf6c1ef86d88b2b) (w 0xf6c34447fd8ffa 0x12fc2ca868b097e 0x13ec29545238a46 0x14ae25184d689f7)) (q (w 0x165616080710d35 0x1124176842107f1 0x88c07c83d905c2 0xe641a183350132) (w 0x1a7c16080e70736 0x1dc437786b70dae 0x10861ee83df0a46 0x1a2234dc0710fc5)))) (q (q (q (w 0xda2415c771097e 0x3840bf801500ea 0x66c17580e70092 0xbae1fc82c10892) (w 0x12fc25d868f0d0a 0x1d417843698242 0x82c024817f105b 0xfe4224819b0842)) (q (w 0x1bbc0908687097a 0x1fac1b486d70582 0x20ac1ee83df0912 0x5fa417c52307b6) (w 0xcd400580b70f4a 0x20bc1cd83990686 0x12f41fc84490336 0x108434382c10416))) (q (q (w 0x1fac1b486ef0dae 0xf6c29184891056 0xda609083dd07be 0xcc417880710f19) (w 0x108629182c10736 0x1e04417c07105e1 0xb04210804901c2 0xf7c29186d70dee)) (q (w 0xbaa418c3dd06d2 0x20c425b86e50e4e 0x4841ef85230fd6 0xf741b487f5081e) (w 0x1dc425b870685d7 0xbae1ed836905d6 0x1a1a1b4c3dd1021 0x11441fc87f5897a))))))) (q (q (q (q (q (q (w 0x1bbc32086d70582 0xbac1ee83df0a46 0x20c63f583690912 0x20ce092840707f1) (w 0x114441ac2c1104d 0x20c425f84bb1066 0x122417585230fd6 0x8c426a42eb86d2)) (q (w 0xf6c175882a86d3 0x124025845085d7 0xbac40787708fd7 0x20de160882e9063) (w 0x148c25f878f0db6 0xbc241cc83105d6 0x20e4345483b8582 0xbac07080e50f12))) (q (q (w 0xbac40748399062 0x1140238450907b 0x114440583f8907f 0xcc438686490d7e) (w 0x20e429182c10736 0x1e3c36d80710f1a 0x21061758831107a 0x88a405c2eb1015)) (q (w 0xb840bf83d901f2 0x202c41984490336 0xcc404c832d1082 0x1ac3c6839b0732) (w 0x1b6c03a80710582 0x1afc291883d0f1e 0x20e441882eb0c92 0xcd421086da8f1b)))) (q (q (q (w 0x4041b280930f1e 0xd0c3c682eb0d7e 0x20c441c839b0732 0x1fbc3c786da8843) (w 0x40421082c70582 0x192441888390f1a 0xbae29182eb0d7e 0x108636d83dd0dad)) (q (w 0x148e3c787710582 0x112a3c6c30d0dc5 0x128427047ef88ce 0x139c1a583d49017) (w 0x203c291483189c6 0x20f623384e09073 0x20e41ed88351055 0x1652291c523097e))) (q (q (w 0xdda2cac7f100d6 0x165407280e101fa 0x165602881a686ef 0x42423387ed0ba9) (w 0x1adc1fc85f90892 0x12f425f86ef0c82 0x2044244852305d6 0xddc34247ed87ba)) (q (w 0x1fb434186870c62 0xdde29183df07ba 0x5e408085950cdd 0x93c11786a301ce) (w 0x13f427b85170a6e 0x73423f858f0b22 0x176430e87130e8e 0x40c0ae845308ce))))) (q (q (q (q (w 0x114422480af0212 0x12e425e83f90bfa 0x1afc324870d0d16 0xdde29182eb06ee) (w 0xfe2291c0fd05e1 0x20aa1fcc4b9097a 0x1dc4407853787b6 0xefc3cf437786ee)) (q (w 0xe6a3cfc3950b23 0xa2e1b0828b0f26 0x1fb635f83df0d65 0x1e22210c78f0841) (w 0xd9c014878107ba 0x20e61a484b0906b 0x36e1e380db072d 0x202e24784531015))) (q (q (w 0x1612420c0e9072d 0x7fc27045938b26 0x67c0dc484389ce 0x6740dc48458336) (w 0x211427388478332 0x21260a981b8908b 0x6f40a9802702a1 0x1240de484b8372)) (q (w 0xa2c13b484d900a 0x96c324870d0517 0x18f436e828a909f 0xefc1e1884f07be) (w 0xbac17887fd072a 0x12c2145c36104b6 0xb7c27384e103fe 0x1b741c8827106c3)))) (q (q (q (w 0xddc17587fd0596 0xd8231ec04b096e 0x1e5c166827105ba 0xd8625b837705d6) (w 0xf7c31e828f0f35 0x12c1b080e1097e 0xd9c080825b0516 0x18f2145c4bf0d16)) (q (w 0xa2c40783df05e6 0x1a2c3f8853686c3 0xf7e25f8631104e 0xf7a25bc5b10b05) (w 0xd941cd436186c2 0xbd441343658202 0xd8614584bf06c2 0xd8412e82f50fd9))) (q (q (w 0xbc4210428b8516 0x8bc10943618516 0xf7e2c284f70a4e 0xd8415683f30886) (w 0x34c30e80c70e1e 0x1c44426866f02ce 0x40407387af06ee 0x7d229bc28b0ee2)) (q (w 0x12a4272849f03f6 0xe4c29b87150972 0x4041fb827701ce 0x20d401582910512) (w 0x1c3415d837705d6 0xb0c3248511002a 0x97414587710842 0xd1419a41f586c2)))))) (q (q (q (q (q (w 0x10840fa82f287ef 0x1a2a0fac3dd0516 0x7d41c881011036 0x1dc41b0825d0c92) (w 0x7d614583dd0842 0xd8412e80e71049 0x7d432087710842 0x97441045378516)) (q (w 0x19043b8842106c2 0x139a31ec28b03ea 0x84c220822b08a6 0x21323cbc5830a4a) (w 0x1bcc0b3866b103a 0x21140a287a68f37 0x4242ea4145909a 0x93c0e187ed8bf2))) (q (q (w 0x13840ff81450cd6 0x13dc2c2844108a6 0x14cc11582130a4e 0x543cd879709ea) (w 0x974161864101c2 0x31c3b883910842 0x14dc3d7863d0202 0xddc14581f50de6)) (q (w 0x5161758361055a 0x139c22983df0881 0x5430c879b028a 0x31c07080d30722) (w 0x14dc3d7863d0202 0xb0c0fa86f30c82 0x10841b0825d055a 0xddc175828b0ee2)))) (q (q (q (w 0x7d62178480828b 0x110c0d388230b05 0x89412181128517 0x1a7c3dc868686c3) (w 0x14c4127822f07bf 0x1440d3851709fa 0x1e440e181a306ee 0x186403285d50f1e)) (q (w 0x190403880150206 0x1adc0a2842100d6 0x59c1ef44f78bf2 0x1ac038801509ee) (w 0x1bcc32086b70346 0xddc3c787910842 0x1ac3f443df828a 0x13de3418631104e))) (q (q (w 0x2aa27ec0e70451 0xb2c03281130d1e 0xddc1cd839705ba 0x4c00584bf028a) (w 0xf6c34540ab87be 0x6fc24345179056 0x4406d80aa8a4f 0xcbc00982eb000a)) (q (w 0xf7c25f851707be 0x2ac07085168157 0x139a055c3df097e 0x97c1cd40db8696) (w 0x2ac27b451784ba 0x2ae1ef84bf028a 0x14f41efc5a90aa5 0x15dc213841289ef))))) (q (q (q (q (w 0x160c38984f5090e 0xa2c22181bf038e 0xc4c1a9839b055a 0x38403285d900a2) (w 0x12e438a83f30ee2 0x1a2c3dc87af02ce 0x1ac03880150346 0x1c4435f86490842)) (q (w 0xd443c8837707ba 0xa2e05583e5028a 0x176402881c3034d 0x1ee43d7816700ca) (w 0x1c400a81a30d16 0x1afc324842100d6 0x1e441bb83dd0e22 0x2ac1f2814506a2))) (q (q (w 0x14f42d4854886a7 0x84c06482630572 0x1644115861d052e 0x12941cc84e3078e) (w 0xab422982d30942 0x165c221843f091e 0x146427a85250b06 0xfcc0b3828b06a6)) (q (w 0x12e43dc87150f5e 0x1af41f082eb0d16 0xddc388870d0e16 0x3841f287910346) (w 0x1afc0388649002a 0x514210806b07ba 0x203405583510ee2 0x1b9a055c0ab07ba)))) (q (q (q (w 0xeec1f740c98946 0x1c403a87c8828b 0xae6160839a8517 0xbae11481210ff5) (w 0x56e15282a302b5 0xd4e33c81c30bc1 0xd4a1bbc1a3038a 0x57411443538e7e)) (q (w 0x13d61a083ee8843 0x14661a0834307dd 0x9da292c5a70af1 0x4cc0ee4537868e) (w 0x12140ab84368a93 0x202c21e45538902 0x15e62c984408aef 0x522c1c07505e9))) (q (q (w 0x14f22c2c5f50bd6 0x13be131800109de 0x12ce26e81ff0965 0x1b5a094c1290029) (w 0xde61bc86d907c2 0x137637783e50db9 0x14f63e583e50f01 0xe521a4c34909c1)) (q (w 0xf942e945978682 0xf9437145a78baa 0x32c30c45eb8dea 0xf8433646318dd2) (w 0xf842fd463d8cd6 0x56c14a46418bf2 0x1bd41f0870482b7 0x14e629c83ea8c93)))))))) (q (q (q (q (q (q (q (w 0xafe1e182bf0731 0xbb235ec7f9049d 0xeec27247718582 0xe6c16e83968f1f) (w 0x1d463a883ea8f23 0xe243cbc5630b75 0xf6c1d1879b89da 0xabc15a84ee8f5f)) (q (w 0xad60d084e0855f 0xe5c1ca804b0595 0x1fc607382228fd3 0x836221820d0929) (w 0xd7e1b1835f069d 0xd8e21384a10995 0x13ba3fcc4550879 0x9da18ac31d062a))) (q (q (w 0x1f7218ec37d06f6 0x21240de437b837e 0x1d86025876086fb 0x1e161c5878507d5) (w 0x1d423eec30d0b95 0x54c0a747fb873a 0x13b42e0855c8ffb 0x16ee2dd84ec8b83)) (q (w 0x183a405c3b10ea1 0xe8c1d2867d0486 0x16bc2d885ba901b 0x1d4240dc4d3101f) (w 0x151413148218746 0x16c42b783ea8a8b 0x1ac080456f8b5e 0x16c63c184d88b5f)))) (q (q (q (w 0x157217ac06b05e9 0x42c2f6455d8ae6 0x208e25c86608f07 0x854412c4fb0b85) (w 0x1e0c337421589da 0x199c3168792904f 0x1e4e11982108c5b 0x17b418081090b95)) (q (w 0xbb441782949057 0xfbc0858380852b 0x21162148412906b 0xbc22a0c54104c5) (w 0xab4227484980ca 0x150c131484d82ba 0x16fe2df84ec8a87 0x159a27bc4f704c5))) (q (q (w 0x3ac1cd45678ae6 0x209641284ec909f 0x214633a874f0cf1 0x842429c3bf09c1) (w 0x1e5c1c54825904a 0x17041aa479789da 0x20ce130883290ab 0x5320fcc12303f1)) (q (w 0x1034258414d823e 0xfee09283fa8963 0x7da149c25b0525 0x4840bf41f78246) (w 0x60e090818282ff 0xb220c0c1210301 0x97c19942c984ba 0xcd612f83348667))))) (q (q (q (q (w 0x107a0a8c11f02a1 0x1034257441f8812 0x6160908184895f 0x11ca166c25d0599) (w 0x97416544738816 0x10d620484348597 0x10da23bc40b08ed 0x1ac14544378812)) (q (w 0xfde12f83f68517 0xfe241cc40d1071 0xd2c25943f9824a 0x10b6200842c8967) (w 0x78a253c405094d 0x45c09f41e38236 0x11962018464827f 0xc92230c40308c1))) (q (q (w 0x95c190432584ae 0xc8e12b83228643 0xa0a0a0c1170281 0x15d4425428384a6) (w 0x205603588148aeb 0x56a0f2c11b03c9 0x4640b0415b84b6 0x95612a82ae82c3)) (q (w 0xc52157c3db1041 0xf6c3c2431584ae 0x1e1600887b887b7 0x49a000c4f10001) (w 0x142409344f18a0e 0x142628581268a0f 0x49a285c50d024d 0x14fc13141278a1e)))) (q (q (q (w 0x13b62e184ec84c7 0x151a282c5730a09 0x16a4280450d8b52 0x143e2d485128a03) (w 0x98a283c5ab0a0d 0x168428442638b56 0x144e2d085408a13 0x13fa285c58d0a15)) (q (w 0x15ac2aa44ff8ad6 0x15062b585428a7f 0x2290c52f0a41 0x47c00a40018a5e) (w 0x4ae0958014823f 0x52092c1250029 0x48400a4115822a 0x48e09180148243))) (q (q (w 0x52297c6390029 0x194400a45438c9a 0x155632d80148a8f 0x522b5c6570029) (w 0x194c00a45738c1a 0x562e480148b1b 0x4e2003c0070271 0x4409c400d801a)) (q (w 0x4e631d81388023 0x107a1fdc40707f5 0x9841fc441f82aa 0x12ce20684b287f3) (w 0x452092c2610249 0x94429741158c6e 0x14be361854284a3 0x151a09cc6c50271)))))) (q (q (q (q (q (w 0x1b4c2aa45438d92 0x1556367856a8a8f 0x16322b5c6150ae5 0x174400a45738d96) (w 0x163603a8784802b 0x16861b8836d0a81 0x67c0968437090d 0x32c3c945a98fe6)) (q (w 0x11fc12684d48b57 0x16fc2dd87d30f46 0x3400381228b87 0x18362b185ba8b93) (w 0x1d5a31cc2b30f35 0x10ac3ab463b853a 0x2c04b82ea8c9b 0x194e15d82948ca3))) (q (q (w 0xb3232bc46f0aa5 0xbcc176865b808e 0x121c0cf87f28d8b 0x8dc27947858902) (w 0x16c62d8824e846f 0x3400880070f91 0x1e6e00280ec8f27 0x9523dcc313072d)) (q (w 0x19141c54255863e 0x191611980cb09ae 0xe24247843b09a5 0x1ef4179443b8f46) (w 0xb3402380030fe7 0x16ac245838a9043 0xd14272448b89ae 0x16ae0cd8476868b)))) (q (q (q (w 0x47a425c44908a2 0x15f421648578046 0x16e43fc48598a0e 0x16e625183f30e96) (w 0xe4c3b0882f0f91 0x216e01a80c48727 0x1d5a322c3a70c89 0x212a22ec45f08ba)) (q (w 0x32c245445f8582 0x7fc273448b874e 0x139c0ff84b09097 0xb7422441ff89c2) (w 0x1e4e339879290bb 0x139a191c4f70645 0x132a27bc39d101a 0xf4c13b442d885a))) (q (q (w 0x67427343d187a2 0x162a406c48507a7 0xd1c1a4485f89e6 0xe3a430c1ff0693) (w 0x1154269420d841a 0x135c0ca846090c7 0x161c230486589a6 0x161e151848088c3)) (q (w 0x132a1fac3f50891 0x8d409344a7894e 0x20c1924867849e 0x10b2041c35506b2) (w 0xed2192c2630afa 0xc821dac5130ad2 0x226248848f0112 0xb4616d82d10879))))) (q (q (q (q (w 0x2192190c56f09ad 0x19822b4c5410b12 0x128c4314661897e 0x2196163839890c7) (w 0x602434c1fd0961 0x7da435c2290482 0x8a4436c22503f6 0x21c6153877890df)) (q (w 0xcd2439c2a70901 0x209a43ac399012e 0x8c42db48279056 0x21de13e83549057) (w 0x194243cc4c709ad 0x109c3f046518132 0x9ac21787848fc3 0x21f6165839890f7))) (q (q (w 0x1fa419a800b012e 0xf141e0827690ff 0x114417085aa8783 0xab42bb43c58892) (w 0x15de1cb83990626 0x93a2d5c8750729 0x90427348758462 0x1664247488188da)) (q (w 0x91c27348838b7a 0x91c3c9488588da 0xc7c0004793848a 0x1514331820d02d6) (w 0x19c41d0839f09ee 0x114c221862b0cca 0x12ec3354887887a 0x95618c82549113)))) (q (q (q (w 0xe741d288850c1d 0x21de18d8876910b 0x1e4c307488b8b82 0x22361ce83a509ca) (w 0x138a447c1ef0445 0x8cc245489188e2 0xf1413885aa8917 0xd042d5489388be)) (q (w 0xa8414a48958eba 0xaec2d5489785da 0x226e0cd817e9133 0x2276030805b0f91) (w 0x224a3eec0650fb9 0x7414148938582 0x15a2141c35706aa 0x11422b4c4d305ae))) (q (q (w 0xd241bf489f8e8a 0xe4a450c46710e2 0x1d741cc8393812e 0x62421f48a38582) (w 0x1504093845908fe 0x10a41848305094a 0x1994338867910a2 0x1d342c783f30c56)) (q (w 0x62633a85bb096e 0x13ca1eac26d07a9 0x1f543a844598396 0x1de2330c66f0cc2) (w 0xb7429b441b8836 0x215613c88548a6f 0x1f24452c2c505e1 0xb7c24047c9913a))))))) (q (q (q (q (q (q (w 0x21c41a48276914f 0x196c179434988ce 0xdfa146c28d0ebe 0x16a21bfc26b04e2) (w 0x229c3c245a985be 0x16a62d485528cb7 0x12123afc1f30451 0x15042ce48a788ce)) (q (w 0x19841ce88a28b3b 0xc92451c8270cd2 0xc962d184cb053e 0x17b2454c32d072d) (w 0x19841d8860f0206 0x20ba33ec66f0cfa 0x19417948ab855a 0x1f2444e87e2915b))) (q (q (w 0x12841ae834e8f93 0x9dc194809f10a2 0xbc417982bd050a 0x19cc33387c900ca) (w 0x19841d2860f073a 0xc342e588270cd2 0x19ba1a7c66f0cf2 0xd3c33b41898312)) (q (w 0x5fa0c4c66b0312 0x13dc224844b058a 0x21a7c467110a 0x104c2c5831f003e) (w 0x1194106816b082a 0x12040c68663084e 0x11bc21e844309ee 0x199417686c5055a)))) (q (q (q (w 0x19b41d084cd0c56 0x5ae33b83f308f2 0x77c1af80cd0135 0x1254194809f0942) (w 0xe14178828b091e 0x11bc21e8277055a 0x104c213848108a6 0x14940b58279050a)) (q (w 0x16f42b384b71006 0x19dc1f9876b0b76 0x19d44198189069e 0x19ec33986671112) (w 0x19b41d2860f0cd6 0x19841ce867d0cde 0x19ba04fc8270cd2 0x27e04f866107d2))) (q (q (w 0x5ae3d4850d0505 0x5aa0c4c22b049d 0x19c433c83090b82 0xe840b5c8270cca) (w 0xc6c3378661073e 0x103c336867b013e 0x14ec0df8188831b 0x123c218859b0906)) (q (w 0xfc427384a10f26 0x6341a78467107a 0x19841d2860f073a 0x19ec04f831b0cde) (w 0x19f441386690cda 0x172c13c88ac831b 0x1dac2ae830d06aa 0x634419834f0cf2))))) (q (q (q (q (w 0x198433e88270cd2 0x19ec04f831b0cde 0x11bc0ff418d8cda 0x10c4293420d84e2) (w 0x1284272888d0312 0x157c2ab853b064a 0x834362827906aa 0x11e41ce86650ce2)) (q (w 0xe841cf840f02d6 0x19b418d818d0cc2 0x19bc33e809f0cf6 0x20b5c8270cd2) (w 0x2042a28887056e 0xd5424a801d04f6 0x159c25b880306ae 0xfcc3b585bb0aba))) (q (q (w 0x63433b816b0cea 0x19f431586650ce2 0x19bc330839f0742 0x19b433d809f0636) (w 0x206330866f07d2 0x384145409f9146 0x5ac3ed862c82d7 0x19841ce8313072e)) (q (w 0x62604088270cd2 0x209c33487dd0cf1 0x121c0a9814c831b 0xcb413b842f084a) (w 0x5ac1cb828b00e2 0xaec17986730cce 0xbcc25e818d05da 0x204330839d0cde)))) (q (q (q (w 0x199c1fd88270cd2 0x12ec3358855013e 0x19bc25d87d50312 0x11ec2408678829b) (w 0x114c13c8413084e 0x14940b5843d05e6 0xfcc2dd85bd096e 0xe5c3ae82ad0cee)) (q (w 0x19a4330839d072a 0x53433a8081104e 0xe4c2bb416b8cf6 0xfcc2dd84b71006) (w 0xe740b5809f0cee 0x19a4040867d0cc2 0x19ec0a68675104e 0x195c13b40819046))) (q (q (w 0x5361388472813f 0xd5a0b5c28905e5 0xc6c1aa41898636 0xa1627c8212831b) (w 0x2262040c7830101 0x14842a242898772 0x12ac27241e383c6 0xade27d82128517)) (q (w 0x173215dc0990669 0x5dc1124325861a 0xb6419e87568653 0x3c607980f10322) (w 0x17320c8c3010d15 0x5e411442d98602 0xd3e0ae81b8867b 0xd7634583250d29)))))) (q (q (q (q (q (w 0x17ba1afc17d0451 0x41416c4385814e 0x13c21f8c6110727 0x1ddc43a43fb8382) (w 0xb5c23244258462 0x11ee0e08126885f 0x8a2255c0e70735 0x13e611284f783f6)) (q (w 0x1a3c008800d0f39 0x5e41124521800e 0x157e0e881b88a4f 0x162e1be81510379) (w 0x22522cdc1fb09c9 0x25c1ca45c18582 0xd041cb40978732 0x1d41794347868e))) (q (q (w 0x6460c885cc872b 0x15661c7855906a9 0x1e722e5c02b0729 0xb22307c0e301be) (w 0x18ae228844b05be 0x14822cec59d094d 0x19c0dd45218d1e 0x198621181508c5b)) (q (w 0x198e11080e30301 0x199611280950441 0x10fa333c591072d 0x744242466988a6) (w 0x19c628e81a68cdf 0x48a339c1fb0495 0xc0c2ec46758122 0x19f60bb886e8cef)))) (q (q (q (w 0x1d76090811f0379 0x160e12d825d0b05 0x93a3bbc0750fc5 0x226c2244783845e) (w 0x974177479388a2 0x4f43ff42ef84b6 0x1f560e385ce8f93 0x6923eec8030925)) (q (w 0xab422148238a3a 0x21462408722904f 0x11da42ac299082d 0x70c43a48858342) (w 0x1ccc40b873a910f 0x19e635685e10cf2 0x205e07080930201 0x222606983c70731))) (q (q (w 0x223605e80b70f01 0xe62435c86b0445 0x225642783350686 0x2266001800b0185) (w 0xcd22cac15d0b29 0x70c2ea489b8686 0x9dc1958666913b 0x1e1415182f28657)) (q (w 0xefc1a286668f0b 0x6921a2c51704da 0x14408043bf8276 0x59c1f9843e9147) (w 0x22c615187bc915f 0x22ce055810b0c81 0x124245ac2a10f79 0xb7c22848b787e6))))) (q (q (q (q (w 0xa4c01648b98896 0x6460c886848527 0x22ee39d880b0c49 0x112a45ec2390c39) (w 0x3dc1eb446b88d6 0x221411248bf87de 0x151a442c8b90896 0x2306393800d000e)) (q (w 0x340038121036d 0x34003811f0272 0x10c42b48c38272 0xf6a42bc1b9036e) (w 0xc042e748c58636 0x139c34c469d8d3a 0x892463c39d074e 0x4446148c981c6))) (q (q (w 0x138c1a584b09187 0x402466c4e71197 0xe6a467c0a701be 0xfe431548d18132) (w 0x11b4465888091a7 0x36c258446d8482 0x19be238866e81b7 0x211e0b688470449)) (q (w 0x1e3206dc0db095d 0xe9431444af8602 0x37c3c446298746 0x173a3c6c6a301c6) (w 0x185a2e7c109061a 0xbfc382488185fe 0xe9430948cb8db2 0xbfc2f048d58d46)))) (q (q (q (w 0xe6c3c882ca91af 0xf6e1d183da8f23 0x40246cc0e70449 0x1dc08048db8cea) (w 0x237e18085de91bb 0x1b64470c3010bad 0x186c1d8870891c7 0x32437246298c52)) (q (w 0x179425185e291cb 0x23a61f9869091cf 0x882170c2e108e5 0x5e431548eb847a) (w 0x9e01387648c57 0x1c4a476c06f0379 0x175233bc6db0cee 0x235c2e948ef8602))) (q (q (w 0x19de33b84af895e 0xf5e135826d07ad 0x13923ebc6290fad 0x11aa170c4e305c2) (w 0x7a4008883302e2 0xb5431d417183e2 0x11fc26a84d3031e 0x7c6214847e831f)) (q (w 0x212c41e446b838a 0xacc1c644d388ce 0xf5e1eb83ee8c77 0x10fa425c0dd072d) (w 0x1d642df48d782ce 0x12fc2fc475987e6 0xdbc2fe48f18bde 0x384072811e91e7))))))))) (q (q (q (q (q (q (q (q (w 0x23ce47985f891eb 0x6da47bc4bf0f01 0x23da47cc1bb008a 0x1e1247dc0e301be) (w 0x2e4080478584d6 0x23f616682f08173 0x6cc11448ff84d6 0x240605b81ed0202)) (q (w 0x88c11281770ce9 0x12b625682769207 0x241605380ad0f39 0x22ca1fcc40707f1) (w 0x304446490786a2 0x198601586608183 0x241229bc25d0a6d 0x12a4429488d815e))) (q (q (w 0x214e05b83848953 0x6222e4c0110b91 0xf8c43b418987c2 0x11b6099846c90ef) (w 0x1fa22c6c0130b19 0x95c19149058f2a 0x222e1f1888a8647 0x194a1a2c2750689)) (q (w 0x100c22e465384d6 0x15661f0855888bb 0x19323e4c1170f91 0x1e5443f464d8802) (w 0x112c02682c890ff 0x4e42e449098892 0x6361f0818c8b93 0x18e21f0c00b0cf9)))) (q (q (q (w 0x8bc2db463987c6 0x21a624d88688cfb 0x242e02583910599 0x1d5a486c39d072d) (w 0xc3cd490f832a 0x7e00f813e8f37 0x244637383010bc9 0x244e2e383010c2d)) (q (w 0x6dc47c819b0305 0x2456103810091f3 0x1cc248bc3010bb9 0x53a48cc6e704fa) (w 0x121248dc12f097a 0x23fc3de491d91f2 0x134178491f872a 0x248e02488569243))) (q (q (w 0x5fa492c0b70241 0x112c493c449009a 0x1340cb817e9253 0x5aa1fac7bb07ea) (w 0x9ec18a47bb80e2 0x2f43ae42818502 0x1cc3fb4315816e 0x112c45c84769257)) (q (w 0x24b6008875c88ef 0x24be0a480bd0411 0x1bda498c0b70201 0xacc22148099012) (w 0x52441b88049267 0x24de2388484926b 0x88a49cc1430411 0xc6c247493b811e))))) (q (q (q (q (w 0x10ce2198486927b 0x36e23880db1121 0x1ca639384a30e51 0x443c384a31181) (w 0x1ca63948007001a 0x1c00680110249 0x79c2e44891880e 0x24fe008811e9183)) (q (w 0x250639d84a30e71 0x250e31383a70e0d 0x2112285c50b0a59 0x96c176452d87e6) (w 0x6bc1784897912e 0x3a44688222928b 0x251e06e839891a3 0x6e2427c2c7109d))) (q (q (w 0x8fc460494983ae 0x6f211fc229044a 0x7bc110494b80be 0x25361c083ee83df) (w 0xb84466814d0961 0xb860f68220829b 0x253e0a6819f1199 0x14aa486c3131219)) (q (w 0x1dfc295480f901e 0x10c4243477f87d6 0x215e074885692a3 0x88a4a9c36f0ea1) (w 0x15341744955847a 0x12d430449578ed6 0x8e4127486390c6 0x71c08685c492b3)))) (q (q (q (w 0x218c2da853b12b2 0x20b24adc0ab073a 0x6e40ae8441055a 0x160403a8959037e) (w 0x16d42d685ed0a76 0x11541ce886312b6 0xf3414686408b03 0x18142c085e7077a)) (q (w 0x1dc443d86070156 0xeec13b860b050e 0x12ec32083b70772 0xa1e05585f50c02) (w 0x17c42c6875f0981 0x70c3ad815d02ce 0x17b42c285c50472 0x14403a807100ca))) (q (q (w 0x16c2146c6050c16 0x171422a8239039a 0xa343c2810d0c0e 0xe4416082c30c0a) (w 0xef42f38287073a 0x17d430083b704ee 0x2ac1dd860b0772 0x181c22a8604850f)) (q (w 0x13642298481089e 0x93c0ae85330f46 0x171411c81c30eb6 0x17b4151805100ca) (w 0xa1c41682ed05e2 0x9dc1de85e7073a 0xee42fa8601076e 0xa1e05583bb0c16)))))) (q (q (q (q (q (w 0xa1e143835111e1 0xa1e143890711e1 0xa362fb83e511e1 0x2f42c24287850e) (w 0xad42724351816e 0x440038120856b 0x1ee03d80f28773 0x3ce204840b0901)) (q (w 0xf3636d82b30df5 0x1a4a26dc4db07dd 0x14a2299c67f02ce 0x16062b58789074a) (w 0x3400880070f11 0x1c2a145b18e1a 0x180638d800d0022 0x93a320c82309d9))) (q (q (w 0x10140934771838a 0x218e03189489047 0x1352142c2850719 0xea42a048f18326) (w 0x11fc182890e92b3 0x25760ae844092b7 0x15124afc47d09a9 0x11424b0c3ad0752)) (q (w 0xeb44ac4963858e 0x69c00c814092b3 0x12942654019834a 0x13ca0a0c95b06e6) (w 0x25960e2824f045a 0x1d2a4b3c0d50f01 0x143c3a88019067e 0x1514278851d06e6)))) (q (q (q (w 0x59c4b2822d09da 0x5744134019849e 0x211400f8414904f 0x5ec0dc401f8852) (w 0x25a62c9843e92cb 0x18624b5c2c1012d 0x5741df496d8762 0x1cc0a481ba877f)) (q (w 0x16b443c875092df 0xbec27989610e9a 0x8a4413839890f3 0x127c223839a904f) (w 0x142423043318662 0xade15b84ec888f 0x11860ea81d10f4d 0x20ea24fc7e109a9))) (q (q (w 0x9c4144450980ea 0x1f8618186d68513 0x91e12282470f4d 0x1e9a4b8c4df0909) (w 0x73c0e982470516 0xa2e0e2882a848f 0x227e160889f0f25 0x135a4b9c10b0bf1)) (q (w 0x12e434349758746 0x25b6081896c92ef 0x203a4bcc95908f5 0x17e44bb86f712da) (w 0x1be411886eb0156 0x2140f2496d8d3e 0x1252042c213041e 0xe4407641e587e6))))) (q (q (q (q (w 0x824080817101ee 0x11840d681af09a6 0x30425e86ef03aa 0x1124453868702f6) (w 0x1a1c1fc84670fde 0x20b417286d682e3 0x10f409d82ad0eb2 0x12dc1f9845311f2)) (q (w 0x121437886f30b76 0x40c30c867d037e 0x12f440881710bf2 0x25b405586870d3e) (w 0x2a43c041718dea 0x7c4182846288c3 0x1d342db858f045a 0x1a7c31f86ed105b))) (q (q (w 0x7343f648f98872 0x2ac25e86f111f2 0x1fb634384cd0dd6 0x1bdc1b987fb048d) (w 0xc340a0895b0baa 0x19f42db86190612 0x18fc37686b5037e 0x5063a685a30b1e)) (q (w 0x138c1b984a10e9d 0x8ac184845312b6 0x163c21485b703e2 0xd3c04242478e9a) (w 0x7c36b83f300ce 0x141c2ea851505fe 0x1bb40e581cd049a 0x13b427d866b0c7e)))) (q (q (q (w 0x1a7c05585bd0a4a 0x10a40a082470dd6 0x18fc37686b50de2 0x1a7c33586eb0156) (w 0x1a1c3f686f3097a 0x7e335817112da 0x2163d3819d01b5 0x18fc376882d0de1)) (q (w 0x20cc49387ee8283 0x119c0d1813312ee 0x1de20b8c01f12da 0x66406d424782ae) (w 0x1fbc224804d02fe 0x68c0b889771066 0x5c64b68467003e 0x1584109884d0719))) (q (q (w 0x8bc12785310ea6 0xf4437486310c32 0xe7435b86ef0b22 0x229c23381bf03ea) (w 0x25b4055869f09a6 0x119c1fa88a682ff 0x2142188778869f 0x5fc45381a3069e)) (q (w 0x2164b6801f02e2 0x1bac05581410d3d 0x7144b68439099a 0x1fd400f80850dea) (w 0x50642f8464810b 0xb4c40385b7045a 0xfcc46b844308a6 0x1bb423c89770dee))))))) (q (q (q (q (q (q (w 0x1bc40b384cd0c7e 0x1a7c05585bb096e 0xc14184801882e3 0x168c0b886f5038a) (w 0x1bb435a874d0a62 0x1a7c37580ab0c7e 0x25b404287f50de6 0x12dc2214019803e)) (q (w 0x6200fc3f30b76 0xa6c265401992e6 0x20e41f740858826 0x5fe18d881e82e3) (w 0x92a14dc36f07d5 0xd3e11182290332 0xfd6129825706b5 0xdf211dc50b0475))) (q (q (w 0x8e430b443180da 0x142e0bc894a88cb 0x244228ac0730379 0x158614d89130762) (w 0x178a01ac2ab0069 0x16da155c6e50602 0x73c0dc4631837e 0x50c0dd41cf82da)) (q (w 0x7142db41d383a6 0x4e400683b88cd7 0x1fb60e288668773 0xa6e14d83a51225) (w 0x93c3fac1c30b99 0x20b6163844e900f 0x175a426c1d900f9 0x11ea42fc5e50746)))) (q (q (q (w 0xeac2a248678a82 0xa6404143af875e 0x189445386228107 0x101420084ca91f3) (w 0x252e27983ae924f 0x25524adc0d912cd 0xc3a4b3c00d1182 0x2582187c5130aa2)) (q (w 0x7644a8451385f6 0xe3412a838a8aa3 0x1ebe18d87ae84ab 0x15aa20cc27d0831) (w 0x254600680070022 0x15524b6c1671265 0x25ce00680070022 0x25de39b83a30e05))) (q (q (w 0x92449bc19d126d 0x129e21584a692f7 0x25f60ab81970771 0x1cca46fc8df0dc1) (w 0x1ab24bfc6ad02ce 0x22bc31047d58faa 0x25ce3918972915f 0x26062fb83010b89)) (q (w 0x260e1f387d70ea1 0x261630b83b10dcd 0x261e1f583a31221 0x217a4c4c0d10449) (w 0xcfc2ce485f861a 0x1d3c18482d50b4a 0x16763a885bd0852 0xaea494c4671251))))) (q (q (q (q (w 0xf1c4258223068a 0xbfc4c242bb81ba 0x59c39b434587d6 0x1d2c38d43c78d62) (w 0x79c4b988c10e52 0x1784473874a8e37 0x1c49f48e78eaa 0x185a49fc00d0272)) (q (w 0x13924c5c6d9074a 0x7f40fc498d8ff6 0x235646a86a0931f 0x1e4a4c8c02b029d) (w 0x250445b49938582 0x15da4cac7390e66 0xd1445d457787e6 0x11421a2c74d0ada))) (q (q (w 0x187c4a848bb8242 0x265e03584ae92a3 0x23ca4ccc4a30e9d 0xb74485499b897e) (w 0xd4605783509217 0x194a411c1171045 0x24449d426784ce 0x36e09980da8123)) (q (w 0x111a329c0df1201 0x100c0a044478806 0xaee12182ba8283 0x1582480c3e312ad) (w 0xf8c31d43dd87ba 0x9561f182548ac3 0x521f1c0471129 0x2f4492463b861a)))) (q (q (q (w 0x1b7c472874a924b 0x2654396493b8dc6 0x239e18688e692af 0xcd41a1827110f9) (w 0x169447343438f22 0x1b440c686b490fb 0x7c438248e784a6 0x26760cd83b8932b)) (q (w 0x16043c088c50a8d 0x38c06383e70f62 0x189c4578622918b 0x1d5e2528756915f) (w 0xf8a4cfc13b0411 0x200c21d43e38016 0x1234221443b8ac6 0x25fc0e385de891b))) (q (q (w 0xe9c30941c782ce 0x246c10449a18d42 0x1f5c407491b83f6 0x212a4d1c7150e2e) (w 0x9f4380484b8626 0x1ad24d2c3590312 0x7b409143f587ea 0x1a7c1b786a2934f)) (q (w 0x1cc448c87588d3f 0x26a639e86f90e6e 0x1be24d5c06d1149 0x63a4d6c71706de) (w 0x2654380418f88ba 0x1e9c1b785b0932b 0x1bd41b787128b63 0x21f643e85bc935f)))))) (q (q (q (q (q (w 0x1ab435489990d5d 0x1644b249b18d62 0x3643b0834492cb 0x2dc329820881b3) (w 0x18c257434583da 0x1d2a257c1010f4a 0x182c30186090946 0x1992329c5a30c0e)) (q (w 0x1d3432946658342 0x12fc25c83e711e6 0xd143db85548ca7 0x4244cb81008e97) (w 0x150c4cc87869367 0x16c49049998a8e 0x8ac49d80d9044a 0x19ac43e82ff0b46))) (q (q (w 0xefc170405b8e9a 0x19ac28e822b0412 0x7b404081c509da 0x194c02d89990152) (w 0x11ec2db405b8102 0x1d444b08959046e 0xb86265842b01b3 0x1cb44a0874d0b46)) (q (w 0x195436687210e76 0x87a02dc08100b6 0x6fc38d85b70456 0x1f3c3b08431039e) (w 0xbfc2d180591276 0x87e0bb874d10fa 0x3121dfc7eb1109 0xa841528601013a)))) (q (q (q (w 0xbcc13c87bd0f8e 0x19c09d8143039e 0x168c292893b0412 0x1d342de887d05fe) (w 0x266425f80a903da 0x87e329805b043e 0x1894382884b1105 0x202c15783f3073a)) (q (w 0xa9639687330ea2 0x15521dfc177077d 0x5e422584770cca 0x250439c82a5077e) (w 0x20cc02d821f0e76 0x87e25f89ae80b7 0x2024214845d0b85 0x26b431f86b50de2))) (q (q (w 0xdcc1b783e7097e 0xf9c02d821f06ea 0x12fc00c405b8972 0x173c356421f86de) (w 0x20ac251895e854b 0xefe398872f0462 0x49c22c822d0b6d 0x1d3c19f85410a8a)) (q (w 0xefc21487410e86 0x14941828309124e 0x16f43a885a30b5a 0xefe02d89b10e9a) (w 0x135432681930b6d 0x16b41d683a90996 0x19543a6880f0b46 0x1ce44a0872d0d9a))))) (q (q (q (q (w 0x25d21d6c73b0462 0xeb2218c3a30ade 0x87c02d89b1077e 0x259a02dc4b900b6) (w 0x1d721d6c2250482 0x5cc4b343bf8b06 0x114c2744173875a 0x12841ce822b08d6)) (q (w 0x1d3c3a885b70b1e 0x180c0e283ad8e9a 0xd8222ec05b0102 0xd860808057008a) (w 0x11761f3899b08b9 0x11de0ae822b0eb5 0x18ea274c2290446 0x1444cb84e903da))) (q (q (w 0x71405781010212 0x7b4090456f8102 0x11722e1c2250446 0x15be071845d8ade) (w 0x173e06884bf1189 0x150a31dc4b901be 0x15bc31d80e9075a 0x2040e2805b08ba)) (q (w 0x118605a8460875b 0xeb41b788fb08b9 0x26ca22ec607075b 0x1e2a22ec45d015e) (w 0x404084805106ee 0x181c05482090276 0x4c0f685c30456 0xeb4040845d0aaa)))) (q (q (q (w 0x38c06f855488bb 0xeb61d6845d0adf 0x243a22ec7c30cd5 0xc143a087430806) (w 0x19ac2c7852508d6 0x18ee214874d0b7a 0xdcc2ce84a50e9d 0x11ac3a0863b0806)) (q (w 0x16f42c785250612 0x20426684290e9a 0x117408287548c77 0x2041d6805b0c76) (w 0x18ee1ab801888bb 0x181a329c1030c0d 0x19f41bb86658212 0x194e35686530c4a))) (q (q (w 0x1d4407080cd0ed1 0x194c04046cd843e 0x6d21d6c45d075a 0x8a411582010c62) (w 0x6d600781771206 0x9e42ce83950dbd 0x249c1fa83590312 0x1dac17f85a30aba)) (q (w 0x1ee41ab43f58e9a 0xfd42ae839d0bf6 0x64266876b0ea2 0x28c05788f3036a) (w 0xf9c03481010a3e 0x1d420dac3ad00b6 0x18821fac2ff1316 0x4ec0df87c70cfa)))))))) (q (q (q (q (q (q (q (w 0x13413c81bd0372 0x235403682f105e6 0x16f429283e707ea 0x6540f8406d8ea2) (w 0x151422c84f30b6e 0x1d043a1874f067e 0x16f4292858f0852 0xfd63a685a3124e)) (q (w 0x1b222cc17b12c5 0x38c06780e5043e 0xc1418483f480db 0x1b41d643058ea2) (w 0x24e4008406d836a 0x170c23089550482 0x1adc2fc86ef03da 0xdbc25f81b58f02))) (q (q (w 0xc244a543f5860a 0x72e2db87510396 0x72c1b784bf0de1 0x170c11582430c42) (w 0x1b1c38c85430026 0xc121fac3f50c9e 0x28c3d2445d843e 0x19c179827906b2)) (q (w 0xbfc2ae87550dbe 0x1b7a230c0190ed6 0x118405d82ff0f4a 0xfd422e8543043e) (w 0x16e03683ad00b6 0x2ee0bc81ed0451 0xbc4156876f0ab1 0x24c3fd884087eb)))) (q (q (q (w 0x11861b781ed0412 0x150c182836f11ed 0x16c03680df060b 0xfd425c87be8ab3) (w 0xbfc3aa86df00ce 0x16c10f80c70e02 0xeb42ac845d0de2 0x18843e181ca8ca7)) (q (w 0xc1410f865301ae 0x1c64363864f00b6 0x12fc2ac806d08ba 0x1b612185c280b7) (w 0x9e413e83950dc5 0x28c37a89af06b2 0x1dac080851f0aba 0x35e39683e700d2))) (q (q (w 0x35c2aa80b7095d 0x1ea06bc05b075a 0x8bc3a6867d0a06 0x1da430381090bc2) (w 0x33c07286ad0c4a 0x1b3203dc0c701c6 0x35c03d855501be 0x1a428f405b80b6)) (q (w 0x35e05b87a480f7 0x155c13c83590bf1 0x23cc1f5856d05e6 0x1ac08080a3015e) (w 0x42447741cb87ce 0x1d441b788f30dae 0x1dba0e5c3e70396 0x157430b818d00d6))))) (q (q (q (q (w 0x189c1b7876b1116 0xc161d286210c32 0x1ac08080af0bf5 0x175c0848360875b) (w 0x1b644d283010146 0xdbc3b5855d075a 0x18a418286e90e0e 0x72e1f384b90396)) (q (w 0x9e4304818d0bf1 0x23cc2de855b05e6 0xd861f3806b0206 0x12c401f834d01f5) (w 0x1394112822303fa 0x1d444c3839d0486 0x72a01fc74d0ada 0x41401f84b906c2))) (q (q (w 0x12e40e5810311e6 0x72c08185fb07ce 0xb5c0f1403f897e 0x10ec40d8491063e) (w 0x16642dd89ad1012 0x1bdc37686b50b7a 0x72e026874481f7 0x1f202cc0591291)) (q (w 0xfcc07d40338066 0xdd437886f300fb 0x1f5c3a8836f06e6 0x254c3c040fb87ce) (w 0x1bda1a6c3e70b02 0x1f5c07d875106de 0xf9c1a681ed10d6 0xa640f143618416)))) (q (q (q (w 0xc6c1aa807f092a 0x1cf4398878707e6 0xe7c1d089770df2 0x1d4415788e7124e) (w 0x16642d2876b0aba 0xe8c03e43ad8b7a 0x26b437886f70de6 0xeb41b7837306ea)) (q (w 0xc6c0f2407d87ce 0x1b4c0ef854303cb 0x21ac00986b70d96 0x82c1b0807d00da) (w 0xfc2de8599097e 0xa6443385b686c3 0x170c18d83550456 0x1b5437c873d0cba))) (q (q (w 0x239c493839f0742 0x1dac2ae8751055e 0x15a21d6c5bd0b4a 0x1bb4404843b8746) (w 0xdcc1ba89ad0d6a 0x2041f383ad06de 0x23e21d6c74d0b5a 0x1d441d285b7037e)) (q (w 0x16dc084889c88bb 0x8ac22e836f11e6 0x112412e806d0b86 0xd8421c83ad08ce) (w 0x204419805b08f2 0xd861f3803f097e 0x8a4228825d0245 0x1b121d6c0bb02f2)))))) (q (q (q (q (q (w 0x185c0ea814302b6 0x18844aa888b12a2 0x8340f686190c4e 0x1d441ce8581074a) (w 0x82c03e866f07ce 0xfc419805b075a 0x21a44c6415b86c2 0x1b412182690446)) (q (w 0x20cc1d6807d02b6 0x1b61b0820b007e 0x1b40adc36f0369 0xd841d6820b00fa) (w 0x12e425f803f1066 0x169425182e080db 0x9b42a9407d8b7a 0x1c24435846703fe))) (q (q (w 0xdbc3a8839d00fa 0x16c33684bf0dd2 0x1bfc32186fd0d72 0xfc294870103da) (w 0x78a0ffc06d0e0e 0xea426584910856 0x2a410441e38946 0x255400885fb0286)) (q (w 0xb440f187090cde 0x1bf435c820b0ea2 0xfcc0f6807f0dfe 0x12dc2de85990b4a) (w 0x1ba20f1c7010b76 0x1c0c0f1836f097e 0x20cc38381ff075a 0x1b401f852900b6)))) (q (q (q (w 0xab417a403f8972 0x63400f82791232 0xf1c39e89770e62 0x17da036c76b0aba) (w 0x21dc30b81e38206 0x1884081860283ff 0x9e410686c503fe 0x40c30441ff831a)) (q (w 0x7fc17ac62705c3 0x1dac1d2839d0aba 0xdbc157875100da 0x16c01f80810032) (w 0x6541c382b680db 0xfcc46b84430282 0x1cf44bb865d0e62 0x16ec25b86b1078e))) (q (q (w 0x7fe3a883a1055e 0xa02036c4bf00d9 0x6241ac83570cb2 0x20cc41f81008503) (w 0x624140872e86c3 0xa0405183608503 0x15742d283a1124e 0xe43b585bd0ea2)) (q (w 0x1b425f801906de 0x28c3da406d807e 0x16941d089270502 0x1dac2de87510aba) (w 0x1ec00c836f0072 0x18ca01cc06d007e 0x1b608c811b042a 0xe203dc1c30ee5))))) (q (q (q (q (w 0xd8c3bc40398972 0x1d442d2839d107a 0x140405242818b7a 0x63400e82990f52) (w 0x239c00ec9270312 0x181403d85c4814b 0x1fbc0cc80da80f7 0x8c421843619252)) (q (w 0x40c2c243638946 0xb7c2a9434d869a 0x1b14176826b04e6 0xbd403f801c870f) (w 0xe941d088e7069a 0x1d442d1855d073e 0x641b7874d0ed6 0x1e1a00ec03f0072))) (q (q (w 0xe631a854706c6 0xbd63a685ad0875 0x7625c84bf0039 0x7e40fe81fb09d5) (w 0xbb413e86d883f7 0x120421388b10826 0x10fc15684530e02 0x12dc0b383f3003e)) (q (w 0x16f42dd87030a4a 0x1ae403e87090502 0x1a8438086430dfa 0x19321a6c36f0e0e) (w 0x20ac26584d50326 0x168c1d484a30462 0x1d4416a874d0b5a 0xc2c2a0882286c7)))) (q (q (q (w 0x16432685d7082a 0xc5c21f815d02c6 0x7ec24a849108a6 0x190c37e86b903be) (w 0x12dc2de85990a4a 0x1c1c1f986a10b76 0x9f41c386d880b3 0x82409d875904f2)) (q (w 0x1c0c2fd8059015e 0xb541b187090502 0x190c35c8751073a 0xdbc38386a10e02) (w 0x641a680810a52 0x50c0db405980b6 0xa5436c41fb83aa 0x1d6413682cd04fa))) (q (q (w 0x26c09d8333041a 0x440f4809d0412 0x1c0c2fd80a903f6 0x1c2433782810306) (w 0x1aec3a88363073a 0x1c0437f86430d72 0x641b787070d42 0xd3404080590016)) (q (w 0xfc00e805b0032 0x14fc0414011897e 0x20ac1d4847b01b2 0x1dac2ae836f0ea2) (w 0x4625c8010803b 0x170c026800b1129 0x170a01fc51711b2 0xb1c44a40838652))))))) (q (q (q (q (q (q (w 0x27605d83ad0137 0x21e2054c0ff0629 0x128c47286d10cb2 0x1b4432c80d88177) (w 0x2ec2658493053e 0x168c49385bd0b32 0x3663a685b70382 0x1be40f4c91906a9)) (q (w 0x8a411581df01b2 0x1574161804d044a 0x1f43c340d98ed6 0x150c08a82510a8e) (w 0x249c189865101b2 0xe742d183970732 0x36604087510e9a 0x11c02686310371))) (q (q (w 0x132a161c00b112a 0x7b42104329893e 0x133c39a85470882 0x12dc0df83290946) (w 0x16ec2db85a30b5a 0xe6415687510e9a 0x145c041822b00b6 0x209a199c7fb0022)) (q (w 0x7b41f9839d096e 0x1cf439b87510b76 0xb0c19987870e62 0x145c06c80830456) (w 0x2c04d40d98022 0x94403e85468137 0xcce2978543022a 0x53c0aa87fd0905)))) (q (q (q (w 0xe6404984450412 0x128c190839d072e 0x2ea190c1ed0452 0x7041cc83290582) (w 0xe742d185ad037e 0x1c943a8874d0b6e 0x2ee04083330642 0xe6418982c103d1)) (q (w 0x1dac1ce855d072e 0x26c05d86f90ea2 0x36404e803f0456 0x12fc008883300b6) (w 0x135c4bc85b68137 0x1ad437688090456 0xf9c4d6803f0c7e 0x1d342d6837506de))) (q (q (w 0x894022851e813b 0x20425f809c8177 0x220a04ec09b0022 0x203c1f9839d0f72) (w 0x1bc437b88090de6 0x20c11584bf135a 0x4428b83e7013a 0x258a04dc09b06de)) (q (w 0x26c04e83ad02f2 0x17e204dc0111066 0x40405180af06ae 0x21aa04ec55d008e) (w 0xc4c04e40d98246 0x178c0198608813b 0x47412c87568067 0xa5c01984950926))))) (q (q (q (q (w 0x70c04e832704ee 0x77c2db81bf0382 0x10411282290456 0x3640b98047009a) (w 0x1e6449383130ca2 0x16641cb8399041a 0x16f41ce82d50b46 0x145c3a8874d0ed6)) (q (w 0x16c008809b0102 0xce04d805b0502 0x2241f988a70de5 0x166426383fb07be) (w 0x8ac2db85bd037e 0x1bc431f86f70dda 0xdcc1b78383007e 0x440198081097e))) (q (q (w 0x25c2019c05b0136 0x8ac1ce8539037e 0x55423081288083 0x6fc24388c3036a) (w 0x8ac161823d0b6e 0x20c0208799097e 0x26c019866f0a2e 0xb0c0ad805b0022)) (q (w 0xcc041822b097e 0xce00885170136 0x10613a826d0b51 0x2c023851f066a) (w 0x46c03e408380b6 0x7c39b4089903e 0x21d204dc089078e 0x193c354873112f2)))) (q (q (q (w 0x1cf432c801c813b 0xa6404e809b0d5e 0x1d4400c835504a6 0x16643b5855d0a62) (w 0x1d342d189270b7a 0x26e1998786803b 0xab4041801d065e 0xe741cb83990626)) (q (w 0xcc04083830ea2 0x224372401d8022 0x94c14c809d04fa 0xc4c16083551232) (w 0xe7449383970732 0x14c42d1855d0b32 0x1d343b585bd0ea2 0x26a041c0810032))) (q (q (w 0xe5c1cc832f058e 0x20400e80830ff6 0xcc10f80110066 0x13cc47885b6803b) (w 0x47412c8961046e 0xe5c14f83131106 0x16b41ce84cb124e 0x128c3a687510b46)) (q (w 0x4ec42a89588107 0x5740b181b7024e 0x133c26282ad0882 0x12dc1ce83290732) (w 0x6fc2d185ad0a4a 0x1d342de85bb0ea2 0x196439a82311056 0x1abc39787250da2)))))) (q (q (q (q (w 0x58c0a040898106 0xe641568443087a 0xfcc25b839d05aa 0x1ac439b85bb0ea2) (w 0x224398865d0e7a 0x43c155408988f2 0x189c1cc86090582 0x20c3a8880b073a)) (q (w 0x7a400c40838112 0xb1c1608787065e 0xe741cb83990626 0x20c3b587510aba) (w 0x44019801d0112 0xcc10f401d80b6 0x15dc302401d803a 0x18ea041c6030c12))) (q (q (w 0x922044c0a3016a 0x11c448d83b501de 0xcd427084e5066e 0x26e1ce84cd07ee) (w 0x27c0a787fd0865 0x26c04c832d0412 0x641aa82530532 0x1e6416a8383097e)) (q (w 0x166a04dc313073a 0x22404d409d83fa 0xe741cb83130106 0x4428b8751124e) (w 0x1dac2ae874d0b46 0x16ec25b85bd0b32 0x16c00e883306c2 0x20e019821f0066)))) (q (q (w 0x28c3da87a50595 0xe64106831306ae 0x1d442ae839d072e 0x641b7876b0502) (w 0x16c041801d097e 0xbb2008c0330022 0x12e4008401d8b0e 0x14a415787868023)) (q (w 0x3ec37b403381be 0xcc1b7895b0dd2 0x38c1058011097e 0x1f438440338022) (w 0x249c35c87010e0e 0x87c3a685a303fe 0x11e4019808100da 0x1b600880c700b6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,8486326517309591265374),(10,657604719695413264),(12,14362820694),(14,1085497266461556937),(15,4243233078744483184682),(19,8670811983991209574535),(25,41875590789774393364521017345967923294),(26,1049431081818857606),(28,41875590670906759199194813887519875160),(31,599229175598801197092744413318),(32,9298244509318107537611),(44,329431550906442437118573677635545999327322),(45,8855473083909187313758),(54,41875590789774393364502997999656116318),(61,91282533141757310917795854),(64,11677712430),(66,113652235435006656753975369),(72,103366643605651),(75,120960977551507),(78,139102986346675),(82,511841509254784251382975450388703524519954),(84,873798944769106058),(85,1835103),(92,118207835955342),(93,7932946731241672229003),(96,100615448510550),(100,1135020363647705166),(107,932345739924947091),(109,1139543762806472877),(120,386577386038335464568851321846794119520282),(121,1974501),(138,80273610948643),(143,873790146729820294),(144,873792345753075846),(145,873796743799586950),(146,124804368777350),(147,222108060057634),(148,873791246241448070),(149,873797843311214726),(156,107214464712872),(159,161631296610310),(160,4575296993366718644258),(162,139103322202328),(166,76473487395749536770457772),(167,1035923583082487942),(168,1035927981128999046),(176,32342455320769489149247494),(181,113812943519879),(184,1103514964714029236),(191,13651153627726515724338),(192,1053937981860438154),(193,1053944578930204810),(194,1053944579064422538),(196,12618090910408166268950),(198,12618090910408166268998),(199,4237642504136466491769223306672095225784582178),(200,123159128227984),(227,594281947880267333963476230187),(229,13892935819),(231,842269349196734606),(233,824254950418817166),(241,13825712206),(242,111829881547431942942285874),(247,1094478076094898346),(248,1657386792527913008),(250,132506990731465),(251,1089971177462849682),(252,1089973376486105234),(253,1085468127255675049),(262,1139543762806735053),(266,423370803921633306),(271,102266863099993),(285,37480390031619712386088988),(287,68915671624569631903293594),(291,1139543212647915689),(296,80273610948675),(298,57491443542417847953778846112267059206),(305,14499591248083033849922),(307,1035948325181448397),(321,6937391252185562137352696987500616),(322,232760536037143348928926007322),(323,14832304223),(324,8929237562002467578061),(325,563012082136997935),(326,13825671263),(329,4665484109443757495728421985124487),(330,8486466158039662133442),(333,871572053092650589607825203287),(338,1080966175418753082),(341,1089984369185931361),(343,68725987041368),(346,139104597278893),(347,423371354281426970),(348,1058466323049865370),(349,9335142492817742848157),(351,1139539913039519898),(356,981897982156300426),(357,1053955576194228362),(358,1053962173263995018),(360,1630361895557636173),(364,100065222598735),(368,16241631346),(373,8633918497494601515146),(375,13893132430),(378,170160459538300462135884579123056339386434),(386,4908912641185062877109027462684763),(391,277328795044819874247185285136),(394,7158160955548516860042),(398,8412728726838417309849),(401,282280555275775397087943393298),(402,100065222729825),(405,626471110534645705914879328410),(408,604188190085763263703031169171),(410,1089988771796639890),(414,1058448728716075162),(417,599233709255209296722970951818),(418,102816619552915),(419,120411087610010),(420,76473450479740094625972418),(422,2698718239443644158809084823168039965170524207),(423,9298001285247925452954),(424,12282159242),(425,131953073455153),(430,131956429209744),(431,1058448728715903115),(432,76473487400253688703828142),(433,2535585957798913387270382025138210),(434,986406529451376782),(436,1711436585663037499),(443,131951059410991),(444,119861130412127),(445,16174096433),(446,96218677321870),(447,123159866687693),(450,12215050387),(451,8892384612299277197510),(457,100066095013967),(458,13893157039),(470,581900129672843494267743715462),(471,123314123386407213708361757),(476,1026919682631098536),(479,7637740256724423622790),(480,8412710713539151020189),(482,9298240006267967611082),(484,9335079445721964413122),(486,8265123242997524987979),(488,9335079443521531822237),(489,1139540462862213293),(490,8265136760399987286172),(491,9298172442927036965020),(493,4612122917624928157722),(494,106394770212927811797917783),(496,8929066404873044705419),(497,73148092724462484783751307),(504,100062068334620),(506,62567150450249943745183770),(508,1859767),(524,13208332681419566997542),(525,1139543212648358115),(527,15637995687),(530,562982392235900954),(534,113652309221987349571502152),(535,1639378441600868396),(538,131957033582792),(539,128108541313192),(547,4132561623149539852322),(556,1058470171944280203),(559,76171182131347190535807180),(561,37480722275698114281439266),(562,927827293534535741),(565,1657386792527913007),(566,1139543762403811501),(569,1080994218401956012),(570,76171219020333934464827560),(571,851274341038809102),(573,1819509228327788578),(581,7708172398800109287982643586490397),(582,109412029908191688335450154),(595,931043344219136124505633226825),(596,1139544312226996437),(597,120410617757883),(598,76473598022154291630325941),(601,16443482301),(603,3416427),(617,1139543212648267957),(621,1139545411805782232),(622,125908444364895),(628,6899884008966661201934),(630,3539038),(631,2028448957264014187361744988487686),(632,213311967035426),(633,224856839127074),(634,123709823819987),(635,851283146058317978),(636,102816485294234),(637,3547451),(638,120409074057386),(639,3318031),(642,3514653),(643,216060746104866),(644,129207314800815),(645,8670811983992216232071),(646,3187015),(647,3186983),(648,120960977100942),(649,123315045737123898500702274),(650,932341341542989959),(651,14698438810),(652,15101239507),(653,3481903),(654,3547439),(656,100067639132328),(657,13893189787),(658,3449191),(659,1058449279075868826),(660,981864992377716826),(661,1711436585595797564),(662,13208386732862775025734),(663,80273610948709),(665,1053944579600277547),(666,3088705),(667,1026942225639629000),(669,3547457),(670,7896134285344537362527),(672,14942313105852063088706),(673,1035908187906162790),(674,15052993570294320398402),(675,1089951383434608754),(676,1080963428250878096),(677,3481935),(678,3514703),(680,132506654679185),(681,1085497268005273800),(682,1080944184179867760),(685,3449175),(686,3514711),(687,1085463729074946190),(688,12765628834750780792858),(689,3416411),(691,3514715),(692,63140865388219903370051416335550316610),(693,702641815480746012),(695,1080966725309087856),(696,3514721),(697,1053922586415644778),(698,8486322025257252348046),(700,1914089222441615402),(701,3481959),(704,67707889381477186628796509),(705,13893132463),(706,83572682735750),(707,132506990485703),(709,8486322025257252274310),(710,8634008574435555172495),(712,9335079443522806939842),(713,3481963),(714,1360181105307025455),(715,990912329109119178),(716,3449203),(718,2515301075337719083077889872822338),(720,14942313108601580388418),(722,3449209),(723,963883579619401744),(724,76171219020333937954742472),(725,8929215044004330766538),(727,113809789468811),(728,8265105214309727010905),(731,6308724784),(732,37783175123059703584325706),(733,3407966),(734,3440734),(735,3473502),(736,73148683047312037668110543),(737,58639839069354975732777094),(740,1026919683100868776),(741,113811198894215),(743,4908882922464866941848198027419736),(757,1080981572138434655),(768,1035926881885814886),(774,2842718),(775,102816552280198),(788,1135026963334570077),(789,71032730812578761746538634),(790,932341891634348177),(794,837749804301860922),(796,481935743771099215),(798,981902378188660782),(800,423364756406353958),(802,37783211930970660580843549),(804,1080983771698561119),(806,31738103172507354574192674),(808,1053958323832209555),(811,9335137995266369102024),(813,1135039612953886923),(815,1135006073687965820),(816,109413622153383),(817,70729097265498520043225243),(818,16107315312),(819,76472970792326687394119834),(820,1630433364417462314),(821,62128715694127),(823,139104395583661),(824,1950085030084952078),(825,1135011021960085660),(826,873796744135131270),(827,131956429406352),(828,623994323982922527993578258446),(830,51681006321693),(845,14430101639),(846,927843787484176442),(847,1008923976758140986),(862,270248416591085594),(866,1053962173465329862),(916,9298248983227028275317),(927,95667176218673),(928,196819561537603),(931,1035951067181686880),(932,68725785362461),(933,72542449083416266998333552),(934,3383390),(935,522479686094930008),(936,53332622934104),(937,3383611),(940,4243233078744483151910),(941,270242369075757070),(942,7158124910807975280774),(943,1094477525197996179),(944,13892804747),(945,120960977592459),(946,1058448728514674830),(947,113812742398087),(948,8855419025868775497821),(949,3506270),(950,113808983547975),(951,13892698183),(952,175929444237359),(953,11142315338119512449038),(954,8965991420966902775942),(955,118211392954503),(956,139104396075240),(957,7490080713748104462364),(958,1139543212648317130),(959,37783175050994961982619708),(960,963850593868234838),(961,175925820260381),(962,9298244509316563935374),(963,1134987379708313724),(964,1008886590141939808),(966,1008891537675518010),(967,1139544861244612796),(968,8634062630277010899082),(969,8670987639222433071242),(970,14765744323),(971,423388948615282714),(972,16980418780),(973,981886983818403975),(974,100065357152390),(975,76472970792326687528386754),(976,123159665098841),(977,3416445),(978,113811198787734),(979,963869287847886934),(980,14315123807345938333762),(981,16980418748),(982,120409073827982),(983,4612203985716957077578),(984,102814740168794),(985,1058448728581857446),(987,102816082477195),(989,13893181575),(990,1035945575462789254),(991,8929260079443331440723),(992,138548934582331),(994,1089973374874959933),(995,1612350795918393382),(996,255045873673460613462607675402),(997,927821796849270862),(998,8634085096041432768608),(1000,132505715417264),(1001,3481969),(1002,8855274904080005603375),(1003,1135030266030686301),(1004,129206173802669),(1005,127007485706375),(1006,1878064824006098994),(1007,16174678125),(1008,963883577538953233),(1009,118211392684167),(1010,1080983767000817754),(1011,1695939),(1012,70730278001252019864174786),(1013,129207784136843),(1014,122113314206246457387008029),(1015,1139543212648317098),(1016,120409141239986),(1017,8486466158039527440518),(1018,100065222205487),(1019,113809588076679),(1020,13356005721448725102666),(1022,1035925232752582790),(1023,30225580658760535538483206),(1024,837748151007264784),(1025,3416435),(1026,8633913992245169733770),(1027,1441251945980854319),(1028,1135040161366581334),(1029,563003286044213277),(1030,1139543212715376813),(1031,563013181648896060),(1032,933974),(1033,1761394),(1034,14698537099),(1035,120410684416142),(1036,100616455241779),(1038,113810661818503),(1040,579425459663930110101102878920),(1041,222109200908327),(1042,423371354281492506),(1044,120960977617083),(1045,68725785452592),(1046,1062978719373934731),(1047,13893189767),(1048,76473265962754263198695580),(1049,16242229475),(1050,1013430876800450760),(1051,129207314800775),(1052,134706416525492),(1053,129207314800782),(1054,1139544862318485724),(1055,129207784038539),(1057,139104060407989),(1058,1612350795918622790),(1059,842269349196808334),(1060,13893189777),(1062,8892091831589153112200),(1063,1058466323049701515),(1064,129757943210096),(1065,1237139),(1067,66195846802871445708161179),(1068,33853797224887238302990370),(1069,534850549461060152197859377286),(1070,1062978719844114637),(1071,9298140877040802078813),(1072,1139543762471190745),(1073,132502896590993),(1074,1058466873409224843),(1077,76473192009122789901680778),(1078,73146911988722182323912850),(1079,8929066404872709161106),(1080,1139543212648243401),(1081,132506990616777),(1082,175930249535536),(1085,1135039612953878729),(1087,599233709292125307270466224332),(1088,927827292729384988),(1089,522480785271013458),(1091,1441220604195102737),(1092,139102919409821),(1093,4243215057748501389391),(1094,10268893322),(1095,1094478076094898330),(1096,124806650757288),(1097,623994928667413969166757707983),(1099,1035947225669820618),(1100,963870386017198219),(1101,1089992620221554834),(1103,8670987648569691291822),(1104,9335137998014879834326),(1105,10335993871),(1106,129206508961931),(1107,139104396075184),(1108,990912328840200339),(1109,13892640843),(1110,13893157009),(1111,7342831510231565469872588713222172),(1112,1049465171377447046),(1113,14631485535),(1114,1035947225669755014),(1115,13651113095330943262770),(1116,129207784546474),(1117,71032730740514567887077510),(1118,1008892086827352125),(1119,76170628652458287556034715),(1120,8412557571359201657000),(1123,8707709979582654013469),(1124,103366643761291),(1125,1080983771161567322),(1126,1139543762470928564),(1127,102814606057614),(1128,986399381686542483),(1129,71032804599555056316268682),(1130,8265123232005697019962),(1131,13355929156955920621615),(1132,120409141239978),(1133,7158142929604531273862),(1134,62266099870727869073277062),(1135,1053955572166901857),(1136,981863890114265167),(1137,981897978128900186),(1140,1035927977571737699),(1141,1139513522210095274),(1142,96218677297287),(1145,123159664853081),(1146,986394982230483078),(1147,824239005419749462),(1150,8634058125027981770890),(1151,8634058125027780444298),(1152,409871001766641678),(1153,58639839069350577686372486),(1154,8634067138824709456076),(1155,14630510679),(1156,8707921672962785788108),(1157,128657693171867),(1158,120406858768467),(1159,269901154809098583199109849122),(1160,1135020365459718241),(1161,927827294809759772),(1162,100616522383502),(1163,1035907085978312783),(1165,6973693518111499796614),(1166,8892384588107202551974),(1167,4746653365566915461932287771361414),(1169,7158129430351393734795),(1170,873798944500670602),(1171,25233760344),(1172,76473450479738993033724076),(1173,113811198763143),(1174,4624869764775942602002249773301894),(1175,100617260753031),(1176,100615649910926),(1177,13355924648408021327914),(1178,542280305981174667834167476359),(1179,139104395698349),(1182,13651113095330339184727),(1183,1026919682631073959),(1185,8929206002164486258781),(1186,932356185419800747),(1187,990912328102273181),(1190,8302025742749292626072),(1191,76473487395749536770457777),(1194,1139513522210095258),(1195,916151800327122249307646722098),(1196,122408351372412926619615298),(1198,1630397080600928330),(1202,1058442681200550027),(1204,1914089222441812010),(1205,1058466873409659027),(1206,109411734719758510718410799),(1207,932345739992227975),(1208,1139543211708489904),(1209,1080962878159519856),(1213,9335137972723561955484),(1214,1049464069583937707),(1215,8855491099955487432747),(1216,113259899388001),(1217,9298140883636798079064),(1218,9298086840441269624910),(1220,103366643761309),(1223,1103514962096447634),(1224,1035937327380496551),(1225,71032730817082911062605962),(1226,111230030877649032968880176),(1230,1067478468093370536),(1231,100617260548135),(1232,8043618171438351753274),(1233,623994928077041559123224412220),(1235,7158178974346951868550),(1236,5111766453829881984501049891471398),(1237,129206509232267),(1238,1135030265761988697),(1239,1080987070233444441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16417882af1351 0x4ec025800b0066 0x1240368043037a 0xcc10f84bf0022) (w 0xe601c85288087 0xe601c80cd1305 0x87c00880330086 0x202c2b540338066)) (q (w 0x10e07080d30f0e 0x9442a1811506c5 0x12e31a85470f0e 0x39c10f80e50085) (w 0xf6a019c0110066 0x151c3c387810636 0x3544c140438a52 0x20cc3f580c70086))) (q (q (w 0x1ad437682f48087 0xdcc1ba86e91012 0x12fc02189ad06de 0x16c21c847907ce) (w 0x1dfa021c0110066 0x1e0411c83b106de 0x15ac25f85470f0e 0x1fac02180dd01d2)) (q (w 0x10e01988330022 0xcc41987eb0021 0x87c00880430072 0x1e5445d40398086) (w 0x1fac070804a80db 0x10c01c821f1066 0x42019c0110066 0xe600880df0b9e)))) (q (q (q (w 0xdbc00880e311ed 0x39c00880df0072 0xc1402c40398022 0x12fc008803901da) (w 0x9e41c340438ea2 0xc6c3e5855d06aa 0x150c47b888b0ed6 0x10c06785290a8e)) (q (w 0xe410f805b0022 0x19f445780808087 0x23fc0df845300ea 0x22c43de84870902) (w 0x294313404b870e 0x641a683a5073e 0xa6c471405985aa 0x204337818310c6))) (q (q (w 0x12dc46a804b00b2 0x1d442b685a30aba 0x643a6876b0b76 0x16c06684bf07ce) (w 0x87c03f800b0066 0x10e01c80110086 0x23c24281ad0411 0x112412e8121012a)) (q (w 0x119c3f783610fd6 0xcc41980110086 0x822019c03900b6 0x20943ca81df11ea) (w 0x1d44117839d06a2 0x39406986350ad6 0xe40198011018e 0x87c019801101c2))))) (q (q (q (q (w 0x24ca008c4b90072 0x2ec01f403387e6 0xfe08380ec8073 0x1ffa021c10d0155) (w 0x1d4c109816502be 0x1e0c35e853103c2 0x17da025c22f0386 0x1f600c805987ca)) (q (w 0x20e055810b0519 0x17142f3804b0c11 0x17c42f985e90bfe 0x42c02180170bda) (w 0x40407380c7020e 0x2ac25c80bd00e2 0x40407389350106 0xc05e808300e2))) (q (q (w 0x52403988048087 0x12fc02188b28097 0x20e03a83be8087 0xcd2044c1770451) (w 0x2ac1cd8399076e 0x16e41568896812b 0x20e43c7409b86d6 0xeec43081330342)) (q (w 0x27c2e08472813f 0x2ac14483bb10c2 0x2d607088a8814b 0x12fc25c80a507dd) (w 0x16aa052c0ab0776 0x14f205dc27105be 0x25604b809501ca 0x43403b83ad00f9)))) (q (q (q (w 0xb1c29e80e10a22 0x27c05d831d08e6 0x1e643ca883310c2 0x2ac1dd80a5012a) (w 0xeec1f780430972 0x151a03ec4bf0156 0x15542b985430136 0x59c3ad409b8f0e)) (q (w 0x17c430287c10bda 0x1442c686790e7e 0x35c0858107021a 0x2ac04d80e10a22) (w 0x20cc03e88930086 0x2ac1f787630972 0x26e085828680fb 0x1f625f80ab00fa))) (q (q (w 0x27e055826b1299 0x4342d380590fc1 0x1f42f580ab0216 0x8a400c4059897e) (w 0xbc4080804d040a 0x1ac02c89070ec2 0x640f684e880fb 0x144032863d0e7e)) (q (w 0x296483810101ae 0x192405280df0031 0x241c06080430f02 0x1f625f805900fa) (w 0x16403e84bf06f1 0x16a4204865a80b3 0x1f443fe820880fb 0xd1c19a80990702)))))) (q (q (q (q (q (w 0xe5407e80ff072e 0x1e5418e88b505e6 0x10c1dd879907de 0x16405584b904ce) (w 0x1f4153865a814b 0xfba05dc8970582 0x29405d809b8136 0x12fc45980590156)) (q (w 0x1fa41a0887e814b 0x1e5425c820d0692 0xde405580590776 0x21fa05dc0a509ba) (w 0x6c410440418082 0x9dc03b80990fa2 0x38405a8511072e 0x104163853d016e))) (q (q (w 0x1e5408680bb09ba 0x10c1bc84b9012a 0x10605580a500b2 0x42c0208271013d) (w 0x10605583ed0156 0x26a021c2050451 0x10625f80ab0082 0x10202cc06b1149)) (q (w 0x42c2f74041897a 0x10602080ab012b 0x219204dc8990201 0xcc43af409f81ca) (w 0x60c0968660814b 0x119c48440ab900a 0x2ee020874c816b 0x1712060c60d0ac1)))) (q (q (q (w 0x244438b40cf8606 0x366020882a81ab 0xa1207dc0410c19 0x3f602080cb0466) (w 0x10436d80c10e21 0x43e02980148183 0xf5208ac1d70375 0x119c2a9411b84d6)) (q (w 0x56e0208750823b 0x1b9a0afc0410b6d 0x1dd4175417388ca 0x6c60bb8120835b) (w 0x1e5a0dac0410b79 0x1eac08e41e98082 0x223c02481ee823b 0x7be02083548093))) (q (q (w 0xe320fec04107d5 0x1041c541ff8082 0x9260208388846f 0xd6a128c04106b1) (w 0x1041ab42678082 0x9d6020838e84e3 0x1d22140c04105d1 0x10432242878082)) (q (w 0xa3602084ec8513 0x1daa14dc0410b75 0x1042df42a78082 0x85602082148587) (w 0x202174c0410915 0x10414140818082 0xbd602087588507 0x19f2182c0411105))))) (q (q (q (q (w 0x1043a7431d8082 0xc9e020880e8643 0xa2a142c0410509 0x10400f428b8082) (w 0xca60208640803f 0x19aa15bc041056d 0x1042ce43318082 0xd0602089a28667)) (q (w 0x421a3c0411015 0x10402d40118082 0x48c01081bc8083 0x208202dc1ed0402) (w 0xd26242829505be 0x14402981b90101 0x9462ae8250869b 0xa1207ec3a701f9))) (q (q (w 0x8c0a842858196 0xd56155871482a3 0x8fa1abc05f0555 0x29c2a3423f81ba) (w 0xbb437240a7815a 0xd6e034855e86b3 0x16b21afc0e306bd 0x248a1b1c4d90176)) (q (w 0x59c10a436b8016 0xde611c8770842b 0x18ac3db820506bd 0x5243b2420587f2) (w 0x3a404987908703 0xdf4423800c8713 0xc6c0f4438b82ee 0x9d618d827483d3)))) (q (q (q (w 0xb220eac1d50101 0x1c49642c985ba 0x25140c0400d801a 0xe360cb81cb059a) (w 0x21fa1c7c1bd0101 0xf2c10643a78776 0xed625e86948753 0xede00780130029)) (q (w 0x16ba11bc31b046d 0x9ec20943bf8ec2 0xf562ae8266878f 0xc6c1edc7dd0535) (w 0xf9615681fe87bf 0x7f21f5c5790585 0x164c16143ed8746 0x6e40a881b687ef))) (q (q (w 0xfee115815e82a3 0x88a1f5c2b307d5 0xb7441044158cc6 0x71c3ea4421852a) (w 0x15d20d5c1a90356 0x71e0bb83e1096a 0x1e940e3888d0bdd 0x1e920e3c0750c1e)) (q (w 0x40c2f743e19256 0x1400180ed0863 0x20ec03a876507c2 0x2012219c5cb00ea) (w 0x10cc03a80030b96 0x115403e86948877 0x1a642b285930882 0xab427388c703fe))))))) (q (q (q (q (q (q (w 0xe34178842105be 0x14540dd815d0436 0x184414782910056 0x344344839511fe) (w 0x10cc349843b01ce 0x1a0c00183e1018e 0x108c0de428f80ea 0x2aa148c0750b16)) (q (w 0xbcc1788291009a 0x2ae14781c700ea 0xa4614782910729 0x20c21f0c8530f39) (w 0x3f414286990456 0x1a2c3448611074a 0x3341f087a481fb 0x5740e3867f01fa))) (q (q (w 0x20ec147817b0f3a 0xbc422282bd055a 0x3f6055829100ea 0x32c1f0c22f056d) (w 0x3f408386110843 0xa440ae883b0d12 0xa3c0e3867f0156 0x128c14440ab80ea)) (q (w 0x9f412882a681fb 0x94624484c0838f 0x1a142f7810905b1 0x2ae04a868b0156) (w 0xd8a144c1090bdd 0x724278428f8462 0x5243a54291849e 0x80e101822885b3)))) (q (q (q (w 0x5341b1c59912ad 0x1ecc0db8217036a 0xd8c0da443383be 0x1bc3b24363929e) (w 0x85c476443b86c6 0x77c09684330876 0x67c2258362825b 0x25cc0b681b7033a)) (q (w 0x12e425e8833025a 0x15540f381df05b2 0xb6410487b703da 0x15542b78088825b) (w 0x22609680b7017a 0x8040de806900b5 0x16e09686cf0112 0x1b3c02d81771249))) (q (q (w 0xfdc221405b825a 0x4b616d84468113 0x85e1af817d10d9 0x126411184b3072d) (w 0x74404042d98936 0xd8e251849085b7 0x229a0d2c1c50349 0x65e3f78929032e)) (q (w 0xb16162817b08a1 0x2c07486510f21 0xc601880c487ef 0x1d92123c247114d) (w 0x10ce0bc81b902a6 0x2322121c2431311 0x7442e4443b82fa 0x11560f381fb036e))))) (q (q (q (q (w 0x1b8436f81e50dad 0x1c3a22ec6d90dca 0x243413844618f9a 0x9c60da855b02b6) (w 0xf2e1dd83cb0599 0x119638388b70e05 0x1192239c1c3050d 0x112a232c4930636)) (q (w 0x1f9c359448382f2 0x1ef413688be8917 0x26ac18a4493916a 0x1d9a24cc0750b06) (w 0x44a0a7c14f1322 0xdbc0fe40c5818a 0x127e03881008937 0x39c03780bd0201))) (q (q (w 0x12c60488100895f 0x53a259c40b1339 0xf0c106414f828e 0xdae007836a8787) (w 0xe220b7c16f06b5 0x3cc2a9435b8016 0xa563f382948713 0x2162006c1390019)) (q (w 0x1d448f41398802 0xe607180388983 0x85a1c5c0e30715 0x3ac1f142178016) (w 0xe2e034838a87c7 0x1316120823d1121 0x176209cc1c10271 0x11943df44c78386)))) (q (q (q (w 0x10ca1edc3db1006 0x2742e44433907e 0x10ce219862a813b 0x11a4242897d0901) (w 0x11c440644659172 0x21c19c832288d3 0xc8e23280b4810f 0x1f0430982390d61)) (q (w 0x3a40f980a48673 0x7ce13e81ee814b 0x11961cc889b0735 0x112622484b308a1) (w 0x57a238c9430e79 0x144c0fe44b386a6 0x3c614e80f0899f 0x77214ec27d0a59))) (q (q (w 0x776098813501e6 0xf3c30f86150791 0xf3e0e1831c8793 0x150a26ec167056d) (w 0xf7c39a429d853a 0x1a521efc3eb0de6 0x79439643eb8ee2 0x1bd439c87050e66)) (q (w 0xad4099817089d3 0x894485852282e3 0x23340b8819b0482 0xad623682410266) (w 0x11b612081331199 0x434067c0cf0bed 0x7a438244eb8216 0x12fc27586f50e72)))))) (q (q (q (q (q (w 0x66c11280c7073a 0x5c41dd824108da 0x12e412080db056a 0x244c1d288e282e3) (w 0x974228419b82b6 0x9860bc824184c2 0xad616782d70879 0x11b635583f30d51)) (q (w 0xa02275c8e90d25 0x91c0ed44ed8a9a 0x217405a44f1914e 0x9fc27740b588ce) (w 0xc7c18c8933007a 0x158414082b50532 0x152c159863907e6 0xa9c2b382c30b26))) (q (q (w 0xd60ac8034807b 0x9fe0df87df06ed 0xe02140c0bd093d 0x39c14042b580e6) (w 0xe0603e82f08633 0x1bb221ac7bb0869 0xffc37e8725127a 0x55c1a443ff880a)) (q (w 0x10d400488ff086e 0x55e18c8003097a 0x10d40ab8025070d 0x1792012c319097a) (w 0x178c0abc5d702fe 0x5540ac802c82ff 0x1c405e87bb086e 0x11cc37c4159897a)))) (q (q (q (w 0x186a1a4c5d50c32 0xe1e13a8709050e 0xe1c383847103fd 0x159c401817f0386) (w 0xab41a482a70536 0x34410e87ef08a2 0x20cc18c8281018e 0xad404084b9097a)) (q (w 0xa40bfc20903be 0x10d401281590056 0xf6c14d4025897a 0x82410e828082b3) (w 0x52428a82f30052 0x19a427143db80e6 0x128418f834902c2 0x124424a828101a2))) (q (q (w 0x1bcc19883f30456 0x5c37886b50dd2 0xffc16185930102 0xf6c14d880309d2) (w 0x58625c8319097a 0x8ac272890b105d 0x177a18fc2810662 0xe1a1a4c5dd03ca)) (q (w 0xa0406880c71156 0x5840ac84a1063e 0xa9c2b383530102 0xf6c14d880309d2) (w 0x58625c8319097a 0xc843f684570b41 0x1cf418f84a108d6 0xa04068862706f2))))) (q (q (q (q (w 0x1b4439786f70e6a 0x20427481610cb2 0x2ec2c7828d0a76 0xf6c14d880307fe) (w 0x58618c84b9097a 0x2072010c0210fed 0x77c01082090046 0x53c104416182c2)) (q (w 0x86610c8280829f 0x89415680c704e9 0x11ac39c431f88a2 0x11ac37a43878e5e) (w 0x26541c3831f0de2 0xa0410e844b08a6 0xd4c04088330432 0x2ec2c782a70ace))) (q (q (w 0xc6425c84bd07b6 0x840a7416182c2 0x53e25e83db02c2 0x76c166815302fd) (w 0x121c240819f05be 0xc640018021105e 0x20ba012c14f004a 0x1cc0b584bd00fa)) (q (w 0x54e0a78025056a 0x54c0ee86570719 0x6ec28a816b097a 0xad403983190292) (w 0x175a012c14f004a 0xc2448740738692 0x181c1cf833108d6 0xb542fd85e90be6)))) (q (q (q (w 0x2ec2c785fd02b6 0xc6414d880307fe 0x94086860311e6 0x920a7c4b90102) (w 0xe7c1874153821a 0x6340ad827b05aa 0x15740a988f30bfa 0x180c2f98609054e)) (q (w 0xb8c2fd85f90bfe 0x11e418c802500f2 0x9408484b9029e 0x53e084802480f3) (w 0x230203cc4bd00f1 0x14541c6820904e6 0xa40e981bb039e 0x524285831905e6))) (q (q (w 0x96012806100f2 0x7e2014c8c10411 0x12a030c2090972 0x23c15c404b8006) (w 0x7440db40798126 0xa3a047c14902da 0x11020a9c0d908fa 0x4bc2a4416185ca)) (q (w 0x63e264818e82ff 0x67e15980cb04e9 0x240c1c5817709ed 0x7462b38248839f) (w 0x13c20eec10b0c11 0x7e623388a707a6 0x866278893701b5 0x57a13dc1090c11)))))))) (q (q (q (q (q (q (q (w 0x19ec13d85e30386 0xd1c28280f0851f 0x89215ac3b1054e 0x1f143d680e70b2a) (w 0xaac40a8103014e 0x178c0e1828d0a3a 0x77438a867b04f6 0xaae147822b0c12)) (q (w 0x72c0d380a71145 0x8ac304822502ba 0x19ec146851d051e 0x20bc1d283e485bf) (w 0x37c06885470c4e 0x1c5416f80c70ec2 0xa9c2b3870703ba 0x40c3e242ab8556))) (q (q (w 0xa3e14786090556 0xaae13d81dd06a9 0x9ec2f181c3051d 0x118a13dc2ab0cf6) (w 0x1bc013428f85ae 0x1b4c39381ce804f 0x18220e7c0e304f6 0x73e0e780a7814e)) (q (w 0x29e0e78003014d 0x20420e7c4bd0d2d 0x257439a42ab86de 0x3741568527044a) (w 0x1c1c1ce84d1128e 0x1abc15582af02b6 0x1cf411c88750c4e 0x164c05d853104f6)))) (q (q (q (w 0x3760af822b0586 0x10cc372819507bd 0x12840ef88c10e0e 0x139410482bb029e) (w 0x440a484bf07f2 0x62c34b8609097a 0x1964077823b030e 0x8ac13d87270e4a)) (q (w 0x37410584cd02be 0x129c39740a7814e 0x13cc25e85410b3e 0x1b4432c8697024e) (w 0x8d40da85a50e4a 0x57c05386270756 0xb541ce80dd099a 0x4cc04e40a782b6))) (q (q (w 0x5240308209025e 0x1f1204ec0050166 0xaac0af80a705c2 0x108c3e3872e814f) (w 0x18b4179813b04f2 0xc3437285e300ce 0x542033c27b05fe 0x8e0d980230022)) (q (w 0xbcc0ae81610dc9 0x1cbc20b80230372 0x9ec0aa841d083e 0x121422982c30b26) (w 0x19c39c8487084e 0xd62011c1b50a4a 0x2ce156827905ca 0x105c06ec1cf0e5d))))) (q (q (q (q (w 0x6dc0ae84410166 0xb0c2c9827b0046 0x229c39a848508a6 0x19c39c8487084e) (w 0x29c0df81b50a4a 0x440a783568047 0x103c3048697097e 0x4ec48e81bb01ba)) (q (w 0x19c39c88a70046 0x6fc0da852504f6 0x18c13d4023814e 0x15041b9815a80cf) (w 0xc2c183812712b2 0x52c00840b38392 0x6ec34b80dd8292 0x178c13d81bf00ce))) (q (q (w 0x29c011873d0166 0x8e32c86d10e4a 0x8e01181dd0e29 0x9ac033c46f0711) (w 0x2ce1198326814f 0x1ea2077c1c30b89 0x8a0a7c39f0742 0xc6c2fd4151896a)) (q (w 0xeec1cb415584ce 0x61e24b802282c3 0x1f2a0d9c0630201 0x14c342410f821e) (w 0x12e401141b98b9a 0x7760f58022839f 0x7da0f5c49d0045 0x122419a41f78912)))) (q (q (q (w 0x8d624488328467 0x8a11dc4891071 0x122443f42678952 0xaae24485aa84f7) (w 0x8a106c4890419 0x122406d42bb8656 0xb5e244872881b7 0xd020a6c4890299)) (q (w 0x12241f142df8912 0xb96244836085c3 0xe2183c4890785 0x12401140398912) (w 0x6b60d680228093 0xd0a185c4890751 0x12241d3430f8912 0xb6616c80228633))) (q (q (w 0x117210bc489042d 0x1224437431f8912 0xcd624484648657 0x862011c0a50045) (w 0x12240ac40a58912 0x86624483fe82b3 0x2aa1a0c489131d 0xbec12a4343897e)) (q (w 0xd1e25f879c84ab 0x12b21a4c1090ced 0x4dc27384e508de 0xb0c1f9896886a7) (w 0xd5e28e828c86ab 0xd6635188d502b5 0x956153856704a9 0x6d2155c5970555)))))) (q (q (q (q (q (w 0x10b21b0c1890ab6 0xcfc18243878afe 0xa7c1e34317862e 0xa0e18d8282867f) (w 0x1a344ac84a3070d 0xe4c34243878d02 0xe3625e80aa8717 0x9d42b982b30f95)) (q (w 0xe361c680808727 0x19da1cbc3d5054d 0xa7c265439f8216 0xe861dd8798853f) (w 0x1f4c1b68371031d 0xa6c16183210f46 0x12fc16b86010f4e 0xff434781cf097a))) (q (q (w 0x4c432f86c10c96 0x10244288137026a 0x12fc347418f8816 0x18e418d86ef05af) (w 0xe8437f8799073a 0x1b12190c71f031e 0x18041f9884504f2 0x4d409881370976)) (q (w 0x1c8c0da852504e6 0x1c7c19086dd01e6 0x93a1d3c18f0742 0xab442485db039a) (w 0xe9c3d3831b0492 0xa3414d853b0ac6 0xc8436e80f30e46 0x8ac09a8131026e)))) (q (q (q (w 0xe74205840d09c6 0x63c1d086ff0f32 0x120c1988080839b 0x3cc14287230d4e) (w 0x112422582ad02ba 0x4c42038137039a 0x138c115826f0792 0x1e641ce840b081a)) (q (w 0x63e0c783a10dfe 0x63c0e6c1cf0d1d 0xa162d8815a831f 0x4d409b81310a41) (w 0xc8425f82848643 0x63c3868799073a 0xa1609a81370262 0x1b7422f87af0dfd))) (q (q (w 0x101c22482ad05fe 0x197c0c7870d04e6 0x4d40988137050a 0xa5436e42738e46) (w 0xfcc3fc82ad05fe 0x9bc39182730e3e 0x180432f818f0e1a 0xa1414d84b70f4e)) (q (w 0x63e09a8131026e 0x3cc0c784bd0a41 0x7340988135026e 0x6e433840f385ae) (w 0x3cc13b4131851a 0x4de0798590826b 0xf02003c0f3000d 0x3cc1e8418f81e6))))) (q (q (q (q (w 0x73607982ba8373 0x199a137c0f30f3d 0x3cc469427381e6 0xa16079853684ef) (w 0xee214ac0f31181 0x3cc00642bb81e6 0x8fe079823e801b 0x115216bc0f3127d)) (q (w 0x3cc191432181e6 0xa607980288647 0xe2204ec0f30139 0x73c34040f38b0e) (w 0xeec43883ee8743 0xea625f8680874f 0x1d021d5c4bd0d01 0x157429281ef0986))) (q (q (w 0x1ad41538305036a 0x94c1d586c70752 0x94e1d0825704b2 0x9841d680e9023d) (w 0x8ca12bc14908b2 0x17408042338a32 0x210a1d0c0bf04b3 0x217c39d43a98722)) (q (w 0x5021d5c2af02b6 0x23720a0c193038a 0x3340058005020a 0xe944654193816e) (w 0x14c41f543ad82b6 0x10ac04243b18176 0x2d605a84d2810b 0x9221dcc17d0fdd)))) (q (q (q (w 0x40c1ee424987d2 0xc8e05a83228783 0x23aa1cfc39f0c0d 0xbaa1e1c007052a) (w 0x26bc0ad43c780b6 0xf460e786948793 0x1e921e9c7a50101 0x7b41e343d581c2)) (q (w 0x35c04043c78016 0x1cb41f9808912fe 0xf4407082b90e66 0xe6c15683c7097a) (w 0xf52044c0e10572 0x8ac25980d78126 0x1eb204cc0990fe2 0x24e04c809300ca))) (q (q (w 0x1dca04cc051102d 0x204399835786ae 0x264c1da82348737 0x20400583770736) (w 0xf4404986ad01ae 0x19440b40938132 0xe7c34a80890126 0xfcc39940898cca)) (q (w 0x1c4c3b483c88127 0x42c08184bf0112 0x12f402040998d2a 0x26604c860681af) (w 0x1502000c2530001 0x94c2a2439b84a6 0x98e1298262873f 0x19321dac2530f91))))))) (q (q (q (q (q (q (w 0x94c4ac43c784a6 0xebe12983ae8793 0xcca1e8c2530ad1 0x94c078433384a6) (w 0xf5612984ce81e3 0xad201ec2530079 0x94c0a742b584a6 0xe601c8048829f)) (q (w 0x49440a896b00d9 0x69a024c097102a 0x452036c1c300a6 0x2064108405f80be) (w 0x6ec086817e812f 0x524037876500c2 0xa840164253800a 0x22fc080402d8552))) (q (q (w 0x1bc135826d005a 0xdc149402d8292 0x17c030812f005a 0x1412984bf097a) (w 0xb60a4806f0eca 0xbc40b584450711 0xdc085802c806f 0x5240de8253097a)) (q (w 0x6f401b80b500de 0x73c25e823500c2 0x1bc3b2800504a6 0xeec269402d8292) (w 0x11144398388806f 0x12f40de83ef0556 0x524037802d097e 0x57a02fc253039e)))) (q (q (q (w 0xdc02f83bd0672 0x140308253005a 0x1bc0dd81bf0eca 0x122016c0bd0292) (w 0x61202fc8370582 0x12f43ce40b58f26 0x70c03285d0830b 0x146c1778051034e)) (q (w 0xc420dec0810586 0xb3c0e282630a9e 0xdc4480806d034e 0x9f4445851b06da) (w 0xd1c29487810586 0x97c29783e70956 0x443c4425384ba 0x6f43e5825304c7))) (q (q (w 0x49412e80b50f3a 0x4840c285430102 0x16040f4425382ba 0x40408280c7021a) (w 0x9f418d83970146 0x12ac1a385290f02 0x1f2c1298051021e 0x4940ae80b5037a)) (q (w 0x204090825d04be 0x43a05ac1850a86 0x73c3ce4125821a 0x48205ac0b5037b) (w 0x4434142538916 0x922136c121030a 0x15ac083878905ce 0x1e04210888b0636))))) (q (q (q (q (w 0x1e741538567097e 0xcc36581790c6a 0x5740de82c30b26 0x14a40c2854304a6) (w 0x57a0dec121016a 0x15aa124c239056a 0x145c06380d307c2 0x97c255863502ba)) (q (w 0x4840de829384ba 0xa4e1498120837b 0xa8613e84ed054d 0xacc15083430f01) (w 0x6f412981850a86 0x2d409082610ae6 0x15aa05ac2930a52 0x2d431a8421020e))) (q (q (w 0xa4c294826d0d7e 0x20b205ac15d0242 0x1044248417b82f6 0x9140dc8352830b) (w 0x1c441ab86a28373 0x6fc2428376837b 0x9864318080848b 0x202136c4a306d1)) (q (w 0xe940ad41d783ae 0x5b60b680808527 0x202047c08f0101 0x4e426542a9908e) (w 0xa0c286814e8273 0x56c2ae818d0532 0x157c040414f854e 0x2260448554831b)))) (q (q (q (w 0x1a8434f82af0d61 0xa6644588e08507 0xcca07ec31b01f9 0xfb2155c6910d1a) (w 0x132a15ac6a30d3e 0x6fc21388750a6a 0xb3e25184850902 0x169443a837b0995)) (q (w 0x13542da85b30a76 0x128c11882cf08a6 0xb9e18d83f4859f 0x17a177c13709a5) (w 0xe7402f4311826e 0xcce24d86a280bf 0xbec1cf837307a9 0xa5c216435785ee))) (q (q (w 0x1484250857d0372 0x36c27285070c22 0x11e4115822d045e 0xe1a0dcc62f124e) (w 0x123410a4297853e 0x9cc13780c7055a 0x1952137c31302ce 0x1bea08bc117034a)) (q (w 0xf3413a40c18182 0x19c47e42738df6 0x420b5c00302d6 0x106400c429f8fc6) (w 0x4ee10484bf0276 0xabc1b9837507a1 0xda605d85ad0746 0x58e0b1845b087d)))))) (q (q (q (q (q (w 0x4fc264801b038d 0xfcc13e82f50826 0x7c40ca828e8037 0x17a4301813f849a) (w 0x4720cac6070bfe 0xde1d3803712f6 0xcc208ec39b0b11 0xa8c1c441c7827e)) (q (w 0x5ae0b5801083e3 0x7c623381f10ef1 0x126a025c04b0101 0x5c000405f80be) (w 0x202000c01106ae 0x1e141c0428f92de 0x119c00e83108547 0x128c1b4401d8582))) (q (q (w 0x1f941b783aa85eb 0x1a8415a86b08623 0x3941638334856b 0x2d412040e58016) (w 0x9060098009001e 0xba62f382e90bf5 0x2020a1c1430101 0x524040417982f2)) (q (w 0x1be03780808293 0x20203bc1a300ed 0x6ec04041b7836e 0x6060d181808377) (w 0x2020edc1a303b5 0x52c040417782ee 0x1a603480808297 0x202031c0630101)))) (q (q (q (w 0x6bc040407580ea 0xd5e1be8080835f 0x2021b4c1a30ca1 0xe54040436d8eee) (w 0xdd63ae808086e3 0x2021bdc1a310d5 0x19bc040437d8b06 0xe1e31580808703)) (q (w 0x2021cac7650101 0x24bc0404315862a 0xe9e2608080872f 0x2021d5c8570101) (w 0x68c17241d383a6 0xef60d1889e85cb 0x2020fdc1fb0101 0x68c0cb43cd9356))) (q (q (w 0xf460d1891a832f 0x202054c0a90101 0x1edc04043d592ca 0xd161a2808087b7) (w 0x6b2175c1a305d5 0x81404041ad8346 0x360068080840b 0x2021b5c36b0101)) (q (w 0x5bc040433d867a 0xf7e0d1841482df 0x202055c0ab0101 0xb14040405b80b6) (w 0xf860d183f6858b 0x2021f1c4af0101 0x126404043218642 0xf9e0d184b287cb))))) (q (q (q (q (w 0x2920fcc1a303f1 0x45404040a58346 0x9e0138080822b 0x20204ec09d0101) (w 0x37404041b38366 0x6c60d8808081bb 0x202041c0830101 0x95c04043438686)) (q (w 0x64e0d1819284af 0x2020bdc17b0101 0x1424040402d805a 0x68e174860a8103) (w 0x17f2174c1f106e1 0x42c30343eb8206 0x20dc1e2804887db 0x44419c40498582))) (q (q (w 0x1e6c24f411182be 0x74415343c58042 0x53a0e8c6a10636 0x434052414f86de) (w 0xfde0e2847e87eb 0x1cb21fec0e107a5 0x46408b40938126 0xffe13c8370822f)) (q (w 0x13940418341072d 0xf4c07a80f7019a 0xab407d827481eb 0x1e6c02082f10df6) (w 0x12fc00c80f50102 0x31c03a8235058a 0x3d605583e507a6 0x1a6434483a302a5)))) (q (q (q (w 0x3de33f86950d16 0x524147817f00c1 0xf4c08280cd0106 0x1e6c02082de80c3) (w 0xf941e980610672 0x3d402483cd01ee 0xffc2094049846a 0x1a5434884eb0852)) (q (w 0x18602481b50a4a 0x11843a3876f0825 0x12c02087130e1e 0x6d4292807500c2) (w 0x73c05540498092 0xdd2024c38d0092 0x1d440a831507fa 0x9d42fd406186fa))) (q (q (w 0x12fc00c82f1055a 0xb403082a70ace 0xf9408583d3018e 0x73c05580750092) (w 0xffc0aa40f58156 0xe9c3b083d30146 0x12408583430032 0xa9c2ae804b00c2)) (q (w 0x2ac0e780f50156 0x3ca024c0ab097a 0xbcc156843d08a6 0xba402440f385e2) (w 0xefc103838e81eb 0xbc405382cd0396 0x12407a804b00c2 0x1a8a025c0750156))))))))) (q (q (q (q (q (q (q (q (w 0x3f430e40a78506 0x33400887170df6 0xf941e987610106 0x12c04080a70032) (w 0xb9c38440cd8156 0x40c0ae88f3084a 0xa3c3cd838f037e 0x6405380cd0292)) (q (w 0x12c04080c700ea 0x12fc05583e507a6 0x12fc24940a78156 0xb41788371057a) (w 0xf941e98081014e 0xa8c02580750156 0x73c03a80490096 0x12605584bd0156))) (q (q (w 0xec405d858f027d 0x1a3434a86910516 0x10e4024867f0c5e 0x964082879a8097) (w 0xa2c0e34075817a 0x1c4c385870f0103 0x45c05d858f0d46 0x652053c28d0a3a)) (q (w 0x40c18883e7099a 0x3b414f8019020a 0x1400180bd093e 0x2ec2c780a70082) (w 0x12421c8235077a 0x29c02080710096 0x29e024804b0872 0x18d42a180810aa9)))) (q (q (q (w 0x147408b80bb0b1e 0x652066c049051a 0x42c19885e706f2 0x14c40668099020e) (w 0x86402480bb0b1e 0x8d41de84bf00b2 0x12c05381b50b32 0x127a04cc0490872)) (q (w 0xc00280bd007e 0x8d41de804b0132 0xed201fc0a70092 0xfc0e7407f80fe) (w 0x7c155403f8096 0xe7c02a83730076 0x13fc3458309061a 0x49c085877308ae))) (q (q (w 0x163c28e83f709e6 0x10a409e822d0bde 0x71419480bb051a 0x1a4434983b10516) (w 0x18bc34686950a66 0xfc02482e30cfe 0x59c3b6801e8077 0x1c3c2308711108a)) (q (w 0x149401f86a30e26 0x1caa025c049036a 0x1c7435587330102 0x147408b80bb0b1e) (w 0xc742f34055851a 0x42c08685f106ee 0x1040258081820e 0x18d204cc0490076))))) (q (q (q (q (w 0x5a435286a900fe 0xf9c02a818b0ee6 0x1ac0d58377034e 0xfc04c805100ca) (w 0x1fe024828d0a3a 0x69204cc2a50be1 0x47421740a7933e 0x24c1aa8317067e)) (q (w 0x8b40ef80a70e5a 0x59c10982150462 0x126c49382d50132 0x12fc00c804b06de) (w 0x15c401f80550102 0x147405d85a3054e 0x6d4292828d09f6 0x127c06380710092))) (q (q (w 0x73c03f803b017a 0x3c40fe403b8076 0x8bc18e83a50196 0xfe15385710a0a) (w 0x18441178289100d 0x2ec298867f0862 0x26840e8404b8092 0x12fc08382ad0032)) (q (w 0x4442f8405585e2 0xef402a88010386 0x73c1fa82350d62 0x12417180110d46) (w 0x4b202ac04b0076 0x21d413683270382 0xb9403fc7170462 0x191c21c8479046a)))) (q (q (q (w 0x14c402481cf0103 0xec00880bb0b5a 0xf5a049c04b00aa 0xfd425f87bd116a) (w 0x24c0e782f3020e 0x12c01d80491076 0x266008804a8127 0x221c38b83f9032d)) (q (w 0x42c0d140cb8bb2 0x16b41538567020e 0x8d41de83f509f6 0x19404c80cb039e) (w 0x2ec29880550126 0x124025803b051a 0x3cc23681ce80ab 0x24e01d86ab0096))) (q (q (w 0x44351810b0be1 0x7c0e740998096 0x1c3c0b382f1055a 0x28c1df401f8e22) (w 0xfbc0a283cb02aa 0x9e425f8019116a 0xbc417981cf0216 0x157401d801f0546)) (q (w 0x15404c8011054e 0x6f200fc0490096 0x42c03d40cb898e 0x7c02880650196) (w 0xa3428e80990022 0x7e02480550096 0xe7415a810503f1 0x1a7c199805f06b2)))))) (q (q (q (q (q (w 0x1a6c00c803b0d46 0x1241538571003e 0x41c41b879a80ab 0x40c118860a80bf) (w 0x7c401583c5012e 0x31c03882f3106e 0x2f424f805f00aa 0xa3427d803b003e)) (q (w 0x1c404940558096 0x7c02a829b096e 0x34c137877a80bf 0xb8c0b581cf0706) (w 0xa6c25b87bb0012 0xac04b822f105e 0x127c063828d09f6 0xbcc13c836f03de))) (q (q (w 0x2f43f1801900be 0x157400f80710076 0x12402a804b054e 0x15441787bb00fa) (w 0x136a024c01f0076 0x13941a9861d0476 0x34c04b822b045e 0xe2448582cd0056)) (q (w 0x73c033882f05e6 0x127c06387bb0012 0xc01d8071017a 0x15414684fb003e) (w 0xa8c024805f0096 0x7c01d807100aa 0x7c25e804a803f 0xae40a8088803f)))) (q (q (q (w 0x7c33b81090bed 0x199433b403b85fe 0x17f201dc01f0076 0x1b6c18185d90212) (w 0xec00f87130093 0x12e1f5861c8077 0x7c01d810b019d 0x180a02ac03b021a)) (q (w 0x17e0aa85f704fa 0xee01d805507d9 0x8c429583c908f5 0x13cc1d7405581b2) (w 0xce415b85f080cf 0x40406380e10646 0xf5449280b5020a 0x9840ae8235003e))) (q (q (w 0x6ec08485ef0292 0x1ee01d81d700c6 0xe040c1836b1229 0x11d203ec03b0376) (w 0x23d40d980a902de 0x1f40dd814903a6 0xec130806303ae 0x22400882de8113)) (q (w 0x1ec03e81050672 0x75c0dd85ef0292 0xec13080630212 0x1f600f819080f7) (w 0x75400683a90201 0x5ec45381af124a 0x119c191877d0fde 0x22601d801f0702))))) (q (q (q (q (w 0x128c0e4844709a9 0x176412780b30766 0x1a8c323861d0e2e 0x14c42b685ad07ba) (w 0xec23c801f0176 0x12fc08180190672 0x17f204bc07d0127 0x22404b801f1302)) (q (w 0x1ec03e82350872 0x441ce809c8113 0x25e05d856d0936 0x8bc148850f0035) (w 0x187438787110bb2 0x1a8c38586470db6 0x14c425f8019012e 0x7c161857b0176))) (q (q (w 0x4ea04bc07d0206 0x60c1c7409983be 0x276001814900de 0x25c04e80110bf9) (w 0x1ec03e803b0702 0xb3c48840978112 0xf7408188f30d3a 0x7c05d856d0076)) (q (w 0x27603e84bf0032 0xb4418b83c70825 0x8c413e852b02c6 0x1c3c38b84610e22) (w 0x27435186470db6 0x16b403e84bf0032 0xb0c2c9857b0176 0x1ec0448097003e)))) (q (q (q (w 0x2260a0831c80f7 0xab434488890c22 0x235c221803305a6 0xb9427586930a66) (w 0x164c17d80550d32 0x1a4405d82c30b5a 0x18bc346868b0d0a 0x7c11a803b0cfe)) (q (w 0x2614000860a812f 0x56c08c816503c2 0x87c15b8211124e 0x96419c85f1018e) (w 0x15c400880bd020a 0x13ec05d85a3054e 0x8d401d8197051a 0x1fa000c109003e))) (q (q (w 0xec23c86a30c8e 0x1fe05d85ad0a62 0x65c03f80010125 0x25c21c82350076) (w 0x1fc000898100f6 0x8d401d8439032e 0x603d8097003e 0x17c426e822f0bcd)) (q (w 0x41412c80c70c0a 0x1fe0848011017a 0x133444480890c39 0xe6a044c6470d46) (w 0x123c042847b0676 0x128c06c823109ae 0xab415880890e2e 0x1c4446b81670886))))))) (q (q (q (q (q (q (w 0x191c36d870f08c2 0x16b42d186a30e16 0xb0c2c9857b0176 0x21600f81b50b32) (w 0x188a044c01f0d39 0x185a049c5df079e 0x83a04ec5d3079e 0x171c1f9822f0132)) (q (w 0x59c04e806d0bba 0xa3427d851d0126 0x24e00f82c30af6 0x34c04cc4bf061d) (w 0x1405e80890126 0x21403f80110006 0x1ec04b801f0002 0x25c03a80108003))) (q (q (w 0x11844b6871080eb 0x1a8c36d86fb0102 0x2ec2d685310076 0x1fe00f82c30b26) (w 0x66c0f18299122d 0x6403f807506de 0x1ec04b8001097e 0x52c2f74001803e)) (q (w 0xec0318109022a 0x1d625e807c80c7 0x4e2031c00100c6 0x8ac25d824f0f42) (w 0x4dc27084e70942 0x103c23c846703ea 0x15434c85a30002 0x2ec2d6853105f6)))) (q (q (q (w 0x1a2c031801f0d0a 0xec33f862f0d1a 0x93c1cd847a80f7 0x154413d81b9066e) (w 0x1e8424d82d5073a 0x168c000840f0032 0xbec02a8699060e 0x16b429882a70ae2)) (q (w 0x18c00f86850176 0x19fc317868d0d16 0x425d807b0076 0x403a8001097a) (w 0x1a2401f83f080ab 0x18bc346868b0d0a 0x12f402a801f0cfe 0xfe08680018002))) (q (q (w 0x7c01b83071209 0x132420940558076 0x180c13e83f303e6 0x6430283130bee) (w 0x12f425f803700aa 0x17bc083801f0776 0x15ec000803b0216 0xde153855d0586)) (q (w 0x13541d9801b088d 0x72425180b30a1e 0x171430580190522 0x17fc30185e90bee) (w 0x12f42f885e7097e 0x15ec01b833902be 0x2ec16185310b5a 0x41c01f8479003e))))) (q (q (q (q (w 0x401d810b0bde 0xce4077815e8037 0x6c083803f006e 0x200dc0010216) (w 0x68c2f84037820e 0x13ec00f83230216 0x159c01b8235051a 0x6c05d85ad054e)) (q (w 0x17da01dc03b0002 0x67c2fd403f803e 0x17c425f80190bce 0x42c01f803b0c0a) (w 0x25401b82a70ace 0x25425e801b0002 0x7c1c540018002 0x70403340198d16))) (q (q (w 0x1e8417d831d02b6 0x1a14346862f1026 0x184434580ab003e 0x254000867f0032) (w 0x6400081ce8033 0x1afc00480108003 0x1a0c25e80010d06 0x42c2c240198002)) (q (w 0x2400780130032 0x6610580018002 0x200dc1e70001 0x8f4000401f83ba) (w 0xee0ba8000806f 0x201fc17d0001 0x3ac000405582f2 0x19e074800080c7)))) (q (q (q (w 0x203ac0e70001 0x874000407b81c6 0x1fe068800080fb 0x2040c0df0001) (w 0x89400040858442 0x24e11380008113 0x204ac2230001 0x5b400040978452)) (q (w 0x2a60bb8000813b 0x2059c1ed0001 0x1ec400040cb8436 0x33e2c68000819b) (w 0x2068c3690001 0xdec00040d38c1e 0x37e46c800081b3 0x200cc0190f19))) (q (q (w 0xe1c00040e1919e 0x39e1ca800081c7 0x2074c2a90001 0x213c00040eb852a) (w 0x3c6468800081db 0x2079c9550001 0xb8400040f58756 0x3ee1ed800081ef)) (q (w 0x207ec5c30001 0xd3c0004111868a 0x4661758000822b 0x208ec1ad0001) (w 0xd7c0004127840a 0x4de19e8000825b 0x209cc8290001 0x10c000413b86b6)))))) (q (q (q (q (q (w 0x4f611f80008087 0x209fc2430001 0x16c000414187be 0x51616c800080b7) (w 0x20a5c3e10001 0x80c00040918122 0x58e10b800082a7 0x20b2c43b0001)) (q (w 0x131400041678956 0x5ae1f1800082d3 0x20b6c3210001 0xcac000416f8962) (w 0x5c60b8800082eb 0x2011c0230001 0x9400040298052 0x23e0478000804b))) (q (q (w 0x2013c0270001 0x13f4000417789f2 0xe601c800082f3 0x20bdc1b10001) (w 0x269c000417d84ae 0x60e1dc800082ff 0x32000c3c30001 0x1892006c0e906ae)) (q (w 0x1c84389873b0492 0x92430840e98caa 0x646317868d0d32 0xe620cbc36d0049) (w 0xaec16581d512e2 0x2a402a8037060e 0x5a60b487ee806f 0x5f20cfc8bd0e2d)))) (q (q (q (w 0x4dc0e7816d046a 0x524104413780aa 0x5a4125812b004e 0x3d416d80eb010a) (w 0x4f409b806300ce 0xc3a013c05503f6 0x2a401b82cb01e2 0x54c0db4037860e)) (q (w 0x9c1c084bf006e 0x11d40a18208806f 0x12fc18780b30276 0xdc013809d0152) (w 0x11841b1871680ab 0x25c0db80dd03be 0x6d42cc803700aa 0xfec04a4027804e))) (q (q (w 0x6fc16d81d501d6 0x1a12013c1cf004e 0xce34886890066 0x220201bc7eb01c5) (w 0x1e841494055875a 0x42031c6110d12 0xe940f44067832e 0x2a61d28560813b)) (q (w 0x9c02d80410091 0x2ac0b5807500c2 0x2bc4798360804f 0x1bac00c83d30146) (w 0x65c0e780670df6 0x1bc08040198686 0x19e0088061817a 0x1ba436b80a90c31))))) (q (q (q (q (w 0x27430b40b38de6 0x754014409d8db2 0xbfc02d808f0376 0xa9c2b380b3013a) (w 0x1bc0a481cf01ce 0x1ec0408263017a 0xd0c03380c700fe 0x130c18240298032)) (q (w 0x15ec18d888b0826 0x1c4416181cf07e6 0x1bac387827d0df6 0xa436d812700cf) (w 0x2ac1a180270032 0x3342c082368033 0x20403d807f018e 0x17ec08485d6804f))) (q (q (w 0x9c3c040298602 0x360bb800c804f 0x1a4a047c01f01e5 0xa743e540338066) (w 0x52408f40dd8ae6 0x184088817a81c7 0x3ae04b80e78156 0x3ec0348201071d)) (q (w 0x18407380eb02fe 0xe5c0bd40618156 0x2ac030808100fa 0xb4041803680d3) (w 0xb6040807b00ea 0x1d41a18197074d 0x3743c0403780f6 0xe3a03ec08100f6)))) (q (q (q (w 0x15ec01b807d00de 0xd0c11a802d0586 0x38c03481cf00b6 0x64030807b0102) (w 0xe4c3c0405b8156 0x1a40b68397019a 0x38c01b82a70ace 0x31c03d8081005a)) (q (w 0x16c0e7823500c2 0x661a180ab0032 0xb638b88bd05bd 0x69a00cc38d0031) (w 0x14401bc2c30a36 0x4d42c382f300b7 0xb74164834b037e 0x139c27188a70722))) (q (q (w 0x60c3be815d0196 0x8d400c87ef08ce 0x1c244d6818880c3 0x1e8414b849a80d3) (w 0x1be25186870d16 0x6e0a0801b0299 0x5841dd84f50631 0x100c1fb872080fb)) (q (w 0x5fc08c40838802 0x32e00c88150157 0x163c38781c70e25 0x24405340dd8176) (w 0x8ac042815d0242 0x2460bf80190662 0x5d200dc1710035 0x15c04d40a78242)))))))) (q (q (q (q (q (q (q (w 0x1dc46d40578212 0x11dc04a409b8032 0x57402d409582f2 0x155202dc08902de) (w 0x4cc0c040e38122 0x39e08c817503ee 0x6403b80b9014d 0xbfc0cf40b982c6)) (q (w 0x3a6074833102e6 0x252075c2590ced 0x48c04940f380a2 0x8424f409384a6) (w 0x3d60f487808043 0x2c084807701c1 0x2c605885ee81c3 0x17bc34581090649))) (q (q (w 0xe404840fb8d2a 0xa34198851d0456 0x1c4a01cc0fb0032 0x3ec01c809181ae) (w 0x1b640a786d68073 0x20c020840f05fe 0x12fc02480bb0b1e 0x24401c80fb0032)) (q (w 0x714079403981f6 0x32c015817f1076 0x3f2015c019102a 0x12600c83310456) (w 0x8ac02481cb0111 0x3ec01c80190662 0x104207814e8093 0x1c8438987050dea)))) (q (q (q (w 0xb8c0158049097e 0x3aa015c0fb0072 0x3ec01580bd093e 0xe625e82628057) (w 0x10602a834911e5 0x104375827301b9 0x133408b8083097a 0x3a42b3851d0b1e)) (q (w 0x12fc153828d0176 0x1fc07d80c70032 0x952020c02b00ea 0x195438987050ed2) (w 0x31c02086e30e42 0xe400b807f00ea 0x3ec015807b0102 0x10625f8024802f))) (q (q (w 0x1ec0408039002e 0xcd200bc0fb0056 0x29c026804506ca 0x12dc019402b82ea) (w 0x8e448940338536 0xa1c13f84d88093 0x16b43eb89130472 0x58c05340558176)) (q (w 0x5d40ae80328107 0xce25d802b0106 0x30c081836f0335 0x29c02280570202) (w 0xcc343802b02ea 0x1b6c03685d88057 0x29c015815d00ae 0xa3428e801902ea))))) (q (q (q (q (w 0x3842f7402b8066 0xda015c0190056 0xe8408080510fea 0x57400c8033817e) (w 0x1a048c00502ea 0x2940ec81f505de 0x5c00c88a704a2 0x5d419a84450076)) (q (w 0x23cc1384007800a 0x1a1c12c81090146 0x15c421883dc8077 0x1c343803b054e) (w 0xca003c02b0122 0xce002817502ba 0xee00b841b0645 0x1a1c2f781090781))) (q (q (w 0xc8c01d82348123 0xa9c2b880330122 0xac00b8019000e 0x14001801901ce) (w 0x12fc003c68b0056 0xaec12381148057 0x64c0bc83d10332 0xe40bf80fd016e)) (q (w 0x29400c40338032 0xa842e94091802e 0x132a053c5d50bba 0x1b5c0ef836f030a) (w 0x6a404a80c90dbe 0x12f405381c30602 0x6d428e85a30b32 0x144048828d0176)))) (q (q (q (w 0x96419a8101055a 0x3940198005017a 0x1c00b80190056 0x2561e089808057) (w 0x1c053c4bd0021 0x30e1fc8322817f 0x25437482f50df1 0x15c42cc82190186)) (q (w 0x96425f82a7036a 0x11e401580bf017a 0xae00380170872 0x5c01984bf01c9) (w 0x1c5c143804a8067 0x9642ec81c30122 0xac00c8033017a 0xfac0164033800e))) (q (q (w 0x5c01580330186 0xc04c402b800e 0x2bc05385fc8067 0x12fc18780f70202) (w 0x640a580330296 0x1b6a019c02b000e 0x12f425f801100ce 0x175c0f285d48097)) (q (w 0xc7c46f83010bba 0xc7c03381b50b32 0x77c25f81b50b32 0xc05e82590232) (w 0x12e00c84bd0096 0x12a033c3271221 0x1e003802b0066 0x9ac1bf812f10b5)))))) (q (q (q (q (q (w 0x44c00e83d90496 0xcb404687d901f2 0x25ac0788065065e 0x20ec15c80790582) (w 0x40403280a48057 0x1c0418019070a 0xbd43444033802e 0x11e4346868b0d32)) (q (w 0x1c041802b0872 0x16a015c033002e 0x84015403387f6 0xd9c0804021800e) (w 0x16a015c065115a 0x39c403822b049a 0x14ec01580b10b5e 0x840038019051a))) (q (q (w 0x12e33a80d88057 0x6403280570202 0x12e025801880af 0x12c00581cb02e9) (w 0x222025c021000e 0x201c11580db0302 0x6402b804b0b5e 0xa3429d8017000e)) (q (w 0x462025c0210056 0x15e00c88150cea 0x16e07f87850fe5 0x168c2b8847900dd) (w 0x157403480170176 0x1c0108057054e 0xac05186870096 0x15c207805a80af)))) (q (q (q (w 0x8400b802b0096 0x63c0624057800e 0x196c43d8035050a 0x22c0b3813904a2) (w 0x64073811901a2 0x12c0158021002e 0x15c08080650b5e 0x70c1fd4035800e)) (q (w 0x5600c80150126 0x55a02dc1c300e5 0x46401981df0386 0x1942d781b50b32) (w 0x19401a80150202 0x12c02b85af0202 0xb8c00c802b0d0e 0x39a015c021000e))) (q (q (w 0x840158003000a 0x16401c40218032 0x44263402b816e 0x25c0ae84bd006e) (w 0x4040bf805100ca 0x4600c802b0b5e 0x1ac178804d0085 0xae010800706a2)) (q (w 0x4401585af0155 0xa0400380210032 0x2442003c0070042 0x17bc08480670092) (w 0x12ec03087d7005a 0x5c003807500fe 0x1c03a803a8023 0x840c8802c8043))))) (q (q (q (q (w 0x1c03a807f018e 0x1c24124861a8043 0x1f5c0f486fb0c86 0x166410c802100c2) (w 0x5c0088687036a 0x1c03a807f018e 0x1a2405486928023 0x8634586850c22)) (q (w 0x1d403f82a70ace 0x460038011018e 0x23cc4d6810900a9 0x1f5c016815b097e) (w 0x1fc00b80190186 0xae008800700ea 0x9a016c4bf0021 0x9e03a808100f6))) (q (q (w 0x2cc0f480290139 0xa615385670182 0x66c02e802f1099 0x9cc375402f87d2) (w 0x13c01740358e22 0x11a40c08001041a 0xa41ce80350c52 0xb41538567004e)) (q (w 0x5c00c80110056 0x1d403f807b018e 0x34c0034011800e 0x5e25f80110d36) (w 0x9c03887db04a1 0x4400382a70ace 0x160407a4027802e 0x5c0138025019a)))) (q (q (q (w 0x1d403f80810022 0x1e00380c700f6 0x460a580f7061d 0x12fc003810d0171) (w 0x960868076802f 0x4340034027902e 0x111412280328053 0x59c014809b012e)) (q (w 0x1c00c8083004e 0x402013c01701ca 0x25c4928025804a 0x5c072802702fe) (w 0x40200bc0070032 0x58c0148077070a 0x592013c0190106 0xa3428e80e307f6))) (q (q (w 0xae00c80c306ee 0xb60bf8121012d 0x113c02380430201 0x4b40b286730342) (w 0xa4015802d007e 0x2dc03b81008057 0x9c014802b0016 0x1c0838019002e)) (q (w 0xfd41bb8036802f 0x57402883d1022a 0x25c4988107016e 0x1640bf80fd005a) (w 0x6400b810d0bde 0x8ac1f34017800e 0x16c0af401b8036 0x25c11581df004f))))))) (q (q (q (q (w 0x28c08080450112 0x12f403e85f900be 0x15742cc801b0616 0x43400c82a7036a) (w 0x3bc143401b800e 0x41c015c60b0bce 0x12fc2c2810d0036 0x6400380170bde)) (q (w 0x2c05b80248037 0x1c00c85ef0036 0x28c3b781548017 0xb8c00a85af00d6) (w 0x17e4153855d0196 0x2c08685ef097e 0x24c200ac017000e 0x2c2f78015019e))) (q (q (w 0x8cc0b0400b802e 0xdc0ae8276802b 0x14400a80c306ee 0xc25f802b0202) (w 0x41c24f810d000a 0x1c00585ef017a 0x8ac01340058032 0x6040ef84bd0112)) (q (w 0x6d42cc817101b2 0x12fc00885f90056 0x127c0808107000a 0xc08685ef017a) (w 0xe00380190016 0xe001810b000d 0x2ec2c7819507cd 0x13342f784bd0186)))) (q (q (w 0xc21c80750032 0x64014802b0052 0x1612002c00300fe 0xc005c08100f6) (w 0xbe4252839a8023 0x6a40c5882305fa 0xc7c0ac805300da 0x70c127820903be)) (q (w 0x12fc2fc82190b8a 0x6d429d851d0b32 0x40a384bd051a 0x5c40c08011017a) (w 0x1d403d80070bde 0xc0148019000a 0x3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139523968442761331),(1,13020381299),(3,15033974899),(5,10403119238),(6,93468824289326),(12,1589294),(14,9335137998014544208066),(15,12148170866),(16,856725237611053849039472918554),(17,1099007516392710258),(20,13020307571),(21,1134992878206058543),(24,7969898747490334834823),(30,2332742054721878788405404268511246),(31,15771984011),(32,13893034119),(49,8265123247400605155425),(58,1794203),(63,1286299),(66,12617924778),(67,282280555386464868729455443995),(68,12617859226),(71,139100368879730),(79,129207382007947),(90,94018043199622),(106,1135030265225281660),(111,14698381482),(118,129207314825355),(135,62265066808017147323080719),(141,1008927827197239452),(142,70729318477786623937232943),(146,68009678069482680303869967),(148,873791246241448070),(150,15772041355),(152,7600878292668575506474),(159,16979935389),(162,134704872505458),(168,1892466),(173,6510313560),(175,491568),(178,15772123275),(179,14698561738),(195,16443531378),(198,1085462629361762350),(230,76472638683373868250513522),(231,1499250),(237,797231703320035375),(245,124808731189362),(252,9335137998014610800687),(255,1558296054712582170),(288,1925315),(304,132502560841774),(307,1139540462795399282),(314,12765664862997775466522),(326,432),(333,416),(336,463918595677175822),(339,428),(343,68725987041368),(351,1139539913039519898),(363,98967590600871),(401,9335137998015014060238),(417,1761326),(419,118207299010694),(422,792726998207307791),(427,93469830922286),(430,131956429209744),(452,132506990723272),(454,1892398),(455,93469629595694),(475,107212048482320),(589,193520556802135),(591,113809789468807),(669,3547457),(682,1080944184179867760),(689,3416411),(691,3514715),(696,3514721),(704,67707889381477186628796509),(796,481935743771099215),(1027,1441251945980854319),(1033,1761394),(1034,14698537099),(1050,1013430876800450760),(1054,1139544862318485724),(1104,9335137998014879834326),(1107,139104396075184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0xa4000807f0055 0x1c08580030032 0x2c02085ee8003 0x1c08580010006) (w 0x542001c8130003 0x73c2f740058002 0x2b424f40078002 0x6403a8815023a)) (q (w 0x1a005c0070002 0x137c22640118212 0xb1c04f803f03d6 0x56096816501da) (w 0xd7200bc103000d 0x2b4018401b8022 0x2840ce81db0252 0x23c0e684e30046))) (q (q (w 0x540a28267114e 0x400c8075057e 0x562338017000e 0x20f4011c11b0711) (w 0x228400a8323030e 0x400b800308ce 0x57c11c86108007 0x35408185cd0386)) (q (w 0x4400d80070006 0x4c2001c0050032 0xa3429d8807049a 0x31c01040158032) (w 0x540ae80df0112 0x158c29d88070456 0x4400b829b051a 0x62001c0030032)))) (q (q (q (w 0x74233802303f2 0xc00280170022 0x204c03140058036 0x14005868b0002) (w 0x1a62001c003002e 0x201c00b86110472 0x64001828d0a76 0x73c003810b0022)) (q (w 0xe00480018002 0x2002c2650001 0x96c000400784be 0x2e13480008013) (w 0x2007c00f0001 0x97400040118026 0x5631b80008027 0x2d200bc6c30001))) (q (q (w 0x6600780030022 0xeda00dc2410001 0xbfc35f8303021a 0xc00886b30aaa) (w 0x56a00ec00f0002 0xf431c81ff010e 0x12ec08286c90b02 0xbdc17d85670d6e)) (q (w 0xacc1538301076e 0x6c36581670d76 0x5400b86bf0d66 0x40088003001e) (w 0x1b5200ac013000e 0x126c1578581027e 0xa9c2b881670d76 0x400c86bf06de))))) (q (q (q (w 0x1c0088003001e 0x17d200ac0150026 0x5408780010212 0x560088003001e) (w 0xc008800f068d 0x18e41ce8834802f 0xa8436481510636 0x1aec15980170d6e)) (q (w 0x1acc00d86cb02ce 0x40058005002a 0x540928013000e 0x160088003001e) (w 0xacc150838d0d91 0xd0c35b81670d76 0x1acc00d86cb000a 0x2e00980070002))) (q (q (w 0x2140638275003d 0xb5c0af822b001a 0x6341ab838f037e 0x159c0058051069a) (w 0xd0c1db86b7054e 0x1aec159800504c2 0x7400d86cb02ce 0xc00080190d66)) (w 0x4c17680070026 0x12 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h40 h55 h59 h60 h61 h79 h80 h95 h96 h111 h123 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1381,(R u34 (R u18 Z2557 18) 34),(R Z3933 u12 12)⟩,⟨(R u1 Z420 1),Z1766,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4036 u27 27)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u40 Z2020 40),Z3422,Z4127⟩,⟨Z1072,(R Z2273 u124 124),Z3801,Z1072⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1495 u95 95) u125 125),(R u123 Z2634 123),Z3955⟩,⟨(R Z510 u66 66),(R u98 Z1827 98),Z2965,Z4055⟩,⟨(R u82 (R u65 Z862 65) 82),Z2086,Z3561,Z4145⟩,⟨(R u82 Z1120 82),Z2331,Z3854,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1535,(R (R Z2724 u55 55) u61 61),Z3996⟩,⟨(R u79 Z557 79),Z1892,(R (R u123 Z3068 123) u124 124),Z4088⟩,⟨(R (R Z941 u20 20) u27 27),(R u98 Z2145 98),Z3635,(R (R Z941 u20 20) u27 27)⟩,⟨(R u32 Z1184 32),Z2362,Z3885,(R u32 Z1184 32)⟩⟩,⟨⟨Z333,(R u98 (R u65 Z1695 65) 98),Z2776,(R Z4017 u27 27)⟩,⟨(R u79 Z657 79),(R u98 Z1948 98),(R (R Z3224 u125 125) u128 128),Z4109⟩,⟨Z1027,(R u123 Z2210 123),Z3733,Z1027⟩,⟨Z1254,(R u63 Z2394 63),Z3914,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1388 u92 92) u95 95),(R u98 (R u82 Z2583 82) 98),(R Z3937 u12 12)⟩,⟨(R u1 Z426 1),Z1779,Z2912,(R Z4040 u27 27)⟩,⟨(R u80 (R u79 Z808 79) 80),(R u40 Z2028 40),Z3489,Z4132⟩,⟨(R u18 Z1077 18),(R Z2297 u61 61),Z3816,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1499 u95 95) u125 125),(R u60 Z2652 60),Z3960⟩,⟨Z541,(R u98 Z1840 98),Z2997,Z4059⟩,⟨(R u82 Z901 82),Z2094,Z3595,Z4152⟩,⟨(R (R Z1154 u31 31) u55 55),Z2341,Z3866,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1547 u96 96),(R (R Z2747 u119 119) u125 125),Z4000⟩,⟨Z626,Z1900,(R u60 (R u28 Z3091 28) 60),Z4092⟩,⟨Z960,(R u98 Z2157 98),Z3661,Z960⟩,⟨(R u32 Z1196 32),Z2367,Z3899,(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1732 98),Z2782,Z4022⟩,⟨Z663,(R Z1984 u55 55),(R Z3228 u125 125),Z4114⟩,⟨Z1039,(R Z2218 u111 111),Z3745,Z1039⟩,⟨Z1264,(R u40 Z2446 40),(R Z3920 u12 12),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1470 u31 31) u61 61),Z2598,(R Z3944 u27 27)⟩,⟨(R u65 Z446 65),Z1791,(R (R Z2934 u59 59) u61 61),(R Z4044 u27 27)⟩,⟨(R u80 Z816 80),(R u40 Z2037 40),Z3496,Z4136⟩,⟨(R u18 Z1088 18),Z2311,Z3829,(R u18 Z1088 18)⟩⟩,⟨⟨Z176,(R u32 Z1504 32),Z2680,(R Z3984 u27 27)⟩,⟨(R u79 Z545 79),Z1855,(R Z3015 u124 124),Z4064⟩,⟨(R u82 Z909 82),Z2109,Z3614,Z4157⟩,⟨Z1161,Z2345,Z3875,Z1161⟩⟩,⟨⟨Z300,Z1659,(R (R Z2752 u119 119) u125 125),Z4006⟩,⟨(R u79 Z647 79),(R u34 Z1910 34),Z3197,Z4097⟩,⟨Z967,Z2170,Z3691,Z967⟩,⟨Z1212,Z2374,Z3905,Z1212⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1739 98),Z2794,Z4026⟩,⟨(R Z694 u16 16),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3327,Z4118⟩,⟨Z1053,(R u60 Z2231 60),Z3762,Z1053⟩,⟨Z1277,Z2488,(R Z3924 u12 12),Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1479,(R (R Z2620 u55 55) u59 59),Z3950⟩,⟨(R u65 Z452 65),(R u40 (R u34 Z1800 34) 40),(R u123 Z2941 123),(R Z4049 u27 27)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2070,Z3538,Z4141⟩,⟨(R u82 Z1107 82),(R (R Z2326 u111 111) u125 125),Z3837,(R u82 Z1107 82)⟩⟩,⟨⟨Z194,(R u32 Z1516 32),Z2700,Z3991⟩,⟨(R u79 Z551 79),Z1874,(R u127 (R u123 Z3057 123) 127),Z4083⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2119 34),Z3618,Z4162⟩,⟨(R (R Z1179 u95 95) u119 119),Z2357,Z3881,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1669 1) 34),Z2757,Z4011⟩,⟨Z652,(R u40 (R u34 Z1918 34) 40),(R (R Z3201 u61 61) u64 64),Z4104⟩,⟨(R u82 Z1012 82),(R Z2195 u59 59),Z3718,(R u82 Z1012 82)⟩,⟨Z1227,Z2381,Z3909,Z1227⟩⟩,⟨⟨Z353,Z1746,Z2859,Z4030⟩,⟨(R u80 Z713 80),(R u40 Z2015 40),Z3337,Z4123⟩,⟨Z1064,Z2258,Z3787,Z1064⟩,⟨Z1286,Z2538,(R Z3929 u12 12),Z1286⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u123 Z1382 123),(R u34 (R u18 Z2560 18) 34),(R Z3934 u12 12)⟩,⟨(R u1 Z421 1),Z1769,(R (R Z2907 u119 119) u128 128),(R Z4037 u27 27)⟩,⟨(R u80 (R u79 Z804 79) 80),(R u40 Z2021 40),Z3451,Z4128⟩,⟨Z1074,Z2276,Z3803,Z1074⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1496 u95 95) u125 125),(R u123 Z2640 123),Z3956⟩,⟨Z512,(R u98 Z1828 98),(R u60 Z2966 60),Z4056⟩,⟨(R u82 (R u65 Z864 65) 82),Z2088,Z3589,Z4146⟩,⟨Z1129,Z2332,Z3858,Z1129⟩⟩,⟨⟨(R u65 Z231 65),Z1536,(R (R Z2726 u55 55) u61 61),Z3997⟩,⟨Z562,Z1893,(R u60 Z3085 60),Z4089⟩,⟨Z948,(R u98 Z2148 98),Z3639,Z948⟩,⟨(R u32 Z1190 32),Z2363,Z3886,(R u32 Z1190 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u34 (R Z1729 u2 2) 34),Z2778,Z4018⟩,⟨(R u79 Z658 79),Z1958,(R (R Z3225 u125 125) u128 128),Z4110⟩,⟨Z1032,Z2211,Z3735,Z1032⟩,⟨(R (R Z1256 u26 26) u27 27),(R u63 Z2396 63),Z3915,(R (R Z1256 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1447,(R u98 (R u82 Z2586 82) 98),(R Z3939 u12 12)⟩,⟨(R u65 Z440 65),Z1781,Z2922,(R Z4041 u27 27)⟩,⟨(R u80 (R u79 Z810 79) 80),(R u40 Z2029 40),Z3491,Z4133⟩,⟨(R u18 Z1081 18),(R Z2299 u61 61),Z3817,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,(R u60 Z2655 60),Z3981⟩,⟨Z542,(R u98 Z1841 98),Z2998,Z4060⟩,⟨(R u82 Z903 82),Z2096,Z3596,Z4153⟩,⟨(R (R Z1155 u31 31) u55 55),Z2342,Z3868,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1552 u96 96),(R (R Z2748 u119 119) u125 125),Z4002⟩,⟨Z628,Z1901,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4094⟩,⟨Z961,(R u98 Z2160 98),Z3684,Z961⟩,⟨(R u32 Z1197 32),Z2369,Z3900,(R u32 Z1197 32)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1735 98),Z2783,Z4023⟩,⟨Z664,Z1997,(R Z3229 u128 128),Z4115⟩,⟨Z1043,Z2223,Z3756,Z1043⟩,⟨Z1268,(R (R Z2458 u16 16) u64 64),(R Z3921 u12 12),Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1471 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3945⟩,⟨(R u65 Z447 65),Z1793,(R (R Z2935 u59 59) u61 61),(R Z4045 u27 27)⟩,⟨(R (R u80 Z829 80) u96 96),Z2064,Z3498,Z4137⟩,⟨(R u18 Z1089 18),Z2320,Z3830,(R u18 Z1089 18)⟩⟩,⟨⟨Z184,Z1510,Z2692,Z3985⟩,⟨Z546,Z1866,(R Z3017 u124 124),Z4080⟩,⟨(R u82 Z910 82),Z2111,Z3615,Z4158⟩,⟨Z1167,Z2349,Z3876,Z1167⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1663 1) 34),Z2753,Z4008⟩,⟨(R u79 Z648 79),(R u34 Z1911 34),(R (R Z3198 u61 61) u64 64),Z4098⟩,⟨(R u82 Z997 82),Z2181,Z3697,(R u82 Z997 82)⟩,⟨Z1214,Z2375,Z3906,Z1214⟩⟩,⟨⟨Z345,(R u98 Z1740 98),Z2802,Z4027⟩,⟨(R Z695 u16 16),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3328,Z4119⟩,⟨Z1057,(R u60 Z2235 60),Z3763,Z1057⟩,⟨Z1280,Z2499,(R Z3926 u12 12),Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1481,(R u123 Z2622 123),Z3951⟩,⟨Z455,(R u34 Z1801 34),(R u123 Z2942 123),Z4052⟩,⟨(R u18 (R u1 Z838 1) 18),Z2076,Z3540,Z4142⟩,⟨(R u82 Z1109 82),(R (R Z2328 u111 111) u125 125),Z3841,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1525 u26 26),Z2706,Z3992⟩,⟨Z554,Z1880,(R u127 (R u123 Z3061 123) 127),Z4084⟩,⟨Z917,(R u34 Z2122 34),Z3619,Z4164⟩,⟨(R (R Z1180 u95 95) u119 119),Z2358,Z3882,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z330,(R u98 (R u65 Z1689 65) 98),Z2762,Z4012⟩,⟨Z653,(R u34 Z1922 34),Z3220,Z4105⟩,⟨(R Z1021 u92 92),(R Z2196 u59 59),Z3719,(R Z1021 u92 92)⟩,⟨(R Z1229 u96 96),(R u63 Z2385 63),Z3911,(R Z1229 u96 96)⟩⟩,⟨⟨(R u40 Z369 40),Z1754,(R u40 Z2871 40),Z4031⟩,⟨Z722,(R u40 Z2016 40),Z3339,Z4124⟩,⟨Z1065,Z2262,Z3789,Z1065⟩,⟨(R u82 Z1319 82),Z2539,(R Z3930 u12 12),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 Z1383 123),(R u34 (R u18 Z2561 18) 34),(R Z3935 u12 12)⟩,⟨(R u1 Z423 1),Z1777,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4038 u27 27)⟩,⟨(R u80 (R u79 Z805 79) 80),(R u40 Z2025 40),Z3456,Z4129⟩,⟨Z1075,Z2281,Z3806,Z1075⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1497 u95 95) u125 125),(R Z2643 u119 119),Z3957⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R u98 Z1829 98),(R u60 Z2968 60),Z4057⟩,⟨(R u82 (R u65 Z866 65) 82),Z2089,Z3591,Z4147⟩,⟨(R (R Z1151 u31 31) u55 55),Z2333,Z3860,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1545,Z2736,Z3998⟩,⟨(R Z615 u92 92),Z1894,(R u60 (R u28 Z3086 28) 60),Z4090⟩,⟨Z949,(R u98 Z2151 98),Z3641,Z949⟩,⟨(R u32 Z1191 32),Z2364,(R Z3895 u12 12),(R u32 Z1191 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1730 98),Z2779,Z4020⟩,⟨(R u79 Z659 79),(R u40 Z1959 40),(R (R Z3226 u125 125) u128 128),Z4111⟩,⟨Z1037,(R u123 Z2212 123),Z3738,Z1037⟩,⟨(R (R Z1259 u26 26) u27 27),(R u63 Z2399 63),Z3917,(R (R Z1259 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1464,(R u98 (R u82 Z2587 82) 98),Z3942⟩,⟨(R u65 Z441 65),Z1789,Z2932,(R Z4042 u27 27)⟩,⟨(R u80 (R u79 Z812 79) 80),(R u40 Z2031 40),Z3493,Z4134⟩,⟨(R u18 Z1083 18),(R Z2300 u61 61),Z3823,(R u18 Z1083 18)⟩⟩,⟨⟨Z139,(R u32 Z1502 32),(R Z2670 u20 20),Z3982⟩,⟨(R u79 Z543 79),Z1852,Z3010,Z4061⟩,⟨(R u82 Z906 82),Z2097,Z3602,Z4154⟩,⟨Z1156,Z2343,Z3873,Z1156⟩⟩,⟨⟨(R u65 Z239 65),(R u32 (R u28 Z1617 28) 32),(R Z2749 u119 119),Z4003⟩,⟨(R u79 Z645 79),Z1903,Z3177,Z4095⟩,⟨Z964,(R u98 Z2163 98),Z3686,Z964⟩,⟨(R u32 Z1202 32),Z2370,(R Z3901 u27 27),(R u32 Z1202 32)⟩⟩,⟨⟨Z342,(R u98 Z1736 98),Z2788,Z4024⟩,⟨Z669,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4116⟩,⟨Z1051,(R u60 Z2226 60),Z3758,Z1051⟩,⟨Z1273,(R u80 Z2474 80),(R Z3922 u12 12),Z1273⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3948⟩,⟨(R u65 Z449 65),Z1796,(R (R Z2938 u59 59) u61 61),(R Z4046 u27 27)⟩,⟨Z830,Z2065,Z3500,Z4138⟩,⟨(R u18 Z1094 18),(R (R Z2323 u111 111) u125 125),Z3833,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1514 32),(R Z2694 u124 124),Z3986⟩,⟨Z548,Z1867,(R u127 (R u123 Z3055 123) 127),Z4081⟩,⟨(R u82 Z912 82),Z2114,Z3616,Z4159⟩,⟨(R Z1176 u95 95),Z2354,Z3879,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z322 u15 15),(R u34 (R u1 Z1666 1) 34),Z2755,Z4009⟩,⟨Z650,(R u40 (R u34 Z1916 34) 40),(R (R Z3199 u61 61) u64 64),Z4102⟩,⟨(R u82 Z1000 82),(R Z2191 u59 59),Z3704,(R u82 Z1000 82)⟩,⟨Z1215,Z2377,Z3907,Z1215⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1742 98),Z2804,Z4028⟩,⟨(R u80 Z700 80),(R (R Z2010 u111 111) u119 119),Z3331,Z4120⟩,⟨Z1058,(R u60 Z2240 60),Z3784,Z1058⟩,⟨Z1282,Z2525,(R Z3927 u12 12),Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1490,(R u123 Z2629 123),Z3952⟩,⟨Z488,(R u40 (R u34 Z1810 34) 40),Z2958,Z4053⟩,⟨(R u18 (R u1 Z840 1) 18),Z2077,Z3543,Z4143⟩,⟨(R u82 Z1113 82),Z2329,Z3848,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1533,(R (R Z2721 u55 55) u61 61),Z3994⟩,⟨(R u79 Z555 79),Z1881,(R u127 (R u123 Z3062 123) 127),Z4085⟩,⟨Z936,(R u34 Z2132 34),Z3632,Z4166⟩,⟨(R (R Z1181 u95 95) u119 119),Z2359,Z3883,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 (R u65 Z1692 65) 98),Z2767,Z4015⟩,⟨Z654,(R u98 Z1936 98),Z3222,Z4107⟩,⟨Z1023,(R u123 Z2204 123),Z3722,Z1023⟩,⟨(R Z1234 u96 96),(R u63 Z2388 63),Z3912,(R Z1234 u96 96)⟩⟩,⟨⟨(R Z402 u104 104),Z1763,(R u40 Z2875 40),Z4033⟩,⟨(R u80 (R u79 Z752 79) 80),(R u40 Z2018 40),Z3341,Z4125⟩,⟨Z1069,Z2267,Z3794,Z1069⟩,⟨(R u82 Z1323 82),Z2541,(R Z3931 u12 12),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 Z1387 123),(R u98 (R u82 Z2577 82) 98),(R Z3936 u12 12)⟩,⟨(R u1 Z424 1),Z1778,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4039 u27 27)⟩,⟨(R u80 (R u79 Z807 79) 80),(R u40 Z2026 40),Z3488,Z4130⟩,⟨Z1076,Z2285,Z3813,Z1076⟩⟩,⟨⟨(R u65 Z128 65),(R Z1498 u125 125),Z2647,Z3958⟩,⟨(R u79 Z539 79),(R u98 Z1839 98),(R Z2990 u26 26),Z4058⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),Z2091,Z3594,Z4148⟩,⟨(R (R Z1153 u31 31) u55 55),Z2339,Z3861,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),Z1546,Z2745,Z3999⟩,⟨Z618,Z1898,(R u60 (R u28 Z3087 28) 60),Z4091⟩,⟨Z951,(R u98 Z2154 98),Z3642,Z951⟩,⟨Z1192,Z2365,Z3896,Z1192⟩⟩,⟨⟨Z336,(R u98 Z1731 98),Z2781,Z4021⟩,⟨(R u79 Z660 79),(R u40 Z1962 40),(R (R Z3227 u125 125) u128 128),Z4113⟩,⟨Z1038,(R u123 Z2216 123),Z3739,Z1038⟩,⟨Z1262,Z2435,(R Z3918 u12 12),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1469 u31 31) u61 61),Z2594,Z3943⟩,⟨(R u65 Z443 65),Z1790,(R (R Z2933 u59 59) u61 61),(R Z4043 u27 27)⟩,⟨(R u80 Z814 80),(R u40 Z2034 40),Z3495,Z4135⟩,⟨(R u18 Z1087 18),(R Z2302 u61 61),Z3826,(R u18 Z1087 18)⟩⟩,⟨⟨Z173,(R u32 Z1503 32),Z2679,(R Z3983 u27 27)⟩,⟨(R u79 Z544 79),Z1854,(R Z3013 u124 124),Z4062⟩,⟨(R u82 Z907 82),Z2103,Z3613,Z4155⟩,⟨Z1158,Z2344,Z3874,Z1158⟩⟩,⟨⟨(R Z298 u66 66),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2750 u119 119) u125 125),Z4005⟩,⟨(R u79 Z646 79),(R u40 (R u34 Z1906 34) 40),Z3194,Z4096⟩,⟨Z966,Z2166,Z3690,Z966⟩,⟨Z1211,Z2371,Z3902,Z1211⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1737 98),Z2793,Z4025⟩,⟨Z671,(R (R Z2006 u104 104) u111 111),Z3317,Z4117⟩,⟨Z1052,(R u60 Z2229 60),Z3759,Z1052⟩,⟨Z1274,(R (R (R Z2482 u104 104) u111 111) u128 128),(R (R Z3923 u12 12) u27 27),Z1274⟩⟩⟩,⟨⟨⟨Z88,Z1478,(R (R Z2619 u55 55) u59 59),Z3949⟩,⟨(R u65 Z450 65),Z1799,(R u123 Z2940 123),(R Z4047 u27 27)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2067,Z3536,Z4140⟩,⟨(R u82 Z1103 82),(R (R Z2325 u111 111) u125 125),Z3835,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u32 Z1515 32),(R Z2697 u124 124),Z3990⟩,⟨(R u79 Z550 79),Z1872,(R u127 (R u123 Z3056 123) 127),Z4082⟩,⟨(R u82 Z914 82),Z2117,Z3617,Z4161⟩,⟨(R (R Z1177 u95 95) u119 119),Z2356,Z3880,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z328 79),(R u34 (R u1 Z1668 1) 34),Z2756,Z4010⟩,⟨Z651,(R u40 (R u34 Z1917 34) 40),(R (R Z3200 u61 61) u64 64),Z4103⟩,⟨(R u82 Z1009 82),(R Z2193 u59 59),Z3716,(R u82 Z1009 82)⟩,⟨Z1218,Z2380,Z3908,Z1218⟩⟩,⟨⟨Z349,(R u98 (R Z1745 u66 66) 98),Z2805,Z4029⟩,⟨(R u80 Z701 80),(R u40 Z2013 40),Z3335,Z4121⟩,⟨Z1063,Z2253,Z3786,Z1063⟩,⟨Z1285,Z2537,(R Z3928 u12 12),Z1285⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1494 u95 95),Z2630,Z3954⟩,⟨Z492,(R u40 (R u34 Z1811 34) 40),(R Z2963 u125 125),Z4054⟩,⟨(R u82 (R u65 Z859 65) 82),Z2083,Z3553,Z4144⟩,⟨(R u82 Z1115 82),Z2330,Z3849,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1534,(R (R Z2722 u55 55) u61 61),Z3995⟩,⟨(R u79 Z556 79),Z1886,(R u127 (R u123 Z3063 123) 127),Z4086⟩,⟨(R (R Z938 u20 20) u27 27),(R u34 Z2134 34),Z3633,(R (R Z938 u20 20) u27 27)⟩,⟨Z1182,Z2361,Z3884,Z1182⟩⟩,⟨⟨Z332,(R u98 (R u65 Z1694 65) 98),Z2768,Z4016⟩,⟨(R u79 Z656 79),(R u98 Z1937 98),Z3223,Z4108⟩,⟨Z1025,Z2205,Z3724,Z1025⟩,⟨Z1235,(R u63 Z2390 63),Z3913,Z1235⟩⟩,⟨⟨Z406,Z1765,(R (R Z2881 u55 55) u64 64),(R Z4034 u27 27)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u40 Z2019 40),Z3388,Z4126⟩,⟨Z1070,(R Z2270 u124 124),Z3799,Z1070⟩,⟨(R u82 Z1332 82),(R u34 (R u18 Z2551 18) 34),(R Z3932 u12 12),(R u82 Z1332 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
