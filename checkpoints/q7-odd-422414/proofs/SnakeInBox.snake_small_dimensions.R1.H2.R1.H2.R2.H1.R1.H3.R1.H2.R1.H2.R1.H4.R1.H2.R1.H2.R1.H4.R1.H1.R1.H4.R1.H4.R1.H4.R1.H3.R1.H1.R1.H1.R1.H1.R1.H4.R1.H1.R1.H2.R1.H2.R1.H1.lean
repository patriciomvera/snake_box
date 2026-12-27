import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 103916399648923) (lf 139103322218653) (lf 3375457)) (node (lf 12013707411) (lf 13490512009) (lf 1925227) (lf 123154966773776)) (node (lf 126455515512999) (lf 53331750363153) (lf 16443662563) (lf 138553901154406)) (node (lf 26941189333009) (lf 14564384967) (lf 3326211) (lf 26941189333009))) (node (node (lf 11208351879) (lf 12685107381) (lf 53332555800657) (lf 3457387)) (node (lf 10256777027746147745798) (lf 129207314800843) (lf 68727060930667) (lf 1277980)) (node (lf 1400875) (lf 132506252353681) (lf 139104664576213) (lf 1400875)) (node (lf 8855234388183685070992) (lf 123709622509781) (lf 3162411) (lf 8855234388183685070992))) (node (node (lf 11476885643) (lf 1515697) (lf 16242229475) (lf 3473779)) (node (lf 120407060603019) (lf 14832771277) (lf 139104396091565) (lf 1917034)) (node (lf 1053944578930204810) (lf 133605361377491) (lf 1693423836420964408) (lf 1053944578930204810)) (node (lf 1482805) (lf 121510733439131) (lf 3359035) (lf 1482805))) (node (node (lf 927820697673220230) (lf 118210990497927) (lf 127008828350631) (lf 3473789)) (node (lf 1843345) (lf 114363102478534) (lf 132507057856689) (lf 131955757547606)) (node (lf 26941189316623) (lf 16443482325) (lf 139104060407996) (lf 26941189316623)) (node (lf 170428060712982) (lf 53332555702301) (lf 3260743) (lf 170428060712982)))) (node (node (node (lf 9799024774) (lf 103366643826858) (lf 9298154428528259072156) (lf 3514795)) (node (lf 12013756563) (lf 15638143177) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 7046832169) (lf 123709085573321) (lf 134706483716275) (lf 133057014022256)) (node (lf 132503030849709) (lf 972895731106496662) (lf 3482023) (lf 132503030849709))) (node (node (lf 7305658333200028598407) (lf 103916399665309) (lf 12987084341976450695248) (lf 3309933)) (node (lf 117657878806662) (lf 981897982156300426) (lf 68726792478765) (lf 119857237147676)) (node (lf 58827026554891) (lf 1728595) (lf 138554908754132) (lf 58827026554891)) (node (lf 63225475784723) (lf 119311441666201) (lf 3408175) (lf 63225475784723))) (node (node (lf 24740957921293) (lf 1745097) (lf 57731273252903) (lf 3375481)) (node (lf 837755303000948874) (lf 1695823) (lf 1135037413930401964) (lf 123156980039726)) (node (lf 4094042157) (lf 1089988771796639890) (lf 68727329366109) (lf 4094042157)) (node (lf 7852204085) (lf 120960977617050) (lf 3506491) (lf 7852204085))) (node (node (lf 44533509398537) (lf 127007486173319) (lf 7584161895) (lf 3408255)) (node (lf 1482921) (lf 113813011087502) (lf 132506990739632) (lf 126458467762266)) (node (lf 1360112928808026126) (lf 52232775721043) (lf 1056893) (lf 1360112928808026126)) (node (lf 466985) (lf 123709890977997) (lf 3490127) (lf 466985)))) (node (node (node (lf 2617368583) (lf 102816283967642) (lf 6510338127) (lf 3359079)) (node (lf 15944596496403) (lf 58829040082955) (lf 130307900334251) (lf 113259898847256)) (node (lf 11342766217) (lf 123709085573265) (lf 133605898215603) (lf 11342766217)) (node (lf 11879702673) (lf 53332287348761) (lf 3490065) (lf 11879702673))) (node (node (lf 900812294115631238) (lf 16980091061) (lf 15101305041) (lf 3441009)) (node (lf 10330573028832560988168) (lf 6241755211) (lf 13429788191944845393964) (lf 138548935098396)) (node (lf 129205167038635) (lf 50033618214931) (lf 1990887) (lf 129205167038635)) (node (lf 11289920815357093109778) (lf 977398781112287384) (lf 3522863) (lf 11289920815357093109778))) (node (node (lf 96216999387275) (lf 56630687948871) (lf 1612345848116068390) (lf 3473785)) (node (lf 14832345243) (lf 12322785372643846045710) (lf 62129722695729) (lf 128655343566906)) (node (lf 12684992683) (lf 6241853525) (lf 14020102025498287898684) (lf 12684992683)) (node (lf 16443154611) (lf 53332555817037) (lf 3547567) (lf 16443154611))) (node (node (lf 14026940559) (lf 1646665) (lf 7584161865) (lf 3539327)) (node (lf 3154452519) (lf 53331750412361) (lf 1990771) (lf 126458870415456)) (node (lf 96218744414351) (lf 52232641470487) (lf 1056865) (lf 96218744414351)) (node (lf 12416524441) (lf 121510733455517) (lf 3490135) (lf 12416524441)))) (node (node (node (lf 9597689991) (lf 68723570860061) (lf 12913153249393756520526) (lf 3539303)) (node (lf 954862087519248530) (lf 12175328513094859710474) (lf 129758144315562) (lf 126454038577176)) (node (lf 15637815465) (lf 132505178579089) (lf 7852679253) (lf 15637815465)) (node (lf 16174686381) (lf 5973385241) (lf 3490077) (lf 16174686381))) (node (node (lf 5033517067) (lf 9298010295745849426076) (lf 63229100089443) (lf 3539313)) (node (lf 50031738724379) (lf 7315628109) (lf 132507057873069) (lf 1753174)) (node (lf 129205167022219) (lf 12470512453668838203410) (lf 7852597305) (lf 129205167022219)) (node (lf 102266662445202) (lf 12765570287955625000986) (lf 3424567) (lf 102266662445202))) (node (node (lf 113811198713999) (lf 118211393167559) (lf 15638257831) (lf 3375485)) (node (lf 1843357) (lf 114912858300615) (lf 13577380161132188991536) (lf 126457662455886)) (node (lf 15906349229) (lf 14832804051) (lf 139104127525053) (lf 15906349229)) (node (lf 9002857885867424759956) (lf 68725718605901) (lf 3293509) (lf 9002857885867424759956))) (node (node (lf 5570224147) (lf 7047094345) (lf 132506789159081) (lf 102264245534736)) (node (lf 96218610196615) (lf 62127843434513) (lf 1666395641519816786) (lf 138553498501216)) (node (lf 96218677297294) (lf 12617996333166656798742) (lf 3195139) (lf 96218677297294)) (node (lf 1414163272303001626) (lf 139103322218709) (lf 3490139) (lf 1414163272303001626))))) (node (node (node (node (lf 1138823) (lf 103916399583387) (lf 139103053717661) (lf 3408225)) (node (lf 14161191059) (lf 14564335817) (lf 59930565173291) (lf 126453501706256)) (node (lf 126455112851590) (lf 62128917192721) (lf 16443662547) (lf 131957099724906)) (node (lf 62125695688745) (lf 14430134471) (lf 3350935) (lf 62125695688745))) (node (node (lf 13355835527) (lf 12685107373) (lf 106390194929471084095537232) (lf 3506539)) (node (lf 118207768879251) (lf 120410416439435) (lf 62129722712141) (lf 102265050841116)) (node (lf 32438747504683) (lf 8265082710607389065360) (lf 139104664576181) (lf 32438747504683)) (node (lf 1466419) (lf 119311441764505) (lf 3244331) (lf 1466419))) (node (node (lf 13624369291) (lf 12617973936) (lf 16242262243) (lf 3539315)) (node (lf 120409073885339) (lf 15906513101) (lf 139104127393965) (lf 1966192)) (node (lf 1053944579064422538) (lf 120410953375891) (lf 1693423836420833336) (lf 1053944579064422538)) (node (lf 3825639475) (lf 121510733373595) (lf 3391803) (lf 3825639475))) (node (node (lf 927837190347636870) (lf 127007083520135) (lf 15503777959) (lf 3539325)) (node (lf 123155772539024) (lf 936862535504150670) (lf 132507057660081) (lf 133055269191766)) (node (lf 1360113478899417126) (lf 14832803989) (lf 1139544861982818492) (lf 1360113478899417126)) (node (lf 170427658059798) (lf 68725987057693) (lf 3162443) (lf 170427658059798)))) (node (node (node (lf 1105927) (lf 103366643826842) (lf 9298167940976408625308) (lf 3539297)) (node (lf 14161240211) (lf 15638012041) (lf 1630362445917274154) (lf 138548129792016)) (node (lf 7046897705) (lf 132505178595529) (lf 16309313747) (lf 138554572243056)) (node (lf 11879702697) (lf 1777753) (lf 3514795) (lf 11879702697))) (node (node (lf 22541666230281) (lf 139100906021045) (lf 12987084341976450662480) (lf 3342701)) (node (lf 48929945346069) (lf 1053955576194228362) (lf 68727060930637) (lf 123155772080156)) (node (lf 10994520702001000833034) (lf 63228026200147) (lf 138554908754100) (lf 10994520702001000833034)) (node (lf 3959840787) (lf 123709622493337) (lf 3440943) (lf 3959840787))) (node (node (lf 918828892453707914) (lf 1745101) (lf 56631493189671) (lf 3408249)) (node (lf 981870491076804746) (lf 44535523139655) (lf 1135039063399170220) (lf 119859250413626)) (node (lf 7315267629) (lf 1089990970819895442) (lf 14020102025498824900700) (lf 7315267629)) (node (lf 12416622771) (lf 120960977551514) (lf 3522875) (lf 12416622771))) (node (node (lf 10035244958226898321416) (lf 963883583378350214) (lf 62129454243881) (lf 3441023)) (node (lf 1482925) (lf 1712209) (lf 132506990543024) (lf 128657491050586)) (node (lf 97318524510375) (lf 52232775721031) (lf 8658067569) (lf 97318524510375)) (node (lf 466969) (lf 139103322218715) (lf 3162451) (lf 466969)))) (node (node (node (lf 4764852231) (lf 1548349) (lf 6376087639) (lf 3408231)) (node (lf 29139004497941) (lf 58829979639883) (lf 130307900137643) (lf 117657945423896)) (node (lf 15637749927) (lf 132505178595473) (lf 1099011914909499570) (lf 15637749927)) (node (lf 16174686383) (lf 5973401625) (lf 3277079) (lf 16174686383))) (node (node (lf 1138699) (lf 16980091053) (lf 15101272273) (lf 3457393)) (node (lf 7969822186296669536392) (lf 7315497035) (lf 13429788193594314162220) (lf 1425454)) (node (lf 102816082649227) (lf 63227757748243) (lf 1990871) (lf 102816082649227)) (node (lf 102816485367955) (lf 1008925627905540248) (lf 3309875) (lf 102816485367955))) (node (node (lf 113809185431691) (lf 56630151012359) (lf 1612345298024710182) (lf 3539321)) (node (lf 14832607389) (lf 12322848423588720623630) (lf 62129722499121) (lf 131953878499386)) (node (lf 15906218155) (lf 7852466261) (lf 139104664527069) (lf 15906218155)) (node (lf 12685090997) (lf 68725987057755) (lf 3178821) (lf 12685090997))) (node (node (lf 14027202705) (lf 5973286983) (lf 7584161833) (lf 83572547584016)) (node (lf 6912548903) (lf 62127843434569) (lf 64329148555347) (lf 128657893703776)) (node (lf 96768768688294) (lf 47834326425623) (lf 8657969249) (lf 96768768688294)) (node (lf 101716906541208) (lf 139103053766861) (lf 3539287) (lf 101716906541208)))) (node (node (node (lf 11208302727) (lf 68723570810909) (lf 1843297) (lf 3359083)) (node (lf 1237015) (lf 120410416455883) (lf 1062978719843958954) (lf 131951596797976)) (node (lf 12416524425) (lf 132506252353737) (lf 7852679221) (lf 12416524425)) (node (lf 11879653521) (lf 6510288969) (lf 3178789) (lf 11879653521))) (node (node (lf 10403045515) (lf 12685090993) (lf 194620672491619) (lf 3359091)) (node (lf 102814874558611) (lf 14027432139) (lf 139104127639757) (lf 1785946)) (node (lf 837765199746654346) (lf 120410953392339) (lf 8657903673) (lf 837765199746654346)) (node (lf 133053390684339) (lf 12765570287955624935450) (lf 3473719) (lf 133053390684339))) (node (node (lf 113811198697611) (lf 127007486189767) (lf 128108608413863) (lf 3391869)) (node (lf 1253521) (lf 114912858300559) (lf 13577380161132188794928) (lf 131955220676686)) (node (lf 15906218125) (lf 16443416787) (lf 139104597410012) (lf 15906218125)) (node (lf 3825623079) (lf 68725718605853) (lf 3342661) (lf 3825623079))) (node (node (lf 3422773267) (lf 14027399367) (lf 131957033582760) (lf 113259361976336)) (node (lf 127005338443943) (lf 62128917192781) (lf 1666395641519816754) (lf 128658296356966)) (node (lf 1450033) (lf 12617996332616565440534) (lf 3219847) (lf 1450033)) (node (lf 1414163272302936090) (lf 123709890928797) (lf 3539291) (lf 1414163272302936090))))) (node (node (node (node (lf 1204359) (lf 102816351084699) (lf 139103053652125) (lf 3440993)) (node (lf 10403111059) (lf 15638077641) (lf 59930564976683) (lf 128652524994576)) (node (lf 1384489) (lf 123709085573325) (lf 16443662515) (lf 133056611369066)) (node (lf 62125695688721) (lf 14430134423) (lf 3416479) (lf 62125695688721))) (node (node (lf 11208417415) (lf 12685107357) (lf 12986944728738600517712) (lf 3178861)) (node (lf 118207768879239) (lf 129206509461643) (lf 62129722712109) (lf 113260167282716)) (node (lf 58827026571307) (lf 8855378520966094717072) (lf 134706483601589) (lf 58827026571307)) (node (lf 3959857203) (lf 123709622509769) (lf 3309867) (lf 3959857203))) (node (node (lf 13624500363) (lf 178126521466952) (lf 1892455) (lf 3309941)) (node (lf 120409073868947) (lf 15906611405) (lf 1135039063399416012) (lf 1982578)) (node (lf 4094009387) (lf 133605361344659) (lf 1693423835615526968) (lf 4094009387)) (node (lf 4094074931) (lf 120410684874907) (lf 3440955) (lf 4094074931))) (node (node (lf 1187857) (lf 127008023109831) (lf 1044962122311188646) (lf 3359103)) (node (lf 160532187676712) (lf 114363102478478) (lf 132506789224625) (lf 138552827412566)) (node (lf 1360113478899417102) (lf 9003002018649834406036) (lf 1056863) (lf 1360113478899417102)) (node (lf 1515577) (lf 68725718491165) (lf 3440975) (lf 1515577)))) (node (node (node (lf 4764803079) (lf 103366643761306) (lf 6510338139) (lf 3162467)) (node (lf 14161436819) (lf 8560262142083443769480) (lf 1630361895557480490) (lf 85772107743256)) (node (lf 11879653543) (lf 114912858284177) (lf 16309313715) (lf 138554706460786)) (node (lf 97318524493969) (lf 53332287348809) (lf 3547567) (lf 97318524493969))) (node (node (lf 756688309946753158) (lf 139100906021037) (lf 12987084341976316444752) (lf 3375473)) (node (lf 48929945346057) (lf 1053962173263995018) (lf 68727060930605) (lf 126454307012636)) (node (lf 102816082665643) (lf 63227623530515) (lf 134706416484532) (lf 102816082665643)) (node (lf 7718002739) (lf 123709622395033) (lf 3457327) (lf 7718002739))) (node (node (lf 1171471) (lf 14228750536) (lf 1612345848116297798) (lf 3424633)) (node (lf 10478164998020038606868) (lf 44535523106831) (lf 1974385) (lf 123157785346106)) (node (lf 7315365933) (lf 1744981) (lf 14020102025498824900668) (lf 7315365933)) (node (lf 12685058227) (lf 120410617757850) (lf 3326269) (lf 12685058227))) (node (node (lf 10035389073414974177288) (lf 1035941177416278150) (lf 7047274569) (lf 3473791)) (node (lf 12081004712) (lf 53331750412365) (lf 132506722107568) (lf 131956025983066)) (node (lf 97318524510351) (lf 52232775720983) (lf 8658067553) (lf 97318524510351)) (node (lf 3825541145) (lf 123709890977949) (lf 3359063) (lf 3825541145)))) (node (node (node (lf 4764917767) (lf 68723570860085) (lf 6376087631) (lf 3424615)) (node (lf 46731190542357) (lf 50033081278475) (lf 129758144512202) (lf 119856968712216)) (node (lf 12416589993) (lf 132506252353741) (lf 2007157) (lf 12416589993)) (node (lf 132503030849681) (lf 6510288981) (lf 3490073) (lf 132503030849681))) (node (node (lf 2885804043) (lf 16980091037) (lf 123709823844560) (lf 3482023)) (node (lf 1269787) (lf 6241787981) (lf 139104396091627) (lf 1523770)) (node (lf 129205167055019) (lf 63228026183699) (lf 1892567) (lf 129205167055019)) (node (lf 133603213615283) (lf 1794139) (lf 3359031) (lf 133603213615283))) (node (node (lf 96216999387271) (lf 56630687883271) (lf 15638257891) (lf 3187075)) (node (lf 1286297) (lf 12322848423588720590862) (lf 62129454063665) (lf 119860592590926)) (node (lf 12685025453) (lf 7852499029) (lf 139104664527037) (lf 12685025453)) (node (lf 16443187381) (lf 53332555816989) (lf 3195205) (lf 16443187381))) (node (node (lf 7674638247921714299016) (lf 7047028807) (lf 132506789404873) (lf 85771570872336)) (node (lf 6912598055) (lf 62128917192783) (lf 64329148555315) (lf 131956428636256)) (node (lf 96768768688270) (lf 12617996333166656897094) (lf 3162371) (lf 96768768688270)) (node (lf 1531963) (lf 121510733389981) (lf 3391835) (lf 1531963)))) (node (node (node (lf 13355786375) (lf 68723570745373) (lf 53332690051161) (lf 3391851)) (node (lf 1677910035) (lf 129206509478091) (lf 129207784521898) (lf 133051108442136)) (node (lf 15637881001) (lf 123709085524113) (lf 68727329415221) (lf 15637881001)) (node (lf 16174686377) (lf 6510288921) (lf 3309861) (lf 16174686377))) (node (node (lf 11476787339) (lf 1548473) (lf 194621209362531) (lf 3391859)) (node (lf 120407060603027) (lf 14832738507) (lf 139104127639725) (lf 1835104)) (node (lf 1053944579064430763) (lf 133605361361107) (lf 7047159865) (lf 1053944579064430763)) (node (lf 133052988022930) (lf 12765570287405265141786) (lf 3506487) (lf 133052988022930))) (node (node (lf 113811198697607) (lf 113812943986823) (lf 15504007367) (lf 3416479)) (node (lf 15100747921) (lf 114912858267791) (lf 13577380161131920359472) (lf 138552290541646)) (node (lf 1433647) (lf 14832836821) (lf 139104597409980) (lf 1433647)) (node (lf 170428060811302) (lf 68725987057749) (lf 3162439) (lf 170428060811302))) (node (node (lf 5570453523) (lf 14564270279) (lf 128108541313192) (lf 117657408552976)) (node (lf 127005338427527) (lf 53331750395921) (lf 1666395641519685682) (lf 131956831289446)) (node (lf 26941189365777) (lf 119311441748167) (lf 3285391) (lf 26941189365777)) (node (lf 1414162721943142426) (lf 139103322218701) (lf 3293535) (lf 1414162721943142426))))) (node (node (node (node (lf 1204363) (lf 846779546229620890) (lf 8265136760400524181660) (lf 3490145)) (node (lf 12013723795) (lf 14027399305) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 3825606697) (lf 132505178595533) (lf 134706483716307) (lf 138554169589866)) (node (lf 11879702701) (lf 14430036119) (lf 3449251) (lf 11879702701))) (node (node (lf 13356032135) (lf 16980091067) (lf 12987084341976450695256) (lf 3244397)) (node (lf 83573018345606) (lf 129207314768011) (lf 68726792478797) (lf 117658213859356)) (node (lf 58827831894059) (lf 8855446076609772716176) (lf 139104664330421) (lf 58827831894059)) (node (lf 7717953587) (lf 123709622509721) (lf 3359023) (lf 7717953587))) (node (node (lf 15944059559947) (lf 1679561) (lf 57731273482279) (lf 3252619)) (node (lf 120409073868939) (lf 15906480269) (lf 1080994218401956012) (lf 2064508)) (node (lf 7315234859) (lf 981902380739747986) (lf 2072701) (lf 7315234859)) (node (lf 4094107701) (lf 120960977617098) (lf 3473723) (lf 4094107701))) (node (node (lf 44533509398543) (lf 118211393151111) (lf 1908841) (lf 3383707)) (node (lf 1417385) (lf 114363102445710) (lf 132506990739664) (lf 123159932829786)) (node (lf 1360113478899384334) (lf 1761367) (lf 25636634718) (lf 1360113478899384334)) (node (lf 466997) (lf 123709890978005) (lf 3457359) (lf 466997)))) (node (node (node (lf 1543626759) (lf 846779546229620890) (lf 6510338135) (lf 3309923)) (node (lf 7748434236364146507923) (lf 1663051) (lf 130307900334283) (lf 1245208)) (node (lf 12416524455) (lf 132506252353743) (lf 16309182643) (lf 12416524455)) (node (lf 132503030849705) (lf 6510288983) (lf 3383707) (lf 132503030849705))) (node (node (lf 900803498022609030) (lf 139100906021021) (lf 15101305049) (lf 3408241)) (node (lf 10330573028832560988180) (lf 5436448843) (lf 13429734148749316948012) (lf 131951865233436)) (node (lf 129204361732267) (lf 63228026216531) (lf 138554908508340) (lf 129204361732267)) (node (lf 7717937171) (lf 1008925627905638552) (lf 3506479) (lf 7717937171))) (node (node (lf 43433863553039) (lf 1630279) (lf 1612345848116297766) (lf 3449251)) (node (lf 12684861595) (lf 12322848423588720623686) (lf 62129722695761) (lf 126456320278586)) (node (lf 11879686315) (lf 5973385299) (lf 14020102025498824769596) (lf 11879686315)) (node (lf 12148170901) (lf 1810525) (lf 3350935) (lf 12148170901))) (node (node (lf 11879456911) (lf 1035945575462789254) (lf 7047274537) (lf 3506559)) (node (lf 1368103) (lf 62127843434573) (lf 1085497268139327664) (lf 138553095848026)) (node (lf 97318524477583) (lf 52232641470535) (lf 1056881) (lf 97318524477583)) (node (lf 12416622745) (lf 139103053766869) (lf 3424599) (lf 12416622745)))) (node (node (node (lf 4765048839) (lf 68723570860077) (lf 6376054863) (lf 3457383)) (node (lf 810733705035423890) (lf 58829174300683) (lf 129758144512170) (lf 123155503644696)) (node (lf 11879653513) (lf 123709085556881) (lf 8389566579) (lf 11879653513)) (node (lf 11879686289) (lf 53332287332377) (lf 3522841) (lf 11879686289))) (node (node (lf 5033287691) (lf 139100905971869) (lf 1859683) (lf 3506545)) (node (lf 50029725442059) (lf 7315529805) (lf 132507057873101) (lf 1687630)) (node (lf 129204361715851) (lf 12470404365078758055954) (lf 16242229462) (lf 129204361715851)) (node (lf 133603213598867) (lf 12765570287955625001034) (lf 3408183) (lf 133603213598867))) (node (node (lf 113809185431687) (lf 12027664488512367419398) (lf 15638257863) (lf 3219847)) (node (lf 1286289) (lf 12322848423038629232654) (lf 13577380161132188991568) (lf 123159127523406)) (node (lf 15906250925) (lf 14564368595) (lf 139104664395965) (lf 15906250925)) (node (lf 16443220149) (lf 68725718605909) (lf 3227973) (lf 16443220149))) (node (node (lf 1204243) (lf 5973352521) (lf 132506789404841) (lf 1179664)) (node (lf 6912532487) (lf 53331750412305) (lf 64329148424243) (lf 133055940280416)) (node (lf 96768768655502) (lf 12617996333166656897046) (lf 3187075) (lf 96768768655502)) (node (lf 1414163272303001642) (lf 139103053766813) (lf 3473755) (lf 1414163272303001642)))) (node (node (node (lf 10134610055) (lf 11658617006051033448476) (lf 53332690051153) (lf 3441003)) (node (lf 5838675991) (lf 129207314784459) (lf 1941613) (lf 138548666662936)) (node (lf 8560118009301034123400) (lf 132505178546321) (lf 13724936101522781667380) (lf 8560118009301034123400)) (node (lf 16174686353) (lf 5973286937) (lf 3326245) (lf 16174686353))) (node (node (lf 13624270987) (lf 1548465) (lf 15705358563) (lf 3424627)) (node (lf 102814874558603) (lf 15906480331) (lf 139104396091597) (lf 1884262)) (node (lf 1053937981860438154) (lf 120410819158163) (lf 1693423836420964440) (lf 1053937981860438154)) (node (lf 133053390676114) (lf 121510733439179) (lf 3522871) (lf 133053390676114))) (node (node (lf 783705509597364358) (lf 127008023060679) (lf 15504007335) (lf 3441021)) (node (lf 1843353) (lf 113813078204559) (lf 132507057856721) (lf 123159664394326)) (node (lf 26941189349391) (lf 16443449557) (lf 139104597278908) (lf 26941189349391)) (node (lf 170428060811286) (lf 68725987057741) (lf 3211591) (lf 170428060811286))) (node (node (lf 10403094675) (lf 15638012103) (lf 131957033337000) (lf 119856431841296)) (node (lf 95668787273862) (lf 62128917192777) (lf 1666395090623021106) (lf 133056342933606)) (node (lf 62125695688749) (lf 14564384979) (lf 3293443) (lf 62125695688749)) (node (lf 103916399648939) (lf 123709890863261) (lf 3318163) (lf 103916399648939))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3e34081850d91 0xb92388c2830499 0x1842389c2e904f6 0x193c2d547158cce) (w 0x1c6623486f08e2f 0x1a6a38dc39d0d31 0x17a34dc6f5073a 0x214105471d807a)) (q (w 0x1c6e38d86f08e3f 0x18c2390c64f0c99 0x932391c64d0c9e 0x199c2d343a98752) (w 0x1c9e32786048e4b 0x1cae21587298c9a 0x11a429f472d8a86 0x19be33785668e5f))) (q (q (w 0x1cc62c786650acd 0x199c32447338c92 0x180433386648e6b 0x1cde21586658ace) (w 0x1cbc22687150c91 0x199c2e0473988d2 0x1b0c18186768e77 0x17642ff859c8e7b)) (q (w 0x150a39fc24501ca 0x162430b47418e66 0x1cba3a2c4530e87 0x1cd42da47478e66) (w 0x1d2615083c68e6b 0x223a5c1350411 0x1c423a6c01f007e 0x1d46173874f8576)))) (q (q (q (w 0x150a3a9c6670c59 0xa1c01447558e52 0x191c313475785b6 0x12c612284b10bae) (w 0x5e22c8c6090b21 0x3d40b14759826a 0x1d76090820c8eb7 0x141e1e385070929)) (q (w 0xb9a392c7250c59 0x4d435a475f849e 0xc0c21547618d66 0x1d463a882e88ec7) (w 0x1d9635e840d0d75 0x223b3c12702c9 0x116c23e4769836e 0x1c8c26c445b84fe))) (q (q (w 0x128423487238a8a 0xc1c126476b8ad2 0x15723b6c27b04da 0x139a3b7c15102a6) (w 0x12d424a4771896a 0x1dd60f780ec8ee7 0x10a432d865d0c05 0x1dde2c786588c07)) (q (w 0x179a3bcc6090c0d 0x18242f4477b8c6a 0x1df62c385b88bd3 0x223bfc4130d75) (w 0x172205ec0bd0182 0x19742e1458b8b16 0x162e2c585f88f03 0xb823c1c3090499))))) (q (q (q (q (w 0xfa43c1478584ca 0x19ae33585668f07 0x1e1e1fe83f90499 0xea23bac1f10ee9) (w 0x16242d643a38746 0x1e26182824c8753 0x1e2e35b84170d71 0x17ba3c6c6670b69)) (q (w 0x199c2f6478f8c9e 0x2a23c8c6490bdb 0x18d43364793810a 0x59c2d6c5670b5a) (w 0x16c62c685b08f2b 0x1e3c2f2479782ce 0x1e6616a83790bcb 0x196a3cdc3f30499))) (q (q (w 0x61c076479d8cba 0x1e862e982448f3f 0x160e07285830b3d 0x1af22cfc2a30795) (w 0x53c10447a3881e 0x82a3d2c2230486 0x199421447a7844e 0x5ca3d5c6bd0f53)) (q (w 0x4d424c47ad826a 0x1ec60c982428f5f 0x7e43d9c7810b6d 0xa8c00447b583c6) (w 0x1d563aa842c8f6f 0x17d23dcc3eb0791 0x15a436345f58cba 0x1ef618d87868f77)))) (q (q (q (w 0x16e23dfc5710d79 0xfc02f47178e2e 0x1ada3e0c2e705c2 0x1ae23ccc6b90f32) (w 0xa8c1e3477f8efe 0x1f1623484508f87 0x1b023d1c7a30d71 0x1f2636287c78872)) (q (w 0x1a8436383e30859 0x73c04c47cb8d7a 0x1db63b684ec8f9b 0x13ac274828508f9) (w 0x15bc2b886f48f9f 0xa0c14484ec8fa3 0x1f562c486328fa7 0x1aac37c83db0dcd))) (q (q (w 0x1f66333861a8faf 0x9a417347db8c92 0x39c07581f28fbb 0x1f8619483888fbf) (w 0x2240de47e3849e 0x13623f2c209041a 0x193c31f47e78e4a 0x186a3f5c5c50fd3)) (q (w 0x1f6c2a047538ea6 0x159425087190912 0x199e333863a8fdb 0x13b427482c30991) (w 0xb9a3f8c11d0fdf 0x1d4c24447f384ce 0x1b0c250846909ae 0x159436086bf0f92)))))) (q (q (q (q (q (w 0xf341c182e88feb 0x1fde20887650d6e 0xe223fcc0f50dd1 0xf3414d82df0746) (w 0x135a3fdc3430146 0x18b43fec4a108d2 0x18ec185858f0d86 0xca419d84f9049a)) (q (w 0x294173838905d6 0x1b1428b856504ce 0x8423ffc3a30a66 0x68c0d686b50186) (w 0x18ec24684fb0242 0x150c324858f0c36 0xa6c3ff868f073a 0x159413382e9051e))) (q (q (w 0x1b1428b84110d6e 0x1f6432c48018a66 0x12842a584871007 0x964173830b0d86) (w 0xf241e783f1049a 0xa8c14d80090686 0x200405e87f7051e 0x104435b87650aca)) (q (w 0x1b1428b85350d7e 0x1ad2400c7a30a66 0x4840d181ad0422 0x186c31d848d09f6) (w 0xe742a186490b1e 0xa8c00487fb0d1e 0x104435b8565051e 0x1b0a402c5330d8a)))) (q (q (q (w 0xbac126830b0ffa 0x1f023fec5650582 0x163c31687fd0706 0x2431d805300b6) (w 0xca41a1833b09f2 0x2f440283cd0796 0x1b1428b84110d6e 0x199c31648078a66)) (q (w 0xcec3fe84f91013 0xf341e582e10652 0x1ff629986c50a2e 0x61424f84eb0d85) (w 0x186c0b3848702f6 0xcec126480b8b4e 0xe2c2338389051a 0x163c32485430a82))) (q (q (w 0xa3c14d82db1016 0x16da405c04d0aca 0x13ec0ee863d0cba 0x1ff406186b5035a) (w 0x1acc33b80f51016 0x17402b8019003e 0x1d94400880704ce 0x14d435f84110d6e)) (q (w 0x1e8c29986c50a2e 0x4840d182089003 0x153c0b481dd0426 0x161432c85a90b6e) (w 0x159431d863d0b1e 0xd74160840a900f 0x13e41948389078e 0x7c06482e1100e))))) (q (q (q (q (w 0xec02f800504ce 0x1afc07a804d0eca 0xf32403c7a30a6a 0x18ea3fec7fd0706) (w 0x86427d854f0eee 0x1aca3bbc565035a 0x2402e8057100e 0x1ddc35a80c50076)) (q (w 0x1e8c29986c50d42 0xba2403c7650d8e 0x31c406c00904ce 0x1d943fe80c5100e) (w 0x1ddc35a85350d7e 0x14cc36285170d42 0x1d52403c6c70f46 0xb9c34782eb073a))) (q (q (w 0x1adc2b282670ffe 0x14cc36285170822 0x1fc4076475587c6 0x4840e9823b0fea) (w 0x21c3ef82110416 0xb9c1c482eb0146 0xd0c1e4840b06ba 0xa6c3aa8009018a)) (q (w 0x104435b88070546 0x1a841f187770d6a 0x145c0f286c11002 0x1afc29987c90d8a) (w 0x1af436387a30a6a 0x139c361423b8eca 0x152c2338469093e 0x163c32486590a82)))) (q (q (q (w 0x23c0d184fb0c76 0xd8c11d838705b2 0xd0c06283c90816 0x1ad42b287550012) (w 0xa8c36285170eee 0x1a841f188070536 0x14cc3e486c71002 0x1b043d185350d7e)) (q (w 0x1af420886b703ca 0x314402423b8eca 0x3d44054363800a 0x643598677070f) (w 0x243a6805d00ae 0xa8c11d82df06c6 0xf8c3bb86b5100e 0x1b1428b88010d42))) (q (q (w 0x14d429986bf0f92 0x1d9436386c10d6e 0x1af420881e50f46 0x1d3609f82088477) (w 0x19f634485330cf9 0x1a260e581d30415 0x7723f8c79d0c95 0x49c0b487f58e2e)) (q (w 0x54409f47ff835a 0x202e1058211100b 0x82c108803d1009 0x166c32a8574900b) (w 0x4a4407c0e50002 0x119c2a04811824a 0x163c0ce8649023e 0x5a43f685a70dea))))))) (q (q (q (q (q (q (w 0x88407681051022 0x843d2813f0412 0x314004800b0032 0x145c402803b0eca) (w 0x1ffc0d781a70d9a 0x159437c86f70872 0x574222804d0476 0x14642a146f78346)) (q (w 0x12341488245072e 0x164c00080a10252 0x15ec2be85d30af2 0x17742ef85e10aee) (w 0x114c13a801504ae 0x16e430a81e1089e 0x16142c386490c3a 0x169c2d485ab0b1e))) (q (q (w 0x10e420784110aca 0x31402b80088143 0xec3b286b70cee 0x4a620886b50422) (w 0x57402f800b1021 0x4840d182110076 0x4a403281810d6a 0x2840b481670242)) (q (w 0x1343ff81af034e 0x1b0437b86c50346 0x4a61ce85428143 0x284148c5330f45) (w 0x1b1428b84fa8143 0x18f414886c70f92 0x2840ee85b70b0a 0x201c1b186b48143)))) (q (q (q (w 0x2435083e30eee 0x17402d88010a2e 0x1b1c36086b30d8a 0x14cc3b284110d6e) (w 0x197431e42918f46 0x1f2414886bc86c7 0x284148c7a30a66 0x28407a82908143)) (q (w 0x150c1b681de8143 0x163c2c286490b6e 0xa462b2863b0c7a 0xda40ef87350a85) (w 0x159414884fd06e2 0xdb629a86be8523 0x28605083718f46 0x184a1cbc4f10a6d))) (q (q (w 0x2228cc63d0cba 0x15e602d868f0ff6 0x15ee1f187770d69 0x2f400486a1018a) (w 0x17402d87650af2 0x17a2bec4110d6e 0x164e01d868f01b6 0x163c2338611089d)) (q (w 0x153c0768659023e 0x84c1118221047e 0x1e943a645dd8aca 0x161431e84fb0346) (w 0x90c0bd81670b52 0x32435083e30bba 0x1acc34780f501aa 0x164c00280190042))))) (q (q (q (q (w 0x14dc2be804d0476 0x2840f584f1088a 0x1eda2c9c03b0d7a 0x1adc34787fd0ff6) (w 0x20142bd45dd8eca 0xcec06a87cd0d42 0xa6c1d183890166 0x1d9435b868f0ffa)) (q (w 0x111429b857d0822 0x6400f843909e2 0x164c2ee80050046 0x7ac35e84110476) (w 0x111429b84390142 0x2861b886c709e2 0x28411dc5170d8d 0x14cc36240a18d82))) (q (q (w 0x28605087a306e3 0x15d62bb85750001 0x90a2bbc27b04dd 0x50c09f8223029e) (w 0x15ee0f581e08287 0x5dc0bc81870281 0x164e30d848a8afb 0x164a2eec19309d9)) (q (w 0x145c27e45938b1e 0x78439a85448bc3 0xba42bb82e48c23 0x186e32e85a88aef) (w 0x34c20546f78b86 0x67411c824281a7 0x123211cc0e701d2 0x84c090854f1006)))) (q (q (q (w 0x102e2b2820b0422 0x153c24682130eb9 0x163c2c386590c3e 0x68c27d863b0c7e) (w 0xf341e7828f0816 0xba2205c5650792 0x1814216463b8536 0x1934350858707c6)) (q (w 0x1a3c0f585431002 0xb9c14d82eb0746 0x15941c5838105d2 0x145c20886b70eca) (w 0x153a216c5330d8a 0x824350821307c6 0x6b435a840b0186 0x1aca39ac5650346))) (q (q (w 0x3bc07a874d82f2 0x26c12783888eef 0x16dc30981e308a6 0x13ec31e85850eee) (w 0x14cc36285170e6a 0x31410c86b48b0b 0x2f4004854f0d42 0xf1c1338041079e)) (q (w 0x123414782e90fee 0x187c32f85850242 0x14d435f87650aca 0x1b1428b84110d6e) (w 0x1a3a2c2c42d0a66 0x2943aa861383d6 0x99c17483890536 0x30c06380090d42)))))) (q (q (q (q (q (w 0x6b435a840b018a 0x16142c3863f09f6 0x1adc29a86bf0eca 0x14cc36285170822) (w 0x1284361440b885a 0x93430f830b090e 0x18fc147829b0b0e 0xcec27c82e905ce)) (q (w 0x145c20583290706 0x1adc36386c10d8a 0x1afc3e486bd0822 0x1e8c29a85330eca) (w 0x17409d40a18142 0x1f2c205c0c3017a 0xf3c20f841d0796 0x159430086590a96))) (q (q (w 0x127c36286c70a2e 0x127401e849502a6 0x104435b87650542 0x1e8c29a85330882) (w 0xf4205441d8142 0x107e185824c8817 0xcec16282e10996 0x10b61e683cb0706)) (q (w 0x5a22c2c1ad03f9 0x16143b0861f81ea 0x10742c785a70b82 0x48436286bf009a) (w 0x12740a9842d016a 0x14d42998441092a 0x104435b80a10542 0x172a20ec7a30eca)))) (q (q (q (w 0x198c2c2858d8b1a 0xf3c062854b0d6a 0xe0c13383c70012 0x2d420e804105d2) (w 0x127c0a98121085a 0x1b1424a849d0a2e 0x14d429982a10882 0x1e8c3b286b70d8e)) (q (w 0x28620880a10aca 0x4a220ec5170a9d 0x3d4229412983d6 0x18fe39d86588b97) (w 0x127239ac3e30a95 0x125a39dc0410086 0xa841744755893e 0x28605086bc8f4b))) (q (q (w 0x127424a81530859 0x14d429984410542 0xf401f849c885b 0x6b428b82908f6f) (w 0x1f3623485448f97 0x7da3f6c4b5092d 0x104435b47fd8426 0xa84401c6bd1003)) (q (w 0x4d40ba48078eca 0x205611382089027 0x137240bc2130abd 0x1ecc0ee48198606) (w 0x206e25a855a8f67 0x1740bd81650d65 0x13401e80090486 0xf2c3fb83430ab2))))) (q (q (q (q (w 0x20043d180a1079a 0x6140b147f78242 0x2d42c2876101ea 0x163c2d385c10fee) (w 0x11a418184d70c5a 0x48424f84b50d86 0x19dc220849d092a 0x201c05085650d8a)) (q (w 0x1e8c29a86bf0a66 0x7ac34780db0d7a 0xc9a3fbc76503ca 0x200617482e504b2) (w 0xf1c3cdc3ef0f35 0x1c3c3f38164903b 0x90a364c5650d92 0x102c2ac80e30eea))) (q (q (w 0x241a183cd078e 0x1d94364805d02da 0x200c25e849f0242 0x1c6424e803d009a) (w 0x110424a84b50dea 0x14d405088070a66 0xd0c1e6440b8f46 0x4ec00486c9818a)) (q (w 0x102c387c05900ae 0x28424a84bd0eca 0x110424e803d1006 0x201c3d185350a66) (w 0x1c3e01e870e8817 0x1742c280b50af1 0xe7430f86b30ec2 0x169c2e0864d0a8a)))) (q (q (q (w 0x18b4318858f0b0e 0x1c3c33b830309ae 0x102c36286c308d2 0x1d943fb8565009a) (w 0x127c24e81210d7e 0x110424a84b5097a 0x201c3d185350a66 0x932205c8030142)) (q (w 0xe0c12c83c707de 0x12ec401840b05d2 0x14d42998441092a 0x1d9440380a10f46) (w 0xb8414183888817 0x1dba2bcc24d04b2 0x5042d3c0eb0a5a 0xf341e380c507de))) (q (q (w 0x19361af852c8b83 0x5041c480eb0ede 0xd0c29980c5010a 0x7fc263855c8e1f) (w 0x23e1c4808f0fa6 0x23a38cc2270141 0x21c04081b30a5a 0x4fc0b687190416)) (q (w 0xfbc12685a70282 0xa6c16f870f0792 0x200c20580a10b82 0x1e8c3b283430a66) (w 0x20438c820c8103 0x2063b28009018a 0x23e1fb80bd0791 0x28e1d180a30711)))))))) (q (q (q (q (q (q (q (w 0x200c05ec05901c5 0x23e0508765011e 0x1aca2e0c0f50ffd 0x1ad40f585c1011e) (w 0x28c34786c10d8a 0x102c14d82df0102 0x14d435f85331006 0x243d18343009a)) (q (w 0xfcc2bc40818eca 0xf341e3808507de 0x28400483430102 0x20640187650f46) (w 0xb841f783f30e21 0x7ac2e0408f878e 0x1b0436286b50d66 0x73409f820c8af3))) (q (q (w 0x15e440581bd01d6 0x14cc3b2840b0786 0x15e63d185350d7e 0x1f942e0c1d10abd) (w 0x54c09f47e78412 0x89c3fbc5610fce 0x1a3c2bc85330816 0x99c047829b0746)) (q (w 0x14401805d0142 0x1e8c1bf804d0102 0x7ac1c347ff8eca 0x145436086770d66) (w 0x14d435f87c90abe 0x7c02b85330816 0xe8c34785790032 0x284133808f0536)))) (q (q (q (w 0x204002880300ba 0x1d943d1837f009a 0xf243ff80c9046a 0xa6c1d1868f0af2) (w 0x1d94050837f011e 0x1e8c1338005009a 0x23e401808100ba 0x13fc30f861b0c79)) (q (w 0x1ad435981ad024e 0xe1e3e486c10d8a 0x8322bcc5a7027d 0x89c2bc87e70782) (w 0xe24194833b070e 0x99c02e801f011e 0x1d9420580a10102 0x14d435f85331006))) (q (q (w 0x6f2040c04d0f46 0x2014106808f8456 0xfc1e68329070e 0x1c01d803d00b6) (w 0x102c050804d0102 0x1afc29988030eca 0x1f9a040c7a30a6a 0xefc4058579011e)) (q (w 0xcec17482a3078a 0x23e29983830686 0x9342ad830b098d 0x14542af43878a5a) (w 0x3141e4463d879e 0x93400483ef0fcf 0xb9c14d825904ce 0x1d943d180a105ca))))) (q (q (q (q (w 0x223ffc0811006 0x28c1c480a5814a 0x1e8c14d82d90746 0x221d1c8030eca) (w 0xf3417480c504ce 0x20440187650f46 0x8341f78578900b 0xf0c3fb45798792)) (q (w 0x14cc38c88050af2 0x1d944018081011e 0x15e6050840b0f46 0x15e406382a30799) (w 0x1e8c20580a1011e 0x23e04088030eca 0xe0c12c879b0f85 0x1e6a2bcc2a305d2))) (q (q (w 0x1fde17483c704b2 0xb9c1d1830d01c5 0xfbc1fb824d04b2 0x2043fb829b0af2) (w 0x200c3b280a10f46 0xe8e31a8620861b 0x49c2c2848d0b8e 0xf2405a86c50d6a)) (q (w 0x2843fb828f061a 0x1afc3e488030eca 0x1e8c04085330a6a 0x23c359840b0d82) (w 0x39c0748386811f 0xefc12687570202 0xba417380090536 0xe141c183430676)))) (q (q (q (w 0x14cc29a840b011e 0x1d9440180810af2 0x156a047c0a10f46 0x131c080c56103ae) (w 0xc36126830b070e 0x14b40ba81570ab5 0xb9c18680eb0b4e 0xe0c19d83bf061b)) (q (w 0xc321c3c29b0a66 0xc36299824d04b2 0x18860a9815702e9 0x1d5e0a8815502e9) (w 0x5e2310c6210ac2 0x24012857d0406 0x156c1af8389010a 0x2042bc840b0ac2))) (q (q (w 0x23c05087a31006 0xe22402c7650792 0x80c012855f06be 0x5dc38781410012) (w 0x201426384e302ea 0xe1c1e4857905b2 0x200c3b2829b061a 0x23c310840b0f46)) (q (w 0x5d2186c0a10102 0x504081870f821a 0xb9c3ff82670afa 0x15e429a8621061a) (w 0x200c040808f070e 0x28420587a30eca 0x4340128102861b 0x14b22bec17502f2)))))) (q (q (q (q (q (w 0x1c64105855d03a2 0x15f42d384c70282 0xb9c3a7830b0712 0xfbc1e1824d04b2) (w 0x102c14d8387061a 0x2042bc85330a6a 0x2843d187651006 0xe0c3fb408f811e)) (q (w 0x200c040808f05d2 0x20605087a30eca 0x7e2047c04102f1 0x49c24540a1835a) (w 0xe1e32e861c861b 0x7340dc440b8b6e 0x15e6113855e8373 0xb9a2bec35b0691))) (q (q (w 0x89c2ae45a78616 0x1c6627184c68c43 0x5923a7c47509cd 0x186c30e47258e4a) (w 0x1876113820c8c37 0x1fd23b2c3610ac1 0x17aa3d1c61f01ea 0x174e2e985eb8caa)) (q (w 0x1a3a2f1c6550bc5 0xf9c3c147f581be 0x1fde18784348f07 0x15123ffc17b09b5) (w 0x15943e648038726 0x201625085508f9b 0x136a1a0c3410799 0x193c30a48078942)))) (q (q (q (w 0x193e13282e88c2b 0x93240fc03b05c9 0xfa41e3482187d2 0x209601383889047) (w 0xb82413c35d0499 0xaf41e4482984b2 0x113c24184d89057 0x46423e482d82c6)) (q (w 0x932417c4e709d6 0x13aa418c3a1074a 0xf9c4104833861e 0x20d63cb86529043) (w 0x18b42d586171059 0x16ec2c785870b12 0x11a40f085b50b72 0x61407a856503d6))) (q (q (w 0x162609b81788b0f 0x19842c7c3a30915 0xc2618487888b6b 0xb822dcc72509b5) (w 0x20d43e64617861e 0x6ac407466181ea 0x75c2974725834a 0xc6c126452f8aae)) (q (w 0x1e26111820c8aaf 0x18da416c35f0ab5 0xa8417046378c12 0x20de1f5855e906b) (w 0x322415c82b0799 0x110241cc0890402 0x145c3a0446188c2 0x20f633284269077))))) (q (q (q (q (w 0xedc41fc5f50cd1 0x7b405848418ace 0x14d4220402b8056 0x10c15541ed8a66) (w 0x1322421c3c9078e 0x6742744845858a 0x21262508486908f 0xeae1d683ab0499)) (q (w 0x155a1d6c46709d9 0x55c4224557862a 0x822425c4ed09ce 0x1512426c1d103ae) (w 0x1cae234839d0e56 0x207a387c70f02f1 0x12ec24a481f8086 0x181e31b8606909f))) (q (q (w 0x17be2f78727084d 0x10aa31bc2f509ad 0x19a42b3472785e2 0x214e1f1883c90a3) (w 0x20f242ac1530275 0x1974334485787a6 0x152c32dc5670cb6 0x176e2ed82448cd3)) (q (w 0x18d4336c66d0acd 0x132c0a9849c8c6b 0x17c630485f090b3 0x159c0fe858d0ce1) (w 0x16fe2e885be90b7 0x21762b381df0ce2 0xb8242fc09f03d6 0x7e2430c2e50046)))) (q (q (q (w 0x18d431948638432 0x2182432c4d70c67 0x7941214867861e 0x197632e885090d3) (w 0x9ba435c2f50851 0x1542436c2e110c2 0xb0c21a46038c06 0x11a4226486f858a)) (q (w 0x175e2eb824490e3 0x7ec2e1c65d0b85 0x215e20688568cbb 0x912411c29f1045) (w 0x52c25845d98bb2 0x174e2e982448963 0xf322fcc6090bf1 0x18d42f34873818e))) (q (q (w 0x170e2e181f88bcf 0x125c24a80450551 0x21d61fc855a8c6b 0x66407648778a42) (w 0x159c41f83b890f3 0x21ee1f38748907f 0x14ba43ec2250415 0x15bc397452f86c2)) (q (w 0x4a62b881288e5f 0x1ce23b1c5730ec5 0x15c439547398ade 0x1e663c587988e57) (w 0x22bfc57f0001 0x166c07240018b02 0x3962ce80e48b03 0x1062122c5d50489))))))) (q (q (q (q (q (q (w 0x19c42b344198bfa 0x165630485948acf 0x165a2ccc6090b31 0x195430645978ba2) (w 0x167632a85a08b37 0x175a122c6570489 0x17fc2bf45a18c8e 0x17462ff85d88aff)) (q (w 0x173220cc5ff0831 0x173c00045cd8b9e 0x116e089845a8003 0x215a2e7c2c30e31) (w 0x93c17045d58ada 0x39c23e84ec8baf 0x20bc2ecc4c902ae 0x17fe05c88628bfb))) (q (q (w 0x13aa304c2931081 0x9dc39f460d858a 0x11b4237873e8c8f 0x195e020813e8cab) (w 0x19c610580410195 0x1c66003808b1015 0x16ca319c63309b5 0x1e441bb45b38afe)) (q (w 0xa6c43647918a86 0x215e25f882e9083 0xb84431c03f0559 0x55c264487f85ce) (w 0x131a440c4e709da 0x21d4441c55f02b2 0x179e2f382d290eb 0x18ca442c2270ac1)))) (q (q (q (w 0xaec1e346338942 0x1e4604f8790910f 0xfc001826f05cd 0x1ffa445c2ad1113) (w 0xd6c2af47ff893e 0x223e0a984ca911b 0x21a242cc8590929 0x84004486982f6)) (q (w 0x1e460f587909123 0x12be25785d10c51 0x1f6c4244629829a 0x1f6e28b84390e5e) (w 0x223afc04d0ebd 0xf1440f889390c2 0x12b4255873e912b 0x22660d184fa912f))) (q (q (w 0x156a44dc4a109ad 0xa3c1e348839106 0x216244fc329113b 0x75c2b048598542) (w 0x15840eb852c9143 0xaf424a41d78ab6 0x100c202824c9147 0x10162c1862a8807)) (q (w 0x75c315c35d1059 0x13740838540905b 0x12842a548a588e6 0x22a629a882e914f) (w 0x22ae13f827b09cd 0x22b6275828509d1 0x147a457c19f09d9 0x72629f85450392))))) (q (q (q (q (w 0x147e25a84bf1085 0x22c615a82b1059d 0xdd41bc80790671 0x22d615f82aa9167) (w 0xcda45bc2f50e6d 0x22e627d84f900fa 0x22ee25b829f0929 0x135c26e82b90961)) (q (w 0xac424344b188d2 0x145c45342b18572 0x31c15383ca914f 0x22fe1e1820a917b) (w 0x6f2460c3e3084d 0x84410688c3839a 0xa0c1448770918b 0x231e05f820c8507))) (q (q (w 0x23261e5808b0691 0x92c1f4829f1046 0x233614488809197 0x220238cc08d0e31) (w 0x75a467c24708ea 0xaac1e548d1897e 0xd24003808b11a7 0x84c41b48d59086)) (q (w 0x11d422048d78a2a 0x236625a87710c6a 0x93246dc3e30851 0x223a1f8c3f507e2) (w 0xfd624a849d058a 0x180e1f182190c05 0x1c42447c4b70929 0x139a388c35d0582)))) (q (q (q (w 0x23241e348dd896e 0x237e11a85609193 0x4aa14fc29f109d 0x13e22cec5810b3a) (w 0x1dc2427c66b0fd2 0xbac27648e18aae 0x23762ab88dc91c7 0x157a472c2eb09d5)) (q (w 0x127c2ae48e782b2 0xb1415f83c691d3 0x23b6160824c91d7 0x157244dc2f51135) (w 0x88c12148ef8982 0x175e14785d691e3 0x21641fa824b1191 0x1d241ab88c891e7))) (q (q (w 0xb8413e886c91eb 0x23e614d88c891ef 0x23ee02b80530011 0xa663d085e30531) (w 0x1d222f1c4bd0ab9 0x23ca47ec36106b6 0x181c26d48f38542 0xfc61f883ca91ff)) (q (w 0x147628e81a709f5 0x240612684bb03ad 0xa9424e803d05c9 0x223e14e888e9207) (w 0x1d241e5808b1129 0x1ca421348958542 0x91612285de8e53 0x177e119823101d9)))))) (q (q (q (q (q (w 0x113a482c249080d 0x1502483c46f01e6 0x13dc0ef490983b6 0x209e15e88269217) (w 0x24361a280c50799 0x107a487c2bf09cd 0xc2c4144307860e 0x1e1443182e6883f)) (q (w 0x96443f486384ca 0x176615f85d89223 0x20ba487c90f1101 0x11dc42345d98bb2) (w 0x244e0db8210908f 0x10aa322c5d10c89 0x9e42264915871e 0x245e13482e884f3))) (q (q (w 0x234248cc6490a7d 0x43407f48d18496 0x2476161824c9237 0x131a42bc8570499) (w 0x8040dc491f8496 0x97417342018112 0x248e19783769243 0xe22492c7690415)) (q (w 0x1f04002801f0696 0x162e2c581fa924f 0x240247cc3e911f1 0x1ccc2a249018f0e) (w 0x1cce291855e8a8b 0x188a494c5230ab9 0x16fc0f046238bd2 0x93416284e69257)))) (q (q (q (w 0x24be0468348925b 0x1d8a498c1570ab9 0xee247fc30311fe 0x142424d43b98172) (w 0x142609a82108937 0x1542499c39d0ba9 0x11cc44b49358432 0x6d4076493788e2)) (q (w 0xffc1fd824c9273 0x8421ffc43507f7 0x158249dc20d039a 0x30c106493d87f2) (w 0x840b7891a927f 0x246e22c817282df 0x8324a0c05502ed 0x13940bb4943826a))) (q (q (w 0x25160c4817489cb 0xba2272c45909c9 0x40c0bc494780b6 0x9c0bc49498e1e) (w 0x118627884609297 0xf1a4a6c2a111e9 0x5ca4a7c3cb0116 0x127c47249518282)) (q (w 0xd741ab83c891cb 0x10fc289853692a7 0x255e15d82ac92ab 0xaa24acc1b50411) (w 0x256e24e8497057e 0xebe1d782490765 0x82a0e4c6450391 0x1640bb43b3836e))))) (q (q (q (q (w 0x5540ab85608c8b 0x257e089810292bb 0x8224b0c0fb02e5 0x14b24b1c20d0112) (w 0xf224b2c50306b6 0x23342ec49678f36 0x25a60d684fa919b 0x13e2404c80909ad)) (q (w 0x7440de45198a32 0x12343a984dc92d7 0x25be2d8816492db 0x224b8c2bb0645) (w 0xd644764973810e 0x23b613d83cd0796 0x15024abc95705cd 0x4cc46249758e42))) (q (q (w 0x25e637b81fa92ef 0x132a3d9c7b303f1 0x1bdc0fb497b858a 0x127442a84948def) (w 0x25f630d848a90ab 0x1c5c0f1497f82ca 0x114a38bc0f50c3e 0x23b41724981849e)) (q (w 0xa8424e48ed85d2 0x261621c84f89307 0x12624c3c1ad09f9 0x91412b4989893e) (w 0x95e1b184fc848b 0x7724c5c5b102c5 0x664478498d835a 0x1fc63f88540931f)))) (q (q (q (w 0x132a4c8c517083a 0x1bdc0b4499382b2 0xd241ac83ca8def 0xd641a4499590e6) (w 0x266607a86f0932f 0xb9a2d3c25d0b4d 0x266e185888104fe 0x9241f7888d12cd)) (q (w 0xeb617583ac87df 0x8560d2821503ed 0x200a446c25b0f0d 0x9fc13748038aca) (w 0x11c024880e92cf 0x12621c84fa808f 0x267624b82bf0939 0x1adc4cfc04f0ced))) (q (q (w 0x268e12882d49343 0x5a24d2c2f909b9 0x3d43ca45ad8b5a 0x269e25c84968f2b) (w 0x83231bc5730c6d 0x264e4ce84971326 0x15fe095857f0b49 0x169624f83cf1109)) (q (w 0x22423cfc18b0f3d 0x22460ba81730076 0xd2a4d4c20d12c6 0x14b21a5c3c106b2) (w 0x26ae2b0855d06c2 0x25d632f846912e9 0xf32394c7290a85 0x74c10449ad811a))))))))) (q (q (q (q (q (q (q (q (w 0x4540878172935f 0x26ce11687e49363 0x14b24dac359068d 0x1dbc0a987658eca) (w 0x239e473855a8edf 0x26de09784bd092d 0x1d5e09687570419 0x14aa4d7c1cb135d)) (q (w 0xc0c36d452b8eca 0xf54358476585ee 0xe7434649b987a6 0x26f61ce86949377) (w 0x1caa4dfc55709d9 0x12d4274472b8606 0x270e14982ce9383 0xaaa4e2c1710421))) (q (q (w 0x82a415c3cd1056 0x1bba4e3c689037a 0x27264dc86a907c6 0x131a2f7c5ef1245) (w 0x157409a89cb858a 0x6cc10349cd8abe 0x61c0c580ed0442 0x4d44ad420782da)) (q (w 0x273e09a849c92b7 0x14da4e8c53112a9 0x92420449d388ca 0x27243eb4409848e) (w 0x275625086c08faf 0x272e2ae89cb0abd 0x4d43f749d783aa 0xf044da49d982e6)))) (q (q (q (w 0x25021e0c5130a66 0x144004494181f2 0xc74126405180aa 0x940bb4317862e) (w 0x624076431d803e 0x1e6c20349b5831e 0xd8420182c10f0e 0x276e09789a68807)) (q (w 0x41c0e382b50c8d 0x15342a584d70292 0x502083c56b09b2 0x39c4d88177007a) (w 0x1362323c115021e 0x179416749dd88d2 0x89c12145e586ea 0x9242ab88ce93bf))) (q (q (w 0x12d4450881a919f 0x157420185609143 0x27860cc88ac8807 0x179e20a82930bcd) (w 0x10d24f1c0430191 0x12d42ae49e58aae 0x27a62d885f293cf 0xeea4f5c2930d75)) (q (w 0xc7c12649ed8526 0x27c606183c893df 0x219228cc5190899 0x1222432c56b0942) (w 0xf4c35d49f3824e 0x1e461c9879093eb 0x1af24fbc3cf0ac1 0xa8417249f981be))))) (q (q (q (q (w 0x10e43a2866c93f7 0x27f6142847e8e8b 0x1a5a4ffc1590f9d 0x1a4a500c38f0726) (w 0x1a3a349c6df073a 0x92c19246df873a 0x28043494a038492 0x280601e81728d27)) (q (w 0x19dc350830311b5 0x5da46dc0db01aa 0x67443c4a019402 0xc3c19089a0940b) (w 0x282629886c4940f 0x282e08c811302ed 0x1c4a4cdc2471335 0x2132506c247055a))) (q (q (w 0x149c1264a0f826a 0x173e0ab85ce9423 0x201a1a5c08b0695 0x15a420e48078ad6) (w 0x20162b58804883b 0x21aa209c4131245 0x15cc44d486b8ae6 0x1d1e2b787469137)) (q (w 0x210241dc5691075 0x15bc4524841848e 0x23fe2b988fe914b 0x236a2f2c4170bc9) (w 0x104443548db8ae6 0x229e2b788a690d7 0x1822491c00712ed 0x15b43014609882a)))) (q (q (q (w 0x236612388d88c07 0x131a258c56f0961 0x1434220497782a6 0x1f7c4784a1388be) (w 0x10c1e182ac942b 0xc00280c8942f 0x286e21c844e9433 0x128e25284a30e7d)) (q (w 0x1a2a50ec7df0485 0x1a9250fc6dd05ee 0x502510c67505ee 0x288e0b98a0102a6) (w 0x289623e82470991 0x2242513c0450aed 0x38433b4a298082 0xbe4516c6bd1457))) (q (q (w 0x11a43804a2f85ea 0xd6419284349463 0x4ea192c2490496 0x4ee24b8495008a) (w 0x1b5e34082f90dad 0x174519c05b0011 0x28de10c841c946b 0x28e611884310abd)) (q (w 0x132a51dc2a10e25 0x1bfa265c497133a 0xa942bb4a3d88d2 0xa4c24642a58006) (w 0x2906124826c947f 0x32a521c38105c1 0xaec2ec4a45810a 0xc4c18780e2948f)))))) (q (q (q (q (q (w 0x12e163804a9493 0xb1e0bb845b05cd 0x3b2525c03b00c1 0x1252526c2230442) (w 0x82a527c4eb05b6 0xfac4424a518cae 0x295625a888494a7 0x1a8252bc4c10ac1)) (q (w 0x14ac4774a5981ae 0x61c478452b8982 0x1c2c28b870891e3 0x16760a2859c94b7) (w 0x258c10680430195 0x297e21988f694bb 0x82a530c4690a81 0x245a4d6c0c5135a))) (q (q (w 0x4d44d4491780ba 0x299601382e694c7 0x21ca533c0c30795 0x3ac4eb4a69854e) (w 0xebe21783ae93af 0x14b2209c3930825 0x247e4e589ab123e 0x125a535c3c314b9)) (q (w 0x19da536c4cb02ae 0x28943f74a6f830a 0x29c614783cc944b 0x196e2b4865b0839) (w 0x2582419c19d1065 0x3144484a738316 0x29de12886b694eb 0x14cc35c838f1079)))) (q (q (q (w 0x204109865b0d8a 0x1b1c35e83e30ada 0x29e611286a1044e 0x7ac1c9809f0c21) (w 0x29ee0d681de8c23 0x1b6253ec22b0415 0x25f43b34a7f81ea 0x102c0ee497d824e)) (q (w 0x6b421c80f513e6 0x2a062b887a88817 0x5d2541c5710e6d 0x2a1600180210282) (w 0x1ada543c0b90d41 0x2a140814a89882a 0x262e4c585669517 0x58a546c31309d9))) (q (q (w 0xcbc4c34a8f8242 0x1d9c07a86fa930f 0xd7c1d84a9182ce 0x12d40cf84ea86bf) (w 0x162e2c583ba9527 0x5da54ac0fd08c9 0x15a42a84a9781f2 0x2a6e1ee85d09533)) (q (w 0x176a54ec1591351 0x127254fc3df07ba 0xe6c3934aa1854e 0x2a6e1ef8a9a8e4f) (w 0x2a8e0f481e70b05 0x1f72552c3450fcd 0xe8c244405780ae 0x2aa61e98428954f))))) (q (q (q (q (w 0x2182555c2a1129d 0xa844334aad8542 0x2abe19084ea90cf 0x2ac63c582a10efd) (w 0x12162a884850775 0x202559c3051081 0x92c47c4ab581b2 0x15ac1818aa891f3)) (q (w 0x7340e587b09553 0x2ae623b89c0956f 0x1e6a4fbc49f13ed 0x844af4abb915a) (w 0x2af6184843492bf 0x77255fc3d50771 0x7342e04ac181de 0x2041f5877e8b83))) (q (q (w 0x170e0d685c29587 0x191a562c1d50abd 0x90a323c11d1382 0x15bc5304ac7958a) (w 0x1f4c162824c9593 0x67c5464acb89d6 0x7a407881dc959b 0x2b3e1e9854e81e3)) (q (w 0x39421d851b09f5 0x15641214ad18c1e 0x2b5628d858295a7 0x2b2a56bc4b509d5) (w 0xe2c21a4acb86ba 0x144c04583c095b3 0x2b6e18784ec8783 0x12743db804111d9)))) (q (q (q (w 0xc6618c89ee8f6f 0x191a4f7c1d30ab9 0x7544f74647831e 0x2546500895093df) (w 0x157a471c17b11c5 0x12ca56ec213079e 0xc7c2764405880a 0x11e4126431f88ea)) (q (w 0xc36149830c95bf 0x1d9a46bc8d70a81 0x6c23b3c12712f2 0x4b43f741b18b66) (w 0x231e09988c68b67 0x1d24bcc38f084d 0x1740bb407585d6 0x1ee03d81b095c3))) (q (q (w 0x2ca0d8c05b0e1d 0x1740bc4ae38716 0x2b9e510891495cb 0x2b9c1f18a1f1229) (w 0xbd4343491592f2 0x1b5233dc7650cf6 0x109c21583d305ee 0x25e604f868e8ecb)) (q (w 0x258a4d3c131134d 0x2b9e0de8007027e 0x22d2528ca510411 0x19fa45ac0450926) (w 0x1b1a33fc68b07a6 0xec06549f593ea 0x2843f5898695d3 0x153c15b8628930f))))))) (q (q (q (q (q (q (w 0xabc1dd42b78a96 0xf4442887a90bea 0xc00280ca855f 0xf460e880ec8197) (w 0x122a314c0bb0011 0x6d4105475d8eba 0x13a40ac87ee95d7 0x2bbe045820a95db)) (q (w 0x2bc608c814f01d9 0x14aa579c0f51435 0x29843814af58466 0x29bc36146fb8df6) (w 0x2bde2d8816714df 0x2be607480eb0341 0x16e237bc1270ded 0x222dcc121093e))) (q (q (w 0x6744ef4afb854e 0x2bfe0d1881495fb 0x211a580c1990485 0xe743484b03896a) (w 0xbdc1ce86728d23 0x19ce21384290d22 0x1b72582c39d0d3d 0x287a583c6a507c6)) (q (w 0x2c26215842707a6 0x2c2e38583e30d5d 0x2c2433983d31609 0x1a4417a869a9613) (w 0x199420d84270852 0x1a4615088548ccb 0xad439083550391 0x19ac234874705fe)))) (q (q (q (w 0x2bd20e4ca83107a 0x12d409d42b581d6 0xd5615a84410277 0xf2c1e6851107e9) (w 0x82c1f7892e8a23 0xfbe06183f713e2 0x19fc37789bd0ec9 0x2c2a1fbc6731612)) (q (w 0x20ec38446ef85ea 0x4e424e47658e16 0x24be1198b0090ab 0x178a498c9311395) (w 0x11a42a245e38466 0x130c1ad884295eb 0x130e2af85610a5a 0x39c0ce84770fdd))) (q (q (w 0x2c260ab81a09603 0x1a1434384a113b9 0x296c02446858d16 0x1a3a585c7090e06) (w 0x12843344b0d81aa 0x287c1f18a20961f 0x19d418186ae943f 0xbac173867a9443)) (q (w 0x285e15e8a169623 0x268a025c15b0095 0x74c4eb415b882e 0x268e20a89c2882f) (w 0x1c7a4e1c40d157d 0x10443934087810e 0x1c7e2b687348823 0x2aa2393c56f13b9))))) (q (q (q (q (w 0xfe443a4735881a 0x14ae075852a90eb 0x1cb2192c3570649 0x10342f7472d8ae2) (w 0x8be11783ee881b 0x24521f7ca6b0419 0x15c4208440f881e 0x17be2b68ace8823)) (q (w 0x21d220ac41513d9 0x15ac31948758a42 0x245658586fc8c67 0xd241ac824b11a5) (w 0x54c07648d39056 0x157c4688a1093af 0x53c09f49dd8f36 0x284625086f293db))) (q (q (w 0x1ae03588e300d9 0x280a036ca770d7d 0x1934296843511fa 0x28c2471c3eb106e) (w 0x24fa535c5451076 0xbe40ad4a77844a 0xbe60ac84ca82b7 0x1c1425085b51009)) (q (w 0x28f2265c70d0e12 0x1f3a2dac54514d6 0x259c2764a25944a 0x16d62da876494d7) (w 0x1b92034c06909ad 0x2892372c6f9071e 0x64c3d8823913fe 0x113c00b82448473)))) (q (q (q (w 0x1bf40c28682802f 0x1d96181867e848b 0x28da4ffc9bb0d55 0x1e1c2b04a3787b6) (w 0x8fc47487269553 0xe3c37a48e982f6 0x2a1c35d46e18dc2 0x2b3e09680ec957f)) (q (w 0x1a1623488190d09 0x206615083f5129d 0x2a82585c3d50819 0xa4c2f24137826e) (w 0x1fb40a8852a8bcb 0xafc417452b8276 0x2a8643f82e1048e 0x5463f681510275))) (q (q (w 0x2ca55dc5591575 0xb82140c27d0502 0xec2bb4b13860e 0xb6c1544b158086) (w 0x1b0420a86b6962f 0x28fe21c8a3e9633 0xa8c02d83410aed 0x2c7619e83089637)) (q (w 0xa32544ca890d75 0x36450c4b1f885e 0x23f406788369643 0xda41b585189647) (w 0x5e408a8ace86d3 0xc24430411582ee 0x2c5458d436b8102 0x21863c384348a33)))))) (q (q (q (q (q (w 0x1afc36287db0d85 0x2c6e3ed86e2962b 0x19241b786671309 0x8ec1b4872f0e72) (w 0xda623486c50f92 0x2b0c3e1857d1105 0x1dfc040878b11f2 0x31c4ca436f800e)) (q (w 0xda4360472f800e 0x3ac0ac84c286d3 0x210c19d81d7098e 0xa32261c08107d6) (w 0x212223dc47b005a 0x135c31687d90f92 0x26123e4c5650942 0xf1c33389958652))) (q (q (w 0x1f2426b828f0c5a 0x12842b284690a2e 0x1ce23e4c6c50d82 0x1d4c26b45d78bae) (w 0x261239cc565090e 0x1d4e2b284a11012 0x20da404c42f0101 0x20b407581590c9a)) (q (w 0x2534263415987d6 0x23e41f5882d02b2 0xafc464494d8102 0x2ac44664ac38496) (w 0x204187884114be 0xe9442b48cd8efe 0x17f252fc30f0742 0x2a8412c882f058a)))) (q (q (q (w 0x1764144890e964b 0xf2a47bc8f70542 0x1f9a593c2a3103e 0xa9c1e34b298686) (w 0xb0c4164b2b9086 0x17641e34b2d9062 0x192433389850652 0x234436385170a86)) (q (w 0x20c41d2838b0aca 0x10d41d3868f03d6 0x1b14360878b0102 0x4d435949858d7e) (w 0x221e4438842965f 0x2040eb886f0985 0x2cc60f587f48987 0x22743ed4b338102))) (q (q (w 0x26141c5837f0d86 0x1afc3628081086a 0x1f6e360878b0a6a 0x1f2419d85570d85) (w 0x2043ed82eb110e 0x1f263c585350d7e 0x20c4416837f11d5 0x155c26147db8102)) (q (w 0x1f6c21a88870676 0x1e2c04087c90d8e 0x20c41bf88228987 0x2404283888f93) (w 0x2c823edc78b04da 0xb42443c08103ea 0x77435b85bb0ef6 0x227608f80ec85a3))))) (q (q (q (q (w 0x68c1048221047a 0x93c013801d05a2 0xf9432a42d19666 0x15040be86a10436) (w 0x19240b3854d0a96 0x16dc3c683a90f3a 0xe2404d81e10b76 0x1acc50380f505a2)) (q (w 0x138c25c849314ea 0x1e2c2b2849f09be 0x19dc1478b3305d6 0x2042ab834d0642) (w 0x1ac02386a085a3 0x119c237809d034e 0x7840ee868f015a 0x164406f85430a82))) (q (q (w 0x16ac2d787210efa 0x1acc50380f50c3e 0xb4424b8121026a 0x2c44386b513e2) (w 0xc6c19086770fb6 0x2ccc21a86bf0aca 0x2cac1e383c90a2e 0x28aa023c0811046)) (q (w 0x1ad409a86b3030a 0x127c24b81210b0a 0x16343ea84d709ba 0x11a42a086530ca2) (w 0xf2405a80470d86 0x10d417586bf0aca 0x11e28b80811666 0x1ad4035cb2f092d)))) (q (q (q (w 0x13740d6849f030a 0x199c3ea85e109ae 0x11a42a086490ca2 0x155c18b86c30cee) (w 0x145c02383290676 0xbac35f878b0aca 0x11e0408b33086a 0x158410180cf1431)) (q (w 0xc6c25a87ed0fb6 0x235c050409d8102 0x18e4318858d0e42 0x280a056c0810aca) (w 0x135c24f81d701c2 0x10d41758565015a 0x14542bc40ad8102 0x18c4390854105a3))) (q (q (w 0x80c2b043178aca 0xc5c26b849f092e 0x1b0c23480ad0d6a 0xf2459580b5013a) (w 0x10d417586bf0aca 0x11c363829f1666 0x1b1429a80810f92 0x276261878b03da)) (q (w 0x8c411e823f1139 0x150407785150abe 0x16fc39086b5131a 0x135c31c8631062e) (w 0xa1c24f84bd08d2 0x24040eb86c3050a 0x1b1c04e833b0aae 0x10d41758b33008e)))))))) (q (q (q (q (q (q (q (w 0x14d435f84c30f92 0x15943c586c503da 0xa6c41840478102 0x20459887ca813b) (w 0xa1e04e8080815b 0xa1c1e3837d05c1 0xa1e0408435008e 0x106214fcb210101)) (q (w 0x70440880e50666 0x68c0de85e101e2 0x84c09081450412 0x106c2b2854d0916) (w 0x2262078c5170102 0x5940a182090906 0x13ac0bd8241047e 0x199c3ce80f1093e))) (q (q (w 0x192c2d885bf0fb2 0x145c29f86530c92 0x17435986c50aca 0x22043ee8467009a) (w 0x1b1c1c582c9119a 0x516004800b0d82 0x199c3ce80f10d39 0x18bc0f585bf0fb2)) (q (w 0x136439186390c5a 0x1acc2328a6f08ce 0x15c134805d0042 0x110c16485650fba) (w 0x1b0436184a10016 0x1afc1b48b1a80af 0xa7c0a286c300ae 0xeac1c583b50012)))) (q (q (q (w 0xa1c36086c711f2 0xf2402387c30102 0x1b1202bc3c7051e 0x2b635c86b5015a) (w 0x1b1c05687e700ad 0x271438c4057850e 0x22c046846505ce 0x2c52045c27d0512)) (q (w 0xec4147808b11ee 0x15c1ab83491192 0x23e41d5838b015a 0x110c3638081008e) (w 0x23d202bc2870d82 0x2862045c0471562 0x3b44ee82370456 0x84232847508ee))) (q (q (w 0x110c29b87dd04d2 0x22c02b894d02b2 0xf2402382870102 0x1e0410980a081e3) (w 0x77c28a85b70abe 0x1a3c0d681eb0522 0x1ae435a89790d8a 0x2d407880090fce)) (q (w 0x15c59383ab0792 0xa1c04088f90116 0x5bc4e940f1808e 0xa2413e87d305ce) (w 0x253407883570762 0xeac045844300ae 0x204023828711f2 0x20202bc081086a))))) (q (q (q (q (w 0x364064408b9062 0x1ce2078c0850102 0x1b040a2c4a10872 0xbac36186bf08d2) (w 0x25b20acc081061e 0x5e40bb812102f6 0x10e423485870d66 0x1c0434f870b0d16)) (q (w 0xbac2b281590e0e 0x5660408311061e 0x5e431681210b25 0x161c25086b309ae) (w 0x1a7451e87050e1a 0x56438486ff0cfa 0xbac2b280a7004a 0x26c0408311061e))) (q (q (w 0xb641c48085014a 0xf241e3828f05b6 0xc1404583670f86 0x11c04080570a6a) (w 0x22e19d8308810b 0x11c0408057010a 0x2140458748810b 0x216040804700ae)) (q (w 0x22142e78a1d098d 0x3c4045c0df044e 0xc14187887b0f86 0x2cb41e382d90712) (w 0x214184833b0792 0x216023808100ae 0x29bc2338a950d65 0x12842b2880709ae)))) (q (q (q (w 0x145c36240a58d86 0x10cc02b40a78d8e 0x73c1b240f18102 0x84c10481bd109a) (w 0x1e74245854d0242 0x294316862f0fb2 0x1f9c14782d90012 0xbac2b287c3078e)) (q (w 0x128422183090622 0x15c18786c30d82 0x220acc0470102 0x8de13482d90e5e) (w 0x6f2143c2a30e5d 0x4844fe820901d2 0x84537816508ca 0x245c17486b3009a))) (q (q (w 0xa7e040830f0622 0xa7c14783c50eb9 0x1f643ce854d0426 0x18e4316862f0b62) (w 0xcfc11b8009014a 0xc44175856502b2 0x1b0425084430612 0x20402b830f0d86)) (q (w 0x2960238085050e 0x1b8c0a2889f0ea5 0x1b0c175836908d2 0x11c0408057061e) (w 0x21436080a70d8e 0x3c405280ac828b 0x29c36381450d7e 0x4844c440a5810a)))))) (q (q (q (q (q (w 0x16c43ea816509b6 0x3c62b286430c82 0x29bc07884f90d89 0x1e94026805d0d66) (w 0x2b445e82370012 0xc3c361831105d6 0x2ac44a7808100ae 0x11c3a48329010a)) (q (w 0x2944798441086e 0x20402b830f014e 0x29604286c7008e 0xd9428a8b310521) (w 0x6b455a80c900fe 0xc2435c86b50d8a 0x29402b830f129a 0xf240238081010a))) (q (q (w 0x2141b783050116 0x20402b830f014a 0xc14441835b008e 0x29402b830f0612) (w 0x13fa045c0470102 0x10dc0d680a10fd6 0x1ad4064873b0d8a 0x84c0678227016a)) (q (w 0x253c1e583290abe 0x22c558874911fa 0x11c02b80850612 0x1672023c081014a) (w 0x1534243803901ea 0x12240d681a708a6 0x124127849f120e 0x1afc550882f0872)))) (q (q (q (w 0x1f64333879d0a6a 0x150c324864b0e2a 0xe9c1d2868f03d6 0x2042b287f70716) (w 0x1b1428b8a890efe 0x2c5202bc0470d82 0x1b0c28b8a890bae 0x2b6436286bf0872)) (q (w 0x1dfc04080570a6a 0x12202bc0470d82 0x199c390844f1212 0x135c31686310e2a) (w 0x128435f84690872 0xbac18786c30a6a 0x2042b286c100ae 0x1b1428b8a890efe))) (q (q (w 0xa744184057808e 0x20bc25b8830810b 0x1fdc1d280850f0a 0x2040428a428117) (w 0x20421a8a890efe 0x28602386c700ae 0x29602385350efd 0x5dc077898d0d69)) (q (w 0x125416d8497026a 0x127c0bd8a6f0d66 0x16fc3ea84d709ba 0x2ccc2a086530ca2) (w 0x1afc23484410aca 0x15c1758311014a 0x1b0c36286c70a2e 0x2a2404080a1061e))))) (q (q (q (q (w 0x297c0404057808e 0xb8415f882c8143 0x1c54438824f10fe 0x28436187cd0c92) (w 0x2ccc29a86bf0872 0x1b143bf84350716 0x1b0404080571512 0x221435a40a1808e)) (q (w 0x12426b81ad093e 0x192432886670faa 0x159444185150a82 0x15c1828b3305d6) (w 0x1afc23486c50d82 0xc3c361877f0a6a 0x11c54480810142 0xe841d289008093))) (q (q (w 0x7da050c081086a 0x15040d68515102e 0xc5c2c687210d6a 0x48426b86390c62) (w 0x159424a849d093e 0x110459982eb0d8a 0x1b0c05286bf08d2 0x15c02480a1061e)) (q (w 0x11c54480810efe 0x1ad43bb898c81e3 0x135c31c83170b7e 0x15942ad849f0926) (w 0x11a407882db0d8a 0x1b0c59980a50d7e 0x2841758081061e 0x1dfc54480570092)))) (q (q (q (w 0x204c3594145808e 0x137435a80f502f6 0x16fc3ea8a7b03c2 0xe2432986510136) (w 0x51428a835b0a82 0x11a407882db05b2 0x159459980a50d7e 0x1b0c18482eb0d8a)) (q (w 0x1240508b2d061e 0x2a2404080570efe 0x1262998047808e 0x20402bc0e114dd) (w 0x2c9c4a788928143 0x25e435c40a58f16 0x5cc07781e101e3 0x16fc3ec848b0242))) (q (q (w 0x28432986490d66 0x12843b587cd02f6 0x2ccc14786c30756 0x29435f88f71566) (w 0x1e2c02380810a62 0xe2c02486c70d82 0x25a0a2c0810866 0xd944aa807f039e)) (q (w 0x150428a80d901be 0x11a426b86310e42 0xcf41e485310d7e 0x10d417583091666) (w 0x1b0c25080470aca 0x2043c581450fee 0x25e02486c10d8e 0x67411f89390411))))))) (q (q (q (q (q (q (w 0x1acc09f897d0d6a 0x1340c9817b0d82 0x139c3a8895d093e 0x215c144827d0fa6) (w 0x14c4052828f164e 0x10d402380490f16 0x20e20a2c081012e 0x254c2af8955019e)) (q (w 0x33e298833d0a42 0x5663618a6f0cc1 0x128c2b280690e45 0x2c405781a5012a) (w 0x1a84347802b03be 0x2a9435c86b512f2 0x564359805d0012 0x11c040867701b2))) (q (q (w 0x16fc2cb804d0f16 0x1f3432887d50ca6 0x38436184691666 0x514138827d0ea2) (w 0x2acc1d580cf049a 0xe2c2988b270d7e 0x20404b8047086a 0x1a602486c10f16)) (q (w 0xc3c18288750611 0x25c024878b00d2 0x292034c0470102 0x1e2c5588749163a) (w 0x11c04080690092 0x124299877e8093 0x3844d04047808e 0x13aa034c1670093)))) (q (q (q (w 0x3d424f86b30326 0x1c543ce844f0a96 0x119c2a086490c96 0x11c1e785651096) (w 0x25d445340958d8e 0x1afc21c80950d86 0xf3c2b285170a6a 0x11c36083eb0d8e)) (q (w 0x25659986c50102 0x152c33185b100d1 0x13b4273817b093e 0x11c1e780810aca) (w 0x194c04d892a80d3 0x119c13f85410712 0x25e2b280f500d2 0x68c35a82130e95))) (q (q (w 0x1e740ef8a7b0a9e 0x194c325809b0b7e 0x119c13f85410712 0x159404b86b30bba) (w 0x25e28b8047079e 0x119c03485dd0d65 0x1c8427c8541088e 0x152c32c865f0cce)) (q (w 0xca41df8495093e 0x9341e78565012e 0x145c1f4883107ce 0x11c04083eb0d8e) (w 0x3d4024816880d3 0x86435040498102 0x12435981350d6a 0x152c24f84970242))))) (q (q (q (q (w 0x192c2d8879d0a9e 0x1b0c23485410ca6 0x7b429a86bf00d2 0xfb41e785650a2e) (w 0x2541f586c70d8a 0x12604080471666 0x17c3d88a4d0471 0xfac425847901c2)) (q (w 0x2024023406987da 0x1f7c1208a24812b 0x11c04083eb00d2 0x11c1f383e9049a) (w 0x11e429a80df0102 0x7c1f58835121e 0x9641df838905ce 0x93420f82a3012a))) (q (q (w 0x20402383e707d2 0x128437e40698092 0x1bec246848b0872 0x196432f87d90e42) (w 0x484265841d0a2e 0x44412181730426 0x25e0c585650236 0x84c09089910995)) (q (w 0x474089824302e6 0x159404b828d08ce 0x17c23d86c70316 0x11c1f583cf01c2) (w 0xf9c1f4824d0102 0x7c023828f0102 0x25e17082a305ce 0x7c04b80a30011)))) (q (q (q (w 0xefc15182e70712 0xf9c126825905c2 0xfac59981ed10b2 0x254024853500d2) (w 0x14cc023808107d2 0x12602380810862 0x11c04083ed0d41 0x11940d18ac080d3)) (q (w 0x150405684670422 0x1c8424581211666 0x196432f85bf0fb2 0x1b0c250854b0cc6) (w 0x1b04467828f0786 0x96c41a82e10886 0xf3c2b28537014e 0x1e2c3c183eb0d8e))) (q (q (w 0x11c1f383e9049a 0x17a04ac0490102 0x2604170409782da 0x212427d828f03b6) (w 0x196438a87d90cce 0x128421c85650a96 0x68c07881de8147 0x18b40508726814b)) (q (w 0x1acc07a87c50e2a 0x93c12e80090a32 0xf9c1f4824d0f16 0x1afc04a8081008e) (w 0x1ad2050c0490d86 0x15940508935121a 0x2041f586c7079e 0x29e04a8069008e)))))) (q (q (q (w 0x37c02e81f30285 0x144c1068769036a 0x154428a86b50426 0xf3c2b2854b126a) (w 0x14c421f80690d8e 0xefc23c899b012a 0x9fc30b82a30786 0x9343c183eb1096)) (q (w 0x20402383e707d2 0x144a056c0490f16 0x150428a80df014a 0x198c32f85bf0e42) (w 0x2ccc04a80810aca 0x6d443c40a58092 0x84c10c86b50416 0x11c04083eb0d8e))) (q (q (w 0x1ad2067c09500d2 0x1acc0da8717024e 0x6640c980f101da 0x13436086bf01be) (w 0x145428981a31336 0x127c27580cf0a9e 0xf3c23c83c3015a 0x159423380a50d8e)) (q (w 0x212c13f8617077e 0xfa4126878307d6 0x1243c5808107ce 0x254298843f008e) (w 0x15b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(11,59485062437019035034756677438475403335),(21,10330573020586223779857),(35,1802335),(36,14698602591),(37,130302598029450),(40,96217066512527),(43,131956495228975),(52,14697619484),(53,1062978719843835950),(54,126457662332999),(58,6493907013966452818001),(61,34456525915544701768908806),(64,1835103),(66,8670983143871089336523),(67,103366643605651),(69,72846451614926928132833487),(71,788221204657979531),(74,16242139231),(75,6530917596803896524934),(78,8302021240799134081227),(80,72544035665549386475995231),(81,283149325588200173606098830631137398456377),(82,14057436918093081018463),(83,940906973892554559962634616927),(86,132506856415327),(94,8265073686362482475151),(101,119857237680263),(105,9298167940976408625341),(114,222104838832168),(120,14362542103),(128,139104060407989),(131,63145794036037720617211347521329856569),(138,6899915548466227757198),(148,206715971444761),(155,1058470171944280203),(157,76473450479738993033724076),(168,76473450479738993235148974),(173,100949475365900790123339790),(183,11879637135),(216,932341341543014539),(220,103916332540050),(228,316950130963832016073621487704),(235,1139543762471190740),(246,1859799),(256,12685041819),(259,6899879516919020281999),(266,1414199006430928938),(279,9335142492817742848157),(285,16912392307),(290,8855473062466562695215),(299,1878064824006098994),(316,13208332681419164295238),(320,7416487435122425118868),(321,1139543212648243401),(332,32039633624114613744893962),(338,8671005660219421343883),(343,4722803383716654194714),(344,1630361895557636173),(346,139104463233197),(347,63140926257732844179407098236942032968),(355,8597119600882410184846),(360,139102986395765),(380,76171182140359338062487722),(387,132505379938511),(388,123709286916303),(390,109411771653779054783848495),(396,132505379938449),(398,96768768532615),(399,1085494517279621265),(402,8855450582408893153424),(416,1094495120404332698),(421,133055739748507),(426,76473487400253688972263598),(431,1103501220080320664),(433,3416435),(437,954876934013116511),(438,1761382),(440,1761394),(451,3416427),(459,15436791923),(465,3481963),(468,3481903),(469,123709622419609),(470,132502963167313),(471,121510599245976),(473,1094478076094660755),(476,104575551798932480008347677),(480,9003105606939358675099),(488,134702188298408),(503,8154375214670621786268),(504,986399382491603098),(506,9298240006267967611082),(507,7140032168159245733069956756283486),(509,123709890822301),(511,1013428677374443677),(513,1139540462124204220),(514,37480832969660159670714408),(516,1135028616763613340),(517,34760602292582298973306927),(518,316947410253454002462005059606),(519,871585957584304634250622935127),(520,193520556695625),(521,12618090910408098652182),(522,12765628834750780792858),(523,1139542662825058485),(526,1711436585595797564),(527,1085485721589465289),(534,9298217479472999424154),(557,15637995687),(560,124807925784691),(573,39881505362609284601698881876350075014),(578,517286689427102108695301729244003095109658),(589,74055672631994578025996458),(599,33853944816845430664527916),(600,7464233777429623068099558614106184),(626,8892380109248801398926),(643,74055672631994579234283722),(644,1058448728716075162),(648,623995230898868868974619549850),(654,1666400589322141749),(655,76473450488742895968469198),(661,76473487400253688703828142),(663,16443482301),(674,576517933217022008),(683,132506252378321),(691,28992077918),(698,213856219643910),(699,8486466158039661658246),(700,139104597278907),(701,170426852646934),(702,1103514963975757970),(703,17531121683048928624328710),(704,213308745809960),(705,224853617901608),(708,1058442130840731787),(709,232760536037143348928926007322),(710,3547451),(711,1914089222441615402),(714,3514649),(716,3514653),(717,3187043),(719,990912328437547147),(720,218258695880776),(722,139100771164253),(723,1085481323139809415),(726,4722789847075960176654),(728,3547439),(729,623994626214584604382704558251),(730,623994928667391397284161454136),(732,586835264922934209310628372494),(735,3547447),(736,139102986346675),(737,4722884448507866341402),(741,1612345298024710191),(742,3350845),(743,130307833077937),(744,222656742391880),(745,186372858675272),(746,68725987041368),(748,76171219020333936612565192),(749,224306009833544),(750,132506722107567),(751,16980091048),(752,1666400589322010674),(753,139104597401773),(754,264946674716486426867945562182),(755,4722848418062922276878),(756,3514703),(757,3187027),(758,3383639),(759,14020088509750865256508),(760,3514711),(762,3416411),(764,3514715),(766,76171219020333936612573384),(767,11585118278274758623261),(769,37782916796577929243353117),(771,3023201),(772,4722848418613416312911),(774,1085489020191482032),(776,576517932746850329),(777,1245241),(778,3449191),(779,1085491219147604166),(781,2973999),(782,139100771664026),(783,1360143715469180942),(784,139104597409979),(785,2974031),(788,842259452384067718),(789,139104060383445),(793,4612194984015461744688),(794,8707921672962785788108),(795,13577312604388730871887),(797,986402131606552718),(798,139100838338653),(799,3121467),(802,932341891634348177),(803,9335137971074227364009),(806,134706416525492),(807,1040449725315760270),(811,1053937981860438171),(813,563013181648896060),(814,4722789854223926640666),(818,72543149920053637432459356),(819,3383667),(820,4722929496601989464156),(821,28186771550),(822,28455207006),(823,28723642462),(824,65893393987040003142942866),(825,871572052945076654060780372060),(829,1080977169931051089),(831,9298140877039728304144),(834,61149599567608196705190763348494131248),(836,102816753819802),(840,71032730817082911062605962),(841,123159664853081),(845,1080987066072694873),(868,986406529451647123),(875,8265069165717538734161),(879,10201342041),(880,1080987070233444441),(882,1135030265761988697),(887,76171181775491893016797263),(891,32340979549720044529565710),(903,96218677321870),(904,14832836817),(905,113813011112078),(906,3383655),(907,3800254485006878162958),(908,1053958323832209555),(909,1035951069798907993),(910,783720353071489158),(911,14020088509751603503133),(912,3449209),(914,2176945508470663233542),(915,1657386792527913008),(916,38689906309194081282752568),(917,34155954870293303012827153),(918,4280081525947423653944),(919,8929210537655118815371),(920,27717009502),(921,1139544311153000629),(922,12987070839973862924305),(923,576514084926324816),(925,129207784136843),(926,131951059804241),(927,3099395317540793450536),(928,576524530286788664),(929,3481959),(930,38689869460746878073749542),(931,522479686094930008),(934,93469629595694),(935,1085497268072218825),(938,129207784259693),(939,842269349196808334),(940,1058448728514674830),(941,1360143715536330794),(943,114363101405199),(944,129204092354606),(945,12987016787982040104977),(946,76170370064718250629636177),(947,32340979549718945017839630),(948,1094477525801844870),(950,72846340956976084891861126),(951,9335142475773030801579),(952,1139543212648366288),(953,1139543212648317130),(954,12416549017),(956,3514721),(957,3481935),(958,3449143),(959,14631485535),(960,3416379),(961,1013431426891784399),(962,1040449725382910154),(963,139103322218696),(964,102815948423322),(965,14362984543),(966,3383607),(967,3449175),(968,4722888952109305839641),(969,117658147283078),(970,4722830405311532490766),(971,1950085030084919310),(972,64685131804301781553561614),(973,139103053766856),(974,3416445),(975,12081045679),(976,213310893555784),(977,3800281508254245535758),(978,1058466322848465038),(979,139100771729562),(980,576514084926357584),(981,1008876691584155728),(982,1058448728581857446),(983,1062978718233223343),(984,132503769120943),(985,2213875032012842385434),(986,2213875028713502097430),(987,8670987648569691422859),(988,1139534415481421978),(989,2064513),(990,1139543211977187537),(991,1835137),(992,7674777888649368436870),(994,1612350795918393382),(995,128650578813027),(998,13872460506818700574776),(999,1085497268004847784),(1000,16107962497),(1001,132505715417264),(1002,3481969),(1003,1135030266030686301),(1006,1040445877024571527),(1007,12416557208),(1008,972895730300797011),(1009,972895727079022663),(1010,1089974476467503274),(1011,990912328639144083),(1012,3449203),(1014,1139543212648317098),(1015,9298244509318241452204),(1016,1715941834557816888),(1017,968388282986643591),(1018,1843224),(1019,1085491220020134095),(1020,1035947767102824487),(1021,66196621656182437952249999),(1022,1414234190802993194),(1023,13577871088677286715472),(1024,594278926635913260167079264398),(1025,13872419970023470596121),(1026,14020088508102268911676),(1027,13577366650333239574576),(1029,8633918497494601515146),(1030,7933032307878446350474),(1031,1918659564040838266886),(1032,32340684347767820887670790),(1034,139100771729578),(1036,76171182131347190535807123),(1037,1139544862318485724),(1038,1139531116342493384),(1039,114363102093451),(1040,123709890977992),(1042,7969961829222340280455),(1043,121510599155912),(1044,968388282987135177),(1045,8634062630277010899082),(1047,1085497268005109960),(1048,123709622509772),(1049,1085497267669557417),(1050,1058466322915647686),(1051,1139544861244612796),(1053,563013181648863288),(1054,576514084926357592),(1055,4722789871818260496410),(1056,8486488679886492393677),(1057,8634067138824709456076),(1058,1135037413930541228),(1059,132506990731433),(1060,13356005721448725102666),(1061,9298244509318241820880),(1062,134702725243050),(1063,4722888963654916227154),(1064,27918336094),(1065,4722929486155689426973),(1066,1058470170803527819),(1067,9335137995265295384776),(1068,76171182131347190535807180),(1069,4722789853673566847002),(1070,576512433108434966),(1071,576512435188809753),(1072,1139534415280079048),(1073,70730683825120790760251596),(1074,4612194984016132948048),(1075,8892389113150192607367),(1076,12616933425),(1077,1585329197751697487),(1078,8486466158589753508040),(1079,130307229155533),(1080,1612350795918622790),(1081,986403780672577675),(1083,1139544312227045589),(1084,132503232192680),(1085,8670983144970466771151),(1086,102816283861146),(1087,8634058125577939419334),(1088,9298244509318241714380),(1090,139104060407995),(1092,69521130771167260804972683),(1093,4746653365566915466453483746058440),(1094,9335092956520846581959),(1095,1085496717980852429),(1096,792729753094414482),(1098,1058466873409667279),(1099,37783101318056363772248104),(1101,111225787599529900205940815),(1104,1139543212648267957),(1105,1062978719844114637),(1106,13873608931871713525801),(1107,14020088509202183315548),(1108,1085497266998477000),(1109,132506990485703),(1110,132506990485680),(1111,132506722107537),(1112,12322848430735546228806),(1113,6937420966373282454330931436748870),(1114,130305953980587),(1115,4722875442960160981071),(1116,916177787583101432530488442964),(1117,1085496717980950733),(1119,8154447280511064170674),(1120,106390195055573523063570461),(1121,133053592002706),(1122,1089973925570625682),(1123,846779546028187787),(1124,8929215044004330766538),(1125,8929282601297611768013),(1128,1139543762806735053),(1129,599233709255209296722970951818),(1130,599233709292125307270466224332),(1132,626470808782878213465190285513),(1133,12987196947361572855902),(1134,8892389116998885998797),(1135,139104060407965),(1136,9335137998015416770772),(1137,5132048865247106901334425022660752),(1138,132502963200081),(1139,139104597278893),(1140,13577943183108252508263),(1142,986402131404865678),(1143,1139544862318100653),(1144,102816686661805),(1149,113809252556943),(1150,1103511116020621519),(1151,34156139337734042256015377),(1153,1058470171206344843),(1154,8265136760399987286172),(1155,196819494387753),(1157,11437508310083813441558),(1158,1094495119531794579),(1160,70730204196260227071967433),(1161,1094477525197996179),(1162,916151800327122249307646722098),(1164,1855553423006302296),(1165,1049465718582927530),(1166,130306356682952),(1167,76473487395749536770457772),(1168,936862535436583047),(1169,1089973925906169995),(1170,8965964399367460831366),(1171,329429557023886424276479991291152797139087),(1172,1139544312226742453),(1173,238048025821206),(1174,8892375600151817486536),(1175,139104395657389),(1176,9335151511563211866289),(1177,68725987041305),(1178,114852675792881974466011165),(1179,4612194985115711602740),(1181,102816485294234),(1182,1139540463198052540),(1183,986391685037899933),(1184,792729753027223687),(1185,1058449279075868826),(1186,1085463729074946190),(1187,932356186829086859),(1188,1035924132972314758),(1189,896312544523829383),(1191,120960977551507),(1192,8633913992795529773222),(1194,9003065076741266096306),(1195,70730204160228680669446282),(1196,1094478076094881962),(1197,71032730812578761746538634),(1199,128108541042831),(1200,1040428282691272873),(1201,103366643761299),(1202,16443400372),(1203,1049465171377447046),(1204,1666395641519816763),(1205,134706416214162),(1207,1950085030084952078),(1208,8265082710607321956496),(1209,98416425255046),(1211,1080994218401956011),(1213,1135039063399309484),(1214,32644945066125572801159182),(1215,32644945066119525420056590),(1217,1058470171944542378),(1219,35063091929836598136889370),(1221,4722789847626051567654),(1222,1396179110363332646),(1223,132503702012077),(1225,76171182131347188388020378),(1226,13651540937845836177511),(1227,1089992620221554834),(1228,1035951066040360999),(1229,9298244509316563935374),(1230,129207784546474),(1231,79170139185167),(1232,113259361722383),(1233,12322906976431257542726),(1234,111225898279992691517685777),(1235,1085496717980688557),(1236,846779546095444138),(1237,1139543762470928564),(1238,986399381686542483),(1239,102816753819818),(1240,101716571013289),(1241,9335142475223274987690),(1242,132503232192687),(1243,1139539913509036205),(1244,1134992874514653275),(1245,702645111263797276),(1246,981868288160776281),(1247,1085495068646342832),(1248,1139543212648366256),(1249,12765583798204147130397),(1251,8929070911222122234002),(1252,1135026963334570077),(1253,9335151511563211866284),(1254,626471413208682846405227020459),(1255,1058470170803527855),(1256,9003105611336935686322),(1258,128651249983597),(1259,130304208887976),(1260,623994626140594960057253593254),(1261,1085496717980590253),(1262,76473487400244890865991861),(1263,139100771778736),(1264,132506990485677),(1265,914332989407846546),(1266,1085491220020134100),(1267,1139544862318485692),(1268,2810159),(1269,119853948723275),(1270,1053939631262097546),(1271,139104060121269),(1272,990912328639144093),(1273,13355929156955920621615),(1274,138553095626845),(1275,139100838273117),(1276,1253472),(1277,1058466322915647630),(1278,131957033410728),(1279,1008892088639234076),(1280,96768768655499),(1282,16174710961),(1283,1085491219280551951),(1284,1892466),(1285,128104850071694),(1286,8634058125027780444298),(1287,1103511113872875695),(1288,8634085101539662078048),(1289,15235178663),(1290,102816149774488),(1291,128657693171867),(1293,13208386729564038815782),(1294,103365905588376),(1295,76169927396920719559073873),(1296,8855139796093801996316),(1297,8744810635517526139046),(1298,76171219020333934464827560),(1299,69521130766643865874161798),(1300,792729752087707787),(1302,786448),(1303,7583965263),(1304,1135033558256984169),(1305,932341339932188806),(1306,113811198722191),(1307,14020088509200706527261),(1308,1139544861244530869),(1309,1058466322848489614),(1311,109412029908202684592807978),(1312,1035945026109628550),(1314,981870491076845706),(1315,76171219020333936411238600),(1316,1085482423054205080),(1317,927826745054322822),(1318,12685107368),(1319,72846488553454369823391887),(1320,8633923006042299809964),(1321,1139540463198101691),(1322,1139543212648267963),(1323,1139543211641372845),(1324,1187868),(1325,1135040163111411824),(1326,8043694750228364476572),(1327,76473450457220447221768399),(1328,13872528067961144795192),(1329,1058449279075877039),(1330,936862533154881671),(1331,990912328102273181),(1332,1058466323049701515),(1333,72846267097939996992471174),(1334,9298240006267967250602),(1335,131951059410991),(1336,120410617364555),(1337,127005338452137),(1338,8080516174183870578843),(1339,120409073991837),(1340,15033934011),(1341,1396179110363332630),(1342,1139513522210095258),(1343,1035941169227751463),(1344,53332622934096),(1345,53332622901328),(1346,70729023428980979902242951),(1347,85768014356507),(1348,14631419999),(1349,579425458483167335003517681831),(1350,1085495067438088337),(1351,1360181098931675174),(1352,91282533492991351870316558),(1353,1139543212648169617),(1355,792729753027199111),(1356,1711436585126035516),(1357,1824026575072108616),(1358,8744598960837414461610),(1359,1837537373954220104),(1360,72846414743955678869184710),(1361,27447992364),(1363,1914089222441812010),(1364,1139540463197946044),(1365,1058466873409659027),(1366,1058466322915647623),(1367,1085497267669303441),(1369,8486515704233438339277),(1371,132503299317935),(1372,9335137998015349260457),(1373,9335137990317962666160),(1374,1013430876934668495),(1375,119857236893723),(1377,8929291605748087439565),(1378,1139531664621772981),(1379,1139531664621740208),(1380,1693417239149862968),(1381,1085489020795486384),(1382,132506722099345),(1383,842272098110234792),(1384,1000367381624130189909299658792),(1385,1139541012685193392),(1386,1842036576742637608),(1387,1139543212648169648),(1389,1085495068646301872),(1390,139104596238397),(1391,1085495617529675945),(1392,932341891634348167),(1393,6789090952341407989849),(1394,932341341542989959),(1395,599233708111389552671066538156),(1396,981870491076804751),(1397,1094478076094881946),(1398,9298244509318241558704),(1399,950362888019001491),(1400,128105185681579),(1401,13208386729564038815791),(1402,4722875446258695864376),(1403,15975961310911032246286),(1404,1080963428250927248),(1405,1058466322579603590),(1406,1139543209426747561),(1407,139100771663923),(1408,1135039612953878697),(1409,1139543212648358057),(1410,1134990677303369817),(1411,9298086840441269624910),(1412,8855504605810728960144),(1413,316947410253449497213042663446),(1414,1286168),(1415,38690238436166247341867100),(1416,8855328947281171587153),(1417,1085484072322023622),(1419,8043721780623295242378),(1420,12766200854575686836250),(1423,70125999567891541779857544),(1425,626468692572326017162544390299),(1426,5111763977949803445272300662423759),(1428,990912328974688403),(1431,129205167022126),(1432,1843257),(1433,778297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84c1e183b30d69 0x29440280a7126a 0xf3c2b280a1068a 0x1afc234843f00d2) (w 0x1b0c25080950a62 0xfac36386c1015a 0x1aca050c0470102 0x484078805d0e2e)) (q (w 0x83406f81a30ed2 0x84c28a86b50a26 0x294402854b126a 0xefc1e182a3009a) (w 0x128405082e105ce 0x10fc05686c308d2 0x1b1c1e785650d82 0x1e2c023878307d6))) (q (q (w 0x14c435f80690102 0x1272034c049012a 0x17a04bc903012e 0x142c1e6881f0326) (w 0x27ec3b6806f012e 0x93441a827f06d6 0x1a415083e707d2 0x11c3c180950a62)) (q (w 0x25e04080490f16 0x1ae406f88030d1d 0x10dc22687150c92 0x25c361885908d2) (w 0x1afc0348835049e 0xfac1f48b330a62 0x1243c580470f06 0x218a024c0950102)))) (q (q (q (w 0xc3c5928785057a 0x2a243bf80470102 0x9643c340698092 0xc3c0348aa1012b) (w 0x14d454480470102 0x1fc2034c0490efe 0x159428b88a70146 0x1245448047079e)) (q (w 0xff4488409788d2 0x20404b86c70f0e 0x1b04544877f008e 0x1a436184310092) (w 0x1afc36280470102 0x1a6024877f0a6a 0x1ad404bca5d0939 0x58c4c68121047e))) (q (q (w 0x17740bd86b301ea 0x1c842a0846709da 0x198c32f85b10b7e 0x1b1c24f85170a96) (w 0x15943c388a907fe 0x14d435f8047079e 0x223c4188b33061e 0x204544877f03da)) (q (w 0x36420440a18092 0x28e0248081008e 0x1fb40b6806f124d 0x96417380a315ae) (w 0x223c41880a10492 0x1b145448081061e 0x286024877f03da 0x7f410c8a870d51))))) (q (q (q (q (w 0x1d7c3e240a5835a 0x4d435980f50c3e 0x125c09080a50d6a 0x1e7420e854b093e) (w 0x192c2d8858d0e2a 0x2ccc2a086530c92 0xfd428b882707fe 0x2042b287870d8e)) (q (w 0x11a45448047079e 0x1ad2052c0490d86 0x26340ee812115fe 0x16fc2d880f50c3e) (w 0x13f404d87e0814f 0x1243bf81ad14f6 0x125c2ac8a5c815b 0x2b435a80cf826a))) (q (q (w 0x16fc33380a70d66 0x15942a086530c92 0x100423480490d8a 0x59a056c0470102) (w 0x15e2dd83a900ae 0x44604080f5131a 0x50e24b89b115a5 0x1aec3508a870199)) (q (w 0x16643be8a7b0156 0x84c0fb85c90b8a 0x50c09084930aba 0x37c474868f08f6) (w 0x14540238401079e 0x6b417080a3015a 0x444359805900ba 0x2a2412c82e7009a)))) (q (q (q (w 0x1b0c32987cd0c72 0x28405283a51666 0x20436281ed00d2 0x1243bf85350d7e) (w 0x48454381fc8157 0x11ec0c581430d76 0x164055858d01be 0x6b408886b300ba)) (q (w 0x1341d28b330d6a 0x1004544825905ce 0x14d435f80a50146 0x1dfc0f680690142) (w 0x11c04080490d8a 0x13d402b81dc8157 0x3d40538619089e 0x33c35940578102))) (q (q (w 0x100405680ab00ae 0xb9c599804d0146 0x2941d2825905c2 0x1b1454480470102) (w 0x284361846903da 0x1dfc29a86bf00d2 0x11c04084310092 0x11e024877f0a66)) (q (w 0x126125833d1085 0x3b202bc3811541 0x11e41058a7d045a 0x20aa034c7710a56) (w 0x45c01640818686 0x2522016c4ed051a 0x208402440a18266 0x29625a86348147)))))) (q (q (q (q (q (w 0x1c2a053c2c30929 0x13aa055c56f0ad2 0x182436040ad9446 0x16b2066c6bb0d6e) (w 0x1832067c04701ea 0x275436141118582 0x50e02387a8822f 0x1bb20a2ca110de9)) (q (w 0x20f20acc6d505ea 0x6962b68163808e 0x22b20edc0470e61 0x91c4824237896a) (w 0x1adc17a86c28473 0xa1e2b786c284e3 0x13ba146c5710dcd 0x1e5c2fd42918332))) (q (q (w 0x7e654381f8853b 0x109a148c4c10521 0x3d4341429f808e 0xc160da8ace8587) (w 0x1eaa188c8c71249 0xc141054317808e 0x18a41884305841a 0x51437c4311918e)) (q (w 0xcce06a81f2828b 0x1eba19fc1330011 0x2a3a1b2c2c5057a 0x3d437e436782f6) (w 0xdae0238a8086d3 0x1cfa1b7c0470cd5 0x11c332437d872a 0x272c4988a148743)))) (q (q (q (w 0x19c440a43bf844e 0x11c41f43e5844e 0xffe4f586c087db 0x102651b863f0bfd) (w 0xdd220cc0470e51 0x11c2154375808e 0x10ae0238762884f 0xeda1ddc0470775)) (q (w 0x11c21443b7808e 0x109602384248853 0xde2211c0470845 0x11c1bd4379808e) (w 0xdde023837686f7 0xb4a1dec0470779 0x11c16a42d3808e 0xb3e02382ce85ab))) (q (q (w 0x20ea16bc04705ad 0x11c42e4453808e 0x11ee023885e88df 0x159a241c0470e81) (w 0x11c42844a3808e 0x132e023866e8987 0x1e4226fc0470cd9 0x11c42d44f5808e)) (q (w 0x13f602388b289f3 0x180a28cc0471161 0x11c47f452b808e 0x152e02387368a87) (w 0x21921dcc0470771 0x11c3a2455b808e 0x159e023884e8acb 0x1caa2c2c0470e59))))) (q (q (q (q (w 0x11c3a34587808e 0x164e02388da8b23 0x196a2cbc0470cd1 0x11c2c54599808e) (w 0x16760238a828b17 0x18ca242c0470909 0x11c4c545ad808e 0x175e02387948b5f)) (q (w 0x1972157c047055d 0x11c33945dd808e 0x170e02385c28bf7 0x16d20e4c0470391) (w 0x11c57a45b5808e 0x180e0238b0e8bff 0xfda306c0471181 0x11c2a243f7808e))) (q (q (w 0x186602388528a8b 0x1aca023c047116d 0x17c41bc461f82ea 0x3d449585f28c53) (w 0x18be35f806d06f6 0x18c60ba80210205 0x5d2319c06102ed 0x25a31cc17312be)) (q (w 0x14c173463f826a 0x190e3ce84c28c83 0x13e2325c0071451 0xaec58b4651824e) (w 0x19561ce829e8ca7 0x28ca32dc1490b05 0x255c174465d95ca 0x198609a89488cbf)))) (q (q (q (w 0x264a331c3b110dd 0xfb225cc4970972 0x8dc55443ed865e 0x11dc42b4665896a) (w 0x91c125831511ba 0x199e56f88e0862b 0x157a167c2eb059d 0xaf415441d383a6)) (q (w 0x19a64f4837a8553 0x504001805b144d 0x223443f466b827a 0x19be4d787e48cdb) (w 0x21fa318c63102e5 0x114397467184fe 0x51c0fd4673827e 0xfac46a414d829a))) (q (q (w 0x1a0e1fe88d08cfb 0x10d42a9874f0f0d 0x1e1c21888d88d3b 0x19cc09e469f87d6) (w 0x2a442eb86ce827b 0x1aa606589c68ce7 0x18d2367c4b50805 0x137a31ac4950576)) (q (w 0x17c426546e38faa 0x1bee321854c8dcf 0x137a12bc2570985 0xc4c27546ff8ef6) (w 0x163e2c784de8e0b 0x13b2384c3d3053d 0x894106470d88ee 0x88c0c389a88e2b))))))) (q (q (q (q (q (q (w 0x8c1354717825a 0x1ca61d184de8e47 0x1bee250856b0df5 0x10a2395c08d0379) (w 0x1dbc337472d8606 0x1cc61ea83ba8e5f 0x3c239bc0fd15c9 0x169426d473981aa)) (q (w 0x247a2d2c3030e5a 0x4b43a0c9cb03a2 0x13b416e84648e8b 0x21342ae42dd82ee) (w 0x4d43f647478456 0x1d2e4f789aa8e93 0xba23a7c1d50af1 0x11d44df475188c6))) (q (q (w 0x1c8a3a9c78707f2 0x1c340bb846504f6 0x1fba391c47701f6 0x19223aec4e9153a) (w 0x7ac241475f83b6 0x11940b782e68ec7 0x1dde29386208ed7 0xd9e56b83670fd9)) (q (w 0x26bc34484b50cad 0xa4c2c7465793de 0x1dfe0c986b28b1f 0x1d723c2c0df01e1) (w 0x192c03045b38b66 0x7bc3d8464b82ea 0xcbc14983bc8ebb 0x1adc35d86c10d8a)))) (q (q (q (w 0x110406580688f17 0x91c33840698f82 0x15e29a80568ce3 0x1e4643682bd1115) (w 0x10fc417848f10d9 0xbbc2ed448f83da 0x20c43fb42ef85e6 0x14c4221846485e7)) (q (w 0x15b41f181428f2b 0x1e761ea836a8f2f 0x1e1a398c0b90e61 0x132a3d4c431163e) (w 0x165a3d5c2510c52 0xc043d047af8a2e 0x278c1e4430185fa 0x126c2f147c3878e))) (q (q (w 0x8742c0449b897a 0xe4c24144bd8436 0x105e20b891e8bc7 0xf22246c7290919) (w 0x1414281820b0a5e 0x39c26087ce8a07 0x1ca60d684f88a5f 0x132a131c26308c9)) (q (w 0x63c4b047c98ad6 0x188424888148f97 0x14c4280850d087e 0xdec1a783388a1b) (w 0x23f440d433986f2 0xc2e18583070f36 0x1d621a7c2a10f6d 0x1ede09a8175021a))))) (q (q (q (q (w 0x2ba2000c0770001 0xfc32940778112 0x1f363888aca8ca7 0x1f6636189a50ced) (w 0x1adc361889b0d8d 0x45c26c47db8d82 0x1af226cc6c30d8e 0x1b5c37a47e193ea)) (q (w 0xe440b1467b8cf6 0x10662b884188daf 0x3b23f5c5710d99 0x1e523f8c10f0d12) (w 0x11dc4b084650922 0xde2401c84701f6 0x9c32f4809813e 0x170406883ee804f))) (q (q (w 0x204e11388150c3a 0x1c4c17285cf0805 0x221415f8976902f 0x7441058817142e) (w 0x4d44e581770f3e 0xb9a40bc2270e2e 0x29d215dc2e90576 0x3ac4d9481f8406)) (q (w 0x209e56f89be9047 0x27921f9c3f311a1 0x131a416c3eb1062 0x18ea41cc9771046) (w 0xa7a31dc05d04ce 0x19043e0483b871e 0x1f0612588dc8c83 0x1cb2306c56d0c19)))) (q (q (q (w 0x15b4384472d8ae6 0x19c614286708e13 0x21b241ec2c51585 0xc3c045483f9112) (w 0x195e07586568117 0x1902262c8390989 0x15ac30146418006 0x15b62b686188c07)) (q (w 0x1cba30cc18f0e45 0x15c43424723845a 0x16d605585b48d0b 0x17fa397c1350e89) (w 0x15a43d745ff8ade 0x11e2b980468ad3 0x1c8a25cc1350971 0x36c345472381d6))) (q (q (w 0x140e28185128e8b 0x18423d7c05d152d 0xf02308c0f508d2 0x89c10585790a1a) (w 0x10661c784188783 0x20e6389891d05c9 0x267c427c0e10d79 0x20b619d882c90a3)) (q (w 0x1f3a167c28f059d 0x25f435a485382a6 0x1cce118873290af 0x1b0c35f806d0f89) (w 0x15bc369485b8d72 0x56e37f815a8da7 0x21762a58a1f02c5 0x195635e87bf0ca9)))))) (q (q (q (q (q (w 0x139a42fc5c101d9 0x12dc31a84eb15e2 0x24cc36344b7933a 0x18d634786bb0d7a) (w 0x218e05980db0061 0x182432c12f0c61 0x1ea43ac005000e 0x1ee0f181e10386)) (q (w 0x90a441ca610d7d 0x17723ffc5610ffe 0x1b8c3ff4887950e 0x1d7e3af88828dc7) (w 0x161a444c4b70149 0x1a3c361867703d6 0xc8a2c3c6bd0d7e 0x13b425f831904f6))) (q (q (w 0x188c169427b89d2 0x1b541e986dc8633 0x5e632e81788c47 0xf3232ec2670cbd) (w 0x10d236ac3cb132e 0x18a21d2c82f074a 0x1c444964629849e 0x1b41ba46dd86ba)) (q (w 0x3c41c987aa86eb 0x1022388c68f0d72 0x14d435c4409835a 0x13d619784f48f57) (w 0x8ec06f868f0f56 0x1aec29886c50f76 0x20ba445c7871042 0xf3c2188569093e)))) (q (q (q (w 0x1b143c3888b0d8e 0x22343af86c2911b 0x1eec445868f03d6 0x37c36287870476) (w 0x4844d080ce8ebf 0x273c24e886d0d66 0x14cc04b84930d7e 0x1ad410980e1091e)) (q (w 0x20841e789350aa2 0x1eec1fd86a10d8e 0xb142fe849f0ebe 0x10c43c3888b105e) (w 0x123e3c387bb0c86 0x1adc35f80df0e21 0x1e1c3dd848f0a66 0x1d7a247c88b0ebe))) (q (q (w 0x29940bc45518a66 0x14244898769146a 0x190e35a86b30ec2 0x1f1412a837300f5) (w 0x2a1c05b864301ea 0xa3c1db83bb016a 0x1aec1e7886d107e 0x13c41fd86a11042)) (q (w 0x222c35f87c90bf2 0x137c3a184a30b7e 0x1e1c36386c30ad6 0x154435c875f091e) (w 0x1afc07a87c480f7 0x15ac26f87431116 0x123c3c386c70d86 0xa54000805086e7))))) (q (q (q (q (w 0xb5416b867705de 0x934026834d02b6 0x1c92000c3650eb2 0x24d40a683bb0072) (w 0x864543888703f2 0x3cc07b80010d6a 0xdcc35987c501de 0x1ae403d86b700da)) (q (w 0x208435d83cf0aa2 0x17e42f483fb0d42 0x196444586bf0f92 0x1d0c251858d03b6) (w 0x1b1c361856b09be 0x203a000c48f0f0e 0x3cc07b8331016e 0x216c35c80cd1632))) (q (q (w 0x86c10e85330f22 0xf3c00086c1100a 0xfec35088210d76 0x222c35f87c90bf2) (w 0x137c3a181db0cb2 0x1e1c36386c30ad6 0x6218875f091e 0x822028c29305a5)) (q (w 0x1e2a03bc20d00ee 0x177203dc4cb0bf2 0x67438640b7824e 0x3de036837a819b) (w 0x53625a88770ccd 0x56e00280cb1189 0x1a3a0fcc2870ec5 0x1f04418421d8726)))) (q (q (q (w 0x5e00b844c852b 0x1a320e9c1d503a5 0x242c1bb42d383d6 0x12da16ac5ed0f1a) (w 0x49c3ad42ef9176 0x7b60f6849c8663 0x142216bc5e905ad 0x228c05243658ed2)) (q (w 0x8845754373896a 0xfee1108958876f 0x123e24a85b90939 0x152a25bc38f0b39) (w 0x8ec441454b85ee 0xdde2f883768aa3 0x2822b5c8570d81 0x13ba050c00300b6))) (q (q (w 0x15a2160c2c1058a 0x76c3008423099e 0x133406d8a20858b 0x136c0e3865a8847) (w 0x70c56844cf8a9a 0x133c25084ad126e 0x11c454f8a9b0846 0x145c2c8853f0216)) (q (w 0x192431682d307ba 0xdbc3f481db0cb2 0x12b4551410b8ade 0x108454f88a5099e) (w 0x192432c810b0736 0x145c2b781db0c5a 0x1a8c10b8aa28217 0x77c03c83368387)))))))) (q (q (q (q (q (q (q (w 0x5242c181c50bc2 0x22e421d86fb0b5a 0x128c1b785bf0fd2 0x19242a08a6108e6) (w 0x1e8430785eb03b6 0xe6c2108a9f1536 0xf7c0858453071e 0x151c2b789b907ba)) (q (w 0x2b4203cc6ab0a2e 0x29842398937038a 0x12b428b856f0a82 0x70c0fa821e8217) (w 0x17442e6810b038e 0x1fa425684ab0bb6 0x15bc1b785990ad2 0x76c32485170c06))) (q (q (w 0x1aac2b783950736 0xb1448c410b80f2 0x1aac03c810b03b6 0x1e606f85170ade) (w 0x192453085350d59 0x1a9c28b856f03b6 0xb4c229868d0726 0xbe424b407980f2)) (q (w 0x89c57783e48217 0x1b1c2ad86c28387 0x1f7c06a8076838f 0x4b44788223128a) (w 0x1d7407642178fde 0x1dc4a2421f949a 0xed406a812d0446 0x47453c87b08447)))) (q (q (q (w 0xed410b8223043e 0xed431a42178a8e 0x18e210bc547042e 0x29b4531421f90a6) (w 0x1832111c1350216 0x30c43e42c5871e 0xbe61a7869085a7 0x1f92116c22d14ad)) (q (w 0xcde09a89cf1026 0x11dc07d818f05b9 0x85e0c9821685bb 0x7e012801f0eb1) (w 0x1e5a012c45f13b5 0xe4c40443e585ea 0x108e11b86ce8843 0x22b4201c40309d5))) (q (q (w 0x39c089895088e3 0x11ce09688228227 0x11617480450cbd 0x13b2211c42315ad) (w 0x940b942c7858e 0xcda012c12f0312 0x138431c412f844e 0x12b631484ca866f)) (q (w 0x16840d4832d09fd 0x101431286270aea 0x52c08484d10966 0x16bc13a80370026) (w 0x128c2d88a1b02d2 0x130c1b184df0e86 0x42621c848d0566 0x1fdc34e83610a51))))) (q (q (q (q (w 0x8642cc414b861e 0xace28b86fa8353 0xec2196c6ff1345 0xa0e25a82830c56) (w 0xe8c2ae849f0619 0x10542c585f70426 0x16921b1c1270526 0x10160ed862d0c02)) (q (w 0x247c16e85350c31 0x1056221872303e6 0x9ec401806d0f31 0x26fc17583070d26) (w 0x14840f9811d09da 0x1ae407883c103aa 0x81402682430a66 0x198a13dc2271352))) (q (q (w 0x178a259c4c7048e 0x90c0f286b9050e 0x298c13d89cb0a2a 0x14cc34782270e2e) (w 0xde4298806c84f7 0xe4c0ef85bd0be2 0x68c3b48ae10d1e 0x7940b8827b0f4e)) (q (w 0x90c35c89a90266 0x9ee29980f1044e 0x81407685230781 0x5da267c7f1021e) (w 0x1c5c4d484cf04f6 0x1c5c3ba82270486 0x273213dc2270486 0x61c07683fb0a46)))) (q (q (q (w 0x89c13d81930316 0xec509858884f7 0x89c09a82091286 0x1b0c2a186bc899f) (w 0x38c059838b0cee 0x1d6400c815b07d6 0x133c004801f01fa 0x258c0e7812f0882)) (q (w 0x250c09a80d10412 0x18842bc89cb093e 0x6440bd827b044e 0x64c0c580ed0482) (w 0x56e2ce86bc825f 0x1b8218bc3cf062d 0x1f4418b815b0dc6 0x89c12081910cf6))) (q (q (w 0xa1c03d42418326 0x90406f84b314a6 0x283c0c986b904f6 0x74410580b50a4e) (w 0x89c0c580ed025e 0x21340b6816b102e 0x64c0c580ed025e 0x2f43a88176825f)) (q (w 0x7542bc8a1701a2 0x1dd429b84150d12 0x4bc121866f026a 0x1d3a05ec22704f6) (w 0x47429b80ed0ea6 0x4d420b80bd15b6 0x9ec09782430cde 0x1d4c2bc40bd844e)))))) (q (q (q (q (q (w 0xc5e2b881628483 0xc7c4ee87bf00f5 0x34412086b901c6 0x1a240ea80b50af2) (w 0x4d420b8775082a 0x9ec09782430cde 0x9ec29b80bd044e 0x1af203dc27b08e6)) (q (w 0x1dba05ec68f0dae 0x4be113882301d6 0x906113814f1439 0x1a3c1c981f90d1d) (w 0x7e61df86b90a2a 0x89c4428b091439 0xfbc24d427b81ce 0x38413d80d103f2))) (q (q (w 0x89c12087890412 0x263a097c12f00f6 0x4be06f812f0fbe 0x1cf20fcc4190d79) (w 0xe3c1e78585045a 0x4bc35c86bd03f2 0x1b0a0fcc1e501b6 0xe3c53786770a86)) (q (w 0x1884477849f0d7a 0x89c35c81f90a2a 0x36c03d86b3025e 0x1af439e814283f3) (w 0x55c44283cf0fa2 0x36c0fc89df125e 0x11ec34b4143825e 0xf3c34987d102c6)))) (q (q (q (w 0x277c497819704f6 0x68c097807b0d72 0x89c0a182410412 0x3ac073814303e6) (w 0x19bc57c89de825f 0x1afa0a1c2270fca 0x1a3c36182870c22 0x55e03d86b90d66)) (q (w 0xd9c0b488110d81 0x14dc173850d009a 0x34127806d1492 0x2c41bc80910126) (w 0x16542f8802b015e 0x7842dd85bd0752 0x1afc598839301ea 0x3c434786a10cee))) (q (q (w 0x1ec35c80d90d66 0xf02006c0e102ae 0x14da015c523036a 0x3435e40918a0a) (w 0x15e41e784248127 0x2944276850505d6 0x6741218423023a 0x89c29b802b01da)) (q (w 0xb42057c12f00f6 0x14541e040b1879e 0x1c840ef81290346 0x182c30285370b7e) (w 0x1a4c0ab81eb015e 0x65e04980f1001a 0x78407681e515f9 0x182c29b85bf0056))))) (q (q (q (q (w 0x24c078812f015e 0x1acc0cb869901ea 0x1ec006869302ae 0x24e3a08a50801b) (w 0x1e52057c571084d 0x16f42f88379049e 0x2ae452881a303be 0x272c282841682af)) (q (w 0x12b4232419794a2 0x14c4337874b0922 0x4740ab87d1032e 0x66c12181e5021e) (w 0xf3c05e4197844e 0x1f4407681d50af2 0x124c40940bd81c2 0x74445f840683f3))) (q (q (w 0x22142ae8777057a 0x18020fcc22703f2 0x9c42c2842705aa 0x7ac58586bb13f6) (w 0x1cc34786bd0d42 0x24c05e89df00de 0x1b1406b82270fa2 0x3c40cb80ed0056)) (q (w 0x1ec00680e10d26 0x90a037c12f0d72 0x3b4037819f0cae 0x38434980f1032e) (w 0x4bc03d82270d72 0x2c4206406f801a 0x1efc35e86bb09ea 0x1ae4071822f0d1e)))) (q (q (q (w 0xac362869300de 0x794087815680e7 0x3b40ce84770486 0x1ec11386b900e6) (w 0x3c4349800d025e 0x279c0a5869e80e7 0x14c4113828314aa 0x19b2058c00d00e6)) (q (w 0x2cc40ef40bd87d6 0xe4c34a414b8b7e 0x55e1bc837b065e 0x1e1c3d4801b0059) (w 0x55c12787950862 0x1884270814b0be6 0x217c0e883af07d6 0x1ae4074865713be))) (q (q (w 0x14c436280f100de 0x29440d18073001a 0x89c03d812f0162 0x14c40588a5115ce) (w 0x34097807b044e 0x1a3c143847a805b 0x1ce01686b90346 0x238c29384931191)) (q (w 0x89c1f5883714a6 0x1aec37384128163 0x1b14058868f050e 0x1cc52882090a62) (w 0x1ec11386b901e2 0xb4037800d025e 0x1af439e859c801b 0xb4006869300de))))))) (q (q (q (q (q (q (w 0xea43df84de801b 0x7e424a402d82ce 0x2684016406f896a 0xac06589dd0b4e) (w 0x43407681a101fe 0x1acc06a80ef02de 0x36c06f89df02f6 0x1ec113812f0eea)) (q (w 0x98c4ee402d801a 0x1b7443140738196 0x119403987930502 0x17040e7874709c2) (w 0x14dc0378a51040a 0x3540ce80ed0056 0x1dd401680df13be 0x3403d8227025e))) (q (q (w 0x9ac19382e480df 0x119425d84930e3a 0x1ce29b80930fca 0x2c6249848f0d85) (w 0x258c24e8afb012d 0xb9c33d89a10162 0x1cec25d805f064e 0x2444e540ff8d66)) (q (w 0x14c413780ff14a2 0x2c2039c7d100e6 0xa04174867b1342 0x244b1807f0926) (w 0x91c263873b00be 0x1e4c35987d100e6 0x68408c8af902f6 0x20742be857880e7)))) (q (q (q (w 0x1429b82630f36 0x25942a983c680ff 0x814249807f0782 0x32c0d0811915f2) (w 0x37c06d802d00e6 0x1dd403780d513be 0x3403d8227025e 0x14141f78578805b)) (q (w 0xb410487e5093a 0x1ec0378af901aa 0x4bc3ba80db13be 0x24a016c00d044e) (w 0xb452889cb0a0a 0x1bc03d8227025e 0x224282896a805b 0xaf411c824c80df))) (q (q (w 0x1bc52884950786 0xb4442855d06c2 0x89c09780df01aa 0x10a2016c00d00f6) (w 0xbac30586bd0f7e 0x4843b889a112de 0x213457c81f91626 0x15744d583cf06c2)) (q (w 0x5ec35980d5110a 0x1dd406d80df13be 0x3403d8227025e 0x12d4248814280e7) (w 0x110422a845d00e6 0x36c016850d0886 0x1012016c00d00f6 0x1b0c35e80738ae6))))) (q (q (q (q (w 0x218a03fc17b0cee 0x101c11c80a906ba 0x12fc4f6813d0006 0x6cc0e7862113ce) (w 0x281442f802b03a2 0x18743d3807f033a 0x277c06f80db005a 0x4bc00680d50eea)) (q (w 0x1872006c22700f6 0x2ac1df881500de 0x1b4c09087d101be 0xc2015c6c1024e) (w 0xe240598281003a 0x89c299866e805b 0x3d414e4031801a 0x1afc35d89a11632))) (q (q (w 0x14d41e783eb083e 0x14cc42f88130ebe 0x277c0bd819d140a 0x187405a8031131e) (w 0x1ad43dd800d102a 0x1b04093802b01c2 0x2682015c7bf0242 0x3c2018c04d05ce)) (q (w 0x7740ef80f506da 0x16ac347877d03d6 0x67c0bd803102ca 0x2182037ca3901be) (w 0x3c435f883104be 0x37c0ee81df01ea 0x14c400681be80ff 0x1d6c4d086bf04ca)))) (q (q (q (w 0x1fc2dd83a902ca 0x37c0d1868f03d6 0x2a1c3c081fc8123 0x6cc03f86b50b6e) (w 0x67c51c806f0122 0x20dc35d80d902f6 0x68c06f868f03d6 0x12fc2b1406f940a)) (q (w 0x1efc015806f07fa 0x1eec0ce819907a2 0x1fe0708af880df 0x100a037c06f050d) (w 0x2b9a048c247097e 0x24e0e581bb0e46 0x2b6c4d087a30d7d 0xa1c29881f3023a))) (q (q (w 0x1efc06f80e10126 0x57412181e50396 0x1eec03781a30056 0x1d6c38686be80df) (w 0x171c3b383a9140e 0x3b435d81f7150e 0x84c0d186c10d6a 0xa1c11a8233140a)) (q (w 0x2340e687b90056 0x1bc11381b90112 0x37401840938f76 0x14ec228868f049e) (w 0x1c340ee86bf03d6 0x1ada054ca0702c2 0x334175830f00a2 0x2a437b80f50d7e)))))) (q (q (q (q (q (w 0x17143bd87430efa 0x3b435d81f70b8e 0x84c0d186c10d6a 0xac1438233140a) (w 0x22404681cd0f72 0x1eec03782270372 0xb92028c7bf0126 0xca4334406f861e)) (q (w 0x5ec35f89550eb6 0x3c435c85530eda 0x964455825d04fe 0xac43f80bd049e) (w 0x1e1c1fc83eb00a2 0x1adc3dd83fd01be 0x15aa049c7bb0f7a 0x9f430b8031051e))) (q (q (w 0x29442af883106be 0x5ec11f849f097e 0x1fdc56d84e70522 0x57406f830f01c2) (w 0x24c35b87bb00a2 0x1fdc29a8a5e8153 0x14dc23b80ec8157 0x27442af88e70462)) (q (w 0x2ac1d8835f06ae 0x1adc06f87f70512 0x1eec02880930152 0x39c199892e8127) (w 0x24c3df40a981d6 0x96c3b584ec8127 0xad452840ab88ea 0x2f6299800c8163)))) (q (q (q (w 0x122a06ec4f11355 0x186c24440ff8632 0x43607a843902d2 0x46612180df03e5) (w 0x4be49488791252 0x3c40f285310c5d 0xd1c06f808303b2 0x14cc35c89d10652)) (q (w 0x148c399883707f2 0x4bc260805101da 0x1eec04982c90f7e 0x4be08c87be8107) (w 0x1b0209ecac70f75 0x24c3dd8a8706c6 0x1a540f5840a8287 0x127c0a186eb0dd2))) (q (q (w 0x52e52886b48287 0x154c3a980df0286 0x4f41e783eb0802 0x1eec260805102ba) (w 0x20c362812f0f7e 0x1b0418686ba825f 0x26840b285a9070e 0x127c04982c90056)) (q (w 0x4f6097819f02f6 0x10d441885270cf9 0x25fa0a1c3eb106e 0x1b2c33c8293009e) (w 0x3b40a1813d0da2 0x5ec0cf85cf14a2 0x127c26084bf025e 0x1eec028802b02ba))))) (q (q (q (q (w 0x20c3df80930592 0x57415a814a825f 0x4f604187bb00a2 0x17d435d8a871631) (w 0x5ec4d081650b52 0xfac29689ef0486 0x24f42ae80d9079e 0x24c164802b0ac2)) (q (w 0x4f43dd87bf01c2 0x1eec2ef8083025e 0x4be20d88508107 0xc6c3ca801d005d) (w 0x1afc23b870d023e 0x3c200ec0ef01ea 0x1df436281e10a66 0x5a437b85ab035a))) (q (q (w 0x1ad434781eb003a 0x84c0ce802b0d82 0x8f407080df044e 0x1efc3dd8083025e) (w 0x210c1ff401d8126 0xbac2af80ff06b6 0x1d4c4df849f097e 0xb2423b88470e1a)) (q (w 0x1b12017c19d0d82 0x43412486bb0146 0x1ad424f8827061a 0x57452884710122) (w 0x1b0407382c900a2 0x3d40b485a9070e 0x1eec049802f0d7e 0x1efc041819d003a)))) (q (q (q (w 0x1efc049812f0056 0x72c121401d850e 0x7433282868057 0x22ac034402f8462) (w 0x155c47088d908ea 0xfac200878707a2 0x279c0cf8929127a 0x3ac0ae84b51142)) (q (w 0x1eec0178231003a 0x1eec017815d00fe 0x1460cf8aae805f 0x108a034c5350019) (w 0xa1c07681990466 0xbe3dd802f003a 0xbc3dd8b03050d 0x89c1aa407f803a))) (q (q (w 0x67418a8423029a 0xbc3dd807f050e 0x763df801d02ba 0x288a017c5710d55) (w 0x1fe00e86b31516 0x64c081831d1049 0x1aa2041c01d0d66 0xc3c421806110ea)) (q (w 0x25941258435098a 0x2804296864d0f5a 0x36407080bd022a 0x75408c810f110a) (w 0x1acc12187bf0af2 0x191c1434091803a 0x7435982430232 0x90c56280910f7e))))))))) (q (q (q (q (q (q (q (q (w 0x32c33886328123 0x26bc23e80830082 0x1ec29a81c30d12 0x72c00e86b3023a) (w 0x2b422c807e80f7 0x13ac08e80ed00f6 0x364070842309da 0x10bc12180df0fbe)) (q (w 0xfac00e86b30862 0x1ee14387bf0122 0x1acc03d8193050d 0x4443e8407b803a) (w 0x199c143407f87fa 0x8cc07687bf07f2 0x1fe03d807f0462 0x3b43e88a0b1381))) (q (q (w 0x1acc03d82310466 0x14043624083803a 0x2e44c384950123 0x1fac109828d0ca6) (w 0x1f4425a807b044e 0x141c1f940938a2a 0x24c185832312e2 0x1c43e884b51036)) (q (w 0x110452783228127 0x8dc25a8ad711a2 0x1ae4049802e8147 0x2c0c03880a30a66) (w 0x20c3e88ad7046e 0x8cc03f80ed046a 0x1f0a017c07b0462 0x282c22080a510ea)))) (q (q (q (w 0x20cc0a6805112ca 0x206c25a89c11606 0x3b41138235062a 0x1ec118823300fe) (w 0xa1c00e86b3005e 0x1ea017c07b047e 0x21d40ba4051847e 0xa1a03fc01d0d66)) (q (w 0x50403f811315b6 0x1ec1138233000e 0x7435980e1005e 0x2a14004407f80a2) (w 0x1acc33581730362 0x1ec1138233003a 0xe4c2f24083805e 0x1a3c35d86b700da))) (q (q (w 0xbac21880490d82 0xbc31c84ed137e 0x14435c828701be 0x7435985310652) (w 0x17242f880f680db 0x10c40248abf03f6 0x44c09084ed137e 0x3c4041828700da)) (q (w 0x89c11a82130d72 0xca4298802f00f6 0x14400e86b301be 0x1ea024c53300fe) (w 0x126024806d8bbe 0x3bc55f81a30f69 0x1554511851f0a26 0x13b427480f10862))))) (q (q (q (q (w 0xa1c089853315b6 0x84c298843f0092 0xbc03d8227046a 0x74359806d01be) (w 0x26c1c4404980a2 0x2afc3da826d0a6e 0x147c0778a8501f6 0xc6c21984311446)) (q (w 0x44c56d84ed09d2 0x8cc109801d0d66 0xbc03d8227046a 0x1b140d6805100da) (w 0x1eca03fc2870092 0x1a3c19d8abf03d6 0x288c07780fb0a6e 0xa1c08984e9137e))) (q (q (w 0x12436281ad00fe 0x74359806d01be 0x1ec11382350426 0x1ad43df8051005e) (w 0x21ba00ec07b044e 0xafc30b402f80ae 0x743dd40498992 0x16fc028c4a3003b)) (q (w 0x18242a4856680db 0xa4c26f83a3090e 0x9e4196407b803a 0x15fc2d182530b42) (w 0x1854149848d0256 0x1b1203fc01d06de 0x145c2b340839226 0x165a049c01d065e)))) (q (q (q (w 0x28e00e83d90956 0x13e161804f14fd 0xe743b1863d02c5 0xe740ad40a5803a) (w 0x36c35e868f04e2 0x2f64d0819f01c2 0x1b1207bc1b50d89 0x148c36240ff8a4a)) (q (w 0x43628986c48207 0x110a087c7690d89 0x142c362411589e2 0x47e27881bc8233) (w 0x14fa095c01d053d 0x742a0412f803a 0x50619e86c4827b 0x1b120a1c4f10691))) (q (q (w 0x143c362414b868a 0x58600e84da82af 0x15320b1c01d09ad 0x74214416f803a) (w 0x65e00e854e82eb 0x13720cec1b70d89 0xd0436241a1803a 0x6d627884408363)) (q (w 0x11ea0dbc01d08dd 0x13c40eb41b9803a 0x6f600e81da8377 0xdba0dfc01d0905) (w 0x7426141c3803a 0x73600e84ca8397 0x13e20e8c01d09bd 0x13c446441d5803a)))))) (q (q (q (q (q (w 0x76648686c483af 0x23120edc4f11195 0x13c449141df89e2 0x7e6278834a83ef) (w 0x15920fec01d0bcd 0xecc362422d803a 0x8de00e8566845f 0x247a11ec4f114b5)) (q (w 0x74242423f89e2 0x91e00e85ae8483 0xada124c01d0bad 0x74157424b803a) (w 0x97e00e840e84bb 0x1f92132c01d0bf5 0x742e1426b89e2 0x72600e81c884db))) (q (q (w 0x2772137c4f10b69 0x1444362427989e2 0x9f627882b484f7 0x2452140c01d07ed) (w 0x742a2428389e2 0xa2600e8934850f 0xfca146c4f11079 0xc44362429189e2)) (q (w 0x33e00e80ce8527 0x230a14ec3050d89 0x13c4341429f89e2 0xad600e83ec855f) (w 0x19ba15bc4f111a5 0x7433942d189e2 0xc16278896a85ab 0x1232185c01d0e51)))) (q (q (q (w 0x742c7430d803a 0xc66278878a8623 0x20ea18dc4f10e5d 0x13c4262431f803a) (w 0xc9e00e87d88647 0x2172196c01d09b1 0x7412b4333803a 0xcf628186c484af)) (q (w 0x1b521a0c4f11045 0x741d0434589e2 0x5360a686c4868f 0x1c421a4c7330d89) (w 0x74328434b803a 0xd5e00e888286ab 0x1ffa1adc01d0ec5 0xedc362435d803a))) (q (q (w 0xd8e1fd86c486bf 0x154205bc01d016d 0xd943624367803a 0xdbe278872a86cb) (w 0x11ca1bcc01d0a95 0x74084437b89e2 0x4262788416803b 0x2c21cec9290d89)) (q (w 0x6f430040b189e2 0xebe58286f88743 0x8be117833f0419 0x7ea1d8c5f50395) (w 0x2e41ed82190482 0x74421c8aa68173 0x1b043e389f283f7 0x11a450d42418d7e))))) (q (q (q (q (w 0xede1e783168767 0xdc21aac1ad06a9 0x5ba1dfc38903f2 0x6a21e0c213093e) (w 0x1e3c0e141a987c6 0xf661b880f087a3 0xb8a1f6c3d306d5 0x1c1422d84c9057e)) (q (w 0x1640bb8313151a 0x1e6c26089e082ef 0x554504852e857f 0x9f426082bf0ac2) (w 0xfbe05a826c857f 0x100a1f9c3710d71 0x24bc0f980df0472 0x130407380eb0ac2))) (q (q (w 0x2a415f82330332 0x39c09686308153 0x1f541e7835c81d7 0x108a0ccc1d106d6) (w 0x7ac22941f38326 0x8e63f481c28467 0x95a15fc9fd0f29 0x12840fd4257865e)) (q (w 0x68623381a086bb 0x1b0c0e383030d79 0x1a821fbc6c10cee 0x29bc12443f981aa) (w 0x13402d88fb0d66 0xcec18482e687f7 0x201c303873487fb 0x1bd40c283308803)))) (q (q (q (w 0x1bcc34086f10d9a 0x616028836b0b62 0xbba181c3030801 0x13c4b742ef911e) (w 0x15ea027c24700a2 0x5140fd4401813e 0x112450486be828b 0x10042108413050e)) (q (w 0x16fc34780f103d6 0x3c60e685f100a2 0x2b5a201c31f0d79 0x1cf41e788a1136a) (w 0x2bc09586c705d6 0x12da095c38f058a 0x101635c86bd0e7a 0x3c635c821d01e1))) (q (q (w 0x13ea203c7970d8d 0x10dc11d81a30472 0x1d8411183630412 0x57436385ad0d82) (w 0x1cc35a82210d86 0x1b0c39e80ed0cee 0x64c0c58191030e 0x1ce35e86b502f6)) (q (w 0x102e22687e309fd 0x216415080a71559 0xf2c4a780c8814f 0x10362e0811e8193) (w 0x1edc3ab893b01d9 0x19543474135826a 0x39e0738864881f 0x175418b87650e15))))))) (q (q (q (q (q (q (w 0x104e0de8601015e 0x11b42268273025d 0x10561b8800c825f 0x1fb21b9c3731141) (w 0x22d40dd41398272 0x10661c780ae882f 0x222220dc391015d 0x63c276437386e6)) (q (w 0xf3c1d0831e883f 0x108621c87028743 0x12e2200c0f50801 0x89c0584425936e) (w 0xc6e113831a8163 0x1902213c4cd0d09 0xbac2d6425b84b6 0x10be15188ec8853))) (q (q (w 0xa8c32780411291 0xa8c476805b0006 0x23c476443180b6 0x10c42bb894708c6) (w 0x16e151800300b6 0x96a047c2eb06d5 0x96e02d88210f06 0x1c30b83fb0d7d)) (q (w 0x10bc2cf825b0546 0x29bc12486be87f7 0x10bc026825b00a6 0x96e2cf805b0d66) (w 0x2204218c119069d 0x50c1fd827f04b6 0xfa41f387831042 0xf34003859f07d6)))) (q (q (q (w 0x20843c188290546 0x6120a1c2a30b3e 0x2c4c17082eb03be 0xcec01e8053000e) (w 0xf3c29a81b5069e 0x50c15181b10796 0xe0c02d86b3085e 0x14e0298a6e807b)) (q (w 0xf6151803d0799 0x14c1838a6b1625 0x1442d882d502f6 0x13402d86b30006) (w 0xf2c1ac803d085e 0xd1450482a3079a 0x14e151803d000e 0x14e029803d0019))) (q (q (w 0x1af4363838f0349 0xf435c814300a6 0x10c415183cb079e 0x1c01e83cd068a) (w 0x7b4152403d8546 0xf401d80410546 0x1af420386a080a7 0xc1c19d881d0287)) (q (w 0x1c4c172857705d6 0x304151800300de 0xce20c2c03d0076 0x1c942f58255001e) (w 0x17c40c186b90b02 0xdc40e281ab0292 0x2dc0e680cf048e 0x49c07a835503aa))))) (q (q (q (q (w 0x1b0435f86b50d86 0xcc0298185076a 0x31c05a805b0d66 0x14ac35e400f807a) (w 0xca440e887b0d8e 0x127c41c823909fe 0x1b041a78499086e 0x16c3598355035a)) (q (w 0xbac3898041016a 0x1a8401d82a305ca 0xf406386b50182 0x22007c00f1412) (w 0x1c2a019c00f1556 0x13dc1bb403b808e 0x27c1ad81b7039a 0xfac450403d83d6))) (q (q (w 0x4f439081c28083 0x16e1e7808e80a7 0x732047c01d03f5 0xa1a04fc25105ae) (w 0x111c27d40b788ce 0x5261e985688183 0x17fc2338acd0d85 0xf6c03c4183850e)) (q (w 0x1e435741858b32 0xf8c2b440798d62 0x6ae1b386c2834b 0x1aca0d8cabf04d9) (w 0x92435941c580b2 0x65435941d5809a 0x10c1e282ac832b 0x85e10b86b283db)))) (q (q (q (w 0x8e62ce83ad050d 0x18e4089821f0cd5 0x87e0f582388227 0x4600880130459) (w 0x1aca11cc7170d65 0x1d5c359412d825a 0x96e3db86b284ab 0x1aca136c467064d)) (q (w 0x174c27e4135826a 0x1dec28c83dd05e2 0x74418b859d0f1e 0x61c07342a38386) (w 0x61e4e786b281cf 0x1672075c18901d5 0xcbc03d418985fe 0x1f1c35d86c70d82))) (q (q (w 0xe3c0e4407b8d72 0xa9613881428393 0x5d216ac38f0f55 0x32216bc2ed07be) (w 0xfac55e83cb1646 0x1eaa176c00f0542 0xe6c25842f1863e 0x92a193c62d072a)) (q (w 0xfb42ea83950736 0x92e0de865907a6 0x210a059c3ab0165 0xcbe14883eb105a) (w 0x20ba0a6c3150299 0xc5625a877104fe 0x225219cc7871579 0xc7c20c83cf05d6)))))) (q (q (q (q (q (w 0x15602a86b2868b 0xc3c4cd85d900dd 0x7260e483f2869f 0x6f4023832706d5) (w 0x4ec0a78422864f 0x56209dc1510fda 0x2522057c0af0e12 0x6220a7c2e91296)) (q (w 0x16416341518736 0x21bc42c41598626 0x626150849505da 0x9fc02f819315b5) (w 0x20d444a882101c2 0xc3c007886713f6 0x9fe3d886b280bf 0xbac55583cf06d5))) (q (q (w 0xbb63d2883511f6 0x10dc2e5845d0d7d 0x70c30a86b305f2 0xd1435c42f9849e) (w 0x12740da85350627 0x7343bc830b0242 0xc4a1a2c2a10d6a 0xc4e0e6877906e2)) (q (w 0x6a40948b0d0d41 0x1ae2094c6c70476 0x33c1b88067096e 0x49c33b86bf0662) (w 0x44c44043558d6a 0xbac39e88410326 0x28241b886b9096e 0xe3454f43598d66)))) (q (q (q (w 0x1ae42c1836b0b3a 0xdc40be818100ce 0x16c435f8331019e 0x163435a8127042a) (w 0x1de4178417d80a2 0x44c2764181839a 0x1ae2089c2eb0326 0x742e542158722)) (q (w 0x1afc120843901ea 0x72c1c381c30c2a 0x44c25b401d824e 0xdc450486b9080a) (w 0x33a089c6b30d7a 0x19e093833100ce 0xb0c1b487350e01 0x10ac385412781ea))) (q (q (w 0x1b1a120c68b0dca 0x1aec33b86c30e6a 0x6f432481288587 0x12da178c6b50253) (w 0x2bc01d433184e2 0xee18f8623071e 0x176c28d84a50b05 0xac427d83510c6e)) (q (w 0x21ac2348151120e 0x1b0c0d687c7008e 0x1de435a86b70d7e 0x18540de862d039a) (w 0x72c1c381c30fd2 0x2be25b83f2808f 0x944307843d0619 0xc7c1518a9b0596))))) (q (q (q (q (w 0x1de420884b7071e 0x28142384251839a 0xd12151c235073a 0xac615083cb016a) (w 0x19dc176805905f1 0xf3c3cd872d1476 0x1af40e687790562 0x1a3c29a821480b3)) (q (w 0xfd42c98317036a 0x7341588779079e 0x16436382a10d86 0x1a3a02cc6c30d7a) (w 0x85606a8235014a 0x1cf418b80db0dbd 0x854350879d07aa 0xe41958298846b))) (q (q (w 0x270c185825d05fe 0x1a84543879d0e62 0xb0a01cc1cd0bf2 0x1de401c80d7046a) (w 0x1ad424082c9039a 0x16435d86c30d7a 0x16629a871a8073 0x8d629a81b90d71)) (q (w 0x1afc3e38469002d 0xd441f086b90a6a 0x1a84396842b0832 0x36c06a86770e7a) (w 0x18540e687790592 0x54636181510386 0x17fc12ec36d0d71 0x1a3c36f81eb0372)))) (q (q (q (w 0x1ad40d686c302a2 0xa2201cc0390d7a 0xa26250815187c6 0x1b0c198832704b9) (w 0x151c24082710d6e 0x97601c86bd05e2 0x11c29a83310d71 0xe435e825d0d82)) (q (w 0x1a843ce86ba8073 0x36c06a873d0626 0x60e0f58182808f 0x1b7c34786bf0b0e) (w 0x11e01c80471412 0xe40238271015d 0x16743cb8b04808f 0x11e02386bc815f))) (q (q (w 0x1b0c01c85470391 0xa2452c41c98d7e 0x19640e486c707ee 0x1b0c35f81bd08d2) (w 0x282402386c10d6a 0x106c1f940398072 0xe601c86bc808f 0x36c17586df0b39)) (q (w 0x1ff40f941c99526 0x6d424b813b0242 0x206a0f9c4b5035a 0x4ac1e7813b0122) (w 0xdc435086b90806 0x1de42c681f30546 0x1ad40e680510392 0x2282048c039096a)))))))) (q (q (q (q (q (q (q (w 0x1ae4076838f076e 0x2a404885351606 0x23940a840918072 0x67c06b86a10286) (w 0x4ae0de86590d8e 0x4ee34786df0465 0x1a820e4c0910d8e 0x6a60e480d50352)) (q (w 0xf3c17588950d6d 0x18d4207815b06f2 0x19dc0e687790dbe 0xe435a80910256) (w 0x1acc091875a8393 0xd4c0bd8193095e 0xbf424f819709d6 0x8642b682eb04ee))) (q (q (w 0x1a840a1815107c6 0x133435f81c901aa 0x1442d886c70902 0x4ac33b81bd0cb2) (w 0x48e01c86b50122 0x1b1c09181a91411 0x2632048c6b50122 0x25440778a1b0a72)) (q (w 0x6b435984fb0326 0x1afc35a801d0f8e 0x1fa430a80510b7e 0x7605485470386) (w 0x1442d883550225 0xe404886c1003a 0x1a3c36f81828227 0x44e35f811301b6)))) (q (q (q (w 0x2e403383590d75 0x35433b86a10286 0x17e435a86c101b6 0x1442c685b1039a) (w 0x1b1c04881bd0cb2 0x1b1c0be835880cf 0x4a403386350cee 0x1afc08986c10d6a)) (q (w 0x127c0a840678122 0x67c06b87050d42 0x196408986c700ce 0x19e01c86b5037a) (w 0x13fc1948a710619 0xdc2089c1c30fd2 0xbdc25b86b9003a 0x24436080db0cee))) (q (q (w 0x48e01c80670d6e 0xbac33b8467115d 0x7ac0ad8379050e 0xe4091868f0dbe) (w 0x50a091c0670d6e 0x36c06a867705ee 0x15b41c883f28257 0xbdc33b80d70d42)) (q (w 0x4ac3478129008e 0x7343bc81230d8e 0x11e03386b50d6e 0x19d44ff83790d49) (w 0x2c141f1826480cf 0x2aa033c33300ce 0x8c41a48279022a 0x56c17580cd01da))))) (q (q (q (q (w 0xf3c1ea86bb05aa 0x12dc3d540ab8302 0x33635b867705ee 0x36c34786df043d) (w 0x2ac0668123833e 0xe405480470122 0x1a4a055c2150d42 0x15244f9405980b2)) (q (w 0x4ec21e835b06b2 0xc0406a859b0d1e 0xf8c1ee815b0d42 0x60416a86770fc2) (w 0x1b1c22286c10246 0x11c0e583870156 0x11e01c86b50122 0x48c36f83790ced))) (q (q (w 0x2ac02386b70256 0x30409e40398072 0x11e0d68517131a 0x1af2048c1ad0469) (w 0x2b741dc40398072 0x2ae35086bb0362 0x10d406482cf0d6d 0x2ac1f58189026e)) (q (w 0x3d422584f30d66 0xd5c4c6840b0a2a 0x1fa41c586b90136 0x17a42fc85bf0c2a) (w 0x17fc0dc81b70c92 0x6f40e680510386 0x11a435a81b5035a 0x2ae0f586c30d7e)))) (q (q (q (w 0xdc435c8393050d 0x7ac35f80c188d2 0x37c06c868f0156 0x26c20540ab8d86) (w 0x16fc3e381ad14f6 0x70c3f4861500a2 0xe2c10e86b906e2 0x37c34781eb0bfe)) (q (w 0x1b0c35f84690156 0xe4c01e409b8d6a 0x26e04d8038807b 0x6f43248b310355) (w 0x1a3c0f580c08157 0x1b0c05586bf01be 0xdc406f80f08157 0x37c1a540c18d76))) (q (q (w 0xe2066c3710193 0x25a204dc09b0156 0x1ad435f87c70476 0x11a451781c68157) (w 0x1b0c35f86c10d6e 0x48e0c886b281e3 0xb9c0bd819303a9 0x1afc187831515ae)) (q (w 0x5341f787b88253 0x158407689650426 0x2a41f580411036 0x177c1ce4041896a) (w 0xdcc0da814d01da 0x2a435a81290082 0x1dfc0564041896a 0x78407780f50d66)))))) (q (q (q (q (q (w 0x7434783d903d6 0x1b0435f80df061e 0x2a602080510b7e 0xd2c1b8801d0d81) (w 0x1afc05486b701be 0x7601c809b0082 0x36435084090181 0x26c01c805f0d76)) (q (w 0x10600e86c70d6a 0xd2c0f5804706e1 0x19243f480df0d1e 0x1440de81c30b7e) (w 0x1afc36380410d6e 0x10600e80390d6a 0x1ae4440821d016d 0x2e435d83711082))) (q (q (w 0x36434786a103d6 0x17e435a830f01be 0x163436086c7039a 0x2ac0de865900a2) (w 0x1ada023c1c30fd2 0x1fa40558047019a 0xe402086bf0386 0x282200ec01d0136)) (q (w 0x37c34786b50122 0x1aca00ec01d0072 0x3f4359403980ba 0x11e07c86b28083) (w 0x1aca02ec15d0e39 0x63c359405f82e6 0x26e0ae813e8123 0x1aca054c1330d65)))) (q (q (q (w 0x5c435940ab8316 0x18e0ae8062815b 0x1aca05bc16d0d65 0x63435940b981f6) (w 0x3e60b586b2819b 0x1c6207dc70f0d65 0x246c35940fd82ba 0x4ae27286b28253)) (q (w 0x1aca099c9490d65 0x7dc359413f8c8a 0x5463cf86b2829b 0x1aca0b5c9610d65) (w 0x2764359416d9352 0x5ce4da86b282e3 0x1aca0bec8910d65 0x1d64359418192b6))) (q (q (w 0x62610386b28307 0x1aca0c5c31d0d65 0x2a5c359418d9416 0x64653a86b2831f) (w 0x1aca0c9cab70d65 0x4dc359419795ca 0x6a614986b2826f 0x202a0d5c29d0d65)) (q (w 0x18e435941ad82ba 0x6e631f86b28363 0x1aca0e4c9430d65 0x109435941cb8a12) (w 0x7ce3ae86b283ab 0x1aca0fbc64b0d65 0x186435942078e92 0x86653186b2842b))))) (q (q (q (q (w 0x1aca10fc5b30d65 0x1f2c35942318636 0x8d639b86b28467 0x1aca12ec81f0d65) (w 0x1ebc35942658c76 0x5e60bc86b284e3 0x1aca13bc9410d65 0x94359428785ba)) (q (w 0xa261b286b2804b 0x1aca050c0a10d65 0x2b8435942238446 0x7e00f86b28527) (w 0x2c214cc37b0d65 0xcdc35940b182ba 0xa7616386b282bb 0x1aca151c33f0d65))) (q (q (w 0x5dc35940eb81d6 0x8be11786b282ef 0x1aca039c0730d65 0x107c35942b18cc2) (w 0xb2e53986b2858f 0x1aca073c0e70d65 0x53c359415982b2 0x29c1fa8032829f)) (q (w 0x6540ac40338542 0x56621086fc814f 0x72167c4a90e7d 0x5ec0c841f583ea) (w 0x1b6c36c87270c3a 0xa84035849f0446 0xb5600e8b2f093a 0x244b185591651)))) (q (q (q (w 0xac4026809f0d72 0x1274147813700d6 0x27e00e8b2f036a 0x77c1e1840d1029) (w 0x1274111809f000a 0x740da82d5165e 0xbd41688198813f 0x27c37e86f1044e)) (q (w 0x88c0de862d05aa 0x27e00e8b2f036a 0x205404483c30819 0x720ccc01d0c3a) (w 0xa9c13d42b1882a 0x64402382890396 0xd8c07680ab00be 0xac400e8b2f0472))) (q (q (w 0xe4004409f813e 0xa840a781d904f7 0x6d400e8b2f0142 0x53e00e82a1030e) (w 0x277a0c3c1990939 0x89c096810900e6 0x272a0ccc01d03ea 0x20544b181d9860a)) (q (w 0x7411381990682 0xc8c1e181ba8333 0x99c01c826505d2 0x272c11f80090a4e) (w 0x2a40968203018a 0x27c0cc41bb803a 0xf3c1478a6684cb 0x1c0425085690916))))))) (q (q (q (q (w 0x68c14181130872 0x7441d180c305a6 0x44e00e81c30fd2 0x93c17486c904f5) (w 0x10e41868871051e 0x2a409081d10e86 0x12840d2427b803a 0x1b1a0d2c27b0e02)) (q (w 0x18040d286b9058a 0x4bc1be41a5837a 0x241c0d384a70952 0xa0c0fd823d0c1a) (w 0x69437e870b02b2 0x1b0435e811300f2 0x1d0c0de86490c02 0x4840e187e903a2))) (q (q (w 0x9ee1ae86c6834b 0xa9e38083e50db1 0x44c03c86c304f6 0x69409086c10d7a) (w 0x5160a286f08227 0x17c0e2817b084d 0x6961d980ef0e9a 0x1c7c109893f00f1)) (q (w 0x1c0425085170566 0x18b4361801d034a 0x7443a181bd0cb2 0xb5653b801c85a7) (w 0x6f431684690fb5 0xe5416742a7854e 0x241c0d3871f059f 0x8f416b84110c1a)))) (q (q (q (w 0x1bf438581590506 0x196430082a70db6 0x1fa40e88743037a 0xb5403c82a78386) (w 0x44c36086bd05a6 0x20aa089c09f04ca 0x24ec108814d06de 0x5143794265803a)) (q (w 0x6ce0d9801c828b 0x7207bc0f70039 0x8ac00e42218442 0x8a6114801c8457) (w 0x72098c1310039 0x43c00e42d3965e 0x31e063801c821f 0x72062c0c50039))) (w 0x81400e40c38186 0x2fe05f801c840b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15101305032),(6,16980295867),(7,14698537099),(8,517972787932028935),(11,7261360160768925175141195976376392),(14,186),(15,1058448726903808046),(18,1085496718316118062),(19,70730204160208885702017159),(21,103366241181872),(22,4381532852081048213366829793575056),(23,4888647568789136306613495990444237),(24,936857583808274447),(25,9298240006267967594703),(28,113809051148334),(29,106394770366084288149725271),(30,7718232089),(32,127004801294382),(34,8634058125027579355278),(35,92919940833326),(36,623994626325274096917018099884),(37,130302598029450),(39,8486430094597690875946),(40,432),(41,7785480248),(42,79724190687278),(43,72846414689911934054695119),(44,123155503693913),(45,14832771169),(46,770194710715220015),(47,96768433111086),(49,927820147581829167),(51,871585958248612607484216082529),(52,16980435131),(53,1062978719843835950),(54,311),(55,1085491219147604110),(57,123157181055022),(58,6493907013966452818001),(59,8043627195683057139855),(60,1135039057962623004),(61,76170960693850508305948751),(63,1193230080741448620356065272052773300587347978),(64,70730241089747271422206090),(65,842266599142613106),(66,8670983143871089336523),(67,103366643605651),(69,8892389113150259781839),(71,307043890308155370335036063782),(72,132503030800430),(73,563013181917323351),(74,9335065932723656450247),(75,71032730812568866141847708),(77,1053936882281431087),(78,8302021240799134081227),(79,8855495627751888216110),(80,1035941726299185198),(81,563013732679770189),(82,139100838174745),(83,132505043869742),(84,102815813951534),(85,11879653422),(86,94019452526638),(87,1134990675491291165),(88,76473450475213952392257583),(89,68009604453651418717520008),(91,97318255845422),(92,127004935774254),(94,113261576314895),(95,10537361547),(96,15101280370),(97,14698127515),(98,14698111123),(99,14698111115),(100,123709420265551),(101,119857237680263),(102,97318121644078),(103,56628003291150),(105,9298167940976408625341),(110,1139540460714754163),(114,222104838832168),(115,129208052719662),(117,1085493966584258606),(120,1135039063198056654),(123,12148170866),(124,97318256042030),(125,93469830922286),(126,1053958323831988271),(127,134704470073458),(128,139104060407989),(129,139104664068210),(131,63145794036037720617211347521329856569),(132,76473413581726355199197299),(133,9298240006267967348906),(134,1099002567986659442),(135,98415552807026),(136,132505983885488),(137,8855473106454880084014),(138,15705333875),(139,131957099831405),(140,15235440754),(143,98968060182643),(145,11879456814),(147,7140032174809223148611317249990695),(148,1049465718582886446),(149,8892380109248801128494),(150,102815948431406),(151,13873563895874768879689),(152,15772000427),(153,1035921382314131502),(154,1058448727105191982),(155,1058470171943985198),(156,9335137998015013806219),(157,83571273261153),(158,206715971502136),(159,932341891030196270),(160,120410819158130),(161,138553498763344),(162,623994323983120713863026966570),(164,563013182588461147),(165,120410684416114),(166,842257802042695726),(167,1058472370967797806),(168,12081045550),(171,14161436786),(172,8855491124144945102947),(173,15033106512),(174,8892398124748231753774),(176,1657386792527724592),(177,1657386792527921232),(181,1040428282355720238),(182,846779546095403054),(183,1711436585663037500),(184,623994626140594960057052217390),(185,132503232192558),(186,193520556802128),(187,623994626214472008344437661742),(188,932338592495321134),(190,792727003308638254),(192,71032730812578761746235438),(193,1058448727910498350),(194,5755947164180304060476),(195,9335110971468977356915),(196,6899879505373678395438),(197,96767157788718),(198,128104447197230),(199,792726452680319022),(200,8080516174183534911534),(201,132503299317806),(202,132503030603822),(203,932338592495231022),(204,9335133493865495814190),(206,102816350888050),(208,1657452763560935472),(210,4103824442754493905552916056695424954848256046),(212,6936818031165765992494),(213,6936818037214422122542),(214,8633918497493259206703),(216,1049465168827072558),(217,12148170899),(218,15436898419),(219,3758506006),(220,71032730812568866141732910),(221,42041703724424975888698806058399719470),(222,413),(223,7785349176),(225,420),(226,113809185431598),(227,1135039054674198608),(228,1058449279075696686),(229,1058448728715903022),(230,428),(232,424),(233,139102986379445),(234,8670987630975223283758),(235,8117553798412569755763),(236,626470204061502298493289644147),(237,8670983144970533838963),(239,842266599142604915),(246,1053958324973297819),(249,1085470876437258286),(250,59),(251,62266173729764506728448046),(252,121510196109427),(253,517973337956999210),(254,481935193277063182),(256,12685041819),(258,12013887643),(259,9335137998015013806126),(266,72846304045474638944608302),(267,72846414716917033103745070),(268,1058449279075876910),(270,10201276503),(271,76171219020335034714685486),(272,1548469),(273,9298240006267967332398),(276,12685058205),(277,16980091061),(278,517972787932479526),(279,6936818029516498550830),(280,76473413370052223970467886),(281,1085494515199189038),(282,1040445324785672238),(283,63779392733266),(284,12550774830),(285,16912392307),(286,1135039055345377392),(287,76473413581726354863652979),(288,871585958838989514521514573921),(290,8855473062466562695215),(291,26391433527334),(292,56628070440974),(293,4612208497563928371291),(296,309519468155244216077821534250),(298,842268248410013742),(299,522480784801194034),(301,1058448728111824942),(302,8080525187430506258478),(303,106394770212927811797917783),(305,8560329705973458714759),(306,70730241049195083566309422),(309,846779546363838579),(310,13577884630263567867952),(311,9298240003511738368056),(312,932341891231440942),(315,792726452881645614),(316,76473450407667105478910067),(317,9297676989236350083114),(318,139104395567219),(319,132503769120814),(320,106394770266998495654314081),(321,916151800253308249208303517746),(323,8892371099300633321518),(324,71031291678273249297186862),(326,1067473522573025395),(328,1139543211574403187),(329,932341891030114350),(330,8892389116998886039767),(332,1139513521672708142),(334,8892267506061762740270),(335,103915862507635),(337,842267148361449518),(338,9298240000219310948449),(339,5111761502069724806901124356120605),(340,995415378242396298),(343,1139543211977056371),(344,2072690),(345,563013182924087356),(346,517964540790104090),(347,579422134970316159343226077299),(349,113813212414094),(351,72544183293550672729145510),(352,1085495068377850032),(353,12987642866953647947873),(354,1585335794821423133),(355,1085495067505139758),(357,127005002899502),(359,2535571103727367759797117606330408),(360,846779546699382899),(361,15771983918),(375,1085496717980836020),(377,8892344074404871397580),(385,37783101309056312618123281),(387,132505379938511),(388,123709286916303),(390,58830449360938),(392,486447589735653418),(395,6510313560),(396,104580717454789895864901658),(401,8855504637148823773299),(402,8855450582408893153424),(406,13577938677313427013680),(407,626470506293123857329914757235),(409,9298086840444423774296),(412,9335065929974676054216),(414,68312389427989571186147442),(416,1139513521673158771),(419,1080977170467922012),(423,76171219020333937753448590),(429,7785349145),(430,4612203994514123972650),(431,102816485163122),(433,102816485294194),(435,13873086576987235819576),(436,1080990361922691111),(437,6510313552),(439,116010557792371),(440,1761394),(442,12618608887587232473170),(459,15436791923),(464,14831853655),(465,3481963),(466,72846488530935822803460304),(468,3481903),(471,1135030261601239129),(472,347),(473,13208386732862775025702),(477,1558296054712582170),(478,1558295504352788506),(479,8154433776309922652310),(480,1711498163213279348),(488,343),(498,563012082338488349),(502,68725987041360),(504,986399382491603098),(505,933974),(508,1253404),(510,68010157995617108115374222),(511,128657490829387),(512,1396172515172540441),(518,1139531664017473651),(519,193529080119388),(521,76171182054740908705538136),(523,76472675612894111827583091),(526,1711436585595797564),(529,1139543212648005808),(531,911200039874400410935493402672),(532,941321049181347888),(534,9298217479472999424154),(560,124807925784691),(568,1139543212715114672),(606,1747465378990456861),(654,1666400589322141749),(655,76473450488742895968469198),(683,132506252378321),(692,68727195140188),(694,68725987016733),(712,63779258556504),(713,1585351189863473249),(716,68727195009084),(717,3187043),(718,6510280784),(723,1085481323139809415),(728,3547439),(735,3547447),(741,1612345298024710191),(743,130307833077937),(749,224306009833544),(759,14020088509750865256508),(760,3514711),(764,3514715),(766,76171219020333936612573384),(777,1245241),(782,139100771664026),(783,96768432914478),(794,138553499271320),(809,119860794843279),(814,70730204196259672953536647),(815,8634058125027579117706),(831,9298140877039728304144),(845,1080987066072694873),(868,986406529451647123),(887,76171181775491893016797263),(906,102815746990234),(918,1585329197751697425),(924,14362583063),(925,129207784136843),(929,3481959),(930,138548733771792),(931,1139540460647653546),(934,93469629595694),(938,129207784259693),(946,76170370064718250629636177),(953,1139543212648317130),(954,12416549017),(956,3514721),(958,3449143),(959,16174686254),(961,1013431426891784399),(962,15101247511),(970,1053969871657287846),(971,68725986951197),(979,139100771729562),(988,1139534415481421978),(994,1612350795918393382),(995,128650578813027),(998,132505983983792),(999,1085497268004847784),(1001,132505715417264),(1003,1135030266030686301),(1006,1040445877024571527),(1011,990912328639144083),(1012,3449203),(1014,1139543212648317098),(1015,9298244509318241452204),(1017,968388282986643591),(1018,1843224),(1019,1085491220020134095),(1020,1035947767102824487),(1021,66196621656182437952249999),(1024,594278926635913260167079264398),(1030,7933032307878446350474),(1031,1918659564040838266886),(1032,32340684347767820887670790),(1033,1139522318705795242),(1034,139100771729578),(1036,76171182131347190535807123),(1040,123709890977992),(1043,8892344070006086434985),(1045,8634062630277010899082),(1048,123709622509772),(1049,1085497267669557417),(1056,8486488679886492393677),(1058,1135037413930541228),(1060,13356005721448725102666),(1061,9298244509318241820880),(1063,1187936),(1064,52781860118543),(1066,1058470170803527819),(1076,12616933425),(1079,130307229155533),(1081,986403780672577675),(1082,113259563843727),(1086,102816283861146),(1087,8634058125577939419334),(1099,37783101318056363772248104),(1107,14020088509202183315548),(1109,132506990485703),(1110,132506990485680),(1111,132506722107537),(1135,139104060407965),(1142,986402131404865678),(1155,196819494387753),(1168,936862535436583047),(1181,102816485294234),(1201,103366643761299),(1203,1049465171377447046),(1209,98416425255046),(1213,1135039063399309484),(1217,1058470171944542378),(1223,132503702012077),(1225,76171182131347188388020378),(1226,13651540937845836177511),(1228,1035951066040360999),(1230,129207784546474),(1231,79170139185167),(1232,113259361722383),(1235,1085496717980688557),(1238,986399381686542483),(1239,102816753819818),(1245,702645111263797276),(1246,981868288160776281),(1252,1135026963334570077),(1253,9335151511563211866284),(1259,130304208887976),(1263,139100771778736),(1266,1085491220020134100),(1272,990912328639144093),(1275,139100838273117),(1276,1253472),(1282,16174710961),(1283,1085491219280551951),(1284,1892466),(1286,8634058125027780444298),(1291,128657693171867),(1298,76171219020333934464827560),(1302,786448),(1304,1135033558256984169),(1311,109412029908202684592807978),(1312,1035945026109628550),(1314,981870491076845706),(1315,76171219020333936411238600),(1316,1085482423054205080),(1317,927826745054322822),(1318,12685107368),(1326,8043694750228364476572),(1332,1058466323049701515),(1335,131951059410991),(1340,15033934011),(1356,1711436585126035516),(1357,1824026575072108616),(1360,72846414743955678869184710),(1369,8486515704233438339277),(1373,9335137990317962666160),(1380,1693417239149862968),(1382,132506722099345),(1386,1842036576742637608),(1389,1085495068646301872),(1393,6789090952341407989849),(1398,9298244509318241558704),(1401,13208386729564038815791),(1403,15975961310911032246286),(1405,1058466322579603590),(1408,1135039612953878697),(1411,9298086840441269624910),(1416,8855328947281171587153),(1420,12766200854575686836250),(1428,990912328974688403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x72112c2250039 0x82400e40bb8176 0x836106801c8413 0x72107c20f0039) (w 0x84400e420b8416 0x4b6096801c8423 0x72054c0a90039 0x67400e4227844e)) (q (w 0x7fe0ff801c833b 0x72101c2030039 0x1f9c00e40fd81fa 0x20e041801c85ab) (w 0x7216bc9630039 0x21cc00e42dd9326 0x77e0ef801c85db 0x720a6c14d0039))) (q (q (w 0x277c00e42f18c3a 0x5b60b6801c85eb 0x720b8c1710039 0x60c00e41818302) (w 0x95612a801c8307 0x7217bc9f10039 0x62400e42f9935e 0xc06534801c8313)) (q (w 0x72043c0870039 0x293400e430594ba 0xc4e4d6801c8617 0x7218aca790039) (w 0x64400e431b902a 0xc764c7801c8323 0x720d4c1a90039 0x6b400e41ab8356)))) (q (q (q (w 0xc7e42a801c835b 0x72168c2d10039 0x6e400e426b84d6 0x7260e4801c8373) (w 0x720e5c1cb0039 0x1d1c00e41d583aa 0xcc638a801c864f 0x7219bc87d0039)) (q (w 0x81c00e406b80d6 0x86610c801c840f 0x7210fc21f0039 0x8c400e425b84b6) (w 0x8e611c801c8463 0x72191c3230039 0x97400e433f9652 0x25e04b801c84bb))) (q (q (w 0x721a2c9a70039 0x204c00e433d867a 0xd061a0801c8693 0x7203bc0770039) (w 0xd8c00e434b86be 0xd4e3d3801c86a3 0x7210bc2170039 0x28400e42898512)) (q (w 0x88e111801c8143 0x7200fc01f0039 0xa6400e400d801a 0x2c6058801c8533) (w 0x1fa1aac93b0039 0xa8c00e407f83ea 0x3ae075801c8547 0x1ca117c22f0039))))) (q (q (q (q (w 0x1a400e407383ea 0x7d6364801c80d3 0x7209ac1350039 0x3ec076401d8272) (w 0xd5409cc25501f7 0xa9615286bc84ab 0x9c21abc1130561 0x6a41a581ab02a2)) (q (w 0xcf20d4c0c3044a 0xd66151810f0296 0x1ae436382c50d41 0x180435e81a906e2) (w 0x6a61ab8113037a 0x1b0213bc0cd04ed 0xed435b86c704a2 0xdc435c86bd0242))) (q (q (w 0x27c08981a906ae 0x44e18a820c813f 0xd5c08980c30549 0x63204fc09f0352) (w 0x1fbc1cb80e30ff6 0x89c19b830b02ee 0xa8c10580eb0efe 0xf22089c2d3013e)) (q (w 0x99c19d82e700b6 0x5de048827080b7 0xa6c126805b072d 0x44c01c85a711da) (w 0xe3c1ba405b813e 0x2aec1e541138d72 0xa4407682ab0122 0x6a605482d30456)))) (q (q (q (w 0x11e41f88a470499 0x8a40768091043e 0x2a4169882b0676 0x8a6075820b0352) (w 0x2b8a115c22101d9 0xccc03387750032 0x9dc04c818f0316 0x8a411580e90122)) (q (w 0xd0c19d80090352 0x73430085f10226 0x16c4158329037a 0x27c075820b0d7a) (w 0x289202dc2d30152 0x3b413c80998efe 0x3ac01c81770b4e 0xefc0e941a9813e))) (q (q (w 0x1dfc13f818b0fa6 0x314004827904c2 0x27c1cb82030152 0x1afc0fd86c083a7) (w 0x4840e980dd093e 0x1b020e9c2d30406 0xe2435f823b132a 0xccc01186b90716)) (q (w 0x9dc0c7818b04be 0x1fa40de86010122 0x3ac0e980990386 0x31400481a9013e) (w 0xb4c10180c30152 0x93202dc05b0d7a 0xe418385a71082 0x2641e881128133)))))) (q (q (q (q (q (w 0x52c0a086bd0012 0x2a404f833d0652 0xb4c21f805b06e2 0x50407f810c8297) (w 0xdc40bb809901da 0x11c42a9851e8133 0x40e08180ed0122 0x97c0ca82771449)) (q (w 0x44c194810d0206 0x30c10183710d72 0x7342f881bd0c02 0x52c06280090132) (w 0x3ac21f805b0152 0x16e35e82d3013e 0xe2416f82d90539 0xe8416a40998f9a))) (q (q (w 0x26435e86b9011a 0xc4c16a882b02e6 0xa8c4b9808d0366 0x7fc10280a9013e) (w 0x47a04cc2d300b6 0x26400281038326 0x1af204cc09f00b6 0xdc419483d10226)) (q (w 0x43c0d581771056 0x16c10281ff0132 0x16e04f82d30152 0x824108877f04b9) (w 0x21d403888ae8133 0x19a038c13503be 0x6f41c58601005a 0x73c1cb86bd0666)))) (q (q (q (w 0xb440ca8091003e 0x6441e28009023e 0x1c406180c50402 0x4dc24e815d0132) (w 0x27c0da806b040e 0xc7a016c14f00b6 0xa2457d83010232 0x3b402f817d008e)) (q (w 0x26407b819d02e6 0x16c04f80eb005a 0x6c416d82c6805b 0x5cc07680fb079a) (w 0x9941aa8211011a 0x642033c0eb03be 0x16c04f80670efe 0xb04069402d805a))) (q (q (w 0xbb41e581411576 0x6c40238009007e 0x17c0be816d0c3e 0x3dc0ce817301da) (w 0x3ac02d802d0132 0xb4c178402d813e 0x7fc0d9823e808f 0x11e023819880b7)) (q (w 0x19e01c80270525 0x16602c835d075d 0x167418b80d70ec9 0x162038c0d500b2) (w 0xc5c453872d0e8a 0x196430080711392 0x4843608145037a 0x1fa410581a30506))))) (q (q (q (q (w 0xc540da82230386 0x229c3454071805a 0x11c03840918cfe 0x1dd402c869a80e3) (w 0x16609081e504de 0x24437483030e01 0xbf41674091884e 0x104c1f680f3025e)) (q (w 0x56438581fb045a 0x1bf4376823d0d0e 0x197c0e0824f0122 0x48c05580b701da) (w 0x1b0402c824302f6 0x6f432c86490c5a 0x2a409681d10e86 0x6d41118121028a))) (q (q (w 0x1c04250814880b3 0x35c14040918dd2 0x24204cc07901aa 0x84c1074091834a) (w 0xa0c38585ef0346 0x1af404886ed047a 0x18b40da82230d82 0x7443a181bd0cb2)) (q (w 0x26204fc1c30fd2 0x2660de8601054e 0x1b0435e81b50446 0x1c404f81b50446) (w 0xac4023c02d008e 0x19c18a822e80e3 0xb41a580ed0156 0x11c169812d0142)))) (q (q (q (w 0x2401c813880cf 0x19c04fc08306aa 0xfca033c0470142 0x1804023803b8076) (w 0x19c0168071037a 0xb4c0cc40478d7a 0x11c101802d00b2 0x164c36340598562)) (q (w 0x6f4300802d0c6a 0x9aa02cc6c300b2 0x88c24e82270692 0x2443614067836a) (w 0x6f431686c10332 0x16403381d10e86 0x7141614071805a 0xd44158823901f6))) (q (q (w 0x5e401c80268123 0x34e10482d7021e 0x1c40de86010121 0x60202cc059005a) (w 0x66404c40718e76 0x1640da80710d82 0x822023c02d008e 0xea048c2d703b2)) (q (w 0xb40de86010562 0xee35e804700b2 0x11e038814d0301 0xec3bf83150431) (w 0x11e0da804680b3 0x127c09081fb0d7d 0xac4360847102da 0xec02c877f044e))))))) (q (q (q (q (q (q (w 0x3ac0d887ee8133 0x1aec10b86c681d7 0xb402c80990076 0x84c2cc86c6805b) (w 0x208412c8389010e 0xcfc3dc809d079e 0xe5c016834303ea 0x1074363403b8546)) (q (w 0xf243dc8659079e 0x844109836f037a 0xb401d835504d6 0xff43c183c88077) (w 0xe41cb826705ce 0xa8a01dc02d0076 0x209a02cc2d30102 0x1ee41f3897b019a))) (q (q (w 0xd0c19f80ed00c2 0x4d44ce806b03aa 0x16413281df06aa 0x6d40168397029a) (w 0x105c1e540598076 0x5440c7406187d6 0x184078408181da 0xadc415802d0676)) (q (w 0xec0a681df05a6 0xa2043c059000a 0x22b414580b701f2 0x279441088451096) (w 0xdfc1c180870aae 0xcec030812d070a 0x53416982b71056 0xec02c800503be)))) (q (q (q (w 0x24841264029805a 0x5041e4403b8612 0xe401d405987ce 0x10fc1b883591566) (w 0x164007814f013e 0x46409b4059805a 0x54402f40618602 0xd5403082890042)) (q (w 0xd62010c2d3026a 0x55c10840618152 0xa4010843f00c2 0xf3401f8254810f) (w 0x1840418009010e 0xfe0148021087e 0xdd406f821d0d71 0xc415832907a2))) (q (q (w 0xdc435c8021007e 0xe016802900b2 0x156421a8085072d 0xa60d88ada8043) (w 0x194c010822302e6 0x72424e806b06aa 0x6d41698047026a 0x9fc08e82c68043)) (q (w 0x6cc11880ed061e 0xb4096822706a6 0xbcc04a887e807f 0x11202cc30f055e) (w 0xfc151803904ce 0xb40018021072e 0x11602d8352807f 0x5cc1c48a41104d))))) (q (q (q (q (w 0x6cc046897301da 0xabc1cb883106a6 0xb401082a3008a 0x762022c0a9025a) (w 0xd4a02dc353053e 0x114002805b0206 0xb40018021007e 0x9ec360403f825a)) (q (w 0x484022c6c30d7e 0xc0168021007e 0x259c01784c880b7 0x2b405b817109d6) (w 0xc3c1a78aa10072 0xb4001802100b6 0x47a017c03f025a 0x1aea015c29f0056))) (q (q (w 0x1afc36086b7147e 0xbc0e883a3007f 0xb400180210242 0x1afc1d986c0805f) (w 0x1d0c02f80ef0d86 0x624004405b83a2 0x16e050813300b6 0x16c01c8027032d)) (q (w 0xbc17880f10142 0x9e001802d0042 0xbc402dc77f01d5 0xb4010802f004e) (w 0x30401640218006 0xc42001c0210006 0x1b1c35b86bb022e 0xa3419140218d82)))) (q (q (q (w 0xb4c1f585610376 0xc01680450406 0xce2013c2d30242 0xb4c32f8a0d0702) (w 0x2dc17a402f8152 0x8fc2938397005e 0x4b401689cb0212 0x9c16980030406)) (q (w 0x9e1698121008a 0x17f2017c0390fe5 0x9643fb80b70222 0x1645508057069e) (w 0xe5c01782a3018a 0xb4c0168027061e 0xd6c34740278006 0x21bc1c583a700af))) (q (q (w 0x158428a8323051a 0x18602283eb1396 0x1f40d38297101d 0x13ec18689070952) (w 0x1adc3e381fb046e 0x1afc36086c70476 0x2c0308397065e 0x48401680c50546)) (q (w 0x1d0c0018203025a 0x9c0e187e903a2 0x7441d1803f05a6 0x2e09082d3004e) (w 0x10d2013c1b5030d 0x5742718397052a 0x6441e180270446 0x6d4016849d00d6)))))) (q (q (q (q (q (w 0xfac206831a804f 0xc00580c5005a 0x1b0c234832c80c3 0x1dfc0de862d0d7e) (w 0x2c013819102f6 0xe22013c0610006 0x7e406882df148a 0xbc14a808b0266)) (q (w 0x19c187815d072e 0x6d4016849d00d6 0x1974099402f8142 0x89c16b40618142) (w 0xe5c03080390012 0xf5c00b40618142 0x229c051812f0126 0x1b0c35d87c708d2))) (q (q (w 0x1afc36086c70476 0x192432c874300c2 0x5e16481bd03a2 0x16c0168059072d) (w 0x2c001802f002e 0x89c0484017804e 0x5c023800b0532 0x5c02380f1004e)) (q (w 0x5cc0fb402f804e 0xe9408080cb0642 0xf3c016839711be 0x7342fc86bb1632) (w 0xffc243849f016a 0xe8c35f87c70d6e 0x16602386c103a2 0x1ec1d282eb03f9)))) (q (q (q (w 0x51c03f803500b2 0xae41958335093e 0x1f1c1de8487079e 0x1aec1ff803f1632) (w 0xbc35f86c10d6e 0x7340e885f90746 0x2c0138017008e 0x2e00180b5005a)) (q (w 0x2ac07640178562 0x3bc073835100be 0x11a40e88743089e 0x88c21b86bf0d86) (w 0x5e169800b002e 0x5c013c77f0051 0x20200bc02d05a6 0xec0a0810d01fe))) (q (q (w 0xdc455982a30072 0x814096843f018a 0xb4001800b002e 0xa6005802d0182) (w 0xc0c8835102a1 0x2a62001c0290016 0x1b1c35084d307b6 0xac411281c7065a)) (q (w 0x1afc36086bb08d2 0x6f431686590d86 0x2c00180d30426 0x9c01480170142) (w 0x60a001c02d0052 0x1ada00bc0190036 0xc1b886bf0192 0x1b1a001c02d0016))))) (q (q (q (q (w 0x82c10986c10566 0xc03486c30396 0xa140c6847e8017 0x9a401c82e708ca) (w 0x2c50440198082 0x2c440d0400b8006 0xe40bd81230f2a 0xa8c015804104d2)) (q (w 0x90200dc2d30006 0x90c09f87750276 0x1a409680b90156 0x1b0a013c6bd0a6a) (w 0x9c07681b30036 0xc00581ff025a 0x6f431681cd0ef2 0xafc3ee401b8d7a))) (q (q (w 0x5440d982a304d2 0x3bc12180b70156 0x1e140db81e303ca 0x68c02885bf0036) (w 0xc29a800b03fe 0xadc010401b85a6 0x1a405481210a6a 0x9e169801b0006)) (q (w 0x9c046882b0041 0x2a416981210036 0x282400180690016 0x8e4076400b8006) (w 0x2c00182cb06aa 0xd041aa80ec8017 0xc2c0c9820a8037 0xc0348b0101da)))) (q (q (q (w 0x86169812d0016 0xe4232812b05cd 0x98a013c04104d2 0x94076402988ea) (w 0xc005823306aa 0x4a457640258042 0x6c106835502e6 0x84001800b0466)) (q (w 0x2e0018a09004a 0xad200dc0690005 0x1e435d86c707b6 0x2ec06280218036) (w 0x14d435c80190546 0x2d416981150006 0x38419240198016 0xf3c14783c703ae))) (q (q (w 0xf94453848b0d7a 0x1a8403486c70942 0x14d436186c10d6e 0x196409080030186) (w 0x640e883a3037a 0xa012c2d30016 0xc6435c402d8a6a 0x7342fc8025005a)) (q (w 0xb4c00580b50032 0x1b1c28b80528033 0x9fc10f81e508ce 0x85407682790efe) (w 0x80c09680270a6a 0x31415180410052 0x6416981150016 0x115c02440258006)))))))) (q (q (q (q (q (q (w 0x292410f84eb01c6 0x6c001877f03e6 0x9c07682a30176 0x4b400180a7050e) (w 0xb4c08a800b0406 0xec418c40198032 0xc013c5350d72 0x94169800b016a)) (q (w 0x660018a090032 0x9606280c70011 0xa605d80bf0011 0xc140bc846105d1) (w 0xb60dc82d700ee 0x17c0aa82cb0455 0xb400d810b08be 0xc11a80250052))) (q (q (w 0x2a016c0190016 0x8840a84025804a 0x8ec10e8056805f 0x73c03981db0166) (w 0xbc135820905a2 0x5c00d85350d72 0xc0c88025003e 0x96a00bc0190016)) (q (w 0x6e0b580cd1496 0x7e03b845f0305 0xb400d82390455 0x7c001800b0032) (w 0x1c400c80030052 0x6e005802d002e 0x68c35d823b04ad 0x1ae403482250412)))) (q (q (q (w 0x5c00d80cb0a6a 0x5e00c800b0006 0x1ada00dc2350011 0x8c02a879504da) (w 0x18b400480410e9a 0x6440bd801b037a 0x2c00180c5018e 0x6a00fc0170032)) (q (w 0x1ae401080bb017e 0x2c05a80030a6a 0x7c013801f0032 0x2c05a8003002e) (w 0x8cc185816c8017 0x1dfc00180190016 0xe0018a090016 0x16744dd83d51379))) (q (q (w 0x2b5409e400b86d6 0xbfc0bf84d50bb6 0x9341b4834d05f6 0x13412c816502d2) (w 0x2c17582e505c2 0x66c35e82f503ca 0x41400680db01ae 0x7441d481bd0c92)) (q (w 0x17440040178006 0x340908003002e 0x58c2348244802f 0x17417282eb02c2) (w 0x1400b86c301c2 0x89c18981bd0c5a 0x46c03a40178006 0x1af402582f50016))))) (q (q (q (q (w 0x2e06d80d70336 0x2a00cca6f009d 0x5c031801901c2 0x26c24984bb0626) (w 0x37424f89d702a6 0x1411381210006 0x161a9811f000e 0x2e20e83db0d75)) (q (w 0x6f432c80178d8e 0xcdc10580790426 0x47c00281b50066 0x1e400780168037) (w 0x19641098225035a 0x47c00d820b037a 0x103a007c0050006 0x7343bc80d70fae))) (q (q (w 0x6d440c80e101b6 0x89400b80788037 0x5e0de86590426 0x7e3fc81271331) (w 0x7c123886903b9 0x70c3be81cd0ef2 0x41a00fc20b0346 0xe641cf8021912e)) (q (w 0x10ec2c88ac908d2 0x86c27d84bd0b36 0x1e4363800b0a2e 0x7c36180d90fea) (w 0x6c00b820b0346 0x18b432486590fd2 0x3b408281bd0386 0x6d424081311032)))) (q (q (q (w 0xc00780450242 0x2c1a005c0050242 0x1af41a380af0dde 0x3e070807901b6) (w 0x5e09080d70031 0x5c090800f0031 0x1600180050016 0x1417881b505b9)) (q (w 0xacc0c286ea8017 0x1c1c5188af2801f 0xf3c16a40178e02 0xa0c00b800f0b32) (w 0x84410980fd0346 0xbc4198826b03be 0x1fa40e88743000a 0x16001800b0386))) (q (q (w 0x47c21180070135 0xd4c113827d140a 0x1e002800305e2 0x2e24b83c10419) (w 0x1af4419849300dd 0x133421686bb0496 0x28b2007c6c70902 0x268403280db0276)) (q (w 0x484067804d001e 0x3b40de86590016 0xe5c35f823b0d8e 0x6d41a280070006) (w 0x79c0ee400b800a 0xdc407400f834e 0x7ec18680110952 0xbac0ad4011819e)))))) (q (q (q (q (q (w 0x5ec56d853d09da 0x5412486b703c2 0x44408801304a6 0x13ec0078467035e) (w 0x3d457989070b96 0x8ec36086c70f8e 0x1df40e887430d7e 0x2c00181c30fd2)) (q (w 0xc52002c007000a 0x1e502824315b6 0x592005c0f5048d 0x1afa007c1d10752) (w 0x6cc015817b0016 0x884106820b0242 0x1ce2002c0050006 0x260c018809704ce))) (q (q (w 0x78c05e819f09c6 0xb5c0d180090486 0x48424b820905f2 0x1439d800b0492) (w 0x1df407a8221036a 0x10d2004c0030386 0x1af41e7838b140e 0x8ec09d8569037e)) (q (w 0x127c09080cf0d8e 0x1f3c0f282d103de 0x1afc004817b0486 0x2611080e90006) (w 0x47409d8adb0d79 0x421a401183e2 0xc5423c8831061e 0xe5c0088243000e)))) (q (q (q (w 0x4ec4284001940a 0x90c09081f1019e 0x1d540b7400784d6 0x8ec00382130406) (w 0x281436380010d6e 0x1afc0de865901da 0xbbc1a280050006 0x82000c1b50012)) (q (w 0x1a3c06f86bd072a 0x7a42c881eb04e6 0x8ec1b384690f8a 0x1afc36386c301ea) (w 0x18b432486590e86 0xc00081bd03a2 0x42c13540078382 0x36c30983668013))) (q (q (w 0x1afc090800b14de 0x240de86490d86 0x6d40018001000e 0xb9c026800e8003) (w 0x5ec12683071156 0xf0c15e82a906c2 0x80c2b0855d0846 0x12d400e87730242)) (q (w 0x1e0da80030fda 0x1cec06282a11019 0x484015831a8013 0x2e0b3816902f6) (w 0x33c005812105ad 0xeea005c22701ea 0xbac147816313ee 0x2417382e90d76))))) (q (q (q (q (w 0x1b0c23487c5049e 0x1405a81b5000e 0x7342fc8227001a 0x7443a181bd0c5a) (w 0x29442740078d7e 0x1c4d080db0d1e 0x7441d4800b009a 0x89c00186bf01ea)) (q (w 0x6bc40840018002 0x33c28b890709f6 0x1d0c0e187e90a3a 0x79418e400783a2) (w 0x5ec00a87ef03c2 0x70c3be8249000e 0x2bcc23380f5045a 0x50a004c1d10e86))) (q (q (w 0x285c0f682ad05ee 0xaec175830f0086 0x24026803105d2 0x119c36387c7159a) (w 0x93c0e8874315e6 0x2607a86c1045a 0x13544278a9b02e9 0x1de4028824915ee)) (q (w 0x3d41168275039a 0x1474022812501ca 0x70c3f486c70f8e 0x1b0457986c308d6) (w 0x1afc00081d10e86 0x10a4171400d8006 0xa3c006804d02be 0x2436180451092)))) (q (q (q (w 0x1f1c0e883a3000a 0x1b04116824f0d8e 0xc35f80f50002 0x35c3cb86a08013) (w 0x1c4cf82cd109e 0xc07a822d04a6 0x1b1c3e380090d6e 0x1e35f80010d82)) (q (w 0x285c2e782e50179 0x47c206802b064e 0x1340588089040a 0x36047822c8013) (w 0x2411383410121 0x3d400681210016 0x1c2a386bf0d82 0xc02885b1000a))) (q (q (w 0x1603480018002 0x1a3c4fc82c507f1 0x6f435c8601007a 0x1400086c70a6a) (w 0x1002002ca090003 0x4158400780da 0x1afc00383f28013 0x1400080030d1e)) (q (w 0x15b2002c0d50007 0x2436386a1071e 0x1400083710d72 0x180df0d7a) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h27 h31 h55 h59 h60 h61 h79 h80 h91 h95 h96 h123 h124 h125
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1479,Z2371,Z3758⟩,⟨(R u65 Z440 65),(R u98 Z1829 98),Z2700,Z3909⟩,⟨(R (R Z965 u81 81) u91 91),Z2029,(R u123 Z2940 123),Z4157⟩,⟨Z1188,(R u123 Z2204 123),Z3327,Z1188⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1527 96),Z2446,Z3806⟩,⟨(R Z534 u15 15),Z1892,Z2755,(R (R Z3940 u15 15) u79 79)⟩,⟨Z1023,Z2057,Z2997,Z1023⟩,⟨Z1231,Z2250,Z3517,Z1231⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R u80 Z1649 80) 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3839⟩,⟨Z653,(R u98 Z1942 98),Z2794,(R (R Z3976 u15 15) u79 79)⟩,⟨(R Z1074 u81 81),Z2102,(R u60 (R Z3093 u59 59) 60),(R Z1074 u81 81)⟩,⟨Z1288,Z2309,Z3589,Z1288⟩⟩,⟨⟨(R Z348 u79 79),Z1781,Z2636,Z3877⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R Z2005 u111 111) u119 119),Z2898,Z4120⟩,⟨Z1135,(R u98 Z2160 98),(R (R Z3227 u125 125) u128 128),Z1135⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z2344,Z3647,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1495 u95 95) u125 125),Z2380,Z3763⟩,⟨(R u65 Z449 65),(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨(R u18 Z983 18),Z2042,Z2947,Z4162⟩,⟨Z1212,(R Z2218 u111 111),Z3335,Z1212⟩⟩,⟨⟨Z139,Z1532,(R Z2459 u16 16),Z3816⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1900 u97 97),Z2762,Z3951⟩,⟨Z1039,Z2064,(R (R Z3012 u114 114) u124 124),Z1039⟩,⟨Z1245,Z2258,Z3538,Z1245⟩⟩,⟨⟨Z261,(R u98 Z1736 98),Z2604,Z3858⟩,⟨(R Z665 u79 79),Z1958,(R Z2804 u114 114),Z4025⟩,⟨(R u18 Z1087 18),(R Z2114 u97 97),Z3194,(R u18 Z1087 18)⟩,⟨(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3595,(R u18 Z1303 18)⟩⟩,⟨⟨Z372,Z1791,(R u60 Z2652 60),Z3882⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),(R (R Z2907 u119 119) u128 128),Z4127⟩,⟨(R (R Z1155 u31 31) u55 55),Z2171,(R u63 (R u60 Z3265 60) 63),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u60 (R u27 Z1403 27) 60),Z2357,Z3686,(R u60 (R u27 Z1403 27) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1499 u95 95) u125 125),(R u63 Z2390 63),Z3784⟩,⟨Z460,Z1862,Z2733,Z3928⟩,⟨(R u82 Z999 82),Z2046,Z2958,(R u82 Z999 82)⟩,⟨(R u96 Z1216 96),Z2230,Z3397,(R u96 Z1216 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1539 96),(R u80 Z2476 80),Z3828⟩,⟨(R Z590 u16 16),(R u34 Z1910 34),(R Z2778 u50 50),Z3960⟩,⟨Z1058,Z2077,(R u127 (R u123 Z3055 123) 127),Z1058⟩,⟨(R Z1260 u17 17),(R Z2273 u124 124),Z3543,(R Z1260 u17 17)⟩⟩,⟨⟨Z329,Z1763,(R (R Z2619 u55 55) u59 59),Z3862⟩,⟨(R u80 Z701 80),(R Z1981 u55 55),Z2872,Z4060⟩,⟨(R u82 Z1107 82),(R u34 Z2128 34),(R Z3201 u61 61),(R u82 Z1107 82)⟩,⟨(R u82 Z1323 82),Z2331,Z3620,(R u82 Z1323 82)⟩⟩,⟨⟨(R u80 Z388 80),Z1799,(R u60 Z2664 60),Z3886⟩,⟨(R u27 Z922 27),Z2016,Z2912,Z4135⟩,⟨Z1167,Z2183,(R u63 (R u60 Z3270 60) 63),Z1167⟩,⟨(R u96 Z1437 96),Z2362,Z3722,(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1510,(R Z2404 u15 15),Z3792⟩,⟨(R Z510 u66 66),(R Z1875 u33 33),(R (R Z2750 u119 119) u125 125),Z3934⟩,⟨(R u82 Z1009 82),Z2053,(R u60 Z2968 60),(R u82 Z1009 82)⟩,⟨(R u96 Z1223 96),(R u60 Z2239 60),Z3456,(R u96 Z1223 96)⟩⟩,⟨⟨(R u1 Z213 1),Z1551,Z2499,Z3832⟩,⟨Z628,(R u34 Z1922 34),Z2783,(R (R Z3970 u15 15) u79 79)⟩,⟨Z1069,(R Z2089 u33 33),(R u60 Z3086 60),Z1069⟩,⟨(R (R Z1282 u81 81) u91 91),(R Z2299 u61 61),Z3575,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨Z336,Z1777,(R u123 Z2629 123),Z3873⟩,⟨(R u96 (R u80 Z819 80) 96),Z1985,(R Z2881 u55 55),Z4108⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),Z3223,(R u82 Z1120 82)⟩,⟨Z1337,Z2337,Z3639,Z1337⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1811 34),Z2692,Z3902⟩,⟨Z949,Z2021,(R (R Z2933 u59 59) u61 61),Z4140⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2195 u59 59),Z3319,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2367,Z3739,(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1481,Z2374,Z3759⟩,⟨(R u65 Z441 65),(R u98 Z1836 98),Z2707,Z3912⟩,⟨(R (R Z967 u81 81) u91 91),Z2031,(R u123 Z2941 123),Z4158⟩,⟨Z1189,(R u123 Z2210 123),Z3328,Z1189⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1528 96),Z2456,Z3808⟩,⟨Z542,Z1893,Z2756,Z3945⟩,⟨Z1025,Z2059,Z2998,Z1025⟩,⟨Z1235,Z2253,Z3521,Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3841⟩,⟨Z654,(R u98 Z1943 98),Z2799,(R (R Z3977 u15 15) u79 79)⟩,⟨(R Z1075 u81 81),Z2103,(R u60 (R Z3094 u59 59) 60),(R Z1075 u81 81)⟩,⟨(R u18 Z1290 18),Z2311,Z3591,(R u18 Z1290 18)⟩⟩,⟨⟨(R Z352 u79 79),Z1782,(R u123 Z2640 123),Z3879⟩,⟨(R u80 (R Z825 u79 79) 80),(R Z2006 u111 111),Z2901,Z4121⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2161 98),(R Z3228 u125 125),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z2345,Z3661,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1496 u95 95) u125 125),Z2381,Z3764⟩,⟨(R u65 Z450 65),(R u98 Z1841 98),(R (R Z2724 u55 55) u61 61),Z3917⟩,⟨(R u18 Z985 18),Z2043,(R u123 Z2952 123),Z4164⟩,⟨(R u96 Z1213 96),Z2223,Z3337,(R u96 Z1213 96)⟩⟩,⟨⟨Z158,Z1533,(R Z2460 u16 16),Z3817⟩,⟨Z569,(R Z1901 u97 97),Z2767,Z3952⟩,⟨(R Z1044 u17 17),Z2070,(R (R Z3013 u114 114) u124 124),(R Z1044 u17 17)⟩,⟨(R u27 Z1247 27),Z2262,Z3539,(R u27 Z1247 27)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1739 98),Z2610,Z3859⟩,⟨(R Z666 u79 79),Z1959,(R Z2805 u114 114),Z4055⟩,⟨(R u18 Z1089 18),(R Z2115 u97 97),(R Z3198 u61 61),(R u18 Z1089 18)⟩,⟨(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3596,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z374 u16 16),(R Z1794 u97 97),Z2654,Z3883⟩,⟨(R u82 Z910 82),Z2011,(R (R Z2909 u119 119) u128 128),Z4128⟩,⟨Z1156,Z2175,(R u63 Z3266 63),Z1156⟩,⟨(R u60 (R u27 Z1404 27) 60),Z2358,Z3697,(R u60 (R u27 Z1404 27) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1500,(R u63 Z2394 63),Z3786⟩,⟨Z471,Z1866,Z2736,Z3929⟩,⟨(R u82 Z1000 82),Z2047,(R Z2963 u125 125),(R u82 Z1000 82)⟩,⟨(R u96 Z1217 96),(R u60 Z2233 60),Z3427,(R u96 Z1217 96)⟩⟩,⟨⟨Z194,(R u96 Z1541 96),(R u80 Z2479 80),Z3829⟩,⟨Z615,(R u34 Z1911 34),(R Z2779 u50 50),(R (R Z3963 u15 15) u79 79)⟩,⟨Z1063,Z2080,(R u127 (R u123 Z3056 123) 127),Z1063⟩,⟨Z1267,(R Z2274 u124 124),Z3560,Z1267⟩⟩,⟨⟨Z330,Z1765,(R (R Z2620 u55 55) u59 59),Z3864⟩,⟨(R u80 Z713 80),(R Z1982 u55 55),Z2875,Z4061⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),Z3220,(R u82 Z1109 82)⟩,⟨(R u82 Z1325 82),Z2332,Z3632,(R u82 Z1325 82)⟩⟩,⟨⟨(R u80 Z399 80),(R u34 Z1801 34),(R u60 Z2665 60),Z3895⟩,⟨(R u27 Z926 27),Z2017,Z2920,Z4136⟩,⟨(R (R Z1177 u95 95) u119 119),Z2185,(R u63 Z3272 63),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1444 u91 91) u124 124),Z2363,Z3724,(R (R Z1444 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1519,Z2435,Z3801⟩,⟨Z512,Z1880,(R Z2751 u125 125),Z3936⟩,⟨(R u82 Z1010 82),Z2054,(R u60 Z2969 60),(R u82 Z1010 82)⟩,⟨(R u96 Z1225 96),(R u60 Z2240 60),Z3488,(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1643 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3833⟩,⟨Z650,(R u98 Z1932 98),Z2787,(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z1070 u81 81),Z2091,(R u60 Z3089 60),(R Z1070 u81 81)⟩,⟨(R (R Z1283 u81 81) u91 91),(R Z2300 u61 61),Z3577,(R (R Z1283 u81 81) u91 91)⟩⟩,⟨⟨Z342,Z1778,Z2630,Z3874⟩,⟨(R u96 (R u80 Z820 80) 96),Z1988,(R Z2883 u55 55),Z4110⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128),(R u82 Z1121 82)⟩,⟨(R u27 Z1343 27),Z2339,Z3641,(R u27 Z1343 27)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1826 98),(R (R Z2695 u114 114) u124 124),Z3906⟩,⟨Z950,Z2025,(R (R Z2934 u59 59) u61 61),Z4153⟩,⟨Z1182,(R Z2196 u59 59),Z3320,Z1182⟩,⟨(R (R Z1471 u31 31) u61 61),Z2368,Z3741,(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1490,Z2375,Z3760⟩,⟨(R u65 Z443 65),(R u98 Z1837 98),Z2710,Z3913⟩,⟨Z970,Z2039,(R u123 Z2942 123),Z4159⟩,⟨Z1192,(R u123 Z2212 123),Z3331,Z1192⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1529 96),(R Z2457 u16 16),Z3810⟩,⟨Z547,Z1894,Z2757,Z3949⟩,⟨Z1027,Z2060,Z3001,Z1027⟩,⟨(R u27 Z1236 27),Z2254,Z3524,(R u27 Z1236 27)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2594,Z3848⟩,⟨Z663,(R u98 Z1948 98),(R Z2800 u114 114),(R (R Z3978 u15 15) u79 79)⟩,⟨(R u18 Z1081 18),Z2109,(R u60 (R Z3096 u59 59) 60),(R u18 Z1081 18)⟩,⟨(R u18 Z1293 18),Z2320,Z3593,(R u18 Z1293 18)⟩⟩,⟨⟨Z353,Z1789,(R Z2643 u119 119),Z3880⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2008 u111 111) u119 119),Z2904,Z4123⟩,⟨(R (R Z1153 u31 31) u55 55),Z2166,(R u63 Z3235 63),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1394,Z2349,Z3683,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1497 u95 95) u125 125),(R u63 Z2385 63),Z3765⟩,⟨(R u65 Z452 65),Z1850,(R (R Z2726 u55 55) u61 61),Z3918⟩,⟨(R u82 Z997 82),Z2044,(R u123 Z2953 123),Z4166⟩,⟨Z1214,Z2228,Z3339,Z1214⟩⟩,⟨⟨(R Z188 u66 66),Z1535,(R Z2461 u16 16),Z3826⟩,⟨Z574,(R Z1903 u97 97),Z2768,Z3955⟩,⟨Z1051,Z2074,(R (R Z3015 u114 114) u124 124),Z1051⟩,⟨(R u27 Z1248 27),Z2267,Z3540,(R u27 Z1248 27)⟩⟩,⟨⟨Z300,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨(R Z694 u16 16),Z1965,Z2859,Z4056⟩,⟨(R u18 Z1094 18),Z2117,(R Z3199 u61 61),(R u18 Z1094 18)⟩,⟨(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3604,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z375 u16 16),(R Z1795 u97 97),(R u60 Z2655 60),Z3884⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2013,(R (R Z2910 u119 119) u128 128),Z4129⟩,⟨Z1158,Z2177,(R u63 Z3267 63),Z1158⟩,⟨(R u60 Z1414 60),Z2359,Z3716,(R u60 Z1414 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1507,(R u63 Z2396 63),Z3787⟩,⟨Z472,Z1867,(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨(R u82 Z1007 82),Z2051,Z2965,(R u82 Z1007 82)⟩,⟨Z1218,(R u60 Z2235 60),Z3437,Z1218⟩⟩,⟨⟨(R u1 Z206 1),(R u96 Z1542 96),(R (R Z2482 u111 111) u128 128),Z3830⟩,⟨Z618,(R u34 Z1916 34),Z2781,(R (R Z3965 u15 15) u79 79)⟩,⟨Z1064,Z2083,(R u127 (R u123 Z3061 123) 127),Z1064⟩,⟨Z1268,Z2276,Z3572,Z1268⟩⟩,⟨⟨Z332,Z1766,(R u123 Z2622 123),Z3866⟩,⟨(R u96 (R u80 Z815 80) 96),(R Z1983 u55 55),Z2878,Z4104⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3221,(R u82 Z1113 82)⟩,⟨(R u82 Z1329 82),Z2333,Z3633,(R u82 Z1329 82)⟩⟩,⟨⟨Z402,(R u34 Z1802 34),Z2679,Z3896⟩,⟨(R u27 Z935 27),Z2019,Z2921,Z4137⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2191 u59 59),Z3317,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1447,Z2364,Z3735,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1520,Z2436,Z3803⟩,⟨(R u27 Z515 27),Z1881,(R (R Z2752 u119 119) u125 125),Z3937⟩,⟨(R u82 Z1011 82),Z2055,Z2972,(R u82 Z1011 82)⟩,⟨(R u96 Z1226 96),(R u60 Z2242 60),Z3495,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 (R u80 Z1644 80) 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3835⟩,⟨Z651,(R u98 Z1936 98),Z2788,(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z1071 u81 81),Z2096,(R u60 Z3091 60),(R Z1071 u81 81)⟩,⟨(R (R Z1285 u81 81) u91 91),(R Z2302 u61 61),Z3578,(R (R Z1285 u81 81) u91 91)⟩⟩,⟨⟨Z345,Z1779,(R u123 Z2634 123),Z3875⟩,⟨(R u80 Z821 80),Z1991,(R Z2884 u55 55),Z4113⟩,⟨Z1129,(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128),Z1129⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2341,Z3642,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1827 98),(R (R Z2697 u114 114) u124 124),Z3907⟩,⟨Z962,Z2026,(R (R Z2935 u59 59) u61 61),Z4154⟩,⟨Z1185,Z2198,Z3324,Z1185⟩,⟨(R (R Z1473 u31 31) u61 61),Z2369,Z3755,(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1494 u95 95),Z2377,Z3762⟩,⟨(R u65 Z446 65),(R u98 Z1838 98),(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨(R u18 Z981 18),Z2040,Z2946,Z4161⟩,⟨(R u96 Z1210 96),(R u123 Z2216 123),Z3333,(R u96 Z1210 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1530 96),(R Z2458 u16 16),Z3813⟩,⟨(R (R Z559 u79 79) u91 91),Z1898,Z2761,Z3950⟩,⟨Z1038,Z2063,Z3010,Z1038⟩,⟨(R u27 Z1239 27),Z2256,Z3536,(R u27 Z1239 27)⟩⟩,⟨⟨Z249,(R u98 Z1735 98),Z2598,Z3854⟩,⟨Z664,(R u98 Z1950 98),(R Z2802 u114 114),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u18 Z1083 18),(R Z2112 u97 97),Z3177,(R u18 Z1083 18)⟩,⟨(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3594,(R u18 Z1299 18)⟩⟩,⟨⟨Z363,Z1790,Z2647,Z3881⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),(R (R Z2906 u119 119) u128 128),Z4124⟩,⟨(R (R Z1154 u31 31) u55 55),Z2170,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u60 (R u27 Z1398 27) 60),Z2356,Z3684,(R u60 (R u27 Z1398 27) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1498 u125 125),(R u63 Z2388 63),Z3773⟩,⟨Z455,Z1852,Z2732,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u82 Z998 82),Z2045,(R u123 Z2954 123),(R u82 Z998 82)⟩,⟨Z1215,(R u60 Z2229 60),Z3341,Z1215⟩⟩,⟨⟨(R Z189 u66 66),Z1536,(R u80 Z2474 80),Z3827⟩,⟨(R Z588 u16 16),(R u34 Z1906 34),(R Z2776 u50 50),Z3957⟩,⟨Z1053,Z2076,(R (R Z3017 u114 114) u124 124),Z1053⟩,⟨(R u27 Z1251 27),(R Z2272 u124 124),Z3542,(R u27 Z1251 27)⟩⟩,⟨⟨Z310,Z1746,(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨(R u80 Z700 80),(R Z1979 u55 55),Z2871,Z4059⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),(R Z3200 u61 61),(R u82 Z1103 82)⟩,⟨(R u82 Z1322 82),Z2329,Z3613,(R u82 Z1322 82)⟩⟩,⟨⟨(R u80 Z387 80),(R Z1796 u97 97),(R u60 Z2656 60),Z3885⟩,⟨Z917,Z2014,(R Z2911 u128 128),Z4132⟩,⟨Z1161,Z2181,(R u63 (R u60 Z3269 60) 63),Z1161⟩,⟨(R u96 Z1432 96),Z2361,Z3719,(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1509,(R u63 Z2399 63),Z3789⟩,⟨(R Z506 u66 66),Z1868,(R (R Z2748 u119 119) u125 125),Z3931⟩,⟨(R u82 Z1008 82),Z2052,(R u60 Z2966 60),(R u82 Z1008 82)⟩,⟨(R u96 Z1222 96),Z2236,Z3439,(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1545,Z2488,Z3831⟩,⟨Z627,(R u34 Z1917 34),Z2782,(R (R Z3969 u15 15) u79 79)⟩,⟨Z1065,(R Z2086 u33 33),(R (R u123 (R Z3068 u91 91) 123) u124 124),Z1065⟩,⟨Z1280,(R Z2297 u61 61),Z3574,Z1280⟩⟩,⟨⟨Z333,(R Z1768 u33 33),(R u123 Z2628 123),Z3868⟩,⟨(R u96 (R u80 Z817 80) 96),(R Z1984 u55 55),(R Z2880 u55 55),Z4105⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3222,(R u82 Z1115 82)⟩,⟨(R u82 Z1332 82),Z2335,Z3635,(R u82 Z1332 82)⟩⟩,⟨⟨Z406,(R u34 Z1810 34),Z2680,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u27 Z937 27),Z2020,Z2922,Z4138⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2193 u59 59),Z3318,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2365,Z3738,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1521 u32 32),Z2437,Z3805⟩,⟨(R u27 Z522 27),Z1886,Z2753,Z3939⟩,⟨Z1021,Z2056,(R Z2990 u50 50),Z1021⟩,⟨(R u96 Z1228 96),(R u60 Z2243 60),Z3496,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 (R u80 Z1646 80) 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3837⟩,⟨Z652,(R u98 Z1937 98),Z2793,(R (R Z3975 u15 15) u79 79)⟩,⟨(R Z1072 u81 81),Z2097,(R u60 (R Z3092 u59 59) 60),(R Z1072 u81 81)⟩,⟨(R (R Z1287 u81 81) u91 91),Z2307,Z3579,(R (R Z1287 u81 81) u91 91)⟩⟩,⟨⟨(R Z347 u79 79),Z1780,(R u123 Z2635 123),Z3876⟩,⟨(R u96 (R u80 Z822 80) 96),Z1997,Z2897,Z4115⟩,⟨Z1132,(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128),Z1132⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z2343,Z3644,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1828 98),(R (R Z2699 u114 114) u124 124),Z3908⟩,⟨(R (R Z964 u81 81) u91 91),Z2028,(R (R Z2938 u59 59) u61 61),Z4155⟩,⟨Z1186,(R u123 Z2199 123),Z3325,Z1186⟩,⟨Z1478,Z2370,Z3756,Z1478⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
