import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2564809 : Store4 := (node (node (node (node (node (lf 155659) (lf 103366643826858) (lf 62129454243881) (lf 126455514972206)) (node (lf 119859250954395) (lf 15638143177) (lf 208914994790492) (lf 15704342629)) (node (lf 15637881001) (lf 63228026183699) (lf 3457359) (lf 15637881001)) (node (lf 92484965266054652776169490) (lf 12765570287955624935450) (lf 85771570872336) (lf 92484965266054652776169490))) (node (node (lf 112161730035853) (lf 4094107697) (lf 129758144512170) (lf 12214796342)) (node (lf 2214830105) (lf 128656686547147) (lf 3178789) (lf 983152)) (node (lf 102266259734699) (lf 14564368595) (lf 3162467) (lf 102266259734699)) (node (lf 93091568025198314593337364) (lf 12839352759550854397980) (lf 100065759117336) (lf 93091568025198314593337364))) (node (node (lf 117108525703317) (lf 1876169) (lf 1657386792259289136) (lf 1876035)) (node (lf 10773348927599370633250) (lf 15906480269) (lf 3162419) (lf 10773348927599370633250)) (node (lf 15906250925) (lf 12617996333166656897046) (lf 3441009) (lf 15906250925)) (node (lf 828762948696850582) (lf 1712289) (lf 10469531676) (lf 828762948696850582))) (node (node (lf 14429905047) (lf 15503794375) (lf 8121131093) (lf 14362124374)) (node (lf 12282306727) (lf 62127843434513) (lf 3440961) (lf 12282306727)) (node (lf 62125695688745) (lf 119311441764505) (lf 3187075) (lf 62125695688745)) (node (lf 101717107875993) (lf 1876195) (lf 14362001443) (lf 101717107875993)))) (node (node (node (lf 1630345) (lf 1548349) (lf 108807751456828358694338600) (lf 11677925422)) (node (lf 8117288054694580748428) (lf 50033081294923) (lf 3129438) (lf 16241279077)) (node (lf 58827026571307) (lf 133605361361107) (lf 3162451) (lf 58827026571307)) (node (lf 133602945179827) (lf 121510733373595) (lf 9664225296) (lf 133602945179827))) (node (node (lf 5436088337) (lf 175925887434800) (lf 7584194667) (lf 119859250413626)) (node (lf 10805813393) (lf 6241755211) (lf 3309861) (lf 10805813393)) (node (lf 1417261) (lf 14832836821) (lf 3424615) (lf 1417261)) (node (lf 16443154611) (lf 14832803997) (lf 117657945423896) (lf 16443154611))) (node (node (lf 30238247673875) (lf 125358554317000) (lf 1666395641519816754) (lf 16241279043)) (node (lf 1482925) (lf 52232238784587) (lf 3408183) (lf 1482925)) (node (lf 26941189349415) (lf 118211661586583) (lf 3359091) (lf 26941189349415)) (node (lf 100617260679318) (lf 106993846205060452603936802) (lf 10469810204) (lf 100617260679318))) (node (node (lf 7969822190145161576596) (lf 15503909063) (lf 134705476960436) (lf 14362214486)) (node (lf 15503581351) (lf 14027448525) (lf 3178821) (lf 15503581351)) (node (lf 7583703085) (lf 14564368537) (lf 3416479) (lf 7583703085)) (node (lf 101716906541208) (lf 1892455) (lf 15704342563) (lf 101716906541208)))) (node (node (node (lf 22541666230281) (lf 499771) (lf 1630362445917470794) (lf 117659958689846)) (node (lf 10805797015) (lf 58829174300683) (lf 3285391) (lf 128658296356966)) (node (lf 58827831861259) (lf 133055538430163) (lf 3490135) (lf 58827831861259)) (node (lf 133053122248883) (lf 120960977551514) (lf 15369109520) (lf 133053122248883))) (node (node (lf 936845490254913676) (lf 1441184869865881632) (lf 130307900154029) (lf 128655343566906)) (node (lf 1319057) (lf 14027432139) (lf 3424553) (lf 1319057)) (node (lf 4094042157) (lf 1761367) (lf 3342697) (lf 4094042157)) (node (lf 1499191) (lf 6376087631) (lf 128653061865496) (lf 1499191))) (node (node (lf 12282175639) (lf 56630687948871) (lf 133605898215603) (lf 13825253454)) (node (lf 1368103) (lf 114912858300615) (lf 3359035) (lf 1368103)) (node (lf 96768768688294) (lf 118211594469526) (lf 3342709) (lf 96768768688294)) (node (lf 3825655849) (lf 128658297356515) (lf 10469900316) (lf 3825655849))) (node (node (lf 50029725442067) (lf 5973352521) (lf 66527500640313) (lf 15369715802)) (node (lf 3825606697) (lf 14027432081) (lf 3293509) (lf 3825606697)) (node (lf 97318323159184) (lf 52233044189267) (lf 3359103) (lf 97318323159184)) (node (lf 33539064422427) (lf 1612345298024710182) (lf 100067235512366) (lf 33539064422427)))) (node (node (node (lf 5033385995) (lf 499765) (lf 130307900334283) (lf 126456051843126)) (node (lf 1310874) (lf 129206509478091) (lf 3449251) (lf 15704391786)) (node (lf 102816082665643) (lf 6241820755) (lf 3490139) (lf 102816082665643)) (node (lf 4094074931) (lf 6241869901) (lf 133050571571216) (lf 4094074931))) (node (node (lf 3422773267) (lf 811075) (lf 62129454063665) (lf 13825065027)) (node (lf 319523) (lf 14832771277) (lf 3359023) (lf 319523)) (node (lf 11611234445) (lf 52232775720983) (lf 3539307) (lf 11611234445)) (node (lf 1396146674501828630) (lf 1810593) (lf 10469269532) (lf 1396146674501828630))) (node (node (lf 118209782161559) (lf 127007486189767) (lf 133605831098546) (lf 13825343566)) (node (lf 56628540203047) (lf 13893189830) (lf 3522875) (lf 56628540203047)) (node (lf 11745444006) (lf 66526426882073) (lf 3424633) (lf 11745444006)) (node (lf 66524279136281) (lf 827491) (lf 12214255651) (lf 66524279136281))) (node (node (lf 12550643867) (lf 15638012103) (lf 1693419987324829752) (lf 133055537627226)) (node (lf 12416524455) (lf 63227757764691) (lf 3162443) (lf 12416524455)) (node (lf 32439150206995) (lf 52232909905995) (lf 3473791) (lf 32439150206995)) (node (lf 1414163272302936090) (lf 127558852591782) (lf 117659421818926) (lf 1414163272302936090))))) (node (node (node (node (lf 548875) (lf 103366643826842) (lf 66527500754985) (lf 128654538260526)) (node (lf 1286173) (lf 14564270217) (lf 208914994790460) (lf 15705350250)) (node (lf 15637749897) (lf 102157552558725185994768402) (lf 3490127) (lf 15637749897)) (node (lf 92487031301390908245950482) (lf 12765570287405265141786) (lf 95667175669776) (lf 92487031301390908245950482))) (node (node (lf 5301985297) (lf 4094107681) (lf 129758144315562) (lf 12482797626)) (node (lf 2214830097) (lf 128657491853515) (lf 3195173) (lf 16241328242)) (node (lf 128654538801323) (lf 14832804051) (lf 3309923) (lf 128654538801323)) (node (lf 12416622771) (lf 14832853205) (lf 102264782405656) (lf 12416622771))) (node (node (lf 116560313385109) (lf 1745101) (lf 1990771) (lf 15435874371)) (node (lf 1417385) (lf 8707854109071898132620) (lf 3277107) (lf 1417385)) (node (lf 12684992653) (lf 12617996333166656798742) (lf 3457393) (lf 12684992653)) (node (lf 101167352135846) (lf 120960776274080) (lf 113260167282716) (lf 101167352135846))) (node (node (lf 1253401) (lf 127008023109831) (lf 8121131061) (lf 15369683030)) (node (lf 127005875314855) (lf 62127843418129) (lf 3473729) (lf 127005875314855)) (node (lf 3288719377) (lf 14564384969) (lf 3219847) (lf 3288719377)) (node (lf 101717040857256) (lf 1908965) (lf 14630469667) (lf 101717040857256)))) (node (node (node (lf 1368215) (lf 4094124085) (lf 128108407095464) (lf 102266795671606)) (node (lf 8117414157133615939732) (lf 58829979623499) (lf 3162371) (lf 16242221170)) (node (lf 58827831877675) (lf 133605361377491) (lf 3277139) (lf 58827831877675)) (node (lf 133603213615283) (lf 120410684874907) (lf 113259361976336) (lf 133603213615283))) (node (node (lf 114910844690577) (lf 175925887434784) (lf 62129722712141) (lf 12483076154)) (node (lf 1319069) (lf 6241787981) (lf 3326245) (lf 1319069)) (node (lf 3288703019) (lf 16443449557) (lf 3457383) (lf 3288703019)) (node (lf 12685090997) (lf 14832738461) (lf 119856968712216) (lf 12685090997))) (node (node (lf 47832447000599) (lf 1630279) (lf 1666395641519685682) (lf 983107)) (node (lf 1876141) (lf 52232238784583) (lf 3424567) (lf 1876141)) (node (lf 3154468903) (lf 118761685926086) (lf 3391859) (lf 3154468903)) (node (lf 1515577) (lf 106994141352965631956762658) (lf 15369207836) (lf 1515577))) (node (node (lf 7969822186296669536392) (lf 1646665) (lf 66528306077785) (lf 133055269191766)) (node (lf 15503646887) (lf 114912858316945) (lf 3195205) (lf 15503646887)) (node (lf 3288670225) (lf 14564270233) (lf 3441021) (lf 3288670225)) (node (lf 1531963) (lf 1612345848116297798) (lf 917539) (lf 1531963)))) (node (node (node (lf 10268844169) (lf 4094124085) (lf 1630362445917470762) (lf 119858981978166)) (node (lf 10738679958) (lf 58829979607051) (lf 3293443) (lf 15435956326)) (node (lf 90067113590792198824411146) (lf 133055538446547) (lf 3359067) (lf 90067113590792198824411146)) (node (lf 133053390684339) (lf 120410617757850) (lf 126453501706256) (lf 133053390684339))) (node (node (lf 936845490254913672) (lf 581699) (lf 130307430383788) (lf 12483166266)) (node (lf 10805813401) (lf 14832738507) (lf 3162411) (lf 10805813401)) (node (lf 7315365933) (lf 52232775721043) (lf 3359083) (lf 7315365933)) (node (lf 31339772796967) (lf 6376054863) (lf 10201464856) (lf 31339772796967))) (node (node (lf 14429659287) (lf 12027664488512367419458) (lf 134156727894226) (lf 15369617486)) (node (lf 30239724216359) (lf 114363102478534) (lf 3391803) (lf 30239724216359)) (node (lf 96768768688294) (lf 1777753) (lf 3252619) (lf 96768768688294)) (node (lf 3825655833) (lf 133056343867619) (lf 133051376877596) (lf 3825655833))) (node (node (lf 50031738724379) (lf 7047094345) (lf 1693419988130267224) (lf 126458467762266)) (node (lf 7046897705) (lf 14027399313) (lf 3342661) (lf 7046897705)) (node (lf 1466419) (lf 52233044189259) (lf 3383707) (lf 1466419)) (node (lf 32439015923739) (lf 127558852821190) (lf 102266258800686) (lf 32439015923739)))) (node (node (node (lf 5033517067) (lf 499757) (lf 130307900137643) (lf 128655075131446)) (node (lf 1310870) (lf 129207314784459) (lf 3482023) (lf 133056611369066)) (node (lf 129204361732267) (lf 6241853525) (lf 3244381) (lf 129204361732267)) (node (lf 4094107701) (lf 6241869853) (lf 9664659472) (lf 4094107701))) (node (node (lf 5570453523) (lf 11953940565911115726914) (lf 1657386792527921232) (lf 14362001475)) (node (lf 352291) (lf 15906513101) (lf 3408175) (lf 352291)) (node (lf 15906218155) (lf 48934106488855) (lf 3285391) (lf 15906218155)) (node (lf 1396146674501730326) (lf 1777873) (lf 95667980976156) (lf 1396146674501730326))) (node (node (lf 1499287) (lf 13893181639) (lf 2007157) (lf 133054732320846)) (node (lf 10846928735012546469922) (lf 1712209) (lf 3350935) (lf 10846928735012546469922)) (node (lf 1450033) (lf 66526426865689) (lf 3449251) (lf 1450033)) (node (lf 8120639541) (lf 860261) (lf 12482723875) (lf 8120639541))) (node (node (lf 14698127515) (lf 13490512009) (lf 7852630109) (lf 14630715482)) (node (lf 15637749927) (lf 63228026200147) (lf 3244363) (lf 15637749927)) (node (lf 63225878454323) (lf 50033349713947) (lf 3506559) (lf 63225878454323)) (node (lf 1414162721943142426) (lf 127008761233574) (lf 119858445107246) (lf 1414162721943142426))))) (node (node (node (node (lf 1161964990027153418) (lf 103366643761306) (lf 66528037642313) (lf 11677859886)) (node (lf 51129505521691) (lf 15638012041) (lf 208914994659388) (lf 917605)) (node (lf 1400875) (lf 120410953392339) (lf 3244369) (lf 1400875)) (node (lf 92487031319405306755432466) (lf 121510733439179) (lf 100065222246416) (lf 92487031319405306755432466))) (node (node (lf 5301985291) (lf 4094042145) (lf 129207784521898) (lf 113262180548666)) (node (lf 2214797329) (lf 1679437) (lf 3227941) (lf 2214797329)) (node (lf 128655344107691) (lf 16443416787) (lf 3342691) (lf 128655344107691)) (node (lf 12685058227) (lf 14832853197) (lf 10201096216) (lf 12685058227))) (node (node (lf 116560313417877) (lf 1876173) (lf 64329148555315) (lf 15704342595)) (node (lf 1482921) (lf 1695823) (lf 3391797) (lf 1482921)) (node (lf 15906218125) (lf 12617996332616565440534) (lf 3482023) (lf 15906218125)) (node (lf 101167352135830) (lf 1859683) (lf 117658213859356) (lf 101167352135830))) (node (node (lf 48930482233367) (lf 14430101703) (lf 66528305913909) (lf 126458199326806)) (node (lf 12282355879) (lf 62127843385361) (lf 3522881) (lf 12282355879)) (node (lf 7583703087) (lf 14564384921) (lf 3375485) (lf 7583703087)) (node (lf 101717040857240) (lf 1941733) (lf 1876003) (lf 101717040857240)))) (node (node (node (lf 1630359) (lf 4094124077) (lf 1925227) (lf 12214362166)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 3187075) (lf 983141)) (node (lf 32438747488267) (lf 119861130461395) (lf 3359063) (lf 32438747488267)) (node (lf 133603213631667) (lf 120960977617098) (lf 117657408552976) (lf 133603213631667))) (node (node (lf 792721505079361672) (lf 175925887369248) (lf 7584194637) (lf 15369453626)) (node (lf 10805780625) (lf 7315529805) (lf 3162407) (lf 10805780625)) (node (lf 4094009387) (lf 16443482325) (lf 3506535) (lf 4094009387)) (node (lf 16443187381) (lf 995415378645057692) (lf 15369175064) (lf 16443187381))) (node (node (lf 47832446984211) (lf 47834058006599) (lf 1666395090623021106) (lf 117661569302606)) (node (lf 1876149) (lf 6375989323) (lf 3473719) (lf 1876149)) (node (lf 1360113478899417126) (lf 118761685926038) (lf 3424627) (lf 1360113478899417126)) (node (lf 3825655861) (lf 106994141370980030466244642) (lf 126454307012636) (lf 3825655861))) (node (node (lf 7969822190145161576584) (lf 5436416071) (lf 66528306077753) (lf 14362280022)) (node (lf 1384489) (lf 14027448521) (lf 3227973) (lf 1384489)) (node (lf 7583703081) (lf 977398781112287384) (lf 3473789) (lf 7583703081)) (node (lf 33539064487979) (lf 1612345848116297766) (lf 16241279011) (lf 33539064487979)))) (node (node (node (lf 352267) (lf 4094124077) (lf 1630362445917274154) (lf 12214640694)) (node (lf 10738679958) (lf 99739700883462732043010058) (lf 3350935) (lf 133056342933606)) (node (lf 90068884478223274941366282) (lf 1744981) (lf 3391835) (lf 90068884478223274941366282)) (node (lf 1482805) (lf 1810525) (lf 128652524994576) (lf 1482805))) (node (node (lf 3422740499) (lf 614467) (lf 62129722695761) (lf 133053390143546)) (node (lf 10805813393) (lf 15906480331) (lf 3244331) (lf 10805813393)) (node (lf 11879686315) (lf 48934106587207) (lf 3391851) (lf 11879686315)) (node (lf 31339772796951) (lf 1810641) (lf 133051108442136) (lf 31339772796951))) (node (node (lf 12282175639) (lf 12027736550504451858498) (lf 134156727894194) (lf 126457662455886)) (node (lf 56628003282983) (lf 13960339658) (lf 3440955) (lf 56628003282983)) (node (lf 11812593834) (lf 66526426882133) (lf 3375481) (lf 11812593834)) (node (lf 8120639543) (lf 133056612303075) (lf 10469965852) (lf 8120639543))) (node (node (lf 50031738707987) (lf 14027399367) (lf 1693419988130267192) (lf 128657491050586)) (node (lf 89464347826477860678582280) (lf 941365585509941392) (lf 3211591) (lf 89464347826477860678582280)) (node (lf 32439284441139) (lf 51133398278219) (lf 3408255) (lf 32439284441139)) (node (lf 1414163272303001642) (lf 127558852821158) (lf 11677491246) (lf 1414163272303001642)))) (node (node (node (lf 94568470151309) (lf 499741) (lf 129207851638955) (lf 12214730806)) (node (lf 1261718) (lf 129207314800843) (lf 3547567) (lf 15704457322)) (node (lf 129205167038635) (lf 7852466261) (lf 3318163) (lf 129205167038635)) (node (lf 7852204085) (lf 6241820701) (lf 85772107743256) (lf 7852204085))) (node (node (lf 46732801122323) (lf 1679561) (lf 1657386792527921200) (lf 14630469699)) (node (lf 417827) (lf 14027432077) (lf 3440943) (lf 417827)) (node (lf 12685025453) (lf 52232641470487) (lf 3375473) (lf 12685025453)) (node (lf 1396146124410372118) (lf 14564335777) (lf 100066027552796) (lf 1396146124410372118))) (node (node (lf 1761431) (lf 127008023060679) (lf 8121131123) (lf 13825409102)) (node (lf 10847144907794660253730) (lf 62127843434573) (lf 3375425) (lf 10847144907794660253730)) (node (lf 3288719405) (lf 66526426767385) (lf 3473785) (lf 3288719405)) (node (lf 8120639529) (lf 893029) (lf 548899) (lf 8120639529))) (node (node (lf 120409073885339) (lf 14564335817) (lf 7852630077) (lf 15435874405)) (node (lf 12416589993) (lf 63228026216531) (lf 3342667) (lf 12416589993)) (node (lf 32439284424723) (lf 12765570287955625001034) (lf 3539327) (lf 32439284424723)) (node (lf 103916399648939) (lf 1908841) (lf 11677769774) (lf 103916399648939))))) (node (node (node (node (lf 1368201) (lf 102816283967642) (lf 66528037642281) (lf 133052584837166)) (node (lf 51131384602653) (lf 1663051) (lf 208914457788476) (lf 1876080)) (node (lf 32438747504683) (lf 133605092925651) (lf 3293521) (lf 32438747504683)) (node (lf 102816619602099) (lf 121510733439131) (lf 102264245534736) (lf 102816619602099))) (node (node (lf 1187857) (lf 3825606689) (lf 1941613) (lf 117660227125306)) (node (lf 10805813401) (lf 5436448843) (lf 3260709) (lf 10805813401)) (node (lf 128655344124075) (lf 14295916693) (lf 3359079) (lf 128655344124075)) (node (lf 12148170901) (lf 14832853149) (lf 113259898847256) (lf 12148170901))) (node (node (lf 1237015) (lf 1876181) (lf 1666395641519816786) (lf 917571)) (node (lf 1876137) (lf 44535523139655) (lf 3359031) (lf 1876137)) (node (lf 1433647) (lf 119311441748119) (lf 3539313) (lf 1433647)) (node (lf 101167352037526) (lf 63229100089443) (lf 119857237147676) (lf 101167352037526))) (node (node (lf 7969714099905612644488) (lf 15503843527) (lf 112434528969722038816768052) (lf 128657222615126)) (node (lf 127005875364007) (lf 12396576851988690042896) (lf 3547567) (lf 127005875364007)) (node (lf 62125695688721) (lf 119311441666201) (lf 3391869) (lf 62125695688721)) (node (lf 101717040758936) (lf 2007269) (lf 15435874339) (lf 101717040758936)))) (node (node (node (lf 1630375) (lf 4094124061) (lf 59930564976683) (lf 113261912113206)) (node (lf 8117414155484147122316) (lf 50033081278475) (lf 3195139) (lf 1876088)) (node (lf 58827831894059) (lf 133055269994707) (lf 3424599) (lf 58827831894059)) (node (lf 102266796671155) (lf 120960977617050) (lf 119856431841296) (lf 102266796671155))) (node (node (lf 936836693155217544) (lf 175925618933792) (lf 7584194605) (lf 126456320278586)) (node (lf 1319065) (lf 7315628109) (lf 3211559) (lf 1319065)) (node (lf 7315234859) (lf 14832803989) (lf 3539303) (lf 7315234859)) (node (lf 16443154581) (lf 6376087639) (lf 126454038577176) (lf 16443154581))) (node (node (lf 1253527) (lf 56630151028807) (lf 134706483585203) (lf 119860592590926)) (node (lf 125356406571176) (lf 12322848423588720623686) (lf 3522871) (lf 125356406571176)) (node (lf 97318524510375) (lf 118761685827734) (lf 3309941) (lf 97318524510375)) (node (lf 66524279136309) (lf 133606435250403) (lf 128653330300956) (lf 66524279136309))) (node (node (lf 1269787) (lf 5973286983) (lf 66528305946681) (lf 14630559834)) (node (lf 3288670247) (lf 14027448465) (lf 3260741) (lf 3288670247)) (node (lf 7583703057) (lf 1794139) (lf 3539325) (lf 7583703057)) (node (lf 33539064487963) (lf 1612345848116068390) (lf 983075) (lf 33539064487963)))) (node (node (node (lf 2885902347) (lf 4094124061) (lf 1630361895557480490) (lf 15369420854)) (node (lf 10738679958) (lf 120410416455883) (lf 3416479) (lf 15436021862)) (node (lf 90068884532266470469812234) (lf 5973385299) (lf 3473755) (lf 90068884532266470469812234)) (node (lf 3825639475) (lf 6241869909) (lf 9664593936) (lf 3825639475))) (node (node (lf 5570224147) (lf 680003) (lf 62129722695729) (lf 12483231802)) (node (lf 10805780625) (lf 13758980237) (lf 3326251) (lf 10805780625)) (node (lf 12684992683) (lf 48934106587159) (lf 3457387) (lf 12684992683)) (node (lf 1396146674501828646) (lf 14832771233) (lf 10201530392) (lf 1396146674501828646))) (node (node (lf 14429659287) (lf 118211393167559) (lf 134156727763122) (lf 128656685744206)) (node (lf 56628540153895) (lf 13960339654) (lf 3473723) (lf 56628540153895)) (node (lf 11812593830) (lf 66526426882121) (lf 3408249) (lf 11812593830)) (node (lf 66524279136297) (lf 1876069) (lf 11677319203) (lf 66524279136297))) (node (node (lf 50031738707979) (lf 14564270279) (lf 1693419988130136120) (lf 14630649946)) (node (lf 11879653543) (lf 1728595) (lf 3293511) (lf 11879653543)) (node (lf 63225610018867) (lf 51133398278171) (lf 3441023) (lf 63225610018867)) (node (lf 1414163272303001626) (lf 1044962122311188646) (lf 113261375242286) (lf 1414163272303001626)))) (node (node (node (lf 112161729937549) (lf 103916332548268) (lf 129758144512202) (lf 133053121708086)) (node (lf 1318945) (lf 119860593524939) (lf 3383707) (lf 16241279088)) (node (lf 129205167055019) (lf 7852499029) (lf 3514795) (lf 129205167055019)) (node (lf 7852236853) (lf 6241755165) (lf 95667712540696) (lf 7852236853))) (node (node (lf 29139004497941) (lf 1745097) (lf 1657386792527724592) (lf 827459)) (node (lf 811043) (lf 15906611405) (lf 3522863) (lf 811043)) (node (lf 11879686285) (lf 12617996333166656897094) (lf 3408241) (lf 11879686285)) (node (lf 101717107957927) (lf 1777825) (lf 102265050841116) (lf 101717107957927))) (node (node (lf 14429905047) (lf 14430052551) (lf 66528306159669) (lf 119861129461846)) (node (lf 127005338443943) (lf 62127843434569) (lf 3408193) (lf 127005338443943)) (node (lf 3288719401) (lf 14564384981) (lf 3539321) (lf 3288719401)) (node (lf 8120639513) (lf 958565) (lf 13825064995) (lf 8120639513))) (node (node (lf 14698373275) (lf 15638077641) (lf 7852499005) (lf 15436914790)) (node (lf 15637815465) (lf 63227757748243) (lf 3359055) (lf 15637815465)) (node (lf 63225878470707) (lf 12765570287955625000986) (lf 83572547584016) (lf 63225878470707)) (node (lf 102816351084699) (lf 66528037642343) (lf 15369355310) (lf 102816351084699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160a352c30b0695 0xd32353c16f02ca 0xfb2227c1c5089e 0x922354c0b9017e) (w 0x1a9c22046ab84fa 0x1abe2b985268d5b 0x156c25e46b189ba 0x15cc26e46b38a52)) (q (w 0xbae17582d48d6b 0x80a272c49d09c9 0x156c2ac46b780de 0x150235dc4e10d73) (w 0x8ba2acc5590ab6 0xf3c1f946bd82de 0xd9e1b382488d7f 0x11ca360c5730971))) (q (q (w 0x15c424446c387fe 0x15cc2aa46c5893e 0x1b262b985708d8f 0x1342365c6af0aa9) (w 0x147425446cd8ae6 0x1b3e11d80c109e2 0x11dc368c6c50aa9 0x11dc35d822e8da7)) (q (w 0x1b5e24d852a8dab 0x1b242aa46d987e2 0x1b6e36886c28d93 0x12e236ec55508e9) (w 0x1b1c26344b98d6a 0x1b7e14e838c8d8f 0x102a370c24b05b1 0xc2c1c646e381f6)))) (q (q (q (w 0xb5c15886aa8dcb 0x1b9e2b9853c8d57 0x47c0ac46e98ae2 0x532376c0e50dd7) (w 0x6340e246ef81b2 0x1bce0b2822e8de3 0x174237ac57b0911 0x92c19f46f7841e)) (q (w 0x1bee027809a8df3 0xb6202bc057069d 0x4040e146ab8d56 0x1ab61ff86ac8dfb) (w 0xb5a37fc0e907f1 0x2c404d470185de 0x13062b084c08e07 0x60e06081830942))) (q (q (w 0x6da382c05f0139 0xcac229470783aa 0x8a2384c307069a 0x6b4234470b8422) (w 0x118c10984828e1b 0x584203843c8e1f 0x10ec373852682c3 0x15662ac843c8e23)) (q (w 0x82435b471388f2 0x1c5636684dc8d6f 0x146c38bc55309d9 0xfd21d0c3a10476) (w 0x14c04d451b81ce 0x14402986108e33 0x127c2b2471b812e 0x140e28f85028e3b))))) (q (q (q (q (w 0x137a265c4990995 0x8b438fc5670ad2 0x1c8e2b985128e43 0x1592392c56909a5) (w 0xbb412447278e46 0x1cae13182d28e53 0x1222394c3a50e51 0xd841b3472d8aee)) (q (w 0xec41d9865e86c3 0x1cbe174824886cf 0x1cc630883af0c25 0x1cce33183af0ce1) (w 0x11da263c573098d 0x131c26e47358d76 0x143a39cc1bb0e6f 0x15cc286450f8ab6))) (q (q (w 0x1cf62a285788e77 0x19b225fc49d097d 0x72239fc61103aa 0x15a42b3474181ce) (w 0x61424884c28e87 0x198c0674185894e 0x129e274823a8923 0x125606084950955)) (q (w 0xf84255c3e708a9 0x1d1603f809c8987 0x26a3a3c11f0845 0xf3c210474980be) (w 0x1d3607381568e97 0x14523a7c57309fd 0x98c16b47518ad2 0x1d5612b82d68ea7)))) (q (q (q (w 0x126624c852907dd 0x5623abc2e905a9 0x1ad42b8475981ce 0x87435ac489045a) (w 0x18bc10785cc8eb7 0x1d7e10e85ba8ebb 0xfba3b0c21d0b9d 0x69c022476387fe)) (q (w 0xf841f384528ecb 0x15ee28f857a8ecf 0x14ca3b4c49b0a85 0x1db62aa876b8ae6) (w 0x7e23b7c26705ad 0x7923b8c217021e 0x8ba0f2c1e7018a 0x156c2a641e782c6))) (q (q (w 0x14ce37385328a9b 0x15223b6c76d08e9 0x1dd626e87738ae6 0x8aa3bbc26505ad) (w 0x1dee24287798e3e 0x364339477d843a 0x1dac2b2477f8c26 0x1e0e18282488f03)) (q (w 0x4143c2c1730401 0x1c7638e85488f0f 0x1e260d181ab0405 0x12043c5c7430aad) (w 0x1fc04c478d88ea 0x8ac38a81f68f1f 0x1e4e2b0848a8f23 0x1e5606080050942)))))) (q (q (q (q (q (w 0x6e23cbc5690a95 0x155426484770672 0x15242a5849f092e 0x6e436384768673) (w 0xce4225833d0666 0xce60ea869c8667 0x1219ec1730381 0x14fa245c48d0916)) (q (w 0x3416b448d8e86 0x132622e844a892f 0x15260dd86c708f1 0x16da2a5c1350249) (w 0x7e2363c1d303aa 0x84411587158e2a 0x1e6e0ea85f08f33 0x13623cec07f071d))) (q (q (w 0x3641f8449d893a 0xf4e1f083d287e3 0x13323cfc6cd0ac9 0x109c21047a18936) (w 0x134408281f88f47 0xcca268c49f02b2 0x754117433388ba 0x1e9e1ff84788f4b)) (q (w 0x138a27fc6e709fd 0x4140ac449b8936 0x1ea600781568dcf 0x5523c8c20f0f21) (w 0x126c2a147ab823e 0x150e21f822f0937 0x11323d6c05d0135 0x1cdc0dc47af82fe)))) (q (q (q (w 0x151429b47b18456 0x5523dac4d70f67 0x55209ec137027a 0x1e8429547b781ee) (w 0x1ee60bf81f68f43 0x104a29ac5690a69 0x7d23dac1f90f6a 0x158428447bb893a)) (q (w 0xc0c3dec4e90a13 0x158427c47bf8476 0x13e611d829509d2 0x11e2394c3a30e51) (w 0x58c2cb47c187fa 0x51c0b287c38c0a 0x1f0e35387c28f8b 0x10f23e3c429090d))) (q (q (w 0xf0416b47c98d4e 0x1f36005809c8f97 0x14a23e7c429087d 0xe941c847d18ab6) (w 0x1f561d282488fa7 0xd423ebc3a50719 0x1f6e00587d9801e 0x26a3eec3290491)) (q (w 0x3c1a747df8782 0x1f8e1dc80988fc3 0x5c23f2c3490139 0xd8c12447e78192) (w 0x9941a847e986be 0x1fb61df80968fd7 0x9223f7c0c303d1 0xe8c3ea47f18646))))) (q (q (q (q (w 0x1fd61ac84768fe7 0x6ea3fbc2d10695 0x1cba3d0c3ef0f42 0xec4338472f85da) (w 0x159424347f98ca6 0x1e4c274449f893e 0x1e523c9c23b000a 0x19ea3fdc17502fa)) (q (w 0x183a3fec65d0762 0x16aa3ffc6130762 0x1152400c5a70762 0x6340e44803878a) (w 0x193c1d7864c900b 0xecc329436786ce 0x63410348078cc6 0x118c23086ce9013))) (q (q (w 0x195c1d986669017 0x16341d9858a901b 0x17dc1d985f8901f 0x19a41d986589023) (w 0x189c1d786289027 0x19941d78672902b 0x17e41d785fa902f 0x16a41d785aa9033)) (q (w 0x17c40e9859e9037 0x74c06c85ae903b 0x20760dc81bd103a 0x207e33483af0ced) (w 0xf42410c0b10131 0xc2c1a643d187c2 0x15e1b080569047 0xe3c1b0c32d08a5)))) (q (q (q (w 0xa7416948258612 0x180412885f70e5e 0x209e12585ff079e 0x1f0a0c2c1850181) (w 0xe3a414c15b02aa 0x1162415c3930566 0x1174369482d831a 0x20c63a88574905f)) (q (w 0x1e4a419c48906fa 0xe32144c289051e 0x874115428f8542 0x1cd639a822a8f27) (w 0x113241ac07f0405 0x144a0f9c41703e6 0x104224fc37d093e 0x1c5c28245138852))) (q (q (w 0x9c418b82e70476 0xdac1b482488a0b 0x14dc2a285168e2f 0x1ede3db81588a6f) (w 0xb5241bc5750911 0x77c23c4839850e 0x2b404d483b8b3e 0xbaa41ec04f015b)) (q (w 0x5b421e42eb852e 0x12a40608401107f 0x86c11d84f10a3a 0x1204243831d033e) (w 0x1152200c53d0aca 0x6741154841831a 0x16c04e419d8432 0x120a422c07f1087))))))) (q (q (q (q (q (q (w 0x2620cec219033a 0x2126054884780f2 0x20fa425c09f108d 0x1ec04c483f880e) (w 0x213e02980ac909b 0x1442049c0470125 0x71a2bdc4890af6 0x15d20f0c0e103c2)) (q (w 0x12242b3c5670ad2 0x8ea429c48110a3 0x1a42cf44f389e6 0x215e2b2848290ab) (w 0xfcc42cc00f07e9 0x2176061840b10b7 0x90c1e7885f8866 0x122439e852a90c3))) (q (q (w 0x18141ff852b87d6 0x218e02c859e8e7b 0xffc1f586cb08f1 0x121a365c6010c0a) (w 0x15e4244471f8e3e 0x18022a2c5450af3 0x1c441f5473d8e7a 0x219604f80968e23)) (q (w 0x121a433c51f0a21 0x16ea434c4890ace 0xf14295486b8736 0x10cc1ff813b084a) (w 0x21b612185ff0c0a 0x1002437c5f70762 0x160c05b83c3072a 0x10ec16d82e105ba)))) (q (q (q (w 0xfac29385730a7a 0x17f42eb85f507fe 0x12742be452786a6 0xf0a0fdc48903f6) (w 0x27c04c4871815e 0x21d627384ce90e7 0x21de24481b90afa 0xd3243cc09f0135)) (q (w 0x1fa243dc34b001a 0x21f643d82430bfe 0x21b2374c6e90911 0x21ba370c6090dc2) (w 0x182437085f704a2 0x2064300887d0bf2 0x20da370c5fb10fa 0x1b6c302486d8ad2))) (q (q (w 0x1b2423a486f8c02 0x120a364c79b0912 0x8442b3c4890ace 0xffc364818d0be6) (w 0x182440c887d8c0a 0x116422d832b10f6 0x109c370841908a6 0xb542fb46e18c02)) (q (w 0x1b841d1838c90ff 0x1824408887c9103 0x116422d832b10f6 0x220420c829d08a6) (w 0x106630084270dc2 0x482370c00d0139 0x8042f9487d83fe 0x17fc43084189103))))) (q (q (q (q (w 0x218600681c68833 0x17fc441c1a908d1 0x9441a685f8910b 0x14a423c83eb06a6) (w 0x11c2b9855b0aaa 0x122443b85710aee 0x221e1ff85f10f36 0x1bc2dd80a90119)) (q (w 0x121c0fb86a70736 0x14f42b284d9087a 0x15c42be857309ce 0x17cc10f82110912) (w 0xffc4438189031a 0x221422983c50c12 0x180430282c102e6 0x10c416a85f70762))) (q (q (w 0x92415a82bf0576 0x23621384190bfe 0x2a61ff845b0d91 0x70c10fc00b0389) (w 0x182438680a90583 0x17dc1d8808d08ae 0x181415d82b505aa 0x17fc20c82490c02)) (q (w 0x2341c685fa811b 0x106412482bf056a 0x220c22c408d8bfe 0x1b261e780a988a6) (w 0x2362ff8419011a 0x106610482111101 0x11e2440c07b0b75 0x17c40ec86d18da2)))) (q (q (q (w 0x22161df809a9107 0x2dc2cf4347868e 0x222635381df110f 0x14f42aa843d08f2) (w 0x100405a886a9117 0x10ec21e82710d4e 0x15c42b9853d1116 0xec41a383c30912)) (q (w 0xc2c2fd82d50bee 0xffc2fe85d70bea 0xd1e15286010c0a 0x8ec290856109d1) (w 0xb7c23083cd10d7 0x14b421d86c307d6 0x15cc28f853d0aaa 0xffc19f850d0a22))) (q (q (w 0xf34388450d84a2 0x160c28e82e10a46 0x8ec2cf80b709e2 0xd5c1aa83590786) (w 0x2044128850d06a6 0xd1c2fc82d50bee 0xa9415a82bf0576 0x110c2fe85d70bea)) (q (w 0x23417b8427081a 0x1804304860507fe 0xe6c05585ba868f 0x206416a82871066) (w 0x17ec1e182f7060e 0x92419083230612 0x14362ff8347011a 0x144619f873b1115)))))) (q (q (q (q (q (w 0x10941cd8287093d 0x2cc1e285bb0ebe 0xd5c1ac859f0a4e 0x14342fb82510a22) (w 0xffc1e184330276 0xc1c40c85f90c0a 0xc8419183090bf6 0x18241a385ff0492)) (q (w 0x109c04682f70c02 0x1446374843a8a1b 0x109c30283ff05b6 0xc2418388190a1a) (w 0x2342ff83470492 0xfaa1a3c6010c12 0x2dc2c1450d87fe 0x14b607e81c68a4f))) (q (q (w 0x722388c2870849 0x38c1fa488d801a 0x224613483f2911f 0x10c4212887d0721) (w 0xc2412482b5057e 0x13b411d4431879e 0x21f61fe885a89db 0xfea449c26707f5)) (q (w 0x134a371c3f30dc6 0x21b60fc84d390da 0x9a41b7830d0119 0xd1c2ff83cf0dc6) (w 0x2254121885e912b 0x217e1a385ff079e 0x11a4062840b10b1 0x17ec184843108aa)))) (q (q (q (w 0x2342ff86e310be 0xb52046c347079e 0x10c639783478532 0xa6c3eb48598492) (w 0x8ea42fc5fb0faf 0x77c2cf44f189e2 0x1d5e14c8756912b 0xf1430481df0d95)) (q (w 0x220a365c5ff0152 0x1b2c125835100be 0x181430483ff0762 0xd942cf885f0c02) (w 0x1d5c2fb887b06a6 0x14aa365c5ff0492 0xebc42c85f704a2 0x1804302860907fe))) (q (q (w 0x17e42ff80a9078a 0x17fc124885f0d96 0x77c050822a8a57 0x217e04f87ac8d97) (w 0x14623dec7bd0475 0x151428045198a3e 0x147e1af887a8a03 0xcec23c45459022)) (q (w 0x220e2f8879b0372 0x16ec055805b012d 0x8440fb806f00e6 0x1364441818d0be6) (w 0x15cc2738555099e 0xffc24485710afa 0x5cc300873d0c0a 0x136605386fa899f))))) (q (q (q (q (w 0x115c2fc84cf0c11 0x107a273c453078a 0x2bc04d4883853e 0x120244cc051112f) (w 0x8ec44dc42d0732 0x15cc2b0856509d2 0xf341ab85710a42 0x17d4267886f0912)) (q (w 0x103422185fd0bae 0x14404d44cf8c0a 0x1e6c06881c289d3 0x14a423a83ed0396) (w 0x15dc2b9855b0aaa 0x11641e284890ae2 0xc5430283ff099e 0x14ac22d86010c12))) (q (q (w 0x7da273c5f909ce 0xf1439e44d389a6 0x14aa2bbc4530a53 0x218a273c4e70a3e) (w 0x15da431c79b03be 0xe8c36f85f704a2 0x182429585778c02 0x22762fc84e70bf6)) (q (w 0xb6c17085270785 0x140628082ce8a4f 0xb841e180b10b05 0x944302850105b6) (w 0x1b7c14385f70c02 0x14ac44e832d071a 0x14062fc84e70bf6 0x17e4280832b0aed)))) (q (q (q (w 0x139c2fd86090a56 0x1b7a273c52b0a3e 0x15de40c85018746 0x14ac27385450a3e) (w 0x1224418837e89cf 0x7fc42e81208a3f 0x1b8c133829f071e 0x11642298243065a)) (q (w 0x7f409b8120865b 0x2a42ff832c83fb 0x1d2c1e7841f0bfe 0xd2a196c08d09ce) (w 0x77c39a44e784c6 0x22c05a87c88a57 0x1bc26785bb08f6 0x14541be83830736))) (q (q (w 0x15d42b985690a7a 0x18241ff84890ae2 0x107c14381fd0c0a 0xbdc04684510842) (w 0xc9c18a85fb0c02 0xcb42ff82490646 0x145639e8608899f 0x1ab22a2c60104a2)) (q (w 0x14f416b82db05de 0x15c439e85730496 0x17dc30284890c12 0x206430085f90a8a) (w 0xc942678455078a 0x17e419685ff0492 0xf9c38644cf9032 0x11a61f384688a8b)))))))) (q (q (q (q (q (q (q (w 0x10ca205c3e30815 0x2ec08a443387ca 0x9561198254822b 0x45a14ac2350529) (w 0xf6c20441178176 0x119e1ef84668813 0x36a0c0c0bd0301 0x8dc18140db8172)) (q (w 0x44e05d81128607 0x94a06ec0b901b9 0x2fc1e542538466 0xf2605f83c88797) (w 0x7821e6c0bf0799 0x2f40c141e180aa 0x141611b85048307 0x12144c2350511))) (q (q (w 0x123c00244938926 0x123e25080c0800b 0x302250c4a30181 0x12a406044a3894a) (w 0x3d625880f48183 0x8ea0d0c4c50341 0x13bc11d44a589d6 0x12262be84888477)) (q (w 0x3d20d0c5690341 0x158429040f58ab6 0x12b62b084ac8953 0x12258c5610965) (w 0x158c25040058ac6 0x12962b184a48943 0x13b2251c5530945 0x14ec11d44b38aa6)))) (q (q (q (w 0x131628e84f68477 0x124a275c51d0a0d 0x147427844938a3a 0x12de26d84b689db) (w 0xf221e5c2390795 0x8e41e643c98472 0xf2e1ec83ca879b 0xf321e4c3d90791)) (q (w 0xf841ea43cd87b2 0xc1c18484ce87ab 0x133e2ff832d0492 0x136e1ab835509d9) (w 0x143c29184ef867e 0x182439e872d079a 0x103422185f50bfa 0xcb426782a505ee))) (q (q (w 0x17e442c85f704a2 0x90c30085ff1032 0x1d5c2fb44f1899e 0xbc435644f78762) (w 0x69c021450785b6 0x1bc2dd80b3011e 0xe0c0fe83c30736 0xa1c15b82b306fa)) (q (w 0xbdc228841f0842 0xa22021c4f70486 0xdf41bf85bb00e2 0x175c2fe83950756) (w 0x11f423f840080e3 0x1c41e1809f0456 0x218c23c8475063a 0x1cf4125824f069e))))) (q (q (q (q (w 0x17f40218455078a 0xa9417b85d70bea 0x20dc3a886c507fe 0x1cb435c848909ca) (w 0x13dc2bc87690a0e 0x20ea038c6010c0a 0xb4a047c35306ca 0xa6439e81a78496)) (q (w 0x1c422a85f7078a 0x1cb435c808f0086 0x15e43b4850707fe 0x180441b87510c0a) (w 0x113c3cd404389ee 0x116c2a2847510c6 0x1cb435c808f0086 0x1804302860907fe))) (q (q (w 0xcb427b808d0486 0x10e2fd84f1099e 0xa6c20f83c50a29 0x216420f88271022) (w 0x10c185829b0bf2 0x90c196808d0bfe 0x99c3714043899e 0x1c61248309053e)) (q (w 0x1b8c047c2690619 0x17fc03882430536 0x2341e7841f065a 0x2bc2cf40438086) (w 0xffc214843a80e3 0x181430480430c06 0x120c110847483fb 0x1da43a18555087a)))) (q (q (q (w 0x93e2bc88370d8a 0x17c42af88751039 0x218c02f805308ea 0x93c40c8709008e) (w 0x5cc22d83ff0852 0x116422986050c12 0x17fc124860107a2 0x7f215bc0430c06)) (q (w 0xb6c30085790ed2 0xd6444386a683fb 0xf0c3b4888b087a 0xffc0fe85790d8a) (w 0x206430286090852 0xc8c18383210bf2 0x10c3018601056e 0x120a0fec5ff0492))) (q (q (w 0x17cc10881f70f3e 0x116c302842900fe 0x1164229806f02e6 0x9240fe8309104a) (w 0x10c30183d10bfe 0xade107822a83fb 0x1b3a227c1df0f25 0x77c11744cf84e2)) (q (w 0x80c09b812289e3 0x1b1426e44f7840e 0x121435b837e8a2b 0x1b1441b85650ea2) (w 0x1486374843e8a3b 0x71a0f8c1f10829 0x72c3cd886301a2 0x9c4136847907de)))))) (q (q (q (q (q (w 0x5b424a830d09e6 0x118421d843d02d2 0x14f42aa86d708c6 0x17f43628579049e) (w 0x14ee1ff85d70bea 0x20642fb82e90eed 0x2a4214853b0762 0x17fc2fd86050c12)) (q (w 0x10c301860107a2 0x14ee0fe82a50486 0xba428388110dd1 0x5a40b680c08aa7) (w 0x222c231843d09b6 0x17f4362824f0a7a 0xb522adc5d70bea 0xd4c19f4297852e))) (q (q (w 0x1bd42ad88670786 0xa5c2fb881104a2 0xc2c1ff85f90aa6 0x1814304842905ee) (w 0xa9429d83a50152 0xf442ff81fd0486 0x7f602186030c02 0x22a29dc06f0131)) (q (w 0xc8c1b0455380f2 0x1154192845886c3 0x144c3d98578864b 0x17ea2b0c6030c0a) (w 0x20441d88307051e 0xc1c40c45638bee 0x1e0428945698612 0x1d7c1e2828d090e)))) (q (q (q (w 0xe8c1d483610bf6 0x93a2b8c429072a 0x114c42d845b07fa 0x10a43048561078a) (w 0x17ec14686050c06 0x18142fb8571051e 0x180c0fe85ff0492 0xf142b045738086)) (q (w 0x10f438188288aeb 0x1b14061853d0246 0x216c00683fd0816 0x17ec14685750dc6) (w 0x17dc21485ff0612 0x10c30181fd0c0a 0x15ce2ff82490ae6 0xea42bec75f10d1))) (q (q (w 0x1a9c21f46b7872a 0x1c3616d82ef0e13 0x10a4362853d1072 0x86c24a47578c0a) (w 0x93c24184070f03 0x114c0ce852508b6 0x175c2fe83c50796 0x1b142b284dd0886)) (q (w 0x6743ab8560833b 0x14f438683c3013e 0x1adc30483e90d8a 0x67630186050852) (w 0x114c1e288390ac1 0x6760ce83bb0656 0x8aa35bc26705b1 0x156c20c848308da))))) (q (q (q (q (w 0x15d4209828b020a 0x181421483c508a2 0x1ecc362856509ba 0xa2e04f86030af2) (w 0x156e353875f0459 0xd642cf80b70166 0xa2c371824b067e 0x143c38683c3013e)) (q (w 0x1b1439684dd0a7a 0xc1c19085fb0bf2 0x67417b83090646 0x17fc12481fd0ae6) (w 0x10c30184290c12 0x15c42b1419d8c0a 0x2062145c6030bee 0x158e19483a309ce))) (q (q (w 0xf1438685330a25 0xa1c13386e305ae 0x7f42ff8819071a 0x181402186030852) (w 0x14cc1af84e68a67 0x6742b4828b0ac6 0x9240fe80430c0a 0x3404d419d8bfe)) (q (w 0xb3c12586e28517 0x1bd42b08503078a 0x126c11645338bfe 0x101436745638422) (w 0x1da421f4569880e 0x92c1e286e28ae3 0x1d3c3b582cf0822 0xbc4353843f0a7a)))) (q (q (q (w 0xf14208457385b6 0xbdc2b280a90ed6 0xeac3af849f090e 0x127e12185ff072a) (w 0x1a9c0ef82e10a85 0x2cc05a859f0b06 0x1a9c1164543813e 0x121c2b780b109ca)) (q (w 0x150c2dd875f0736 0x15cc24f83c3013e 0xa3430286090852 0x180c0ce81fd0bfe) (w 0xeac2be449f8086 0xe6c4344543872a 0x8ba2b9c5bb0ebe 0x1a9c0ef857d8a2a))) (q (q (w 0x1d3e05980b50b3e 0xf0c04f86090ae6 0xba430284290a86 0x180c0ce849f0bee) (w 0xf1443e449f8086 0x15ce07581c68a87 0x21fa246c48d0905 0x1be23abc287051a)) (q (w 0xf1405486e305ee 0x219c3ab85130f3f 0x17e441b86f50a6a 0x17da3abc6050bfe) (w 0x1cae143828d0e56 0xe0a3e4c05d0fd9 0xf1417b85130a6e 0x9a402e86e306a2))))))) (q (q (q (q (q (q (w 0x18142ff87c900de 0x180c0fe83bb0e56 0x7f41dd87570086 0x127c1a9819d0486) (w 0x11e224fc0430c06 0xfe229bc22f0d76 0x1bc049472b81a2 0x1d5e08586ce8127)) (q (w 0x21a23e4c1731005 0x1fb630186050852 0x1a9c290c4290a41 0x180c16d82f10c0a) (w 0xa52401c19d0086 0x104414ac4130036 0x13f427983cb05be 0x5a421d84950a4a))) (q (q (w 0x7740ed839d08da 0x1e4c2438483045a 0x17d42fe85bb0ebe 0x120a27ec4290bae) (w 0x10640b681691016 0x104c1638105087e 0xf14228824d0822 0x92c16986e30bee)) (q (w 0x17fc1c682f7067e 0x18242eb85f50bfa 0x1582126c6050852 0x17fc12682870f3e) (w 0x20dc3a185350bf2 0x1bd443386c50a7a 0x2cc27e424d8c06 0xd641e1859f013e)))) (q (q (q (w 0x137429e824d06a6 0x20dc36285350e86 0x7f41f484430bf2 0x17ec1d282a50486) (w 0x200c304819d093e 0x93602186030c0a 0x16ec108807d0be5 0x2202163c7930456)) (q (w 0xb1e0ef82c70142 0xe3405482870ae9 0x10c2ff824d0616 0x127c2fd83a50486) (w 0xac41c64043833a 0x17dc1748752849b 0x127e2fd88190762 0xba41c6830b1021))) (q (q (w 0x204227ec3a50562 0x9a41a84297852e 0xa5c185805d0ea7 0x674021849f09fa) (w 0xc04144404383fa 0x6761d8837f0702 0x1a20fec24b059d 0x2144242428980a2)) (q (w 0xe54180c75f052f 0x924303845d0752 0x206224fc0430bfe 0xc8c194849f10f6) (w 0xca62ff82490746 0xdfa24fc4e50455 0xca430444fd8e4e 0x92c02383448653))))) (q (q (q (q (w 0x1bc1e286e3012e 0x17fc17e837f088e 0x1e7e28a822a8e4f 0x85c03984fd0909) (w 0x1c8c3b9872689fb 0xb3a393c5650e76 0x112a27fc43b09fe 0x20dc28e879702e6)) (q (w 0x4ec38884fe8a3b 0x94444184270866 0x181430083d307fe 0x92c27744ff8bee) (w 0xf141e486e30a46 0x1bd43cb8867088e 0x1212277c3e9106e 0x11741cd821d0e4e))) (q (q (w 0x159444d47118c12 0x17fc27f86c509de 0x18141b785f50bfa 0x181c22e82fd081a) (w 0x13fe16d86090086 0x18042b687690d59 0xe6c10e8711090a 0x1c46304845d0c0a)) (q (w 0x8242cf80410115 0x1c9e117822d03be 0xa1c1e28427083d 0x1d0c1be84470902) (w 0x137426f87230ee6 0x84403c85f29007 0x1e6a393c22d0e4e 0x17cc38581cb0512)))) (q (q (q (w 0x2942cf8041108e 0xf0c17785830e4e 0x1a9c38885bb0a2a 0xf0c16d84ff05de) (w 0x181419485ff0492 0x13fe30480430c0e 0x1a9c11881df00e1 0x1d7c1cd80b11006)) (q (w 0x13fc04f80ab0b76 0x181c30482fd08ba 0x1212038c6050086 0x11741cd821d0e42) (w 0xdd40fe834a89ff 0x106424141fd85ee 0x220c21384330276 0x112c2238173078a))) (q (q (w 0x15a423a441986de 0x218c10c821b085a 0x7f41a684850902 0x1e5c281841905ee) (w 0x20dc37a85550aca 0x17d42fe85f70d8a 0x17fc12483150bae 0x10c303845d0c0a)) (q (w 0x7f619483c305b6 0x10ca18ac0a309fd 0x1c8621287118276 0xb441e98727883e) (w 0x2152273c34b09ce 0x200e0e5886303be 0x1c2c10485530be5 0xc9c40185150452)))))) (q (q (q (q (q (w 0x1a9c18a85bb09ce 0xf0c0fe82ef0b06 0x181419485ff0492 0x10c30380710bf2) (w 0x113c2cf40718c12 0x1a9c2b780b709ca 0xe6c10e84ff090a 0x16ea0fec09f08ba)) (q (w 0x1c404f81fd0e9e 0x181402186070c12 0x113e371860080e3 0xff41ff885b0c01) (w 0x117430284e7849e 0x13fe30480430c0e 0x13fa299c28d0a65 0x1814214804307aa))) (q (q (w 0x26a038c0710c06 0x154e1a084ff808e 0x154a3a7c1df105d 0x117423b85550e76) (w 0x167c1a9860903be 0xd7c2fc82fd06d2 0x181c2ff824900e2 0x1c603883bf0086)) (q (w 0x150e223854308e5 0xb1a2a9c05b0135 0x1540e248038a2a 0x20bc0e5879b1017) (w 0x111c224833502e6 0x94430086e3078a 0x200c167859f0496 0x17fc1c6838f050e)))) (q (q (q (w 0x140c396854d08ba 0x19a40ec6090dea 0x5fc00985f100aa 0x180a009c07d0be6) (w 0x120c2138429083e 0x4e1c580130ebe 0x17fc1258251089d 0xe44009859e80cf)) (q (w 0xb3c19f828706b2 0x112c22383c500ce 0x140c40e82f7064e 0x1bd42b2850f0a9a) (w 0x17dc17a86c50e5a 0x117430285ff0492 0x1802009c2db0c12 0xf542b086e3078e))) (q (q (w 0xa1c033c2d10c06 0x181c2ff838d0dbe 0x207600682d8889f 0x19a418c38b0fbe) (w 0x181c2ff8287053a 0x19c418839080cf 0x10c3038013089e 0x1c42fd83290786)) (q (w 0x19e182887a8027 0x16ec3c988890eb5 0x182436284dd0156 0xb52227c09f0c0a) (w 0x10a42b348398716 0x113c00945678c06 0x17fc12480670bf2 0xe3a009c0710bf6))))) (q (q (q (q (w 0xc841b4859f1006 0x92403885fb0026 0x4e30483290bfe 0x16ea038c0af0e31) (w 0x18143d680ab03fa 0x167a0fec5fb1032 0x1da4163870d10e2 0x120c2b7856d09ca)) (q (w 0x1ec301875f0852 0x113e408838f0aee 0x15de1e188310131 0xf0416b88390dc1) (w 0x204422e844f0aee 0x181c0fe80670c0a 0x7f624b809a80cf 0xd7c40883bb077e))) (q (q (w 0x924021801300ce 0x4e30483290bfe 0x1b3a033c39b09f9 0x1cd2194c42f085a) (w 0x14aa227c1df0422 0xbf42fc44fd843a 0x15de14e87268a57 0x8bc367c49b0881)) (q (w 0x1b3e367822c8dc3 0x2cc35384f10b3d 0x150a278c0b5013e 0x21bc396854d0d72) (w 0x1c3614688328a87 0x25238cc0530699 0xbdc1be409580de 0x20c6082874a8e4f)))) (q (q (q (w 0x101c22080f108e9 0x20ee21484809067 0xb3a42ac3110695 0xf3c20f425584aa) (w 0x21a602c834e90bb 0x21c615582a9059d 0x10bc21f81310905 0xf2422481970182)) (q (w 0x11cc20284ed0a46 0x153422e882f1066 0x20dc3a1872d0d72 0xc0a0cbc5790ed2) (w 0x21fe22484470076 0x10423a9c0610ea5 0x21ea440c2af0552 0x125429848898616))) (q (q (w 0x1b2411f832c8a63 0x1ef443f432d8bfe 0x20ee22e883a8f7b 0x10ca445c07f012d) (w 0x1094046813b047a 0x1afa046c3cf10ba 0xfd244dc24b07fa 0xd3a13cc3fb04f2)) (q (w 0x6940c8489d84d2 0xd3a0c8c207040a 0x97c12441a584be 0x227e26e822e84bf) (w 0x2286121830f0fad 0xff41fc80eb0f35 0x117443786d308e6 0x1e6e304872d0d72))))))))) (q (q (q (q (q (q (q (q (w 0x125421682150905 0x5ec291852509b6 0xcd4223844b0792 0x149c167883304a2) (w 0x17f41a983590b3e 0x85622e85d70bea 0x85443782610f35 0x1ae43a185030ed2)) (q (w 0x20dc37a85790a9a 0xe3414386050e5a 0x1034304845d0bf2 0x85c14b42158026) (w 0x11741ca83a70b76 0xc3c10a42618c12 0x2284009823f04c2 0x141c1e142158c0e))) (q (q (w 0x150c27783530c02 0x181405585790ed2 0x17f42ff8013054a 0x1034304845d0bea) (w 0x9862fc85fb05fa 0x20dc2a687430831 0xb14130823d0e5a 0x17e42fd82fd08ba)) (q (w 0x19c130c5bb0c12 0x17e42fd82fd08ba 0x7bc24240678c12 0x1d443a1844b06fe) (w 0x7be39688370a9a 0x17ec17e8067072a 0x181c22e85f9042a 0x84424140678c12)))) (q (q (q (w 0x181c22e86050852 0x180c41b87430c12 0xcfa033c5f300ce 0xc6443784731136) (w 0x121421683a106aa 0x9ac2fa85fd0906 0x180210ac6050086 0xa9612883fd07e6)) (q (w 0x21c421d824b104e 0x17f423d83a105ba 0x10c135823f0bea 0x77438544ef86de) (w 0x10dc23a454382da 0x12540ed82290f37 0x10bc216839d09e6 0x17f42418485042a))) (q (q (w 0x10c13585d70bea 0x11b421e42158c0a 0x13cc24a81690e16 0xca424384ef073e) (w 0x150c10a846308c2 0x1d0c28187690422 0x15e4272850f0d72 0x122439688370dea)) (q (w 0x175c2fa85fd0c0a 0x10c13585f90c12 0x92c152421586de 0x2204438843b078a) (w 0x21411642a585ba 0x1254085816903f2 0xc7c15283a109e6 0x8442a187ed0906))))) (q (q (q (q (w 0x1da430284290e1e 0x127429a87430a06 0x20dc37a857909ca 0x17f410a86030912) (w 0x17e430485d70bea 0x19c1b7804304d6 0x94439e40858be6 0x84435a42158c02)) (q (w 0x13be17b80a8854b 0x23419682870e4d 0x4a40778494865b 0x109c219870f087a) (w 0xf341f785251106 0x85412883ff078a 0x17f4206832d0c02 0x17e430482c50bae))) (q (q (w 0x10c11e84430be6 0x1f4404285fb00ce 0x20dc3a187510e5a 0x1c9e30285790ed2) (w 0xa3421481f10701 0x17cc39386030fda 0x14d43a880850bf6 0x2320f8c605106e)) (q (w 0x10341e68215053e 0x110c2fc8609058a 0xe5c2768523047a 0x7c41cc85f50bfa) (w 0x10c13580850bf6 0x42c060472780ce 0xa34214870f082a 0x175c2a187270c06)))) (q (q (q (w 0x122427285f30c12 0x181441b87430a6a 0x17d42fe839709da 0x2142fd81f10732) (w 0x19e033804304d6 0xcfa042c3c509dd 0x10a427341f184a2 0x181c22e860307aa)) (q (w 0xe541cd826089cf 0x22842fd82fd0a3a 0x19c2fc801309ce 0x1824303845d0c0a) (w 0x139e44a882e84c3 0xb3a277c35306d6 0xe340cb8287066a 0xf1422382f705f2))) (q (q (w 0x10fc1f98429085a 0x9d435686a70c02 0x17f416d82f304fe 0x15342fc85d70bea) (w 0x1da437a85030e5a 0x65e304845d0af2 0x2dc2dd86a70eb5 0x1d3a05bc09f0166)) (q (w 0x65c1e142f986b2 0xbe42cf80b709de 0x12120cbc6090bf2 0x65c1ca83a70ebe) (w 0x117430288370e86 0x65e13086090c0e 0xf0c21482f30e11 0x10641ca86030a4e)))))) (q (q (q (q (q (w 0x65c2fd82fd0a3a 0x13bc17c859f016e 0x181c22e8261047a 0x19c2fc8609058a) (w 0x20dc3a1872d0a9a 0x2de30285790ed2 0x65e2dd875f0d95 0x160c2dd80a30ab5)) (q (w 0x9840cb888684c3 0x158425483ca84c3 0x180c10d828d091e 0x1804194832d090e) (w 0xffc203846308c2 0x167c0ef84790da6 0x17d42fe835306d6 0x1cb435c86090bae))) (q (q (w 0x181441b87430ea2 0xbe6021826b0886 0xfca19ac4290c05 0xa1c30086bf0aea) (w 0xb1c23c839107fe 0x9dc140859f03be 0x10c302835306d6 0x10fc35f8334858f)) (q (w 0x9d435686a70c02 0x10c16d82f304fe 0x8a40b480c0866b 0x11fc203846309da) (w 0x11e43698399072e 0x167c2fd81df05f2 0xf0c1a9836b058e 0x18242eb85f50bfa)))) (q (q (q (w 0x1cb435c848909ca 0xb1e021826b0c0a 0x77417cc16d0451 0x121423184610652) (w 0x2142894419890e 0x20dc29a828d0e1a 0x220c08e8432810b 0x85414f83c5084a)) (q (w 0x17ec0428603065a 0xe5420c875f074e 0x175c2fa85fd0bfe 0x13942fc8609058a) (w 0x20dc3a187510912 0x8fc11e80670c0a 0x19e05b804304d6 0xb1c10ac4f104c1))) (q (q (w 0x182405b833500ce 0x15e43b4848909ca 0xbf428e40678c0a 0xe1436440b788ba) (w 0xf0a046c5ff011a 0x10ea130c28104fe 0xf0a163c2dd085a 0xf141b2841f0576)) (q (w 0xbdc40184470b3e 0x117414d87d70722 0x111a1c2c72d0a9a 0x180417b83f3078a) (w 0xbcc13a86ad0696 0x1fa413083c305b6 0x1da410a83850026 0x1cb42bc84e50a9a))))) (q (q (q (q (w 0x19c2ff86050912 0xd2e304860708ba 0xe161a9836509cd 0x13141c8828704a9) (w 0xb6c2f980c100fa 0x8641ff8407080a 0xf0c108875f0436 0x10a410a8483049e)) (q (w 0x1d0c28183850c0a 0x122441b86f509ca 0x175c2fe834b0c06 0x181c22e80670662) (w 0xe9c18042558c12 0x181c22e8255072a 0xdd40ce42558c12 0x101422382fb06f6))) (q (q (w 0x92c22083c5059e 0xac442a86a7083e 0x17f412182f10576 0xb6c2fd86070bae) (w 0x8fc13a8854833b 0x180429986028577 0xaec0098507033a 0x1da410a83c305b6)) (q (w 0x13942a687510a06 0x20dc37a8579070a 0x19c30284890e5a 0x17ec304860708ba) (w 0x97442a419d84aa 0xf4c44142bb847e 0x109c1d580130576 0x121424086030ebe)))) (q (q (q (w 0x20dc1c287431076 0x9540ce83950c0a 0x1824162860708ba 0x1ba419a419d80ce) (w 0xf0c28a821484ab 0x182430282550577 0x19c0ce804306c6 0x92c12e852884ab)) (q (w 0x17fc18586a50152 0x10c1b1823f0c12 0x11d423e8400859f 0xb1c0d2886308f2) (w 0x1064196860107fe 0x1d443a187690c06 0x1b1404284e50d72 0x122439688370af2))) (q (q (w 0x175c2fa85fd0bfe 0x17ec11f839504d6 0xd8c3048605059e 0x19c0ce82550086) (w 0x2160c681c280cf 0x1c420cec10503e9 0x69620f8425057e 0x95625184b50229)) (q (w 0xd3a163c05d1139 0x68c0c942cf80ba 0x227217dc1c9038e 0x844115430180c2) (w 0xcd6108822c865b 0x44e24784b10225 0xd2e396854d088d 0x4a1bac11503f1))))))) (q (q (q (q (q (q (w 0x11021bdc23f0486 0x27c04944018ac6 0x15ec17e81f08127 0x63408e820083e3) (w 0x131643583ca88ff 0x80a273c0550ae5 0x21ac1e644ef831a 0x141e18684528a07)) (q (w 0x14761e684a9091d 0xcfc1be8287034d 0xb520d3c73b0e46 0x98c1f94527853a) (w 0x4ee09d81208a53 0x21ca299c263059d 0x95c42a455b80de 0x20e41c84561847e))) (q (q (w 0x12122b1c29d0dbe 0x129427a457388ba 0x5a40b6849489eb 0x100c06b83ec8aeb) (w 0x69e17e81a68807 0x119a353c25b05ad 0x2b22a7c4ed0a9e 0xa5428946ad80a2)) (q (w 0x1b2e22d8456852b 0x17ca159c2b30fe1 0x115205bc0b703de 0x2c1fd41ef82e6) (w 0x1ba60bf87b08be7 0xfe2088c111082d 0xc84188470984ce 0xfcc14086e28e1b)))) (q (q (q (w 0xd0617e83408e23 0xa1c131852b0705 0x17e2295c2d505ae 0x92c1318377067e) (w 0x146443382d70a56 0x14ae17e833e86ef 0xa642b2883b0c05 0x9dc2fc8013034e)) (q (w 0x1cbc38082d504c6 0xd4c30285ff06f6 0x182422e886f0c12 0xdec39783c306a6) (w 0x19c2fb80b50bfe 0x10c13b8700834f 0x1cbc1e181a70c0e 0x17dc05a85ff06f6))) (q (q (w 0x1bd20d3c5fb00ce 0x181c22e886f06ee 0x1cbc38082770086 0x17fc03385f706f6) (w 0x1cd21bbc3530c12 0xddc0d3472788ba 0xdec39783c30bf6 0x19c2fb80b50bfe)) (q (w 0xbac13b8012834f 0x1cbc1e181a70e02 0x17dc05a85ff06f6 0x141443741a780ce) (w 0x10641be842d08fa 0x159428c8441087a 0x1bd40ad84dd0a7a 0x180401983ff0d8a))))) (q (q (q (q (w 0xb5412c827b050e 0x175c2fa85fd0e02 0x19c2fb837b0e5e 0x182430280270bfe) (w 0xe9c00985fb04d6 0x2d40d383950756 0x69e1c28608804f 0x1b8c169829907a9)) (q (w 0x15ec295427b847a 0x9ee221827b0496 0x167c05281df0da9 0x69c2fc827b0e2e) (w 0xdec397835310de 0x11742ff80670bee 0x1cbc16b427b8c12 0x17fc03385f706f6))) (q (q (w 0x182422e80b68533 0x4c2b085f905fa 0x9ec1e183950756 0x17dc1bd872f0886) (w 0x1f0c2c185ff00ce 0x96c14c40b78bf6 0x17dc05b86070086 0x13c205bc02700ce)) (q (w 0x181405b825b8a2a 0x1be42fc40b78c12 0x69c1f983530632 0x18041e182ab0742) (w 0x1014278843f1076 0x159443383fd07fe 0x1bd412784dd0a7a 0x110c22e83d50d8a)))) (q (q (q (w 0xdec39785f50bfa 0x20c2ff80670bee 0x181430184290c12 0x2940ef889e834f) (w 0x18241b5859f0d8a 0x9ec12d83c284f7 0x158c0d386070086 0x182405b836f074e)) (q (w 0x9c2c186050f86 0x19c2fb837b0e5e 0xe6c14b40278bfe 0x9c3af85bb0bf6) (w 0x181205bc60908ba 0x9641e941a78ace 0xe9416981a50026 0x2dc0d38563053a))) (q (q (w 0x110c304875f08ba 0x19c2fb837b0e5e 0x1cf2009c0270bfe 0x2342bb83c5104e) (w 0x167c28a8196811b 0x181c021802706d6 0xaea05bc6090026 0x17dc1bd872f075a)) (q (w 0x10c11e85ff00ce 0x182430280130c0e 0x1a920cbc0b7004e 0x2342b141a784ae) (w 0x8f42ff837b0e5e 0x65c0d385f90c12 0x4c3038043016e 0xf0a009c0670bee)))))) (q (q (q (q (q (w 0x12241ca84e5042a 0x1cbc05b80130fda 0x17fc03385f706f6 0x9c3af86090c0a) (w 0x9e0b981c28027 0x19e23184610651 0x47c0ab80e907a1 0x2de14e86b6811b)) (q (w 0x56c0b281570be1 0x10a4211861a832f 0x77c31041a7884e 0x95e0058156842b) (w 0x77c1d985150e15 0x184438086210c1e 0x13c2d0805d001a 0x2843ad42598b0a))) (q (q (w 0x1e403f85bd0e62 0x168402e82590c16 0x2c0cb4259809e 0x5520cbc2590c3a) (w 0x96e0fc8259820a 0x9941a783210d55 0x65c381427b8fd6 0x101c19441978b0a)) (q (w 0x17413d4297880a 0xe2c0d3843e8533 0xefc307887b05c2 0x185c02e809b04f6) (w 0x9ee0cb861d02de 0x99c15dc7a70c31 0x168416b81df06b2 0x188404d80af0782)))) (q (q (q (w 0xb4e1d9860f0c3a 0x17c414e87710c35 0x2c006815905b2 0x18441d9860f05a6) (w 0x1da427086b904f6 0x1b340fc810509c6 0x18740b7833509ba 0x182c107806f032e)) (q (w 0x122403d85bd00fe 0x1fc305833509ca 0x9ee0cb861d02de 0x116c0d381ff08ad) (w 0x1214243828705ee 0x1c8c3a1838106fe 0xc5426e84df0c3e 0xe6c0b7806f045a))) (q (q (w 0x18840418081043a 0x9ec30981970c3a 0x1e4152860a8107 0x18740b780830b7a) (w 0xa643984083832e 0x185c13d80830ffe 0x29402785a08107 0x65c041809f0136)) (q (w 0x118423182968107 0x1da423b8479087e 0xb8427084e30d72 0x77c0b7860f0462) (w 0xb5c2de821d06b2 0x2ac310861d0b0a 0x18442d080b10782 0x183402e804f001a))))) (q (q (q (q (w 0x27c04e86150bb2 0x1f3a041c0830132 0x86411541978936 0x57c24741a783b6) (w 0x1c5419a423182ba 0x10740ac427b8422 0x92214cc0e907f6 0x60a169c3ab0752)) (q (w 0x152c0ac42eb8076 0x2ac04c431582ae 0xa8a1bdc07906ef 0xad414f437d8562) (w 0xfb21bfc4250842 0x185c06743858d62 0xea61ff85368743 0xf3c39043ab82ca))) (q (q (w 0x50c00f43ad90ba 0x112200fc0890116 0x109c21f408982fe 0x50e005834e8117) (w 0x1ec224dc7b30a25 0x141610784f183a6 0x8ba295c2110ef5 0x1c341a745378e72)) (q (w 0x114c0d4818e8a97 0xdf416b456188b2 0x1ce4115437d85b2 0x11622b1c20f03a6) (w 0x6a618584530352 0xc2c0d4818f08b1 0x5bc0cb83348acf 0x8bc0ad81548af7)))) (q (q (q (w 0x175e07283148b07 0x14da2ecc0e7038d 0x43c0a645f183a6 0x158e05085628bef) (w 0x17ee10780a30459 0x9943f58321069d 0x17f605286bc8643 0x158a2fdc7150bf5)) (q (w 0x4ec20f45638096 0x98c1fd413b884a 0x17fe1e38446883f 0x112a301c1670b0d) (w 0x13d4129461582fe 0x1e5c22542538466 0x1ac625f814c89eb 0x53235bc17f036d))) (q (q (w 0xf643ca44b98972 0x117423a46d58472 0x1c060b984c88df3 0xfea386c353069d) (w 0x5fc1994715801a 0x7d406880268e43 0x9e25f849d029a 0x120a391c05b038d)) (q (w 0x84c0fa47318f16 0x12c2f8421382ea 0x163c40d81630be3 0xebc04f80b1015e) (w 0x17c605285f08e73 0x104397800905ad 0x106027806d00d2 0xebc2f886fb0b55)))))))) (q (q (q (q (q (q (q (w 0x125c1b3473b8e72 0x163c177809b0e7b 0x1ce41d783670e76 0x1ce40b2881e8e73) (w 0x1cee13383668e73 0xd642e380410b55 0x7541148479043a 0x139435c83bb0cf6)) (q (w 0xff422085470a82 0xb6c399873b07f2 0xebc177858f02ce 0x36440b8367103e) (w 0xd9c3b7873901a2 0x10639c80d9102e 0x1040b3c3c10edd 0xd9c39c80d9102e))) (q (q (w 0x3c3e5809a8083 0x184c399c7230016 0x1061d783670082 0x19e239cc0810131) (w 0x1bec0f2473b88ba 0x14123a7c5530082 0x1c241b3475f82fe 0x207c1d5881701d6)) (q (w 0x7941ac847907fa 0x8bc27086b90cf6 0x2bc2c7881b02c6 0x72c3a7809f0162) (w 0xb52020c3af0082 0x1e9c40b41e585de 0xb641be86b90532 0xd64117800d09c2)))) (q (q (q (w 0x26c40d80a503be 0x5bc33d80411032 0x207c1d782ef0b1e 0x125c04d804f06ce) (w 0x19e214cc3670136 0xd6439387350d96 0x1d3e1d7867b043a 0x8ac06884d109b9)) (q (w 0x13460e9820f0ac6 0xa8c121830d0e9d 0x3c0ac81ff023e 0x27c0e984d1102a) (w 0x2bc40d80ab0b8e 0xd9c16a82d70532 0xebc39e809d00de 0x722268c0411032))) (q (q (w 0x3c2b1c15903fe 0x184c040809d05ae 0x2ac39e809d09a2 0x1041b388190532) (w 0xd641d44041875e 0xf0402043a983be 0xf1c22440418532 0x108415a84248533)) (q (w 0x19640118596856b 0x13461708440884b 0x25a39ec29b0fa5 0x1eec244474f80f2) (w 0x33a3c5c2110ee3 0xc8c18847958d16 0x1cc423a4797870e 0x115419285448e63))))) (q (q (q (q (w 0x68c0df81e28a8b 0xf3c1fd41bf81f2 0x1eee1e783f48f63 0x54a3e9c1ab0401) (w 0xfea0a9c0fd01f2 0x46c18a47ed8496 0x68c3e947f182b2 0x200e07281568fa7)) (q (w 0x189240ac1a30391 0x14941e548178046 0x3c2a54819892a 0x3942b1454b8fb6) (w 0xe4c41582a08ac7 0x1f6e07281c88727 0x196a225c7730895 0x117434d481f88ba))) (q (q (w 0x20e622e8598904f 0xb401982bd0041 0x21560748158857b 0x26a1bfc11f06fd) (w 0x2c375485d8016 0x21ae0a980ce90c7 0x922437c0e902ad 0x133a178c2f105e6)) (q (w 0x4c4078819b0556 0x10f424184810876 0x66e1ff843c8263 0xa341c042f382ca) (w 0x1f603e838e899f 0x102a288c4290a21 0x104a140c1010502 0x15140e24871821e)))) (q (q (q (w 0x1306260848e910f 0x1b661e386d90af1 0x225631b83590b45 0x226e31083590b41) (w 0x120a450c27f0815 0x64c0e1471d8e3a 0x54608281508327 0x228e07f80fb02ad)) (q (w 0xd02020c3310081 0x1843ed4341875e 0x2fe05f86d4875f 0x153a054c7670151) (w 0xec40f8454f87be 0x1b56050875e83e3 0xca2282c0a10a09 0xf6c14b432987ba))) (q (q (w 0x19e1ee8066852f 0x11523afc20f0d69 0xbea3edc32508d2 0xa740f248a581ca) (w 0x22a61e383ec914f 0x55a1f7c25107dd 0x9e420548ab81a2 0x14c420448ad87ea)) (q (w 0x14c607287228813 0x22be21082b50865 0x22c634a83ff0d45 0x22ce34883ff0d39) (w 0x22a45ac68f019d 0x1174335408b8ed2 0x22e61468416916f 0x111a45dc18d0a89)))))) (q (q (q (q (q (w 0xd6c12948bd85fa 0x1a3c22e868a917f 0x33a460c0cf0d17 0x61c06748c387c2) (w 0x1664170865a918b 0x232622e869e918f 0x1842465c12d0225 0xffc23a489b9136)) (q (w 0x233e1858452919b 0x212468c8c50581 0x71210fc18d043e 0x234e00580e1118a) (w 0x1f7246ac57509e5 0xd461a6835104ee 0x1f7645781410841 0x231246bc0ff1159))) (q (q (w 0x23160e281c701c6 0x11ca428c8510ae5 0x2366194829706ae 0x1da428682cb0875) (w 0x120c2b2856d0d5e 0x152246dc45d07fe 0x15260ec83590096 0x112246ec17f0371)) (q (w 0x1c76108817f0e3a 0xfec080800d1189 0x1f8a071c0e307ea 0x206a1c4c2d50712) (w 0x1b3a1c4c3890eee 0x1b3e051821d02de 0x1f921c4c3b50711 0xecc2d48801070e)))) (q (q (q (w 0x1fa416783890b4e 0x16a42d68801074a 0x21ec1c485a70766 0xecc1d285a90fd2) (w 0x16b41c485a71002 0x1f9632980ce8713 0x206e32a80d90c1d 0x161a359c6b307d9)) (q (w 0x3643d04817902e 0x237e33f80ce8f43 0x1222470c2870829 0x36434b46b18d62) (w 0xd441c748e38c42 0x1a921a8c30b1056 0x1eda13ec27504fa 0xe1411446a5823e))) (q (q (w 0xfb422d87c8870b 0x132c3e884750e0e 0x59411647b78d72 0x20ae46981c68f93) (w 0x120a0bec17d0379 0x149422d8495085e 0x234e1e283cd08aa 0x7d40fb80170229)) (q (w 0x185617e8614822b 0x21c238fc71f0e15 0x7542be48718852 0x1fbe06487ee8afb) (w 0x53406180d11159 0x1632472c1050242 0x27c16d80290062 0x239e17986688063))))) (q (q (q (q (w 0xb6416a83c10515 0xa1c36282cd0c9a 0xb062a282c0859b 0xb36166853d11cd) (w 0x189c160c18d0581 0x13a604f84e891d3 0x118c28e48eb8b52 0x14c439f451d88ba)) (q (w 0x8643c048ed8396 0x9c421685028f03 0x110421e845d08c2 0x138c35c876908ea) (w 0xca2281c22909c2 0x120c220831b04e2 0x138c3a18769090a 0x13a411648ef89be))) (q (q (w 0x76c2d488ef09d3 0x77439f81df08de 0x1784330863b0a06 0x1aec114446f8cda) (w 0x10bc28e46bb88f2 0x1ae43b486c3087a 0x13a41ff84e109c6 0x77439f81df0b52)) (q (w 0x1784330846f0d76 0x11be334866d07fe 0x13a608f87dd02a9 0x11bc477c2110c4e) (w 0x1bea478c667078a 0x1540e348f3813e 0x77c0a685a901a2 0x11d408281cb0e7e)))) (q (q (q (w 0xbcc213847d0842 0x138c36086b90ed2 0x19b41ff84dd09c2 0x189c425822e91eb) (w 0x212e10e85c50422 0xad438b48f591ea 0x20ac003811d00da 0x16a40598055038e)) (q (w 0x23d40e5873f03be 0x84410e86270b8a 0x199c1e2866308de 0x23c42fc866d0cd2) (w 0x11be28186ba8167 0x2342281c55908e9 0x198c210811d03c2 0x1aee12b87028ab3))) (q (q (w 0x1632415c1cb0a61 0x5942fc816f0d76 0x2ce059866902b6 0x22da00ac015022d) (w 0x8a2468c45b1082 0x1bc38d484b9096 0x11540b981f70e37 0xcd4241809f08b6)) (q (w 0x14437848f18422 0x16a447888f58c4e 0x72c0ea873f03be 0x139424e87431096) (w 0x19b421e85470a7e 0xe541a983c291ef 0x8ac2438479013e 0x1cb427287430d72))))))) (q (q (q (q (q (w 0x67247cc489106e 0x15bc0cec155093a 0x157a47dc2ab0f8e 0x13b413887a7033a) (w 0x1154060817311f6 0x18ec22d846308c2 0x84439885e10cc2 0x67621483ff0c4e)) (q (w 0x1e3a3d4c7a905ad 0x23e43d483670162 0xa9c13884ec8f53 0x1ae4230841508f2) (w 0x15e4396824f0f66 0x7fc04c48f98852 0x193247dc15508aa 0x105414382c903ca))) (q (q (w 0x116c23a85550ed6 0x41405a88f911f6 0x8740aa80c10b8a 0xb6c0ce87a90432) (w 0xffc2f086610c76 0x9640fa40b58852 0x22ac383419d8422 0x67431388d10c22)) (q (w 0x11d422d845502e6 0x150443a849d0d72 0xffc05a843b0a8e 0x41420a40b58852) (w 0x7943b5828702aa 0x163447680b483cb 0x56c0b7816902da 0x10a433683ff11ee)))) (q (q (q (w 0x1cfc08788e8816b 0x13943b5884b082a 0xbcc16685470a7a 0xf1405a85f902ca) (w 0x10a433683c70cd6 0x41447040b38166 0x19a2166c15505aa 0x540a640b38166)) (q (w 0x1ea60ee8474802b 0x7d40948105115d 0x1542d448e1822a 0x1cfc0ef85d911d3) (w 0x2cc332870b0396 0x16c0e448ed8cda 0x5fc30880e711f3 0x23ee0b980b30cca))) (q (q (w 0x65446984070f51 0x19ac22a87db08b6 0x1ae4470817311f6 0x137c27086cd0e86) (w 0x19840a388ed09ba 0x12dc33383c50bc2 0x19a405983c90a4a 0x1ea631382110cda)) (q (w 0x13b2469c8e50841 0x10fc23084050556 0x109c2418487087a 0x1b043a1876911a6) (w 0x234e26e84df09c6 0x12540948121115d 0x234c385854303b6 0x189c10887a90bf2))))) (q (q (w 0xf142f086610c76 0x149429186670cca 0x19b433480b30792 0x38c39f84748243) (w 0x3441fa88ad07fa 0x1084082811d029a 0x2cc33283c50cc6 0x1ae426e86c10cda)) (w 0xe389c2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950939722170378),(9,11677712430),(10,747805852612901954708832616486),(15,66498447071048940483936400),(19,1072111691360620170398830813226),(24,7895999174053691269153),(32,14630510679),(33,133604085973038),(43,1026938926232289433),(51,299616854756740847033538379810),(56,1761433),(62,990912328639144093),(65,1490998),(66,1094477526137757862),(68,13651113095330338922551),(69,1914160141344309296),(70,1022419931562893483),(71,1040451374918820039),(73,2214813719),(74,10738647067),(84,133605831114962),(86,10268885137),(89,117654657196118),(90,601707171297497695761411661910),(91,129208120205519),(95,3652689537967054798858),(96,14905419600110310195234),(109,1324087980348211239),(110,1324114368627277863),(113,53340060561432714089568177264232103983),(122,127243279689435022388150280),(136,13355924648406880313355),(137,2028384577127457100133599765872650),(138,777516413555760094553181634604),(139,10994736881380184383498),(144,7896044191359139758128),(152,4237642502641024136902981601790237691821367330),(157,1058470170803519662),(158,12685009069),(161,118761685827751),(168,96768768655403),(169,101716571013289),(176,13577348635934796931113),(179,15503843489),(190,11437247068317056942099),(192,11289668611578937106450),(193,282280554095039643588122443794),(194,2312442300355490579888528234397714),(200,1089973926376063130),(201,8929061902373466046630),(203,1445717609974202416),(205,13577348635934797389872),(206,1414227051762114610),(208,126034796609696959604080660),(210,129207784677578),(211,175929981050912),(212,1094498968963571893),(223,12416606375),(240,12282306713),(242,124829228619986729459089515),(243,1441182670238515217),(247,134156727894067),(248,4243215057748501389391),(249,7505387856700126030729720984199195),(253,423370803921633306),(254,13960339616),(265,1414162722278776874),(266,100059383775257),(271,133603213639863),(280,14315123789751940145186),(285,14794739153262386675778),(294,990912328639324365),(295,4464634545524142047326),(297,30226318708691662164000839),(298,2150183021712667094620374800023562),(299,11812593815),(300,11812593707),(301,11585348008035310067738),(303,1026938926769209543),(304,128107870232736),(316,127008761258150),(317,265738769112760346),(318,1094495120404390089),(320,15638143161),(324,7969822202790015082644),(325,1630368),(327,8634067138824709456076),(330,7343049351103972427222576074965068),(331,299615645683329272013247643682),(332,13651113095330943262770),(338,51681006321696),(345,1026942225236975816),(346,129207784546474),(347,1441184320109936669),(349,931000429492393648415188647990),(350,6494028621053070286984),(352,133605830910135),(355,15503917271),(358,109415461453000495118254187),(359,14497276102),(361,125359158263965),(373,282280555164959807612756787240),(376,125358554357905),(377,13577348635934797389871),(380,1441214007192518697),(381,1089973376687325334),(384,127008090284215),(385,12470404365078758055954),(394,128655344132262),(400,118211795869846),(402,133605831123122),(404,279807395206457740615961870370),(406,175925820325920),(409,36574249222369282846285874),(410,175925820260384),(412,128649974456375),(414,828762947891413043),(416,12618090910408166268950),(419,129206576603341),(421,522480785271013458),(424,8966144560948835467414),(432,133605831188693),(435,119861130412127),(442,6369414459848786694577464793055242),(443,1286298),(445,1532061),(446,128657491878086),(447,8670987648019868377263),(450,31435871780645295299624998),(452,121506236194840),(457,1053962723422486682),(464,819754099772031030),(468,36574175471421784489984025),(469,36574175471422334782791712),(470,1094503917571113162),(471,118209782366383),(484,194620672491619),(485,194621209362531),(486,194621209395299),(488,15705358563),(489,16242229475),(490,16242262243),(503,13208337187767973437478),(504,13208332681418425950255),(512,4169432579004030124064),(513,13208413748962376736809),(516,2434149150677748454006948261855266),(517,15638003880),(524,63144820470472317848695823777978089506),(527,1040455773166624934),(530,113259362254895),(536,1058471270986408141),(537,15906472108),(549,1860050425496617010),(551,4464634531776957775897),(563,13724918087124272185396),(564,16443408564),(567,20106865611006789306033293856222937136),(575,8966176069101918019757),(580,3539038),(581,1751936541212688394),(582,202867680837692),(583,14315123789751604543522),(584,963869287847886934),(585,1823994135250616330),(586,15089887040847405711394),(587,13960339607),(588,1896072624640409638),(589,1914091971220881482),(590,3547451),(591,238048294404128),(592,14499591230488700059682),(593,14647165183078376472610),(594,14499591248083033849922),(595,14315123807345938333762),(596,3187043),(597,133606032556210),(598,3186983),(600,3186987),(601,14647165200672710262850),(603,3350827),(604,1445681871819456550),(607,3547439),(608,11326751249810657181730),(609,16309330098),(610,282281160255261593010564563010),(611,3383607),(612,1666398390298755122),(613,3449143),(615,104576031423286146071388186),(616,13577312602188029493265),(617,423371354281492506),(620,1286297),(621,122408203798455938494070850),(626,3547457),(627,127005942538393),(628,129207784399023),(629,3318097),(630,14942313105852063088706),(631,1094478076094898330),(632,2213857014314589954070),(633,15052993570294320398402),(634,1878064824006098994),(635,1053945129088696474),(636,2028463814962558657141726528421898),(638,4464634531775145811993),(639,1310743),(640,1058466323251216591),(641,36574286196933771651383344),(642,2176963526166969524246),(643,9003105606939157643476),(644,3187027),(646,13208413754460270772294),(647,3449175),(648,508965588745044048),(649,1630365194696540234),(650,2629726),(652,3514715),(653,1044962122311065775),(654,299616854498445912446888902690),(655,423388948615282714),(656,508965588073840688),(659,129207314809039),(660,1044962122311327951),(661,522468138269736992),(662,824256049930616982),(664,12349530287),(665,127008090284239),(666,3416427),(667,2066283060625804623894),(669,1310747),(673,1441218408795824169),(674,133605830893746),(676,4464580488031405129753),(677,1089990971020861590),(678,3449203),(679,297140974714950986839901093940),(681,1499296),(684,4787230566592463205745147621089366),(685,270363),(688,1094498968359354550),(689,842273747377545366),(691,8966135553749580988598),(692,20106865608529699711243525526577840162),(696,1914091971287842864),(697,1711434386572542012),(698,15089945614031377539106),(699,1058470171944542412),(700,3473502),(701,4169446089802912104465),(702,544987235649716256),(705,1441248099434954784),(747,128655344197807),(748,1040432681274695830),(760,3209981193195796766737),(761,127008761233559),(763,11142315338119512449062),(765,18136064226216009152020497),(766,1441214006923829265),(767,13651113095330943262802),(769,6862837375892594237487),(778,111829918476942290041921591),(837,16242221173),(850,129205167055017),(851,13960339657),(852,196819561537571),(853,1026940026280861894),(854,12282175633),(855,3383655),(856,423364756406353958),(857,1364647868610920486),(858,51681073430560),(859,11437499272096421175334),(860,3449209),(861,11812593809),(862,1441214006923886609),(863,1094503917638443206),(864,3383599),(865,13872496542763753201752),(866,3383390),(867,10201014327),(868,8966176092744169717970),(869,133604757094517),(870,3383611),(871,508963937866457105),(872,544992735825428536),(873,544999332895195192),(874,4243016879569727856662),(875,3481959),(876,4243233078744483151910),(877,4464634545523806421080),(878,1855549574715605048),(879,1058466873409683663),(880,4169432579003828797472),(881,1040456873416392902),(882,1094495670428688586),(883,11745411115),(884,34758831188952601950683158),(885,129205167055014),(886,129205167120559),(887,11142297321521979711530),(888,1094477526137757846),(889,1441214006924009504),(890,3506270),(891,85769423659067),(892,1693419988063158328),(893,1310873),(894,1049439330438029478),(895,127558852591791),(896,1666430276538884178),(897,1228945),(898,14429905050),(899,1396182408629731366),(900,127558852665510),(901,175925820325936),(902,118210788769881),(903,1711434386102509621),(904,1040456873416532166),(905,36574175493949131160223792),(906,127008760971415),(907,125358889861273),(908,118761685926041),(909,720660058790608923),(910,4280162598437968633911),(911,3984911084076289949744),(912,36574249222369283047620663),(913,12349530278),(914,3416379),(915,4464630028177397710880),(916,1026942225773895887),(917,127558852591655),(918,3440734),(919,125358554357967),(920,4464634542775094181944),(921,13893042359),(922,4464634531777025081376),(923,2629943),(924,119859250987164),(925,1089990964712218714),(926,129207314784410),(927,117659958689849),(928,1040432131183337622),(929,3416445),(930,14698373270),(931,1062978718233223343),(932,14429905056),(933,1094504467595583658),(934,127005875372207),(935,102815075901590),(936,3416411),(937,127008023134391),(938,118211460325577),(939,145657470096019569166547312004427082432546),(940,127005875364010),(941,51680267993117),(942,1035930179346415677),(943,423370803787333661),(944,128653330300989),(945,13208413754460270542886),(946,116560246309013),(947,16309330130),(948,3481969),(949,3383659),(950,1634873192974450744),(951,15503851727),(952,423371354281492522),(953,3383667),(954,3039553),(955,14430109903),(956,209460992081952),(957,522468138336845856),(958,522468138068213789),(959,8486484158686758821927),(960,1842027227269890082),(961,8412701704141611303112),(962,103366643761203),(963,103366642786347),(964,102816753819802),(965,51681006338090),(966,4464634542775094444088),(967,14698373280),(968,2176968029766798254106),(969,175925618802717),(970,1089970077414260850),(971,133055739748507),(972,265743167159271450),(973,113643491678320666631143473),(974,120960977617083),(975,51681073496096),(976,31435871654542306642878486),(977,129207784259693),(978,1441218404903419936),(979,13872496541113814548536),(981,129205167063215),(982,1761440),(983,13651108582383788974135),(984,1094503917571063974),(985,3481963),(986,32644945174212514352021530),(987,1042418959786412277014991396902),(988,11585073225236054728730),(989,1094503917638443174),(990,503637179181652529255754080857739783372866),(991,2028463815567242959403672777801746),(992,1693481561116835896),(993,11678122033),(994,9664077871),(995,1711429987989159996),(996,1441214007192444960),(997,13893157025),(998,1368218),(999,1657386792460615728),(1000,3449191),(1001,102816753819818),(1002,1026942225773920456),(1003,129207314825421),(1004,118211594215574),(1005,133605830852786),(1006,129207784317098),(1007,1712278),(1008,118761685573782),(1009,1810586),(1010,927840490828922958),(1011,99517681959056),(1012,125358889951436),(1013,118211594543254),(1014,127008760971335),(1015,12416557208),(1016,102266326851750),(1017,125359158419656),(1018,13872496542762007986201),(1019,7969961829225159319755),(1020,125908712800351),(1021,2028404386284037923462673126932490),(1022,119860592836703),(1023,981897980679020598),(1024,981897978665754648),(1025,12282364079),(1026,1094477526070509718),(1027,125908444364895),(1028,1094477526070542490),(1029,101167352135833),(1030,1053959974374162527),(1031,963883579619401744),(1032,963883581632667694),(1033,117661569515615),(1034,833266548525547670),(1035,927843787483856943),(1036,282281160255261575416230772770),(1037,8486430115490425069607),(1038,13893189783),(1039,1089984367642452046),(1040,1261713),(1041,1094495120471548054),(1042,1094498968963555482),(1043,1089999760805240938),(1044,11409686577),(1045,12282355769),(1046,1094498968359362743),(1047,544998783139381304),(1048,1094504467595583531),(1049,113652604392412726822567977),(1050,120409141239986),(1051,3407966),(1052,1089950282781990928),(1053,14020070494803673833564),(1054,1253521),(1055,1657391190910009385),(1056,1099011914909311159),(1057,1499290),(1058,14698373303),(1059,12550668445),(1060,12550643857),(1061,1441269534274551856),(1062,14698152093),(1063,14429659281),(1064,544998783139414076),(1065,63778922938460),(1066,15503581354),(1067,226507180834876),(1068,1058471270986408136),(1069,15571149026),(1070,1368224),(1071,1761313),(1072,109413756493990),(1073,129205167054999),(1074,10335993889),(1075,3514711),(1076,972895730301067417),(1077,8412548562510411038890),(1078,423371354281426970),(1079,15503589551),(1080,13355951674954057474095),(1081,1261601),(1082,3547447),(1083,423369154989801494),(1084,1228833),(1085,14497276114),(1086,15503999081),(1087,916177787583101432530488442964),(1088,1630361895557636173),(1089,8707921672962785788108),(1090,1777814),(1091,1094498966547349654),(1092,133605361385687),(1093,120409073909910),(1094,109413689344166),(1095,1044962122311065769),(1096,127558852821207),(1097,127008761307302),(1098,837753099548024890),(1099,1253526),(1100,1499289),(1101,963870386016690230),(1102,127008090284182),(1103,226503153811488),(1104,15638077608),(1105,15637799081),(1106,1089973376687399062),(1107,129207314800785),(1108,13208386729564038815782),(1109,11812593703),(1110,127008760987814),(1111,129207784276138),(1112,1089997561312190569),(1113,1053968764226060393),(1114,98967590600824),(1115,1089988765688963158),(1116,13355924648408021327914),(1117,1094498966815842487),(1118,13651113095330339184727),(1119,2454419176951481875081331619717145),(1120,1089970077414260853),(1121,124806650757288),(1122,69823878640316744065187990),(1123,8929151952371149840465),(1124,133049028092016),(1125,2028392006581302911773276692037642),(1126,13872496542763753201720),(1127,1099011914909573335),(1128,68312204856963839812345942),(1130,2292159898610742275262896285294626),(1131,1049465721938387110),(1132,511804786775567017320404041085301027045410),(1133,2454456322407027123518683717689404),(1134,11437499272096421175318),(1135,1035926881885814886),(1136,6369414498842768907858607323103278),(1137,1035927977906790439),(1139,111229071156004367213707311),(1140,963870935705370648),(1141,963870931342860312),(1143,8670987645818763919421),(1144,517282373208936183814916761860882982944816),(1145,1253409),(1146,73450139576815217069965370),(1147,601707171297218469835534155824),(1148,12282380454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564809,get4 s2564809 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564809 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109c0b087810905 0x14942f0866101c6 0x19b433480b30792 0x199c09084e90bf2) (w 0x1da426f8743078a 0xff423740e389c6 0x34428e83f50436 0x1cfc0b981b701a6)) (q (w 0x22dc46884550c22 0x1784330863b08b6 0x17e433680b30cca 0xf14333812109d2) (w 0x131c071811d8cd2 0x15446240e389ba 0x76c2d484950252 0x72c0ee873f03be))) (q (q (w 0x19942f086630cc2 0x19b405983c90a4a 0x132c08e847488df 0x34400a84bd0d72) (w 0x12540768407115a 0x11bc11482190436 0x7ac27485f901c6 0xf142f086610242)) (q (w 0x149425b86670cca 0x19b433480b30792 0x41406488ae802b 0x11540b981f5031e) (w 0x76c3cd870e8193 0x5a40b685750a3a 0x178433086690cda 0x5405983c90a4a)))) (q (q (q (w 0x138435c84df0e86 0x13a40b285f881c7 0x199c00a811d8cd2 0x38e0718627078a) (w 0xfd40b986fd0c21 0x127406f88e10426 0x41408d855f0922 0x109c21b842108ea)) (q (w 0x12dc3338665078a 0x17e405983c90a4a 0x184206fc1950cd2 0x127428d88e102ea) (w 0x1c3c398856f07fa 0x15d428e81db01be 0x1984334854302d2 0x199c33283c50bc2))) (q (q (w 0x38c3368211096e 0x2cc1e48525002a 0x59433440df8bf2 0x189a06fc01501be) (w 0x199c1e280df023a 0x110c0c94015802a 0xc7c22e84c481bf 0x120c21e82730556)) (q (w 0x38e21487cf0f8e 0x2cc330863b0cd2 0x138c3b484df0e86 0x206208dc0150cda) (w 0x120c08ec45d08c6 0x486214816902da 0x1784330811b0cd2 0x19b426f87430166))))) (q (q (q (q (w 0x21f421e411b802a 0x11be1e284290327 0x13ca25bc0e91125 0x11d4154831b080a) (w 0x20ec22e841508ee 0x14940aa83cb020a 0x8840b285750bf2 0x19a4214846f02b6)) (q (w 0x1da4336811b0432 0x138c3b587430d72 0x18ec26e84df09c2 0x2cc33285e10cc2) (w 0x1274478411b802a 0x120c07188b70a8e 0x2cc1e286610c76 0x16a40ea84290422))) (q (q (w 0x1c2c00a866d03be 0x17dc2fc40e38236 0xff41fa851b01a2 0x15b425f8769087a) (w 0x1c2c39f80e30ade 0x46c0598665078a 0x1492071c0150852 0x1c1c1e581750aea)) (q (w 0x39c308873f0d6e 0x15bc43a815701a2 0x5942fc866d0242 0x198433480e302b6) (w 0x5405986650bc2 0xfd2071c6270422 0x10f41fe841581d6 0x2344241856d0ed2)))) (q (q (q (w 0x19941e282290e7e 0x46c071866d0166 0x1c0a08dc0150852 0x344237c1bb008e) (w 0x1cfc39883fd07ea 0x15bc43a874d0c22 0x4842fc858d023a 0x5940b7816d02d2)) (q (w 0x19a4214811b02b6 0x19941e285e10cc2 0x5600a866d0166 0x1d3428d80e711ad) (w 0x8741bd85c48167 0x5607180150237 0x372071c0d10dd5 0x22b208ec707095a))) (q (q (w 0x1252090c3f51146 0xfea262c1d7039e 0xfd4456810110c2 0x14763738412898f) (w 0x23e22fbc01b0225 0x7d41f6817301a2 0x41400a86cd0d5e 0x77c47546e78842)) (q (w 0x1b9c26e83350452 0x19b4059866507fe 0x1bf6274862711de 0x23dc21e88b70919) (w 0xffc47786fd084e 0x123633680b30cca 0xa1c1ca838d0cbd 0x144c41d82f706f2)))))) (q (q (q (q (q (w 0x1dac3b987430bfe 0x22dc29e853f049e 0x10a405a843d0cd6 0xffc00a848d0cce) (w 0xde633680b30cca 0x189c22d80c9116d 0x108408282128193 0x101c213831b0652)) (q (w 0x120c2428477080a 0x1d0c35c80c908ea 0x137426f84e10d9a 0x13a447786270452) (w 0x19b430885e10c76 0x42c2308568891b 0x2204241870f087a 0x1dac3a187690826))) (q (q (w 0x1c7c26e84df09c6 0x14fe21482110e16 0x1184164840509f1 0x10f400d83730552) (w 0x104c3e384830f9e 0x1b143a187690a26 0x137426f84e30ed6 0x812154c4290452)) (q (w 0x1dac209810500f2 0x144c2fb841286e7 0x3a41fa44f98852 0x10f41fe83ff0cca) (w 0x8742e283730a7a 0x14fc31382a90412 0x18ec24686670852 0x19b400a85e10cc2)))) (q (q (q (w 0x19a1bcc3790e7e 0x35423a847904de 0x131c33283ff0a1a 0x18ec11484e10d72) (w 0x34433680150bc2 0x77c47481c6891b 0x34424685698396 0x109c2108105029a)) (q (w 0x123635786c10cda 0x239c33280eb098d 0x19b42fc84e30ed2 0xc6018843e898f) (w 0x16a424188f1116d 0xc22fbc22903be 0x1f7421088af028a 0x15b40138769020a))) (q (q (w 0x19b40d885f70ade 0x72c116848d0d9a 0x5cc40540278452 0x2344160866b0892) (w 0x77c2d480270c4e 0x123426382290396 0x19b42fc80150ee6 0x5340688722804f)) (q (w 0xc621081050bf2 0x12ec392871b03f1 0x156408286270062 0xc604f81b10842) (w 0x10f40a2c46d0905 0x16a4018842708db 0x8b411481cb03be 0x9c26e853d0aca))))) (q (q (q (q (w 0x46c31340278cda 0x9c246c2110063 0x9c4033402786f2 0xff423a84790882) (w 0x364069866510b6 0x109c2108105029a 0x18442fc85e10c76 0x138c3b484e10d72)) (q (w 0x10f443e86648977 0x138c3b484bb11ce 0x12ee360884b0bf2 0x131e23a847d0879) (w 0x1cfc25d84dd1095 0xde433380270cda 0x101401482e6804f 0x1f3c21e82a70592))) (q (q (w 0x13943b484eb045a 0x7742b7856d0182 0x18ec154848303b6 0x10a400a85e10cc2) (w 0x8741b985c48593 0x234416482e78412 0x21c420986270212 0x543b586c50a26)) (q (w 0xaa2084c4290cda 0x19920a2c429028a 0x10f447383fd082a 0x17e433681090a7a) (w 0x426013842906f2 0x1cfc29f80310551 0x1784330863b0cda 0x9e0848027002a)))) (q (q (q (w 0x19941ff80d907d9 0x11d418c82968063 0x1ae42b981098906 0x8a426f84e10e86) (w 0x5cc0bd81c30396 0x19ac45b84470892 0x178431d83cf01ce 0x19320e1c211002a)) (q (w 0x92c16d82cb05ae 0xdce2b482288593 0xb24220854709ca 0xffc28683ed01a2) (w 0x84436281c30cca 0x19b43b986af002a 0xde607386ea8387 0x19941ff80e307d9))) (q (q (w 0x19b4357801506f2 0x17e433381c30c4e 0x19ac45b808881c7 0x143416484408113) (w 0x2241e7866507fe 0x1cfc38584e30ed2 0x9c00a86c50cda 0x70e30887730d5e)) (q (w 0x1d0c35c81090909 0x82411484df09c2 0x11240b981770402 0x18ec33588b7088e) (w 0x8a2084c0150bc2 0x151c27283798236 0xffc28682c90882 0x1b1408483cf0cca))))))) (q (q (q (q (q (q (w 0x47c3b986af002a 0x70c313873f0cda 0x17e40718611004e 0x8ea071c667004e) (w 0x142c220864d05be 0x197c18182970dbe 0x10b41ca83710632 0x1d0c3b48483090a)) (q (w 0x198431d84df09c6 0x712084c2f70bc2 0x70e0e581df11d2 0x5cc0bd81090452) (w 0x22dc22384490076 0x19b43b980150cd6 0x121211dc2110d8a 0x19c12984730636))) (q (q (w 0x1104216826d0596 0x1d0c35c876911ce 0x18ec26f84e109c6 0x19b41ff85e10cc2) (w 0x34406a837304a7 0x19941ff850d07da 0x54108823b079e 0x8ee362866d0d5e)) (q (w 0x9b61b883190f7d 0x15cc10c84c10301 0x1014216842f04da 0xec220843f1066) (w 0x138435c84df0e86 0xca20c0c4e30ed2 0xc5c13881db03ba 0xb2e2398475087a)))) (q (q (q (w 0x10d424082ab04d9 0x1da40c082cb080a 0x138427187430d72 0x19b20c0c03b09be) (w 0x5cc0c082290386 0x19ac45b84470892 0x542f086610c76 0x189c08d866d0362)) (q (w 0x94c0e582288303 0xfb406880d5010a 0xf3c33283ff0a1a 0x8ec313811b0302) (w 0x1abc00a86c50cda 0x42411440858ee6 0x189c01d81770236 0x22dc04484470892))) (q (q (w 0xee33680150cd6 0x1cfc01d83cf0061 0x1abc00a86c50cda 0x9c04286110ee6) (w 0x87a018c66701c6 0x189a01dc22f0396 0x18ec29f82a905ce 0x10a400a85e10cc2)) (q (w 0x21c447a40858cda 0x77c2d487590bf2 0x41404281cb0e7e 0x5421484130cda) (w 0x10341e883d50ed6 0xa22018c0270062 0x10641358859065e 0xd1c38b83c3072a))))) (q (q (q (q (w 0x178433186610c76 0xc6c36140858cda 0xb7c20c80670652 0x10f416d80850c9a) (w 0x139c33283ff0882 0x150c0ef81db0b52 0x198431d866d0e7e 0x15942aa853d0bc2)) (q (w 0x72c19a809f0422 0x21601884dd0e16 0x77c2d484e70e7d 0xc426e83790396) (w 0x199c33680850c4e 0x77c47486f081ab 0x19b411481cb0e7e 0xc401384dd07a6))) (q (q (w 0x38c11184c681c7 0x14f433683ff0aaa 0x1cfa071c6650062 0xf4c071822f0076) (w 0x9c042862701aa 0x9e333803109ba 0x10a421e848d0289 0x14f400a86610c76)) (q (w 0x9c33680310aca 0x1dcc21b86dc804f 0x184439f80890e3a 0x19b445b866b002a) (w 0x109c37385548063 0x20ac336873108ea 0x2cc33283ff0077 0x5942fc88b70062)))) (q (q (q (w 0x216108866d004e 0x115424781730239 0x132c23a845b08c6 0x109c41840898d72) (w 0x3242ad848303f2 0x138426a856b0456 0x8442f086610112 0x22630883e90c4e)) (q (w 0x13540b984cb0e0d 0x84422d80c908aa 0x11ba064c6110c4e 0x120c2b780d590ea) (w 0x10dc1fa80d10192 0x184439f808907fa 0x17e40b681690166 0x9c0b7858d02ca))) (q (q (w 0x189c04282110cda 0x38e06d83ec8113 0x12b408a84d70dae 0x128c2478173096a) (w 0xffc22d846308aa 0x38e1ff80e28213 0x19840d881090075 0x5b40b480150bc2)) (q (w 0x84401381650bf2 0x19b41ff8667010a 0x32645580c88077 0x414115855b03f1) (w 0x157c21084e5093a 0x3243988475084e 0x19941ff803b0e7e 0x17e40ad80850112)))))) (q (q (q (q (q (w 0x19b4333802702ca 0xdd201dc6270422 0x6740c180390002 0x12b4071852f093a) (w 0x56c251848f096a 0x5b433682110bf2 0x54013816902ca 0x7e2000c6610bc2)) (q (w 0xfb42ad80d102a2 0x139424e86af0456 0x118c23a855f0aaa 0x17e40ad80150002) (w 0xffc108802702ca 0xf4c221882b0cda 0x56c0d8874d0cca 0x189c01381650bf2))) (q (q (w 0xaac21d40018076 0x15d4033841909e6 0x11e4231846104de 0x1d0c35c850d08ea) (w 0x1cb43b486d709ca 0x5b42bc8489106e 0x10ea01cc3ff0422 0x1e9c164826f00ce)) (q (w 0x1abc35c87690a1a 0x18ec26e84e109c6 0x2161ff80150bc2 0xffc00a88ab07d9) (w 0x14bc24e825a8113 0x8ac2ad815b0112 0xe4108816d010a 0x19842f080150cda)))) (q (q (q (w 0x9c0b285f90c76 0x199c01883cf0cca 0x189c000873f0076 0x1abc0444039804e) (w 0xffc01c84750aaa 0x1cfc01883cf0cca 0x56c313803b0002 0x199c01381650bf2)) (q (w 0x17e40ad87ab0cda 0x6333802702ca 0x236c2b281e50c99 0x19ac45b824f0906) (w 0x542148211016a 0x16340b285f902b6 0x19b41ff802702de 0x17e405986650002))) (q (q (w 0x13e2018c02702ca 0x1cc42b281db0ed6 0x13e201cc4290906 0xe410c82210eda) (w 0x542f0866111a2 0x189c0b6816502d2 0x2cc33283ff0062 0x401381650bf2)) (q (w 0x35429c40318cda 0x10a40aa81050826 0x1cfc3088001002a 0x16340ab80d10062) (w 0x5942fc815b02de 0x1bc4104031804e 0x55408287b50073 0x56c00a84290422))))) (q (q (q (q (w 0x5bc2c681650bf2 0x552000c001004e 0x5942fc815b011a 0x43138031004e) (w 0x563d984128003 0x19a2013c7730f79 0x16c40240018002 0xee007837c8063)) (q (w 0x5bc268408582b2 0x1164192830c8113 0x121c2078380816b 0x356256848e8193) (w 0x1c2a071c0ab0135 0x43c3b8410982ca 0x47626e82288237 0x7d20a2c1070299))) (q (q (w 0x4044474151821e 0x60e0b282a48303 0x16f20cec45d0ba5 0x58c3d241c383aa) (w 0x8cc11b834483cb 0x5ae0b5822e8477 0x1682129c21d0b85 0x1ad210ac6c7042a)) (q (w 0x7542c2425b82ca 0x8742e842898b36 0xb2602280688553 0x15f2165c2730a9d) (w 0x5fc26942e782ca 0xc363c387068607 0x196218bc0d907dd 0x175218cc6570852)))) (q (q (q (w 0x75432e41c38386 0x75445a43258c1e 0xbf422643358742 0x1dc249434782fe) (w 0xdce1e7888286e3 0x33a1b8c07506e1 0x233431b4135826a 0x1a721bac62f0c66)) (q (w 0x1a621bcc637021e 0x18ca1c0c633021e 0x1a1c06743a18c06 0x103e128869287df) (w 0x121a20ac591019d 0x1f640e344198632 0x111e45082d6886b 0xfca237c82f0d3d))) (q (q (w 0x11bc350447387c6 0x12361ff86d088df 0x22ea249c2630d55 0x4ea23fc47f07a2) (w 0x10a40cd44a3853a 0x12d62ca8597095b 0x1a7c34c88c90531 0x130621488268977)) (q (w 0x1c8a268c5cb019d 0x11441fb44d581d6 0x10261ed840887ef 0x232a089c0bb0225) (w 0x8dc13644518176 0x2f605e87fa84db 0x133a275c3cf08a5 0x12ec34944cf8762)))))))) (q (q (q (q (q (q (q (w 0x1fc2a544bb8d42 0x3440e044f980be 0x142e44a86268383 0xd0c1a082510ce5) (w 0x8ee11d863a8a73 0x22c229fc3590b65 0x16ba2a5c6d1105e 0x11ba2a7c66506b2)) (q (w 0xb94276446f8a96 0x11d41ff88de89db 0x13b21f7c3ef1182 0x1fa443d44ed85c6) (w 0x4c22a5c30b0fae 0xfdc0e441318652 0xe6c32742818502 0x156601f81a087ef))) (q (q (w 0x5322adc119019d 0x12e4116456982ca 0x15ae128865a8973 0x1a520f3c51503cd) (w 0x14561a083430ad6 0x7020b5c1dd02d5 0x2c42a941c18396 0x15b607180808ad7)) (q (w 0x724366817302a1 0x12e411680d109ba 0x225c2d34151821e 0x170c32a80a30752) (w 0x204c1d9816f0cba 0x15ac407805b0002 0x189405187908973 0x5cc00083b30b86)))) (q (q (q (w 0x3ac26a81c90396 0x16c037807b0972 0x16c04e856b101e 0x149a25cc05b0e8a) (w 0xea434c458d8782 0x165e34e86910b62 0x17542e883a90b39 0x5460a8875d041e)) (q (w 0x18bc2f0c3a90b45 0x165c0a886370c66 0x1fc00088971052 0xea43024151813a) (w 0x18042cf87c30bef 0x163409381510c12 0x2ac04f88970ad6 0x27403f80010136))) (q (q (w 0x5c2093c05b0972 0x14c40ab87f101fa 0x27403f856b01ca 0x59c093415180b6) (w 0x16c25c809b02a2 0x546087827a824f 0x54431b85e10c65 0x1d7408785fa82a3)) (q (w 0x54431785930b9a 0x18042fb859e82a3 0x1f0c2cb81510c12 0x233c1af846882a3) (w 0x59e09388890352 0x21ec1a7830504bd 0x3f42ad41a98fd2 0x1c1213dc15702b2))))) (q (q (q (q (w 0x18444244b980fe 0x1d1417d87e1024e 0x59c093806105f7 0x8742df416787a2) (w 0xc2c1ea83fa8b1b 0x59c075875304d2 0x1d9c0d44167824e 0x59c17d830b0fae)) (q (w 0x11e2093c12700c2 0x1abc35c83eb117e 0xb8c17284dd09c2 0xffc0b786e10d7a) (w 0x104000416783be 0xc1c12f42e3824e 0x97e3f4887b069e 0x49c17dc56d0e09))) (q (q (w 0x19521f5c2e300c2 0xbea2b6c6730762 0xf4417180610582 0xc443f542fb824e) (w 0x207c23a43218642 0x12ec25a83ff0112 0x138c3b986b90ed2 0x8bc0b984dd09c2)) (q (w 0x200404f81c903be 0x1c1444b809b09f2 0x184190856d0ffa 0x15ac3e1812705c6) (w 0x7fc43544b587d6 0x14c41d787ef030e 0x1c1444b83eb096a 0xbee171806105f6)))) (q (q (q (w 0xc841d7c84107d5 0xf4417d83e70ff2 0xbee1718061024e 0x1962218c2430861) (w 0x1c3225ac6770762 0x20140ef83ab001e 0x26c1f58801013e 0x1ff41718061112e)) (q (w 0x12d411e8043024e 0xb8c030825f0862 0x20141f543ab824e 0x10c42b683ab01ca) (w 0xb8c030812704be 0xf9c1d743ab85f6 0x66a1d5c3ab07c2 0x8bc27187690f46))) (q (q (w 0x7243e181cb03fe 0x13e404f837f0e46 0x1c1404d856b07d6 0xc843fe856d096a) (w 0x49c17d83ab07a6 0x163a17dc2e300c2 0xec439d43218762 0x1dd426443ab903e)) (q (w 0x18414084d4875f 0xd7c188826901d6 0xbec3a981270602 0x1df42df412785c6) (w 0x131c11442818a56 0x1abc272853d0aaa 0x77c37042e38a5e 0x1fdc1c642fb87fe)))))) (q (q (q (q (q (w 0xa060ef82808603 0x169a188c3a90b4d 0xecc32e43eb8766 0x197225dc66d0863) (w 0xc461d986550622 0x13f2295c21d0e69 0x19742d385c308ba 0x2ac00083b30cb6)) (q (w 0x10c227ec09f015e 0xfac27e800106b2 0x18a21f5c0af0002 0x1c42218c6250762) (w 0xf2c14a447388e6 0x13b4259852309f6 0x1da420c87cf073e 0x1014230876b0e86))) (q (q (w 0x1cd426e84df09c6 0x5bc35e87270e26 0x203c0ef8359043a 0x2ac05885a70b86) (w 0xd9c1b7809f015e 0x203431c86511026 0x163a14ac3b30632 0x162a20cc3b105c2)) (q (w 0xec42e343218642 0x1de424144b38b86 0x155417b844a89f7 0xd4c3f484770fae) (w 0x1dcc17b84c88897 0x8ac02384dd069a 0x112c1e1809f0dd2 0x75422e817f0422)))) (q (q (q (w 0x936126828e8897 0x7540bf83af0e15 0x69227ec16f075f 0x2a61b080a90566) (w 0x3640b282e307d9 0x15ea171c1d507fe 0x186c2c2860b05c2 0x1cd21b0c61d0c1e)) (q (w 0x2ac04f88c90552 0x14ae1d5852a8b2f 0x10fc243841907ed 0xb840b7857087ef) (w 0x8ac40f883909c6 0x28c2bf45718e6a 0x1786050852a8b3f 0x722fbc3bf0f59))) (q (q (w 0x7621182c30272 0x10a4161c3b10ce9 0x195a211c4b50632 0x75404142c38586) (w 0x13042b845f9824e 0x2c404f821d0e6a 0x1b8a2ffc5970bf7 0x21fc1e3869304d2)) (q (w 0x13ec15784a70a12 0x1a1434c88c90ae6 0xcc4343869f0c8e 0x1a6a157c3d506de) (w 0x142421483c910fe 0xffc25384fb0952 0x10ea1edc3db08d6 0x11d4260845d118e))))) (q (q (q (q (w 0xf6e32283da894f 0x11ac27d8429085a 0x1ae43b482af094e 0x138427187730e86) (w 0x1e4c10e84dd09be 0xd6c1ae836f0662 0xabe058809f0bfe 0x10a410e845d09f5)) (q (w 0xabc2d885b30b6a 0x65a157c0af013e 0x5bc2fe84c185c2 0x170c2c0859d0b9e) (w 0x2441c745098ba2 0xabc18588230123 0x2ac05780b10a12 0xabe2fb85f90786))) (q (q (w 0x14c38c8387012d 0x1dec04f80a10b5a 0x172c467821d0d16 0xe9c12483e107ce) (w 0xe1e1ca83a50746 0xabe2fb85f9055e 0x1a41e1832f0fa9 0x72c10a8053015e)) (q (w 0x1302034c68f024e 0x17542cd879302de 0x27c05580b10d42 0x1a7403487f30786) (w 0x17dc157865d0d1e 0x1cf43c1838e855f 0x1a7c225863300fe 0x22441c432f8d0e)))) (q (q (q (w 0x15c427d846b103e 0x721d2c0b1013e 0x2441a6401d8536 0xf8c44883ee8123) (w 0x3341f080c70196 0xe94213801d0492 0x138427186b90ed2 0x27c2fc821d0f26)) (q (w 0x24418280b10156 0x49c041832f0786 0x16fa197c5f7055e 0x924225873d00fe) (w 0x20c19785cb0ba6 0x24418280ab024e 0xc2c2fb82af0786 0xe1c2fb83c30122))) (q (q (w 0x72197c5f70bf2 0xb8412484e30116 0x166c182879302de 0x2c404886a10baa) (w 0x1a3c1e1809f0156 0x197434787f300d2 0x762fb82af065e 0x19e419481770ab1)) (q (w 0xe6c203863d0bc6 0x121423a835b06ba 0x1d0c10e83ab0a56 0x1e4c27086b909be) (w 0x1a609387ff03aa 0x684045c3cf03dd 0x65401f856d08d2 0x178c23a829707fe))))))) (q (q (q (q (q (q (w 0xe6c1ce847b0c7a 0x1eec2b6403f8ffa 0x102c07a840301a2 0x148c0768011079a) (w 0x1b3c1ae84ed0652 0x18e42ef829708f2 0x5bc09387ff03aa 0x12d421483dd0d72)) (q (w 0x118c23084430846 0x178c14b40918ffa 0x2441d880890c7a 0x12d43fe846108c6) (w 0x90c1b9856c8123 0x121423a803f07fe 0x109c21180690122 0x1d0c35c876907ee))) (q (q (w 0x137c27084e30d5e 0x8743c9816f09ba 0x12d425988010642 0x27c05580af0162) (w 0x49c3ff81d50786 0xfe00e85f70ffa 0x28c400884f0641 0x15bc27287930142)) (q (w 0xb0c25a821d0f8e 0x1ff409387ff03aa 0xfc16984b3072a 0x1ce2034c01d0ff2) (w 0x92402182bf0e8e 0x15b418382b305c6 0x12d41e283cf10f6 0x49c3ff83b90152)))) (q (q (q (w 0xfc16985f70ffa 0x1a6034801d0ff2 0x14c38c8797012d 0x1dec04f80a11002) (w 0x12cc10e80690756 0x75401f839505a6 0x743ff87f90ffa 0xa3a00ec1270bee)) (q (w 0xea201fc2430612 0xa542d3880f02de 0x204c04f80af0162 0x1bec1b640698766) (w 0x1fcc03483c30123 0x740008367100e 0xd9c40387f3007e 0x116c0454097803a))) (q (q (w 0x5bc39a84f10622 0x203c10e804b06b2 0x2bc05885c30b4e 0x7541d9809f0156) (w 0x12c28286248117 0x115c2d3807f02e6 0xc241b4832b071e 0xd9c40387f30122)) (q (w 0x21342e140918766 0xecc04583c30122 0x25c00080831026 0xd9c40387f3024e) (w 0x24600e84bb003a 0x1cd404bc3590b4d 0x82404c809f015e 0x18940b9807f0406))))) (q (q (q (q (w 0x196c40f87210666 0x404183b303aa 0x741b384bb0122 0x2942c0401d824e) (w 0x8543c940918142 0x2a6093809f015e 0x2c42d681670b21 0x3b61eb809f015e)) (q (w 0x16720b3c7770039 0x1df42c041778b3e 0x35c07a41959072 0x1fc2b040118022) (w 0x3d60938309104a 0x1bc03f831502a1 0xb5c006800f013a 0x2c416a829d0ede))) (q (q (w 0x10404f80ab015e 0x7f400e81670002 0xec433c401d803a 0x97416741518cb6) (w 0x59e00e836706c6 0x90411e805d04bd 0xfdc008806683df 0x1da431c85df08ea)) (q (w 0x138c20c87430d72 0x1b3c0b784df09c2 0x20041908793043a 0x2ac05780b10966) (w 0xffc09387ff013e 0x1e340d284228023 0xa7c0f783ab07a6 0xffc00883c3072a)))) (q (q (q (w 0x8f425a81670ada 0xd8c3fe85f904d6 0x2008c01d06ce 0x44020801d0eaa) (w 0x19e0ca859a8023 0x6a20b3c16f05f5 0x44120823d00ba 0x1a40004195803a)) (q (w 0x20c045881280d3 0x22e25d81270002 0x6962e283b30b85 0x65425d808b00d1) (w 0xc42034c19507d6 0x2940b785370e56 0x22e1d985a70096 0xbc019813f0041))) (q (q (w 0x22c407809900f6 0xdac141827703aa 0x98400080831026 0xa5c23c40218786) (w 0x13843a186b9090e 0x1e4c230846309be 0xbe1ac80a10e6a 0x177c01786fb0711)) (q (w 0x204c1d981d50c72 0x69410e80010106 0x12ec0938395074e 0x84008819500d2) (w 0x4400e823d024e 0x4603481950976 0x8633583b30cb5 0x72017c3110cc9)))))) (q (q (q (q (q (w 0x13ea008c0110d4e 0xecc307401d843a 0x16a2034c1270c22 0xb3a045c5a70766) (w 0x2242ca413f84ca 0x4416d8166832b 0x6a61da801082cf 0x65e0b781970bf9)) (q (w 0x2c440083210d8e 0x1ffc00882db015e 0xb6c0cb41ef824e 0x28400e41978022) (w 0x7bc3d68366803b 0x1a420f7c2c3096a 0x8540cb869d02ce 0x42031c12700c6))) (q (q (w 0x1fa409f41fd8782 0x7bc12ec01105d2 0x16440ec819684bf 0x1a3c30b86830d0e) (w 0x7bc177812704be 0xd9409f425f8022 0x7bc12f825d0b5a 0x18e052806283df)) (q (w 0x7be02081ef0001 0x8b40e9821d0b39 0x1f3c2a384e50d7a 0x9760b7801105b6) (w 0x97e00883bd058d 0x441de888903dd 0x13741cf802684c3 0xf1c1ae835b0efa)))) (q (q (q (w 0x1a4c2ff88c90152 0x1a142e885b30d3e 0xdbc12f86a10c8e 0x2ac04f833103de) (w 0x98409380af042a 0x1fcc12640278d32 0x7bc008827d0616 0x9e01387ac84bf)) (q (w 0x166434d857b0c69 0x10a41ce83da84c3 0xe942b98405085a 0x7bc1b784a70bf6) (w 0x2ac284821d013e 0x166a132c0b1015e 0x984132869d04ba 0x27c00882db06c2))) (q (q (w 0x137c3a184dd0ee6 0x138c3b484e10d72 0x49c10a85090152 0x98605880af0156) (w 0x9961c882b10541 0x441db826100fe 0x986013833103de 0x166434d81970b69)) (q (w 0x8440b7858684d7 0x1d0c3b484830f9e 0x117423b85570aba 0x9de214801105b6) (w 0x9dc2cd81970b6d 0x1a7213bc127042a 0x19c3be819708ba 0x854048850904d6))))) (q (q (q (q (w 0xbc413a80570712 0xae41d183a70fe6 0x7bc0088127072a 0x9aa02bc25f004e) (w 0x187c35181d500e2 0xebc2d14067824e 0x160213ec16f032e 0x15fc00e809900f6)) (q (w 0x20c214845d04fa 0x18c213ec071024e 0x49c30d859509fa 0x9f62fc81ef04fa) (w 0x9960f782650021 0x1754141c0a30af5 0x9f434e859b0c6e 0x19c132807f00f6))) (q (q (w 0x93417b830505e2 0x7bc00882db00ae 0x9e013825f04c2 0x91417a80b10f59) (w 0x9e00880270482 0xc0202bc7290021 0xba412487e9060a 0x7bc02b801105da)) (q (w 0x3b43d64057804e 0x1e54294867f078e 0x1a3c3418687119e 0x31c1f380cb07c6) (w 0xb1402b80cd07c2 0x9e19881ef004e 0x189202bc6870491 0xa0c40740678e42)))) (q (q (q (w 0x1c84010803f05e2 0x7bc00882db03aa 0x9c403880d00d2 0x40d283b30c4a) (w 0x7bc132807f00f6 0x9c40984bb0352 0x5cc18486ca807f 0x87427885970e6a)) (q (w 0x16cc363804b06b2 0x27c05580af0ba2 0x1a84013866903de 0xbb402b81270c3a) (w 0x3b601f801105d2 0x43c021885d02b1 0x10e00882ed020a 0x1ecc20b83c501e9))) (q (q (w 0x85c02181f909ae 0x1fc03d86330ba2 0xe341c7828700de 0x15c07686990612) (w 0x7bc0d482e905da 0x187202bc011007e 0x18ca07ac12703aa 0x1a7c07a87210f1e)) (q (w 0x19a40f780ed00ae 0x49c30e86a1004e 0x9dc390863080af 0x4401f82ef04d6) (w 0x754013800100ae 0x1674051825c81db 0x10c3cc40f58afe 0x3d40cb80910b0e))))))))) (q (q (q (q (q (q (q (q (w 0xc241c7806f00f6 0x16b2021c01105de 0x10c1248591032e 0x4417682ef05d2) (w 0xff406887088087 0x18c05284010be2 0x165431885b102de 0xb6c0ea81fd0086)) (q (w 0xfc02b801105de 0x9c00081a903de 0x16140cb85a08087 0x49c10a80430c36) (w 0x15c008803f05de 0x18e02788968087 0x1b1c0cb40438086 0x166c03180f58b6e))) (q (q (w 0x49c02186210d3a 0x15c008803f05de 0x2254390826a8087 0xfc17780ed042a) (w 0x9c00080570022 0x9dc30d40ed824e 0x854076826b1136 0xfc1778027024e)) (q (w 0x18c02180570022 0x188407a8056804f 0x9c2cd869d024e 0x18c008803f05de) (w 0xb443e58098804f 0x7bc013807f0722 0x9e008803f0352 0x841d981d900cd)))) (q (q (q (w 0xfe03480010976 0xc840b382c70ad9 0xeec1b380a10ffa 0x21ea021c4b50022) (w 0xeec02182f1060e 0xd9c3fc80110966 0x15e05587ac8087 0x1322021c3670086)) (q (w 0xf741cf877304da 0xa0426e804906ba 0x1e4c36a85e1003a 0x76402084b30142) (w 0x1ffc0a8817f0756 0xd9c02b8431024e 0x7640080430ffa 0xa6c3b387e91111))) (q (q (w 0x10e01386e50616 0x204c1e787a70ca9 0x5cc22d86b908aa 0x1e4c282844f09c2) (w 0x12c1d980270142 0x12ec1ac806903b2 0x19e03d83768093 0x189403380490349)) (q (w 0x7402180010766 0x6a4021808b0352 0xf043d6401d803a 0xfc076c0110093) (w 0x3b4045401d803a 0x1241b3401d803a 0xedc3c7403f8022 0x59c01740498022))))) (q (q (q (q (w 0x9d4052816f0d7e 0x924409880f04fe 0x22c25d830905e2 0x124021838f100e) (w 0x4401f807f0e7a 0x2042017c027003a 0x5cc103811f0046 0xd643b9864d0992)) (q (w 0x874054873509ba 0x2ac05881a5101e 0x1a40ec8027013e 0x843c784bb08ba) (w 0xe3c17b80ed0116 0xbc01f807f0092 0xeec09f401d803a 0xbe00e80218022))) (q (q (w 0xf8442c83090a01 0xbc00080410aee 0x7417682e9004e 0x84000402f8022) (w 0xf4a010c01d0082 0xbc0108577016e 0x4400e82e9004e 0x2440bb401180c6)) (q (w 0x168c05085be803b 0x9e29d84ce8043 0xbe2d580a10b8d 0x6ea01fc0110549) (w 0x1d22020c1d701ae 0xffc0444043813e 0x1a60b282288093 0x1e7a045c215045d)))) (q (q (q (w 0x1612048c011042a 0x156a054c59301b2 0x2de10282030316 0x3b632b83190825) (w 0x1aca07ac1d50f6d 0x36430e4127878a 0x4428f413f8d26 0x59e008833e82a3)) (q (w 0xd120bbc0110685 0x441c1418b8022 0x696008875a832f 0x21da0d4c011105d) (w 0x4436241ef8022 0x81600886d283fb 0x1222103c011049d 0x4439642418022))) (q (q (w 0x9360088836848b 0x15e2127c0110de9 0x440fd425d8022 0x4e008801283f7) (w 0x144212fc0110f15 0x4436c42618022 0x9ae008834a84cb 0x1b6a136c0110ebd)) (q (w 0x4442942758022 0x9f6008885084ef 0x15f213fc01109a5 0x4406442818022) (w 0x46e008811a8193 0x60a141c0110a41 0x4435a41838022 0xa5600886b0851f)))))) (q (q (q (q (q (w 0xb9a14bc01110d9 0x4412d429d8022 0xa86008830284b7 0x1232152c01108dd) (w 0x4429c42af8022 0xace00886d08563 0x79a11dc0110475 0x4428a41e78022)) (q (w 0xae603781968023 0x4a15fc519049d 0x219c0bb415582aa 0xb1e0ab80128587) (w 0x1f240ad874d0025 0x3cc20442cf845a 0xb460fe84dc81e7 0x472169c7430499))) (q (q (w 0xdec31a411d83fa 0x4a16ac2d10e16 0x56c0b282e38d76 0x1a8c34f81df05aa) (w 0x2942cc80a10ba6 0xa7a16ac8f30b6a 0x43c0fd429f85ae 0xbb610e87c885cf)) (q (w 0x1fd2178c0ab0e9d 0x13e40e342f588ba 0x54217dc05d043e 0xbf40cb415185fa) (w 0xc0e0fe889e8603 0x79a182c2fd0315 0x153412240a5814a 0xc4608f858283cf)))) (q (q (q (w 0xa0218cc76904b9 0x13d4126432182de 0xcbe24f82408657 0x215a198c7b304b9) (w 0x612199c42903fa 0x6dc0dd8219006a 0x5a427288750456 0x616181824102da)) (q (w 0x65a091c1230401 0x183c30d82fd051a 0xb4c243433f8c26 0xaee15d86208687) (w 0xb7e16f82dd09e5 0x93a1a2c0a304d9 0xd2e12882c38586 0x9da1a1c2110685))) (q (q (w 0x219c127435b88ba 0xcc6198841686bb 0x97a1b0c1d50c6d 0x5fc0fd4363820a) (w 0x120c18f846683f7 0x7f42b282110686 0xda61ff87a086cf 0xdae0ad8165058d)) (q (w 0xc121b6c1650f9d 0xb4c3e3430584a2 0xdbe08f842085a7 0x33a079c27301e5) (w 0x2721b9c0f90f12 0x16c3ef43838ac6 0xe2604f8552870f 0xe36007800d1009))))) (q (q (q (q (w 0xe1e1c6838705ad 0x41442081270ad1 0xe12093c7d3035a 0x11fc45d8209078a) (w 0x19741ff81270fca 0x87c0b286550396 0x4c07080d10cb2 0xe1c01880eb01ca)) (q (w 0x38636b825c8063 0x4dc1b988c30955 0x6ac07c818d1012 0x6340e281c909de) (w 0x49e05d825481f3 0x1bfc43780ff088d 0x124c0a1413784ce 0x18da0d5c41f04c6))) (q (q (w 0x14b212ac5a303be 0xd84305426381ee 0x18740ea86a086c3 0xe160ea832c86e7) (w 0x16321c3c16f051d 0x9440b343918422 0xe7600786ea82cf 0x49a1cfc40f0cb1)) (q (w 0x7dc0fa80170256 0xe9643a8240824f 0xaea1d4c04703dd 0x1e9434e42bb9136) (w 0xf1c28643ab8c36 0x83c2e143af84a2 0xece08782968763 0x19d432f83af0ce5)))) (q (q (q (w 0x83c14b43b58cf6 0x77c2ce420f80e6 0x8c40a2848e876f 0x5f20a2c1cd03a2) (w 0xab4208404d809a 0x604456417d854e 0x13740d9870a8303 0x43c0fe811b052a)) (q (w 0xf1c31741b38422 0xcec0dd42a78c62 0xf3429284c50566 0x21d412e86d707da) (w 0xbbc3e242ad8482 0x1a2445e86608773 0xeee1ef83d90cde 0xef618081a50b8d))) (q (q (w 0x9ec1be81871119 0xc0a0c3c0e50dda 0x5c213dc7c50712 0x61c0ab8119018e) (w 0x4a0c3c0e502b2 0x1ccc0e5818704f6 0x12b434d4187908a 0xc0a13dc6950d46)) (q (w 0x15ac0c343db8f86 0xf76108811a830f 0xfae241854311b1 0xc0a1f7c0e50025) (w 0x47c42a43f782ca 0x100e1ae818a8803 0x10260ad816502a9 0xe44197440f8506))))))) (q (q (q (q (q (q (w 0x105e06287e68823 0x12a41e680e107d9 0x134408d8129091e 0xffc0b981890026) (w 0x17340e280d101ca 0x1540f081c70b7e 0x7740e1821f09ce 0x17240e583b703b6)) (q (w 0x174422185d50b72 0x227413485f28237 0x62600587148253 0x17141ac88970b39) (w 0x6242ea83530252 0x3c3e083f28253 0x1f041fa41e18baa 0x138435c812903c2))) (q (q (w 0x4e415e41298baa 0x5bc2048581005a 0x8ac114809f02b6 0x174408d800705a2) (w 0xb441b58228805b 0xb608d85d1005a 0x46e01682c10721 0x48209cc0f50489)) (q (w 0xc640cd412181d2 0xdac37585cf0852 0x91407a80d10baa 0xe4409085cd07fe) (w 0x17442ea811b0b7a 0x36409c40f5805a 0xb41c882c10b7a 0x17441ff80f50026)))) (q (q (q (w 0x6040e3402d8baa 0x404456411b81d6 0x6fc2a2410187ea 0x6bc22a41398202) (w 0x167403580450eca 0x22741fe85c50a92 0x1b8c23983f3047e 0x172c0688007001e)) (q (w 0x46c09c85bd0baa 0x1e01685cd0312 0x22404f82bd0b01 0x157427287690de6) (w 0x27c37940458abe 0xd642ce812900da 0x1714022847906a6 0xff406180ff0b86))) (q (q (w 0x22b4004826704d2 0x4e400383fb07ea 0x17340c4811b0386 0x175407a8013005a) (w 0x40c20540078ba2 0x71c0e14009850a 0x414207402d8396 0x81418d8480808b)) (q (w 0x8a43c084f308c2 0x1ae0fe856509ba 0x72c1db84e70385 0x101403540f58baa) (w 0x1ae0fe853d087a 0x1184231827111a9 0x1ac21c82070566 0x16e42e4804502fa))))) (q (q (q (q (w 0x1ecc20985d50b82 0x3d441f842904ba 0x10a41e881fd0a7a 0x1c1e285d5081a) (w 0xffc1b5843c808b 0x11f417c40f58baa 0x9bc23180f50652 0x16e415788cd063a)) (q (w 0x14f426e85d50b82 0xb207ac1fd0aaa 0x3d41db81c300aa 0x1f4428683ed01a2) (w 0xf3c2e683ff048a 0xf142ea80450b9e 0xc0a003c5d1000e 0x3c016804586d6))) (q (q (w 0x112016c5d1069e 0xb4030800b0386 0x18c2ce402d8ba2 0xd4c01685c506b2) (w 0x217c000402d8baa 0x17542ce8359008b 0x120a07ac071005a 0x4c2081c229086e)) (q (w 0x46e0ed81dd08e2 0x13cc1ad82ab087d 0x86411287810652 0x46c23a84070206) (w 0x3d42e2835706aa 0x137429e85550aca 0x17240ce85d103fa 0x1c2e985c10b72)))) (q (q (q (w 0xe0a016c02d0baa 0x27c18140f580b6 0x26c0e5858102c6 0x3d42dd805b107a) (w 0x17340f885c281eb 0xbec26a85c5030e 0x210c03f85c701ea 0x3d601680070ba6)) (q (w 0x1c2e981a90ba9 0x175407a83b7005a 0x175444b83b681eb 0x21e4208410380b6) (w 0x3d602d80f50206 0x174c07a81c30351 0x1e01685d5000e 0xb61db82f50b39))) (q (q (w 0x35c159833b0ec5 0x21d41ff81d70082 0x5bc2ca40418482 0x3d60d1813481af) (w 0x3d2081c0ab0aa5 0x53c29881c904c6 0x11142a8836681eb 0x84c209825f0aea)) (q (w 0x127412e87b30852 0x46e10883330482 0x46c22282cb0879 0x1da4109841304be) (w 0x90424e825d0f66 0xaac1088333063e 0x1d5a094c4290686 0x744155812904e6)))))) (q (q (q (q (q (w 0x1da43858283087a 0xc7c12084e504ba 0x10a41a182110666 0x46c12c80128253) (w 0x17bc094815b02ca 0x18dc34e868d0c96 0x6e4049827e8237 0x46c0e68175065a)) (q (w 0x844120887509ca 0xcb40c240938c6e 0xfd430f80d103aa 0xff445886070a36) (w 0x17b4141826102ca 0x1a8c20683d50d12 0x196a08dc24109ca 0x81c166846105be))) (q (q (w 0x59421c85750c0e 0x1a2432485ed02b6 0x1a7a094c2db0852 0x4e616a860707ee) (w 0x16d409c81df0d45 0x211a0a7c83d0273 0x87431a85d3014e 0xb5414781390422)) (q (w 0x181c0a7859902c6 0x187c02a85b4814f 0xc0c35181d503be 0xb54053825702b6) (w 0x4e60d1874080ab 0x29c188832d0c69 0xfe20a7c1d505aa 0x1a8a07bc0ff01ee)))) (q (q (q (w 0x3a4053416383aa 0x187a0bac0a702ae 0xc0c0e5816309aa 0x58e0ba815b05aa) (w 0x5d616a811b0d3d 0xa0446684630251 0x15543d9811b03aa 0x1a7c0fe825d0d46)) (q (w 0x1a6c0b1869505aa 0x7f426e814e8237 0x5d208dc6a30236 0x5cc08a81298252) (w 0x72c24781c50962 0xfc196854302d2 0x51c34485ed0422 0x1ecc120849d014e))) (q (q (w 0x1a8c0d3805504ba 0x1a7c0fe84dd05aa 0x9ea02ac11b0c3e 0x18d4274869b0252) (w 0x29c35181a700aa 0x14f426e83d305aa 0x1a7c12e87b303fa 0x1174199405582c6)) (q (w 0x45601185a6814f 0x15fa08dc16f04d9 0x1ec402a412982de 0x1adc0a481f4829f) (w 0x12c30e414982fe 0xd6433d41638b66 0x5dc0c582fd0b56 0x5de22c805482eb))))) (q (q (q (q (w 0x1a6208ac1150afd 0x117413541819166 0x9da0c3c2fd030b 0x49a0c4c399085a) (w 0x49e078817f039a 0x1520cec74b00a9 0x115402a41af8616 0x75e2298054837f)) (q (w 0x1520f0c45700a9 0x110c1ea41f1879e 0x87e1838054840b 0xc3a11fc30900a9) (w 0x110c18942598886 0x6360c6805484c7 0x152134c44307a5 0x1b2402a426f905a))) (q (q (w 0x9ce35f805484e3 0x15213bc50700a9 0xeb402a427b8ace 0xace3ed8054850b) (w 0x230215ec4430d15 0x210402a42c18886 0xb362b080548597 0x15216ac35100a9)) (q (w 0x221c02a40b5816a 0xa9622182a485bf 0x15217cc4eb00a9 0x110c00842fb8a96) (w 0x2de05b80548023 0x152183c7bb00a9 0x3e402a40318062 0x646221819081f3)))) (q (q (q (w 0x152184c4c300a9 0x110c1dd4055871a 0xc3e22188a48617 0xe0a188c6f70c65) (w 0xefc0a1431380ba 0x50e02e809b001e 0x7f426e80710115 0x27c0a1815702b6)) (q (w 0x1c6189805d0136 0x7e20a1c2bf032d 0x1cc1cd82170192 0x7e610a83028193) (w 0x5210bc17f03dd 0x22a200ac25d078e 0x3cc21e42bf87fe 0x2bc10a40f3887e))) (q (q (w 0x75e17b81d68627 0x13a218cc211065d 0xf1428e431b83e2 0x6da18ec12101d2) (w 0x8940a440dd81ba 0x16b405085ca863f 0x105405184d08653 0x166c05185d48667)) (q (w 0xcee08f82048147 0x12da1a1c1d50455 0xcaa19dc8550676 0x23cc10a434f85fa) (w 0x21bc0ad811d051e 0xb0a1adc20906a3 0x1fb40ba42c38fda 0x226c0f78173106a)))))))) (q (q (q (q (q (q (w 0x91428782150586 0x1004102804f0002 0x94c146867a840b 0xcfc1d58281077a) (w 0x1bc03f8079013e 0x9343a8809d0136 0x812161c24109ca 0x100400082c3008e)) (q (w 0xd44074815702b6 0x4c2074c33b06b6 0x23341aa8357039e 0x19042f283d704ea) (w 0x9343a186b907fe 0x1f44020825d0ed2 0x1c40094041848a 0x520e7c62d0263))) (q (q (w 0xaf413540158852 0x124446f83c705fa 0xdbc038851b0d06 0xf8c06580c7019a) (w 0xf9c165867107ca 0x34414a420587c2 0x108402d81050392 0x29a0e4c3e507c2)) (q (w 0x72434181230412 0x1a1c0b2832b02e6 0x124417e868f0582 0xf841f382cb0ce2) (w 0x32c06382050026 0xdec0034123819a 0x10c14741c9843a 0x1a1c0b281c90087)))) (q (q (q (w 0x10e0b280428393 0x81400981c90245 0x72602388788247 0x91c1f383e104ed) (w 0xe5c0bd83ea840b 0xcac35c874309ba 0x91412681fd04fa 0x1a1c17e86410bca)) (q (w 0x124434782050582 0x48c31682110ce2 0x5ee06580cd018e 0x16440b7882b0239) (w 0x84402180130e06 0x10e316868700be 0x1a1a091c12302f6 0xdbc009417b82ca))) (q (q (w 0x31c066833484d7 0xbc416442778196 0xd4c2d680af009e 0x91c06681a905ea) (w 0x91435c81e304ee 0x124410281230d1e 0x13e06380cd0196 0x7d422f812b017d)) (q (w 0x47403a807701de 0x1adc0bf8615068e 0x13c31682110542 0x9dc3388491040a) (w 0x21d406580cd018e 0x9142a68241093a 0x13e09186170d1e 0x13a03ac3650e31))))) (q (q (q (q (w 0x73a03bc0ab0f5a 0x164419981e5056e 0x172c06580cd018e 0x139413b8792817f) (w 0x1dc2e581230482 0xd9402982c881df 0x2fc05880ef0652 0x904272804f00ee)) (q (w 0x31c0f18277048e 0x48c30b868f019a 0x75418c862c809f 0x5ec14040538d1e) (w 0x1a3c02980710026 0x10c25c804e80ef 0x172a021c0770c2e 0x14c197821d06f6))) (q (q (w 0x962029c1b104ee 0xe9c03e4077848e 0xb2c03b879c80fb 0x69205fc3e107ce) (w 0x1dc03e85cb02f6 0x185c1f083e70596 0x3be027804300a6 0xdbc34182d30d0d)) (q (w 0x2fc1ca80ef0026 0x1dc03e85cb043a 0xf941f383e10596 0x14c30b8043009e) (w 0x944453865280ef 0x1a3c15f87630d06 0x1a1c068816f082a 0xa3c0e587d101be)))) (q (q (q (w 0x146c46f832f048a 0x185c02783e307c2 0x1244316821100a6 0x31c06680cb0086) (w 0x96c343404380ee 0x18b410880430026 0xfc316404380ee 0xe413f405380ee)) (q (w 0x14c343816f082a 0x844021830902e6 0x33406380770c5a 0xb2c2eb40438196) (w 0x2362029c3e707c2 0x81c0ee81db06aa 0x19042f2847504ea 0x1de1ff82450d72))) (q (q (w 0x18b40b983630841 0xaf4165830900a6 0xf84343868f00ee 0x32c24883e507ce) (w 0x222a029c0c7019a 0x5cc0c781ef008e 0x1de30b80cd0612 0x1dc16080410d0d)) (q (w 0x14c30b82770d1e 0x12440278043013e 0x10606380cd0196 0x34435b80e90c59) (w 0x185c13b83f500ee 0xf84020867f0a36 0x10c04f804f07c6 0x10a020c2450996)))))) (q (q (q (q (w 0xf0a020c04110be 0x1e3c316405385b6 0x27c13b811d0422 0x4c0bd804f0086) (w 0xe2402140418082 0x18418740418082 0x13e0c580008087 0x7e1218323003d)) (q (w 0xf0404c838b1039 0xaca030c05d04c6 0x105c20e811f031e 0x55c0ac82d906fa) (w 0x8fc177800b001a 0x186020872f00c2 0x21d40cb877f0375 0x85412782410a32))) (q (q (w 0xa1c151814f0df6 0x1ce400f806f05b2 0xbbc17b80470106 0x184009832705d2) (w 0x2c020872f047e 0x92c201400b8782 0x417b80470016 0x2e020872f043e)) (q (w 0x14640cb802f0115 0xa1c0fe824f09ba 0x341bd82d900de 0x2c1e086fb0132) (w 0x1cbc1dc82f7047e 0x2e02080610026 0x26402e807f04c5 0x168a00fc3c10016)))) (q (q (w 0x1b1c46e8587014a 0x11c12088750df6 0x7c1e080830026 0x125c17780610016) (w 0xd24027400b80b6 0x7e17b80470496 0x922027c1730169 0x10413840618082)) (q (w 0x1f602080ce80ef 0xbea052c04105a9 0x10405b40b58082 0x2fe0208134816f) (w 0x3d2063c0410355 0x43c19840418082 0x32e11c82350026 0xcd8c46)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(2,1769950939722170378),(3,1277980),(4,1908873),(5,14161666199),(8,846820507706404471567714803734),(9,1425454),(10,517976086736068650),(14,85772108693537),(15,188030649950359),(16,837755302798901281),(19,12765867533777435844687),(22,113644783112539811334512668),(23,981870490875019297),(24,102816619053134),(28,1187867),(29,128657491878055),(31,3959816224),(32,824256050333311126),(33,968376186748395635),(34,704545),(36,13577348635934461648913),(38,11437373171306787553299),(39,1017933376915390515),(41,120960775880785),(42,109413957820530),(43,1761437),(48,14228750536),(49,153),(51,1794205),(52,1441214007192518703),(53,20106865615957339651762860502519447586),(56,14429937839),(58,14430126233),(59,1058472920253874290),(62,12081004712),(65,1490998),(66,1053962173465092266),(68,1657386792259280913),(69,1441251946517626912),(70,1022419931562893483),(71,1040451374918820039),(72,100065759166496),(73,1053944575440068663),(74,10738647067),(75,7600743172038122463310),(81,85771571626017),(82,986406526230118514),(83,544998784414605372),(84,8486322008206566809616),(86,10268885137),(89,127008761110703),(90,129207314866290),(91,6936818041063652671602),(94,247607957310063223078939590666),(95,98967926169768),(96,14905419600110310195234),(99,1040455773166665935),(100,114860719424477891580616733),(101,95664692813883),(102,102266259202115),(106,10884029392041627942946),(107,1053921485226065969),(109,1324087980348211239),(110,767611684168065468537604784168),(112,359),(113,1286294),(116,8523359635190622576755),(118,13356496664934795034666),(121,61146921975065661993044060364001869858),(123,127006882013353),(124,842273745968218226),(128,127008761127078),(129,1499293),(132,1441214007125409839),(136,13355924648406880313355),(137,247605539200129040543652315146),(138,927825095786094616),(139,10994736881380184383498),(141,508939195633606673),(142,4026990640),(144,15503999151),(147,52174531574135881641439197620817240110),(148,684626315781218328),(152,14429937710),(155,15503843503),(156,8523229028602338467990),(157,1058470170803519662),(158,12685009069),(159,1035927977369919527),(161,50033282596890),(162,7870322672225898957079418149060642),(164,6369444173129812637842476311650351),(167,1058472919313989746),(168,517964540790104090),(169,101716571013289),(170,11812552750),(176,13577348635934796931113),(177,819738702582046743),(179,12618036865563303231567),(181,1441218403963764753),(186,103371201042077302919839766),(187,124258908258418),(190,1630361895557537869),(192,128658296356969),(193,62126366777376),(194,66528171802706),(195,544998783407841367),(196,63779258458189),(198,102816619585650),(200,842273197286178931),(201,13577844094016550699056),(202,111229809129352856005836879),(203,1558295504352788506),(205,13577348635934797389872),(206,1062978720179241074),(208,126034796609696959604080660),(210,3221487645),(211,175929981050912),(212,66528171720760),(215,120410953375858),(217,481917599413043247),(223,134155586650226),(224,824256598410469415),(225,100066027577372),(228,270359),(235,134155586125907),(240,134154512908402),(243,371),(247,30790016974870),(248,129208120270962),(249,7505387856700126030729720984199195),(252,100065759068192),(253,517946396431958042),(254,413),(259,544999334170427496),(263,50031738830877),(265,1414162722278776874),(266,12215058489),(267,517946396499173398),(280,14315123789751940145186),(285,188030850195478),(287,120410819158130),(288,432),(290,420),(294,416),(295,428),(297,113260167282749),(298,102264782405689),(299,11812593815),(301,62126433886240),(302,424),(303,3959832618),(304,62129588469840),(306,517972787932479526),(308,15436898419),(309,1062978719843835950),(310,32438814507037),(311,1017928977057505394),(313,1058473471284658290),(314,544999334170386520),(316,127008761258150),(317,8338914727845095194738),(319,32989308665882),(320,66524144861216),(321,62129588273200),(322,1058472919716937842),(324,100065222270992),(325,1630368),(327,4026925088),(331,32989308600346),(332,13651113095330943262770),(334,544997681010171936),(335,981899081667928262),(336,517946946456313882),(338,1035894442466934840),(339,8634112156672665083962),(340,10469900349),(342,1349350270884799217797039792347705817379946530),(343,544997684231733304),(344,846820508149126327687409426454),(346,129207784546474),(347,1441184320109936669),(348,1558330689328922698),(349,931000430673260010152024014902),(351,108203325485551235583762470),(355,11812519982),(358,1017928976990388338),(359,11806956639300933353504),(360,321),(367,1017914133046280306),(369,11812347950),(371,481917599077490714),(373,282280555164959807612756787240),(374,1441214006319906845),(377,13577348635934797389871),(380,1099007517198532722),(384,12765664862997775466522),(385,3758489632),(386,103367400792108542871592982),(387,1058473471284396146),(389,1666451723256750181),(390,93698687838145130294239270),(392,102265051283517),(393,12215132217),(394,128655344132262),(395,108202698242195238399959087),(397,1058472918575865970),(398,1630430070446063723),(399,6369444173129775730842979851952161),(400,544997681010049041),(402,113261912113209),(406,175925820325920),(407,4026990624),(408,58830449360938),(412,128649974456375),(414,828762947891413043),(416,12618090910408166268950),(417,1441218405239021600),(418,32438814482449),(419,111829881506892948957519927),(421,463919145969901590),(423,522480784801194034),(430,343),(432,102266795671609),(433,11476099122),(436,299615645461810701747874029590),(438,1657386792460615727),(440,14942272563558670942235),(441,12214730809),(442,13872987473606244515896),(443,1286298),(444,1053944575439527979),(445,1532061),(446,128657491878086),(447,8670987648019868377263),(448,1053944574902657067),(450,1441218405171912736),(451,62126433763345),(452,1499169),(456,12483526717),(457,1053962723422486682),(462,129205972459695),(463,1035941171509780551),(464,837748699420827695),(466,311),(468,83016886444082),(471,886401642377635721902182555727),(472,927827290380279867),(473,481918149437284378),(474,7261682063566961941832633420562511),(475,702645112874147868),(484,194620672491619),(485,194621209362531),(488,15705358563),(493,95667175751712),(494,58827831918639),(503,12282290222),(504,13208332681418425950255),(507,62126165450784),(512,129208119943343),(513,47834259308566),(517,15638003880),(523,12148154512),(530,113259362254895),(537,15906472108),(538,968389380955103382),(552,247606446115881703097323814922),(566,940945655496914586780666634288),(581,1751936541212688394),(583,14315123789751604543522),(586,15089887040847405711394),(587,13960339607),(588,1896072624640409638),(589,1914091971220881482),(590,3547451),(592,14499591230488700059682),(593,8670987648569691291822),(594,14499591248083033849922),(596,3187043),(600,3186987),(607,3547439),(611,931042135182631542382517485616),(612,1666398390298755122),(613,3449143),(620,1286297),(621,122408203798455938494070850),(626,3547457),(628,129207784399023),(635,1053945129088696474),(639,1310743),(641,36574286196933771651383344),(645,963872585039945786),(646,13208413754460270772294),(647,3449175),(649,1630365194696540234),(652,3514715),(659,129207314809039),(664,12349530287),(665,127008090284239),(666,3416427),(671,684613671330717783),(678,3449203),(679,8486466127797655748697),(681,1499296),(692,1360149213027319846),(693,1499281),(747,128655344197807),(748,1040432681274695830),(850,129205167055017),(852,196819561537571),(854,12282175633),(859,11437499272096421175334),(860,3449209),(864,3383599),(865,13872496542763753201752),(867,10201014327),(875,3481959),(885,129205167055014),(887,11142297321521979711530),(889,1441214006924009504),(892,1693419988063158328),(893,1310873),(896,1666430276538884178),(897,1228945),(899,1396182408629731366),(901,175925820325936),(914,3416379),(923,2629943),(926,129207314784410),(936,3416411),(942,1035930179346415677),(944,128653330300989),(945,13208413754460270542886),(948,3481969),(951,15503851727),(962,103366643761203),(967,14698373280),(969,175925618802717),(983,13651108582383788974135),(985,3481963),(988,11585073225236054728730),(994,9664077871),(996,1441214007192444960),(998,1368218),(1000,3449191),(1009,1810586),(1015,12416557208),(1016,102266326851750),(1025,12282364079),(1034,833266548525547670),(1035,927843787483856943),(1037,8486430115490425069607),(1040,1261713),(1053,14020070494803673833564),(1054,1253521),(1057,1499290),(1059,12550668445),(1060,12550643857),(1062,14698152093),(1066,15503581354),(1070,1368224),(1071,1761313),(1073,129205167054999),(1074,10335993889),(1075,3514711),(1076,972895730301067417),(1081,1261601),(1082,3547447),(1086,15503999081),(1089,8707921672962785788108),(1099,1253526),(1100,1499289),(1104,15638077608),(1110,127008760987814),(1116,13355924648408021327914),(1134,11437499272096421175318),(1137,1035927977906790439),(1148,12282380454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564809 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x33e11b82390f5d 0x37e11b82390309 0x3be11c823307e1 0x97207ac7850e0d) (w 0x8e411a810f8936 0x37c32541238c8e 0x1bbc104830c81bf 0x139425f887500d2)) (q (w 0x8cc06c850d0a5e 0x75432381650472 0xff40cf85028257 0x3440698307091e) (w 0x34e32385dd0c7e 0x3d426687690325 0x109c0f8864702ca 0x17d40958643033a))) (q (q (w 0x45c21384b101a6 0xc082812d033a 0x754323816503d6 0x17d4322812b0c86) (w 0x21f423a40038412 0x6dc0b981bf08b6 0x34e26586b903e2 0x34418383fd098d)) (q (w 0x1b0435c853d01a6 0x169207ac647097a 0x5cc03681b900ca 0xd4c17c81bf003e) (w 0x143c23a847908b6 0x27c0f886b90996 0xa40198588803f 0x7c2a0844105b6)))) (q (q (q (w 0x4041fe800901fe 0x3440a78307115a 0x59400180f5029a 0x190c0f881d50c8e) (w 0x19142fa864b0256 0x2400f4003813e 0x53c183810107fa 0x8a427080d301a2)) (q (w 0x75432381650006 0x192c095864303e2 0x191c14e86450bea 0x3ba001c64b0bea) (w 0xa004c64301c2 0x1622001c12301be 0x65c011806f1042 0x8d431e824f0a32))) (q (q (w 0x7c4004401f846e 0x17d40d8801f04f6 0x7e00180cd0c8a 0x7c014c1e7019d) (w 0x188a00fc0030c46 0xce00180298052 0x11c01187030b11 0x17d411b82330806)) (q (w 0x31a00fc01f0c76 0x240f8853306be 0xcc00f86390bea 0x2600180cd0c8a) (w 0x128c31e8095032d 0x1464077864303e2 0x2bc12e824f0dae 0x8ec023804b0b4a))))) (q (q (q (q (w 0xd7432280090c76 0x8dc11a80cd0066 0x7c31c80030bea 0x1f44286864a8007) (w 0x190c11c8233048a 0x43c32240098c8e 0x8e411a8401003f 0xa400180090c8e)) (q (w 0x1cc1bb85c08053 0x8d40cb803380de 0x225c2d24065846e 0x18ec11d80470096) (w 0x219c032863d04f6 0x188c0f8824f0a32 0xc00480290636 0x8e411a801f0362))) (q (q (w 0x84413f40038c8e 0xe3c311817300de 0x18340f8826f02ee 0xa6c09d40298006) (w 0x53c13c805500c2 0xc30681f101d6 0xa6014823f00ab 0xa601483a300a9)) (q (w 0x188c0c6807f09ed 0x1914001860d0196 0x7c400f40298052 0x8d401486470166) (w 0x24001860d0472 0x1d4415c80f88013 0x8cc201824d008e 0xc3068237046a)))) (q (q (q (w 0x191200fc0090c7a 0x1434289864303e2 0x65c28b86d70f66 0x8cc07c82df00de) (w 0x191c11b8239046a 0x192c001860d031a 0x18ec02f80090c7a 0xe001860d003e)) (q (w 0x188c00480330c79 0x8dc11a81430006 0xcba001c0090c7a 0x37c0014009843a) (w 0x8f414f82848007 0x9cc07d840b1142 0x3c456401f829e 0x6740f884330186))) (q (q (w 0x3e0f8801f056a 0xa600f808f00ed 0xa412182671105 0xa1200fc01f03e2) (w 0x3c00f841b0486 0x28415b400f8052 0x1a841c28632803f 0xdcc19740298c3a)) (q (w 0xce0fe84dd0f92 0x15632c832507ed 0xbb431b837b0385 0xfdc041829d0306) (w 0x122a032c1fd09ba 0x6641188003004a 0x6ec0db8281006a 0x187409f86a106e6)))))) (q (q (q (q (q (w 0x15403286850bd6 0x9601982450996 0xc7a01ac311065d 0xc26d4065844e) (w 0x23e00184a480db 0x12059c0030915 0xc05e40058006 0x30e0018370817b)) (q (w 0x6ea001c00300d5 0x4c09f824110ea 0x1c4074406b8c3a 0x8ac0b7828880e3) (w 0xc5400940c7851e 0x33640180128197 0x55c0e380fd00f9 0x71c07287f1102a))) (q (q (w 0x33e02d80e50dd6 0x2741e085270101 0x75a040c05b0136 0x34e361816708b6) (w 0x68206fc2910221 0x76c232803d02f2 0x1404784a10416 0x7da002c0db095e)) (q (w 0x123a01ec1f5002e 0x7c4166408f8166 0x38609c85d881b7 0x3960d681a303c1) (w 0xaba074c1370025 0x43405e40eb83b2 0x12740fb8297020e 0xe6c00340ef8482)))) (q (q (q (w 0x5cc1d281b681eb 0x3ee06881bc81f3 0x55c0ac80fd017d 0x3f61c882a0817f) (w 0x3fe1508223042d 0x912080c1d30375 0xcc2087c2ad0932 0x4a00bc0170032)) (q (w 0x46400940198d4a 0x45e09080128223 0x2fa08cc5310025 0x2fe07385d901c2) (w 0xfc1968221024d 0x93439281fd09ba 0x372073c18301c3 0x56c0aa40d581aa))) (q (q (w 0x7e0ef801e81bb 0x48631082110f71 0x48e31b83610351 0x1a8205fc0bf0025) (w 0x49e346862101ce 0x834105816d01a9 0x4ae0e5830281ab 0xd0a06dc23f01b5)) (q (w 0x15a42f540d581aa 0x88c236412d8172 0xdb40b082dd0006 0x18c4319842902ca) (w 0x14f431586250c6e 0x18ca09ac1fd0aca 0x4de31b8631014e 0x24e1b981d50125))))) (q (q (q (q (w 0x352095c12b038d 0x5fc14081d5053a 0x1a4c33e85e70c32 0x91426581fd09ba) (w 0x5f4215843a81ab 0x1324068833c8273 0xd3412582f70ec6 0x1b4000805910d2)) (q (w 0x774216842f0182 0x69c0e5836104aa 0x1f442a68475040e 0xffc1a984dd0aaa) (w 0x18cc13a81fd048a 0x117431585db0c5e 0x16cc0ef803480b3 0x4fe2eb80128183))) (q (q (w 0x50e34b83050cf5 0xb3a0a7c16d045d 0x7440a7415785a2 0x59e34080e0829f) (w 0x18da04bc0970cb9 0x18bc31985a301d6 0x5b642e831481d7 0x66c377812f021d)) (q (w 0x2a601180a8821f 0x195432e845d0531 0x5de1e4844c825f 0x163a016c02d0ba9) (w 0x3aa064c5810192 0xffc08740eb8a16 0x176c31986370742 0x14f412084bf0c56)))) (q (q (q (w 0x982087c0d903fa 0x5e6312858705c2 0x1b40d481b50681 0x6241a783c90a46) (w 0x18dc314845d030e 0x1b612788670c66 0x4a08fc11f0025 0x4f4009415982b2)) (q (w 0x2360468012827b 0x4a09dc1470275 0xdfc009415382a6 0x5f6375801282f7) (w 0x4a0c2c2570025 0x215400940b7816e 0x6261ce8012830f 0x4a0c5c14707b5))) (q (q (w 0x1040094085810a 0x63e27480128083 0x4a0c9c8630025 0x1c40094199863a) (w 0x1ae0a3806a80e3 0x4a067c0cf0025 0x10c009414782da 0x10e08280dc8027)) (q (w 0x6ec023809501dd 0x57c120887501b2 0x161a04ac1d5023a 0x5bc19680dd85c6) (w 0xa40ea828102b6 0xa740fe84dd0362 0x6c40fe84dd0052 0x56c26e870a81df))))))) (q (q (q (q (q (q (w 0x1bec0c280eb03fa 0x3bc42f809f0136 0x11741ba40eb83aa 0x237419b84c882db) (w 0x1554152816d02fe 0x1534120887503fa 0x7b40a64185848a 0x12fc3e2810f023a)) (q (w 0x90443a80d9036e 0x3640dd80470e06 0x7540c2824110ea 0x3bc02280eb081a) (w 0x18bc084869281df 0x7f426e81d501de 0xc4c37d40eb81d6 0x13740d8832d0122))) (q (q (w 0x166a048c21103fa 0x3be0ad816f05c6 0x3bc38586fb0d8d 0x13743508091013e) (w 0x134059409183fa 0x1a40868045028a 0x24447185690306 0x137425f88750422)) (q (w 0x18dc0d881fd0482 0x3ac350868d0bde 0x12c05685a28123 0x161c06881bb008e) (w 0xc0c0ad816f058e 0x1122056c24110ea 0x384075c3df07b2 0x5da070c2450a9a)))) (q (q (q (w 0x123c059852505fe 0x5fc070410d892a 0x13401e80b281c3 0x5bc181404d828a) (w 0x56c0b780dc8167 0x37631b86330502 0x6c419781d5024d 0x103406e80570722)) (q (w 0x15c056800080af 0x38431981b106c2 0x19c0364057881a 0x18ac02283e9081a) (w 0x82056c09100ae 0x15c04f80ad0df6 0x75427f81ee8043 0x3fa056c09f02fe))) (q (q (w 0xf2429181c90186 0x2b42f7867b068e 0x1141f4840d00ce 0x482061c2450a9a) (w 0x30c05680a30072 0x2440d88241093a 0x18ca010c02100ae 0xe60108637053a)) (q (w 0xa202bc1830d41 0x6c414e81fd09ba 0x8401c80570042 0x1bc0a581fa8073) (w 0x21d402386b710ca 0x15e0bf824103de 0x4741c8884d00d9 0x27c04883e9081a))))) (q (q (q (q (w 0x18ac0ea8039008a 0x1b6010863302ca 0x21d424e81490e15 0x1b2051c21109ca) (w 0xe401081d500ae 0xf4083810c80db 0x73424e854d03ea 0x904122822303a2)) (q (w 0x17bc346817f00ae 0xe4022806d0c6e 0x8404883e9081a 0xe60f881168043) (w 0xa6c03087cd04f1 0x36c03b813b0716 0x2440f88039001e 0x1a5a010c0210362))) (q (q (w 0x82c047403d81aa 0xcbc05c803702d2 0x21d435b88dd0606 0x15340bf80eb0482) (w 0x7f426e814f048a 0x1ec07e403781be 0x11c07d405780de 0x21d4010809d0196)) (q (w 0x15e0bf80570482 0x264037804701fd 0x1142036c09f0136 0x5a408940778432) (w 0x1dc197828f039a 0x53c00a85130036 0x18bc15386310c66 0x14d40fe84dd0c56)))) (q (q (q (w 0x15c00dc021049a 0x4bc049803680af 0x113412685350362 0x84122854d078e) (w 0xd8c042403782fe 0x6c0bf80570042 0x6c401b803c80af 0x6c010805702ce)) (q (w 0x7f426e81b10052 0x18dc1b0816c8037 0xa60fe85550362 0x1a6200dc01b00da) (w 0xa400d80210306 0xf60bf83dc806f 0x84406c804d0089 0x17a434880370146))) (q (q (w 0xa40bf80eb007a 0x21d424e854d0036 0x841208245097e 0xfc021825e8037) (w 0xa0a014c0dd02fe 0x8941a9839500a6 0x18dc09b81231076 0x7f42b2809f0362)) (q (w 0x18cc01086310052 0x4b2014c02900da 0x86c07940378176 0x96c14e81cd0852) (w 0x18c431981650de6 0x137400d83e90bb6 0x8401481fd0a7a 0x3ac07386988037)))))) (q (q (q (q (q (w 0xf74122854d02fe 0x84014801b02fe 0x58415580028037 0x10a431b83611076) (w 0x18c4319816506da 0x159429e81b10c56 0x90425f803703fa 0x1c2a001c0290042)) (q (w 0x7f426e81b10126 0xc03280030042 0x90443a849d0036 0xa7431b40038052) (w 0x51a00dc63301ba 0x6c014c09f0042 0x14f41798636807b 0x18c431781fd0852))) (q (q (w 0x10e319803d0042 0xa0c16d876f0269 0x6c01e81650086 0x842ed86310c66) (w 0x1374049832c8037 0x6c01081b103fa 0x1742014c029007b 0x6a021c5b30142)) (q (w 0xa40fe84dd0212 0xf2c00b80bc809b 0x5740af82310952 0x84c12f80950766) (w 0xe0435082110366 0x24c02686850d32 0x27c00d80030362 0x90425f8037093a)))) (q (q (q (w 0xe0148021007a 0xfbc066804102b1 0x6e0018082802f 0x93c28c81f30601) (w 0x93429a82450a9a 0x35c01f402185fa 0xde1c480828053 0x18cc2c382550165)) (q (w 0xfe067801a807b 0xfe01f813f0035 0x20200bc05b002d 0x10600d805b01c6) (w 0xeda026c1830c39 0xf43e2818b04da 0x26c07188970162 0xfdc0e08568807b))) (q (q (w 0x16c01e803e80a7 0x5cc029403d8036 0x1a841bc869d05ce 0x274037803d0c6e) (w 0xfc12084bf00b6 0x6c1c4801b0082 0xc026860a807b 0x6a01fc03f0083)) (q (w 0x72c08c404d8026 0x7a4092815280a7 0xf421240578fde 0x16602c863680cb) (w 0x3bc2cd83450ba9 0xa3c00f812880db 0x13740318391000e 0x164033806d03fa))))) (q (q (q (q (w 0x161a00fc01b0ad6 0x18dc312862f0092 0xa4c0024049807a 0x8409c813305ca) (w 0xafc0cd828f0882 0x193c0b7816b078e 0xf4001858b0cae 0x13943d98769049a)) (q (w 0x1b5c1ff86a90482 0xebc0ca400584ba 0x1da41ff80cf000a 0x1752002c25d0dae) (w 0x166c0b7834501c6 0x16ba002c703000a 0xa3c0ef875d09b2 0x1a5c2c9816f0606))) (q (q (w 0x1da43818049000a 0x25c008400584ba 0x153c15840118c9e 0x5d400882510286) (w 0x1402380510023 0x153402680010616 0x7c127824510ce 0x4aa002c01b007a)) (q (w 0xd2a00fc2c702b6 0x7c02380510a7e 0x33c34c826501a2 0x6c0098001073e) (w 0x1a84349803d0cb2 0x1d741474005800a 0xec41c3401382de 0x15a00fc03d0b16)))) (q (q (q (w 0x1d421a80b501ca 0xc04181af00be 0x18c41ff81788043 0x33c2b5803d0c6e) (w 0x46c2ea404d8036 0x22642bf40578b36 0xffc069808906b2 0x1da42aa886700ae)) (q (w 0x9740fe824f003e 0x15ac000804d07a2 0x8400d80cf00ce 0x4c2c9401f800a) (w 0x6c2b58067003e 0x19c02980348027 0x4e00180130c3a 0x17c285825508f1))) (q (q (w 0x1241ff87030d5a 0x32200fc6370c5e 0xe44014822d02de 0x1594120849d09ca) (w 0x15ac127851903fa 0x155412e8769003e 0x40c00980cf03fa 0x42c175401f8036)) (q (w 0x83c0ed819704fe 0x8b4078828d00e6 0x196433b86a10d32 0x174401a86850c66) (w 0xc081801f0622 0x93c28c824109ca 0x4c00d803d019e 0x4e0208005800a)))))))) (q (q (q (q (q (q (w 0x7e002803d102d 0x7a009c56b0025 0x4c21280050306 0x55a002c005007a) (w 0x6c00281030722 0x2fc02880c08027 0x6c08180130d42 0x15ac0324005800a)) (q (w 0xdc01f80050026 0x9a40c740038006 0x69400340058006 0x6e0ad81f88027) (w 0x1be200ac0150d2d 0x186c34e81810672 0x1a8200fc1fd0aaa 0x6440014015802a))) (q (q (w 0xa608f80028043 0xa01ac07f0005 0x1e4001403783fe 0xfe1008002807b) (w 0xa020c2030005 0x4440014049831a 0x1461bd8002809b 0xa029c08d0005)) (q (w 0x5f4001405782f6 0x17e05b800280b3 0xa032c8470005 0x9ac00140678f1e) (w 0x6600c800280db 0xa018c0310005 0x64c00140738312 0x1de424800280eb)))) (q (q (q (w 0xa03cc1310005 0xec163400380e2 0x29c1a1861c8077 0x193c1da867680e3) (w 0x15e134805680f7 0x1d40b8802b0135 0x504039801905ae 0xa4036805702aa)) (q (w 0xa2c1be402b84d2 0x10202bc09b00ea 0x5403882090e02 0x15340fe84dd003e) (w 0xe3a00ac2f7048a 0xe3a00fc3a3047e 0xd404e87e30016 0xe4c08280148017))) (q (q (w 0xd4002800b0042 0x2bc00d803a800b 0x542005c02b00ae 0x56037803d01ea) (w 0x2ac18987930059 0x1ec00a8099015e 0x13742aa86d70016 0x1401581fd04ba)) (q (w 0x15fa002c0790002 0x58c02585b70642 0xc4c00480068017 0xfa004c0670156) (w 0xa40b8813d01f2 0x85402c80d10032 0x55403a8703112e 0x187200ac0290106))))) (q (q (q (q (w 0x13c0dc40198576 0x90443a80010016 0x7f42aa82150032 0x6e02783a88017) (w 0x85400c800b0e06 0x1e40fe855500c6 0x541e88009000a 0x26a004c873000b)) (q (w 0x85400d400b80ea 0x26c023801107a2 0x2c12788670106 0xd4002809f00ae) (w 0x1e400080630012 0x23e2004c843000b 0x1400483ef006e 0x1600283ef02b2))) (q (q (w 0x2630e83430d41 0x19d433b84290331 0x14c00680f68017 0x13403e8117013a) (w 0x460028187000a 0x137443980c70011 0x17c104882103fa 0x1400880c50006)) (q (w 0x1402681868013 0x27c44b808a8023 0x1f407b800d0136 0x137408b805302b6) (w 0x14008818703fa 0x28445c85b0801b 0x854076800b0606 0x1ecc0068417107a)))) (q (q (q (w 0x14c1e2815b04ba 0x61c0748117020a 0xf40018039000e 0x5c0028009006a) (w 0x206c08085a68007 0x6941bb8006800b 0x2600188210f8a 0x22005c7c50025)) (q (w 0xaa4019400990e6 0x154c10a83f7001b 0x2c4004803d0006 0x139404382288023) (w 0x1c120815102ca 0x85401780450086 0xc05880110aa6 0x2401a803d00de))) (q (q (w 0xf400e800a8023 0x18c00480030022 0xc0c01182888013 0x1c0a005c7c500aa) (w 0x1f32008c2ef092e 0xf44394013806a 0xd402e80a4802b 0x1405481ba802f)) (q (w 0x12c08a40058006 0x7c400982788033 0xd400f873d00c2 0x1cdc00240138012) (w 0x8543e280190116 0x2c403340058006 0x2400b8001000a 0x3c01240018026)))))) (q (q (q (w 0x600080090006 0xda2002c09f00cd 0x12c2e685c304a2 0x238c02880450142) (w 0x90403588750376 0x4e00180450096 0x9141ff87d1062d 0x169c2db85b30b5e)) (q (w 0xc02282150026 0x240008005001e 0x21cc00540018106 0x1600180351042) (w 0x3e12980270ec1 0xfdc00580770019 0x10a005c2150006 0x21c007400d802a))) (q (q (w 0x1a4028802f000e 0x93c26e8519001a 0x4005809f03fa 0x610a80050006) (w 0x26c05883f70849 0x12402d81c50396 0xe2400080090006 0x1dc15440018002)) (q (w 0x854019818b07ee 0xc00482c50062 0x4400e40038002 0x4001809f00ca) (w 0xc6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h31 h32 h55 h59 h61 h62 h67 h69 h79 h95 h96 h112 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2564809 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1495 u95 95) u125 125),Z2654,Z4028⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1839 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4143⟩,⟨(R u82 Z1011 82),Z2083,Z3684,(R u82 Z1011 82)⟩,⟨Z1256,(R Z2300 u61 61),Z3896,Z1256⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u32 Z1617 32),(R (R Z2748 u119 119) u125 125),(R Z4048 u124 124)⟩,⟨(R u32 Z789 32),(R (R Z1901 u69 69) u97 97),Z3488,(R (R Z4163 u120 120) u124 124)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2145 98),Z3765,(R (R Z1070 u69 69) u81 81)⟩,⟨Z1311,(R Z2351 u48 48),Z3923,Z1311⟩⟩,⟨⟨Z498,(R u98 Z1737 98),(R (R Z2884 u55 55) u64 64),Z4088⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),Z3553,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1115 82),(R Z2193 u59 59),Z3828,(R u82 Z1115 82)⟩,⟨(R Z1388 u95 95),(R u128 (R u112 Z2481 112) 128),Z3947,(R Z1388 u95 95)⟩⟩,⟨⟨(R u67 Z558 67),(R u67 Z1782 67),(R u62 Z2977 62),Z4116⟩,⟨(R u67 Z951 67),Z2021,Z3616,(R u67 Z951 67)⟩,⟨Z1189,Z2253,Z3866,Z1189⟩,⟨Z1428,(R u98 (R u82 Z2577 82) 98),Z3995,Z1428⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1500,Z2671,(R Z4032 u124 124)⟩,⟨Z719,Z1854,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4147⟩,⟨Z1027,Z2096,Z3697,Z1027⟩,⟨Z1265,Z2311,Z3904,Z1265⟩⟩,⟨⟨(R u7 Z362 7),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u62 Z2755 62),Z4055⟩,⟨(R u79 Z805 79),(R u34 Z1910 34),Z3495,(R u79 Z805 79)⟩,⟨Z1076,(R u98 Z2154 98),Z3787,Z1076⟩,⟨(R u82 Z1323 82),(R u112 Z2368 112),Z3929,(R u82 Z1323 82)⟩⟩,⟨⟨Z515,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2934 u59 59) u61 61),Z4097⟩,⟨(R u82 Z910 82),Z1960,Z3574,(R u82 Z910 82)⟩,⟨Z1130,Z2211,Z3833,Z1130⟩,⟨(R (R Z1393 u95 95) u123 123),Z2511,Z3953,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z614,(R u67 Z1792 67),(R (R Z3017 u124 124) u126 126),(R Z4120 u120 120)⟩,⟨(R u67 Z962 67),(R u112 Z2039 112),Z3632,(R u67 Z962 67)⟩,⟨(R u32 Z1197 32),(R u112 Z2262 112),Z3875,(R u32 Z1197 32)⟩,⟨(R (R Z1446 u96 96) u124 124),Z2594,Z4007,(R (R Z1446 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨Z158,(R u62 (R u32 Z1504 32) 62),(R (R Z2721 u55 55) u61 61),Z4039⟩,⟨(R u79 Z751 79),Z1868,Z3324,Z4153⟩,⟨Z1043,(R (R Z2115 u73 73) u97 97),Z3722,Z1043⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2326 u111 111) u125 125),Z3911,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R Z403 u71 71),(R (R u32 Z1632 32) u64 64),Z2789,Z4060⟩,⟨(R u112 (R u79 Z812 79) 112),(R u98 Z1932 98),Z3510,(R u112 (R u79 Z812 79) 112)⟩,⟨(R u18 Z1087 18),Z2170,Z3800,(R u18 Z1087 18)⟩,⟨Z1341,(R u63 Z2396 63),Z3935,Z1341⟩⟩,⟨⟨(R u79 Z544 79),Z1763,Z2958,Z4106⟩,⟨Z917,Z1985,Z3589,Z917⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2222 u111 111) u123 123),Z3849,(R (R Z1176 u71 71) u95 95)⟩,⟨(R u32 Z1399 32),(R (R Z2537 u81 81) u97 97),(R Z3957 u120 120),(R u32 Z1399 32)⟩⟩,⟨⟨Z625,(R u34 Z1810 34),Z3091,Z4126⟩,⟨(R u18 Z981 18),(R u112 Z2052 112),Z3639,(R u18 Z981 18)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2277,Z3880,(R (R Z1234 u96 96) u120 120)⟩,⟨Z1455,(R (R Z2620 u55 55) u59 59),Z4017,Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u62 (R u32 Z1513 32) 62),Z2732,Z4044⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),Z1881,Z3333,(R Z4158 u120 120)⟩,⟨Z1051,(R u34 Z2122 34),Z3739,Z1051⟩,⟨(R u18 Z1293 18),(R u62 Z2337 62),Z3915,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 (R u1 Z1669 1) 34),Z2878,Z4079⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),Z3536,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1108 82),Z2177,Z3809,(R u82 Z1108 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u128 (R u112 Z2477 112) 128),Z3941,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z548,Z1778,(R (R Z2964 u123 123) u125 125),(R Z4110 u120 120)⟩,⟨Z935,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3596,Z935⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2233,Z3860,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1404,(R u34 (R u18 Z2551 18) 34),Z3983,Z1404⟩⟩,⟨⟨(R u79 Z647 79),(R u98 Z1828 98),(R (R Z3096 u59 59) u64 64),Z4130⟩,⟨(R u82 Z998 82),Z2067,Z3661,(R u82 Z998 82)⟩,⟨Z1241,Z2287,Z3884,Z1241⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z4023,(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1496 u95 95) u125 125),Z2656,Z4029⟩,⟨Z671,(R u98 Z1840 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4144⟩,⟨(R u82 Z1012 82),Z2086,Z3686,(R u82 Z1012 82)⟩,⟨Z1259,(R Z2302 u61 61),Z3900,Z1259⟩⟩,⟨⟨(R u7 Z310 7),(R u32 Z1618 32),(R (R Z2750 u119 119) u125 125),Z4051⟩,⟨(R u32 Z791 32),(R (R Z1903 u69 69) u97 97),Z3489,(R Z4165 u124 124)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2148 98),Z3773,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1316 82),(R u112 Z2356 112),Z3924,(R u82 Z1316 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1739 98),Z2912,Z4091⟩,⟨(R u82 Z906 82),Z1955,Z3559,(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),(R Z2195 u59 59),Z3829,(R u82 Z1119 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u112 (R Z2483 u111 111) 112),Z3949,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z565,Z1789,(R u62 Z2978 62),Z4117⟩,⟨Z952,Z2027,Z3617,Z952⟩,⟨(R u32 Z1190 32),(R u112 Z2254 112),Z3868,(R u32 Z1190 32)⟩,⟨(R (R Z1442 u96 96) u124 124),(R u98 (R u82 Z2583 82) 98),Z3997,(R (R Z1442 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u32 Z1501 32),(R (R Z2699 u120 120) u124 124),Z4034⟩,⟨Z720,Z1860,Z3317,Z4148⟩,⟨Z1032,Z2102,Z3703,Z1032⟩,⟨Z1268,Z2320,Z3906,Z1268⟩⟩,⟨⟨Z399,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2756,Z4057⟩,⟨(R u112 (R u79 Z807 79) 112),(R u34 Z1916 34),Z3496,(R u112 (R u79 Z807 79) 112)⟩,⟨(R u18 Z1077 18),(R u98 Z2157 98),Z3789,(R u18 Z1077 18)⟩,⟨(R u82 Z1325 82),(R u112 Z2370 112),Z3930,(R u82 Z1325 82)⟩⟩,⟨⟨Z522,Z1746,(R (R Z2935 u59 59) u61 61),(R Z4099 u124 124)⟩,⟨(R u82 Z912 82),Z1963,Z3575,(R u82 Z912 82)⟩,⟨(R u7 Z1141 7),(R (R Z2217 u111 111) u123 123),Z3835,(R u7 Z1141 7)⟩,⟨Z1394,Z2512,Z3954,Z1394⟩⟩,⟨⟨Z615,Z1799,Z3085,Z4121⟩,⟨(R u67 Z963 67),Z2041,Z3633,(R u67 Z963 67)⟩,⟨(R u32 Z1199 32),(R u112 Z2267 112),Z3876,(R u32 Z1199 32)⟩,⟨Z1447,(R (R Z2615 u55 55) u59 59),(R Z4009 u120 120),Z1447⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u62 Z1507 62),(R (R Z2722 u55 55) u61 61),Z4040⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z1872,Z3325,(R Z4154 u120 120)⟩,⟨Z1044,(R (R Z2116 u73 73) u97 97),Z3733,Z1044⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2328 u111 111) u125 125),Z3912,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R Z404 u71 71),(R u34 (R u1 Z1663 1) 34),(R (R Z2805 u120 120) u126 126),(R Z4061 u120 120)⟩,⟨(R u112 Z816 112),(R u98 Z1936 98),Z3517,(R u112 Z816 112)⟩,⟨(R u18 Z1094 18),Z2171,Z3801,(R u18 Z1094 18)⟩,⟨Z1343,(R u63 Z2399 63),(R Z3936 u120 120),Z1343⟩⟩,⟨⟨(R u79 Z545 79),(R Z1768 u3 3),(R (R Z2959 u123 123) u125 125),Z4107⟩,⟨Z922,(R (R Z2005 u111 111) u119 119),Z3591,Z922⟩,⟨(R (R Z1177 u95 95) u119 119),Z2223,Z3854,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1400 32),(R (R Z2538 u81 81) u97 97),Z3958,(R u32 Z1400 32)⟩⟩,⟨⟨Z628,(R u34 Z1811 34),(R (R Z3092 u59 59) u64 64),Z4127⟩,⟨(R u18 Z985 18),(R u112 Z2055 112),Z3641,(R u18 Z985 18)⟩,⟨Z1235,Z2278,Z3881,Z1235⟩,⟨Z1464,(R (R Z2641 u119 119) u123 123),Z4018,Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u62 (R u32 Z1515 32) 62),Z2736,Z4045⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),Z1886,Z3335,Z4159⟩,⟨Z1053,(R u34 Z2128 34),Z3745,Z1053⟩,⟨(R u18 Z1299 18),(R u62 Z2339 62),(R Z3916 u124 124),(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 (R Z1729 u2 2) 34),(R (R Z2880 u55 55) u64 64),Z4081⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),Z3538,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1109 82),Z2179,Z3823,(R u82 Z1109 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u128 (R u112 Z2478 112) 128),Z3943,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u79 (R u67 Z555 67) 79),(R u67 Z1779 67),Z2965,Z4111⟩,⟨(R Z938 u3 3),Z2011,Z3613,(R Z938 u3 3)⟩,⟨Z1182,Z2239,Z3861,Z1182⟩,⟨(R u32 Z1407 32),(R u34 (R u18 Z2557 18) 34),Z3985,(R u32 Z1407 32)⟩⟩,⟨⟨(R u79 Z648 79),(R u98 Z1829 98),(R u62 Z3194 62),(R Z4131 u124 124)⟩,⟨(R u82 Z1000 82),Z2070,Z3665,(R u82 Z1000 82)⟩,⟨Z1242,Z2294,Z3885,Z1242⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z4024,(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z1497 u95 95) u125 125),Z2664,(R Z4030 u120 120)⟩,⟨Z675,(R u98 Z1841 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z4145 u120 120)⟩,⟨Z1023,Z2091,Z3691,Z1023⟩,⟨Z1260,Z2307,Z3901,Z1260⟩⟩,⟨⟨(R u7 Z316 7),(R u32 Z1620 32),(R (R Z2752 u119 119) u125 125),Z4053⟩,⟨(R u32 Z794 32),Z1905,Z3491,(R u32 Z794 32)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2151 98),Z3774,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),(R u112 Z2357 112),Z3926,(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1740 98),Z2921,Z4093⟩,⟨(R u82 Z907 82),Z1958,Z3564,(R u82 Z907 82)⟩,⟨(R u82 Z1121 82),(R Z2196 u59 59),Z3830,(R u82 Z1121 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2488,Z3950,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z572,(R u67 Z1790 67),Z2981,Z4118⟩,⟨(R u67 Z960 67),Z2030,Z3619,(R u67 Z960 67)⟩,⟨(R u32 Z1191 32),(R u112 Z2256 112),Z3873,(R u32 Z1191 32)⟩,⟨(R (R Z1443 u96 96) u124 124),(R u98 (R u82 Z2586 82) 98),Z4002,(R (R Z1443 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u32 Z1502 32),Z2700,Z4036⟩,⟨Z721,Z1866,Z3318,(R Z4149 u124 124)⟩,⟨Z1037,(R (R Z2112 u73 73) u97 97),Z3716,Z1037⟩,⟨Z1274,(R (R Z2323 u111 111) u125 125),Z3907,Z1274⟩⟩,⟨⟨(R Z400 u71 71),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u62 Z2767 62),Z4058⟩,⟨(R u79 Z808 79),(R u34 Z1917 34),Z3498,(R u79 Z808 79)⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3791,(R u18 Z1081 18)⟩,⟨(R u82 Z1329 82),(R Z2380 u126 126),Z3933,(R u82 Z1329 82)⟩⟩,⟨⟨Z528,Z1751,(R (R Z2938 u59 59) u61 61),Z4103⟩,⟨(R u82 Z914 82),(R u7 Z1973 7),Z3577,(R u82 Z914 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3837,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 Z1395 32),Z2513,Z3955,(R u32 Z1395 32)⟩⟩,⟨⟨Z616,(R u34 Z1800 34),Z3086,(R Z4122 u124 124)⟩,⟨Z970,(R u112 Z2042 112),Z3635,Z970⟩,⟨(R u32 Z1200 32),(R Z2273 u124 124),Z3877,(R u32 Z1200 32)⟩,⟨Z1452,(R (R Z2616 u55 55) u59 59),Z4011,Z1452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u62 Z1509 62),(R (R Z2724 u55 55) u61 61),Z4042⟩,⟨(R (R u79 (R Z772 u71 71) 79) u111 111),Z1874,Z3328,Z4155⟩,⟨Z1046,Z2117,Z3735,Z1046⟩,⟨Z1288,Z2329,Z3913,Z1288⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R u1 Z1666 1) 34),Z2871,Z4062⟩,⟨(R u112 Z818 112),(R u98 Z1937 98),Z3521,(R u112 Z818 112)⟩,⟨(R u82 Z1103 82),Z2172,Z3803,(R u82 Z1103 82)⟩,⟨Z1344,(R u128 (R u112 Z2475 112) 128),Z3937,Z1344⟩⟩,⟨⟨(R u67 Z546 67),(R Z1770 u3 3),(R (R Z2960 u123 123) u125 125),Z4108⟩,⟨Z924,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3593,Z924⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2226,Z3858,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u32 Z1401 32),(R (R Z2539 u81 81) u97 97),(R Z3959 u124 124),(R u32 Z1401 32)⟩⟩,⟨⟨Z637,(R u98 Z1826 98),(R (R Z3093 u59 59) u64 64),Z4128⟩,⟨Z995,(R Z2060 u120 120),Z3644,Z995⟩,⟨Z1236,Z2281,Z3882,Z1236⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z4020,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R u62 (R u32 Z1516 32) 62),Z2745,(R Z4046 u120 120)⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1892,Z3339,(R Z4160 u124 124)⟩,⟨Z1058,(R u34 Z2131 34),Z3756,Z1058⟩,⟨(R u18 Z1303 18),(R u62 Z2348 62),Z3918,(R u18 Z1303 18)⟩⟩,⟨⟨Z469,(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64),Z4083⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1944 98),Z3539,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1113 82),Z2183,Z3826,(R u82 Z1113 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u112 Z2479 112),Z3944,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u79 (R u67 Z556 67) 79),Z1780,(R u62 Z2966 62),(R Z4112 u124 124)⟩,⟨(R Z940 u3 3),Z2014,Z3614,(R Z940 u3 3)⟩,⟨(R u32 Z1184 32),Z2243,Z3862,(R u32 Z1184 32)⟩,⟨(R u32 Z1412 32),(R u34 (R u18 Z2560 18) 34),Z3989,(R u32 Z1412 32)⟩⟩,⟨⟨Z654,(R u98 Z1836 98),(R u62 Z3195 62),Z4141⟩,⟨(R u82 Z1007 82),Z2076,Z3670,(R u82 Z1007 82)⟩,⟨Z1247,(R Z2297 u61 61),Z3886,Z1247⟩,⟨Z1478,Z2647,Z4026,Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1499 u95 95) u125 125),Z2665,Z4031⟩,⟨Z687,Z1852,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4146 u120 120)⟩,⟨Z1025,Z2093,Z3694,Z1025⟩,⟨Z1262,Z2309,Z3902,Z1262⟩⟩,⟨⟨Z353,(R u32 Z1623 32),Z2753,Z4054⟩,⟨(R u79 Z804 79),(R u34 Z1906 34),Z3493,(R u79 Z804 79)⟩,⟨(R (R Z1075 u69 69) u81 81),(R u98 Z2152 98),Z3784,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1322 82),(R u112 Z2359 112),Z3928,(R u82 Z1322 82)⟩⟩,⟨⟨Z512,(R u98 Z1742 98),(R (R Z2933 u59 59) u61 61),(R Z4095 u120 120)⟩,⟨(R u82 Z909 82),Z1959,Z3572,(R u82 Z909 82)⟩,⟨Z1129,Z2200,Z3832,Z1129⟩,⟨(R (R Z1392 u95 95) u123 123),Z2499,Z3951,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z613,(R u67 Z1791 67),Z2989,Z4119⟩,⟨Z961,(R Z2033 u48 48),Z3620,Z961⟩,⟨Z1192,Z2258,Z3874,Z1192⟩,⟨(R (R Z1445 u96 96) u124 124),(R u98 (R u82 Z2587 82) 98),Z4005,(R (R Z1445 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u32 Z1503 32),Z2710,Z4038⟩,⟨Z722,Z1867,Z3319,(R Z4150 u124 124)⟩,⟨Z1038,(R (R Z2114 u73 73) u97 97),Z3719,Z1038⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2325 u111 111) u125 125),Z3908,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R Z401 u71 71),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u62 Z2768 62),Z4059⟩,⟨(R u112 (R u79 Z810 79) 112),(R u34 Z1922 34),Z3500,(R u112 (R u79 Z810 79) 112)⟩,⟨(R u18 Z1083 18),(R u98 Z2161 98),Z3792,(R u18 Z1083 18)⟩,⟨(R u82 Z1334 82),(R u63 Z2394 63),Z3934,(R u82 Z1334 82)⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),Z1752,Z2948,Z4104⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1979 u55 55),Z3579,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1156,(R (R Z2221 u111 111) u123 123),Z3848,Z1156⟩,⟨Z1398,Z2525,Z3956,Z1398⟩⟩,⟨⟨Z618,(R u34 Z1801 34),Z3087,Z4125⟩,⟨(R u18 Z971 18),(R u112 Z2046 112),Z3637,(R u18 Z971 18)⟩,⟨(R u32 Z1202 32),Z2276,Z3879,(R u32 Z1202 32)⟩,⟨Z1453,(R (R Z2619 u55 55) u59 59),(R Z4013 u124 124),Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u62 Z1510 62),(R (R Z2726 u55 55) u61 61),Z4043⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1880,Z3331,(R Z4156 u124 124)⟩,⟨Z1048,(R u34 Z2119 34),Z3738,Z1048⟩,⟨(R u18 Z1290 18),(R u62 Z2335 62),(R Z3914 u120 120),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R u1 Z1668 1) 34),Z2872,(R Z4063 u124 124)⟩,⟨(R u112 Z821 112),(R u98 Z1938 98),Z3525,(R u112 Z821 112)⟩,⟨(R u82 Z1107 82),Z2174,Z3806,(R u82 Z1107 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u112 Z2476 112),(R Z3938 u124 124),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u67 Z547 67),Z1777,(R (R Z2961 u123 123) u125 125),Z4109⟩,⟨Z926,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3594,Z926⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2231,Z3859,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1403,Z2541,Z3981,Z1403⟩⟩,⟨⟨Z638,(R u98 Z1827 98),(R (R Z3094 u59 59) u64 64),(R Z4129 u120 120)⟩,⟨(R u82 Z997 82),Z2064,Z3649,(R u82 Z997 82)⟩,⟨Z1239,Z2283,Z3883,Z1239⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2644 u123 123),Z4022,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1548 u96 96) u126 126),(R (R Z2747 u119 119) u125 125),Z4047⟩,⟨Z777,(R (R Z1900 u69 69) u97 97),Z3341,(R Z4162 u120 120)⟩,⟨Z1064,(R u34 Z2134 34),Z3763,Z1064⟩,⟨(R u18 Z1306 18),(R u62 Z2349 62),Z3922,(R u18 Z1306 18)⟩⟩,⟨⟨Z471,(R u98 Z1736 98),(R (R Z2883 u55 55) u64 64),Z4087⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),Z3543,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1114 82),(R Z2191 u59 59),Z3827,(R u82 Z1114 82)⟩,⟨Z1369,(R u128 (R u112 Z2480 112) 128),Z3945,Z1369⟩⟩,⟨⟨(R u79 Z557 79),(R u67 Z1781 67),Z2969,Z4114⟩,⟨Z950,Z2017,Z3615,Z950⟩,⟨(R u32 Z1187 32),(R u112 Z2250 112),Z3864,(R u32 Z1187 32)⟩,⟨(R u32 Z1413 32),(R u34 (R u18 Z2561 18) 34),Z3993,(R u32 Z1413 32)⟩⟩,⟨⟨(R u79 Z660 79),(R u98 Z1837 98),(R u62 Z3196 62),Z4142⟩,⟨(R u82 Z1009 82),Z2080,Z3680,(R u82 Z1009 82)⟩,⟨Z1248,(R Z2299 u61 61),Z3895,Z1248⟩,⟨Z1490,Z2652,Z4027,Z1490⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
