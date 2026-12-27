import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2533975 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 91882494582086001678942224) (lf 14832804051) (lf 3522847)) (node (lf 927820697673220230) (lf 466985) (lf 139103322218715) (lf 3539297)) (node (lf 837755303000948874) (lf 1035945575865450695) (lf 1925227) (lf 102266795671606)) (node (lf 58827026554891) (lf 12322848423038629232654) (lf 68727329415221) (lf 58827026554891))) (node (node (lf 13355835527) (lf 32439284424723) (lf 119311441748167) (lf 3211569)) (node (lf 5570224147) (lf 846779546229620890) (lf 6510338135) (lf 3457393)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 68727060930637) (lf 1523770)) (node (lf 1053944578930204810) (lf 53331750395921) (lf 133056343752886) (lf 1053944578930204810))) (node (node (lf 13624254603) (lf 3825639475) (lf 1794139) (lf 3506497)) (node (lf 188423) (lf 95509714816837451367415836) (lf 123709622460577) (lf 3408255)) (node (lf 56628003282983) (lf 120410416439435) (lf 1135039063399170220) (lf 133055269191766)) (node (lf 15906250925) (lf 132505178546321) (lf 1139544861982818492) (lf 15906250925))) (node (node (lf 5301739535) (lf 31339772796951) (lf 990912328639266970) (lf 3342675)) (node (lf 1269787) (lf 178126521466952) (lf 1612345848116297766) (lf 1179664)) (node (lf 3825606697) (lf 14027432139) (lf 1990771) (lf 131956831289446)) (node (lf 792729753094504590) (lf 120410819158163) (lf 3449251) (lf 792729753094504590)))) (node (node (node (lf 9799024774) (lf 132503030849705) (lf 16443449557) (lf 3260709)) (node (lf 114910844559501) (lf 33539064487963) (lf 139103053766861) (lf 3178857)) (node (lf 981886983751221386) (lf 1646665) (lf 1630362445917274154) (lf 123157516910646)) (node (lf 10994736881380184383498) (lf 114363102478534) (lf 139104664576181) (lf 10994736881380184383498))) (node (node (lf 7305658333200028598407) (lf 11289668611578937106450) (lf 118211661586583) (lf 3424567)) (node (lf 14161191059) (lf 102816283967642) (lf 6376087631) (lf 3277173)) (node (lf 157236471218190) (lf 50033081294923) (lf 13429788193594314162220) (lf 123159127523406)) (node (lf 3020251149) (lf 123709085573325) (lf 14020102025498824900700) (lf 3020251149))) (node (node (lf 11476885643) (lf 7852204085) (lf 12765570287955625001034) (lf 3227973)) (node (lf 3691175955) (lf 139100906021037) (lf 123709823778976) (lf 3539327)) (node (lf 100617059377319) (lf 1053955576194228362) (lf 62129722499121) (lf 126458467762266)) (node (lf 1433647) (lf 8855378520966094717072) (lf 8658067553) (lf 1433647))) (node (node (lf 3154239495) (lf 1396146674501730326) (lf 53332555817037) (lf 3490135)) (node (lf 3959644179) (lf 14228750536) (lf 15504007367) (lf 113260167282716)) (node (lf 11879653543) (lf 14832771277) (lf 1666395641519816754) (lf 133056611369066)) (node (lf 96218677297294) (lf 1089988771796639890) (lf 3383707) (lf 96218677297294)))) (node (node (node (lf 4764852231) (lf 797232803100295312) (lf 9003002018649834406036) (lf 3162411)) (node (lf 7674566190327676371080) (lf 1414163272303001642) (lf 123709890928797) (lf 3457387)) (node (lf 103914654638235) (lf 5973352521) (lf 129758144512170) (lf 1490998)) (node (lf 102815948431499) (lf 113813011087502) (lf 134706416484532) (lf 102815948431499))) (node (node (lf 109962438246537) (lf 133603213615283) (lf 53332287348821) (lf 3391803)) (node (lf 12013756563) (lf 4094124061) (lf 778319) (lf 3449251)) (node (lf 10805805200) (lf 58829979607051) (lf 139104127639757) (lf 133054732320846)) (node (lf 7315267629) (lf 132506252353743) (lf 139104664527069) (lf 7315267629))) (node (node (lf 9887797121271134789642) (lf 16443154611) (lf 121510733439179) (lf 3244363)) (node (lf 5838921751) (lf 851282596235411612) (lf 194620672491619) (lf 113259361976336)) (node (lf 127005875364007) (lf 5436448843) (lf 13577380161131920359472) (lf 138553095848026)) (node (lf 25841409253391) (lf 63227623530515) (lf 1056865) (lf 25841409253391))) (node (node (lf 96216999387275) (lf 12282388647) (lf 68725987057749) (lf 3440987)) (node (lf 6107389979) (lf 56630687883271) (lf 62129454243913) (lf 126454307012636)) (node (lf 15637815465) (lf 15906480269) (lf 16443662515) (lf 1966192)) (node (lf 3288719377) (lf 5973385299) (lf 3490065) (lf 3288719377)))) (node (node (node (lf 11208302727) (lf 32439284441139) (lf 12617996333166656897094) (lf 3408175)) (node (lf 7674638256168252833928) (lf 103916399648939) (lf 139103053717661) (lf 3309933)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 68727060930667) (lf 119859250413626)) (node (lf 129204361715851) (lf 62128917192783) (lf 1990839) (lf 129204361715851))) (node (node (lf 5033287691) (lf 837769598330101906) (lf 6510288969) (lf 3277117)) (node (lf 99516339626131) (lf 8389107765) (lf 12987084341976450695248) (lf 3391869)) (node (lf 1482921) (lf 120410416455883) (lf 139104127393965) (lf 123159664394326)) (node (lf 11611234445) (lf 123709085556881) (lf 139104597409980) (lf 11611234445))) (node (node (lf 1171471) (lf 16443220149) (lf 120960977617098) (lf 3440975)) (node (lf 117659959222418) (lf 175930450870328) (lf 16242262243) (lf 126453501706256)) (node (lf 1384489) (lf 6241787981) (lf 132506990739632) (lf 133055940280416)) (node (lf 1360112928808026126) (lf 63228026183699) (lf 3260675) (lf 1360112928808026126))) (node (node (lf 113811198713999) (lf 3825655861) (lf 68725987057693) (lf 3318163)) (node (lf 120407060603019) (lf 118210990497927) (lf 132506789404873) (lf 1277980)) (node (lf 32438747504683) (lf 43435743043599) (lf 133605898215603) (lf 2064508)) (node (lf 7583703085) (lf 7852466261) (lf 3408159) (lf 7583703085))))) (node (node (node (node (lf 1138823) (lf 97318524526737) (lf 16443416787) (lf 3178789)) (node (lf 10035389090457605750796) (lf 12416614568) (lf 123709890977949) (lf 3162467)) (node (lf 981870491076804746) (lf 963883583378350214) (lf 58830516477995) (lf 113261912113206)) (node (lf 58827831861259) (lf 114912858300615) (lf 1675403390463148084) (lf 58827831861259))) (node (node (lf 11208417415) (lf 63225878470707) (lf 14564384979) (lf 3277107)) (node (lf 3422773267) (lf 103366643826858) (lf 6510338127) (lf 3482023)) (node (lf 1812127759) (lf 14564270217) (lf 68727060930605) (lf 138550948364346)) (node (lf 1417261) (lf 62128917192777) (lf 2072701) (lf 1417261))) (node (node (lf 10403045515) (lf 7852171315) (lf 51133398278171) (lf 3522881)) (node (lf 450583) (lf 103916399665309) (lf 123709823844560) (lf 3441023)) (node (lf 56628540203047) (lf 129206509461643) (lf 1974385) (lf 1753174)) (node (lf 12684992653) (lf 132506252353681) (lf 1056863) (lf 12684992653))) (node (node (lf 43433863553039) (lf 31339772698647) (lf 120410617757850) (lf 3408215)) (node (lf 3959660571) (lf 1679561) (lf 1612345848116068390) (lf 138548129792016)) (node (lf 7046832169) (lf 14832738507) (lf 64329148555315) (lf 1884262)) (node (lf 96768768688294) (lf 133605361377491) (lf 3482023) (lf 96768768688294)))) (node (node (node (lf 1105927) (lf 132503030849681) (lf 14564368533) (lf 3309861)) (node (lf 97317584773257) (lf 33539064422427) (lf 121510733389981) (lf 3342697)) (node (lf 1286173) (lf 5436416071) (lf 1630361895557480490) (lf 126456051843126)) (node (lf 102816082665643) (lf 936862535504150670) (lf 134706483601589) (lf 102816082665643))) (node (node (lf 92918464454791) (lf 11289920815357093109778) (lf 14430134423) (lf 3506487)) (node (lf 10403111059) (lf 1548349) (lf 778331) (lf 3309941)) (node (lf 157236471185422) (lf 58829979639883) (lf 139104396091627) (lf 126457662455886)) (node (lf 7315234859) (lf 132505178595533) (lf 14020102025498824900668) (lf 7315234859))) (node (node (lf 13624369291) (lf 7852236853) (lf 12765570287955625000986) (lf 3293509)) (node (lf 5838659603) (lf 139100906021021) (lf 123709555343520) (lf 85771570872336)) (node (lf 96218610196615) (lf 1053962173263995018) (lf 13577380161132188991568) (lf 128657491050586)) (node (lf 26941189349415) (lf 1728595) (lf 1056893) (lf 26941189349415))) (node (node (lf 5301723143) (lf 1396146124410372118) (lf 68725987057755) (lf 3539287)) (node (lf 6107127827) (lf 1630279) (lf 15503777959) (lf 117658213859356)) (node (lf 11342766217) (lf 15906513101) (lf 1666395641519685682) (lf 1917034)) (node (lf 1450033) (lf 1089990970819895442) (lf 3178765) (lf 1450033)))) (node (node (node (lf 2617434119) (lf 1080961229026328744) (lf 1761367) (lf 3244331)) (node (lf 7674638247921714299016) (lf 1414163272303001626) (lf 139103322218701) (lf 3539307)) (node (lf 121508719763613) (lf 7047094345) (lf 129758144315562) (lf 138550679928886)) (node (lf 129205167038635) (lf 1712209) (lf 138554908508340) (lf 129205167038635))) (node (node (lf 1138699) (lf 102816619585683) (lf 53332287348809) (lf 3473723)) (node (lf 14161240211) (lf 8389107771) (lf 1843297) (lf 3187075)) (node (lf 15033704604) (lf 12175256455500821782538) (lf 139104127639725) (lf 1687630)) (node (lf 7315365933) (lf 123709085573265) (lf 139104664395965) (lf 7315365933))) (node (node (lf 86321394720907) (lf 12685090997) (lf 121510733439131) (lf 3342667)) (node (lf 118209782145171) (lf 1135011022027194524) (lf 133606435250403) (lf 117657408552976)) (node (lf 127005338427527) (lf 6241755211) (lf 132507057856721) (lf 126458870415456)) (node (lf 1360113478899417126) (lf 63228026216531) (lf 3162371) (lf 1360113478899417126))) (node (node (lf 113809185431691) (lf 12282290327) (lf 53332555767837) (lf 3490139)) (node (lf 102814874558611) (lf 118211393167559) (lf 62129454243881) (lf 128653330300956)) (node (lf 15637881001) (lf 1695823) (lf 134706483585203) (lf 138554572243056)) (node (lf 7583703087) (lf 6241820755) (lf 3490077) (lf 7583703087)))) (node (node (node (lf 13355786375) (lf 63225610018867) (lf 12617996333166656897046) (lf 3457327)) (node (lf 1204243) (lf 103916399648923) (lf 139103053652125) (lf 3342701)) (node (lf 8117414157133615939732) (lf 14564335817) (lf 62129722712141) (lf 123157785346106)) (node (lf 129205167022219) (lf 53331750412305) (lf 1892567) (lf 129205167022219))) (node (node (lf 2885902347) (lf 1089971177462849682) (lf 123709622509781) (lf 3350935)) (node (lf 116560313360530) (lf 4094009373) (lf 12987084341976450662480) (lf 3416479)) (node (lf 1482925) (lf 129206509478091) (lf 1135039063399416012) (lf 126458199326806)) (node (lf 15906218155) (lf 132505178579089) (lf 139104597278908) (lf 15906218155))) (node (node (lf 1140973579) (lf 9002857885867424759956) (lf 990912328639266970) (lf 3457359)) (node (lf 117659959222406) (lf 175930450870320) (lf 1892455) (lf 128652524994576)) (node (lf 3288670247) (lf 7315529805) (lf 132506990543024) (lf 1835104)) (node (lf 97318524510375) (lf 12470512453668838203410) (lf 3293443) (lf 97318524510375))) (node (node (lf 113811198697611) (lf 3825655849) (lf 105181121517887267174711324) (lf 3375457)) (node (lf 120409073885339) (lf 127008023109831) (lf 132506789404841) (lf 138548935098396)) (node (lf 58827026571307) (lf 12322848423588720623686) (lf 1099011914909499570) (lf 58827026571307)) (node (lf 3288670225) (lf 5973385237) (lf 3440927) (lf 3288670225))))) (node (node (node (node (lf 1204359) (lf 132503030849709) (lf 14295916693) (lf 3195173)) (node (lf 10035389090457605734408) (lf 1531963) (lf 139103053766869) (lf 3424615)) (node (lf 981886983818403986) (lf 1035941177416278150) (lf 1630362445917470794) (lf 117659958689846)) (node (lf 10994520702001000833034) (lf 114912858300559) (lf 1675407238955171892) (lf 10994520702001000833034))) (node (node (lf 13355901063) (lf 63225610002451) (lf 14564384967) (lf 3309875)) (node (lf 5570256915) (lf 103366643826842) (lf 794719) (lf 3391859)) (node (lf 157231907782670) (lf 15638012041) (lf 13429734148749316948012) (lf 117661569302606)) (node (lf 3288703019) (lf 53331750363153) (lf 68727329366109) (lf 3288703019))) (node (node (lf 11476787339) (lf 4094107701) (lf 51133398212635) (lf 3547567)) (node (lf 712727) (lf 139100906021045) (lf 1013430876934635680) (lf 3473791)) (node (lf 56628003266567) (lf 129207314768011) (lf 62129722695761) (lf 138552827412566)) (node (lf 15906349229) (lf 8855446076609906966728) (lf 25636634718) (lf 15906349229))) (node (node (lf 3154239499) (lf 1396146674501828646) (lf 1810525) (lf 3424599)) (node (lf 6107144219) (lf 1745097) (lf 1612345298024710182) (lf 100066027552796)) (node (lf 3825541129) (lf 15906480331) (lf 64329148424243) (lf 138553901154406)) (node (lf 96768768688270) (lf 120410953375891) (lf 3514795) (lf 96768768688270)))) (node (node (node (lf 1543626759) (lf 132503030833297) (lf 16443482325) (lf 3326245)) (node (lf 114910844690577) (lf 32439015923739) (lf 139103053766813) (lf 3359083)) (node (lf 10478164998020038606868) (lf 5973286983) (lf 130307900137643) (lf 128655075131446)) (node (lf 96218878664843) (lf 114363102478478) (lf 139104664330421) (lf 96218878664843))) (node (node (lf 110510650499207) (lf 102816619602099) (lf 972895731106496662) (lf 3522871)) (node (lf 12013723795) (lf 4094124085) (lf 6376054863) (lf 3342709)) (node (lf 1288081172219478030) (lf 50033081278475) (lf 132507057873101) (lf 128656685744206)) (node (lf 4094042157) (lf 123709085573321) (lf 14020102025498824769596) (lf 4094042157))) (node (node (lf 13624500363) (lf 12416622771) (lf 12765570287955624935450) (lf 3342661)) (node (lf 3691175943) (lf 139100905971869) (lf 1859683) (lf 95667175669776)) (node (lf 127005338443943) (lf 1053962173398212746) (lf 13577380161132188991536) (lf 131956025983066)) (node (lf 26941189349391) (lf 63227757764691) (lf 8657969249) (lf 26941189349391))) (node (node (lf 5301985295) (lf 12416639155) (lf 53332555816989) (lf 3359067)) (node (lf 3959644171) (lf 56630687948871) (lf 1044962122311188646) (lf 119857237147676)) (node (lf 15637749927) (lf 14027432077) (lf 1666395090623021106) (lf 138554169589866)) (node (lf 3288719405) (lf 1089990970954113170) (lf 3244303) (lf 3288719405)))) (node (node (node (lf 4764917767) (lf 1080961228892078224) (lf 48934106587159) (lf 3309867)) (node (lf 7674638256168252850316) (lf 1414163272302936090) (lf 123709890863261) (lf 3178861)) (node (lf 121508719730829) (lf 14027399367) (lf 129207784521898) (lf 113262180548666)) (node (lf 102816082649227) (lf 53331750412365) (lf 1990887) (lf 102816082649227))) (node (node (lf 1812062219) (lf 133603213631667) (lf 6510288983) (lf 3506491)) (node (lf 14161436819) (lf 68723570860061) (lf 53332555800657) (lf 3219847)) (node (lf 160532187676712) (lf 12175328513094859710474) (lf 139104396091597) (lf 138552290541646)) (node (lf 11879686315) (lf 132505178595473) (lf 139104127525053) (lf 11879686315))) (node (node (lf 918828891648401546) (lf 16443187381) (lf 121510733373595) (lf 3359055)) (node (lf 100065692762246) (lf 4094107697) (lf 15705358563) (lf 119856431841296)) (node (lf 1035923583082487942) (lf 7315497035) (lf 132507057660081) (lf 128657893703776)) (node (lf 1360113478899417102) (lf 50033618214931) (lf 3187075) (lf 1360113478899417102))) (node (node (lf 96216999387271) (lf 828762948696850582) (lf 68725987057741) (lf 3539291)) (node (lf 120407060603027) (lf 127007486189767) (lf 1621353597059530792) (lf 131951865233436)) (node (lf 8560118009301034123400) (lf 44535523139599) (lf 16309313747) (lf 1982578)) (node (lf 62125695688721) (lf 7852433491) (lf 3522845) (lf 62125695688721)))) (node (node (node (lf 10134610055) (lf 63225878454323) (lf 12617996333166656798742) (lf 3506479)) (node (lf 1812127763) (lf 103916399583387) (lf 8265136760400524181660) (lf 3285391)) (node (lf 8117414157133615939724) (lf 15638077641) (lf 62129722712109) (lf 126456320278586)) (node (lf 837765199746654346) (lf 62127843434513) (lf 1892535) (lf 837765199746654346))) (node (node (lf 5033385995) (lf 1089973376486105234) (lf 123709622509769) (lf 3375425)) (node (lf 1237015) (lf 8389107757) (lf 123709890961617) (lf 3359103)) (node (lf 12081004712) (lf 129207314784459) (lf 1080994218401956012) (lf 128657222615126)) (node (lf 12685025453) (lf 132506252353737) (lf 139104060407996) (lf 12685025453))) (node (node (lf 1140973575) (lf 1499191) (lf 120960977617050) (lf 3490127)) (node (lf 3825393685) (lf 175930450837552) (lf 56631493189671) (lf 131951059927056)) (node (lf 3825541159) (lf 5436448781) (lf 132506722107568) (lf 138553498501216)) (node (lf 97318524510351) (lf 120410953392339) (lf 3326211) (lf 97318524510351))) (node (node (lf 113811198697607) (lf 466999) (lf 123709890978005) (lf 3490145)) (node (lf 120409073868947) (lf 118211393151111) (lf 132506789159081) (lf 131953073193006)) (node (lf 58827831877675) (lf 12322848423588720623630) (lf 2007157) (lf 58827831877675)) (node (lf 7583703081) (lf 7852499029) (lf 3473695) (lf 7583703081))))) (node (node (node (node (lf 1204363) (lf 97318524493969) (lf 14832836821) (lf 3227941)) (node (lf 97317584773263) (lf 33539064487979) (lf 121510733455517) (lf 3457383)) (node (lf 981886983818403978) (lf 1035945575462789254) (lf 1630362445917470762) (lf 119858981978166)) (node (lf 10994736874783114616842) (lf 113813078204559) (lf 139104664576213) (lf 10994736874783114616842))) (node (node (lf 13356032135) (lf 63225878437907) (lf 14430134471) (lf 3359031)) (node (lf 10403094675) (lf 103366643761306) (lf 6376087639) (lf 3424627)) (node (lf 157236471218198) (lf 1663051) (lf 13429788191944845393964) (lf 119860592590926)) (node (lf 4094009387) (lf 62128917192721) (lf 68727329366077) (lf 4094009387))) (node (node (lf 13624270987) (lf 3825639445) (lf 50033349713947) (lf 3178821)) (node (lf 5838921751) (lf 103916399599773) (lf 123709823844512) (lf 3506559)) (node (lf 10847144912192706764806) (lf 981897982156300426) (lf 62129722695729) (lf 123159932829786)) (node (lf 15906218125) (lf 8265082710607389065360) (lf 8658067569) (lf 15906218125))) (node (node (lf 5301723147) (lf 1396146674501828630) (lf 53332555817045) (lf 3473751)) (node (lf 50031738724379) (lf 1745101) (lf 128108608413863) (lf 102265050841116)) (node (lf 7046897705) (lf 13758980237) (lf 1666395641519816786) (lf 131957099724906)) (node (lf 96768768655502) (lf 133605361344659) (lf 3547567) (lf 96768768655502)))) (node (node (node (lf 2617368583) (lf 132503030800529) (lf 14832803989) (lf 3162407)) (node (lf 6493974569610265067656) (lf 11584825526706189451290) (lf 139103322218709) (lf 3391851)) (node (lf 10478164998020038606860) (lf 7047028807) (lf 129758144512202) (lf 131953610063926)) (node (lf 129204361732267) (lf 114363102445710) (lf 138554908754100) (lf 129204361732267))) (node (node (lf 109962438189190) (lf 102816485367955) (lf 1777753) (lf 3359035)) (node (lf 14161207443) (lf 4094124077) (lf 778327) (lf 3252619)) (node (lf 123705863938193) (lf 58829174300683) (lf 132507057873069) (lf 131955220676686)) (node (lf 3288702989) (lf 132505178595529) (lf 14020102025498287898684) (lf 3288702989))) (node (node (lf 7453250302387237781643) (lf 12685058227) (lf 12765570287405265141786) (lf 3162443)) (node (lf 5838659591) (lf 139100905906333) (lf 63229100089443) (lf 100065222246416)) (node (lf 100617059360903) (lf 1679437) (lf 13577380161132188794928) (lf 1785946)) (node (lf 26941189316623) (lf 63228026200147) (lf 1056881) (lf 26941189316623))) (node (node (lf 81605370723237347941498886) (lf 12416639143) (lf 68725718605853) (lf 3391835)) (node (lf 6107127819) (lf 56630151012359) (lf 1908841) (lf 123155772080156)) (node (lf 12416589993) (lf 15906611405) (lf 16443662547) (lf 133057014022256)) (node (lf 3288719401) (lf 1744981) (lf 3457297) (lf 3288719401)))) (node (node (node (lf 9597689991) (lf 1466419) (lf 48934106488855) (lf 3359023)) (node (lf 7674638256168252850312) (lf 1414162721943142426) (lf 139103322218653) (lf 3244397)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 1941613) (lf 117660227125306)) (node (lf 129205167055019) (lf 53331750412361) (lf 1990871) (lf 129205167055019))) (node (node (lf 2885804043) (lf 133603213598867) (lf 6510288981) (lf 3522875)) (node (lf 7748434236364146507923) (lf 4094074909) (lf 12987084341976450695256) (lf 3375485)) (node (lf 1417385) (lf 12175328519691929477130) (lf 139104396091565) (lf 119861129461846)) (node (lf 12684992683) (lf 132506252353741) (lf 139104597410012) (lf 12684992683))) (node (node (lf 918828892453707914) (lf 12685058197) (lf 120410684874907) (lf 3408207)) (node (lf 117657878806662) (lf 175925887434800) (lf 16242229475) (lf 123154966773776)) (node (lf 1035927981128999046) (lf 5167996941) (lf 132506990739664) (lf 131956428636256)) (node (lf 1360113478899384334) (lf 63227757748243) (lf 3227907) (lf 1360113478899384334))) (node (node (lf 113809185431687) (lf 1515577) (lf 53332555702301) (lf 3342685)) (node (lf 102814874558603) (lf 113812943986823) (lf 1621357445551554600) (lf 133051376877596)) (node (lf 1400875) (lf 44535523106831) (lf 16309182643) (lf 138554706460786)) (node (lf 3288702993) (lf 6241853525) (lf 3359007) (lf 3288702993)))) (node (node (node (lf 11208351879) (lf 63225475784723) (lf 12617996332616565440534) (lf 3522863)) (node (lf 3422740499) (lf 102816351084699) (lf 6510338139) (lf 3375473)) (node (lf 8117414155484147122316) (lf 14027399305) (lf 68726792478765) (lf 128655343566906)) (node (lf 1053937981860438154) (lf 62128917192781) (lf 1761463) (lf 1053937981860438154))) (node (node (lf 11476770955) (lf 1482805) (lf 119311374647496) (lf 3473729)) (node (lf 188435) (lf 8389107741) (lf 123709890896033) (lf 3383707)) (node (lf 1368103) (lf 129207314800843) (lf 1135037413930401964) (lf 131955757547606)) (node (lf 11879686285) (lf 123709085524113) (lf 1139544861982818492) (lf 11879686285))) (node (node (lf 3154255887) (lf 31339772796967) (lf 120960977551514) (lf 3539279)) (node (lf 5973155863) (lf 630857) (lf 1612345848116297798) (lf 133050571571216)) (node (lf 7046766631) (lf 7315628109) (lf 1085497268139327664) (lf 128658296356966)) (node (lf 96218744414351) (lf 133605361361107) (lf 3350935) (lf 96218744414351))) (node (node (lf 783705509597364358) (lf 466997) (lf 123709890977997) (lf 3514795)) (node (lf 120409073868939) (lf 127007486173319) (lf 128108541313192) (lf 1425454)) (node (lf 58827831894059) (lf 12322848423588720590862) (lf 68727329415253) (lf 58827831894059)) (node (lf 7583703057) (lf 14564368595) (lf 3490079) (lf 7583703057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b360ff81f30d99 0x1dee1cc84a306f5 0xe323bec31b05d1 0x137a3bfc391062a) (w 0x1afc2fb478185d6 0x18f23c1c63d0bef 0x3c409347858d7e 0x1d3c390849f0f0f)) (q (w 0x190e2f386428f13 0x1c6a3c5c0e10549 0x129425d478d81e2 0x17a435e85c48f1f) (w 0x19ec35f86bc8f23 0x12ec3cac5c50f27 0x18be35f862e8977 0x1e5e3b083a70db1))) (q (q (w 0x1394343c5e30d0d 0x185e3c286168f33 0x1df23cdc33f08b1 0x1e7e1c7879d86c2) (w 0x17c2300c5e70c01 0x65c0f445f18cfe 0x1e8e0a181d28f43 0xb723d2c2350545)) (q (w 0x1b1c2e247a783e6 0x1eae2ff85e50f53 0x4a23d6c2eb071d 0x1e7c1c847af81e2) (w 0x1ec60bf81d48f3f 0x1e2a3d9c2370011 0x18bc31e478b8556 0x172415982d90522)))) (q (q (q (w 0x1ede29585568f6b 0x131c26483ff0f39 0x143a3cec45f08ba 0xec426547b98a56) (w 0x19f633f867c8f77 0x132a32dc6a30cb5 0x19fc32e47bd877a 0x18a23dfc61d0cbb)) (q (w 0x179431a45e18bc2 0x1f0635d86308c53 0x18a433947c38bf2 0xb842ef864c8c53) (w 0xeb417447c58c1a 0x17123e4c47f0f8f 0x123c17446c38d86 0xce422f47cb8926))) (q (q (w 0x178c30d47cd8912 0x41c00381048f9f 0x41e1d482e8820b 0x189e31e86bf0c4d) (w 0x19923e8c5e50c55 0x1f4e2fd86658d62 0x17842fd47d5883a 0x17fc3e8826a8faf)) (q (w 0x186c35186c48fb3 0x1f6e0eb861b8b8a 0x75c30fc5e70c3d 0x199432c47dd8cd6) (w 0x1f8624482e88fbf 0x17fa35cc6bb0d71 0x179430e47e38bca 0xb822f2c5ff03ae))))) (q (q (q (q (w 0x177c30645ff8c8e 0x91c32685df826a 0xd0422f424785c2 0x18760cb85128c1b) (w 0x19523f2c4d30a21 0x1aec33746558d7e 0x17f23f4c6630fcf 0x17443ad47eb8cb6)) (q (w 0x17962f281248fdb 0x11623f7c7d50255 0x5440f447f18682 0xacc15886fa8fe7) (w 0xb6c3c286bc8feb 0x1e1615f86bd8b8a 0x1cca3fbc4ab0e9d 0x12bc3a147f98962))) (q (q (w 0x1ff626787548ff7 0x1ffe03d819503c9 0x156c2ac831d09fd 0x1c7407186f09003) (w 0x1b1e33f86c69007 0x1572402c7ab0255 0x1a82403c31b0642 0x11bc3a345e38bc6)) (q (w 0x1a32404c6ef0eba 0xbfc1c7468d8d7e 0xad40bf82948d7f 0x20360f882dc9017) (w 0xd2a353c6b10d4d 0x203e1c7839106c2 0x15742ac836b0a7d 0xd220b9c1731023)))) (q (q (q (w 0x204e22e846306c6 0x2056282868d0d6d 0x205e12682530549 0xa9415481b7033d) (w 0x206e35985d29033 0x207609a80010c06 0x1a9240fc17b0302 0x12943ad46a58d76)) (q (w 0x208e0bf81d89043 0x20963b1859b0e85 0x209e3ba85970e85 0x185e0ea861705b5) (w 0x174e2ea85d30001 0xe3a2eac315060d 0x17541c64829804a 0x6d40d045d58722))) (q (q (w 0x186635d86189057 0x20ae0f4882b03cd 0x20b6390817f0dfd 0x18da417c3af05d1) (w 0x50c27245e78bce 0x12402585148c6f 0x20ce19f83909063 0x15642ad831d078d)) (q (w 0x1140238514906b 0x20e62958510906f 0x79241dc57d0b6d 0xaac2dd483d832e) (w 0x210629585b6907f 0x210e2cc859d09ad 0x11643f0c4850fc1 0x3f41f28462908b)))))) (q (q (q (q (q (w 0x21262048590908f 0x20ee2b385171075 0x1fc2425c0fd08b9 0xe4421382f30fc2) (w 0x1a8c348484d8682 0x16da319c6330d23 0x792427c5bd04b2 0x792428c1bb0382)) (q (w 0x792429c1b7037a 0x1240f4485582d2 0x2166111829290af 0x5fc28486330529) (w 0x216e35d868e8c67 0xe3a42ec40307d1 0x133c413485f875e 0x179c1484861904a))) (q (q (w 0x219627c855690c7 0x16f230cc6190d1d 0x1acc327468f881a 0x1f2623e87c88c9f) (w 0x118a433c3b10985 0x7c436e4869867e 0x7240f986fd8dfa 0x1bf636686fc90d7)) (q (w 0x118a436c5190b5d 0x14642a7486f87c6 0x1a16358868490e3 0xba2358c2fb0721) (w 0x9c1c5487388fe 0xbcc1c44875803e 0x21e609d821490ef 0x155c2ad817109fd)))) (q (q (q (w 0x10ec21e82e890f7 0x21ce23e887290fb 0x16ba43fc83b0a09 0x14222e1c5c3102a) (w 0xeb408348158d22 0xeb63e781d4820f 0x16ba440c3b10711 0x191a2f4c5e90d6e)) (q (w 0x191e17080011036 0x86610c82211039 0x8862d982590b25 0x131a2c9c3bd05d1) (w 0xb9c21f84cb06d2 0x8d415445b385c6 0x1f163e281349037 0x220e264831b098d))) (q (q (w 0x16da442c2ab0b79 0xcfc1c448878812 0x222e24085ba9113 0x49a446c05f0d9d) (w 0x17e2447c4af018a 0x1f0c09448918d76 0x12da449c2b30526 0x1f9c36048958f2a)) (q (w 0x22662e28449112f 0x226e24f85c908d6 0x22762cb859b09ad 0xca6194832d0c8d) (w 0x117422c804b0691 0x9442b98590865b 0x131c09783c8913f 0xf2617382e50986))))) (q (q (q (q (w 0x15b2450c36f0a7d 0x19b2146c50b051a 0x14122f4c4490bd2 0x2244337466d8a32) (w 0x3c422687870cdf 0x1b1636285c49123 0xedc2c948a38d46 0xcac072844c8b27)) (q (w 0x155c0e088a0914b 0x38c09348a78aba 0x22ae235844c9153 0xe3242ac85503d1) (w 0x194a456c04b0086 0x419a85dd0c76 0x22c6298850e915f 0x22ce27883a30a95))) (q (q (w 0x1f4613387d10cd1 0x49a45ac2ab054d 0x1eac09347d58faa 0x22e62328894916f) (w 0x1aec360c6c10b89 0x171436386688d77 0x1eae3d587868d8f 0xb8245dc46b1129)) (q (w 0x19fc334464d8c9a 0xa5c2f386c88cd3 0x191431648bd8b8a 0x171413386c90c5b) (w 0xe340108388917f 0x1a8645186a08043 0x9aa451c3b10041 0x8418348c18c5a)))) (q (q (q (w 0x34409348c38712 0xdbc1b584c2918b 0x192632482e0918f 0xa54318c6bb0c61) (w 0x41c19d88c28d77 0x3c422648c985d2 0xb8632582e09197 0x13da325c4ab0b89)) (q (w 0x57e26f84e502be 0x19ca466c7950971 0x3fc23146738cfe 0x23460688266919f) (w 0x1444287804d068d 0x18c6318829291a7 0x161c46ac48f0b6d 0x192c3c984b891af))) (q (q (w 0x1194466464b88d6 0x171444b844a8f27 0x132420384ca912f 0x236e23e879a91b3) (w 0xdea46ec4ef0ab1 0xbb43bd48df85da 0x238e030880491c3 0x882472c0610251)) (q (w 0x17443c74221881a 0x1e1e255878691cf 0x1eba455c49f1155 0x12441e448e9894a) (w 0x22ee24f88ba8793 0x192a475c5cb0f09 0x176c000464b894a 0x17762ee80008bb7))))))) (q (q (q (q (q (q (w 0x22ebc5d70001 0x180c09a40018bb2 0x180e30281348bb3 0x4d2302c6070269) (w 0x182c09a46078c12 0x171636485c4826b 0x17ca2f7c6a30bdd 0x19142fa45f38cfe)) (q (w 0x182635986828beb 0x1842305c6b30c1d 0x1ad4301460f8d66 0x175e35785d68c07) (w 0x1922302c6af0c09 0x1a7400046118d5e 0x181e34e86068003 0xb822edc6790bb5))) (q (q (w 0x18ec2ee42e18cf2 0x18ee201889e8bbb 0x2242322c4af1189 0x172445d46498956) (w 0x192e2e4864a8cf3 0x113c20f81230701 0x1b143f386650cb6 0x237a33fc6c10d86)) (q (w 0x13fc2ae46838656 0x1a7629f81c1026e 0xac416c46a390f6 0x1ace19588988d5f) (w 0x67a35ac36f0ab5 0x1e4431e46c98092 0x1a86350854e9123 0x230a44cc5db0c49)))) (q (q (q (w 0x14d443d489f8672 0xe24023834a9177 0x70429f48c5871e 0x14f246fc5570aba) (w 0x2354476c5bb038a 0x23be06585dc91ab 0x177a478c12b019e 0xb9c21f48f3857a)) (q (w 0x23de09784c891eb 0x67a24ac4950772 0x177433048f9808a 0x1a8628c86a091f7) (w 0x117247ac8f50985 0x23fe07088fd8796 0xf6419449018836 0x241644882d89207))) (q (q (w 0xe3a483c5170ab5 0x24260238003060e 0x15942d6490b8696 0x243e20185ba921b) (w 0x1454488c1bb0a81 0x7c00449138a1e 0x245e29588d2922b 0x199a48cc0cb0651)) (q (w 0x133c20c85050d22 0x246e1e9832b05da 0x115c45680210011 0x446088813088af) (w 0x148629185210f89 0x244a291c8ed0b6d 0x38432248ed867e 0x247615986bc9227))))) (q (q (q (q (w 0x112a48fc2ed09bd 0x16f2237c0e508de 0x9642c8492184b2 0x143a491c5b70b7a) (w 0x133c282492586c6 0x126424d82e8924f 0x24a62ef869a8937 0x248c443c407110d)) (q (w 0x149634b85249257 0x24b618c83150aad 0xc762ad831d0ab1 0x143a497c2bd0269) (w 0xd4c1bd493189a6 0x342ee493386b2 0x24d61bf837b0072 0x8a249bc3650691))) (q (q (w 0xe419b493984c2 0x141249dc37f06f6 0x1a2a1a9c35f06a6 0x15cc152493d8bbe) (w 0x3ec152493f8b76 0x24c41b188d29283 0x93c11d44d389a6 0x250e15482a71263)) (q (w 0x251618d83210f6d 0x251e316821704cd 0xa9a4a4c3210aad 0xb724a5c19b01ee) (w 0x2cc1f4494d8c7a 0x164c264494f88be 0x254e067841e92a3 0x10624aac0cf0651)))) (q (q (q (w 0x14d4491495785da 0x256e1a4845e92b3 0xcb41f480070166 0x234c27c84d692bb) (w 0x1ab24afc52b0f6e 0x121c17449618bbe 0xdbc488448b8916 0x61a488c50f0a2a)) (q (w 0x21fa309c6050c26 0x117422f83cb064e 0xf5c065841e90ff 0x2596296850e92c7) (w 0x1df620383690ef9 0xb624a7c94f08b1 0x3d422e49678566 0x25ae15982da92d3))) (q (q (w 0x16f219ec33d1161 0x8ea458c5330592 0x25b615182a70162 0x19c03585dd0ca5) (w 0xbb44b1837f1276 0x176430781849277 0x1b0c353856692df 0x25ce16785bc92e3)) (q (w 0x113a4bac1b50421 0x164c3db4977864e 0x240e1e789028f6f 0x1b1c4abc3d312ad) (w 0x157e106855e8d8f 0x49a4bcc1c50b75 0xda4174497b8186 0x25fe29b85b892fb)))))) (q (q (q (q (q (w 0x23b448882e7129d 0xe2418b88c29303 0x261619c894e9307 0x18824c3c1bb0339) (w 0xcd2100c2010c06 0x1e6a19ac5ff0c9e 0x2612301c40d0806 0xcfc4c0462185ce)) (q (w 0x2606245845e8c9f 0xe224c2c0450719 0xcec4b2498985ea 0x117c059845692cb) (w 0x127222bc33f0f36 0x7f42ef498b85ca 0x344095498d83f2 0x2646193838c931f))) (q (q (w 0xfe417086ab0b05 0xfe62d785a90496 0x160e1f380fd08c5 0x20ba2d4c3650aad) (w 0xebc43b482f8756 0x265644382e89327 0x1a724cbc52b128a 0x16a446f469d86ca)) (q (w 0x1a7634e887a8b53 0x8a24ccc2370551 0x85c2b6499b8c46 0x267e17f8390933b) (w 0x25a24d0c1830a15 0xb9c4ac496987ce 0x268e1b582e892b3 0xe3a4d2c2e70a79)))) (q (q (q (w 0xf4c20d49a785ee 0x26ae1e984189353 0x26b622487e9083d 0x23124d7c2e3087d) (w 0x26c61718317128a 0x1524d9c0b507d1 0x39c225436786ce 0x26de0ca82a6936b)) (q (w 0x6bc1ae83fb048d 0x43e087810d02c2 0x17720d7c1970551 0x16b2123c0e901da) (w 0xd7615c82d90492 0xfee0f681ef0bb1 0x26e607580ef0bb5 0x26ee156827f05b1))) (q (q (w 0x26f60f681ef0269 0x26fe153824f0551 0x79a4e0c0fb054d 0x82c0f249c380ea) (w 0x271e0cb82a6938b 0xe424e4c20503c9 0x55c0f449cb80f6 0x93c2dd49cd90aa)) (q (w 0x22be01c88ae939f 0x11624e8c02703d1 0x1fba4e9c45f0166 0x82c0f347ef818a) (w 0x13542bd85a093ab 0x113c3f4841893af 0x2766204843e8fd3 0x14542888365068d))))) (q (q (q (q (w 0xb2c49f845c93b7 0xa9249fc48d01f6 0x17443d449dd846e 0x278603c81e693bf) (w 0x78a4f1c16d02ad 0x2c415149e5829a 0x70c02a49e7854e 0x4a202ac1190236)) (q (w 0x117208cc0e50956 0xebc1c4411b8fc2 0x27a6128823a8387 0x20024f5c6050ca1) (w 0x1d724f6c137040a 0x93c16949ef8cda 0x27ce056800893e3 0x118c22f840112f9))) (q (q (w 0x69c40e4315862a 0x27d60ca894292fb 0xb6a4fbc14f1055 0xdbc2a049f98562) (w 0x14544c3850e93f7 0x186630c8508930f 0xc561c883150719 0x5060a281411039)) (q (w 0x15aa307c60f0bb1 0x187c0e9456b8d4a 0x27fe0e2854093fb 0x13a500c1f112d5) (w 0x100422f404f82ee 0x2642501c8cf07d2 0x10041f449918726 0x217e17b885e940b)))) (q (q (q (w 0x281e17483df0235 0xebc46f8319071d 0x1214487811a9413 0x14e42de448585ca) (w 0x243e18c83068a73 0x1452505c317060d 0x1b42506c51106ca 0xdfa507c06d00be)) (q (w 0xc040144a1185da 0x186e30d81d89427 0x1f6a50ac06d1009 0x34420d47db8286) (w 0x1c5407186e8942f 0x286e29785109433 0xa9a50ec39906f9 0x27fe506851113fe))) (q (q (w 0xacc431c8630b89 0x28862ed8614943f 0x10c48a4185830a 0x279c48ac1e503c6) (w 0x28960c58a23854e 0xfae229840107d5 0x114e2dc840d0b21 0x2d42314a278b7a)) (q (w 0x28ae12982a29453 0xb2429984531161 0x25b6164896c88a7 0x16da347c68f0b21) (w 0x63c41545b792f2 0x14dc4f6497983d2 0x63c299851093db 0x62c42982a68a67)))))))) (q (q (q (q (q (q (q (w 0x9361268a2a945b 0x1cba2c7c68f0b1d 0x1bea347c39b074e 0x157237dc46b08da) (w 0x19541be4a2b8b26 0x156629585588cab 0x1d42517c32b06f5 0x1bee37d86ed08f2)) (q (w 0x15a518c4cf0e15 0xdb6047809706da 0xa8a519c36f0a79 0x65c4ed4a35858a) (w 0x28de0cb851493b7 0x20224ebc59513ad 0x28cc2dd46fb8df6 0x28ce12a88098b72))) (q (q (w 0x28e60f181971021 0x7824e1c14b1385 0x28ee103814b00ea 0xee61dc83bf05d1) (w 0xefe00e802303cd 0xda43e587e10939 0x286a51ec40d0936 0xe6425c4a3f831e)) (q (w 0x79c02281a09483 0x10643ef837a9487 0x270616589c08fbf 0x24e6120809f1271) (w 0x248629589211081 0x28f62dc8a3d0b79 0x4c2522c05903c9 0x164c2614a478596)))) (q (q (q (w 0x292e195844c9493 0x1172526c3c105d1 0x5fc2834a4f81f6 0x1efe3df81d694a3) (w 0xe32529c33f0719 0x1b1252ac3b300f2 0x20023ccc4cf0f32 0x10d43ad4a57838a)) (q (w 0x78a52dc74314b3 0x282252ec1e7008a 0xd2c3bf4a0985c6 0x120c3ce4a5f85c6) (w 0x298643e84ca8f3b 0x1c12531c06d0e05 0x1942ee4705818a 0x16341744a658c9a))) (q (q (w 0x2ce05983ea94cf 0x25aa1b3c04106cd 0x12ac46543eb8b96 0x21c62e388709197) (w 0x285a436c5c710d9 0x129c4d4496b895e 0x63e0c789c89353 0x1a0a452c4a91149)) (q (w 0x12ac23746838952 0x239625888e488df 0x255a3d7c4ab0f5d 0x12bc4b149578952) (w 0x26c618d89b092c7 0x277a4c7c4af131d 0x173452049c9894a 0x114e09d845293bf))))) (q (q (q (q (w 0x227a363c4a90d8d 0x129c3f4489f85c6 0x26b625389ac8fd3 0x1fba1aec5cb06b9) (w 0x12b43ef47ef895e 0x12be25788f08fbf 0x24ea33fc4b10cfd 0x1406d48f18962)) (q (w 0x173445940d981b2 0x22ce25389aa81b7 0x277a49dc4a31439 0x172c50044a38946) (w 0x277e00389f49357 0x257a359c4a90d65 0x172c48e495f85c6 0x27d62e58a1e923b))) (q (q (w 0x1af248dc4ad1235 0x6ec29e4a018562 0x175c2f6806e942f 0x12c22a834a943b) (w 0xc0028100943f 0x29061058a2a8203 0x117252ac33f14a9 0x133c2704a6988ca)) (q (w 0x29b628d87c494d7 0x139e01384e713c5 0x138a537c2e30a7d 0x4fc0f344e385da) (w 0xbb43b24a7180b2 0x16740aa4a738e6a 0x52440041558272 0x29bc27f4a7582a2)))) (q (q (q (w 0x29de52f830694df 0x67253cc04d0ba9 0x676288850f009a 0x1ca227ac93d09e9) (w 0x20a249ec6d7073a 0x28342a04a7b80fa 0xd0c2ea4a7d8a22 0xd0418a4a7f8006)) (q (w 0x1d1c4d487389503 0xcac2854a838eb2 0xc161728304950b 0x15a543c1971445) (w 0x1e4049437186e2 0x2a2e05582a49513 0x159a364c6c90549 0x163c4bf4a8d87a6))) (q (q (w 0x12042de458f8a6e 0x2a3e01280d692ff 0x4f2548c9e70011 0x69c4b74a93845a) (w 0x18e6303863892df 0x279c153804b0205 0x2a5e06289a8952b 0xa924c1c4c11305)) (q (w 0x267a514c0fd1452 0x1874386499f80fa 0x233a30ec5170a32 0xb1c5494a99868a) (w 0x7a254dc2a9054e 0x4ec5194a9d80ea 0x289c4d285909467 0x115454a45919012)))))) (q (q (q (q (q (w 0x2a5611982a2934b 0x289a54fc8370f41 0x2042550c5910382 0xc9c2314a6f94de) (w 0x29a61e58a689547 0x2452552c3b10ab9 0x88c1334aa781fa 0x2aae16282a49553)) (q (w 0x1c0a556c18b13cd 0x1bb2557c72b0286 0x4a43d786ed81c6 0x5fc30c87b09563) (w 0x2ace26787488c33 0x2ad6394832b0e8d 0x1922376c0f10dd9 0x5fc38646498656))) (q (q (w 0x31438b4ab78e02 0x1c1606187048e2f 0x1d8a4fec9fd0b89 0x157255cc7110286) (w 0x171c3624abb876a 0xbb40368380957b 0x2b060688268957f 0x75c0e9803712f9)) (q (w 0x149e293854c9587 0x2a0a562c1f305b5 0xcac3af4a838cd2 0x2b1e1bf837d05da) (w 0x1ec438681430ebd 0x173c3b8475f83ae 0x2b260a581e68f63 0x622479c2b911e5)))) (q (q (q (w 0x11c43264acb806e 0xd1428a447188ea 0x74c56581d6959b 0x75400781469597) (w 0x51e2ec860b03a6 0x792305c0770d7d 0x1a442834acf8332 0x2b4e23584b895a3)) (q (w 0x274a56ac07b03c9 0x53c0f34ad7867e 0x8256dc07d15b3 0xd041c64add867e) (w 0x3b42e94adf80e6 0x2b8e19f88a295c3 0x2412292c6050a49 0x12441dc4905894a))) (q (q (w 0x227a248c4cb098e 0xe9c5694ae58752 0x3342e94ad38b8e 0x156627d855895cf) (w 0x156a574c66f1149 0xc743f04aeb8b26 0x278e00f89e295db 0x153a1fac3f50b09)) (q (w 0x88c3184aef874e 0x2bce0f9891c95e3 0x1384272830f09ed 0x201c1b782e895eb) (w 0x3a4570436f8ab6 0x2b9a57bc5d915c3 0x5fc4314ae78192 0x24162e8890490c7))))) (q (q (q (q (w 0xfd62b483f50ad9 0x177c30486ad09a2 0x1942ed44d18bb2 0x5e40e9460980d2) (w 0x2be62c385ba82f3 0x23da57dc52b0ab5 0x101c1b748f78786 0x2bf63e584c686df)) (q (w 0x145441b80490629 0x6d40e0851295ff 0x29361dd8a4c9603 0x15b2581c17f0521) (w 0xf044324b05899e 0x24a64948528960f 0x1572584c3550a51 0x1af2585c4f90782))) (q (q (w 0x216c2854b0d83e6 0x2bd2587c4cf0d82 0x1b43d74b118d16 0x2c5630489bc9627) (w 0x8aa58bc4fd05d1 0x11ac3a7422b9132 0xe6c39948998ef2 0x13ec55d4b198972)) (q (w 0xaa40db82d29637 0x1e643b54b1d854a 0x1f40f34b1f85da 0x2c8e0f386fe9643) (w 0x7ac02c813f039e 0x28e051822a964b 0xb72115c2eb0715 0xb02593c27b03f6)))) (q (q (q (w 0x1ec42a42c18c72 0x2ca613c85d88c73 0x7a254ec1971539 0x2c643704b2b80fa) (w 0x1be423c87789633 0x1b72597cb19165b 0x1a3e34786d10732 0x1b4625c83a70ee1)) (q (w 0x80e0c5820303c9 0x286a598c27d0e21 0x1b409541938326 0x5240f34a1b818a) (w 0x10542254b33840e 0x17c36e4b358ce6 0xb24162813c8dbb 0xd440348a64966f))) (q (q (w 0x113408c83d907e2 0x1f9c18886010896 0x1b0446685c5112a 0x4f2532c0e508da) (w 0x1dd259cc20d041e 0x22da532c6f914ca 0x2cd644a87a9166a 0x22dc33484430835)) (q (w 0xa8a59dc7a9112a 0x7c437046c98d92 0x143449b4b3d85b6 0xd142894937809a) (w 0x1dd458f87628a27 0x1bd415f8772963f 0x2cfe2e986948ee7 0x19325a0c39b0c95))))))) (q (q (q (q (q (q (w 0x177a23bc47708e6 0x3c459a4b43856e 0x1f8c0e687ae968b 0xacc3d4891d0d76) (w 0xa2c0ea4b4781e2 0x1cdc06887068517 0x2d2e07586469693 0x11325a6c7e30231)) (q (w 0x1b0446687e706a2 0x140814b4f88d2 0x1e9c3b94b518006 0x2a4c5554b5385b2) (w 0x3c43804b55827a 0x2d66232892096af 0x1b2a5adc82d0ed5 0x83c58d4b5d8562))) (q (q (w 0x83c27e8aba9637 0x3dc07980089577 0x2d862e58b4696bf 0x1a82586c5cf1619) (w 0x17443c246a18732 0x138e0a184e28f0b 0x1cba5b1c2ed09c9 0x177a5b2c72d0a32)) (q (w 0x12342de4b6784f2 0x10cc1cb84ba96d3 0x28062e88a0096d7 0x1186193846508c1) (w 0x22921e6c3cd0c8d 0xcc42274b6d88da 0x6d409e4b6f81de 0x1cca0b8c17116e3)))) (q (q (q (w 0x2db43734b1f963e 0xd14004471f8e3e 0x10d40628b3a96e7 0x2dd61cc84ba9677) (w 0x1d1250cca19111d 0xe643b84b77886a 0x1e563ca84b90e66 0x2ea5b2cb650e69)) (q (w 0x45e08b811d081e 0x1b0c45b86651201 0xcfc4c3411d818a 0x10d445c811c881f) (w 0x676295819c823b 0x293c15284851365 0x2dd221ac0fb091a 0x3c43a8448594b6))) (q (q (w 0x167c3a148b98e46 0x19ec1cd86549203 0x26ce0cd85148cab 0x8f217dc2fb0f3d) (w 0x39438c4b7984a2 0x3d40044b7b8dce 0x1b84577877096fb 0x25418f802e95df)) (q (w 0xd8c50f408f811e 0x71e0e38370863f 0x28ca1b8c4ad1421 0x12a45174a1184a6) (w 0x129625288a8943f 0x2a2a255c4ab16dd 0x12b455f40ad815a 0x1e9e2e787a6945f))))) (q (q (q (q (w 0x235224fc49f15a5 0x4ec2c748d5891e 0x12b62568a1a8b1f 0x2852253c4a7158d) (w 0x128436844b18962 0x10d616584348da3 0x2cba4d2c9a5054d 0x12a452544a18942)) (q (w 0x161e2c388d48953 0x256a46ac39b06f9 0x204c1f4840105ce 0x16ec4ac8a668803) (w 0x4fc13a495b8fc2 0x28ce0da819e942b 0x292e26588d9087d 0x556127815504e9))) (q (q (w 0x22545c47d0b25 0x44cd4abf8466 0x2b1e071888e9337 0x2002569cb1f0e85) (w 0x295e52b8a6f94de 0x1f1627984f10f89 0xa4a58fc1dd0719 0x2dbe15a8b2f81c6)) (q (w 0x2dfe070811b0dd9 0x524521ca4303c5 0x2e0e0c5813c9703 0x1de43b5851915dd) (w 0x296c25d4aef8ee2 0x2e1e0a48a5c970b 0x74a567c071159d 0xe4c1154b8983e6)))) (q (q (q (w 0x2e2e15582a08457 0x2d525c6c0f91301 0x2d525c7c2a70592 0xba20c8cb8f0322) (w 0xa925aac2f30f9a 0x6645664b8f957e 0x65c11982a8959b 0x2e4e246845c9723)) (q (w 0x1ba5cac2cb171d 0x19342f68b6b074a 0x3406585dd0bae 0x1cc193804e874b) (w 0x133c399866d0a0e 0x1dac02985190d42 0xaac37c894b15de 0x2c343c2869f10b6))) (q (q (w 0x16643ba87910d82 0x1dc40f987630ef2 0xfd428e8960809f 0x1dd43b584cf0a0e) (w 0x85c11a81770336 0x1e9c15282a7048a 0x18f442d86a50556 0x5643c886c1161a)) (q (w 0x1d8c02785a30322 0x2e3a027c7710dfe 0x1bfc0278b0d0556 0x2bcc3bc404f8ee2) (w 0xa040a08ac28d43 0x1e243d78069017e 0xcc3b886ff03e6 0x1d3c39082ad055e)))))) (q (q (q (q (q (w 0x171430f87a90fc6 0x1e4431e87a7161a 0x27f24a5c6ff0ee2 0x2d6c3bd850b09ba) (w 0xd041a287330ed6 0x252c246845f064e 0x280432e885b0df2 0x1bfc0f987a90d82)) (q (w 0x1d8c35087210ee2 0x13c39087710dfe 0x13cc4168526868b 0x50434c813503a6) (w 0x1ebc5a780650c12 0x1a7c579809b01e2 0x187c3d487e30f22 0x2c3415682af0b8a))) (q (q (w 0x149e37f81f30e42 0xcfc3b58b5b161d 0x1dd43a188e10e66 0x11744b4832707ca) (w 0x149c3a7848d13a6 0x2bcc32e86f90ef2 0x1bfc0f987a91402 0x13c1a280090e42)) (q (w 0x2cb2027c7630ee2 0x7840a481911536 0x1b8439980710946 0x19ec0f581ff0ffe) (w 0xa9c15587910d7a 0x78602781950ee2 0xafc2d781fd0a41 0x11243bc83f10f0a)))) (q (q (q (w 0x4f4193823f1556 0x1e41018b33071a 0xe9c1d187330dc2 0x225446684a30726) (w 0x1e4435b867b08da 0x2da1a2c7a90ce6 0xf4c1e5874301a6 0xc9c3ba80b90892)) (q (w 0x2ccc1c68599027a 0xe4c39980790406 0x127c46684a30dc2 0x1be45ca877908d6) (w 0x241198771068a 0x1ea433987910cf6 0x167c08e87428173 0x78405c874f01a7))) (q (q (w 0xe9425d40b9809e 0x2d3c2278467082a 0x1e2407887af168a 0x7243a185d5064e) (w 0x1ea433987e30066 0x167c03d87210e9e 0x1f1208ec0b9009e 0x128c2a8846908ce)) (q (w 0xab408e87330732 0x1a7c33d86bd055e 0x1c843b887630f22 0x4f208ec74f0172) (w 0x17b40c68605047e 0xdcc0378b3303ca 0x1b8403880330392 0x2dac48c88e080df))))) (q (q (q (q (w 0x128c23387a90cba 0x1ccc48087910cf6 0x1e243d7800d00de 0x7ac0ff81f903fa) (w 0x1f8c027874f023a 0x1d8c05c87210f52 0x1ec540406f8ee2 0x240208ec06f009e)) (q (w 0x119422f832711c2 0x1bc08e87330946 0x1e443d4867b0cba 0x1be2037c7710ec6) (w 0x2cec3a1411d891a 0x1dd20f0c74f031b 0x4fc3cc83458b32 0xe3c3b5882b05d6))) (q (q (w 0xe4c370807914a6 0x1e4433d88cd0da2 0x23f420c43a38ec6 0x1b8403c838f05d6) (w 0x11941c983a7096a 0x13c25983a3170a 0x1ea4334874300de 0x13e0f087710172)) (q (w 0x12cc02784850e65 0x223a027c59f0ee2 0x3843a187a90fc6 0x1d0a027c04f0b3e) (w 0x2244406406f966a 0x78602689848173 0x552038c0711389 0xf4c5824155902e)))) (q (q (q (w 0xe965c880088747 0x2e1a20ac8bb05d1 0x6dc2c744858412 0x21ea0cec19d1072) (w 0x23141c482e306ca 0xb9c1d58414836f 0x8240a481e28757 0x12ce4db8b8e893f)) (q (w 0x20ba290c5b515d9 0x149e2ea838d07ba 0x642128c251139d 0x20bc1c445ed890a) (w 0x12c02185d48c0b 0x1a861c283468d33 0xe3a368c4cf1509 0x9dc50a477b876a))) (q (q (w 0x5dc16c81d90f0b 0x8cc5c782a90556 0x6745ad47c5800e 0x7c44d581d50ef2) (w 0xf32416c7210dfe 0x31448043cd87ae 0x1dea448c05f100a 0x107c399805905d6)) (q (w 0x1ea433484b1100a 0x1d3c2cf818c9177 0xd045178732831b 0x23f63a18a03064e) (w 0x23f248cc3b515bd 0x1ea432e80090b3e 0x20b247ec7630dfe 0x286a416c6ff00be))))))))) (q (q (q (q (q (q (q (q (w 0x1ccc48087a90fc6 0x23f441686e11232 0x1e442e2863d0c3e 0x135c37f8009009e) (w 0x2e2a0c6c599031a 0x7ac10286bd1526 0x23f60ca84850ffe 0x1b8447e8b410e65)) (q (w 0x6542f680710ef2 0xf4c4bb45ed8e9e 0x167c47ec7430baa 0x2403d87a90ce6) (w 0x252e39080f10eea 0x2b3c0bb86d10ed5 0x2394370820b00e2 0x1ea436087e310b6))) (q (q (w 0x1c84078894b0e66 0x243b1874f0bda 0x17b63ba804f031a 0x149c1c9879308b5) (w 0x116e1a0807b071a 0x1a2c2e9800f095d 0xbb40af89630d12 0x133c3a18ad316d6)) (q (w 0x1a143d486690fc6 0x1dd43b587630d86 0x2b3422d859f0e66 0xcc2a184d70bda) (w 0x1664027818d0012 0x2f409187c4831b 0xf4c23588bb00de 0x22443a187790dc2)))) (q (q (q (w 0x1c027859f172a 0x1e4431e8a65031a 0x1bfc3ba85c50c3e 0xe341d5834a80df) (w 0x1ccc0ce8a5f076a 0x2c4c370877900b2 0x1c844168b4711d2 0x1f8c31e861f00de)) (q (w 0x1d3c3d487910b8a 0x1bfc0c68007009e 0x1be2cc80d309ae 0x188c00082f112a5) (w 0x12ac2b682430452 0x25c433486730d4e 0x1dac26787a90d86 0xf4c12e8285074a))) (q (q (w 0x23a402c88fc8003 0x272407887e30ce6 0x1d8c3a180010e42 0x1bc0c6809b000e) (w 0x62cf874f0eea 0x10c433f8955083d 0xf4c3638b6b05da 0x1ccc48087a90cd2)) (q (w 0x26c3b187750002 0x62cc874f031a 0xc52037c16f0429 0xbfc26b40d3867e) (w 0xc19f8833130e 0x8561ff83e8831b 0x8a60a7807d1055 0x1fea121c0fb023d))))) (q (q (q (q (w 0x10f420a42f18b3e 0x117a1f4c3b10876 0x212a20ac341115a 0xdac495445b87ca) (w 0xce443e44af90fa 0xe222f6c8210a4f 0x1fe42f684590842 0x10863fd88210986)) (q (w 0x2c8a311c87d1041 0x494438805f03d6 0x1a4c34686010d3e 0x1dac43086e10cda) (w 0x35401187710ef2 0xe0c21680bd0156 0x11640708327070a 0x104c1d982f108ba))) (q (q (w 0xec41c983a90c46 0x3563fc88210842 0x354092c3dd020d 0x3563fc88210842) (w 0x108406a81250f35 0x4c206ac8210ff2 0x17c2f24125949e 0xbc61788ab903ea)) (q (w 0xbc437f81251055 0x1dc437080090046 0xe0c21680bd0156 0x117422c80e1070a) (w 0xf7446d859b0fe2 0x35425784c7020e 0x1fe421083b30762 0x3563fb87fb1042)))) (q (q (q (w 0x352092c33b10f9 0x41a06ac7fb0b2e 0xe22178c3a90b0e 0xea63fc84250bda) (w 0xafc04389070b85 0x1be43b588610262 0x22241c783270ef2 0x119417482f31326)) (q (w 0x120c23e847f0902 0x3541d484cb0826 0x1c82210c7f91042 0x170c15582b5054a) (w 0x1dc43b584cf0a32 0x1dd43bc86f90ec6 0xd04216801d13e6 0xe3c193845108aa))) (q (q (w 0x23b417482f30712 0xea444e859b0842 0x11fc24084650ff2 0x354410848308fa) (w 0x1f243fc43a98b2e 0x1fec1d480d51042 0xe2e228838a81ab 0x1fda1d4c4970261)) (q (w 0x6fc02b40d581aa 0x21b2048c091012e 0x202c3804097857e 0x14220dfc70d0dca) (w 0x25c3a244218a32 0x11fe375873d0e7e 0xaa2257c1951399 0xd841a445c39262)))))) (q (q (q (q (q (w 0xdae1b5850e8bcb 0x112a2f6c0d50f21 0x1ea2311c0d501e2 0x35448e468d81aa) (w 0x1e4606a88948d27 0xe6c03186550971 0x50c30d406381aa 0xda435a461b81aa)) (q (w 0x1ad606a88cc8cab 0x2c2a3c9c32b0cd9 0x14ac18e479b8416 0x1f16171898a8f53) (w 0xb7221ec43d0f95 0x172c3bc47f19662 0x1c44072897a8fef 0x1b3a3fcc0d50df2))) (q (q (w 0x2e0a3fdc6d90286 0x202e15382a50462 0x22410c2091591 0xaac511482b832a) (w 0x1fc2416c2d903d6 0x35436148618c7a 0x20b641682dc8d87 0x225a3cac0d50f29)) (q (w 0x354093487181aa 0x4ae06a812a824f 0x12da20cc0d50831 0x35409444b781aa) (w 0x4b606a812c8253 0x112a226c0d50899 0x354224444b81aa 0x12e606a84b88893)))) (q (q (q (w 0x107a20ec0d50839 0x35420d441f81aa 0x113e06a844e8837 0xdfa1bec0d506f9) (w 0x3541bd437f81aa 0xe0606a838086f7 0x23aa402c0d51009 0x3542f4489181aa)) (q (w 0x224e06a88928bd3 0x22fa44ac0d51151 0x3542e2489781aa 0x1b0606a86c08b8b) (w 0x24d2362c0d50d89 0x35445e48a981aa 0x22de06a88b6915b 0x12ea45dc0d51265))) (q (q (w 0x3544fa44bb81aa 0x22fe06a89b4917b 0x25c23ccc0d50f31 0x35455848cd81aa) (w 0x18c606a863091b7 0x218a474c0d51579 0x354579486381aa 0x1af606a86bc91d7)) (q (w 0x27f247ec0d5161d 0x3545a2490781aa 0x1f6e06a87da923b 0x1aea499c0d5169d) (w 0x35447146bb81aa 0x24d606a8b1891c7 0x2d824a5c0d51401 0x35459d495381aa))))) (q (q (q (q (w 0x258606a8b0c92ab 0x23524b1c0d515e1 0x35405c48d581aa 0x13e06a804e8173) (w 0x1f524b8c0d516e9 0x3543d547d581aa 0x606a80008f57 0x242a06acb4d0d19)) (q (w 0xec42ad88c306ca 0x25ee300812692ef 0x1bfa3eac0c50fa9 0x19a420e498583ca) (w 0x1f463e8841a930f 0x31c0a187dd0839 0x262e09f8b228fbb 0x107a4d5c7d3083d))) (q (q (w 0x31c3e849b585da 0x26de300812a8fa3 0x55e0f2801f02ad 0x27160f189e303c9) (w 0x129e19584a70e79 0x1cde3a483710e6d 0x4aa4e7c05f0da5 0x10e432649e380c2)) (q (w 0x1e0c0944437886e 0x132a21cc0e313f2 0xd7c2a7478386de 0xe7c33d869f0972) (w 0xe5423484b886bf 0xdfe3f5837e873f 0x4a2054c0a9023d 0x2fc2ee411f81c6)))) (q (q (q (w 0x27d607d8a9a8fd7 0xfce1f980a50c8d 0x25f20e9c15d03a5 0x27401d801302ba) (w 0x4ac09481d703aa 0x4e12286010c3e 0x51a27ac16709e9 0x4c16d414783a6)) (q (w 0x482009c64305ba 0x18042e240898112 0x1b020e9c12d0243 0x190c2e246b98d72) (w 0x27e60cb885492fb 0xc8c01749fd8dfe 0x28060f586bc805f 0x1af2501c17f1159))) (q (q (w 0xafc5624a158556 0x1a861b086a09437 0xa0a517c14f0f41 0x1ec0044283902e) (w 0x2bc4094a659656 0x10fc4634a9b81fa 0x2af654982a89563 0x14be288852f13fd)) (q (w 0x1eda4ffc3d310e1 0xf4c2274acf962e 0x94e12985ba95a7 0x113a56fc2090dfd) (w 0x2cfc294466f8cde 0x25d60ee897495db 0x1bfa1a3c363068d 0x18040944aef83ae))))))) (q (q (q (q (q (q (w 0x3841be865f15e3 0x63c09e4af3864e 0x1841bf89e2831f 0x24c02081c686ff) (w 0x82c5444041871a 0x17442e787569513 0x1ea44ba85108ba3 0xe3c0db852b159e)) (q (w 0x123c24987cb05e6 0xec41f488670902 0x22742cd87ed0f62 0xea43dd49758fee) (w 0x1fdc3d887ed10ce 0x1dd449387628753 0x15ec3ba47bb8ed6 0x2b3e1e583d3124f))) (q (q (w 0xb5c08680dd083d 0x19c432185f50cca 0xac407388bf0cea 0x1d3c24b84650df2) (w 0xc6455281eb05d6 0x1f2c2498481118a 0x1fb41d887f710ce 0xb5a06ec7430f62)) (q (w 0xa4c317863d1662 0x1dd415880e70b32 0xf4c56782170df2 0x1d3c24b874301ba) (w 0x2a940f582f509aa 0x124c24088c50632 0xec43fb88670f96 0x67a06ec7b10fda)))) (q (q (q (w 0x6d40f0834b163e 0x123c24987c701cf 0xc53c410d8fee 0x78a0dac19f11f2) (w 0x1f0c322415782ae 0xc6c09884c883c3 0xb5e1d487f70902 0x186439082cb0485)) (q (w 0x1fc09c80050176 0x7ac3fb86ff0422 0x2a422e40bb80b2 0x4f4166800901ea) (w 0x1dac05d820900fa 0x1e7c403848105ae 0xc5c444851705ca 0x14dc1b38341064e))) (q (q (w 0x1fdc18d83210aae 0x26c43f683a90f62 0xb9418b87b10c0a 0x1322054c3a90fee) (w 0x16ec3f683b10222 0xffc08d87e10812 0x2a41d4833905d2 0x7a437f40bb8fee)) (q (w 0x2ee05d87b08423 0x228c20a89d30011 0x1ec43f683b10902 0x1fba05dc7f70176) (w 0xea43a18059085e 0xe3444082eb12ea 0x106a121c7ed0762 0x90c3d842d78fa6))))) (q (q (q (q (w 0xcec4cb87b08487 0xc6e12183a90fee 0xec418d83ab1215 0x25d43fb87ed0f62) (w 0xcee12180bb0152 0x1fdc2dd859d0b85 0xf4c07887e886cf 0x15841b387430e42)) (q (w 0x10562ca87748757 0xec41c782eb0756 0x1c02680470096 0xc6c1a587b10e9e) (w 0x25d41738409080e 0xc9c05d83a9085e 0x2ee3f6833b0486 0x2a41d48975087d))) (q (q (w 0x21c17d40a98176 0xb9c29a855b087e 0x21944ca40bb85c6 0xbee043879e8487) (w 0xc6e1748b0b062e 0xc9c3198a890dfd 0x145c48c8459038e 0x231417587d48677)) (q (w 0x1d0c3908b7f0676 0xffc2dd82ab058a 0x4f418d82e50812 0x265c3b582430a6e) (w 0x2c6c01780bb10fa 0x10bc3fb860b0f62 0x2a4264812f0986 0xcec09c802e8177)))) (q (q (q (w 0x4bc39082d10202 0x1dac44385370152 0x38420485bb0556 0x260c484834b0236) (w 0x265c05d84c907d2 0x130c1ff82e505ce 0x102017c7b10fee 0x4f403b802b041e)) (q (w 0xbc42582c50012 0x265c2dd85370696 0x10241ff88871212 0x2a409782e505ce) (w 0x1ec43fb83e91306 0xae05d84c90986 0x10fc18b82fb100d 0x1fdc3d883e90056))) (q (q (w 0x2ec05484c90986 0xbe00d838e8057 0x1742015c02b0fd9 0x2ee05483b50766) (w 0x156c4968087071d 0x16c406e87208487 0x14ac24988c505e6 0x1f2c4d887bd0486)) (q (w 0xac3f684810152 0xe344d287f70176 0xc64552810d010e 0x90c29585b5118a) (w 0x2a43e589b10f7a 0x1fb424b84930902 0x1ec43fb80bb0056 0x60c0be8aec8057)))))) (q (q (q (q (q (w 0x2a6382841c810f 0x254205dc02b0e65 0x130425e87f7110e 0x88c3e840dd8fda) (w 0xb143908b310e22 0xbac276814d027a 0x16743fb83d30fbe 0x158426c85bb104a)) (q (w 0x12f41c9842f0fee 0x152086c4db0fda 0x8e405882d1000e 0x14dc086841480ab) (w 0x1d3c19584090aa6 0x13044a883ff065a 0x1dac05d802b097a 0xedc06e87f70a56))) (q (q (w 0x1c144db40b18fda 0x79402c837d0cbe 0x9442cc80550532 0xf0c1c9857b0b76) (w 0x102443e85550a6e 0xcb43a7832b0816 0x12f4260895107fe 0xedc3b580bb0056)) (q (w 0x14ac05884d50fda 0x1d0a02ac7f701ba 0x1d8c02a87751236 0xffc196874f0162) (w 0x2ec3b5895110fa 0x1fdc06e85170a56 0xedc25e842f0056 0xdf202ac7ed0982)))) (q (q (q (w 0x1b8450781f10f7e 0x246c3b184ed027e 0xf0c01585170aa6 0x1f7c17580550dfe) (w 0xcac1c9874307a6 0x1fdc4cb876b0176 0x24ac21787ed076e 0x265c26c832d0e9e)) (q (w 0x12f401587f70876 0x1563f68775076e 0x152058c5930fd9 0x275a02ac0b107fe) (w 0x2a2058c57b1086 0xbb434186590cca 0x10bc2ca85990ec6 0x1dac196874f0176))) (q (q (w 0x21f44cb83ff0e86 0xedc260805512a2 0xac3fb8393097a 0x31c38840558fda) (w 0x1c4459882668153 0x2a420e866b0c5a 0x16542cc876305da 0x102421780b1042e)) (q (w 0xb9c4cb80bb07fe 0x1fb421d87430fee 0x13b40028302818f 0x13ec2ae816906ce) (w 0x142409e876302ee 0x145c29b82c51236 0x3c4390892b0b76 0x1a443f3844f01c2))))) (q (q (q (q (w 0xb9421786670cc6 0x2ec19580550812 0x1dd41e984d90ed6 0x1d3c21d8743018e) (w 0xb9c1ff8997065a 0x1fb43fb802b080e 0x26a42ce80a881bb 0x2ec06e89570ec6)) (q (w 0x1dd4217843b0e86 0x265c196874f018e 0x1fdc015840707fe 0x257205dc2e70fda) (w 0x119422440c78902 0x198c28b87e71256 0xcac4ab891b07a6 0x1d8c3a180c70e9e))) (q (q (w 0x1fb421787f710fa 0x3763b5802b0e66 0x1c42086c49312b1 0x26a4335862d04d2) (w 0x167409f8b310152 0x1d0c06384ed0e9e 0x21f426c8321062e 0x4344cb80dd05d2)) (q (w 0x2ec217802b0fee 0x10fa063c7ed0eea 0xc8406380bb0b2e 0x1f7206ec0550aae) (w 0x16543b1414d85da 0xac399842f029a 0x31c43e87430e22 0x1b4399414d8fda)))) (q (q (q (w 0x7ac40341698056 0x5a405d82e9029a 0x5342cc80c6829b 0x1bfc3fb80dd0a6a) (w 0x16ec1668130829b 0x201c104813d0b12 0xba4190814d1482 0x2ec06e85370a6a)) (q (w 0x15426480c70fee 0x165406340bb8fda 0x19ac4a38ace81bb 0x2cc4054841d135a) (w 0x1d0c3a785990e22 0x2a42d885568153 0x37426a876305da 0x1d3c3b587430656))) (q (q (w 0x120421e89450642 0x1ccc05d84650f96 0xac3fb8055018e 0x1563d887ed085e) (w 0x2a624b812f098d 0x2bf205dc22304d5 0x14ac19640c78f7a 0xcac3a740dd8a6a)) (q (w 0x13b442d832d0f76 0x17e420185170aa6 0x278c2dd85bd05d6 0x4c437082cb06fe) (w 0x130c52483930786 0x43402a80c70056 0x1dac3fb87b10fda 0x2ba43fc414d89b2)))))))) (q (q (q (q (q (q (q (w 0x120424b874f0df2 0x1fdc3b5814d08ca 0x2aa43908269027e 0x30c59887ed0eea) (w 0x12fc4af414d8e22 0x291a0b4c4810f96 0x5a426185bd0786 0x2aa4390814d0a56)) (q (w 0x1fb4063802b0eea 0x2cc406187f700aa 0x5362cb87b10e22 0x130c3fc84810e9d) (w 0x278c37083c30152 0x1fdc02a87b10fda 0x18ac3f187110186 0x46a0a6c59f029a))) (q (q (w 0x44211cc45915e6 0x8e420185bb0786 0x12fc2c98393077a 0x1fdc02a87ed018e) (w 0x16743b141118f62 0x263c43f8711099e 0x195c300885b0d4a 0x117c193837d0cbe)) (q (w 0x21043ba876b0222 0x1d0c11c840307be 0x12fc1de8393029a 0x164c3fb8055018e) (w 0x4aa088c7ed0f62 0x2a343ba4239818a 0x245c46b857d099a 0xcac3b5852b1082)))) (q (q (q (w 0x17f4352865b06fa 0x4443a782390bf2 0xe4c1db84bf0b26 0x1ec43f680c70056) (w 0x5343a187f700aa 0x133448f87628223 0x1edc48b84d309de 0x123c015852b02d2)) (q (w 0x8e42fd86850926 0x1d0c08884c30902 0x1ec43f680c7029a 0x1be2063c7f700aa) (w 0x1f9c063876b114a 0x125c3a782390bf2 0x44426184650902 0x1d0c3fb80550fda))) (q (q (w 0xfc51140c7829a 0x19240498721038e 0xc942da876b0e9e 0x119424087cb018a) (w 0x130c2ae855b15f6 0x1b841e180a90416 0x16403680610dfe 0x1fb40a68743018e)) (q (w 0xfe3d880550fee 0x1eba02ac53712e5 0xdf2063c0f10cde 0xfc39941118726) (w 0x17b44a6402b8056 0x53602f8128807f 0x1d7c38e87db0e01 0x8e61e9844a82d3))))) (q (q (q (q (w 0x107a121c02b1009 0xf8420842fb87a6 0x2da181c2570012 0x90a18dc451063e) (w 0x25f416c432180b2 0x28f21b3c02b0677 0xd84469437f8a56 0xaac19d43618a1e)) (q (w 0xeae334841e8753 0x14e21dbc6b90b55 0xac34643e98592 0x102606888b6880f) (w 0xdf2205c1f3007d 0x15ac3604411894e 0x4b41bc841e8877 0xac35e412d889e))) (q (q (w 0x10f632d86c486f3 0x4a2225c3b50ab5 0x20543624451939e 0x12f623584b6894f) (w 0x84e09c813b0425 0xeda25fc6910d89 0xfa1dbc5190b8e 0x73c13444c184fa)) (q (w 0x7140e08a8684d3 0x134e05a823a898f 0x102a26cc3a70971 0x65c416440b8b9e) (w 0x54e0a98b2a89db 0x11fa27dc05915e1 0x11fe375874508f2 0x28aa29cc1971071)))) (q (q (q (w 0x13e63e5848f09f2 0x129a12fc25f15e9 0x48409444a78656 0x170e01585c48ad7) (w 0x174616382c30279 0x17d61e9832b089d 0x6da2d7c6b90b5d 0x242a212c59b084a)) (q (w 0x4a22fcc8c306c6 0xe432345fb80b2 0x22fc46580a107e2 0x4a400686731266) (w 0x38c45b868d0fc6 0x17f635a87910622 0x2072305c3510665 0xa5401b800d02fa))) (q (q (w 0x1a343f188b70252 0x193230cc6c10f82 0x219a319c4310866 0x11e435a464990fa) (w 0x7fc35e46578b92 0x197e15883788cb3 0x198e17689870d19 0xaa22d7c2b30b5d)) (q (w 0x7ac01f466784e2 0x19c650885908cd7 0x142a341c02b0d81 0x24fc21a44bf897e) (w 0xa94110845c886b 0x2282110c5710ade 0x17122b7c1c50b6a 0xac36245719182)))))) (q (q (q (q (q (w 0x1bae28586910d73 0x218a3a2c2050dfd 0x14dc400475f8056 0x88c456479f826e) (w 0x171e2e3868c8f63 0xf9c11081af0161 0x189c4b340b181fa 0xfc41ed46279552)) (q (w 0x4a23dbc41d083e 0x9e413d82af15ee 0xfc35e8601019a 0x1eee01585c5100a) (w 0x2b9c14982ad0bb1 0x2b8459447bd8246 0x8643de88b7112e 0x86601585c50bce))) (q (q (w 0x1ef61a181990a29 0x1efe033806b0431 0xb743dd82af04f6 0xac2f6863d05b6) (w 0x1f8430188408f77 0x2523e3c3af105e 0xcfc57f40958266 0xf161e483c48fa3)) (q (w 0x2da21e4c33f0efd 0x11c35047d38596 0x22604680888d43 0x234a046c06d0701) (w 0x14ac57d83bb0896 0x3444d5898e8777 0xdbe3be836e8fab 0x78c3bec2050279)))) (q (q (q (w 0x1d4a3eec22d093e 0x29a420d47df8ffa 0x1fa636186650f22 0x67a17dc2ed05f5) (w 0xfa23f6c0930372 0x6543ee43e98926 0x1fbe4c384068927 0xb6a3fbc6fd0d79)) (q (w 0x24f43ab47738ee6 0x65c288468f8d1e 0x48609087ae8ff3 0x152a189c31309e9) (w 0x232227ac30b061e 0x203a2a5c107134e 0x1a7445147af804e 0x201600186988ffb))) (q (q (w 0x1a6602487f30d31 0x1b8240acb810279 0x27642dd482580be 0x1e41c7482d8b3e) (w 0x1886244862090c7 0x25b243fc29d154d 0x2c5c51548818276 0xba44038a48910f)) (q (w 0x285c440853c912f 0xbf419c8390914b 0xf7408d48bf80fa 0x1dc42f48c185ca) (w 0x23e616589409193 0x25622c3c2e70b0d 0x172c4b344898912 0x242e2e78ac49213))))) (q (q (q (q (w 0x12f226cc5cd09b1 0x173c50d44bd8b92 0xd7e2e6835e8b93 0x1fe22e7c0071535) (w 0x165c05844c7898e 0x189e2e586268163 0x14ea34cc0430d31 0x14d42de453b914a)) (q (w 0x96612c8302914b 0x1dca181c2e50789 0xac16d43c58056 0x4ac2fb863d05b7) (w 0x16be2e585ae8ee7 0x1a62058c2370161 0x17344b845cb8006 0xc0e17383028b9b))) (q (q (w 0x14fa297c1970a5d 0x8842bd41c5838a 0x15ee03e8ac88443 0x130a34cc0d11369) (w 0x28a178c86705e2 0x234415b8035001e 0xb644c786451582 0x246e32186010c5a)) (q (w 0x247e3bf89a30719 0x1bfa208c4110e6d 0x10f420847378292 0x24f63f184068823) (w 0x4f249fc83713f1 0x24fc4ed494184a2 0x15062a088d2927f 0xd842ad81710aad)))) (q (q (q (w 0x4a20b8ca0d0a5a 0x202296c8db16f6 0x1ad2469c005000e 0x90405148db8736) (w 0x90623685fc8147 0x1dc20b8c171122d 0xafc39145fd8b9a 0x1df2373c7f50dce)) (q (w 0xbb420c47238412 0x1df653281e88833 0x1fd622f8a0508c5 0x2e3219ac3510669) (w 0x18a414b49458682 0x18a61e98223089e 0x12dc3c7839708e1 0xec0d28612896f))) (q (q (w 0x43a149c2930522 0x2294174410f8622 0x71c2de46138936 0xee41e183028f1f) (w 0x1254530887d0766 0x22cc06f841e8607 0x1845ae40df87a6 0x13c4536876a892b)) (q (w 0x15462a8854f09e6 0xcac22487e70d05 0x229601589fe8893 0xdf2466c02b1199) (w 0x1bb45bd49478656 0x253615886e88ddb 0x1c1a4a8c17f0d75 0x8242ac495796ae))))))) (q (q (q (q (q (q (w 0x256648587708ab3 0x178c094854f0db9 0x1bf434686c50fc6 0xcb41d98aa70dfe) (w 0x145c45883e90056 0xa9c07085370382 0x16f40dd82a30c76 0x212426183930592)) (q (w 0x1d821f4c13b0b6e 0x1dbc3a687670746 0x7cc2a7463b8e7e 0x1b1435385e30c76) (w 0x28942ce86ff0d86 0x85c0e085170056 0x14dc45881bb0546 0x130c1c982c90b7a))) (q (q (w 0xfa409d85b71092 0x201408143e98b3e 0x279c153859f0b6f 0x12042ce81bb0592) (w 0x4ec51383e9092e 0x4ec513463b8592 0x279c08146dd8592 0x4643794103854e)) (q (w 0x1a0c3f384a900da 0x1d3c015868d0fc6 0x38423288510dfe 0x6ec08182a70086) (w 0x125c24084530dba 0x1c92081c2c907d2 0x1c9c39889ff0b3e 0x6ec15380e10206)))) (q (q (q (w 0x1194164802b0dba 0x166431d83e90902 0x46612a82528207 0x6ee39985fd0eb5) (w 0x12e4473843308ed 0xfec0bc85d884a7 0x14120bcc27904f6 0x138212ac35106b6)) (q (w 0x2be20b3c16702ba 0x28c4386435b8932 0x114e0bf87a287d3 0x145224cc489132d) (w 0x1a2c27b45fd913a 0x18ee32e838089ef 0x6ba36ec6150311 0x249448b47318f66))) (q (q (w 0xbbc32347e78a56 0xf641e78a850076 0x12a41c082550616 0xcac4a386b3099e) (w 0x19cc36286910cb6 0x29d40f342ef8d1a 0xecc09788d8879f 0x1ace27787808c8f)) (q (w 0x1e061e980f1089d 0xfa428c07d145d 0x79c0f5802b04ee 0x1d8c47e876a913b) (w 0xa7c01282749163 0x1f42cc87f50722 0x1d9246cc14f1656 0x142447e89178a32))))) (q (q (q (q (w 0x5dc01588b0924b 0x53c428859d1656 0x227446c83270eea 0x22762cc807d029e) (w 0xd540d989eb0665 0x51c15d86f08367 0x5740d98507099e 0x187c0ea89070072)) (q (w 0x91436286910b8a 0x1b641ab808482bb 0x59c0b2860b0666 0xf5c2ee881f0ca6) (w 0x60415182170ada 0x1a1c0ae81770a06 0x91436086a50d8a 0x21635e82ab007e))) (q (q (w 0x1b7c0aec05f0025 0x2162e2808502cb 0x207c15183d71339 0x133c47e816702ee) (w 0x1b0435286c50d0e 0x5940a686d906af 0xfc12284510b8a 0x114404286bd0556)) (q (w 0x21622080e101f6 0x273c0a3835702c9 0x5dc0cf81d50346 0x1af412282ab054e) (w 0x187c37f825d007e 0x1fd4193802b0b8a 0x2c015825d010a 0x167420387e30be2)))) (q (q (q (w 0xdcc2cc889d0dfe 0x4a403288ee810b 0xe4c3658253116e 0x8407080fb0dae) (w 0x1b4c00587f51146 0x145c46e84e0828f 0xc9c47e85050396 0x1b7c36c84cf028e)) (q (w 0x2140f5886b03e2 0x1a1c203867d0fc6 0x1bfc2ce86c50d22 0x2162cc802b113a) (w 0x1b6c0cfc1f102b9 0x1bfc01585c5010a 0x5045654085913a 0xaec30a86d9056e))) (q (q (w 0x176c17f87f710d6 0x19441981470d96 0x4a4065805900be 0x1f8c33e861f08a2) (w 0xac20385c5116e 0x140437f800b050a 0xcfc3fa80fb01c2 0x2162cc889d010a)) (q (w 0xa743f086030b75 0x143c28a864f123e 0xf243fa84d7076a 0x166419f859d14a6) (w 0x12ec3ad414780ee 0xac1d9839314b6 0x1d543ef89ee8577 0x85422e42ff8eae)))))) (q (q (q (q (q (w 0xba10ac483098a 0x151426f402f80ee 0xf5e26785510a0a 0xf5a262c88f0e75) (w 0x17b434f892502f6 0xf5e36286910d0e 0x1d02281c88f0e79 0x131428183d7111e)) (q (w 0x384261843f07de 0x1a343f182a7134a 0xf5e0f983270056 0xf5a1f7ca330fd9) (w 0x16642ce80210f5a 0xf5e4b082ab048a 0x23f406281cd0255 0x1dbc3b0873f0ece))) (q (q (w 0x8419383d7078a 0x2d4c34687e300ee 0x16642ce85c50c86 0x1bfc1f789a70056) (w 0x9d21ebc077005e 0x131601f82771526 0x80c53d820703d6 0xac1eb814f03ce)) (q (w 0x23243fe43d780ee 0x3ec09782148a07 0x51c2ce850307ae 0x85604282bb0b32) (w 0x1bfc1f788b512c1 0x80c103813c87af 0x8b43b883d703ce 0x81c141420380ee)))) (q (q (q (w 0x80c40c827503ce 0xe3c013801b004a 0x232434e428380ee 0x167407d87f50506) (w 0x21415d8599028e 0x227c09980908507 0xbe017859d00ee 0x2463b282bf0de1)) (q (w 0xbfc23f83570ed5 0x1b1434885ed0d6e 0x1ddc23c8096857f 0xbfe3b486f70eb2) (w 0xbfc12282bf0121 0x1adc37f877112c2 0xa7c14d85ed1656 0x85414186a30406))) (q (q (w 0x16640a3800b0056 0x6c17b83390d7e 0x21403b82bb0042 0x9c13a8003000a) (w 0x102048c02504ee 0xf5c14d8a271542 0x2ce402042038a86 0x80c3b8429b90f6)) (q (w 0xa6455042038392 0x80c37f8b2b03ce 0x8b404884350536 0x9c00d802504ea) (w 0x1afc0a3859905ee 0x21403b82bb04ee 0xc9c1c78003000a 0x21403b82bb0042))))) (q (q (q (q (w 0x1bfa010c003000a 0xa0c017402795b2 0x1400182bb042a 0x4a415b8b14805f) (w 0x25ec39f86f50196 0xa9c37f80e10f4e 0x25402b81b91656 0xfc19d81eb0556)) (q (w 0xc15d802100ee 0x1a343f1802f0c42 0x166401585c50c86 0x270450b87d28123) (w 0x188400281470122 0x252048c599005e 0x21ec21a81c70cd6 0x1dc01580911192))) (q (q (w 0xc2ce82bb0042 0xea44164091805e 0x130c495853d1192 0xac04884810206) (w 0x140a382bb0042 0x2462cc802f0c42 0xaac04989a50f1d 0x190c16e82d903d6)) (q (w 0x21d41f789c10b8a 0xbc048814f0032 0x1dc0a380210576 0x21400180050056) (w 0x1b82010c0050006 0xac2e2802b033e 0xfa042c6ff005f 0x24613b802b10d6)))) (q (q (q (w 0x2cac0f3818b00dd 0x24437f807d029e 0x19a406f874e80df 0x1dd43a1802b0d1a) (w 0x203c0f582eb007e 0x1f40a7885103ce 0x842cc80030056 0x1bfc0cf86d28123)) (q (w 0x24e01580910b8a 0x57436c83a30db5 0x51c0cf86d4828f 0x1bf437f80930056) (w 0x24436086a50b8a 0x594010859d0056 0x2442e286fd0dfe 0x203a049c5990056))) (q (q (w 0x51e001801d004a 0x51c13a801f0f5d 0x840018093042e 0xac50a406f80de) (w 0x2b4a0a3c6fd0127 0x1454153832701c2 0x5dc41281d482bb 0x5920dcc5c50c3e)) (q (w 0x384228874f02ba 0x1bf437f81b9054e 0x1a3433987e30b8a 0x24403781470056) (w 0x842cc859d09ae 0x1a3425d8a8280df 0x62c01584c48123 0x79c10481eb1656)))))))))) (q (q (q (q (q (w 0xc4078025029e 0x214428807d0042 0x1be15d802580de 0xac3a189550e9d) (w 0x1d3a0a3c75b0042 0x5763a18775152e 0x2b0c4cd84dd0ad9 0xa0406f803501d6)) (q (w 0x1e9c4478013048a 0x1dc41e981f312c2 0x1d8c3a187750e9e 0x1f8c142800b04ba) (w 0x187c32184070cd2 0xac36086a50b8a 0x37e2cc86ff0042 0x64c286820f1579))) (q (q (w 0x4bc1a58b510082 0x21ec525801b06ca 0xc451885f071e 0x6e01280770042) (w 0x1d0c3a789550eb5 0xac03780df0036 0x16742cc84d70042 0x39c2fc88f48037)) (q (w 0xc52f81470766 0x2a742ce81e71656 0x9403b801b029e 0x67c2e2401b8042) (w 0x9645c888e8043 0x8f2020c01d1051 0x8a2037c2750b32 0x1ec25740778006)))) (q (q (q (w 0x15242d740df8006 0x271a073c6930d6a 0x21e20a3c1af13e2 0x1643ea41658272) (w 0x131c53e419f85d6 0x71e02c883c8373 0x2b82101c59b0e09 0x176095812700ba)) (q (w 0x1bfa10ac12f0605 0x26ec57b422983c6 0x6e60cb81b8847b 0x17b2141c7d1081d) (w 0xac01f429b8056 0xafe3c184c88577 0x3ac45b80a1089d 0x1e8217bc68d0ce6))) (q (q (w 0x22da011c023003a 0xc0e05e82ff8056 0xd2e5b787c3023d 0x4a21abc3990cad) (w 0x1af430081eb038e 0x148442041c78b8a 0xdfe3d4837e86cb 0xea618e8a3d0ab5)) (q (w 0x4b21ebc13f1485 0x203a096c3d50196 0x10da026c391009a 0x92419d43d58fd6) (w 0xfbe4c688f3076e 0x103e0f384e7071d 0x15721bfc37f15f5 0xbd40e1440f881e))))) (q (q (q (w 0xbd601584c08387 0x184410f83d10ad9 0x24a434a86970ba6 0x6c40b185470a52) (w 0x241c18780390022 0x171430f8a6b03b2 0x1b0435286c50d0e 0x87e26784bf06aa)) (q (w 0x287a1e8c5970ee9 0x7fc3494435887a 0xcee598833a887b 0x133c3c944518056) (w 0x119c23485fe88ff 0x1ec447f843a88cf 0x18439944698446 0xf4c3a744af8dc2))) (q (q (w 0x120422e44c1883e 0x131e1d8838c898b 0x6da26ec4cf0ee9 0xc6627f8319075e) (w 0x263a1d7c561144d 0x10b2273c0c50fb2 0x38c37c44ff817a 0x109621288c68a07)) (q (w 0x1dac2cb84dd097d 0xc9c3b18177032e 0xac17e807d0722 0xac2f68860897f) (w 0x2454294c1eb09bb 0x42225fc005097e 0x1f400280031066 0x10985fa))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69521278232500718107885665),(9,1950129010617212942),(13,963884132261617799),(16,8590319633),(17,1058448728514551943),(18,10552672637127211581527),(19,824255498362609710),(21,129),(23,1179695),(31,8590393392),(32,114363102060679),(38,8634058125027579355278),(39,8855473083909187567713),(42,1139543211641249949),(46,1752057489169498129),(49,38689205310393034637434897),(55,56221839838157080735432850),(56,1085463728873414795),(59,8634008573885799587975),(66,1425552),(67,2515296122368783587787465577086982),(68,66498631664601462463430801),(70,1504245711217672239),(71,53198934889708114599313542),(72,599230686903766729117231874070),(73,1548336),(74,67707520536673203013140620),(75,14020088508102268911645),(81,34456525938062699905761286),(84,1139534415279661201),(86,103366643605651),(88,1094495118525063315),(89,133055739748507),(92,70372502659089),(93,11437499272096353927190),(99,409872651033993230),(105,1058466322848104590),(106,70374851321870),(108,14362787991),(109,13577312604388663763017),(110,76473450488742895968469198),(111,8486434621845811880075),(115,4722929494951983808571),(128,102265051635847),(129,1139534413333717165),(130,119859250954395),(131,123709286916303),(132,71032324934658548313579655),(134,1139543762806776013),(135,5760432135305891039584357900853274),(136,1504317179809054734),(139,56826155070416369027793036),(140,139102986379445),(141,1139531116342476954),(142,139103053766684),(143,157234122432526),(144,70374851567630),(146,8670983143871089336523),(147,19193348118),(148,19193348110),(149,19193315342),(150,856757880895007686586643202067),(154,222104838832168),(160,31131758528153741401669642),(163,76170997447705630625464474),(166,157233317101585),(169,1040445325121503367),(170,467997858884264306003884032134),(171,8486322025807343861928),(174,1540364128099156056),(175,108816532138533191454097478),(178,131953543487632),(179,1612345298024603689),(180,6125867125761287662362824324538382),(184,76473450479738995181469876),(185,76171219020309195453202601),(188,117276946601783268303298598),(194,17531121683048928624328710),(198,599234011486632664189098901639),(199,8892389088408227872910),(200,9334894775043940892811),(201,1085496717980688557),(206,76473487400253688703828142),(207,896294946767257655),(215,1058448728716075162),(217,269898132273184108093777444874),(218,70730646913613844503167147),(219,72846414743955678869184710),(220,9298240006267967332527),(221,131956429406296),(223,6369256027706776000641441565368346),(225,1085494517682487497),(226,1135037413930401981),(227,8670811983989665398810),(233,70370489188366),(240,173178920296474),(256,33851841631294956146851856),(257,15503638551),(264,93469629595694),(265,131953543487662),(266,123709487816849),(268,17833685179344263221166086),(271,21270163236108662985882585866734747686),(272,73450582456313818746601626),(276,96768433111086),(277,932356183070220359),(284,12765664863547799822362),(286,96718788201389773576953862),(288,576514084724760605),(289,180238),(291,224854087524358),(294,102816753819818),(296,139102986346675),(297,123323420685034151800864797),(298,1630361895557537869),(300,544759813944144032382082695302),(303,7302553856236453104770742550421544),(308,93693817303194937204064271),(321,8670987648569691291822),(325,91276150149420264703877134),(326,7505387856700126030729720984199195),(329,6368939076971017257972522568499240),(333,413),(349,458800),(351,1085491219214500000),(352,37478951172067865624117276),(363,1292581477406097430),(365,21475328048),(368,222656742391880),(375,316947410622438424082054242318),(376,76473524262211140770791631),(378,450608),(379,70374851690515),(381,103367400792108542871592982),(383,213014),(385,1237018),(386,1035945026109628550),(393,3874275667175044186156),(394,986402131404865678),(396,72846414757473075492151464),(397,579422739617679909790434885779),(398,132506990485680),(399,128657693171867),(400,1171478),(404,27506161805062804009533446),(406,8634067138824709456076),(410,32039633637626512138633226),(413,12214861884),(414,1139539913509396685),(418,1499250),(419,995415378242396298),(421,562982392370012174),(425,1630361895557636173),(427,563012082338488349),(429,1139544310683238557),(430,1711543788650594357),(431,1855545175393804336),(432,8707921672962785812686),(434,76473561187229983072297136),(435,491576),(437,1058470171273437386),(438,435806883542358030672054009992),(439,132505983983792),(440,12322888959833724805134),(444,491568),(445,1504246261309063238),(446,1504246261309063182),(447,1139543212648005808),(448,1504245711217672206),(453,66801232157986431163744398),(463,12987084341976249262157),(465,111829881547431942942285874),(466,71031291808897980798419078),(468,1139543212715114672),(469,1932092074401251350),(470,1914056233065988110),(471,1139540460714754163),(475,563013732679901244),(476,123709286916241),(477,76473450479738995181224081),(479,96768768532615),(482,11807051246232075632688),(484,1058466322848489614),(486,34759827421229969580310534),(487,8892393593657189851278),(488,1761394),(490,3579069212449474428934),(491,8633913992795529773095),(500,8634112154473641828406),(501,175930249535536),(503,123617387985090785768251432),(505,28110587807869520008265734),(506,112443752373284640605503538),(508,7707632599820830025495640416026696),(509,213308745850927),(512,599233709255209296722970951818),(515,428),(516,70374583099418),(517,7583760431),(519,72845455409661261185933454),(520,579425459663930066662071066638),(522,1892466),(524,12618036865563303231567),(525,1540279456911474710),(526,1540279456911376406),(527,1540278906820018198),(528,13356005721448724906026),(530,4888647568789136306613495990444237),(538,4722848418062922276934),(539,224306882355276),(540,576493191117905934),(541,576524531696025650),(542,68727060520977),(548,481935743771099215),(549,1085497266461343889),(550,1558296054712582170),(551,1558295504352788506),(552,1491004),(553,91277847448039477437923375),(555,1058466873409667279),(557,990912328974688403),(560,986403777450582091),(563,1747449987975569480),(564,544759810697080185555228483626),(567,1558314196654506013),(568,1837537373954220104),(571,1837521980522823709),(575,896306371617738378730550288463),(578,1085468127255666827),(580,1139543762806726861),(581,121510733349021),(584,1013428674152865937),(585,72844680538322124993249419),(586,5756032712778524876815),(588,9335142504913780302041),(589,139103053611165),(591,1085468127255675049),(592,871585957584304634250622935127),(593,1585329197751697487),(594,1288082823701569558),(595,4722852930459380867114),(596,12765628834750780792858),(597,1558304301049856011),(598,157236001890351),(599,13825605647),(600,70374046162966),(601,6936818045462168944774),(603,123323420685049545634807887),(604,1585337444088905808),(605,70375254458448),(606,1585335794821455960),(607,569517405471873532485113700487),(608,12618554794363857715222),(610,1139534415481421978),(611,1085491219147604110),(616,7504798597241389314228625806295080),(617,1089987120515678387),(620,1585329197751697425),(622,1490992),(625,108202698242195238399959087),(627,391843407506751502),(630,11806974655902627397688),(634,13577380161132188737607),(635,1837530227665338408),(636,9335137995815923720368),(637,29059309594),(639,972895731106496535),(641,10469466139),(649,1062978719373934731),(656,9335137990317962666160),(657,9335151511563212128460),(658,33853944816841031007174696),(659,8302021240799134081227),(660,1491121),(662,1288149352678916110),(663,76170997623352613364146330),(665,1139539913509036205),(668,9335137998015013806255),(669,73148867591322213893497014),(672,623994324019996184319509495980),(677,581901340000755290431814746247),(684,9335137998015349252265),(687,8892393620597372199057),(693,8590147598),(695,130307833176253),(696,576490992228941846),(701,932341891634372743),(705,1094495119531794579),(707,9335147007963584798933),(711,1139543762806472877),(712,76473487395749536770457772),(713,132506252378321),(724,9298244509318241714379),(727,68726725247035),(729,123709421101216),(731,69521278372141445091123346),(737,432),(739,28723617905),(740,1441220607818981405),(741,7896138809287613046923),(742,62128917250127),(743,8634062628076712550547),(744,103916399558813),(745,213856219643910),(746,8486466158039661658246),(747,218254266155014),(748,213308745809960),(749,222652312666118),(750,224851335921670),(751,224853617901608),(752,3449143),(753,3481969),(754,1053957225595887754),(755,3547451),(756,316950432973831408656149200956),(758,3383424),(759,3481873),(761,3514653),(762,104576326629737570555781146),(763,3383583),(765,19194306586),(766,129207046324394),(768,3547423),(770,1085484072322023622),(771,220455571390504),(772,222654258888719),(774,990912328437547147),(775,164380478373928),(777,9335137985368885264541),(779,4722636725238720970766),(780,316944991036607071517747134482),(781,4722830383870988599310),(782,500184299868763656465291255862),(783,3547439),(785,1558296054712647739),(787,4612203964823887077398),(788,284753715308100463677694885914),(790,3547447),(791,3383611),(792,576493741612089370),(793,1837521980254511180),(795,13208332681418425950255),(796,932341341543014539),(797,1932087675817869326),(801,3547457),(802,157236001693722),(803,1013427028039540881),(804,8892344074404871397580),(805,68725987041360),(806,224306009833544),(810,132505983885488),(812,70376327970833),(813,3481935),(814,3514703),(815,3959816221),(817,4722830402015615115286),(818,3449175),(819,842273747042099354),(820,3514711),(822,13356005721448725102666),(823,1292583126337929242),(824,76473487395749536770498732),(825,3514715),(828,68725987041368),(830,3514721),(831,38688983926947801589170246),(833,416),(834,3449191),(835,3481959),(838,3506304),(839,1080987069696835665),(840,3481963),(841,8389091376),(844,12618036865013211848759),(846,76171219020333936612565192),(848,119860794843279),(850,3416435),(851,3449203),(855,1441222253462618141),(856,1040449725315760270),(857,1612416773058781282),(858,70375254491216),(860,424),(861,576493741612023834),(862,8590426160),(865,3440768),(866,3473536),(867,38689869442725882091987023),(868,8633923006042299809964),(870,95667176218673),(872,109412029908202684592807978),(878,14905446625006609326090),(883,138550948626493),(885,58830449360938),(886,119859250954267),(893,1135030266030686301),(898,14362787863),(907,117660226895895),(911,856725236208822016331158773818),(913,132503232192687),(920,73450914353572713774268550),(923,100616656707630),(930,132503030833198),(943,481918149437308975),(953,32988570238990),(957,1085481322938507406),(958,932341341542989970),(959,113813011112078),(960,12765664862997775466555),(962,824256598410469415),(963,157236270161942),(964,1288149352678432790),(965,102816283074587),(966,1008908577555570715),(968,70375254491224),(970,1080977168857309276),(971,8855473062466563088465),(972,4722884455657577693222),(973,1085494517279613073),(974,1013430323420307610),(975,1139543212312363181),(976,1058448728514674830),(977,11142297321521979711530),(978,1094478076094898346),(979,175929444204591),(980,1139543212648112304),(981,70374851567638),(983,70730204160208885702017159),(984,4722884429266077171738),(985,1094477525801844870),(986,4612122900030594367530),(987,846853145309220564801958363154),(988,1139543212648317130),(989,43434669170736),(990,1058470171138973835),(991,2914851306263646896143),(992,3416379),(993,2580767),(994,1008927827197239452),(995,9335137998014544224463),(996,1013431426891784399),(997,139103322218696),(998,1139531116141191322),(999,3481903),(1000,1058470171944542347),(1003,2547999),(1005,4722830383871055749134),(1006,72844680538322124993282214),(1007,8634112177563386011744),(1008,139103053766856),(1009,3514655),(1010,1094504467595583658),(1011,76473450479738995382894798),(1012,66194370797589734380724246),(1015,48384350666774),(1016,175934075306032),(1017,1040432130981970062),(1018,8929210537655118545042),(1020,1062978719843836079),(1021,8486322008206566809616),(1023,932347939015483531),(1024,1085497268004847784),(1025,1035930179346415643),(1026,1035945575932190859),(1027,132505715417264),(1028,9335151511563211866284),(1029,8965964399368870363290),(1030,1441222253261217809),(1031,8634058125027579117706),(1032,9298244509318241452204),(1033,8634062630277010899082),(1034,70729023460508926341406892),(1035,102816753819802),(1036,8633918497494601515146),(1037,1094477526070542490),(1038,1918659564040838266886),(1039,32340684347767820887670790),(1040,1085463728806281351),(1041,11142315338119445266446),(1042,9664061455),(1043,933974),(1045,842269349062525062),(1047,132505379938511),(1048,129207784136843),(1049,1058466322848465038),(1050,72846488503903778604712080),(1051,129207784038539),(1052,1139543212648317098),(1053,111834973357709642949214290),(1055,139104597278781),(1056,1139544862318485724),(1057,1859767),(1058,1139531116342493384),(1059,986406529451647123),(1060,134706416525492),(1061,990912328639144083),(1062,9335038907826819940491),(1063,139104060407989),(1065,103915594293390),(1066,96218677321870),(1067,788221204657979531),(1068,11585073225236054728730),(1069,3416427),(1070,1103514963975757970),(1071,1085481323139809415),(1073,936862535235526801),(1074,1085497268072218825),(1075,1085491220020134095),(1076,1058466323049865370),(1077,131951059410991),(1078,14020088508102268911676),(1079,1094495120404332698),(1080,576511335945879578),(1081,123709890977992),(1083,968388282987135177),(1085,1085497268005109960),(1086,123709622509772),(1087,8080525187430506422427),(1088,9335142475223409205418),(1089,123709823721632),(1090,139104060407869),(1091,8892344070006086434985),(1092,1058466322915647686),(1093,1139544861244612796),(1094,819734300642893839),(1095,19193847834),(1096,8389001245),(1097,562982392369987598),(1098,157234122432534),(1099,8892344074404670046384),(1100,138553095626845),(1101,563003285842837578),(1103,8486488679886492393677),(1104,1135037413930541228),(1106,517964540790104090),(1107,9298244509318241820880),(1108,123624987840968476690931730),(1109,12765709902292852490266),(1110,576493191252230170),(1111,32039412254177976394047494),(1113,12618090910408166268998),(1117,1504253408134668358),(1118,68723436568618),(1119,8080642292017880490119),(1120,1139531116678127770),(1121,8486466158589753508040),(1122,8634058125577939419334),(1125,1558296054712582203),(1126,63779392733266),(1127,986403780672577675),(1128,1396163716999209010),(1129,113259563843727),(1130,12322861933837510909966),(1131,1139544312227045589),(1133,576514084792033297),(1135,9298244509318241714380),(1136,100949475365906288218857546),(1137,70374045958161),(1138,157235464585233),(1139,193520556769360),(1140,28455182449),(1141,68727060521007),(1142,76171182131347190535807180),(1144,56831271429371022594851252093598687308),(1147,1085491220019650705),(1148,1139531114798792861),(1149,186368428949510),(1150,4722884455657577725994),(1152,1499222),(1153,34759974995184208725999622),(1154,6510051384),(1155,576487143736950822),(1156,175930249535544),(1157,175929444237359),(1158,940873120095320660024565923891),(1159,1049465171377447046),(1160,9298240006267967611082),(1161,157240565358647),(1162,792729753094414482),(1163,9298194903193631940710),(1164,1085487920612253835),(1165,1072094763853616480059186929693),(1166,4722803382617142648891),(1167,1067469673812541582),(1168,1139543212648267957),(1169,1139543762471190740),(1171,1099002567986659442),(1174,132506990485703),(1175,1819522973028483112),(1176,1089975025887764626),(1177,576514084724908058),(1178,12987435648588190589020),(1179,130305953980587),(1180,1378133375638200343),(1181,12322934001327489499150),(1182,287),(1183,71032730812578761746538665),(1184,1139531664017686696),(1185,8929066404872709161106),(1186,986402131270672523),(1188,1085497267132694729),(1189,53330273763357),(1190,927827290380279867),(1191,8929215044004330766538),(1192,4722848401019082498074),(1193,68725584125999),(1195,981886985562406939),(1196,175937967063087),(1197,76473487400244890865991861),(1198,599233709292125307270466224332),(1200,7583793199),(1201,4722884429816101527578),(1202,1085496717980852429),(1204,1094495670428213395),(1205,1540279456911474743),(1207,18438258805648117498970122),(1211,4888640139939974774716667598012592),(1212,6862977020473640075402),(1215,1139540463198101692),(1216,986399382491603098),(1218,96768432914478),(1220,1040445877025063113),(1221,96766553079847),(1222,224857711607857),(1223,157236001693710),(1224,113808983597131),(1225,1085485721589465289),(1227,1139543212648243404),(1228,1094477525197996179),(1231,1040445326933483655),(1232,13355924648406880313355),(1235,936862535436583047),(1236,12618090910408166268950),(1237,1292580927314640918),(1239,119311374647501),(1241,1058470170803527819),(1244,222657211752454),(1245,175930450862133),(1246,222104838873135),(1247,102816485294234),(1249,792729753027223687),(1250,8597218666330316988586),(1251,1058449279075868826),(1252,3506273),(1253,932356186829086859),(1254,8486322025257252274310),(1256,896312544523829383),(1258,1085463728604979342),(1260,134704738779336),(1261,71032730812578761746538634),(1262,1094478076094660755),(1263,8929066404873044705419),(1264,932341891634348177),(1266,1040428282691272873),(1267,103366643761299),(1268,1103514961828012178),(1270,1139543212312354989),(1273,98416425255046),(1274,8080516178031825715357),(1275,70729023460506175280332935),(1276,1058448728514699406),(1277,1135039063399309484),(1278,1058448728111824942),(1280,11879317564),(1281,4722848400468722704410),(1283,9335146996416699236506),(1284,9298244509316563935374),(1285,1035947225669755014),(1286,129207784546474),(1287,113259361722383),(1289,4665484109443757495728421985124487),(1290,12684623920),(1291,1080994218401956011),(1292,10552465453950152925262),(1294,23575750664013640577925126),(1296,164378196393990),(1297,846779546095444138),(1300,986399381686542483),(1302,842269349196808334),(1306,1139513522210095274),(1307,1058470170803527855),(1308,623994626140594960057253593254),(1309,788223404620783751),(1310,1139540462124204220),(1311,1085496717980590253),(1314,96768768688143),(1316,1085491220020134100),(1317,1013427577862815904),(1318,132505379938449),(1319,990912328639144093),(1320,13355929156955920621615),(1321,1058466322915647630),(1322,8670983144970063831185),(1323,76171219020333935337275560),(1324,15033114711),(1325,15034138713),(1326,96768768655499),(1327,8634058125027780444298),(1329,927841582420713487),(1331,1139545409590984885),(1333,13208386729564038815782),(1335,76171219020333934464827560),(1336,96768767614991),(1337,9298194954321929101383),(1339,4746653365566915461945481910894726),(1343,8671005660219421343883),(1344,986402128183541899),(1346,13355924648408021327914),(1349,1085491220087267537),(1351,117661100073106),(1352,846779545692487814),(1353,842273747646120104),(1354,846779546565165203),(1356,1058466323049701515),(1359,8670987630975357599883),(1361,120410617364555),(1362,1085495068646301872),(1363,8080516174183870578843),(1365,1139513522210095258),(1366,846779546028318867),(1367,8486430115490425069607),(1368,8744770118516458758344),(1369,8486484121854260568154),(1370,8265123242997524987979),(1371,8633913996085943459883),(1372,126456051392551),(1373,1085481323140030609),(1375,842273747645841542),(1376,1396163716999208998),(1377,6125438744705404038538038238920710),(1379,157236001726493),(1380,792729753027199111),(1381,747805852612901954708832616486),(1382,1058470171944280203),(1384,1914089222441812010),(1385,12765664862997775466522),(1386,932341891634380939),(1387,1058466873409659027),(1389,932345739992227975),(1390,1058466322915647623),(1391,132503030800430),(1392,213858971246598),(1393,8892389113150192607367),(1394,8486515704233438339277),(1395,213858702778378),(1397,1085497267669598384),(1398,307042983687456023622700843014),(1399,1360182748199043086),(1402,108816532138533191453835302),(1405,1139543212648169648),(1408,129206173704365),(1409,11585037196439035723823),(1411,1085497268072161425),(1412,13429788193594314154028),(1416,123323641973908741550309414),(1418,234214121812410383),(1422,9298001285247925452954),(1424,932341891634348167),(1425,96768164479022),(1426,3288653839),(1427,1441222253194059793),(1431,1414163272303001629),(1432,1491001),(1435,139100906021032),(1438,1441231054186184751),(1441,1842005785652297757),(1444,981902378725490711),(1445,27506161791550352840015878),(1450,76472638732920062094139546),(1452,1139543212647948381),(1453,128655344123947),(1455,102814874558598),(1457,13208332681419566997542),(1458,9298240005716868702286),(1459,1842003587367272488),(1462,12765628837499559862301),(1464,98967926169768),(1465,1058466322579603590),(1467,1135024762163830873),(1468,1103514962096447634),(1470,986374640459923590),(1476,1360149213027319846),(1481,1139531116342124698),(1482,76471457997153916479946886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533975,get4 s2533975 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533975 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169c2be85bf0ef1 0x1a4428285690a2e 0xaac36186c50d4e 0x88c26789630056) (w 0x1dc2cb87110eea 0x3843b1876b063e 0xbf403e8391064e 0x426084802b0e42)) (q (w 0x426084859f097d 0xac4f382ab038d 0x297c2cf8306838f 0x1644e6831f901e) (w 0x71c34687e30252 0x3f4003800501c2 0x1c420e3c02b09b6 0x16743a184098812))) (q (q (w 0x3840e387630b36 0x24f432241c78056 0x15163a18711097f 0x54c004859b0b96) (w 0x6c204415381c2 0x38420988050012 0x1daa204c02b02a6 0x1dd426b8799146e)) (q (w 0x272c2cc813f05d6 0x1ec02580df03d2 0x1d0a025c02b0ec6 0x12c00481090812) (w 0x164095404b82a6 0xc8450081e48213 0x271a0a9c02b0556 0xc9c4e543219062)))) (q (q (q (w 0xbac0b3896f0a16 0xc843b58799099e 0x1a4454a80090066 0x1af436282450d0e) (w 0x53c3b184d7007e 0x7a43f981eb027e 0x1dd40e4828503ca 0xfe01581530f4a)) (q (w 0x240e382330541 0x54c01f807b00fa 0x7960a982a6807f 0x85c135862d0b85) (w 0xfc38881530546 0x7940e3877d027e 0x7ac50a89e6807f 0x18e403e800903c6))) (q (q (w 0x4220a9c02b10aa 0x30c135862b0fc6 0x71c09f82a9042e 0x18e442a807d0012) (w 0x4260a981490e22 0x166c01f80d10e85 0x4f438881bd02ae 0x279c15489bf0466)) (q (w 0x2201fc109038e 0x6f44298ad500fa 0x4244df82a7027a 0xfc0254109807e) (w 0xaac19d403f8212 0x7ac0f1404b8056 0x206c02582a68213 0x53c0848a1482a7))))) (q (q (q (q (w 0x140a989310056 0x71e5488109854e 0x1dc417787231489 0x1a9c2b4847f0b4a) (w 0xcac28282170d86 0xac3628691099e 0x24119833a83cb 0xac0e382ab0212)) (q (w 0x24fc0c781b88213 0x1de40f2876b106e 0x63e3a7803f0e66 0xf640c2806b01a9) (w 0x2a142b685050356 0x2a7c3b584cf0656 0xb2c0c886f90292 0x1b143538691031e))) (q (q (w 0x724142874f0d86 0x26fc01984d70e66 0x1dd410b89df054e 0x4240a98763007e) (w 0x280452e418f8056 0xa9c15581910292 0x118433641498056 0x58c40e419190da)) (q (w 0x68c35e80150142 0x4f4471879914d6 0x124c24286e1027e 0x16040c8877100e2) (w 0x15a41e581490ef2 0x1a9c35b86910ada 0x1b0c2f686c50d0a 0x63c566876b099e)))) (q (q (q (w 0x26fc15389df0556 0x1ccc10b81090066 0x135c3ba803f0ec6 0x1c6154802b02a6) (w 0x26fc4fc8a2d0279 0x139c3a14109832e 0x4fc0a887110b36 0x1c409e81bd03c6)) (q (w 0xaa410b89bf054e 0x5260848059032e 0xaa4469859d1261 0x81c2ca8109054e) (w 0xfc0a4807113ca 0x26643ba4149832e 0x54e061871082a3 0x90c06287430b3e))) (q (q (w 0x1adc486418f80b2 0xac2f6863110e2 0xac036856a8323 0x78e0d88524838f) (w 0xa4a096c0eb0259 0x7960b0822304f2 0x1ec411181d10ae1 0x1f943ba42a18056)) (q (w 0xc861f1877485df 0x1dd2118c2310ee9 0x16243ba433b8b16 0xf8e3d9877487b3) (w 0x1dd2204c5790ee9 0xac16e44618aea 0x8ee2b0823a85bb 0xfb21efc3df0ee9)))))) (q (q (q (q (q (w 0xf9c3ba43ed8ac2 0x11fe2bb877487cf 0x153a242c5730ee9 0xac2a644938056) (w 0x149601585aa89cf 0x16b225cc02b0971 0x15842d045478056 0x8d611a87748a93)) (q (w 0xb6211bc2370ee9 0x21bc3ba42d98056 0x153e2b0885c8a9b 0x212226bc56109ad) (w 0xac2f445518ac2 0x15c601587908ad7 0x1dd22b9c8d70ee9 0x158449145758b0e))) (q (q (w 0x15e6015867e8aef 0x22b22c3c02b0d85 0xac1fc45898056 0x162e2b0895c87f3) (w 0x1dd22cac561129d 0xac36345838b06 0x166601589ba8b2f 0x185a2d0c9690ee9)) (q (w 0xac25d45a58056 0x169e50387748977 0x2ca2d5c56113bd 0xac3cc40b38ac2) (w 0x16fe4ee87748b5b 0x163a2e2c02b0d69 0x15842c8458f8ac2 0x172e01586308b23)))) (q (q (q (w 0x241a2f4c02b11f9 0xac48e45ed8056 0x17e6015880c8be3 0x12c22ffc02b0fb5) (w 0xac49944b18056 0x182e01586ba8c07 0x1282308c02b164d 0xac49a44a18056)) (q (w 0x188601589628c2f 0x2e2315c56112b5 0xac02740b98056 0x6762b0819c809f) (w 0x1222318c02b0f55 0x15840c644898ac2 0x60158000831b 0x186a031c02b00c5))) (q (q (w 0xac3f8461b8056 0x195e40587748c9f 0x21c2335c5611261 0x1584086467f8056) (w 0xe7e015839e821b 0x1dd2009c02b0025 0x1584200468d9036 0x5a601581688803)) (q (w 0x1aba34ac56113d1 0xac21c46978056 0x1a8e01587b08873 0x2cf230cc02b0c31) (w 0xac33146af8056 0x35601580d48cc7 0x129a058c0b10ee9 0xac27644a78056))))) (q (q (q (q (w 0x906015824089db 0x14ea35ac02b0fd1 0xac0e9453b8ac2 0xbc6178877483a7) (w 0x13d235dc02b1235 0x15844a144f58056 0x10ee015843a8d7b 0x2202110c2210ee9)) (q (w 0x15843fa46bf8ac2 0x104601584108d83 0x1962361c02b0f29 0xac50146598056) (w 0x48601581208d8b 0x94a25bc02b096d 0xd6c3ba42538056 0x86015802086b7))) (q (q (w 0x39a363c02b12a1 0xac46d40e78056 0x5762b0815c8d97 0x8f2369c7310ee9) (w 0x15845bc423d8056 0x134e2b084d28dab 0x24601585610121 0xbda24cc5610931)) (q (w 0xac1f742f78056 0x87e015821e87df 0x11a221ac02b0869 0x1584338402b8056) (w 0x15863668aee88d3 0xabc14781a505b5 0x9ec13c82610bb2 0x5ca147c5e70c86)))) (q (q (q (w 0x20ac1534173826e 0xa6c35b45bf8b7e 0x16ec29a8a668ce3 0x129c38145358b7a) (w 0x1ae42678ad08d9b 0x1bc6395872d0dbf 0x1a442538ab30a0d 0x1b3438644a78d72)) (q (w 0x2c0c125843a8d9b 0x10ee2e185e7043a 0xc4e249831309cd 0xf42362c2230d89) (w 0x1bfa059c42d0166 0xffc2ca44ed89da 0x19942c3459588b2 0x90a37bc9a90deb))) (q (q (w 0x4bc24846fd8e0a 0x1cc602c86fc8923 0x2d0a39dc88313b1 0x1b8431982db0c22) (w 0xa6c2b8863d0df2 0x1d062e2875a8e7b 0xc7410682050109 0x1e7a042c7e10a6e)) (q (w 0x16f40de8759882a 0x157a042c537010a 0x140c31043c18782 0x157e2c782cf0556) (w 0x163c1648721010a 0xb3c2c74085810a 0x4ec16483ae8ecf 0x13bc27187428ed3))))))) (q (q (q (q (q (q (w 0x112c1e0873307a2 0x114c16043c1841a 0x17e40f8861104f2 0x1a141e086af0dc2) (w 0x170c2c386430c3e 0x1bfc3b587630c26 0x42c0d185a313da 0xb3c29b876706b6)) (q (w 0x21941c987408217 0x125c232835b0c26 0x42c16785370b7a 0x1a1c35c410b8ece) (w 0x155c27784e103e3 0x2ae40318733105e 0x13343b1875b0dc2 0xc9c37f883905de))) (q (q (w 0x2c04106820516e2 0x4ec12e810b06fe 0x125c232835b026e 0x14dc16787670b7a) (w 0x1a2c12f83f480c7 0x9ec30385df0d52 0x62c0ab410b84f2 0x157c3904137826e)) (q (w 0x1d6409dc5370ed2 0xda420a887a82af 0x103424e813b0f8a 0x6f42de80850b72) (w 0x55e031853702ae 0x1d0a12fc1eb06f1 0x12e2160c3d10e7a 0x13e43cf42cf8cf6)))) (q (q (q (w 0x2baa177c25f02ae 0x15cc17785bd037a 0x55e09d81570a6e 0x1d8c1e080b90dc1) (w 0x27b437f85870d0a 0x10342c987cb10ca 0x55c15585bd0b72 0x2e613e813b0a6e)) (q (w 0xd3c23281a30581 0x156c106875b03d6 0x16e4206849d06d2 0x18c2de80850172) (w 0x4ec29b81570556 0x2e607281c680c7 0x4aa09dc2a103a5 0x22643ad415785ae))) (q (q (w 0x74e1d584068347 0x1b7a106c67110d9 0x1fe437f42a18a32 0x6260d581888583) (w 0x22f216bc483149d 0x7fc24942ef842e 0x3c4337434f874e 0xecc52d435b8f0e)) (q (w 0x161c332841b104a 0x20cc03b86ff0486 0x6c00e80410e86 0x2bc1e580bd01ae) (w 0xe2c261401d8856 0x2bc1f683448083 0x2a3a00ec42b003a 0x364057801d0852))))) (q (q (q (q (w 0x2be23285c4803b 0x1061ee81070081 0x114a00ec42b0039 0x1d4c38d875703ea) (w 0x187c38487550dae 0x29ba06bc5c30b8a 0x80c17f40d982e6 0x29447d83da82e7)) (q (w 0xbb433181d307e2 0x90c17f803500d6 0x80e13182ba83eb 0xacc48481e507d5) (w 0x120423f845c86d3 0xe9e1588b2e8717 0x7409380e110d1 0x3f400443ab817a))) (q (q (w 0xece0a78acd074a 0x4a21e0c5b10985 0xbfa1edc06701de 0x7fc15d43ed8186) (w 0xcfc1b58adc8853 0xe5425c436b91da 0x114e0368aae8897 0x127617483dd1089)) (q (w 0x16f211dc2510475 0xfcc20d425188aa 0x2b0401a80a2899b 0x18b4322898f04d6) (w 0x2ddc25d40a38c02 0xa6c31e895889c7 0x13e6598840a89df 0x14de0e3803b15cd)))) (q (q (q (w 0x28a27cc4f90ee1 0x170c15d8069039e 0x24822afc0d10486 0x66c41c45738fce) (w 0x17e649b85768337 0xe5c1ed8ae708cd 0x101c25d85710fc6 0x119c18684348c0f)) (q (w 0x111446a4435896a 0x12d6203865d0d96 0x15720b8c57302e1 0x38408446138412) (w 0x19be4c7864500b2 0x99e13387d7024d 0x19c609e8a931469 0x12ea1f6c0e107d9))) (q (q (w 0x90a1bbc7ef06ee 0x67c44446a9818a 0x2c542f6419f81a6 0x1cf635c87cf1046) (w 0x1d0613e80c30c4d 0x129625287c3074d 0x1c00280f31729 0x1d5e01086fe81e7)) (q (w 0x14ba3acc78b06cd 0x9dc16e452f8a66 0xa2e14582da8ecf 0x1f8c321861f0252) (w 0x1b023b4c4070b86 0xd040038413100a 0x104e2ce8901068a 0x27323b7c0e30c15)))))) (q (q (q (q (q (w 0xd0435880030092 0xde23bac41300f6 0x1dd418a46e78dce 0xc523bac07b0682) (w 0x17544e584eb10ae 0xd04001807b0eea 0x3444d5864480f7 0x1dd63ab86ce89d7)) (q (w 0x1c3c38484d90d9d 0x90c06887748eef 0x16403d84130e86 0x1f2443b8a8100e6) (w 0x18361a0860d10e6 0xe241c986bd01ad 0x11403980070c0a 0x166c26b87d107ba))) (q (q (w 0xd042a6845f08ca 0x1ec37f8a810c1a 0x1fec2b040d78826 0x190c4358757078a) (w 0x16437f85c30c3e 0x104c03d8a8100e6 0x5a40f5865480e7 0x1cc35e85c30c3e)) (q (w 0x2d54179894505d2 0x166c26b87d101ae 0x1bfc209800708be 0x2a04022805900f6) (w 0x118c1ee83410a9a 0x29640ab40458682 0x1d0c30680590e0a 0xf2c0228a810826)))) (q (q (q (w 0xb3a022c34108c6 0x67c4c783930bee 0xd042fe8a7e80e7 0x12602280430092) (w 0x1b6c3fd85ad0db1 0xf4420387e3029a 0x24641c885d505d6 0x38420983410006)) (q (w 0x1bfc02480450086 0xf442a240d780f6 0x1140b4c0e102af 0x146c199419f8826) (w 0x177452886eb0ca6 0x1c343878ab70e02 0x216c06880cb07d2 0x213438942cf8d06))) (q (q (w 0x10c07c80e1037e 0x11407f85c30bce 0x1ec37f80490826 0x3416787430186) (w 0x101c17f87e30252 0xcc2208373033e 0x35c03d86ff01c2 0x104c02280ff0092)) (q (w 0x126112826a8067 0x2adc380883f0c15 0x1f841e5854f09d6 0x1ec37f8007108a) (w 0xe44175877f01c2 0xd0401986b10e86 0x3fc0cf84130086 0xad430540d7808a))))) (q (q (q (q (w 0x2adc37287010e26 0x1ec06b84bf0dfe 0x1d0c07f80f901c2 0x10c1a080330d62) (w 0x1f4203dc413008a 0xcc1c8807b09d2 0xce1a080450086 0x10e0198ad70011)) (q (w 0x612022c32108b9 0xcac54285050356 0x35e25a88e480f7 0xd9a07cc1f114d5) (w 0xe6c271418584ee 0x6fe45d8632833f 0x7c6185835907e5 0x9a112c3770485))) (q (q (w 0x9e15d81eb03e6 0x1aa203ac07513a9 0xad62cf874300b2 0x1c5438e871705f5) (w 0x19a401289090e32 0x170c203863d0c02 0x9d2167c7430536 0xb3c13b872105de)) (q (w 0xbb44018128859f 0x47c37442ef8702 0x4f2177c2ef0e2a 0x1be0f3806f02de) (w 0x9e13b80270ee1 0x222c3bc86930e41 0x9d41a286d5049e 0x25e403781eb004e)))) (q (q (q (w 0x79c00287a10006 0x16ca0b7c14f056a 0xb8c18080290116 0x191c373408b8a82) (w 0x5940f5808b0a96 0x14001897900de 0x167c421859d03ce 0x5bc0a782b50f42)) (q (w 0xf4c31187168117 0x19cc175874f0982 0xb420380290cd2 0x22c4a084650f96) (w 0x9d42cf83450e86 0x25e403781650272 0x5bc0f380050006 0x9c0a782b50f42))) (q (q (w 0x15541b04027856a 0xc5c014402d8762 0x22e2658a4b0646 0x170c16786010049) (w 0x16740f481770e86 0xad43d083450b3e 0xc45094025829e 0x217c286887a8063)) (q (w 0xb40128165898e 0xd142ce81e709ae 0xad40a781e9004e 0x7a401681650ae6) (w 0xc4bc806f03ce 0x9c1a2859d09ae 0x53c15a87a1000a 0x14344a4887a804b)))))))) (q (q (q (q (q (q (q (w 0xc2016c4c30b2a 0x4e40f4802d077a 0x2b8c2cf859d00ea 0xc4bc806f004a) (w 0x53c15a87a1000a 0x22a016c027068a 0xb454584830262 0x9c03a859f004a)) (q (w 0x8f2012c14f056a 0x1c8415781270502 0x18f430083790576 0x7ac005829b0b86) (w 0x1e8401280bd03ce 0x2682012c14f056a 0x98417f4027865e 0x87c36f402d8b96))) (q (q (w 0x10cc21883288063 0x165c1e9812d0af2 0x19cc33487e305da 0x18ec203406f880e) (w 0x664289407585da 0xde42f9810e8117 0x27242b885c5120a 0x126c29a410f81ca)) (q (w 0x1d64094412d859a 0x1f8c1018b2504c6 0x92c16c4131880e 0x119a0b2c58504fe) (w 0x44186816f8ba6 0x3ac222837b06fa 0x4c2e140eb87b6 0x79e03c86fe8333)))) (q (q (q (w 0x23a0f4c20b0dfd 0x502047c1390426 0x18f42f6828b006a 0x84e2e1861f0536) (w 0xcda0ccc1f30331 0x239a10fc5d70ca2 0x11c4319841d0616 0x1ac123424b88ea)) (q (w 0x98616f8332849f 0xa0601d803d0dd5 0xa2e06584171151 0x1bfa0c5c18b0dfd) (w 0x7d43a442b5945a 0xb3e33786fe859b 0x1332084c1090dfd 0xc2c008803506b2))) (q (q (w 0xbfc12185710cd2 0x2443a384070fde 0x7c425d40918dee 0x90c01a80110ae2) (w 0x101c334841b05fe 0x198c3348729083a 0x8943a94011880e 0x174a008c0110e56)) (q (w 0xf403a41f18956 0x10641e680670252 0x199432d88bb072e 0x15c425d80cf0c02) (w 0x198c2e185870d72 0x28dc37f42d985da 0xbee3c6874685bf 0x180c56988af0251))))) (q (q (q (q (w 0xc0620386730fc6 0x2ea0f2c2d503c9 0x22ec47840bb81a2 0xc36251839905da) (w 0x240ca80ff00e1 0x34416c87028643 0x4de10281368647 0x1ac0e988bb0799)) (q (w 0x1dc439984a305da 0x101c32e829b0cf6 0x90c17f80350866 0x1cac2e687608653) (w 0xa2c0df84a2865f 0xca43998399082e 0x197414d867b0ee2 0x33c0f841bf880e))) (q (q (w 0xf4c2f884670196 0x1c843a787890ed6 0xcba0f8c7430866 0x26f2008c0110646) (w 0x18f41b4428b8bb6 0xc8e34187c10536 0x224c390432991d6 0xcce2518732865f)) (q (w 0xcde3b181f50e65 0x1c0437282410e0d 0x17141ba844c8483 0x90612087088683) (w 0x181c1accae70869 0x1f8c1ed87110ed6 0x4a417f8341080e 0x21621a0c4070fc6)))) (q (q (q (w 0xd8638887790566 0xafe1e1812f057d 0x99a1b4c7410ef1 0x2b9c2ec42678186) (w 0xabc156803703fa 0x16243dd81210c62 0x1c443b882230b96 0x2cc4133437581e2)) (q (w 0x1c8438880f10446 0x99e20a874f0b3a 0xdde1ca84750971 0x9fc2ef8437096d) (w 0x100c08d437b86ee 0xdfc3d482e906ca 0x2d64365411b8912 0x1ccc3ad86e1027a))) (q (q (w 0x20d42ac820506cb 0x81613384890a56 0x81437f8a0f0ed1 0x1224295883503d6) (w 0x142102c72104ce 0x20c1bb85eb0352 0x17bc33e8ae70522 0x18fc32080ed0c5e)) (q (w 0xfac19787730c7a 0x88c1cd84390566 0x1c4437084af0ef2 0x2b9c02e40518e66) (w 0x18d42ec87e30107 0x7ec0fb81e504f2 0x7ee51081868353 0x6a431387b5019a)))))) (q (q (q (q (q (w 0x7dc19780ed01d2 0x1b8425787790446 0x1c8410280510e22 0x1d6c01785010b3a) (w 0x1462ac813c805f 0x1c440e380850dfe 0x100c22e80e10e66 0x1f8417488411242)) (q (w 0x6a6244852b160e 0x1c443bc85010645 0x187c29b8178840b 0x170c1b388bd04c6) (w 0x88c15982050962 0x6a439987110ef2 0x99c2ce802f0e42 0x13441568366805f))) (q (q (w 0x7f42f386a503ca 0x170c34181f303f2 0x1c443b882230f76 0x140426d859d02f3) (w 0x1ccc2d18721005e 0x1dc419487788353 0x14042ce82058e22 0x10540d48721005e)) (q (w 0x91c1bb8632805f 0xa6c17f806b0cf6 0x1efa0d4c243044a 0x1eec12181f903fa) (w 0xc540c68b7c844b 0x6644a580590df2 0xcc19f86ff03e6 0x7841b0418d8e42)))) (q (q (q (w 0x260422b80e10f8e 0x34425286f90916 0x1d6c2cd82230e86 0x70c2ce87210e22) (w 0x70e0178267067e 0x118c02c83cb00e5 0x1be424580f50792 0x166c3a180d1094a)) (q (w 0x267c004804308ca 0x1d6c3b88223031a 0xcc19f87210e22 0x99c017859d0386) (w 0x14ac2bb402f882a 0x1ccc06284b080e7 0x12bc1a5418d8e86 0x12043cd86f90ef2))) (q (q (w 0x1420e1c8730906 0x70c1b480851242 0x1c440c682230dfe 0x99c017859b0e42) (w 0x168c10240518b3a 0x136c399872102f2 0x1054280859d00a2 0x21cc3e4898880a3)) (q (w 0x1c84068813a810b 0x105437f859d0e22 0x10c22f80e1133e 0xcfc2cd8743010a) (w 0xbe133802f00a2 0xe9a028c3330ee1 0x1c8438886f90446 0xabc0be8290810b))))) (q (q (q (q (w 0x3b4007827b0432 0x2ec322898f11a2 0x17842f3859b0e86 0x161c2e182230fc6) (w 0x1dac2ce8711080e 0x3e20a802f0e42 0x38c158802d0d2d 0x4aa016c29b0c7a)) (q (w 0x38435a402f819a 0x93c17f40bb85fe 0x3242ee413b8486 0x66209dc13b019a) (w 0x1ccc3b8817980da 0x1c5438f871a831b 0x253436341c38e32 0x2ad456941e1838e))) (q (q (w 0xc4fb42058e8e 0x78437f82050002 0x1bb408287430ed6 0x70c3f1852d00b2) (w 0x167c00784070ce6 0x129c37841058482 0x1f8c3c3874e8387 0x17d439941e1880e)) (q (w 0x90600080e10e9e 0x22cc032830b02dd 0x15c420386690242 0xb64393416f8976) (w 0x93e37f816f0e92 0x4f44a0811904e9 0x684127814f093e 0x1543b582410006)))) (q (q (q (w 0x1f8c0f8857108ca 0x33c05e84070ce6 0x5c43a181e10196 0x1d5208cc00f09ae) (w 0x1d0c08c82fb040a 0x5c420386730b3e 0xd0208cc00f09ae 0x1c1c384870312ae)) (q (w 0x19cc08287210232 0x3c26b8171080e 0xde424a894c820b 0x1641e781eb0416) (w 0x101c3f1865d05de 0x14ac2878327001e 0x135c0ce859f0e86 0x270c0044119801e))) (q (q (w 0x2e4c10483c701ea 0xb94201813d10f6 0x123403988411242 0x22c51f84890232) (w 0x3c26b819d0a56 0x466158876e81eb 0xaac5c980e10c15 0x1cc42085bd0806)) (q (w 0x3d408c86e5091a 0x14ac41c81770e42 0x3d6082800f09ae 0x94c26782550c65) (w 0x19ec3b186f905b2 0x19c2ee876b0536 0xbfc09480cf0196 0x1d0c20387e30a06))))))) (q (q (q (q (q (q (w 0x101c3f18a190b3e 0x1d0c007868310b6 0x2c9427241a18b3e 0x1bbc176865f023e) (w 0x6843ef87530e52 0x101c3f1859f0e86 0x3d439085870d0a 0x10ec1fd41a1801e)) (q (w 0x23400a85d30ed6 0x3a43b4845f064e 0x71c03680e101da 0x236203865d0962) (w 0x5fc267883b0dbd 0x1a9c046872d0e56 0x23619683cb0b0e 0x16ec40a82ab04bd))) (q (q (w 0x162c1728403025a 0x123419680550b3e 0x15404686fe80ab 0x3d439081a1091a) (w 0x1c4400781050912 0x40412c82d080ab 0xdfc41a8a4d08aa 0x12642958afb0236)) (q (w 0x8241058364811b 0x154031833d011a 0x143c0b8819d0116 0x18e00784d70a56) (w 0x1234420857d0055 0x5c40bb872100c6 0x15400784d71072 0x179c12e80848057)))) (q (q (q (w 0x3c41a040638b86 0x9743a784070ce6 0x22e39087330eb6 0x177c17084770895) (w 0x1d8a046c2b7026a 0x15b407ac76b099e 0x1a9c19683cb0203 0x123403141058b0e)) (q (w 0x12243908223020a 0x3c02a802b0116 0x76c3b382748057 0xa5c1e7821703d6) (w 0x190c2f38059017a 0xf4c33a80c706b6 0x1d3c0bb80f10f02 0x67441c859f0e86))) (q (q (w 0x1ee419f83270a56 0x21ea02ac71109ae 0x1cc21682e50706 0x113c05e84650796) (w 0x1f8c33981271196 0x18a414b87430c6a 0xc9c41c817701e2 0x1ee44b2852b132e)) (q (w 0x1543a7822309ae 0x135c3dc833f0e42 0x127202ac02b001e 0xbdc04340639326) (w 0x48400686eb0a0a 0xf5425d40738c62 0xc9c198838d0726 0x164006885b00e6))))) (q (q (q (q (w 0x18c426786830c06 0x1d8c3b580f10242 0x1d6c2a1800f0e9e 0x1c8402a802b0b46) (w 0x123432f86f880e7 0x4f4400884f03d6 0x2d6c28b849f13da 0x1dac375850502ee)) (q (w 0x38c08e845e810f 0x9840af408b81c2 0xe44344865105d6 0x16401c85d30bae) (w 0xbfc09480cf0196 0xc9c03187430116 0x1f8c22083730a86 0x18e2c38685080e))) (q (q (w 0x42c246888506cd 0x5f428b8711010a 0x18c3758505010e 0x1a1435385e710b6) (w 0x133c2c385c30d06 0x168c00787630ed6 0x1c8403984890a86 0x2402015c02b00aa)) (q (w 0x1c44090800d00de 0x1d3c3b187330f12 0x3c02ac4070fc6 0x1d3c1ba873280c7) (w 0xac031825d00df 0x32c18040638eb6 0xa3c3d3818680e7 0xabc2ed85d30c2a)))) (q (q (q (w 0x1a8c31080c9006e 0x3403989010e22 0x1dc43c480f10242 0xa6c31e85c30e9e) (w 0x1d6c1b984070fc6 0x1c84280802b00c6 0x2b84033812880c7 0xd9c15685d915ce)) (q (w 0x7940fc81fd019a 0x167c38887bb044a 0x1ccc0c6830d0e86 0x19ec3b887210ec6) (w 0x19a432e87e30536 0x1ce2e185e7080e 0x2114202808915b5 0x294c48f848d009e))) (q (q (w 0x1be438882ab0792 0x1a8c30580590dc2 0x5dc094834f0232 0x143c28a808b0a2e) (w 0x1f8c0398283067e 0x1dc414d84070d3e 0x140426b87210eb6 0x18c015800f0882)) (q (w 0x97402a872080c7 0x1bc3904055801e 0x1d3a02ac02b00aa 0x244065872102de) (w 0x167c37f874303e2 0x1f8c027800b00ee 0xac03184070ce6 0x862037c055001e)))))) (q (q (q (q (q (w 0x5f40c18a1d0c22 0x33406486c50d46 0x1e2438880f10242 0xa6c31e874f0ed6) (w 0x1bc39084070fc6 0x1d6c031805506e6 0x167c0df874280ab 0xac00787630376)) (q (w 0x11ec09d867680df 0xfdc016802706a6 0x6ec38884cf0946 0x1d8c3b587710e66) (w 0x1bc390829b0cf6 0x18c341885b0b46 0x154220800f0056 0xab40b381b2804f))) (q (q (w 0x102c375850700ca 0x2d6c0cc84cf12c2 0x1a143b1876b0ee2 0x1dc39086ff0b0e) (w 0x3c341885b009e 0x148a016c3730882 0x15f41e584590672 0x88c24685690ada)) (q (w 0x1dac3888085099e 0x179c2c386a70ec6 0x9c01687210b86 0x154007802b00c6) (w 0x2d8c3a140278eb6 0xae13a859f027e 0x1ccc05e81a91201 0x15a42c08292805b)))) (q (q (q (w 0x1a9c342802b042e 0xae2e185e70b0e 0xa4c2b181e30a49 0x22f40bb849e80ab) (w 0x15411f821d027a 0x72451f802d0056 0x1adc2a1850109ae 0xddc3b185c30bce)) (q (w 0x9dc159867b0e66 0xa6c31e890902c2 0x7b41bd402b8d26 0x1a4c0b0802b0dfe) (w 0x18f43bc87331212 0x1b8a015c29b0cf6 0x14dc1fd402d833e 0xc8c13c88bd0962))) (q (q (w 0x1c4448486930446 0x1ccc14d863d0ef2 0x140401387210056 0x642015c75b001e) (w 0x1de43a7889901e2 0x2b6c232804280ab 0xc8c28b87110b5e 0xa0c19f81c90a1e)) (q (w 0xacc34981eb00aa 0x135c28087210ef2 0xac013875b001e 0x1cc56d804e8057) (w 0x11ac37f871103d6 0x39c47583290d26 0x3c39087790ee2 0x1d6c0158501004e))))) (q (q (q (q (w 0x18e01387788057 0x1be0be851f0a0d 0x177c3a180c50495 0x15a42a3821d0b3e) (w 0x2b84060805c80e7 0x16042ec82010c32 0x2b6c004809b00e6 0x7ac2c386a70392)) (q (w 0x50439e407382c2 0x1d7c07680e9043a 0x1dac37f8b5b0d8e 0x1ccc0198072810b) (w 0xacc1b3816106f6 0x20c10040738d26 0xd8413c80ed0bb2 0x2140e480730e22))) (q (q (w 0x179c42d816100de 0x1f8c334867d0d6e 0x1a0c349805506ce 0x101c14d84cf0b86) (w 0xacc2a187630ed6 0x9c015872100c6 0x36c2384055801e 0x1dc443683ef0a32)) (q (w 0x1adc34f87630ed6 0x1a4c48481610536 0xa6c31e87790566 0x9c007872100aa) (w 0x1cca013c75b0056 0x219c26184af0222 0x197437c84970152 0x265c19384070232)))) (q (q (q (w 0x20e4086850f02ee 0x1baa015c4d70a56 0xfd414385071612 0xabc2ef869b0d5a) (w 0x1562c386a7055a 0x38407884c50e9d 0xf2c113821d0c32 0x161c35388cd0ad2)) (q (w 0x5f40d8850680c7 0x27b41eb8af480df 0x1bc2ef80850d16 0xde40f580630492) (w 0x133c2a1816700aa 0x161c34287630ed6 0x1ce39087790056 0x1540b1815b01f1))) (q (q (w 0x1cc26783670576 0xac3b5868310b6 0x3c3b180270a86 0x172015c7790e42) (w 0x21f43708743018a 0x132426185d9025e 0x124c273839309e6 0x125c2de85170a62)) (q (w 0xab415782d50df2 0x15639082ab0562 0x1be43a7812f0f39 0x223c56380e101e2) (w 0x79437087111202 0x1541bc896103fe 0x1f8c14d869f0e42 0x14042e185e7080e))))))))) (q (q (q (q (q (q (q (q (w 0x85439d85ba80ab 0x1be424b80a9025e 0x10a434b82ab0dc2 0x18f4390805506ce) (w 0xe42ed40558536 0xbfc09486eb001a 0xfd41138289050e 0xabc2ef81350d5a)) (q (w 0x1a9c20387e3055a 0x22c3a740398b0e 0x18641468623064e 0x594113856507fa) (w 0x9244c686ad07ea 0x59c01c837900c6 0x19cc14d863d0ef2 0x161c3538685080e))) (q (q (w 0x7f401c4063899e 0x133c03183670576 0x1a0c42d80550ed6 0x1c843bc802b0ee2) (w 0xae013800f0ec6 0x8f42ed805b0251 0x80402e80c1017e 0x124201cc1350bb2)) (q (w 0x89c0fd4055885e 0x7340d28037001a 0x46444a811f074e 0x170c2f384070fc6) (w 0xa540d28038806f 0x101c3f180f112a6 0x58415985c30bce 0x18f42cc89090d26)))) (q (q (q (w 0x7dc01c405b8536 0x120c47b86e10042 0x1be42cc805b0e9e 0x1a4c4848161006e) (w 0xa6c31e85430e42 0x9c01584070fc6 0x9fc01c40378a02 0x1bc04281c902c2)) (q (w 0xd9c3f1863d10b6 0x101c14d84cf0d06 0x1c843b582b30d26 0x150c015800f0ec6) (w 0x29543994037806e 0x8f4121874f00d6 0x1d0c44780c501e2 0xa6c31e87210b3e))) (q (q (w 0x1c4437f836702c2 0x1b8447585010646 0x1a4c0fc82b3087a 0x137a01cc7710e42) (w 0x15fc32684f109ea 0x8341db83ef06a6 0xe43b58519099e 0x178c343869102c2)) (q (w 0x23a434983670fc6 0x1c843b882b30b8e 0x3c01b80270ec6 0x3ac25140278056) (w 0x220c525402b8732 0x125c10a812f0772 0x1c84078874e806f 0x1ccc417838e8073))))) (q (q (q (q (w 0x7d40e9805905d6 0xd1438880d1131e 0x101c3f187630882 0xab4157821280b7) (w 0x1bfc5ad896103e6 0x28740ff835e80bb 0x1c444b5898f0c66 0x91c02e81c900ee)) (q (w 0xcfc01980090016 0x3a407688e10e66 0x19743f1829b064e 0x2cc202ec4070cd2) (w 0xdc3708429068a 0x16c3b8805d0eb6 0x16841e583df0e86 0x1be42468b93008a))) (q (q (w 0x3843b187790116 0x9c1a2403781c6 0xe401b8720808b 0x55a007c027001e) (w 0x3e0078027068a 0x131a013c2bd06f1 0xde1d88a090d3a 0xe041a8803d043d)) (q (w 0x114201cc0cf06e2 0x3c02287210566 0x116223841e801f 0x16e13d81fd05b9) (w 0x2732017c06b005d 0x1b0a02ec39113a2 0x1e4207406388ca 0x29c4135406f876a)))) (q (q (q (w 0x1ce2c385e10486 0xec0d285db0db9 0x334091861b0bfe 0xf449d403b8192) (w 0x117201ec0670252 0x68c028406787be 0xf2c55186ea80a3 0x1de2c386a70ada)) (q (w 0x1be43bc84790c2d 0x229203cc4070cfa 0x65c37f408381c2 0x21e0a786fe810b) (w 0x1bfa03ec07d0dfd 0x72403f40898296 0x22e0ca86fe80ff 0x1bfa048c1df0dfd))) (q (q (w 0x81c37f40a983ba 0x3060ed86fe817f 0x1bfa062c7ff0dfd 0x278437f40c790aa) (w 0x33e2d586fe8197 0x1bfa06dc9ed0dfd 0x28e437f40e39446 0x3a651d86fe81cf)) (q (w 0x1bfa075c9150dfd 0x187437f40ed93b6 0x4161df86fe81e3 0x1bfa088cac90dfd) (w 0x2a9c37f4119955a 0x47e31c86fe823b 0x1bfa090c49f0dfd 0x7240aa41238966)))))) (q (q (q (q (q (w 0x4b656686fe824f 0x1bfa09dc3a50dfd 0x72440c414b8cae 0x5564e286fe829f) (w 0x1bfa0abc1c90369 0x6bc37f415b938e 0x59629786fe82bf 0x1bfa0b3c1c90d91)) (q (w 0x14e437f416f8a66 0x5fe3de86fe82fb 0x1bfa058c0b10dfd 0x21fc37f41839042) (w 0x6363ee86fe830f 0x1bfa0c8c8bf0dfd 0x1df437f41958af6 0x67639186fe832f))) (q (q (w 0x1bfa0cfc9c30dfd 0x37c37f41a18da6 0x6960dc86fe81bf 0x1bfa0a3c1470dfd) (w 0x8c37f41a99642 0x5260a486fe8047 0x1bfa038c0710dfd 0x103c37f403f807e)) (q (w 0x6c641586fe835f 0x1bfa09bc1370dfd 0xecc37f41b38b7e 0x6e630986fe836b) (w 0x1bfa012c0250dfd 0x72404741db8642 0x1be03786fe811f 0x1bfa039c0730dfd)))) (q (q (q (w 0x17437f41c990c6 0xdac488804280bb 0x3bc19a4043867e 0x145c2b540ef9136) (w 0x77628a8511064e 0xc4a037c1e900dd 0xa6c13c82bd0d3e 0x77e0f9840b12c2)) (q (w 0x2e220f0ca77101d 0xf020f1c40b0f0a 0xaac2d241e58aa2 0x7d62d4838c83e3) (w 0x1d943b68a730b59 0x7ee142800e83ef 0xa6c31e8b3109d9 0x21401f41fd801e))) (q (q (w 0x97c0c34201801e 0x21415182a90556 0x1f40044205801e 0x37c19f805d0b06) (w 0x1a3a02ec00f010a 0x1a7c5498493017e 0x7ac3b8829b040a 0x145c114833f001e)) (q (w 0x6d40d2851502de 0x7f404284d70582 0x5be0fe8345001e 0xb7c26b834500b9) (w 0x202202ec00f067e 0x17a436d41fd8d2a 0xe240e483270f2e 0x11942e284d90726))))) (q (q (q (q (w 0x230429d8b550aee 0x152414d867b0f9a 0x11542bb41c9801e 0x1f40c883910a76) (w 0x1644004858d05fa 0x62c14e80fd1012 0x1d6a102c00f0116 0x152410287710392)) (q (w 0xcca0e4c16f02ee 0x1b7c28b857708ca 0x23043b1829b0cf6 0x145c0318576840b) (w 0x16343b181770dbe 0x81414e88090b22 0x18e00781770ee2 0x1d0c00881bf0ec5))) (q (q (w 0x7243b5875b00c6 0x46007818b02de 0x4f2031c03f001d 0x1194074823b146a) (w 0x239425181db0dc2 0x1c439980e101fa 0xa6c33d800f0d7e 0x1d6c3b885c30c02)) (q (w 0x1de2008c01100c6 0x5dc074c7630542 0xfc0dfc76b0ee2 0xfe007801102de) (w 0x1de407d83570df1 0x6fc03887330eb6 0x4401f8771001e 0x134c409401182de)))) (q (q (q (w 0x3c4df82a9019e 0x79c4c78776807f 0x117c3bf846500b2 0x76e116800e8393) (w 0x3a102c22f001d 0xb1400742078462 0x82e161800e8413 0x3a042c085001d)) (q (w 0x3fc007420d87c6 0x3f607e800e81ff 0x3a07dc0fb001d 0x3dc0074213853e) (w 0x856151800e81ef 0x3a10cc2a7001d 0xb2c007421d854a 0x88e154800e843f))) (q (q (w 0x3a112c235001d 0x22c007418b8316 0x89e11b800e8117 0x3a116c233001d) (w 0xb24007422f8532 0x8ce163800e8463 0x3a11ac29d001d 0x205c00740c5818a)) (q (w 0x8ee425800e846f 0x3a0a8c151001d 0x233c007423d93ce 0x33e067800e8483) (w 0x3a071c0e3001d 0x3b400740e781ce 0x91e0fd893881db 0x3a124c2b5001d))))))) (q (q (q (q (q (q (w 0x2a4c007424b849a 0x93e54c800e849b 0x3a078c0f1001d 0x7ec56542539452) (w 0x966555800e84ab 0x3a08cc119001d 0x2cdc007411d823a 0x9865af800e84bb)) (q (w 0x3a091c123001d 0x4ec0074127824e 0x52e0a5800e8277 0x3a133cb1d001d) (w 0x26cc007414f829e 0x9fe346800e84d7 0x3a0adc15b001d 0x594007415f82be))) (q (q (w 0xa0e2e7800e82cb 0x3a142c9f5001d 0x59c00742878ba2 0xa26160800e82cf) (w 0x3a0bec17d001d 0x27f400740b18162 0x2b6056800e851b 0x3a147c667001d)) (q (w 0x23e4007429188b6 0x61e0c3800e8527 0x3a14ac1fb0d75 0x1af4007418d831a) (w 0x64e0c9800e852f 0x3a110c221001d 0x68400741038206 0x37e06f800e8343)))) (q (q (q (w 0x3a0d2c1a5001d 0x6c0074147828e 0x8e011800e8037 0x3a0a4c149001d) (w 0x26fc007407180e2 0x6c60d8800e8533 0x3a0c4c1fb0311 0x6cc0074137826e)) (q (w 0xa7616b800e8367 0x3a0dac1b5001d 0x211c007429f957e 0x426084800e8547) (w 0x157a051c1fb0145 0x66c00742a583f6 0xa9e167800e8337 0x3a154c671001d))) (q (q (w 0x7ec03d40f381e6 0x3e098800e80f7 0x4f201dc1fb0075 0x196436740c7818e) (w 0xfa42b641318e1e 0x27e064809f0142 0xa64050c249018d 0x1bcc1ab872c83f7)) (q (w 0x12142e042498eda 0x12343e68b93142e 0xa4e07d821f0526 0x18cc02d8b670529) (w 0x170c06880bb0df2 0x1474388829b0c7a 0x72419385090a36 0x1f342d383d10e86))))) (q (q (q (q (w 0x170c300829b0cf6 0x1c4205dc6b90d22 0xf443a181c98c8a 0x5dc3b580bb01c2) (w 0x1dc42e186010526 0x2ee0b780110eb6 0x6c410683e70441 0x1dac21087788527)) (q (w 0xab635c8691052b 0xc9c18a80e10391 0x2403e8771055a 0x18041e887430162) (w 0x5dc008816f0b86 0xcda058c0bb0116 0x1d0c220871101a2 0x67e05f819e8177))) (q (q (w 0x4405883d10175 0x4600883d08163 0x1c44300891300e1 0x2c400887430b86) (w 0x2c62cf801a8023 0x2ee058804f0eb5 0x22c0e4c59f0801 0x9d2156c04f000a)) (q (w 0x8d418182af88d2 0x62c15680e10426 0x922158c04f010e 0xac415680fb01d2) (w 0x1d6c1a281770ee2 0x2ee008816f0176 0x3a610884fb0b85 0x1404381c901c2)))) (q (q (q (w 0xd143ad804f0006 0x5bc00880bb00c6 0x2ee025821c8023 0xe3c22e8393015d) (w 0x652057c2fd07ba 0x2bc2a4416f95be 0x217c18a833905d2 0x1a6439940af80fa)) (q (w 0x6563a187110ec6 0xd2456f852108bd 0x2141048489027a 0x13fc17f41c98116) (w 0xf741c984bb085e 0x64417e82e9071e 0x1f442f854900fa 0x2520c8c75b0022))) (q (q (w 0x16403086e1149a 0xde4094873303d6 0x1b8204ac5c30c02 0x185c239808d0c22) (w 0x193c1b681ad0df2 0x15f42b383e90266 0x6437885bb0796 0x2c8c28b80b3085a)) (q (w 0x5dc1d48105100e 0x1a9c14d867b0c7a 0x25417c83090b0e 0x15c31582e50a92) (w 0x8d40c881370912 0x22c07e8009010a 0x17ec00880e101f6 0x3842e186010a52)))))) (q (q (q (q (q (w 0x15e2fd81828033 0x4409b8019027a 0x3f400485c30c02 0x15a00cc0e10116) (w 0x4a202bc5c30c02 0x29bc046c1e9095e 0x4409b801900ae 0x240c885c30c02)) (q (w 0x214070808b01fa 0xba200cc0bb0eb6 0x1f4417885f113e 0x25637a819480af) (w 0xf9c1ef800900ae 0x22c00882210796 0x21426a801907a2 0xf7c19d89268167))) (q (q (w 0xf440b78057027a 0xea42d880dc80af 0x3761ec813d15be 0x12840f4819f14dd) (w 0x6541e5892701ba 0x3ec11a83d10e86 0x101c334829b0cf6 0x2cc07e800900ae)) (q (w 0x4dc26a80190116 0x1c2202bc0850022 0x170c30080570c8a 0xf443a180b301c2) (w 0xe0c0d740198032 0x15241b7842d070e 0x94c11d8813033a 0x6c44f980b5040a)))) (q (q (q (w 0x8bc109808b0022 0x84c05780850032 0x1da02bc0110032 0x40203bc7550fbe) (w 0x204c1e585870d4e 0x2140bb807700ae 0x6410982170116 0xf441e5809480af)) (q (w 0x8340a5816f1026 0x64109822f00ae 0x6600880850116 0x88c155825f030d) (w 0x44c04c4057842a 0x51a03bc2d3022a 0x5ac03b8a4d090e 0x67409e823b0452))) (q (q (w 0xa5c14c88d3016a 0x1b5a03bc10902b6 0x1e4300872911ca 0x3ec08e81e90b86) (w 0x5f402b807701c2 0x64008813709ae 0x190c16d407780ba 0x1a04250875a812b)) (q (w 0x9741e88743012a 0x61c0f581e915be 0x85411182ab01f6 0x93c230826a812b) (w 0x3ac04481a116e6 0x89c0ce813d0452 0x17403b8095040e 0x1de00c8011026e))))) (q (q (q (q (w 0x118c0aa83850371 0x2d40ce813d018e 0xa5c01f82990446 0x1f8c0464095826e) (w 0x4740048191080e 0x25407080ff01fa 0x1de03b80190022 0x24023847f0481)) (q (w 0x4f411489850112 0x15c1038227033a 0x4409b801900ee 0x1d7401687348033) (w 0x63426b81b4805b 0x15e042815f04fe 0x24011808704e9 0x85412e82d30496))) (q (q (w 0x3f408e8745049a 0x484142805701fe 0x63c5914023810a 0x4f439b8adf00af) (w 0x18c0c5829f04b2 0x29ba03bc0330162 0x62c03b80570e6e 0x64008802300c6)) (q (w 0x2c409182ab04be 0x94c20040578032 0x122404581c90692 0x1dc147822880ef) (w 0x1de01180db0b3e 0x29bc06c873704e9 0x167c200822d0506 0x1dc011818b0116)))) (q (q (q (w 0x24c10e402380e2 0x7ac3a28adf049a 0x4402b83450046 0x2c400440238032) (w 0x21c2fd8b2280af 0x180407080eb0362 0x6401180fd0b86 0x9dc181827480ef)) (q (w 0x8c07080c10576 0x2b7c3a2824d03d6 0xaa400c801100ee 0x6403b8adf0e8a) (w 0x2244377408d8022 0x2661558214812b 0x23401680790129 0x1dc0f581e90b3e))) (q (q (w 0x3fc07e805701f6 0x4600c80110046 0x8bc00cc2050b21 0x5240c580238176) (w 0x1ebc0d4402d8362 0x33c016805780fa 0x18c29480110292 0x1ccc5b6874e805b)) (q (w 0x19cc10f875b0df2 0x6c203bc76b080e 0x1dc10e818b0032 0xb406784d701da) (w 0x140fe40198022 0x1dc10e818b0032 0xb406784d701da 0x6fa00cc0710022)))))))) (q (q (q (q (q (q (w 0x6626b8019034a 0xb638582a10e25 0x43a00cc01900e1 0xaac10f86f908da) (w 0x1914221841e80ef 0x1b843a184d901a2 0x6cc0a5819f05fa 0x19ec33482eb00ee)) (q (w 0xa6c203880f0c02 0x63c388874f0b86 0x1d6c04280df0ee2 0x4f203cc0190022) (w 0x240cb82310112 0x1e40a882990432 0xbfa03cc01901be 0xf401584a306b2))) (q (q (w 0x1c440dd87330e9e 0x180433d865d0ee2 0x170c14d84070ed6 0x1d6c04280790022) (w 0xbac022402b80e2 0x1d3c407864501a2 0x1dc40c78711052a 0x37c00c83d10e86)) (q (w 0x19a42e1860102ee 0xac35c8691080e 0x282022c0850022 0x54414c800900fa) (w 0x6406f804500f3 0xa6c33d80508033 0x1d6c00c80110056 0x3c17585ac8033)))) (q (q (q (w 0x1c443b582ff101e 0x384008818f0ec6 0x21400c821301be 0xf443228742801f) (w 0x5a400c402b8e1e 0x1c0a007c063001e 0x11638587070da2 0x1d843a686d10e5d)) (q (w 0x22641880ec80a3 0x33401e809f00f5 0x1ccc07a874f05fe 0x3843b587710e22) (w 0x101c32e85c30c02 0x161c35386b90d22 0x6400784d70112 0xa9c413408d8022))) (q (q (w 0x2342e186010e22 0x128c01e8358812b 0x6ec399874f05fe 0x19ec32e802b0e22) (w 0xa6c203876b0c02 0x254046800f0b86 0x3e008801901c2 0x3c00c83ed0e11)) (q (w 0x90c0688130801f 0x2d2200cc05903ce 0x101c17f867315a6 0x33c076402b8e86) (w 0xbdc03d403d8112 0x2365b286f080f7 0xa9a04ac2cd0e4d 0x2863a185c30c02))))) (q (q (q (q (w 0x28201ec4d70079 0x804388803d07a2 0x28f41c640a18022 0x1bac36f83270a2e) (w 0x3d43b58a5f00ee 0x37c0bb818f0ec6 0x28400880630e9e 0x4f4104814a815f)) (q (w 0x16407081e102de 0x3441e8824305fe 0x2bc1e887430e22 0x28409b80df0022) (w 0x1baa057c75b001e 0x1dac0bb864b1322 0x63c031877901ea 0x4405080af0e9e))) (q (q (w 0x226c1f8864c8167 0xe3428f83270bbe 0x1844188839307f2 0x19e4325835d0742) (w 0x1de444c86e10ed6 0x190c35b818f0e9e 0x3c03785c30536 0x2cc00880a1015e)) (q (w 0x1daa037c75b0e22 0x1ea057c5170386 0xcac1ed802f01ea 0x170c30087330ed6) (w 0x1ee3a786b90d22 0x5dc372821f01c5 0x1c34381804516da 0x101c339874f00f6)))) (q (q (q (w 0x1bc00886b90d22 0x18406b40458142 0x7a43a787330dc2 0x170c300800f008a) (w 0x872022c06f0022 0x1cc070821700ee 0x170c30080d10c8a 0x1cc0f484ae80e7)) (q (w 0x18043a78711131e 0x1141e887430b86 0x3e037800f0022 0x11241f883971695) (w 0xbc1ed839f0952 0x1ccc3b586790c96 0x18043a787791132 0x19cc14d867b0b86))) (q (q (w 0x440078711080e 0x3e3ad80a100de 0x3b404480030001 0xa32022c08500c6) (w 0x69412e80d500b2 0xf4c39c406f89ae 0x1d7437d859f03ba 0x1bbc155806f02fa)) (q (w 0x4ec14f8261042a 0x21400780b102fe 0x1be008874709ae 0x3b404488370211) (w 0x4426b804500de 0x1160078345001e 0x18c045818f063d 0x3c00880450162)))))) (q (q (q (q (q (w 0x1c4043826080c7 0x2db40bb86f90422 0x1d3c399876b0da2 0x101c339818f0ec6) (w 0x3c00886b90d22 0xd143ad8063008a 0x1acc1c7400f801e 0x116267801183ea)) (q (w 0x18e09e82310231 0x10b402c80bd0485 0x1f2443982f3071e 0xf9415182910a4e) (w 0x1c40d88549001e 0x1043e4845c80df 0xc5429382fd071e 0x3c037807d0a92))) (q (q (w 0x6c41f288128083 0x2fc443406f810a 0x204262847d13f6 0x5941f28291027a) (w 0xa640848a0d0512 0x33c037803f052e 0x10426b800f0a92 0x12042fc845e807f)) (q (w 0x3c1ee81bf00df 0xa5c04284011026 0xfc0028041019e 0x2a4060802880e7) (w 0x2284453831d064a 0x1cc2c98a4910e6 0x62c2158423084e 0x100440983dd00de)))) (q (q (q (w 0x1414b80cf010a 0xa60078041007e 0xfe08389a705d1 0xfa020c47d00cd) (w 0xf441498ae500fa 0xcc02e807909aa 0x4b201fc00f0082 0xa72020c24f08c2)) (q (w 0x6740a381a50812 0x68400f8229037a 0x56c14c838b0082 0x3c042810902be) (w 0x1060458292803f 0x1354020847f0445 0x7ea02ec029003e 0x1742318047808e))) (q (q (w 0x135402081510012 0x130a02ec029003e 0x2ea033c45f0bca 0x174001881308fe) (w 0xe014803f003e 0x16d426181250a91 0x6740aa8aa4803f 0xa64350801f034a)) (q (w 0x4240ad85150512 0x7e26b8085007a 0x8a014c22f0b21 0x3c0c58003003e) (w 0x231417987ca807b 0xfe1d8810d0c92 0x6c403e82fd0099 0x7c2a4803f007a))))) (q (q (q (w 0x221a01ec00f0006 0x4f40ce842d060a 0x2ec10280b513e6 0x8c086854910fa) (w 0x62c007801f0362 0x19ac0fe40238116 0x63c0c1403f8176 0x1760c58259027a)) (q (w 0x19ac34a80af0b71 0x8c002803f00ba 0x3c001801f007a 0x6fa011c18b02ee) (w 0xa843a5403d803e 0x35201fc7490ea2 0x8c01e405d80b2 0x14fa01ec003001e))) (q (q (w 0x39c2ad890f084a 0x6dc03e80910152 0x7c01e83b1006e 0x8c0c5800f0006) (w 0x1be3688916807b 0x2044537816d1645 0x14a403cc18f00e7 0xfe01f874c80f7)) (q (w 0x1dac0e1806f00a1 0x1a440bb808d007e 0xf403d801f0d72 0xc00f818b0046) (w 0x1f801e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8486484159240810315873),(1,1035948323033530414),(7,15436873774),(8,7261726632733512488302100442046562),(9,238047489024014),(12,72543186948658019338518574),(13,117661637206151),(14,14161666199),(15,8486322023057155055662),(16,385041),(18,1058469619772219438),(19,8389001261),(20,626470204061466269696270884979),(21,8043744286520898043930),(22,623991299749592318643716669482),(23,157235464822791),(24,307043890308155370335036063782),(25,14698537099),(27,76171219020333937753448590),(28,454634856566628982002629350537089295466510),(29,3911173644627768205335),(31,623994323983120710564492034090),(32,68312389252331040823722030),(33,9298240006267967594703),(34,59488064575352934304170806822050816103),(35,914324193180475438),(36,11437499269896189689875),(37,1548470),(38,8634058125027579355278),(39,1080990366688133217),(42,123705595404377),(43,70730204160213833235882030),(45,175929444196393),(46,9597313053),(49,1139509673046728750),(51,579423948580465091055545696394),(56,126455246962734),(57,623994626214575591135867158574),(58,463918595677175822),(59,139100905283675),(60,76171219020333934464827438),(62,113809051148334),(63,648596970684858415),(65,698121170335785047),(66,15771983918),(67,100616522227758),(68,8670987648019868114990),(69,11476754478),(70,623994323983120703967422169130),(71,594265928653931297529482231855),(72,94019452526638),(73,1548336),(74,69521278336061516351725590),(75,14020088508102268911645),(76,11946770493),(79,111834272426507672301527059),(81,130870426222775820641026054),(84,97318255845422),(86,12617703571),(87,71637488924341049559506986),(88,13893034119),(92,50033081049117),(93,12215271578),(95,97318121644078),(96,97318256042030),(98,113811265773614),(101,932341891030196270),(105,1058466322848104590),(106,6107144206),(116,93469628809242),(119,20771337609745171374369273957776424987),(120,61057469068393686743040046),(121,139100503122067),(122,128658296430691),(123,10537361547),(124,517972787999858726),(126,14698111123),(127,14698111115),(129,139103321907373),(131,123709286916303),(132,129202952192046),(133,61484056214734356912435675570136080428),(134,1139543211977056371),(136,792726452680319022),(139,56826155070416369027793036),(141,76473450479735144071774323),(143,932338592696590382),(144,1085468126920122414),(145,846777345595457582),(147,57128497300358411217584175),(148,19193348110),(149,19193315342),(154,222104838832168),(160,31131758528153741401669642),(165,846769099258085422),(166,157233317101585),(167,1053940179675463727),(169,1490967),(171,70730646913613844368941103),(174,1540350933690376280),(175,129204562903086),(179,1053945678844493871),(184,9335137998015014060238),(185,15503638554),(188,7583948847),(193,1085460428459401262),(194,1515580),(196,1342132619454013450),(197,11611234350),(201,132506923581613),(204,7583686670),(205,1139543212648317067),(206,132503232192558),(207,92918464438318),(209,138553499271261),(216,94018043166766),(217,846761401334513710),(219,72846414743955678869184710),(223,9298240005718479822963),(226,1135037413930401981),(227,5301985306),(233,47834259308566),(237,12282405043),(239,4612194984565754224687),(240,579425459663930110096941596806),(241,91280651690958685013925930),(242,76473598062698233685508211),(248,851206721006551054),(251,623992510446709197962950139942),(256,15772278830),(257,30239791308823),(259,12148170866),(260,16980091061),(261,12685058205),(265,12013887643),(266,12617924778),(268,12617859226),(270,12617924762),(273,11946770586),(274,12282388594),(277,932356183070220359),(278,12282388627),(279,12685041835),(281,12684992669),(282,12684976283),(283,12416622746),(284,12765664863547799822362),(286,12617859219),(289,180238),(291,168229104672791),(294,100617327837352),(296,9335115471219240435867),(297,120410080772243),(298,91284894117780385517895718),(300,139100369076378),(307,1135006074090520730),(308,93693817303194937204064271),(309,129207784521867),(319,100616723710066),(320,58830448975883),(321,1053962723153600659),(323,12684951709),(325,1918682085887265816582),(330,13356577745122257092650),(333,413),(334,123709756686493),(335,100617327558790),(338,513458190034591791),(343,42041703724415605532874568126184996979),(349,458800),(351,1085491217066860689),(365,21475328048),(366,21475295280),(376,76473192180282668304949362),(378,450608),(379,6107512851),(383,213014),(394,986402131404865678),(396,72846414757473075492151464),(397,579422739617679909790434885779),(418,1499250),(419,995415378242396298),(430,1711543788650594357),(435,491576),(444,491568),(447,1139543212648005808),(465,111829881547431942942285874),(468,1139543212715114672),(469,1288158700742762647),(470,1914056233065988110),(471,1139540460714754163),(477,76473450479738995181224081),(488,1761394),(493,157236270325771),(500,8634112154473641828406),(502,1269815),(506,112443752373284640605503538),(512,579422134970316159343226077299),(515,428),(517,7583760431),(520,70730646931632084994351118),(550,1558296054712582170),(553,8486430115488344629263),(567,1558314196654506013),(585,1657386792527724592),(598,157236001890351),(599,13825605647),(600,5301985302),(606,1585335794821455960),(610,1139534415481421978),(619,15436898419),(622,1490992),(631,16106618927),(635,1837530227665338408),(636,16107618351),(695,130307833176253),(698,9335133493865563725938),(699,1139540462862499955),(707,420),(709,579422437386274564424498511987),(711,1139543209493766259),(712,76473413581726354863652979),(726,517972787932479526),(731,69521278372141445091123346),(737,432),(738,6510313552),(740,1441220607818981405),(746,8486466158039661658246),(749,222652312666118),(750,224851335921670),(752,3449143),(758,26391433527334),(765,19194306586),(767,463901001410535438),(768,3547423),(772,222654258888719),(775,164380478373928),(781,463901001343385614),(783,3547439),(790,3547447),(795,13208332681418425950255),(801,3547457),(802,157236001693722),(804,8892344074404871397580),(814,3514703),(820,3514711),(822,13356005721448725102666),(825,3514715),(830,3514721),(831,50583642456090),(833,416),(834,3449191),(835,3481959),(840,3481963),(851,3449203),(855,175931524612143),(860,424),(864,8080637785666051260531),(870,70729761325728686972256298),(879,517973337956999210),(885,58830449360938),(894,14362787854),(920,14362787983),(923,100616656707630),(930,132503030833198),(957,1085481322938507406),(977,11142297321521979711530),(979,175929444204591),(987,846853145309220564801958363154),(988,1139543212648317130),(997,139103322218696),(999,3481903),(1009,3514655),(1033,8634062630277010899082),(1038,1918659564040838266886),(1039,32340684347767820887670790),(1042,9664061455),(1047,132505379938511),(1051,129207784038539),(1052,1139543212648317098),(1069,3416427),(1075,1085491220020134095),(1081,123709890977992),(1091,8892344070006086434985),(1094,819734300642893839),(1099,8892344074404670046384),(1100,138553095626845),(1106,517964540790104090),(1109,12765709902292852490266),(1121,8486466158589753508040),(1128,1396163716999209010),(1135,9298244509318241714380),(1152,1499222),(1153,34759974995184208725999622),(1157,175929444237359),(1159,1049465171377447046),(1174,132506990485703),(1175,1819522973028483112),(1200,7583793199),(1202,1085496717980852429),(1211,4888640139939974774716667598012592),(1215,1139540463198101692),(1218,96768432914478),(1221,96766553079847),(1223,157236001693710),(1239,119311374647501),(1244,222657211752454),(1246,222104838873135),(1285,1035947225669755014),(1287,113259361722383),(1291,1080994218401956011),(1321,1058466322915647630),(1323,76171219020333935337275560),(1327,8634058125027780444298),(1329,927841582420713487),(1335,76171219020333934464827560),(1337,9298194954321929101383),(1362,1085495068646301872),(1368,8744770118516458758344),(1372,126456051392551),(1373,1085481323140030609),(1377,6125438744705404038538038238920710),(1385,12765664862997775466522),(1391,132503030800430),(1394,8486515704233438339277),(1398,307042983687456023622700843014),(1416,123323641973908741550309414),(1425,96768164479022),(1432,1491001),(1476,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2533975 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x7c011c04b0431 0x15c39881e0803f 0xf6045808507a2 0xf2028c0f10d99) (w 0xbc201ec01f0006 0x2a452f87cb087e 0x15d40458003007a 0x7c00783d1010a)) (q (w 0x12e02581b2807b 0x1c4202bc20704b1 0x4443a18059131e 0x12c20387e307a2) (w 0x62c00f8057027a 0xf4425786fc8097 0x4f401e804b017e 0xf60c5801f00ae))) (q (q (w 0xf443a1801903c1 0x22c00f81b30556 0xa5200cc003010a 0x177433087b7088e) (w 0x263c0e98035014a 0x19a43f180d10c8a 0x1dc435c8691080e 0xbf43a18711006b)) (q (w 0x2c03e804d05d6 0xf40bb801f0032 0x1cca00cc0850006 0xbe06880a3005e) (w 0x263c01780591315 0x1c1c0288712805f 0x13600f83d08097 0xba028cb3111a1)))) (q (q (q (w 0x1d0c2e184070fc6 0x7c02687710096 0x641a6803d02ee 0x12e04580850006) (w 0x24ba026c0930365 0x16c16d82bb04f2 0xd404a8a731372 0x1d0c3b880d10c8a)) (q (w 0x1c44026800b07a2 0x1f8c00c804b03d6 0xf414d84070c7a 0x2140bb801f0006) (w 0x2a9427e89768033 0x1f8c0178710806b 0xf443a184070b86 0x4f456f803515be))) (q (q (w 0x62c042800300ae 0x7c007801907a2 0xbe39880728007 0x7ac56f80930295) (w 0x641e88003005e 0x8c00f80850316 0x1c34016870e8007 0x3840a982fe8033)) (q (w 0x16459140038006 0xa7c26b8836803f 0x94084815f04fe 0x8e0428003001e) (w 0x9407e80ff0011 0x960118003001e 0x9404484d70689 0x8e01182010006))))) (q (q (q (q (w 0x74012c18504e9 0x3c143829d0e6e 0xcc14f81230556 0x15da00ec0030162) (w 0xb624084c507c2 0xe3c18d83170985 0x24408382e9062a 0x2b9405b827507c2)) (q (w 0xa7c11181b10b3e 0x95c11b800f0066 0xbe00180b10246 0x9cc00fc01f0255) (w 0x7ac001802f017a 0xaac016826706f2 0x3c5728a170246 0x6c42cf84070fc6))) (q (q (w 0x2c4019829f0446 0x8c00e8003068a 0x1cdc06586e0803b 0xde40f581ff027a) (w 0x1dc4155820b0466 0xb600180b10246 0x16409580bd0049 0x2c4045822f03c2)) (q (w 0x9615584070fc6 0x94111811f053d 0x82409e859f0e6e 0x74011800f0206) (w 0x9600180b10246 0x167c01f805d03c1 0x31414f822302ee 0x9437c837903d6)))) (q (q (q (w 0x8c05881230556 0xb40018345003a 0xf8456f8886803b 0x96262820900c6) (w 0xdc0e280a90ab5 0x88c57281b1004a 0xcc091829f0b3e 0x3c1d880030162)) (q (w 0xb62cf8002804b 0x78448780a90ab9 0xc058808b005a 0xbe00783b1036e) (w 0x1d1401ac24d0445 0xbc09083190aba 0x3c1d88003004a 0x26ba00ec023003a))) (q (q (w 0x117c033834907fe 0x204c016800f0902 0x10fc03340258116 0x25c3b5402f90e6) (w 0x162c232874303ee 0xa1c37c802f05c6 0x9dc13a813f0e6e 0x1adc3b8800f06ce)) (q (w 0xa0c14f802d0536 0x22c40981b107c2 0x9400181230556 0x8c00e84d50082) (w 0x142008344804b 0xb4001808b004a 0x1002002c023003a 0x88c11686c1008e)))))) (q (q (q (q (q (w 0x74016800504fe 0x892002c0030046 0x7a012c1db0052 0x9dc0f58275017a) (w 0x101c3f1836706f2 0xaac09e8737003f 0x94014c21d04b2 0x960c580230006)) (q (w 0x4d406a806b0bb5 0x4f4143823f0df2 0xde439b816103f2 0x1dc41ed801f06ce) (w 0x23420387e30316 0xd141558177007e 0x6c4043801e805f 0x874155802f0136))) (q (q (w 0xe74208402f8006 0x94017403780c2 0xbe011801d000a 0x93414f819f0dc1) (w 0xd140468037005e 0x62c0458025005a 0x1dc4011801d02ee 0x1603880050006)) (q (w 0xa200ec1030069 0x154c0f240258316 0x5c24781750b76 0x9c41d488870306) (w 0x8bc126829f04da 0x43401281db033a 0xc0078005068a 0x29ba00bc08b0316)))) (q (q (q (w 0x960c587370182 0x7e00f82ab0439 0x7c0ed819d00f1 0x140c58017004a) (w 0x295a00bc0230006 0x864155837903d6 0x8c00b8121003a 0x16001800f000a)) (q (w 0x167c17182e71561 0x8c001897f0a7a 0x3c00282350316 0x78404882ae802f) (w 0x2c40d8859f0156 0x22c0c580230006 0x5c00282350426 0xc244818724803b))) (q (q (w 0x1f2c11c844d0cfe 0x7e203867308ca 0x1f8c094800d05fd 0x16f400f800d880e) (w 0x742cf874f015e 0x8c001817701c2 0x5c0078005046a 0xb7200bc003068a)) (q (w 0x9d413b8b2303d6 0xbfc02c80bd003b 0x8c0df401f8252 0x5e0018345002e) (w 0x96c2c685b1112d 0x4f40d883a9014e 0x1cdc04380c104de 0xbfc02c80bd003a))))) (q (q (q (q (w 0x170c3f186430252 0x62c070810d080e 0x5c1a282350426 0x3e0018005001e) (w 0x190c20387e3003d 0x1410980e10b86 0x8c00b800f004a 0x17ec4c2400f8006)) (q (w 0x101c3f1837903d6 0x3c00280e10132 0x38413880e8802f 0xc00b8005001e) (w 0x1d0c02887108007 0x85c2e1862d0b36 0xa002c0030176 0x167400280e102e6))) (q (q (w 0x1627c80038006 0x7cc5c4845303a9 0x90c01d8128801f 0x763078254802f) (w 0x7e0d5860f0311 0xaf43a489b90269 0x80c3b2804305fe 0x25842f687a3001e)) (q (w 0x102c13c863d00b6 0xa6c0f9819900d2 0x992007c6b90f9e 0xeea011c21b04f2) (w 0x18f40f586af0236 0x135c001829b06f2 0x1429583af0556 0xa60618242804b)))) (q (q (q (w 0x16b2016cab90005 0x207a017c76b0062 0x5c04f80cd03de 0x101c3f182430bfe) (w 0x161c2f080230d4e 0x69c07a810a806b 0xd40e682bb06f2 0x1ae43438543005e)) (q (w 0xb43b185870d4e 0x4a016c0030b46 0x1c42017c1d10396 0x14012802d805a) (w 0x5141aa8aec804b 0x1f3c0ec86df0dd6 0x1f8c00b40358d72 0x26f40134017880e))) (q (q (w 0xc9c17b8609103a 0x34c1da874f071a 0x1ccc370802302b2 0x1b4032805f027a) (w 0x1de400b805900d2 0x140401280030286 0x178400284d70326 0x9638887630b0e)) (q (w 0x58c0c085dd1621 0x17fc30d809f019a 0x13842c386a70486 0x9e35c86870286) (w 0x164036877b0e65 0x18dc01386e105d6 0x150c07a876b0042 0xc3b186b90d0e))))))) (q (q (q (q (q (q (w 0x9600280250e22 0xc3c0b185dd09ed 0x16b407c81d7002a 0x22341da8044804f) (w 0x17b201bc05914c6 0xeb435c403b8286 0x9ec15e801c807b 0x1f3c0a182bb06f2)) (q (w 0xc28087790d72 0xfe0648048803b 0x740f781ed103a 0x8fc00b806900ca) (w 0x17840a18501004a 0x5e00187630b0e 0xdfc0bb81eb0075 0x1d8c00b82091072))) (q (q (w 0x1401284d70006 0x7630a8254802f 0x182200bc0170e21 0x26f401481cf007e) (w 0x1784012823f05ea 0x502014c0030b0e 0x90c0c0817b013e 0x1ae43e7803d03ae)) (q (w 0xda01dc5870d4e 0xde38686b90d0e 0x8fc01381ed0281 0xec04f82810a86) (w 0x8fc01b82430252 0x1ae43e784070fc6 0xfa438585870d4e 0xbc2d640378e1a)))) (q (q (q (w 0xe3c19382eb0a16 0x298c44683b5071a 0x170c11f803b00b2 0xfa438586b90d22) (w 0x54272402f8e1a 0x27c14085db0282 0x101c3f182430252 0x161c35386b90d0e)) (q (w 0x73401884e4802b 0x7b44de8015039e 0x1c3401b85a3005e 0x1a1c014870b07d2) (w 0xc00280170d72 0xfb4002c025047e 0x11943248708802b 0xc9c226802b1156))) (q (q (w 0x164529838d0e0e 0x19cc4b283b50252 0x101c38186cf0fc6 0x5438981c70042) (w 0x1407084d70006 0x16c15c801e802f 0x1d844b081df001e 0xa6c31e85010eca)) (q (w 0xaf40f9801c801f 0x1de427787710c12 0x32435c87cf0a02 0x101c3f1812905fe) (w 0x3c001814301c2 0x38426b812900ca 0x5c20387e3000a 0xf2007c7110006))))) (q (q (q (q (w 0x20bc496838f00b2 0xd1c20681eb05d2 0x16e41bf845506c6 0x1ee40bb82350b7a) (w 0xc41c852b0336 0x98c561401789ae 0x242c0f9805b04f2 0x2b0a00ec7610f4e)) (q (w 0x13bc01181f300b6 0x3400e81430ee2 0x1ae43e7829b0c7a 0xbfc06485870bc2) (w 0x384001800f002e 0x8d4128400d800a 0x5c441c852b0f72 0x360068710801f))) (q (q (w 0x2584123824507e9 0x1a9c14d863d0f4e 0xb438740178b0e 0x1aac31283e9002e) (w 0x1a9c17f809f0c12 0x1407081290b0e 0x3400185c30c02 0x139200bc5a3002a)) (q (w 0x73424983270456 0x6428c866d03a2 0x1a1414d869f0e1e 0xfa4341885b0b0e) (w 0x1c4c02c870d0e16 0x641da80108033 0x1b3c3818059002e 0x1c2c0a681c70252)))) (q (q (q (w 0x1804342801507d2 0x3407085c30b0e 0x9a2002c003000a 0x9f42e184dd0c5a) (w 0x166c3a180d10486 0x163888003000a 0x167c002400d8b3a 0xc0bc87328023)) (q (w 0x167c256873e802b 0x1cbc20387e30006 0x9a00ac005002a 0x133c14080350396) (w 0x5e2e1861f013a 0x1ee4480832700e9 0x1b426b87790ec6 0x93412c40198006))) (q (q (w 0x283c0f8401d827a 0x7409c820f075e 0x5c408d817703d6 0x1cd441c800f0a56) (w 0x5400281930032 0x3e001800d09ae 0x1d8c00981ed002d 0x1b40e384b10ed6)) (q (w 0x1ccc00185430b86 0x3e0068015001e 0x240404e82ed0071 0xc03685010882) (w 0xd74005828a802f 0x168c3ad81a30002 0x2e41ed86f9057e 0x1b840f580170e9e)))))) (q (q (q (q (q (w 0x19743f180210026 0xa6c35b8643080e 0x71c3b1809d01c2 0xc2e1806d0962) (w 0x91c1b3400b8e66 0x160415c86250ad2 0x9c0a281410bb6 0x3d4009828103da)) (q (w 0x161c353876b0ec6 0x2742e1861f00da 0x2c39984b1038e 0x14001800d001e) (w 0x53a005c0150a86 0x3e0018033053e 0x78a009c34304d5 0x8540bb8009015a))) (q (q (w 0xa7c00189610556 0x170c30f8771002b 0x5e05884d70026 0x40c0b381db0b21) (w 0x6415584ee8033 0x14c04781168033 0x3dc0038003025e 0x172437c8825002a)) (q (w 0x258402c82ab0ef2 0x1d6c00c86430332 0x5c2e1861f009e 0x2c00687710006) (w 0x1400580b1000a 0x1d3c25e8778800f 0xc4407740158eb6 0x17141e988a50862)))) (q (q (q (w 0x1d6c3a78899002a 0x4f200ac4070cfa 0xed409388c31576 0x2403f80fd04a6) (w 0xc19f83ab0baa 0x5e009801b0326 0x1d3c37c80e515a5 0xc9c00480f30e86)) (q (w 0x167c00d80130f72 0x543a1401389ae 0x1540ae40158ef2 0xf4c370846f0df2) (w 0x1d0c3bc874f0042 0x19cc00980150cd2 0x167c20387e3002e 0xdcc006850109ae))) (q (q (w 0x1c00180050016 0x3c07e80088027 0x163c0b340098066 0x1d3c1d18077042e) (w 0x1dac3a187630eb6 0x2007c5870d4e 0x1d6c0d1874f0106 0x600d800f0e86)) (q (w 0x55c11e85b70431 0x70446f856f092e 0x2a942ab82e310ce 0x6dc48783071416) (w 0x6c00480010762 0x1c00680130022 0x600580050006 0xa94001400587a2))))) (w 0x1d0c59887110002 0x8345000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h15 h31 h32 h55 h59 h60 h61 h76 h79 h95 h96 h97 h123 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3938 u60 60) u76 76) u124 124)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u16 := (R u32 (R u15 (R u12 Z783 12) 15) 32)
  have good : Claims4 f s2533975 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1205,(R u98 Z2148 98),Z3467⟩,⟨(R Z348 u79 79),(R u32 (R u12 Z1411 12) 32),Z2358,Z3764⟩,⟨(R Z665 u79 79),(R Z1793 u97 97),Z2700,Z4034⟩,⟨Z1039,(R Z1984 u55 55),Z2972,Z1039⟩⟩,⟨⟨(R u65 Z127 65),Z1247,Z2198,Z3546⟩,⟨(R u1 Z421 1),(R Z1494 u95 95),(R u63 Z2388 63),Z3829⟩,⟨Z723,(R u98 Z1839 98),Z2767,(R (R Z4063 u60 60) u124 124)⟩,⟨(R Z1074 u81 81),Z2026,(R (R u123 Z3068 123) u124 124),(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1290 18),Z2276,Z3618⟩,⟨(R u15 (R u12 Z517 12) 15),Z1525,Z2479,Z3882⟩,⟨Z924,Z1893,(R Z2805 u114 114),Z4121⟩,⟨(R u82 Z1115 82),Z2056,(R Z3229 u128 128),(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z309 15),Z1344,(R Z2327 u125 125),Z3706⟩,⟨Z618,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2616 u55 55) u59 59),(R (R Z3916 u60 60) u124 124)⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),Z2912,Z4154⟩,⟨(R Z1176 u95 95),Z2097,Z3333,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1215,(R u98 Z2157 98),Z3493⟩,⟨Z395,Z1453,Z2363,Z3793⟩,⟨(R Z670 u79 79),Z1799,(R (R Z2724 u55 55) u61 61),Z4041⟩,⟨(R Z1048 u17 17),(R (R Z2005 u111 111) u119 119),Z2998,(R Z1048 u17 17)⟩⟩,⟨⟨Z139,(R Z1256 u17 17),Z2211,Z3575⟩,⟨(R u65 Z441 65),(R (R Z1499 u95 95) u125 125),(R u63 Z2396 63),Z3847⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1854,(R Z2779 u50 50),Z4105⟩,⟨(R u18 Z1082 18),Z2039,(R Z3198 u61 61),(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R Z2297 u61 61),Z3635⟩,⟨(R u15 Z524 15),Z1535,(R (R Z2485 u111 111) u128 128),Z3886⟩,⟨Z948,(R Z1901 u97 97),Z2875,Z4127⟩,⟨Z1129,Z2060,(R u63 Z3267 63),Z1129⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1366 u31 31) u59 59),Z2331,Z3722⟩,⟨(R u15 Z630 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u123 Z2634 123),Z3949⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z4159⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2114 u97 97),Z3341,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1229 u96 96),Z2166,Z3517⟩,⟨Z401,(R (R Z1469 u31 31) u61 61),Z2368,Z3806⟩,⟨Z700,(R u34 Z1810 34),(R (R Z2748 u119 119) u125 125),(R (R Z4048 u60 60) u124 124)⟩,⟨Z1057,(R (R Z2010 u111 111) u119 119),(R (R Z3015 u114 114) u124 124),Z1057⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1268,Z2224,Z3591⟩,⟨(R u65 Z449 65),(R u32 Z1503 32),(R u63 (R u15 Z2402 15) 63),Z3861⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1872,Z2787,Z4111⟩,⟨(R u18 Z1089 18),Z2045,Z3220,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1323 82),Z2307,Z3665⟩,⟨(R u15 Z531 15),(R Z1547 u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3906⟩,⟨Z961,(R u34 Z1906 34),(R Z2884 u55 55),Z4132⟩,⟨Z1141,Z2074,(R u63 (R u32 Z3274 32) 63),Z1141⟩⟩,⟨⟨Z329,(R u123 Z1382 123),Z2341,Z3737⟩,⟨(R u15 Z634 15),Z1766,Z2653,Z3955⟩,⟨(R u82 Z1009 82),(R u98 Z1950 98),(R u123 Z2942 123),(R (R Z4163 u60 60) u124 124)⟩,⟨(R u32 Z1190 32),(R u34 Z2119 34),Z3397,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1236,(R Z2191 u59 59),Z3538⟩,⟨Z405,Z1478,Z2374,Z3816⟩,⟨Z719,(R u98 Z1828 98),Z2755,Z4055⟩,⟨Z1065,Z2019,(R u127 (R u123 Z3057 123) 127),Z1065⟩⟩,⟨⟨(R u1 Z207 1),(R Z1282 u81 81),(R u12 Z2241 12),Z3602⟩,⟨Z491,(R u32 Z1513 32),(R Z2459 u16 16),Z3874⟩,⟨(R u82 Z907 82),Z1880,Z2799,Z4115⟩,⟨(R u82 Z1108 82),Z2052,(R (R Z3225 u125 125) u128 128),(R u82 Z1108 82)⟩⟩,⟨⟨Z300,(R u82 Z1332 82),(R (R Z2323 u111 111) u125 125),Z3683⟩,⟨(R (R Z561 u76 76) u79 79),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3912⟩,⟨Z970,(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z4138⟩,⟨(R (R Z1155 u31 31) u55 55),Z2083,Z3323,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z336,(R u32 Z1395 32),Z2345,Z3756⟩,⟨Z653,Z1781,Z2679,(R (R Z3959 u60 60) u124 124)⟩,⟨Z1025,Z1971,Z2958,(R (R Z4167 u60 60) u124 124)⟩,⟨(R u32 Z1197 32),(R u34 Z2131 34),Z3462,(R u32 Z1197 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1211,(R u98 Z2151 98),Z3488⟩,⟨(R Z377 u16 16),(R (R (R Z1446 u76 76) u96 96) u124 124),Z2359,Z3765⟩,⟨(R Z666 u79 79),(R Z1794 u97 97),Z2719,Z4038⟩,⟨Z1043,Z1985,(R (R Z2989 u50 50) u60 60),Z1043⟩⟩,⟨⟨(R u65 Z128 65),Z1248,(R u123 Z2199 123),Z3559⟩,⟨(R u1 Z423 1),(R (R Z1495 u95 95) u125 125),(R u63 Z2390 63),Z3830⟩,⟨(R u15 Z735 15),(R u98 Z1840 98),Z2768,Z4064⟩,⟨Z1076,Z2028,Z3177,Z1076⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),Z2283,Z3619⟩,⟨(R u15 (R u12 Z518 12) 15),Z1532,(R (R Z2482 u111 111) u128 128),Z3883⟩,⟨Z935,Z1894,Z2859,(R (R Z4122 u60 60) u124 124)⟩,⟨(R u82 Z1119 82),Z2057,(R u63 Z3235 63),(R u82 Z1119 82)⟩⟩,⟨⟨Z310,Z1349,(R (R Z2328 u111 111) u125 125),Z3718⟩,⟨(R u15 Z621 15),(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3917⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),Z2921,(R (R Z4156 u60 60) u124 124)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2102,Z3335,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1218,(R u98 Z2158 98),Z3495⟩,⟨Z396,Z1455,Z2364,Z3800⟩,⟨Z671,(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61),Z4044⟩,⟨Z1051,(R Z2006 u111 111),Z3001,Z1051⟩⟩,⟨⟨Z173,(R Z1260 u17 17),(R u123 Z2212 123),Z3578⟩,⟨(R u65 Z443 65),Z1500,(R u63 (R u15 Z2398 15) 63),Z3848⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z1866,Z2781,Z4108⟩,⟨(R u18 Z1083 18),Z2040,(R Z3199 u61 61),(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1306 18),(R Z2299 u61 61),Z3639⟩,⟨(R u15 Z525 15),Z1536,(R (R Z2486 u111 111) u128 128),Z3896⟩,⟨Z949,(R Z1903 u97 97),(R Z2880 u55 55),Z4128⟩,⟨Z1130,Z2064,(R u63 (R u32 Z3268 32) 63),Z1130⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1367 u31 31) u59 59),Z2332,Z3724⟩,⟨(R u15 Z631 15),Z1746,(R u123 Z2640 123),Z3950⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),(R (R Z4160 u60 60) u124 124)⟩,⟨Z1182,(R Z2115 u97 97),Z3372,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1230 u96 96),Z2170,Z3521⟩,⟨Z402,(R (R Z1470 u31 31) u61 61),Z2369,Z3809⟩,⟨Z713,(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),Z4049⟩,⟨Z1058,Z2011,(R (R Z3017 u114 114) u124 124),Z1058⟩⟩,⟨⟨Z194,Z1273,Z2228,Z3594⟩,⟨(R u65 Z450 65),(R u32 Z1504 32),Z2435,Z3866⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),(R Z1874 u33 33),Z2788,(R (R Z4112 u60 60) u124 124)⟩,⟨(R u18 Z1094 18),Z2046,Z3222,(R u18 Z1094 18)⟩⟩,⟨⟨Z275,(R u82 Z1325 82),Z2309,Z3670⟩,⟨Z554,(R Z1552 u96 96),Z2525,Z3907⟩,⟨Z962,(R u34 Z1910 34),Z2897,Z4135⟩,⟨(R (R Z1151 u31 31) u55 55),Z2076,Z3317,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z330,(R u123 Z1387 123),Z2342,Z3739⟩,⟨Z650,Z1777,Z2654,Z3956⟩,⟨(R u82 Z1011 82),Z1958,Z2948,Z4164⟩,⟨(R u32 Z1191 32),(R u34 Z2122 34),Z3456,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1239,(R Z2193 u59 59),Z3540⟩,⟨Z406,Z1479,Z2375,Z3817⟩,⟨Z720,(R u98 Z1836 98),Z2756,Z4056⟩,⟨Z1069,Z2020,(R u127 (R u123 Z3061 123) 127),Z1069⟩⟩,⟨⟨(R u1 Z211 1),(R Z1285 u81 81),Z2250,Z3613⟩,⟨(R (R Z509 u66 66) u76 76),(R u32 Z1514 32),(R Z2460 u16 16),Z3875⟩,⟨(R u82 Z910 82),Z1881,(R Z2800 u114 114),Z4118⟩,⟨(R u82 Z1109 82),Z2053,(R (R Z3226 u125 125) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z302 15),Z1337,(R Z2324 u111 111),Z3684⟩,⟨(R (R Z563 u76 76) u79 79),(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2594,Z3913⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),(R (R Z4139 u60 60) u124 124)⟩,⟨Z1156,(R Z2089 u33 33),Z3325,Z1156⟩⟩,⟨⟨Z342,(R u32 Z1399 32),Z2354,Z3758⟩,⟨Z654,Z1789,Z2680,Z3960⟩,⟨Z1027,(R Z1979 u55 55),(R Z2963 u125 125),Z1027⟩,⟨(R u32 Z1199 32),(R u34 Z2132 34),Z3463,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1212,(R u98 Z2152 98),Z3489⟩,⟨(R Z379 u16 16),Z1447,Z2361,Z3787⟩,⟨(R Z667 u79 79),(R Z1795 u97 97),(R (R Z2721 u55 55) u61 61),Z4039⟩,⟨(R Z1044 u17 17),Z1988,(R (R Z2991 u50 50) u60 60),(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),Z1251,(R u123 Z2204 123),Z3560⟩,⟨(R u1 Z424 1),(R (R Z1496 u95 95) u125 125),(R u63 (R u15 Z2392 15) 63),Z3835⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z1841 98),(R Z2776 u50 50),Z4103⟩,⟨(R u18 Z1077 18),Z2029,Z3194,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1299 18),Z2285,Z3620⟩,⟨(R u15 (R u12 Z519 12) 15),Z1533,(R Z2483 u111 111),Z3884⟩,⟨Z936,Z1898,Z2871,Z4123⟩,⟨(R u82 Z1120 82),Z2058,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1363 u31 31) u59 59),Z2329,Z3719⟩,⟨(R u15 Z622 15),(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3944⟩,⟨(R u18 Z984 18),(R u98 Z1937 98),Z2922,Z4157⟩,⟨(R (R Z1179 u95 95) u119 119),Z2103,Z3337,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1224,(R u98 Z2160 98),Z3496⟩,⟨Z399,Z1464,Z2365,Z3801⟩,⟨(R Z694 u16 16),(R u34 Z1801 34),Z2736,Z4045⟩,⟨Z1052,(R (R Z2008 u111 111) u119 119),Z3010,Z1052⟩⟩,⟨⟨Z174,Z1262,(R Z2218 u111 111),Z3579⟩,⟨(R u65 Z446 65),(R u32 Z1501 32),(R u63 Z2399 63),Z3849⟩,⟨(R (R u15 Z750 15) u31 31),Z1867,Z2782,Z4109⟩,⟨(R u18 Z1087 18),Z2042,(R Z3200 u61 61),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),(R Z2300 u61 61),Z3641⟩,⟨(R u15 Z529 15),Z1545,Z2488,Z3900⟩,⟨Z950,(R Z1904 u97 97),(R Z2881 u55 55),Z4129⟩,⟨Z1132,Z2067,(R u63 Z3272 63),Z1132⟩⟩,⟨⟨(R u15 Z320 15),(R u123 Z1371 123),Z2333,Z3733⟩,⟨(R u15 Z632 15),Z1763,(R Z2643 u119 119),Z3951⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61),Z4161⟩,⟨(R u32 Z1184 32),(R Z2116 u97 97),Z3385,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1234 u96 96),Z2174,Z3524⟩,⟨Z403,(R (R Z1471 u31 31) u61 61),Z2370,Z3810⟩,⟨Z717,(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125),Z4053⟩,⟨Z1063,Z2013,(R u127 (R u123 Z3055 123) 127),Z1063⟩⟩,⟨⟨(R u1 Z205 1),Z1274,(R u12 Z2230 12),Z3595⟩,⟨(R u65 Z452 65),Z1510,Z2446,Z3868⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1875 u33 33),Z2793,Z4113⟩,⟨(R u82 Z1103 82),Z2047,Z3223,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1329 82),Z2311,Z3680⟩,⟨(R (R Z559 u76 76) u79 79),(R u32 Z1617 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3908⟩,⟨(R Z966 u81 81),(R u34 Z1911 34),Z2901,Z4136⟩,⟨(R (R Z1153 u31 31) u55 55),Z2077,Z3318,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z332,(R Z1388 u95 95),Z2343,Z3741⟩,⟨Z651,Z1778,(R (R Z2671 u50 50) u60 60),Z3957⟩,⟨Z1021,Z1962,(R u123 Z2952 123),(R (R Z4165 u60 60) u124 124)⟩,⟨Z1192,(R u34 Z2125 34),Z3458,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1242,(R Z2195 u59 59),Z3542⟩,⟨(R u1 Z417 1),Z1481,Z2377,Z3823⟩,⟨Z721,(R u98 Z1837 98),Z2757,Z4059⟩,⟨(R Z1070 u81 81),Z2021,(R u127 (R u123 Z3062 123) 127),(R Z1070 u81 81)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1286 u81 81),Z2254,Z3614⟩,⟨Z512,(R u32 Z1515 32),Z2472,Z3880⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1886,(R Z2802 u114 114),Z4119⟩,⟨(R u82 Z1113 82),Z2054,(R (R Z3227 u125 125) u128 128),(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 Z305 15),Z1341,(R (R Z2325 u111 111) u125 125),Z3686⟩,⟨(R u12 Z568 12),(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2610,Z3914⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),(R (R Z2910 u119 119) u128 128),Z4140⟩,⟨Z1158,Z2091,Z3327,Z1158⟩⟩,⟨⟨Z345,(R u32 (R u12 Z1400 12) 32),Z2356,Z3762⟩,⟨Z663,Z1790,Z2692,Z4030⟩,⟨Z1032,(R Z1982 u55 55),Z2965,Z1032⟩,⟨(R u32 Z1200 32),(R u34 Z2134 34),Z3464,(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1214,(R u98 Z2154 98),Z3491⟩,⟨Z387,Z1452,Z2362,Z3789⟩,⟨(R Z668 u79 79),(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61),Z4040⟩,⟨(R Z1046 u17 17),Z1997,Z2997,(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),Z1254,(R u123 Z2210 123),Z3572⟩,⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),(R u63 Z2394 63),Z3837⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1852,(R Z2778 u50 50),Z4104⟩,⟨(R u18 Z1081 18),Z2031,Z3195,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1302 18),Z2294,Z3632⟩,⟨(R u12 Z522 12),Z1534,(R (R Z2484 u111 111) u128 128),Z3885⟩,⟨(R Z941 u17 17),(R Z1900 u97 97),Z2872,Z4124⟩,⟨(R u82 Z1121 82),Z2059,(R u63 Z3266 63),(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1364 u31 31) u59 59),Z2330,Z3721⟩,⟨Z628,(R u98 Z1739 98),Z2630,Z3945⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61),Z4158⟩,⟨(R (R Z1180 u95 95) u119 119),Z2109,Z3339,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1227,(R u98 Z2161 98),Z3498⟩,⟨Z400,(R Z1468 u31 31),Z2367,Z3803⟩,⟨(R Z695 u16 16),(R u34 Z1802 34),(R (R Z2747 u119 119) u125 125),Z4046⟩,⟨Z1053,(R (R Z2009 u111 111) u119 119),(R (R Z3013 u114 114) u124 124),Z1053⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1267,Z2223,Z3589⟩,⟨(R u65 Z447 65),(R u32 Z1502 32),(R u63 (R u15 Z2401 15) 63),Z3854⟩,⟨Z818,Z1868,Z2783,Z4110⟩,⟨(R u18 Z1088 18),Z2043,(R Z3201 u61 61),(R u18 Z1088 18)⟩⟩,⟨⟨Z244,(R u82 Z1319 82),(R Z2302 u61 61),Z3661⟩,⟨(R u15 Z530 15),Z1546,Z2499,Z3901⟩,⟨Z960,Z1905,(R Z2883 u55 55),(R (R Z4131 u60 60) u124 124)⟩,⟨Z1135,Z2070,(R u63 (R u32 Z3273 32) 63),Z1135⟩⟩,⟨⟨Z323,(R u123 Z1376 123),Z2339,Z3735⟩,⟨(R u15 Z633 15),Z1765,Z2647,Z3952⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R u123 Z2941 123),Z4162⟩,⟨(R u32 Z1187 32),Z2117,Z3395,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1235,Z2179,Z3536⟩,⟨Z404,(R (R Z1473 u31 31) u61 61),Z2371,Z3813⟩,⟨Z718,(R u98 Z1827 98),Z2753,Z4054⟩,⟨Z1064,Z2016,(R u127 (R u123 Z3056 123) 127),Z1064⟩⟩,⟨⟨(R u1 Z206 1),Z1280,(R u12 Z2236 12),Z3596⟩,⟨Z455,(R u32 Z1512 32),(R Z2458 u16 16),Z3873⟩,⟨(R u82 Z906 82),(R Z1877 u33 33),Z2794,Z4114⟩,⟨(R u82 Z1107 82),Z2051,(R (R Z3224 u125 125) u128 128),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1331 82),Z2320,Z3682⟩,⟨(R (R Z560 u76 76) u79 79),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3909⟩,⟨(R Z967 u81 81),(R u34 Z1912 34),(R (R Z2906 u119 119) u128 128),Z4137⟩,⟨(R (R Z1154 u31 31) u55 55),Z2080,Z3321,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z333,Z1394,Z2344,Z3749⟩,⟨Z652,Z1779,(R (R Z2673 u50 50) u60 60),Z3958⟩,⟨Z1023,Z1965,(R u123 Z2954 123),Z4166⟩,⟨(R u32 Z1196 32),(R u34 Z2128 34),Z3460,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1245,(R Z2196 u59 59),Z3543⟩,⟨(R u1 Z420 1),Z1490,(R u63 Z2385 63),Z3826⟩,⟨Z722,(R u98 Z1838 98),Z2762,Z4060⟩,⟨(R Z1072 u81 81),Z2025,(R u127 (R u123 Z3063 123) 127),(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),Z1288,(R (R Z2273 u76 76) u124 124),Z3617⟩,⟨(R u15 (R u12 Z513 12) 15),(R u32 Z1516 32),Z2476,Z3881⟩,⟨Z917,Z1892,(R Z2804 u114 114),Z4120⟩,⟨(R u82 Z1114 82),Z2055,(R Z3228 u125 125),(R u82 Z1114 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1343,(R (R Z2326 u111 111) u125 125),Z3688⟩,⟨(R u12 Z575 12),(R u34 Z1719 34),(R (R Z2615 u55 55) u59 59),Z3915⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R Z2911 u128 128),Z4153⟩,⟨Z1167,Z2096,Z3328,Z1167⟩⟩,⟨⟨(R Z347 u79 79),(R u32 (R u12 Z1406 12) 32),Z2357,Z3763⟩,⟨Z664,Z1791,(R (R Z2697 u114 114) u124 124),(R (R Z4032 u60 60) u124 124)⟩,⟨Z1038,(R Z1983 u55 55),Z2971,Z1038⟩,⟨(R u32 Z1202 32),(R u98 Z2145 98),Z3465,(R u32 Z1202 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
