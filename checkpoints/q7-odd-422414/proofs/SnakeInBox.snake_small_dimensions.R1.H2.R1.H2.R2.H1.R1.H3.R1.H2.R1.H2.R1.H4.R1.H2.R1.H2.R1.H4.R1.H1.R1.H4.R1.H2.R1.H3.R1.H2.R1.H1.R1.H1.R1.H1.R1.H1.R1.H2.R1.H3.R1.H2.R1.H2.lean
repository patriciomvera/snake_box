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
private def s2521806 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342582) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189349391) (lf 132506252353741) (lf 3162371)) (node (node (lf 113811198697611) (lf 1876082) (lf 113811198697611) (lf 113811198697611)) (lf 12685090997) (lf 12765570287955625000986) (lf 3350935)) (node (lf 981870491076804746) (lf 4094107681) (lf 123709823844560) (lf 3342701)) (node (lf 56628540153895) (lf 120410416439435) (lf 62129722695761) (lf 16912449560))) (node (node (node (lf 9597689991) (lf 704579) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 63228026183699) (lf 3375377)) (node (lf 5570224147) (lf 3825655849) (lf 53332555816989) (lf 3359055)) (node (lf 6375563287) (lf 1745101) (lf 2007269) (lf 3342709)) (node (lf 11879653543) (lf 15906480331) (lf 64329148555315) (lf 138548935098396))) (node (node (node (lf 13624254603) (lf 138552290541646) (lf 13624254603) (lf 13624254603)) (lf 132503030800529) (lf 16443416787) (lf 3260709)) (node (lf 3691175955) (lf 103916399648939) (lf 139103053766861) (lf 3211609)) (node (lf 794657) (lf 13826056326) (lf 1630362445917470794) (lf 9663873040)) (node (lf 90068884478223274941366282) (lf 114912858300559) (lf 2007273) (lf 1335398))) (node (node (node (lf 43431850270727) (lf 14630666330) (lf 43431850270727) (lf 43431850270727)) (lf 102816485367955) (lf 53332287348821) (lf 3162419)) (node (lf 6107144219) (lf 4094009373) (lf 6376087639) (lf 3424615)) (node (lf 1400995) (lf 8560262142083443769480) (lf 62129722466349) (lf 138548129792016)) (node (lf 7315234859) (lf 62128917192781) (lf 139104664527037) (lf 11677769774)))) (node (node (node (node (lf 1204363) (lf 113262180548666) (lf 1204363) (lf 1204363)) (lf 1360113478899417102) (lf 123709085524113) (lf 3260675)) (node (node (lf 44533509398543) (lf 16107044966) (lf 44533509398543) (lf 44533509398543)) (lf 16443220149) (lf 121510733373595) (lf 3522881)) (node (lf 103914654638235) (lf 1441222253529727024) (lf 1013430876934635680) (lf 3457393)) (node (lf 56628540137479) (lf 1053955576194228362) (lf 13577380161132188991568) (lf 10469425180))) (node (node (node (lf 13355835527) (lf 16107044931) (lf 13355835527) (lf 13355835527)) (lf 7583703087) (lf 14228807826) (lf 3293467)) (node (lf 14161191059) (lf 11511025036863824265240) (lf 68725987057749) (lf 3490127)) (node (lf 1288081172622131214) (lf 1630279) (lf 1612345848116297766) (lf 3219847)) (node (lf 12416589993) (lf 15906611405) (lf 1666395641519816754) (lf 1335350))) (node (node (node (lf 11476885643) (lf 1876054) (lf 11476885643) (lf 11476885643)) (lf 1080961228892078224) (lf 14564368533) (lf 3309863)) (node (lf 5838659591) (lf 103366643826842) (lf 123709890928797) (lf 3490139)) (node (lf 2214830097) (lf 7047028807) (lf 130307900137643) (lf 9664118800)) (node (lf 129205167038635) (lf 936862535504150670) (lf 16443580601) (lf 16107462768))) (node (node (node (lf 3154239499) (lf 15033221216) (lf 3154239499) (lf 3154239499)) (lf 3825639475) (lf 48934106505241) (lf 3408183)) (node (lf 3959644171) (lf 68723570745373) (lf 778327) (lf 3211625)) (node (lf 1384611) (lf 58829979623499) (lf 132507057873101) (lf 442392)) (node (lf 7315365933) (lf 62128917192721) (lf 139104597409980) (lf 131953073193006)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 97318524510351) (lf 8855378520966094717072) (lf 3350935)) (node (node (lf 97317584773261) (lf 15704408170) (lf 97317584773261) (lf 97317584773261)) (lf 30239992635415) (lf 120960977617050) (lf 3227973)) (node (lf 6936696433977169445004) (lf 581699) (lf 1876069) (lf 3424627)) (node (lf 1384489) (lf 6241755211) (lf 132507057856689) (lf 119857237147676))) (node (node (node (lf 109962438189190) (lf 119860592590926) (lf 109962438189190) (lf 109962438189190)) (lf 7583703081) (lf 6241820755) (lf 3408159)) (node (lf 7748434236364146507923) (lf 33539064487963) (lf 68725987057693) (lf 3293523)) (node (lf 2214830097) (lf 56630687948871) (lf 62129454243913) (lf 3539325)) (node (lf 32438747504683) (lf 44535523139655) (lf 68727329415253) (lf 704547))) (node (node (node (lf 95118293082253) (lf 933974) (lf 95118293082253) (lf 95118293082253)) (lf 63225878454323) (lf 48934106587159) (lf 3326251)) (node (lf 1237126) (lf 1548349) (lf 139103053717661) (lf 3318163)) (node (lf 123705863938193) (lf 14027399367) (lf 1062978719843958954) (lf 119856431841296)) (node (lf 129205167022219) (lf 1712209) (lf 68727329366077) (lf 16912769148))) (node (node (node (lf 5301723143) (lf 138553498501216) (lf 5301723143) (lf 5301723143)) (lf 3825639445) (lf 15101272277) (lf 3522871)) (node (lf 50031738707979) (lf 103916399599773) (lf 106390194929471084095537232) (lf 3391851)) (node (lf 1876137) (lf 58829979607051) (lf 139104396091597) (lf 704536)) (node (lf 15906218155) (lf 132505178595533) (lf 1056863) (lf 548918)))) (node (node (node (node (lf 2617368583) (lf 131953878499386) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 63227623530515) (lf 3547567)) (node (node (lf 1204243) (lf 16912449650) (lf 1204243) (lf 1204243)) (lf 1396146674501730326) (lf 1810525) (lf 3342663)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 958565) (lf 3178869)) (node (lf 3825606697) (lf 5436448781) (lf 132506990739632) (lf 10469818396))) (node (node (node (lf 5033287691) (lf 13825261646) (lf 5033287691) (lf 5033287691)) (lf 97318524493969) (lf 5973385237) (lf 3522847)) (node (lf 47830433718291) (lf 1414163272303001642) (lf 139103322218715) (lf 3424599)) (node (lf 270361) (lf 98530627489893313900199942) (lf 16175145161) (lf 3441023)) (node (lf 58827831894059) (lf 12322848423588720623686) (lf 16980549845) (lf 15033172003))) (node (node (node (lf 1171471) (lf 15369715802) (lf 1171471) (lf 1171471)) (lf 63225610002451) (lf 12617996333166656897046) (lf 3457327)) (node (lf 1269787) (lf 8389107771) (lf 6510338139) (lf 3539297)) (node (lf 352291) (lf 14564335817) (lf 62129722712141) (lf 9664512016)) (node (lf 8633913990596238000266) (lf 62127843434569) (lf 14020102025498824900668) (lf 113261375242286))) (node (node (node (lf 113809185431691) (lf 15705350250) (lf 113809185431691) (lf 113809185431691)) (lf 12416622771) (lf 51133398278171) (lf 3473723)) (node (lf 120407060603019) (lf 139100905906333) (lf 123709890961617) (lf 3539307)) (node (lf 1026919682631073954) (lf 120410416455883) (lf 8855504637150434525356) (lf 835608)) (node (lf 15906349229) (lf 114912858284177) (lf 1056893) (lf 15033172022))))) (node (node (node (node (node (lf 1138823) (lf 16107044918) (lf 1138823) (lf 1138823)) (lf 26941189316623) (lf 123709085556881) (lf 3187075)) (node (node (lf 113811198697607) (lf 16912449637) (lf 113811198697607) (lf 113811198697607)) (lf 12416622741) (lf 12765570287955624935450) (lf 3375425)) (node (lf 1286173) (lf 4094042145) (lf 123709823844512) (lf 3285391)) (node (lf 30239724199943) (lf 129206509461643) (lf 62129722695729) (lf 10469269532))) (node (node (node (lf 11208302727) (lf 14630469699) (lf 11208302727) (lf 11208302727)) (lf 3288719405) (lf 102157552558725185994768402) (lf 3375385)) (node (lf 3422773267) (lf 3825655833) (lf 68725718605909) (lf 3408207)) (node (lf 6375563279) (lf 1876173) (lf 57731273482279) (lf 3252619)) (node (lf 12416524455) (lf 13758980237) (lf 64329148424243) (lf 11677319203))) (node (node (node (lf 10403045515) (lf 14630469718) (lf 10403045515) (lf 10403045515)) (lf 797232803100295312) (lf 14295916693) (lf 3309861)) (node (lf 5838659603) (lf 103916399583387) (lf 121510733389981) (lf 3359067)) (node (lf 18143888220177) (lf 1646665) (lf 1630362445917470762) (lf 85771570872336)) (node (lf 90068884532266470469812234) (lf 113813078204559) (lf 2007257) (lf 15704342563))) (node (node (node (lf 3154255887) (lf 138553095848026) (lf 3154255887) (lf 3154255887)) (lf 102266662445218) (lf 48934106603545) (lf 3277107)) (node (lf 50031738724379) (lf 8389107757) (lf 6376087631) (lf 3457383)) (node (lf 1466531) (lf 1663051) (lf 110016382146554406048989228) (lf 10469212184)) (node (lf 4094042157) (lf 53331750395921) (lf 139104664395965) (lf 15369355310)))) (node (node (node (node (lf 1335435) (lf 12482953274) (lf 1335435) (lf 1335435)) (lf 1360113478899384334) (lf 132505178546321) (lf 3285391)) (node (node (lf 82209907429036952849072136) (lf 933990) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 31339772796967) (lf 120410684874907) (lf 3547567)) (node (lf 121506840682651) (lf 1441222253529727008) (lf 63229100089443) (lf 3482023)) (node (lf 88859811084653856798556166) (lf 1053962173263995018) (lf 13577380161132188991536) (lf 102265050841116))) (node (node (node (lf 13356032135) (lf 933955) (lf 13356032135) (lf 13356032135)) (lf 3288702993) (lf 14631461010) (lf 3490077)) (node (lf 12013756563) (lf 12416614568) (lf 53332555767837) (lf 3539279)) (node (lf 1288081172219478030) (lf 47834058006599) (lf 1612345848116068390) (lf 3375485)) (node (lf 11879653513) (lf 15906480269) (lf 1666395641519685682) (lf 12482723875))) (node (node (node (lf 13624369291) (lf 835670) (lf 13624369291) (lf 13624369291)) (lf 1466419) (lf 16443482325) (lf 3162411)) (node (lf 5838921751) (lf 103366643761306) (lf 139103322218701) (lf 3539291)) (node (lf 6509830173) (lf 5973352521) (lf 129758144512202) (lf 102264245534736)) (node (lf 102816082649227) (lf 114363102478478) (lf 134155989614776) (lf 933923))) (node (node (node (lf 5301723147) (lf 128657893703776) (lf 5301723147) (lf 5301723147)) (lf 4094074931) (lf 53332287332377) (lf 3424567)) (node (lf 6107127819) (lf 95509714816837451367415836) (lf 778319) (lf 3309929)) (node (lf 1482915) (lf 58829979639883) (lf 132507057873069) (lf 12482723864)) (node (lf 11879686315) (lf 101553901350691461298487368) (lf 139104597278908) (lf 11677876270)))) (node (node (node (node (lf 1006706695) (lf 15369453626) (lf 1006706695) (lf 1006706695)) (lf 96218744414351) (lf 1728595) (lf 3449251)) (node (node (lf 7674566190327676371080) (lf 138554169589866) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11437233557518980268054) (lf 120960977551514) (lf 3293509)) (node (lf 8117288054694580748428) (lf 614467) (lf 827491) (lf 3473779)) (node (lf 3288670247) (lf 7315497035) (lf 132507057660081) (lf 123155772080156))) (node (node (node (lf 1138699) (lf 123159127523406) (lf 1138699) (lf 1138699)) (lf 7583703057) (lf 7852433491) (lf 3440927)) (node (lf 117108525670547) (lf 33539064422427) (lf 105181121517887267174711324) (lf 3342675)) (node (lf 270365) (lf 47834057990151) (lf 62129454243881) (lf 3359103)) (node (lf 58827026571307) (lf 44535523139599) (lf 68727329415221) (lf 1335382))) (node (node (node (lf 918828891648401546) (lf 16912449622) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225475784723) (lf 48934106488855) (lf 3359023)) (node (lf 48929945346069) (lf 4094124085) (lf 139103053652125) (lf 3375457)) (node (lf 10805805200) (lf 14564270279) (lf 129207784521898) (lf 123154966773776)) (node (lf 6862972516324592599178) (lf 53331750412365) (lf 68727329235005) (lf 11677384750))) (node (node (node (lf 43433863536647) (lf 835685) (lf 43433863536647) (lf 43433863536647)) (lf 7852204085) (lf 15101272265) (lf 3211577)) (node (lf 85232590957988797898440714) (lf 139100906021037) (lf 106390194929471084095537184) (lf 3441003)) (node (lf 1482925) (lf 99739700883462732043010058) (lf 139104396091565) (lf 14630469656)) (node (lf 12685025453) (lf 114912858316945) (lf 25636634718) (lf 13825065014)))) (node (node (node (node (lf 4764852231) (lf 12483182650) (lf 4764852231) (lf 4764852231)) (lf 96768768688270) (lf 63228026216531) (lf 3383707)) (node (lf 1812111379) (lf 1396146124410372118) (lf 53332555817045) (lf 3162443)) (node (lf 8117414157133615890572) (lf 1679561) (lf 1876195) (lf 3195253)) (node (lf 3288670217) (lf 7315628109) (lf 132506990543024) (lf 128653330300956))) (node (node (node (lf 2885902347) (lf 128656685744206) (lf 2885902347) (lf 2885902347)) (lf 132503030849705) (lf 7852499029) (lf 3178789)) (node (lf 3691192343) (lf 1414163272303001626) (lf 123709890977949) (lf 3473751)) (node (lf 6509830169) (lf 98531217785703672605851654) (lf 16175145129) (lf 3473791)) (node (lf 58827026554891) (lf 12322848423588720623630) (lf 16980549813) (lf 15033720928))) (node (node (node (lf 1140973579) (lf 14630568026) (lf 1140973579) (lf 1140973579)) (lf 63225878437907) (lf 12617996333166656798742) (lf 3522863)) (node (lf 1946378259) (lf 68723570860061) (lf 6510338135) (lf 3162467)) (node (lf 417827) (lf 15638077641) (lf 62129722712109) (lf 128652524994576)) (node (lf 1417261) (lf 62128917192783) (lf 14020102025498824769596) (lf 11677646894))) (node (node (node (lf 96216999387271) (lf 16107044965) (lf 96216999387271) (lf 96216999387271)) (lf 12685058227) (lf 51133398212635) (lf 3506491)) (node (lf 120409073885339) (lf 851282596235411612) (lf 123709890961569) (lf 3178861)) (node (lf 1368103) (lf 129206509478091) (lf 9298226494919463764140) (lf 15704342552)) (node (lf 15906218125) (lf 132506252353743) (lf 8657969249) (lf 827446))))) (node (node (node (node (node (lf 1204359) (lf 933942) (lf 1204359) (lf 1204359)) (lf 25841409253391) (lf 132505178579089) (lf 3195139)) (node (node (lf 783705509597364358) (lf 16913309820) (lf 783705509597364358) (lf 783705509597364358)) (lf 16443187381) (lf 12765570287405265141786) (lf 3408193)) (node (lf 85837127663781805736280084) (lf 3825606689) (lf 123709823778976) (lf 3375473)) (node (lf 56628540203047) (lf 129207314768011) (lf 62129722499121) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (lf 3288719401) (lf 102158438020455122562727954) (lf 3522841)) (node (lf 5570256915) (lf 3825639449) (lf 68725718605901) (lf 3440975)) (node (lf 1288081172622163990) (lf 1876181) (lf 57731273252903) (lf 3449251)) (node (lf 11342766217) (lf 14832771277) (lf 63228563054643) (lf 11678277678))) (node (node (node (lf 11476787339) (lf 15033172054) (lf 11476787339) (lf 11476787339)) (lf 1080961229026328720) (lf 14832836821) (lf 3326245)) (node (lf 47832446984211) (lf 846779546229620890) (lf 139103053766813) (lf 3391835)) (node (lf 2214830105) (lf 5436416071) (lf 1630362445917274154) (lf 9663963152)) (node (lf 102816082665643) (lf 114363102478534) (lf 1908953) (lf 15704809578))) (node (node (node (lf 5301739535) (lf 15033213024) (lf 5301739535) (lf 5301739535)) (lf 98968060313746) (lf 53332287348809) (lf 3309875)) (node (lf 3959644179) (lf 8389107741) (lf 778331) (lf 3506535)) (node (lf 1859747) (lf 50033081294923) (lf 110016824881924623227781164) (lf 286744)) (node (lf 3288702989) (lf 62128917192777) (lf 139104127525053) (lf 11677777966)))) (node (node (node (node (lf 1335443) (lf 119859250413626) (lf 1335443) (lf 1335443)) (lf 1360112928808026126) (lf 132506252353681) (lf 3293443)) (node (node (lf 97317584773263) (lf 16912449638) (lf 97317584773263) (lf 97317584773263)) (lf 31339772796951) (lf 120960977617098) (lf 3178821)) (node (lf 121508719763613) (lf 1441222253529661472) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 96218610196615) (lf 1679437) (lf 13577380161132188794928) (lf 113260167282716))) (node (node (node (lf 9740205152083657170950) (lf 16912449603) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7583703085) (lf 1744981) (lf 3522845)) (node (lf 14161240211) (lf 1531963) (lf 68725987057741) (lf 3211601)) (node (lf 1318945) (lf 56630151028807) (lf 1612345298024710182) (lf 3391869)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 1666395090623021106) (lf 13825064995))) (node (node (node (lf 13624500363) (lf 15704342614) (lf 13624500363) (lf 13624500363)) (lf 32439284441139) (lf 9003002018649834406036) (lf 3244331)) (node (lf 47832446984199) (lf 846779546229620890) (lf 123709890863261) (lf 3244381)) (node (lf 6509830169) (lf 7047094345) (lf 129758144512170) (lf 113259361976336)) (node (lf 129205167055019) (lf 114363102445710) (lf 2072701) (lf 1335410))) (node (node (node (lf 43433863536651) (lf 131956428636256) (lf 43433863536651) (lf 43433863536651)) (lf 7852171315) (lf 53332287234073) (lf 3473719)) (node (lf 6107389979) (lf 103916399665309) (lf 1843297) (lf 3342697)) (node (lf 1417385) (lf 50033081278475) (lf 139104127639757) (lf 548888)) (node (lf 12684992683) (lf 101553901283135817486237712) (lf 139104060407996) (lf 138550143057966)))) (node (node (node (node (lf 4764803079) (lf 12483084346) (lf 4764803079) (lf 4764803079)) (lf 792729753094504590) (lf 63227757764691) (lf 3482023)) (node (node (lf 7674638247921714299016) (lf 16107061360) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146674501828646) (lf 990912328639266970) (lf 3342661)) (node (lf 8117414157133615939732) (lf 680003) (lf 860261) (lf 3506547)) (node (lf 3825541159) (lf 6241787981) (lf 132506789224625) (lf 10469810204))) (node (node (node (lf 1812062219) (lf 13825253454) (lf 1812062219) (lf 1812062219)) (lf 91882494582086001678942224) (lf 6241853525) (lf 3473695)) (node (lf 98966516703378) (lf 32439015923739) (lf 123709890978005) (lf 3359063)) (node (lf 6509830173) (lf 56630151012359) (lf 13282128667113555558440) (lf 3383707)) (node (lf 58827831877675) (lf 44535523106831) (lf 13724904574675183108148) (lf 14630469667))) (node (node (node (lf 918828892453707914) (lf 123159932829786) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284424723) (lf 47834326425623) (lf 3408175)) (node (lf 84628054252200188107210772) (lf 4094124077) (lf 8265136760400524181660) (lf 3490145)) (node (lf 15033704592) (lf 15638012103) (lf 1941613) (lf 9664503824)) (node (lf 8633913991695816810658) (lf 62127843434573) (lf 68726792364093) (lf 102266258800686))) (node (node (node (lf 5301985295) (lf 1876070) (lf 5301985295) (lf 5301985295)) (lf 4094074901) (lf 123159866671304) (lf 3359035)) (node (lf 102814874558611) (lf 139100906021021) (lf 106390194929471084095471648) (lf 3457387)) (node (lf 1876141) (lf 99740291179273090748661770) (lf 132507057627309) (lf 15033171992)) (node (lf 15906250925) (lf 123709085573321) (lf 8658067569) (lf 704566)))) (node (node (node (node (lf 2617434119) (lf 138550948364346) (lf 2617434119) (lf 2617434119)) (lf 96768768655502) (lf 50033618214931) (lf 3326217)) (node (lf 1812127763) (lf 1515577) (lf 53332555817037) (lf 3244363)) (node (lf 2214813719) (lf 1745097) (lf 1908965) (lf 3277173)) (node (lf 7046832169) (lf 14027432139) (lf 132506722107568) (lf 131951865233436))) (node (node (node (lf 5033385995) (lf 131955220676686) (lf 5033385995) (lf 5033385995)) (lf 132503030849681) (lf 14564368595) (lf 3195173)) (node (lf 5838675991) (lf 1414163272302936090) (lf 139103053766869) (lf 3490135)) (node (lf 270353) (lf 113812943986823) (lf 1080992018976014504) (lf 3506559)) (node (lf 58827831861259) (lf 12322848423588720590862) (lf 16443416757) (lf 1876003))) (node (node (node (lf 43431850270731) (lf 128657491050586) (lf 43431850270731) (lf 43431850270731)) (lf 92484965266054652776169490) (lf 12617996332616565440534) (lf 3178801)) (node (lf 1946378251) (lf 4094074909) (lf 6510338127) (lf 3359079)) (node (lf 811043) (lf 15638143177) (lf 68726792478797) (lf 131951059927056)) (node (lf 3288703019) (lf 53331750412305) (lf 14020102025498287898684) (lf 119858445107246))) (node (node (node (lf 113809185431687) (lf 16108003440) (lf 113809185431687) (lf 113809185431687)) (lf 12148170901) (lf 50033349713947) (lf 3522875)) (node (lf 120409073868947) (lf 1135011022027194524) (lf 123709890896033) (lf 3244397)) (node (lf 30239724216359) (lf 129207314784459) (lf 9298240007367613317292) (lf 16107044888)) (node (lf 1433647) (lf 123709085573265) (lf 1056881) (lf 1876022))))) (node (node (node (node (node (lf 1335431) (lf 16912449590) (lf 1335431) (lf 1335431)) (lf 1360113478899417126) (lf 132506252353737) (lf 3227907)) (node (node (lf 927820697673220230) (lf 15704342630) (lf 927820697673220230) (lf 927820697673220230)) (lf 12685058197) (lf 121510733439179) (lf 3506497)) (node (lf 85837127663781805736280076) (lf 1441184869865881632) (lf 123709555343520) (lf 3408241)) (node (lf 56628003266567) (lf 981897982156300426) (lf 62129454063665) (lf 95667980976156))) (node (node (node (lf 11208351879) (lf 1876035) (lf 11208351879) (lf 11208351879)) (lf 3288719377) (lf 120410819158163) (lf 3244315)) (node (lf 5570453523) (lf 3825541145) (lf 68725718605853) (lf 3457359)) (node (lf 1288081172622163982) (lf 125358554317000) (lf 1612345848116297798) (lf 3187075)) (node (lf 15637749927) (lf 15906513101) (lf 1666395641519816786) (lf 442403))) (node (node (node (lf 13624270987) (lf 827478) (lf 13624270987) (lf 13624270987)) (lf 1080961229026295952) (lf 16443449557) (lf 3162407)) (node (lf 3691175943) (lf 103366643826858) (lf 139103322218709) (lf 3440987)) (node (lf 53328528777241) (lf 5973286983) (lf 1630361895557480490) (lf 95667175669776)) (node (lf 129204361732267) (lf 936862535504150670) (lf 16443580633) (lf 16107044899))) (node (node (node (lf 43433863553039) (lf 15369764960) (lf 43433863553039) (lf 43433863553039)) (lf 1482805) (lf 53332287348761) (lf 3359031)) (node (lf 6107127827) (lf 68723570810909) (lf 6376054863) (lf 3178857)) (node (lf 10773348927599370633250) (lf 58829174317131) (lf 139104396091627) (lf 11677319192)) (node (lf 7315267629) (lf 53331750363153) (lf 139104597410012) (lf 128654538260526)))) (node (node (node (node (lf 89070240874630) (lf 123157785346106) (lf 89070240874630) (lf 89070240874630)) (lf 97318524510375) (lf 8265082710607389065360) (lf 3326211)) (node (node (lf 114909770817679) (lf 131957099724906) (lf 114909770817679) (lf 114909770817679)) (lf 31339772698647) (lf 990912328639266970) (lf 3195205)) (node (lf 121508719730829) (lf 1441222253261226016) (lf 15302680738) (lf 3391859)) (node (lf 92370185240710) (lf 5436448843) (lf 132507057856721) (lf 10469687324))) (node (node (node (lf 92368641532038) (lf 13825130574) (lf 92368641532038) (lf 92368641532038)) (lf 3288670225) (lf 5973385299) (lf 3359007)) (node (lf 14161436819) (lf 33539064487979) (lf 53332555702301) (lf 3244369)) (node (lf 2214830105) (lf 56630687899719) (lf 1908841) (lf 3416479)) (node (lf 1400875) (lf 1695823) (lf 2007157) (lf 13825761358))) (node (node (node (lf 7453250302387237781643) (lf 16107044950) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225610018867) (lf 48934106587207) (lf 3309867)) (node (lf 1237138) (lf 102816283967642) (lf 139103322218653) (lf 3342685)) (node (lf 6509830161) (lf 5973286921) (lf 129758144315562) (lf 9664380944)) (node (lf 129204361715851) (lf 113813011087502) (lf 68727329366109) (lf 16912449571))) (node (node (node (lf 3154239495) (lf 15033319520) (lf 3154239495) (lf 3154239495)) (lf 4094107701) (lf 12691760790363645214744) (lf 3506487)) (node (lf 50031738707987) (lf 139100906021045) (lf 53332287299617) (lf 3359083)) (node (lf 1482921) (lf 58829174300683) (lf 139104127639725) (lf 13825064984)) (node (lf 11611234445) (lf 123709085573325) (lf 1139544861982818492) (lf 12482723894)))) (node (node (node (node (lf 1543626759) (lf 128655343566906) (lf 1543626759) (lf 1543626759)) (lf 96768768688294) (lf 63228026200147) (lf 3514795)) (node (node (lf 7674638256168252833928) (lf 138554572243056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396146674501828630) (lf 120410617757850) (lf 3211591)) (node (lf 8117414157133615939724) (lf 811075) (lf 893029) (lf 3539315)) (node (lf 7046766631) (lf 7315529805) (lf 132506990739664) (lf 15369207836))) (node (node (node (lf 2885804043) (lf 15369617486) (lf 2885804043) (lf 2885804043)) (lf 132503030849709) (lf 7852466261) (lf 3490079)) (node (lf 1677910035) (lf 11584825526706189451290) (lf 123709890977997) (lf 3408215)) (node (lf 2214797329) (lf 56630687883271) (lf 13282160193960214593576) (lf 3408255)) (node (lf 32438747488267) (lf 43435743043599) (lf 13724936101521842143284) (lf 14631067738))) (node (node (node (lf 918828892453732493) (lf 14630559834) (lf 918828892453732493) (lf 918828892453732493)) (lf 63225878470707) (lf 12617996333166656897094) (lf 3440943)) (node (lf 84628054252200188107210760) (lf 4094124061) (lf 9298154428528259072156) (lf 3514795)) (node (lf 319523) (lf 13490512009) (lf 68727060930667) (lf 15369109520)) (node (lf 8633859947400709554314) (lf 53331750412361) (lf 14020102025498824900700) (lf 11677491246))) (node (node (node (lf 81605370723237347941498886) (lf 15704342629) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7852236853) (lf 1794139) (lf 3391803)) (node (lf 120407060603027) (lf 139100905971869) (lf 106390194929471083827036192) (lf 3506539)) (node (lf 1876149) (lf 99740291233316286277107722) (lf 9298240007368016167116) (lf 1875992)) (node (lf 12684992653) (lf 132505178595529) (lf 8658067553) (lf 14630469686)))) (node (node (node (node (lf 4764917767) (lf 13825065027) (lf 4764917767) (lf 4764917767)) (lf 96218677297294) (lf 63227757748243) (lf 3244303)) (node (lf 3422740499) (lf 3825655861) (lf 68725987057755) (lf 3342667)) (node (lf 1812127759) (lf 1876169) (lf 1941733) (lf 3309941)) (node (lf 7046897705) (lf 14832738507) (lf 1085497268139327664) (lf 10469916700))) (node (node (node (lf 5033517067) (lf 13825359950) (lf 5033517067) (lf 5033517067)) (lf 132503030833297) (lf 14832804051) (lf 3227941)) (node (lf 47832447000599) (lf 1414162721943142426) (lf 121510733455517) (lf 3539287)) (node (lf 6509830161) (lf 13423403142) (lf 1925227) (lf 3539327)) (node (lf 90067113590792198824411146) (lf 12322848423038629232654) (lf 1135041811574325428) (lf 835619))) (node (node (node (lf 1140973575) (lf 131956025983066) (lf 1140973575) (lf 1140973575)) (lf 92487031319405306755432466) (lf 1777753) (lf 3211569)) (node (lf 3959660571) (lf 8389107765) (lf 794719) (lf 3408231)) (node (lf 1368227) (lf 14564270217) (lf 68726792478765) (lf 9664610320)) (node (lf 4094009387) (lf 62127843434513) (lf 139104664527069) (lf 123156980039726))) (node (node (node (lf 113811198713999) (lf 933989) (lf 113811198713999) (lf 113811198713999)) (lf 16443154611) (lf 12765570287955625001034) (lf 3277117)) (node (lf 120409073868939) (lf 4094107697) (lf 123709622460577) (lf 3309933)) (node (lf 56628003282983) (lf 129207314800843) (lf 1974385) (lf 933912)) (node (lf 26941189349415) (lf 132505178595473) (lf 1056865) (lf 835638))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226e11982290e8d 0x22761ed84dd0771 0xf2a44fc359064d 0x149a450c3cf06a2) (w 0x1cd436e48a38652 0x18be39a862e8dbb 0x1cd434148a58d06 0x22a60768124914f)) (q (w 0x1a22455c3f30795 0x185c34346898c32 0x203a456c637061e 0x1cd432948af81da) (w 0x22c626f84f68ca7 0x3b440a48b38282 0x18bc36948b590b6 0x186c39985f2916f))) (q (q (w 0x1b4c39a87328c37 0x13dc45dc5f31173 0x19d639a8674917b 0x14b4371c6150dc5) (w 0x23061bf848c917f 0xf34461c39d113d 0xfcc1fc8326918b 0xfe630c863887e7)) (q (w 0x81a31cc1cd043d 0x8a418748c7830a 0x232e39e85f29193 0x18d2466c6370c2e) (w 0xf3a467c6590e16 0xb5c3ce48d18652 0x2356076812691a7 0x23141e748d78282)))) (q (q (q (w 0x23660dc8208918b 0x236e0a0813d0ea5 0x198246ec3fd0799 0xb6418446618e4e) (w 0x4ec05d812891bf 0x7b40f885e891c3 0x239633a868291c7 0x230a473c5670b2d)) (q (w 0x12442818505087a 0x159c2a548e98926 0x23b61fd850691d7 0x3a477c2f50591) (w 0x1b5c36a48f18f66 0x1a9e38586a68dab 0x1dd2479c4070a0d 0x1b5c35448f58bfe))) (q (q (w 0x184e309866a8d53 0x1a12335c8b709e9 0x1b0a45bc72d0e5e 0x23de36986c38e6a) (w 0x19da47cc6170cf5 0x23f631888fb8e5e 0x203a47cc8f90d91 0x17e443848ff8bfe)) (q (w 0x240e2ff88549203 0x3a3dbc7b7001d 0x184434a47bb8f76 0xc9a482c6450632) (w 0x132c263890787ea 0x241a484c5030a0e 0x1ce42f94907896e 0x132c26383269217))))) (q (q (q (q (w 0x13041bc8492921b 0x244630a8658921f 0x214a489c3ef064d 0x13a4417491589d2) (w 0x1cd4333491789d6 0xa6448cc6830ccf 0xa6430b866e9237 0x14842f3491d8c6e)) (q (w 0x1c9435c491f8a3e 0x116c491c6331243 0x249e39a86b4924b 0x3a494c6130c65) (w 0x1c2c39d47a98f52 0x82c32cc5f30cb2 0x196e30c865a9257 0xc9a496c9210d49))) (q (q (w 0x249c369492f8982 0x24ce397872c9263 0x1ad230bc6170c6d 0x182c3314637914e) (w 0x5e2305c64104be 0xc6235ac8490f66 0x14842f447b38d1a 0x1f440bc49358a3e)) (q (w 0x184432247d1910a 0x9c434a861182ce 0x7342a742718632 0x24de47d86688c8b) (w 0x2432350c7350d41 0x1cbc3624939880e 0x120449ec6b71277 0x25063538634927f)))) (q (q (q (w 0x1b8c35d4943877a 0x251e48d8306928b 0x20f44a1c9430251 0x250e4a187d89293) (w 0x21224a5c4e90fb5 0xe7c193494d89d2 0x4a24a7c505078a 0x25463ed8925924a)) (q (w 0x1a924a7c3ef129d 0x13ac3ec49538e4a 0x13a4272884292ab 0x222c20d885a92af) (w 0xb6416b87a092b3 0xc34453873292b7 0x229e17287338be6 0x257640a82d70f31))) (q (q (w 0x257e3cf82d71035 0x25863c382e50fd9 0x3a456c8ad0251 0x1ebc00747a58f4a) (w 0x13a426f88448f5f 0x2596285886a92c7 0x259e3c980e110a9 0x25a604081cb0435)) (q (w 0x233e10588cf0251 0x25ae40a80df0f31 0x4a239ec6d70e79 0xd742ce496d919a) (w 0x1854384496f86b2 0x1bbe39a86ee8c2b 0xe2a4b8c7250e21 0x25ce1e683cf073a)))))) (q (q (q (q (q (w 0xe22386c7350e19 0x1cd62488497073e 0x216a4bac1a90485 0x1caa4bbc7f7030a) (w 0x15ea4bcc5410dde 0xa04164497b8a3e 0x7b40eb497d84f2 0x18024bfc2c9059e)) (q (w 0x431d89818e4e 0x6cc0dd898382ce 0x1c3e397870e930b 0x24c3c2a30ee1) (w 0xcfa300c6030c02 0x24cc383460386a2 0xae449b829a8e0f 0xf3c30183ca926f))) (q (q (w 0x26260f581d88c07 0xc2a4c5c72f0ca9 0x262410e498d930e 0x58410f498f843e) (w 0xaf24c7c98f02be 0xfdc19348e591ca 0x186630c867c9323 0x143a33ec1850a59)) (q (w 0x154a4c9c1650a36 0x154a4cac0490096 0x15324cbc045008e 0x16bc2f349998ace) (w 0x2676015821c9337 0x179a4cfc1cd0435 0xa8c3ba49a18ace 0x24be25e892e9347)))) (q (q (q (w 0x246414b49a5891a 0x266a4d4c30b134f 0x11324d5c5a70aaa 0x3f424840b5816a) (w 0x26be1c08496935b 0x19e437ac70b0de9 0x17b414485e68cf3 0x7c40fa821a9363)) (q (w 0x7b40f9821a9367 0x26ce4d985ed136b 0xaea0d0c1a10435 0x19e415e49b784ae) (w 0x1bc233cc1b90a8a 0x26ee33489b98e5e 0xf324dec4410851 0x164c2bc49bf87ee))) (q (q (w 0x270e28585469383 0x1bca4e2c5550bd9 0x169c2a087110e4a 0x271e30c82b88e23) (w 0x1502378c98b0de1 0x8842ce498b8aaa 0x1a6e393869a9393 0x272e18c83730d1a)) (q (w 0x141c483c4b5120d 0xfec28049cd8a06 0x27461bf8496939f 0x25fe167816112fd) (w 0x1d724e9c5b90bd5 0x8a44eac7e9044e 0x226c4ea49d783fa 0x27662ab85dc93ab))))) (q (q (q (q (w 0x1b824edc5570b19 0x12dc19349dd8e4a 0x278625b848c93bf 0x12424f1c445064d) (w 0x111c19349e5873e 0x27a6239832693cf 0x9124f5c4b513bd 0x1502122c24702da)) (q (w 0x25e42ee42479356 0xfd448949798be2 0x26ae48882089227 0x1a324f6c3fb0789) (w 0x1a3618c80011302 0x93612682551305 0xc9a0b4c169001d 0xe942814981880e))) (q (q (w 0x24140b349ef8a0e 0x14141ac8502920b 0x27ce22385e693e3 0x27d63ed84e10fb9) (w 0x27de3e982a30ecd 0xf124fcc3e909ed 0x12e42f549fb86fe 0xa5c48c830e93fb)) (q (w 0x27fe03187489233 0x125a305c60b02cd 0x2f409249e593ca 0x1cbc3184a0189d2) (w 0x281645d84f29407 0x11fc503c93b0e6d 0x17dc24f8a098be6 0xdb43464a0b89b2)))) (q (q (q (w 0x23f415e436d86ca 0x1234025838891fb 0x24a40944a0d8922 0xb941854a0f852e) (w 0xea42bd4a118bf2 0x151c15a85ac8af7 0x28562ab85409427 0x24c622d893109ed)) (q (w 0x22a4501ca030d89 0x17ca50bc0ed0906 0x1c2e385873b8e76 0x26024f4c47113d1) (w 0x38424149818802 0x7d42bd4a1986d6 0xb1a50dc59d0b2e 0x49250ec27f0512))) (q (q (w 0x4c43b14a1f81be 0x127c24141318e82 0x6860d0821e9443 0x288e02580430795) (w 0x289624088f709e5 0xdd430786810d3d 0x15b42a54a278002 0xf942c44a2986f6)) (q (w 0x4ec3b34a2b8a62 0x28be4948296945b 0x248c0944a31824a 0xf6c2c44a3388b2) (w 0x28de4668124946b 0x1cbc51cc7370be5 0x1af251ec72d1477 0x116c39ec5f30e7a))))))) (q (q (q (q (q (q (w 0x233646688a8947f 0x1e1a520c4b11409 0x127c25087ed05ea 0x291624f8a049487) (w 0x2812523c0bd0ecd 0x1cbc39b4a49945a 0x28f42eb472d8e5a 0x1a5634a8318947b)) (q (w 0x1c9435c8a4708b5 0x177235cc5f30e72 0x119c3b34725916e 0x1af636b86bc8e73) (w 0x177245bc0cb147d 0x1cfa396c5f30e5a 0x28fe2f982bf0c32 0x1cfc338c68b0ce1))) (q (q (w 0xf12525c5f3052e 0x1c22526c3cb0052 0x293419f47098e16 0xf6c2c6470b878a) (w 0x1ae622f86b8949f 0x1402528c0cb0249 0xc62529c3a9074e 0x28ec33b46918d22)) (q (w 0x13d251dc2bd0cef 0xdec3854a55945a 0x2966193891314af 0x120a4f0c37d13c1) (w 0x1a4c18c4a5b81da 0x297627285f28d27 0x14da4cdc4991335 0x297e293852d032e)))) (q (q (q (w 0x1b2245dc8bb09e9 0x3fc24b46c98dae 0x298e065829694c3 0x15342a5804d070d) (w 0x19de33b82ba94cb 0x179a370c9530dc1 0x22e427a4953898e 0x120245cc49f14ba)) (q (w 0xee2503c5f3140e 0xcc444e4a5d8662 0x1b140708480913b 0x1b162f987370e5e) (w 0x49a397c06512d9 0xa8c187473780ca 0x16fe29085be94cf 0x74a132c16304c9))) (q (q (w 0x5840ea41d382c2 0x7660b081d883ab 0x63a0ebc16103ad 0x58c131418f82be) (w 0x15e628f857884c7 0x15f229ec51d0a79 0x147c2bb457d8a3e 0x143e0b2850e8aef)) (q (w 0x7024c4c1611311 0x17fc45941c182b2 0xdde18983769167 0xdca1bac31306e9) (w 0x5640e143738626 0x14d628a85348387 0x16da29bc5150a6d 0x14642da45b78a32))))) (q (q (q (q (w 0x97e0ad825e8b6b 0x159212ec15b04b9 0x145c2b145658a2e 0x109618a84248ac7) (w 0x6fa211c3150845 0x55c0c541bf82b2 0xcee188833a8317 0x143219cc3110671)) (q (w 0x137c470450d82ba 0x270628f89c091c3 0x2882454c4e51151 0x17ec4fc4a2189b2) (w 0x235e26f88d693f3 0x2612513c313144d 0x136c498498582b2 0xdb6189836c89b7))) (q (q (w 0x2892498c4d91489 0xc6c4a74a2589b2 0x229e2fc88a6929f 0x250a45cc4df1171) (w 0x252c4a8494392aa 0x1836306800092a3 0x2307c60f0001 0x181c00046058c0a)) (q (w 0x630480008c0f 0x59a304c63b02cd 0x18fc0b3463b8c7a 0x18fe32081668c7b) (w 0xc620b3c64302cd 0x1cfc2f943198d1e 0x18ae36b862a8be7 0x18b2312c68b0c49)))) (q (q (q (w 0x1c9c36d462d8d16 0x190e39386468c83 0x1c6a323c7270c95 0x1ca4302464b8e52) (w 0x18ee394863a8c0b 0x181a18cc7290631 0x1c8c31e46078e46 0x1a2e39186908c7b)) (q (w 0x18fa000c7030001 0x1b44314463f8e06 0x1a3e36886b08c53 0x1a4a306c6d10c19) (w 0x1a0430e46918da2 0x194634086508c3b 0x3a307c6810c1d 0x5ac007415f82be))) (q (q (w 0x5960b2800e82d7 0x3a0b0c161001d 0x1f04007416382c6 0x1a4e3e6800e8d03) (w 0x3a358c7c9001d 0x1f1400746d18f0a 0x1e0038178801f 0x5e2005c00b02f1)) (q (w 0xc5c286400d801a 0xe9c4e041798a26 0x1b5e2fc88de8a1b 0x285a36dc4e914a1) (w 0x17dc498470389ca 0x1c8e27488b68e37 0x22e2393c323129d 0x251429347298bee)))))) (q (q (q (q (q (w 0x117408f83be8e7f 0x24ec49086a7090a 0x1e1651c890b0e76 0x1a8a3e0c36b14b9) (w 0x23ec15d47c59276 0x2c00381628f93 0x1f3616b830a82c7 0x282245bc93b1471)) (q (w 0xea42cd48b986d6 0x24c602481d691bf 0x16324a2c61b0d05 0x183433247098e12) (w 0x1cf405e84588ccb 0x25561bc870a929f 0xa5a3e4c7c90c61 0x38436d49c18ce2))) (q (q (w 0x285e49e84849413 0xf341e280470715 0x16740fa897a948b 0x1bd439d4a518b2e) (w 0x29763f387e9142a 0x29a62f581f90af1 0x4a406480c30c1d 0x29b6171861094d7)) (q (w 0x29be199832b0d19 0xc3a50cc4a71431 0x1c941864a71928a 0x100c0a885048e4b) (w 0x1140eb4a73899a 0x27de4fb8a7094eb 0x2c00680070f49 0x29e602c812694ef)))) (q (q (q (w 0x1cb253dc0e11401 0x1cb63f387e90aae 0x1c2253ec0bd12a1 0xfc1b947098aae) (w 0x169c4b886a494ff 0x18419a83bc9503 0x2a0e210836c80c3 0x1b163ed841b0d89)) (q (w 0x1f7426487870932 0x1fac3f18327096a 0x1f8c19384b513ea 0x2a1636486e493eb) (w 0xdac198852708fe 0x25164a2830a950f 0x3845008a030901 0x166a544c12d0ece))) (q (q (w 0x8842ee8a8b8aaa 0x2a3651c88a71266 0x11c001833f0799 0x1c2c548c38b151f) (w 0x2a562d185da9527 0x28c254bc4410bd5 0xbd42f54a3184ae 0x2a6e0f8857c9533)) (q (w 0x57a54ec54b0aa6 0x1a443754a9f804e 0x2a8e4fa85029543 0x1aea552c56714c9) (w 0x142c22b85410dea 0x2a9e20d836b0662 0x1e92554c37f0925 0x1e962458a23149a))))) (q (q (q (q (w 0x2a8a555c1371401 0x2a8e3f1832708e2 0x1172556c0bd12d9 0x242c3b38921017e) (w 0x1f6c198841b155f 0x1f743ec87e50fa6 0x1a6419d4ab18fd6 0x29a42f3433b8c1e)) (q (w 0x27da559c5b914d3 0x14043f483fd1136 0x11c44fa8ab1139e 0x2a8c09687e3064e) (w 0x27de06c84909137 0x179a558c0d90925 0xd8c2464ab58b72 0x11741dc8ab78826))) (q (q (w 0x242c46589210d52 0xcc43b380bf1573 0x11c428083d10fb2 0x2aee3ed87d30fca) (w 0x1b6a55ec37f1539 0xd8c2498abf81b2 0x2af43f3850b14ba 0x4b42e685f307f2)) (q (w 0x265416181d29583 0x15e41bf84930aa6 0x16e42f585e703f2 0x2aec4e78ac10fda) (w 0x143c3f287d30fb6 0x27d43f58aa31136 0x143e3f1832708e2 0x143a44dc2d90e65)))) (q (q (q (w 0x129c240450f9296 0xa242f6494b81c2 0x36412582c893eb 0x2aee29785969547) (w 0x29da560c39f0a95 0x290c2f64a778fc6 0x1c43464a438932 0xdac28585409587)) (q (w 0x2b162aa85670fce 0x134626884d3064d 0x27ca269c6110e01 0x284c24249f3888a) (w 0x2b260a6830a958f 0x165a565c6fd0ac5 0x1662566c35506a2 0xefa567c59b06b6))) (q (q (w 0x2b46199845b002e 0x2b4e1ca83910771 0xee401c80170c1d 0x10943598ad5877a) (w 0x109622b845b0142 0x972359c3a10711 0x1b342594ad7851a 0xdf42a546cd8d16)) (q (w 0xe41bb4ad98ad2 0x15021bbc3bd0772 0x1bb256dc39b0722 0x2aec2934add8c22) (w 0x2b7e1e885969577 0x992570c06b0d19 0xb3c1658ae384f6 0x19ae335812495cb)))))))) (q (q (q (q (q (q (q (w 0x2b9e1ac835d11cd 0x10a2574c683061d 0x2784575c493015a 0xdf619084b706fa) (w 0x115a4f0c9810a09 0x10042874aed8662 0x124a577c501080e 0x240568af18712)) (q (w 0x2992579ca0d0852 0x1c8257ac5671326 0xa741854af78c22 0x130c25f832695f3) (w 0x154c1d48a9a8987 0x19340e04a9b8a96 0x25845464afb8c7a 0x179a546c7870fda))) (q (q (w 0xd8c1234afd8ae2 0x91e24884930826 0x2bfe20f80c308b9 0xc9a580c5690a95) (w 0xf4c5704b038a72 0xee41df841507ae 0xcc45688aff08ae 0x104c4fb86da95c3)) (q (w 0x1c8c55c845d09de 0x1f7419887d30196 0x232c30b890b1242 0x1c8e3f287df0fb6) (w 0xefc230806b1585 0xf5c1988aff15c2 0xe9444f4ab987a6 0x13bc4b6489f888a)))) (q (q (q (w 0xcc455c845b0766 0x1f843e987db0196 0x24843f587a30fae 0x1f9439d86a71216) (w 0x232c36a849914aa 0x29562b4859689df 0x13be39184ef0fbd 0xc2a391caeb0919)) (q (w 0xb641864ab985b2 0x16cc12885a89587 0x1f843288611037e 0xbbc2f546518f46) (w 0x2ac1324ae18b76 0x1c8a575c2c70596 0xee418e8b0586c6 0x1f6c1be83310a1e))) (q (q (w 0xf443f288cb0d52 0x13bc3ee8b078a02 0x1a542d885a69613 0x14cc0ee86510826) (w 0x16242a1848d0a62 0xd8c1b783670b1a 0x297438289711372 0x142c30d890b1472)) (q (w 0x1fac3eb87e10fca 0x1f9c2ab850107a2 0x2bbc3f487ed1612 0x1772298c4ef0fba) (w 0x1cac17288a70b0a 0x1a7a328c12d0c36 0xddc03580710c1e 0xdde1988aff077a))))) (q (q (q (q (w 0x2604479812d1519 0x19442834a8d8fc6 0x2a6c1b183b907a2 0x1f6c1988a8d0fd2) (w 0x12ec3c384990fda 0x1f9446586a91326 0x14c425a84b70a1e 0x6fa328c4ef0fba)) (q (w 0x2412577c6090c8e 0x105417382e906ce 0x2a3422e872d14ba 0x14b40cb87d30196) (w 0x1f5c3f083310a4e 0x1e1c24c87ed0f46 0x232c35e83430976 0x1f9c285890b13ba))) (q (q (w 0x12dc28787e50fd6 0x13bc3ee8531096a 0x2c1a173c6510fb6 0x13bc3ee82e70972) (w 0xd9e1ce872285d3 0xb9c25c85010642 0x169a298c4ef0fba 0x2bca328c90b12e2)) (q (w 0xba4298850f063a 0x13bc1d782e70972 0x19445642e78fba 0x36420989e485d3) (w 0x4b405e812508b2 0x117c39188c30a0a 0x185c3b384b708e2 0x1f8c4f488cb0d7a)))) (q (q (q (w 0x13bc17387db0fba 0x13be297852a85cf 0x17b2144c2890b7d 0x27962b7853185f2) (w 0x143a546c1eb0485 0x2aba583c31d0642 0x106c3f287d30662 0xb9e3ed87eb05ce)) (q (w 0x239a2a8c3630aa1 0x10843074aaf9302 0x1a543ea8ac7037a 0x1f8424e849b1486) (w 0x15542a387a30fae 0xcc43ed4ac78a82 0x2a0e20b8a829613 0x126425089e50f0d))) (q (q (w 0x2bb620d8aec93cb 0x2bb252ac98114a9 0x106c4a74b0b8e7a 0x167a4a7c7db0ece) (w 0x7e42f54b0d847e 0x2c4605d8124961f 0x2c4e1d483a10919 0xc9a58ac32108e9)) (q (w 0x12645584b17874a 0x2c661ce85969563 0x1c8a58dc5730bd1 0x2a6e55e8a9b0642) (w 0x1c2a4e5c03f1395 0x230258ec3c506a6 0xde43914b1f887a 0x125c06c81269643)))))) (q (q (q (q (q (w 0xca402c84570826 0x74a591c3c50796 0x64c4824b2583e2 0x8d431d865e920b) (w 0x1ecc34d83748cbf 0x16b413685b686eb 0x16e41934b278b4e 0x112c22088c09653)) (q (w 0x292639c8a488883 0x2c82559cab3064d 0x2ad41934b2b8642 0xdfc54d4b2d925e) (w 0x1c964b087249537 0x1f6a4b0c0d914f1 0xf2a524c7df1492 0xe0c2a98b2f808a))) (q (q (w 0x2c7e2228b1e9663 0x1e92580c37b1601 0x230424987a5815a 0x29e44684b3386fe) (w 0x124c20980d908ae 0x1a5a468c37f1182 0x8c43084a798632 0x32c0944b35845a)) (q (w 0x2ce61b183ca966f 0x2cee348871f0b69 0x16d24f1c39f13c5 0x10dc59d45b595ee) (w 0xd541e2427784ee 0x177413b85d6967b 0x22ae1bd88aa84ef 0x264259fc3a10b2d)))) (q (q (q (w 0x14e4528499187e2 0x295a5a0c32707ee 0x28c3004a578636 0x2b9c4f983269687) (w 0x32c4544b458ace 0x2d2659f8a50968f 0x16b25a5c66304b9 0x28ac4e54b4d8496)) (q (w 0x29744dc86150a86 0x1f842858a390e76 0x1fa42ab82e70fae 0xd3429349cb8fce) (w 0x2d464c98a9a969f 0x1f645a889cb0fc9 0x1f7425684a905ce 0x1fac3ef8a49093e))) (q (q (w 0x249c46849cb8fda 0x13dc36c86d307f2 0x126459983d10fbe 0x234617387d91492) (w 0x152c2a9856b03a5 0x124c07d80f91326 0x12c43c3849906fe 0x1f7c524849f0fba)) (q (w 0x1eca07cc2e70fb2 0xdc2938601069a 0x28dc09380c908aa 0x29c209849101b2) (w 0x15042e785a90b4e 0xf4459183630a8e 0x26e438789dd09ee 0x242c36986170d7a))))) (q (q (q (q (w 0x142c30d88cb1472 0x1e8c3eb87e10fca 0x1f7425684a90932 0x1f643ef8a49093e) (w 0x3e43ed87e705ce 0x29e3f589cb0fda 0x25b451b80351685 0x113c22983370b5a)) (q (w 0x242c38789dd14be 0x1bac3f2850b1472 0x29c23287b30d22 0x15fc07c87e70fb6) (w 0x1e8c3eb87e11396 0x1f7c52484ad0952 0x151a053c7ed0fd6 0x23843e940f9837a))) (q (q (w 0x74a227c0590ece 0x290c2a5854d0706 0x1c52470c56713ca 0x3ac30747158d7a) (w 0xf241b18485013a 0x7c1948695089e 0x116422b83d107ca 0x185c35e86c909ee)) (q (w 0x1fa430d88cb0da6 0x1f5c3f0899311c2 0x29c17387d90f46 0x1f7c524849b093a) (w 0x1f743f587db0836 0x2b1c1b8860e8793 0x7c197809f0d2a 0x1c3c22c84570b5a)))) (q (q (q (w 0x28e435e86c91372 0x1f9c3f2850b1196 0x1e8c3eb87e10792 0x292424d849d014e) (w 0x1fac3ed841b0fbe 0x1f7c3ed87390fba 0x16042cb87e88793 0x155419485270a5e)) (q (w 0x25842a083d1079a 0x185c4dc89dd09ee 0x232c51c890b0da6 0xd8c3f3850b0c36) (w 0x1f7c24684911182 0xb9c3ec8a490932 0x113e3f587e50792 0x13dc12383d10f49))) (q (q (w 0x28e436989b90e1e 0x16063f3850b0c36 0x16041e488d10fb5 0x292424c87df089e) (w 0xb9c3ec83c9014e 0x1f6a053c7eb0fca 0x29e05387df0e72 0xde448787a50919)) (q (w 0x113e19e83cc8793 0x29e3ef8a2d014d 0x115a2c0c41b08b1 0x2ab43ed47398836) (w 0xf3402c81390f4b 0x29cc28783530ece 0x1f6458389130a0e 0x29c0a887e305ce))))))) (q (q (q (q (q (q (w 0xca435c87da8fc3 0x29c5838913079a 0x1ae63f182e70fb2 0x230605e841b1465) (w 0x1643f5845f0fb6 0x23463b387dd0d72 0xf1405e832912a1 0x1f8c4f483790fb6)) (q (w 0x4b428088e188be 0x2c1c48985050ece 0x234435c80590fc6 0x244c2808505025a) (w 0xb9c3ec80a7160e 0x1e943b346b98fc6 0x141c1a983cd00b2 0x244c35c84cd0a1e))) (q (q (w 0xb9c3ec80a7160e 0x1d1c3b381370fc6 0x24f422e47e18fc2 0x106c3f548d188fe) (w 0xca43ed80bd11a2 0x244c1e583cd06c6 0x1f8c17387d9160e 0x1e92493c767014e)) (q (w 0x4b43b3892700b2 0x126425d87dd0fc2 0x1ce235cc0a70d72 0x1c9c19487db0e7a) (w 0x141c282845f09ae 0x1f640538b071226 0x1ae43ee87e305ce 0x1e9620d8a888e7b)))) (q (q (q (w 0x1cf23f0c8f90579 0x1fb43ee84a70f4a 0x129e35c87db0f0e 0x1f8c05384b713d1) (w 0x164470473d894e 0x27a41bc87670796 0x1f640538b071226 0x141409687e305ce)) (q (w 0x29c58389130e7a 0x129c3f182e70fb2 0x4b447087668e7b 0xf2c02c84b70a0a) (w 0x258416547a586f2 0x1f541b181af0796 0xb4416d8a5d0a86 0x1f9c39685570a16))) (q (q (w 0x28e41fc89b91536 0x1e1c3f289930be6 0x1fa424c812d0d72 0x2c1c48985070a02) (w 0x29c17387d90fc6 0x1cb63f684a70e7a 0x16742aa82210e49 0x1cb43f685390b2e)) (q (w 0x4b424c84b70a1e 0x129c39e85070a02 0x1f640538b071226 0x129e35c87e305ce) (w 0x1faa35cc0bf0531 0x12dc39144a7894e 0x117c4a7472593d2 0x2912396c7eb0fba))))) (q (q (q (q (w 0x1cf618d835315ce 0x1fac24c86c50fb9 0x1cb428084cf0f0e 0x1f643f18b071226) (w 0x1b1625380a705ce 0x1d9c3ed812d1559 0x143c1a983cd00b2 0x12e428285010792)) (q (w 0x2c1c48984a70d8a 0x29c17387d90fc6 0xb9e2ff87de814f 0x29c1e4c5f90fd9) (w 0x1414239890c894f 0x15b42f3450f8a0e 0x1b164f485c709f6 0x283a396c5c30bcd))) (q (q (w 0x17f43f447878176 0x1cfa470c0a70fab 0x1f9c1988aed0a16 0x165c29786c50fca) (w 0x27a42b887db0fd6 0x2342362c7e308be 0x1f6c20d8767017a 0xdac3f28b090fd6)) (q (w 0x243429c88e70fce 0x143c36285010932 0xb9c3ec87dd0fc6 0x1b1647084a7014e) (w 0x1bda493c58f0bcd 0x1f9c3e0894f8d52 0x179c4d087db158a 0xf443ec85b90fca)))) (q (q (q (w 0x1fac3f18981098e 0x1f7425388e10d8a 0x54a362c0a705ce 0xd8c4684951847e) (w 0x272e338829892c3 0x279619383a90b2d 0x179a516c5ff014d 0x15c42cb8a338b8e)) (q (w 0xfbc2fe87e91487 0x1f8c23989e9121a 0x28b43ef86c5014e 0x2f44b04a49894e) (w 0x23420d87670796 0x172c3ed89750fd6 0x29142b985df0652 0x14e447385970b3a))) (q (q (w 0x24243ee85fd0fd2 0x1f8c48684990d8a 0x29c52485010996 0x1f7651687df094e) (w 0x1f743eac3fb0fa9 0x28b43ef86c5014e 0xc9c21e8a0c8d8b 0x1f6c0328a7c8fbb)) (q (w 0x2926057842892c3 0x29dc12089610e8d 0x167c3f281f30662 0x16ec2e385fd0fd2) (w 0x1d9c1d085ed0bce 0x27a423887db0e46 0x1414096845f0fc6 0x1f642fc87ed0972)))))) (q (q (q (q (q (w 0x28b43ef80a70d8a 0x27a4238836692c3 0x17e43f684b912c2 0x29c3f18a2d0fbe) (w 0x1e944f443678d8a 0x1e963f185f70fbe 0x27a423884b91641 0x1e943f685ff0fbe)) (q (w 0xd9c36280a70fc6 0x25861f789e88f4b 0x29c3f187a505ce 0x12e4253436786ce) (w 0x29c2ff87df0a02 0x250a253c3670d8a 0x1f943ec80bd0662 0x4b43b380650fb6))) (q (q (w 0x103425a87470a06 0x17d43ef87e91302 0x29c3f187ed0bee 0xf443ec83670d8a) (w 0xb9c0534767894e 0x1e96306871e85cf 0x184593825900ba 0x1a9c3878297077a)) (q (w 0x1afc35d86b70ce2 0xa743e98a4708ba 0x172c198850b0826 0x1fac3f287e7141a) (w 0x1d1c4d087db0b1e 0x101c21685b9165a 0x23844c08401081a 0x1d9c2e682e70972)))) (q (q (q (w 0x1b143d187d70fc6 0x129c1e887d906ce 0x140425c83c880bb 0x1f7c3ea85ff0fbe) (w 0x12e44e740618bfe 0xd9c030805c85cf 0x150a02ec0a70d8a 0xe8c0294061835e)) (q (w 0xd9e0718480814f 0x70a1e4c4670ed1 0x9c2253c6090c8e 0x6640f283990872) (w 0xb3a083c107020a 0x51c3b441e5839a 0xe6616d85dc84e3 0x10e607280e90c1d))) (q (q (w 0xb7c18582730bb5 0x88c11286088d8b 0x39c075860c8e8f 0x133426483268ecf) (w 0xc2a3eac5010f47 0x59a3ebc2d3054a 0xb3a3ecc223044a 0x1ea23efc2cb04f6)) (q (w 0x1f8e3fe800d0016 0x1f8a3f2c0fb0595 0x2f43b447e3800e 0x1fa611e821a8fcf) (w 0x86a3f6c1cd0595 0x23860e686450b26 0x250e0d0818f043d 0x24fa516c27b0bd5))))) (q (q (q (q (w 0x289a49fc7390836 0xac10f4a478072 0x277e22289de94bb 0x2b624980ad0919) (w 0x249253bc1390ed1 0x29544f44925817a 0x8f410e4a5588e2 0x111421e849094fb)) (q (w 0x13cc47b847e9513 0x106c50b8aec91ef 0x15341d08386942f 0x1ff43f14aad8aa6) (w 0x2b161fe85048fc7 0x1c2a563c5ff1195 0x69c0c74ae786aa 0xb2c05582c6960f))) (q (q (w 0x2c860f9859a9613 0x44c08a81f700a5 0x45638d88068227 0x7de07084e5024d) (w 0x124255dc6e31575 0x6cc3084b23925e 0x2d0e13f82649667 0x21c234ec63d0d39)) (q (w 0xe742074b53942a 0x2d5e472830c96ab 0x26a62f882a31351 0x246213dc27b05f9) (w 0x10fc58b49198546 0xd4458bc4970926 0x2d660ef898286a3 0x24625adc1cb15c9)))) (q (q (q (w 0x57c10f49198be2 0x5143ba4b5d82c2 0x21b41ff875296bf 0x152a5b0c229044e) (w 0x1512592c553164a 0xca429646f18de2 0xf3c1a883ca96c7 0x2d961bf855286a3)) (q (w 0x5fe0c3817f1305 0xce25b3c2570b55 0x16aa53cc31114f2 0x196c1034b698e1e) (w 0x2db612b829496d7 0x260a5b7c22914cd 0x21f218bc3170a26 0x2dc628e851f0b2e))) (q (q (w 0x125a144c5e30511 0x10fc2494b738852 0x2ce2530ca610852 0x10fc2144b3987a2) (w 0x2dde0c2886896eb 0x2c8a4dfc33d137d 0x2a5e18e84bd152e 0x2de628384c91225)) (q (w 0xfae18c86ad07d5 0x143a356c50b0a85 0x142c42e4b7b92c2 0x2dfe1a9833e96fb) (w 0x165a5c0c50b0b51 0xe842a94b838a72 0x18c3a64b858a9a 0xcc41de4b8780ea))))))))) (q (q (q (q (q (q (q (q (w 0x196632c820c9713 0x24aa5c5c07512d9 0x2ddc3fc492b830a 0x2e36065845896ef) (w 0x1e4a5b7c5fd16dd 0x1e325c7c87105ca 0x1e725c8c80901be 0x15325c9c81901be)) (q (w 0x32c5074b958ad6 0x2e662fe8896972f 0x1404283810b09ad 0x135e1ed83ba8217) (w 0x20f44448331077d 0x28d62fd8a349737 0xb644e3c9c70be5 0x6fc306864e973b))) (q (q (w 0x2c0038692973f 0x57c10b4ba19102 0x2e8e005800702c2 0x86c10b8043153d) (w 0x2e8a5d2cb09153f 0x2e941654ba3801a 0x16741d3897a974b 0x2bc24b4ba78b32)) (q (w 0x2eae14082c69753 0x2eb60d481a3042d 0x179a5d7c2f315d5 0x15bc2a64b0f961e) (w 0xb2a5d9c1c71763 0x2eaa4dac1c5136a 0xfa441e4bab84f2 0x26042ce4bb587ba)))) (q (q (q (w 0x2ee62b38598976f 0xee25ddc4c7176d 0xdac1dd4bbd86d6 0x2f0619887f2977f) (w 0x1d225e1c50b0ffd 0xea42bc4bc580ce 0xb1613082c4978f 0x2ab25e4c1a30439)) (q (w 0x7342a94aad839a 0x17a45e385ea9797 0x63403d8214978f 0x1024193418d8472) (w 0x24bc26a42398806 0x112c26883a5121a 0x71e0e38b9489ab 0x297a5e6c1a90b31))) (q (q (w 0xf6c27a4bcf8662 0x87402281d897a3 0x68c0b68bad17a7 0xbd43f24bd58352) (w 0x9a404f8ad68fcb 0xd3c00a802c95af 0xf7404584f7077a 0x159c4fa89a0802b)) (q (w 0x17a426a85ec805b 0x16ec17785e88117 0x2eac498897c869f 0x17ac17a815289ab) (w 0x13de20685030b72 0x16e4498c9810a01 0x2f5e2b385e893eb 0x120a5ecc1530a0d))))) (q (q (q (q (w 0x102c1934bdb86d6 0x2f7e07d849097bb 0x150a370c6e10a4d 0xdfc1e54be18372) (w 0xff403f83ca97c7 0x24062ff890097cb 0x2f9e26882f90bdd 0x5342ff82a314e1)) (q (w 0x142c45f873a94e3 0x234620d88d0917f 0x104618e83210821 0x1dea5f4c36b1125) (w 0x21ba5f5c86b08ce 0x85a5f6c77f08ce 0x15e42f74045808a 0x8725f7c321098e))) (q (q (w 0x10345c34045808a 0x1c542d64b8787f6 0x87238ac41b0b02 0x22820d3c1ad034e) (w 0x2e9a5f8c31b0716 0x4bc5884bf38a76 0x200c1ed87f29623 0x2fde020805497eb)) (q (w 0x1fca5fcc4bb11d1 0x1f9c3fa4bfb80ea 0x14360fa850c97fb 0x29a144c44b0511) (w 0x147c2bd40a78082 0x2ffe015818e8af7 0x296a561c5f91585 0x17d44ed4a5b89ca)))) (q (q (q (w 0x58e006816293b7 0x2762600c3f71705 0x13a45c649d98bea 0x16062708580971b) (w 0x252a3e0c4e30f81 0x13ac39b494b89ca 0x28662718a188e6f 0x2bb246ac4e511a9)) (q (w 0x13a457f4aed89c6 0x29ee0978a7a95ff 0x2cda39ec3590e79 0x137c5634b3789d2) (w 0xc5e0ae8316958f 0x2b225e8c5fb17a1 0xc843934ac98bfe 0x2cee28c8b3a8e4f))) (q (q (w 0x2c2a1bac31306e9 0x5645cf4b0b89c6 0x2a5e1928a96973f 0x2fca5f3c17517cd) (w 0x139c5684bf382da 0x255618d895495a3 0x1b1250bc4e3142d 0x139446046c58bf2)) (q (w 0x5fe0ab817e9183 0x29aa492c4e91249 0x11c43924a6b89d2 0x2a1e2738a868e4b) (w 0xdda3c2c4eb0f09 0x137400a437789d6 0x33c00280d0802b 0x3462fd8a2a819f)))))) (q (q (q (q (q (w 0x135a39cc4e10e71 0x13745e844d789ba 0x28ae0048b5a89bb 0x2bd245cc4e31171) (w 0x138449f4b5b8636 0x226e2fc889a927f 0x23425cec5f91739 0x139c55348d189c2)) (q (w 0x2f460f88578954f 0x1de303861f00ed 0x187e02584890715 0x1242601c23d176d) (w 0x142c2944c058932 0x30260158b06980f 0x85c02281f103b1 0x3036198852a9817))) (q (q (w 0x303e02c817b0439 0x5ec2978c0b0b31 0x147c2cc4c0b8a4e 0xcc44464c118a3a) (w 0x2fc419f4c139082 0x305e0268602982b 0x15342a5804d03a5 0x14d656e85349833)) (q (w 0x306e3a983df1065 0x30762a68b850af9 0x180a5aec00d16b9 0x211260fc0030706) (w 0x21bc610c8550b02 0x30961b585469847 0x152613c1cd1749 0x1fc04a40558756)))) (q (q (q (w 0x30ae2b985ec9853 0x592616c41b0b4d 0x146c003800b001a 0x30be0ef8aee82cb) (w 0x19fa618c159007e 0x14bc2e5467f8c7e 0x20c4ce83ce9867 0xb2c0258100933b)) (q (w 0xd6c59e404b9612 0x13fc58e453d8a7a 0x3f45d482c889ff 0x37406d860e967b) (w 0x30d607d84929753 0x1c1e4ec870713b5 0x12a59acb350d29 0x106c543404b8912))) (q (q (w 0x30e61b18496986f 0x1672602c4131809 0x3f454f4c3b87f6 0x10961988424953f) (w 0x172a61ec37f0e15 0xa5a144c28909f6 0xbbc16444fb84ae 0x2c003800e987f)) (q (w 0x582007c879001a 0x1eba620c00d000e 0x20dc006800b000e 0x20e40c287f29887) (w 0x311e06f8790988b 0x236261bc50b186d 0x1f9a378c1b90de2 0xdac42a47e78196))))) (q (q (q (q (w 0x3b46234c499066 0x2f844dd8294988f 0x26ee12b850b030a 0x14dc1c984331541) (w 0x16b42d48349033a 0x81c294852d0a8e 0x244428581b91376 0x1c3c33686f50dc6)) (q (w 0x61412b82950cd2 0x1da423388c09543 0x258c5cb87f70ff2 0x32c05d87709897) (w 0x1fbc0dc8800989b 0x3400387ba989f 0x50c3ba4c518016 0x86a0a1c7530f26))) (q (q (w 0x314e001802703b2 0x2ff262ac0e10f15 0x2ec3bc4bfd989a 0x20045df87f298af) (w 0x31464338c50977f 0x2c00680070d01 0x345d0468190ea 0x18c0c288ce9743)) (q (w 0x1dac3a588150176 0x2dae5b585f298b3 0x1cea62dc3ff0b39 0x32c14c4c5d8bea) (w 0x81c01b8b5898bf 0x37c5884c618416 0x319609986da98c7 0xc325d8c1c91761)))) (q (q (q (w 0x4e43ba4c678452 0xa8c09c830a98d3 0x95612a829a98d7 0x59a1d5c3ab0af9) (w 0x9ce28c819504e6 0x233a2bec5bb1201 0x1af461148cf80ea 0x89c03188ac98db)) (q (w 0x2d9e20d8b66915b 0x210c3c784c50bd5 0xdac4434c6f90a6 0x31c61de83bb0662) (w 0x120a639c1390ef1 0x2ff451847e18fc2 0x17e42ee4a318fea 0x31de254869098eb))) (q (q (w 0x2e92536c2df14d9 0xdc0e14c7983f2 0x12b4254869498f7 0xe161c2855298fb) (w 0x31ee1038c7b0415 0x62a63bc4ad18ed 0x3ec5544c7f803a 0x320609c87709553)) (q (w 0x13d2641c6f50a85 0xe041e54c85893e 0x31ac3b84c8780f2 0x3a43004c898d06) (w 0x3236124899c9917 0x322231ec63d1595 0xb642fc87f50c36 0x155c6418c5c9597))))))) (q (q (q (q (q (q (w 0x8ec11b86b498bb 0x137c0a08944991f 0x13ec09082ba928b 0x199c33a861b0243) (w 0x214412b82d90bf2 0x245c1bf89569923 0x32561fe85069927 0x141c28184c90471)) (q (w 0x17e46488c88992f 0x12d45a04c9185b2 0x21241fd89cf12aa 0x1fd44c38c909933) (w 0x1a0c08e830a9923 0x326e30d86771496 0x95c33386750241 0x202a090cc9b1912))) (q (q (w 0xa3451b46679922 0x2ff414c4c898cee 0x326e02c821c9923 0x85264ec3ef12a9) (w 0x5ec49b421582f6 0x24de10d821d035e 0x32162fa83e91909 0x86264fc0c70c01)) (q (w 0x2ff414b4ca1835e 0x2cd61f08b349947 0x2c1a652cacf125d 0x244c2804ca7804e) (w 0x32ae21985b69953 0x2142321c6430c11 0x32b63fa880b04ae 0x2ff411089a7060d)))) (q (q (q (w 0x269e3fa87710546 0x269c5078059126d 0x1fd45fe89a90546 0x142c42549378ee2) (w 0x245c246837f109a 0x28c24d3c8a91086 0x16ac20989a713ee 0x210c2f585af0b52)) (q (w 0x19a430b870f1152 0xb4442884fb0cde 0x1dc45fe82a3126e 0x199c42987f51016) (w 0xe3c3464669995a 0x12e44ab4937885e 0x14e45db49a792c6 0x31c01b89369353))) (q (q (w 0x120427984f50182 0x49409382bf14b6 0x18bc33a86c30daa 0xafe07686830d0e) (w 0x13cc16a842f1209 0xc3c1c784810526 0x184c3698c6b0fae 0x18bc15f866b1276)) (q (w 0x1c0c2ff86310c66 0xd0c42280ed1152 0x131426884cf1086 0x1ec442488471042) (w 0x318a149c2a30932 0x1e3c16b80df0f92 0x269c3b88bfd0526 0x1fd44058cad0cd2))))) (q (q (q (q (w 0xa4e640866710a6 0x278415fc4710a05 0x46e224811a885f 0x2142224c2570ced) (w 0x31c0944667936e 0x394074860100de 0x2b1c64487470c2e 0x19a60a089450e66)) (q (w 0x19a6334829f1289 0x2112343c2291135 0x211c41089630cd2 0x17e43ed87f50f62) (w 0x214a334c85305b2 0x199a3e4c80b1596 0x212a091c20b0246 0x194c33a8123030a))) (q (q (w 0x320416c8ac30d06 0x25544f48c988247 0x103462d8539187a 0x8a4113884f0e9e) (w 0x245c4ab81230442 0x202c42486690f92 0x214c14987db0fea 0x13be19484ee8247)) (q (w 0x14a429683490a6d 0x25bc1d483268ccf 0x39464546698b36 0x327a3ebc6090f93) (w 0x29cc4f449058182 0x127c2ed4937992a 0x271e0dc89c6934f 0x141a4fbc9e911e5)))) (q (q (q (w 0x13344898acb93d2 0x13344f44bb78992 0x2512644c5050a0e 0x261c42289458bfe) (w 0x16e44c84c8b8fea 0x16a465585ac992b 0x190439081791933 0x289264fc6090c22)) (q (w 0x16dc63784370876 0x183405085ab0b5e 0x1c840db82b3002e 0x59c30882070416) (w 0xa6c150830105fe 0x19c4428825716da 0x28e42f9870f0cb6 0x1ec44238821030a))) (q (q (w 0x21142ff89630b9a 0xb5c16982d505a2 0x1fd44058c8b1096 0x289609182930fb6) (w 0x1832637c92f0bd5 0x81a645c06f00d2 0x159c2cd4cab8362 0x1d3c0a889e0995b)) (q (w 0x21241148227109e 0x32c626785ec995f 0x19a2648c6711921 0x261c3fa4669888a) (w 0x48612b81209967 0x255c65785b913f9 0x2ff409c8a4b1232 0xb5c3c784cf0ee2)))))) (q (q (q (q (q (w 0x1fd412b812105a2 0x54426788e88243 0x3b43a7878f1086 0x28c403180d901be) (w 0x1dc45fe8139141e 0x17c43fa82571092 0x202c42889870242 0x48c14987db0fea)) (q (w 0x24342814121944a 0x265c02483508247 0x14ec35a40498aa6 0xc64360846e8527) (w 0x7ac0fa854e8633 0x16742ba8b0288df 0x10145ee45758b36 0x17a22bac5750d83))) (q (q (w 0x16b2142c2850502 0x134c2b249198a16 0x283e1c9856489a7 0xf1a512c2290e65) (w 0x13444e94a3186c6 0x2c0e2dd8bc693a7 0x142c51c89b90a8d 0x32be376866697bb)) (q (w 0x1cf45484cb58c22 0x32e64f48502996f 0x3222201c40313d1 0x97a65dc4c91302) (w 0x19459b425f8cca 0x32f60e28ba68ccb 0x3ca65fcaa3052d 0x872313c6070c4e)))) (q (q (q (w 0x14ec4014cc18106 0x87402e4cc38fc6 0x88402c817b0406 0x56c051825e998b) (w 0x331e19483c684bf 0x3326150822f061d 0x28be0658a2f0db5 0x19f2175c67f05d5)) (q (w 0xa7c304467f8662 0x1ac03886269997 0x11941eb84da999b 0x16459b44db8656) (w 0x1d341ed875c999f 0x1bc3b34cd1976a 0x14ec120859c99a7 0x1ed43134cd587fe))) (q (q (w 0x3366151878099af 0x310266dc1c91729 0x11442404c418016 0x2c0804cdd8d92) (w 0x248c2c04cdf801a 0xbcc1778c5099c3 0x232c66e8a3699c7 0x11e422c4cdd940a)) (q (w 0x232c5028a370d7a 0x2e864408ba099cb 0x1aca615c2f31855 0x293a359c04d0a92) (w 0x127c3a84a4f8452 0xb9444b4ce78ec2 0x38442f4ce98f3a 0x180437d4ceb8f3a))))) (q (q (q (q (w 0x33be01d81c299db 0x337e6208cdf059d 0x33c625784ab0d29 0x3372679c5ff1089) (w 0x19cc1544cdd81da 0x185c10088d48553 0xb64465889b1476 0x15c4519467381da)) (q (w 0x33d615982089467 0x33de42180cb0fed 0x120a67cc0e70d19 0x28e445d893b071e) (w 0x140804cfb893a 0x58c66f4cfd8006 0x33fe07687ee99bf 0x2892339c5f90ce5))) (q (q (w 0x2a0c2404a258bfa 0x6146064a838906 0x3406198852c981b 0x20f2681c0370c19) (w 0x1b42682c83b0aae 0x1b460058007001a 0x1ac2683c4c50bd9 0x34260058007001a)) (q (w 0x1832685c14b0f19 0x2cda077c0ef01e2 0x126424a40f19282 0x125620984949a1b) (w 0x1202687c4150d19 0x344620d8581023a 0x344e07583710909 0x6b468ac1eb1881)))) (q (q (q (w 0x34660c28c069a2f 0x346e09a813f0e85 0x347640c81b9111d 0x1df268fc8d51039) (w 0x2f46724d21829a 0x1c3db4ce588ce 0x1d8a3dbc00d0016 0x342209ac13b026a)) (q (w 0xf6c45e4d0990fa 0x1ede42c87b69a47 0x349644b84b10f39 0x349e3c0846710a5) (w 0x1e84420807503ed 0x341668288409a53 0x34ae0938a0317b5 0x3062696c37f1649))) (q (q (w 0x265c60f4c198ace 0xb2454b8a48932f 0x292607d84c517be 0x218a54bcd1f10c5) (w 0x1d2a60fc81d01da 0x494031875101da 0x112c2df4d1f8252 0x20fc1ee875e8b7f)) (q (w 0x7460e885529a5f 0x1e2c698c0e11019 0x287c45487909a67 0x1e6c28582469a6b) (w 0x3644b580df0f3e 0x1b463cb86d092d7 0x34de3be8467109d 0x1e3a69ccbeb1099)))))))) (q (q (q (q (q (q (q (w 0x187a233c76308ce 0x7ec02a461f873e 0x7ee0fd83aa80ab 0x2e22139c15704e5) (w 0x138c5de43ab89ce 0x13962728d129713 0x2322467c4eb119d 0x136464248c98bfa)) (q (w 0x14d628a853489b3 0x30ba577c15915dd 0x13a45cb4bbd82b2 0x18f628b863c972f) (w 0x335a4d4c31d1351 0x4f44564c2f9046 0x134e28b84d2915b 0x31c226fc4df0cd5))) (q (q (w 0x56c126466b89c2 0x15d60ba8574849b 0x2922275c4eb1715 0x12c1654a4985ea) (w 0x2e2e2708d108097 0x2f6a4d3c5f7134d 0x17f45274bdb89c6 0x13862708714949f)) (q (w 0x19a2384c5f50e11 0x8fc2ba46699822 0x138e2718a828aeb 0xeaa212c4e70849) (w 0xc8457844e787ba 0x10fe39a8429087e 0x21aa0f8c1f11881 0x1a9c1d547158aae)))) (q (q (q (w 0x2bc607187a09507 0x46e264811b0a05 0x1e72638c1370e85 0x4bc6384c85825e) (w 0xcc442d41318262 0xeaa638c45b0b02 0x7e460e43df87be 0x1e64071885a99af)) (q (w 0x344e25c85049a23 0x28025a5c0011695 0x2e4c5004d3b81be 0x249269ec84f0efa) (w 0x1e044208c1300ca 0x50a69fc8530ec2 0x32143be41439a36 0x346e01f8aee990b))) (q (q (w 0x153c6a0c2110795 0x350e06f82ba8a9f 0x263a5e9cbd3042d 0x4fc4fc4d4582f6) (w 0x351e0e28c4093f3 0x1daa6a4c229040d 0x73c1c24d4b829a 0xe162628490839f)) (q (w 0x340a6a6c2d115f1 0x20fa681c167002e 0x5742d64d4f8662 0x1345974d5182b6) (w 0x246620d8918965f 0x160422d8d4f1115 0x26640f68c189a9f 0x32962f28ca49aa7))))) (q (q (q (q (w 0x9fc5164d559822 0x28b64c883c484ff 0xe1a6abc29d1289 0xde42474d598782) (w 0x356e2858c24891f 0xf323f4c07f0fd1 0x107c6874d5d87fe 0x357e1948d5c9a1f)) (q (w 0xf340498357151d 0x24e1ff80790c06 0x2132643c3ff190d 0xde44f44d6189d2) (w 0x35961bf83509ac7 0x27f26b3c4e90241 0xdfc2a98abd0586 0x35a609c876e93fb))) (q (q (w 0x87410f81a91a8d 0x258c4898a4c9a8f 0x35ae4868500949b 0x212a6b6c4e911e1) (w 0x13a44274d6f89d2 0x2407f8a609ae3 0x35ce017836094c3 0x35d619083a10e45)) (q (w 0x165a6bbc1cd0485 0x124a6bcc51d0a3e 0x1d3a6bdc3811446 0x13a44054d7d89d2) (w 0x35fe0c28d489017 0x27a26c0c4e90fe9 0x25344b18917193a 0x29826c1c9630a02)))) (q (q (q (w 0x8cc4ed4d858702 0x142c50a86ef0e0a 0x362627488509b0f 0xf4424683631b0e) (w 0xff46be83fb1ae2 0x258c48b8d83122a 0x30ca6c3cd6f1ac2 0x185414b8589053a)) (q (w 0x1c5c38987e70ce2 0x48440582570b5a 0x16262ab8d810be2 0x1a7c3838adb06e5) (w 0x964163860f05a2 0x5640d7803f0496 0x28542a185ad0626 0x276c38286ef0e1a))) (q (q (w 0x35b400882330aae 0x362428585891b0a 0x361c2098427137a 0xebc23b8d611ade) (w 0xfec6b88d8107a2 0x24541fe8d7d1226 0x253448b8d8312c2 0x360c1fd8b5112c6)) (q (w 0x27f2189c91712c6 0x324c2498d671326 0x244c1898ab30b72 0xfec1fa83ef129a) (w 0x255c4b189171b06 0x12ec274878e8627 0x212274c31312c6 0x2cc42a9808d0422)))))) (q (q (q (q (q (w 0x26a41bf8be3149a 0xc9c48384b91682 0x27a44e68993096a 0x253448b8313096e) (w 0x2d8c1e2408592c6 0x28542d483630516 0x1cac36e86ef0e1a 0x155c28585f10bae)) (q (w 0xd8c17289788b13 0x16bc2e58355078a 0x155c285829d0b12 0x361459e8d6c8b13) (w 0xe644ec880b05a2 0x155c27484990be2 0x264c48b8a9b1ac2 0x12e448a80851ae2))) (q (q (w 0x28422ebc31312c6 0x273409687310d12 0x264c54d8d610b12 0x36246b780851ae2) (w 0x12e448a890709d2 0xc9c24c89171b02 0xc4c25b89e9096a 0x270230ac94d12c6)) (q (w 0xb2437c824b17fa 0xb441b18489142a 0xe644ec85d71016 0x142c2f8833d0c2a) (w 0x2a6c6b085890aae 0x35bc0428d711326 0xc9c2748d8913d2 0x253448384b5096e)))) (q (q (q (w 0x36044b184b9122a 0xe661898499122e 0x202c164824b1945 0x1be416882db0ce2) (w 0xd8c2448a1512f2 0x155c2c48399078a 0x35c454d8d610a16 0x27a44c98d6f010a)) (q (w 0x24546c084991b12 0xc9c48b89070972 0xc4c25a84b7129a 0x2164ab84e912c6) (w 0x16741b081ab005d 0xb6e17289d8805f 0x165c0d681eb1aed 0x2d02189c59b0a9a))) (q (q (w 0xb6c40143999af2 0x16260e5894289d3 0xc9a2ebc39d0711 0xaac2e545f190fa) (w 0x5dc0b885210a3a 0x185614e85ca8557 0x1a7e3b581450f15 0x218a30dc0850c35)) (q (w 0x3b424046dd95e2 0x1943b046ef810a 0x2ec15182e88e0f 0x5443b5874b0466) (w 0x1bba174c085025a 0x232a386c8a91406 0x1cc636a8713810a 0x1d323f3c14110d5))))) (q (q (q (q (w 0x226a0a7c833029e 0x21445b480b810a 0x22de09987909137 0x2812465c1390ec5) (w 0x61432c4915810a 0x50442a4659810a 0x11bc1d288de922f 0x4e43a0446f873e)) (q (w 0x21445d4741827a 0x232e09988ca9177 0x217a38ac71510d9 0x285246fc83107b6) (w 0x2d7c3c9494d86d6 0x5046344135826a 0x21448e812492af 0x25862b38ace923b))) (q (q (w 0x34824b1c2290611 0x4cc3d0497987b6 0x27062fc8862937b 0x1d224a5c94b0f19) (w 0x34aa4e6c759030a 0x352c4074a05810a 0x1c5638a8870949b 0x2e92578c5f91731)) (q (w 0x2cc6185822105a2 0x1e025a8c0bb0ef9 0x6144014b5f96de 0x2144854b639112) (w 0x2cc6598830e9217 0x281a5cccd0b1065 0x14ec2cb4a07810a 0x141c2068130974b)))) (q (q (q (w 0x10343af4c33825a 0x324e09681490a0e 0x4a2092c0850249 0x21422b4129810a) (w 0x13ce04284f288af 0x4aa093c085024d 0x214241412b810a 0x120604284808907)) (q (w 0x13d223fc08508fd 0x21427844f5810a 0x116e042845a89e3 0x116222ec08508b9) (w 0x2142424459810a 0xeee04283ba890b 0xee21dec0850779 0x2141df43b9810a))) (q (q (w 0x25b6042896c877f 0x229a4a4c0851291 0x21450f48a7810a 0x292e0428a4a943f) (w 0x28e22f9c0850be5 0x21439d4a39810a 0x2b560428ad48e77 0x28da51fc085147d)) (q (w 0x2145694a37810a 0x176042805c95a7 0x22f25cdc0851735 0x2145ce48bd810a) (w 0xd9e0428366973b 0x194245fc085117d 0x2145384651810a 0x2c460428b1094e3))))))) (q (q (q (q (q (q (w 0x28f25dfc085177d 0x21462c4a3d810a 0x19de042867698b3 0x318a3f0c0850fc1) (w 0x21462e4c63810a 0x271e04289c698bb 0x1a1a384c0850e11 0x2143994687810a)) (q (w 0x2f760428bdc8e67 0x33725b5c08516d5 0x2144954ca3810a 0x33160428cc49257) (w 0x28ea66ec08519f5 0x2144564a3b810a 0x1cbe042872e915b 0x3392339c0850ce5))) (q (q (w 0x2143c34ce5810a 0x28960428a248f0f 0x31c2224c0850891 0x21469a4c71810a) (w 0x342e0428d1e99f7 0x353a520c0851481 0x2146914d1f810a 0x233604288cc9a43)) (q (w 0x23da4fcc08513f1 0x226c50c4085810a 0x54c479489b8bf2 0x133c23985391806) (w 0x23de440890d098e 0x273c691ca4313d1 0x225444c83fb121a 0x17fc2fe85f910de)))) (q (q (q (w 0x38448e4d2b9102 0x172c0c2829d17fa 0x177c430879f0fd6 0x201425c84cf11ee) (w 0x23de29c84731116 0x23dc48ec5f91131 0x2e0c4e788ed025a 0x120a69ac3fb08e6)) (q (w 0x4b40708a091406 0x27ac3cf88ed10c2 0x220424c87a313c6 0x171459f4d4b86c6) (w 0x273a59fc3fb13d2 0x34d43858b3f1a96 0xfec4408851100a 0x1e7c64988f6967f))) (q (q (w 0x2e0c2808473099e 0x22046b548f788e6 0x220447b890d1a46 0x324e2e2859691ef) (w 0x260247bc8f71239 0x101c44087a3057e 0x201407883aa857f 0x4b4032888b10a2)) (q (w 0xf4459f883f057e 0x1512078c40d0ebe 0x85c43081af06d6 0x89c209805d141a) (w 0x26e4490830708ba 0x1aac35186a50d12 0x17215fc891107e 0xeac02c80671a8e))))) (q (q (q (q (w 0x68c3bf80bf057e 0xa741408ba105f6 0x163c2b982d10b96 0x201419885550a1a) (w 0x220442885e70bd6 0x5244d083d1107e 0x17215fc88b0f3e 0x2e8602c80670436)) (q (w 0x2cfc48685b9057d 0x10343af8401080e 0x3c4440898108e2 0x116a078c91d11ee) (w 0x17e442942bf8d7a 0x223439f845691ef 0x35e46b1473f9826 0x201a48ec3fb163a))) (q (q (w 0x17e43c04b3f8bf2 0x22326a3c0bf1a6b 0x31643f74d4b8bf2 0x353e28d898098b3) (w 0xa6a442c5f91109 0x19c3b04d61988a 0xefa6b3c5f91082 0x2102370c3310dc2)) (q (w 0x2f469a4d6b8bf2 0x35be10e805c9adb 0x1f826b8c5f91125 0x248c22e4d7781c6) (w 0xd061a08d729afb 0xd826b9c5f90ec1 0x1ffa010c0290042 0x1402014c84b172e)))) (q (q (q (w 0xfe40944b9793d6 0x63a6c0c3ab0d56 0x872013c21b004e 0x360e0c78045010e) (w 0x1ffc40a82570051 0x10042c78a648053 0xaf447c83669b0f 0x18c449d848091f3)) (q (w 0x295652a85ca9b13 0x329e10b8ca70435 0x2104418841b1295 0x19ac426494b905e) (w 0x22a462a4d8b86d6 0x18c3a74c55824a 0x363e03281289b1b 0x11ae235846d0d29))) (q (q (w 0x141a236c0790799 0xe6c2c64d918cd2 0xf84369870509ea 0x364e03a83bc8737) (w 0x36561e9849d09e9 0x1e7a6cbc49913b1 0xef26ccc89905ca 0x8cc3af4d9b9282)) (q (w 0x2a605481189b3b 0x183a6cfc0df024d 0x13d41dd8c7d007a 0x10c4052868c9b43) (w 0x1a360ca8206814b 0xec00e819516b1 0x49c1058209013a 0x9bc1fc865b0252)))))) (q (q (q (q (q (w 0x2c862b98b2096b3 0xc3229ac19f0a69 0x2d66344830f16b2 0x2dc06a809b0249) (w 0xa7c16983088137 0x6c40db860d02ce 0x82c104817d0306 0x20fa184c6890cb6)) (q (w 0xfe42f94da3878a 0x369e4998a389b4b 0x1dfa6d4c6890be5 0x7340d04dab8272) (w 0xc61af80309b5b 0x35621afc1b9147d 0x29c43bf4d59873a 0xd641a989fa9b5f))) (q (q (w 0x365e1688d969b63 0x24b61d5892d15d9 0x2cb26d9c41b140d 0x28ba6dac40b080a) (w 0xf441dc4a2f84ae 0x36e620d84849b6f 0x1726ddc2810bd5 0x2b8435a4dbd8476)) (q (w 0x280c2424dbf8242 0x2a1e2858a869407 0x280253dca7b0ef9 0x1e0409c80bd19c2) (w 0x117c69f4ce188be 0xca402c89249a7f 0x228a4f6c9ed0796 0x16435d88c50dc6)))) (q (q (q (w 0x223446085810a16 0x224c5a489c10a5e 0x34fc4f6837b1ac6 0x3224539812d017a) (w 0x23dc238845f01e2 0x22144f484011a6a 0x338269fc90115e2 0x27b46b189c101c2)) (q (w 0x100447b845f01e2 0x514578888513d2 0x240469a8d3f0f42 0x142c2a5889293db) (w 0x22344c9852f0e7e 0xea44e085970836 0x11cc22f80f113be 0x22144f4840111ee))) (q (q (w 0x277e4f6890115e2 0x166c1d6809102a5 0x22144f484010a0a 0x2702048c90115e2) (w 0x15a44498aa70e4a 0x3c444680910aaa 0x35ac69f88f708be 0x22144f489df13da)) (q (w 0x1592048c90115e2 0x151c0f0803719da 0x1af44dc8ad10a82 0x107c37286df0d52) (w 0x14bc39f85270dc2 0x3c4449850b0b2e 0x1f3c1c6845f0afe 0x22341b18d6b105a))))) (q (q (q (q (w 0x100404883a11826 0x23dc578888513d2 0x285a1d6c9ed1202 0xeb41be89c101c2) (w 0x35ac0488363111a 0x3c469f87a113da 0x22144f488f708be 0x2462fc890115e2)) (q (w 0x5bc0d485bf14a9 0x2341088a8c875b 0xdfc5f185bf8aa6 0x16fe2df83ca8dbf) (w 0xfe459f812d199d 0x16fc1b1847f0d96 0x1b7c4e0841b0932 0x264c61d8a1b075a))) (q (q (w 0xfec0788885139e 0x2404578809111da 0xca46a388d08dc3 0x16fc1b186e1079a) (w 0x2cfc1d686df1382 0xfec4768c3b1436 0x22144e789930932 0x240457880f10122)) (q (w 0xca46b688d08b7f 0x27ac1b189c10932 0x3c444289cf0e16 0x14e448083fb0122) (w 0x1b8657888f70b7e 0xf3402c8b37167d 0xfe4476812d0dc2 0x1c2c1b1847f0d96)))) (q (q (q (w 0x3c420d849907f6 0x16fc29c89eb1382 0x24044e7888511ee 0xe1a2dfc09115e2) (w 0x17e440e4387873e 0x11740698d348dc3 0x1b1c3168921020a 0x1b741b3893f0d96)) (q (w 0x106c2fc895b0f42 0x240457880f11382 0x4b42fc8d2881a7 0x24042df80910a0e) (w 0x351c22e86bf07f2 0x1b84556805d167e 0x1264283812d01a6 0x35ac6a583311326))) (q (q (w 0x106c04885010b7e 0x2bc407888f71382 0x34c37041059202 0x351c468836303a2) (w 0x2bc407889c1025a 0x141c0828b3f1202 0x352c19889930932 0x35ac04889010a02)) (q (w 0x2dca082c8f70b7e 0x2f620e8c009132a 0x2c9460189010122 0x14e425a899303a2) (w 0x1404442810513d6 0x74657880911202 0x63c0118bff06c1 0x1740c288ce86cf)))))))))) (q (q (q (q (q (w 0x24046a58507025a 0x742316c2210122 0x18b410f86390a92 0xeb459f8d4706ce) (w 0x27ac29c8b831352 0x16fc6b588f7020a 0x24448088850a02 0x18e437041d195e2)) (q (w 0x106c12183670e1a 0x27042b583ad17fa 0x54429c8b831352 0x23dc0e887a30976) (w 0x140424c8507025a 0x24448080f1110a 0x2a1c6b841d195e2 0x14e44f589c10836))) (q (q (w 0x35ac47b8a1b0a5e 0x14046a584990b7e 0x24448080f1110a 0xeb41a0462d95e2) (w 0x54429c89a90042 0x2341a046c78f46 0x14e44d48021075a 0x744363810513d6)) (q (w 0x221428385010c5a 0x16fc048890115e2 0x24846a3845c820b 0x106c0e8cb3f0d4a) (w 0x352c4e083310756 0x23dc078888513d6 0x101c1e885bf1ad6 0xeaa1d6caf11202)))) (q (q (q (w 0x23dc6a5833103a2 0x1641e885bf1ad6 0xfe4093462d820a 0xd8c06c83bb0d56) (w 0x106c4e0848d0922 0x140c096862d0826 0x240457880f1075a 0x16fc6b588f70122)) (q (w 0x18b602c810507a2 0x734370813101a5 0xeb46b3805d0436 0x264c1988a650b26) (w 0x12643d189eb1a96 0x10342df8d6b11ee 0x2bc408284070802 0x34e3168901110a))) (q (q (w 0x2d9c14e85af14a9 0x1adc338870f09f6 0x361c20d845d0d7e 0x4142df88851382) (w 0x351c57880f11326 0xeb647b8901167e 0x1af41dc8ab708b9 0x19b6336866f0d4e)) (q (w 0x165462085bd14a9 0x8740e3821f0476 0xa740bd818500ba 0xeb433684fb0536) (w 0xf442df8d6b04ae 0x18b444281051302 0x2bc407889931a96 0x24040698b3f1a8e))))) (q (q (q (q (w 0x250436d41c791ee 0x12441b180d90772 0x359c1d543ad891a 0x267c35d805d0d4e) (w 0x299420d859308ba 0xf442df8d6b1382 0x18b40828401081a 0x2bc407889931a96)) (q (w 0x23dc4808b3f1a8e 0x172337c1c70dc2 0xee46b3836311c2 0x16fc6b588f70756) (w 0x2404578840d07a2 0x117420983ac8d8f 0x19bc36386a51242 0x2cfc6a381c70dc2))) (q (q (w 0x16fc6b588f71a96 0x4b4316810507a2 0x240404880d30a06 0x71e1988d4a81a7) (w 0x16fc6b588f701a6 0x2c0038b5c81a7 0x1afc1fc8d8e875b 0x4b459f8d4708ba)) (q (w 0x27ac50685030826 0x16fc6b588f70122 0x35cc44284070802 0x24045788105081a) (w 0x7445c4409181a6 0x3c404889c10836 0x35ac47b890115e2 0x35c408283d10b7e)))) (q (q (q (w 0x35ac47b81c701a6 0x366c6c740918b7e 0x10402a40d380ca 0x30a204ac3cb012a) (w 0x2340a94105847a 0x7462ff8c50838f 0x17f443645bf83e6 0x17fc5b0462d8bfe)) (q (w 0x21bc55087f88cdf 0x2194412886910d6 0x1b7602e86c78bfe 0x5dc0b8817503a1) (w 0x17a417981d08dc3 0x75a372c091069e 0x7ac597838b1a82 0x17c62fe85f08e4b))) (q (q (w 0x132c39283fb07ea 0x310239fc091098e 0x16e42e581a9050a 0x7ac2ca85931322) (w 0xc6c1cf870a8f43 0x18b437087a10e4a 0x2bf2416c0910e7e 0x18b42b885970b82)) (q (w 0x221604885010e4a 0x2441fd86e10f41 0x172c2dc85f08f43 0xfbc10881a70352) (w 0x18b4122824907ea 0x7ac41688850f42 0x1a78122 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053941280395296874),(10,32156760615999101144776266769758340247714883837966),(16,8560262142083443318919),(19,792729753094520999),(20,6862706765455952183310),(22,1139543212648267957),(23,596757224603021240072737521798),(24,119308287025286),(34,96768768655499),(36,71032804635591001771688075),(37,8154375214670621786268),(42,130302598029450),(46,1425454),(48,1630397080600928354),(59,1582191371073917348503010435743750),(66,316941969902793790644325793824),(69,9335115476167445512380),(72,2064513),(73,72845418304483587899089030),(74,586846450401634976841080094856),(77,86448526675474819022266387),(82,16617236416925606785221221818539524102),(83,111611974123661),(84,66498705451566761984024716),(86,120960977551507),(90,604181238061297200779339464850),(103,151),(104,13577312604388663763017),(105,2951834874649145163793),(119,122407096840672632358789126),(120,132506251698290),(124,13355924648406880313355),(130,72845455409657410814574728),(131,212523165492200682788326650029407069528578917757329434),(133,623989789920938291659305222299),(137,544755278406032920444406988938),(138,9297595912347154038816),(141,8301994203254759858316),(144,1523798),(145,9335079445721628868768),(146,157232310468630),(147,157232310468622),(148,157232310435854),(149,157231907782670),(152,10470162465),(154,15033663521),(161,123155772473377),(167,1008919575892967457),(175,91819019944070),(176,94018043199622),(177,1026919683100868776),(178,124806650757288),(179,14905419600110310195234),(180,92918531571846),(181,99515601338502),(188,194620672491619),(191,2089335797133173826439968242941962),(197,10847144907794660253702),(198,788223404620783751),(199,11275657350),(208,96218677321870),(211,579421832812652748226459467905),(223,10994520702001000833034),(224,10994736874783114616842),(225,10994736881380184383498),(227,97317584863375),(231,1058470171944280203),(232,1008905284121591937),(233,837765199746654346),(234,1053944579064430763),(235,1053937981860438154),(236,1053944578930204810),(242,1058448728716075162),(248,1067478468093370536),(251,1288079523354746894),(253,138554573168781),(266,792729753094307879),(284,1026944424327389329),(291,7505387898412236316570225952514146),(294,2028404386284037923462673126735878),(298,11437247068317056942099),(302,11289668611578937106450),(303,282270278373146871828672757766),(305,12483723443),(306,12081062034),(312,53329938096157),(313,1819518574713471015),(315,517250467903342506548398626695164291776578),(317,1135011021960085660),(319,139102986346675),(322,139104060121269),(324,8560302681626110263457),(329,1085495615381930070),(340,14462504088657352523800),(341,1876184),(351,1932092624492609558),(354,6936818044362321772691),(365,14020088508102268911645),(371,9335137992516986142927),(372,4564002723181297100501243107164215),(373,2515266397298923014271456770277404),(388,589390329183402363656569190938310137233422),(393,72846488553454369890590864),(395,29922832695026112912244742),(396,247614909629780805311978291224),(412,12027664488512367419398),(413,2068998919981883390543564107759622),(416,574469467897449024227233628294),(423,139104060137653),(424,8412701699742960402574),(431,4722848400468722704410),(435,8560262142083443523751),(438,2028466290842674116885172300431366),(441,12175256455500821782538),(442,262473514573395310948597170186),(443,3813882065300745560858799776979029577131638818),(446,129207717552333),(450,1139531116342124698),(451,995415378242396298),(460,76171219020324041007947980),(461,124524082295749764014538784),(469,12322888959833724805134),(470,8412526041763293757582),(476,1504246261309063238),(477,1504246261309063182),(478,1504246261309030414),(479,1504245711217672206),(484,53332287348790),(495,100949475365900790123339790),(501,2271877492634163252127011237855298),(505,1026937277300465809),(508,3547423),(513,1026944424662933649),(520,1080981022584717456),(529,12470404365078758055954),(530,3813882065134531181969828853543102339344777250),(535,1085492869623152800),(540,15089733922307694616582),(543,8634062628074497917066),(544,1103511116020621519),(548,4722884429816101527578),(551,936862535436583047),(555,1540279456911474758),(556,1540279456911474710),(557,1540279456911376406),(558,1540278906820018198),(563,85768417255452),(565,123314123386405014953541657),(566,936862535235281035),(567,1085496717645291693),(575,1558296054712647754),(576,1558296054712647706),(577,1558296054712582170),(578,1558295504352788506),(583,8117553796213210980506),(586,990912328102002771),(595,2150183023526277184971203076702218),(609,1026942225773822109),(616,1139536064882999453),(617,307042983687456028022492430370),(618,8633918501343362138284),(619,12322934001327489499150),(620,106390084321065885076029457),(621,38689205287875036433350678),(622,12987016787981905813536),(623,38689205310393581574504470),(624,34760233285634986286137366),(625,57491443542417847953778846112267059206),(626,1558304301049856011),(627,100949106403997718168084494),(628,114856807863553935649718301),(629,576504186167099414),(631,1612416773058781222),(632,12987084341976316444752),(633,12987084341976316444704),(634,12987084341976316379168),(635,626470505961059944355604340923),(637,11437499272096421175318),(639,1013429227063165089),(646,130307833077937),(647,1139536065151500448),(664,1139540462862180509),(666,31738066224965565326655522),(667,1621357445551554600),(670,1080992017566744744),(679,71335294263840300300902575),(680,1062978719843696715),(689,13429734148749316948012),(690,13429788193594314162220),(698,132505379643537),(699,1135039063399416012),(700,1080994218401956012),(701,1135037413930541228),(702,134705208270977),(704,12618090910408166268950),(708,842269347116310662),(730,289712427268365146958739079202),(731,1675407238955171892),(735,8264992624319378292865),(747,1053957225595887754),(760,1080980472493310081),(761,3539072),(768,14351864145614343323654),(769,113813010628742),(770,14499438098204019736582),(771,14647012050793696149510),(772,14315123789751604543522),(773,2312442300355490579888528234397714),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,3449143),(778,134155989614649),(779,3514655),(780,3547451),(781,3383424),(782,3350793),(783,128657693171867),(786,3547417),(787,1825580289944514897476308764278790),(788,3318043),(789,3514653),(790,16107962497),(791,3383583),(795,2810177),(796,1058448728514674830),(797,14499591230488700059682),(798,277331515939561726010775109666),(799,14794739135668052885538),(800,3187043),(801,10884029392041627942946),(802,1062978718233223343),(803,3186987),(805,3219829),(808,576524531696156754),(809,3383599),(812,4722830383870988599310),(813,3547439),(815,2271877479334687806636249575604240),(816,3186995),(818,10551929466763845304337),(819,108816532138533191453835302),(820,1085489020795486384),(821,100953939423923432374001678),(822,770065203435651097029996232726),(823,8265082711152110477359),(824,3547447),(825,562999985160183840),(826,3383611),(827,576493741612089370),(828,32644945066126123295170586),(830,13208332681418425950255),(831,108202661326189092844003375),(832,98967590600806),(835,563012079788089376),(836,3547457),(837,14647165200672710262850),(838,11142090152090762821673),(839,3318099),(840,14942313105852063088706),(841,80273610948722),(842,15052993570294320398402),(845,3187019),(846,12212194965348715659298),(847,102265050841121),(848,3383631),(851,3481935),(852,3514703),(854,13355960682703672369194),(856,1080944184179867760),(857,130305953980587),(858,98967590600790),(860,11437373169657520111641),(862,3514711),(864,1085492868750647441),(865,3383643),(866,14020966716625668972576),(867,70730425169826757141266479),(868,3514715),(870,2515266406971510306941989988876316),(872,810742502202245148),(874,3514721),(875,1441220604195176496),(877,1288077325875019802),(878,70730425372498089778569272),(879,581900130853547722569569075361),(880,15369764993),(881,3481959),(882,9003074080640173670529),(887,1558296054712647739),(888,32644945066125572801159182),(890,3481963),(897,3394610777814538125334),(899,1134986279256711183),(900,563012083009585200),(901,114363102478536),(902,3394610782212584636438),(903,3416435),(904,35063092006408789468790858),(905,3506304),(906,9298240005718076661856),(909,563003285842886688),(913,120960977633482),(914,70730204164734479723012267),(915,1013423729370775712),(916,563003285842821152),(918,139104060408025),(919,576504185160384529),(920,2891904),(921,70372771102752),(922,8634062630277010899082),(923,1288072926284955665),(924,12618090910408166268998),(925,3473536),(926,9335137988668561154249),(927,579423948617354070653589086337),(928,1179681),(931,14315123789751940145186),(947,14942272563556993163270),(962,38688983926947801589170246),(963,2066283061724913541134),(976,72845750566587383755923585),(977,1026944424931295389),(978,13761568335255637671942),(980,80273610948662),(983,927821796849270862),(985,14315123807345938333762),(987,981883686357368922),(989,1008886590141939808),(992,100949254004974105169363023),(994,2842959),(996,14351864159359312551942),(998,11806492700365767835677),(1000,1135006073687965820),(1002,8412728726288929980573),(1003,2028404386283927211470834052063238),(1004,14905419600110645796898),(1006,579424855274829802577182949576),(1007,102816485294234),(1008,27808651491857247890653210),(1009,98967590600758),(1010,1139531114798727325),(1011,128657893703713),(1012,1085481321395208337),(1014,1058449279075868826),(1029,68723436552224),(1046,579422739580844984382902329473),(1101,563008783400951837),(1102,100949475365906288218857546),(1103,125359158403281),(1104,113813011112078),(1105,1612398074985767010),(1106,2629919),(1107,68722698223645),(1108,1288079525166710806),(1109,1058459725644046478),(1110,576491541783298065),(1111,1008908577555570715),(1112,12987084341976047943712),(1113,193520556769360),(1114,119859250511899),(1115,119857237147681),(1116,4722848418613416312911),(1117,576514084792041504),(1118,576514084523606048),(1119,4722884455657577693222),(1120,34759975017706602023297038),(1121,1026940026280878283),(1122,8412692695292820635790),(1123,11142297321521979711530),(1124,1441214006924009504),(1125,1277985),(1126,576510784042172438),(1128,34760011924705551143452694),(1129,1080949679992578107),(1130,1288079525166710798),(1131,1288082825849298958),(1132,11142315338119512449038),(1133,15033565217),(1134,1013423728900579470),(1135,8855419053355559501905),(1137,139104596893867),(1138,1445688469694529562),(1139,1139543212648366288),(1140,8412728728488691105946),(1141,1139543212648317130),(1142,1085491219751624864),(1143,1139513522008596634),(1144,80273610948694),(1145,1085491219751575712),(1146,15033442328),(1148,227808473316442479899583946778),(1149,3416379),(1150,1292566082363932698),(1151,123157785616442),(1153,123159933100122),(1154,14351864157160289263626),(1155,8412728729038447321295),(1156,9335079445721628926112),(1157,3440768),(1158,1139536065151606984),(1159,1139531116141191322),(1160,3481903),(1161,1026944424327389391),(1162,576514084792107040),(1163,123159932780577),(1164,111829881547431942942285874),(1165,1445686270402805782),(1166,1085491219953033423),(1167,16980418780),(1168,3449175),(1169,2810143),(1170,3247018808625516978190),(1171,9335151512112900833489),(1172,2547999),(1173,4722830383871055749134),(1174,284757342233196325944519417870),(1175,1139536064883155144),(1176,8892357587952868196564),(1177,3416445),(1178,16980418748),(1179,8412728721337906077841),(1180,9335137994166656278737),(1181,3416411),(1182,2842967),(1185,96218677100678),(1186,6510051384),(1187,18135953577280063425216534),(1188,594273482669123684320260833294),(1189,104581381537576552160452686),(1190,109412398870107956041179215),(1191,2974031),(1192,1085464828586500252),(1193,1139544861982859477),(1194,120410483581133),(1195,1835041),(1196,119853613244499),(1197,138548934582331),(1198,102265051201597),(1199,102265051299901),(1200,1139543212648112304),(1201,11806492730052850417711),(1202,8634085096041432768608),(1203,1008926173768187931),(1204,932347939015483531),(1205,61484137663797271182898203364256342043),(1206,70370891841550),(1207,132505715417264),(1208,3449203),(1209,8634058125027579117706),(1210,833263249520951440),(1211,119852807610407),(1212,1080917242319331361),(1213,1135037413930401964),(1214,102816753819802),(1215,8633918497494601515146),(1216,1085492869623087313),(1217,2028404384168011861222355525255174),(1218,2170465435547780508135207559380998),(1219,5771829303),(1220,1053944579265749130),(1221,1630433364417462346),(1222,11806492715209443434528),(1223,8633913992245169733770),(1224,1085492868750647503),(1225,227),(1226,129207784136843),(1227,129207784562827),(1228,1139543212648317098),(1229,139104059564125),(1230,932356185352691847),(1231,1058448728581857422),(1232,1139544862318485724),(1233,123151745228855),(1234,9335079442422691348680),(1235,14020088509750865256508),(1236,1085492869622997168),(1237,1914056233065988110),(1238,990912328639144083),(1239,986403781007851659),(1240,139104060407989),(1241,1139531663749259406),(1242,842269349196808334),(1243,11585073225236054728730),(1244,3416427),(1245,284758853980834193189330411567),(1246,138548935098401),(1247,1085481323139809415),(1249,13355960682153647882282),(1250,139102986403949),(1251,4722848401019082522671),(1252,132506722107441),(1253,1950089428668301334),(1254,79167991635984),(1255,1085491220020134095),(1256,1058466323049865370),(1257,9335079439123485261981),(1258,131953073455153),(1259,131951059410991),(1260,14020088508102268911676),(1261,13577366650333239574576),(1262,3449191),(1264,8892357587952868163744),(1265,1026942225639629000),(1266,72846340947973834312122568),(1267,1103507267595632840),(1268,125359426838732),(1269,1026944424931451080),(1271,123709555318944),(1272,123709823721632),(1273,139104060383445),(1274,76473598080714282603610328),(1275,8892357587951794331808),(1276,1585329197751664657),(1277,1058466322915647686),(1278,40546322231644941599426053730656018587),(1279,79168461463567),(1280,1288077324331466777),(1281,1292583126337929242),(1282,32342160285471891928596494),(1283,576511335945879578),(1284,10551947485560401297437),(1285,563003285842837578),(1286,8634067138824709456076),(1287,13429788193594314154028),(1288,1441220603993653277),(1289,7505387856700126030729720984199195),(1290,13356005721448725102666),(1292,12765709907790410670109),(1293,76171219020335037466517712),(1294,134702725243050),(1295,1288061931168702486),(1296,12765709902292852490266),(1297,114363102093451),(1298,62126433886240),(1299,262466865186225991416331452422),(1300,1139539913509298381),(1301,102816082509963),(1302,8892357580805170086086),(1303,34759827313132582266470426),(1304,936862535235256395),(1305,9335137996915099771085),(1306,13577312604388730871887),(1307,70370891874326),(1308,3408000),(1309,576493741612023834),(1310,576529479565672540),(1311,576493191252230170),(1312,4722929486155286315037),(1313,9335137989768072790221),(1314,8634058125577939419334),(1315,262466865186225991416331493382),(1316,139102919286941),(1317,576491542320398358),(1318,123157785034785),(1319,13577312604388260962351),(1320,9298244509318241714380),(1321,130307229155533),(1322,73753367385609378744508600),(1323,129206576603341),(1324,8670996659067816632520),(1325,1558296054712582203),(1326,896312544523829383),(1327,891425031278863905493223014470),(1328,120410080764043),(1329,1396163716999209010),(1330,8707921672962785788108),(1331,11806492698166207709209),(1332,9335151511563212128460),(1333,1012721393541574235948188811274),(1334,15089999657227509891106),(1335,16617114724944771795730637837180223498),(1336,53330005327897),(1337,123708816728209),(1338,1053937981860438159),(1339,442401),(1340,247614002861602096447494873094),(1341,10552618535651191218205),(1342,1085463728604979342),(1343,12175256455500821782571),(1344,1508769654561849426),(1345,15680196381248863199246),(1346,2941275),(1348,120411087610010),(1349,132505111232621),(1351,936862535571275915),(1352,70730204164734479723225288),(1353,8634058125577939419336),(1354,940873120095320660024565923891),(1355,86447494243346117275418638),(1356,1139544860908806301),(1357,9298240006267967594703),(1358,9298240006267967471818),(1359,8080516174183870578843),(1360,19109924334234076596652248870003597359),(1361,103366642786331),(1362,76473450479738995181469900),(1363,284758853980834210783664201807),(1364,8670960626971927077021),(1365,1288077323928805393),(1366,71032730812578761746538634),(1367,76473450479742294387597524),(1368,120410079993883),(1369,76473413581748347780825288),(1370,139104060408021),(1371,120960976576587),(1372,11806492736649853075488),(1373,128457260727661745998151750),(1374,76171182131347190535807180),(1375,1288114711418036256),(1376,1062978719844114637),(1377,1441220604195110944),(1378,1013430876330262673),(1379,3506273),(1380,1441205211099496473),(1381,1026944424058912928),(1382,132506990485703),(1383,132506990485680),(1385,1504253408134668358),(1386,8296332496021207130562548075782162),(1387,1378133375638200343),(1388,1085496717980950733),(1389,1630361895557636173),(1390,13318999609771288756258),(1391,132506990739537),(1392,139102986395829),(1393,12685041810),(1394,102815746965650),(1395,1049453076279804103),(1396,1855553418979311648),(1397,103366643843242),(1398,103367400792108542938767439),(1399,247605539200129040543652315146),(1401,8634067138824843673804),(1402,9335137998014477091020),(1403,13761721467540317995042),(1404,1441253594174554144),(1405,2150183021712667094620374800023562),(1406,1139544862318362829),(1407,1540294300318351379),(1408,1085496717980852429),(1409,9335133493863080435884),(1410,120960977633355),(1411,15637733510),(1412,103366643761299),(1413,38689869442725882091987023),(1414,8892393620597372199057),(1415,139104597278893),(1416,1288059731944095769),(1417,130306826453197),(1418,123159866613960),(1419,8412701700842472407194),(1420,1085497268139303115),(1421,1139544862318100653),(1422,119310971953354),(1423,1058466323519676623),(1424,1139543210836074669),(1425,9335079442422691332250),(1426,8670987639222433071242),(1427,112443752373284640605765714),(1428,1139545411201630408),(1429,120960977592525),(1430,9335115476168116633800),(1431,114363102224523),(1432,96720965439677303217389600),(1433,1012667294590698783961849856034),(1434,18777373921608059924081185396179214370),(1435,1288077325875019790),(1436,113808983597131),(1437,35365286459720864111280180),(1438,986399381686542483),(1440,76171219020332837369405644),(1441,16443138194),(1442,9335137998015148269772),(1443,10551947485560669921312),(1444,9298244509318241714379),(1445,1338782651207984607975840436797446),(1446,1666430276136091730),(1447,13208332681419164295238),(1448,131948911976471),(1449,896344759033901351275193958474),(1450,8265082710607321956496),(1451,38687840102695747849551898),(1452,8782600301256811027701615930114062),(1453,9335137998014477091017),(1455,96723363286691963482791968),(1456,8265082711149895884847),(1457,131948911910951),(1458,1058470171944542378),(1460,1878064824006098994),(1461,576487143736950822),(1462,11437499272096421175334),(1463,11806425144171730042905),(1464,15369633904),(1466,14832787602),(1467,123151745146919),(1468,68917073748281311054004381),(1469,9335079445721696034976),(1470,8634058074443668545626),(1471,14564253830),(1472,13651113095330943262770),(1473,132506990543049),(1474,129207784546474),(1475,1085491219280551951),(1476,12322906976431257542726),(1477,856757874586225719177231654945),(1478,1540279456911474743),(1479,1135030261869445181),(1480,927843788289327131),(1481,1080966175620202523),(1482,1085496717980573866),(1483,8412728727938734358728),(1484,1008919576698273825),(1485,100954161302780018401296398),(1486,68723436568618),(1487,163425616307353245215308726278),(1488,792726998207307791),(1489,8412526042313250930856),(1490,132506990543017),(1491,9298244509318241452204),(1492,15089733908563463725062),(1493,102816753819818),(1494,101716571013289),(1495,1139513522142945450),(1496,1139539913509134509),(1497,1139539913509036205),(1498,1080977166776803345),(1499,8412728729037641613469),(1500,1139543212648366256),(1501,76473450466229296280871088),(1502,247606446115881703097323814922),(1503,100953939941839588544659470),(1504,927798153926205494),(1505,63229100056630),(1506,648561780674912271),(1507,9335151511563211866284),(1508,833262699832221838),(1509,1058470170803527855),(1510,1085497268139139241),(1511,7302553856236453113800483941245000),(1512,1080994218401956011),(1513,8633913992795529773222),(1514,1053944579802652841),(1515,1139544862318485692),(1516,1013428677374083216),(1517,12765628834750780792858),(1518,4722884455657577725994),(1519,990912328639144093),(1520,13355929156955920621615),(1521,1058466322915647630),(1522,1013423729169260689),(1523,9335151509361906786461),(1524,9298212923638247186507),(1525,1053965465221275735),(1526,123152953450583),(1527,626471413208890032881357258924),(1528,8634058125027780444298),(1529,1135039612953428137),(1530,1080977166776803382),(1531,918845935957803149),(1532,8412728727934975844506),(1533,113253321924623),(1534,23),(1535,13356040359),(1536,132506990534857),(1537,72846340947976033335107729),(1538,120406858768467),(1539,13208386729564038815782),(1540,15637995687),(1541,59487841451501625295229686656497401895),(1542,108202698242195238399959087),(1543,96768767614991),(1544,16175112368),(1545,1135020364117237831),(1546,70730204160226477888061574),(1547,932339140640465030),(1548,76473450479738993033724076),(1549,8265069165717538734161),(1550,9298240006267967209642),(1551,1135026965348057115),(1552,103371422700243763445039126),(1553,12618581872587074895894),(1554,13355924648408021327914),(1555,1058449279075877039),(1556,62871780364736984255660168),(1557,1139543211641364653),(1558,13651113095330339184727),(1559,539769060099315557196938428422),(1560,247610677466957843638193053736),(1561,1085491219751206945),(1562,990912328102273181),(1563,284758551638698843234070356047),(1564,120410617364555),(1565,1085495068646301872),(1566,1058466322915647688),(1567,1139513522210095258),(1568,1026919682631098536),(1569,927840490828922958),(1570,113254932537383),(1571,119857236893723),(1572,8265123242997524987979),(1573,554663028300162341355288526862),(1574,450583),(1575,1053944571010342955),(1576,1008905284121591904),(1577,70729023428980979902242951),(1578,10552375365460568571926),(1579,6845554711),(1580,6862837345655353368608),(1581,1085495067438088337),(1582,563012083009732650),(1583,1396163716999208998),(1584,3367548648892260790728930442054176270729756678),(1585,1288061932712206361),(1586,1288077325874995226),(1587,11806492730052850343968),(1588,15033172001),(1589,1441222253529718809),(1590,15828315341412536877078),(1591,9335151504965135564988),(1592,103371200875429273300230166),(1593,835617),(1594,1711436585126035516),(1595,122408351372412926619615298),(1596,8744598960837414461610),(1597,747805852612901954708832616486),(1598,123315045737123898500644930),(1599,10847144907794660253719),(1600,704545),(1601,1914089222441812010),(1602,131951865233441),(1603,1085487920612253835),(1604,1026944424058552477),(1605,14942159963120948363279),(1606,594273788221420419294094819463),(1607,1085466478122491990),(1608,238048025960486),(1609,132506990616784),(1610,9335156015712192569551),(1611,8412728726285708402833),(1612,112443752373284640605503538),(1613,96768768655375),(1614,123709756661965),(1615,503638508409663170661393010583121042931746),(1616,792729752825872427),(1617,38689205310399632579715104),(1618,76473450448211049077776560),(1619,128104917229738),(1620,8412728728488490205391),(1621,11142099159290017587238),(1622,1139543212648169648),(1623,123323641973908741550309414),(1624,1139540463197847709),(1625,704569),(1626,59485224696296469153607600217912557602),(1627,5132046387553012375818582279946443),(1628,1026944424864219296),(1629,8892357587952934846621),(1630,623994626214584604382704558251),(1631,93698687838109396166205462),(1632,932341891634348167),(1633,1049437680767467574),(1634,3288653839),(1635,936862535503691847),(1636,11806492698165737947153),(1637,117269494108169190139822114),(1638,1825612478804273427330400673480719),(1640,1080977169931051089),(1641,122407096840666035289022479),(1642,132505044066449),(1643,76171182140359338062487722),(1644,138546787065911),(1645,1085496717980688557),(1646,4722803382066446860314),(1647,68916815340722098231640220),(1649,9335061411529963667552),(1650,4722803382067117948953),(1651,9298140877039728304144),(1652,1135039057962598461),(1653,1080983767806246939),(1655,10994736881380184383515),(1656,123314123386407213708361757),(1657,15033442390),(1658,91276150149420264703877134),(1659,14630469655),(1660,16617195854582279560451134473835200518),(1661,10552519480646496944150),(1662,119857237680263),(1663,102260688732187),(1664,13208332681419566997542),(1665,16616688715104353277841031299877453839),(1666,9298240005716868702286),(1667,1139540462795194525),(1668,1080962878159519856),(1669,86446239720610822038487062),(1670,986403780672307293),(1671,19109680895795185690677187267669344262),(1672,981870487519322139),(1673,1139534415481405600),(1674,1026919682966642856),(1675,1049464069583937707),(1676,108203104088588605979025455),(1677,247610677356250354299502420008),(1678,8855491099955487432747),(1679,12618500737974256984086),(1680,4722875442959758254112),(1681,76473450448213248168370384),(1682,9298239962829606887517),(1683,138546787393625),(1685,113812876304498),(1686,71032730817082911062605962),(1687,927820695726727249),(1688,981886977240703003),(1689,981886983817609243),(1691,131948912320601),(1692,128657893703769),(1693,10551929455767185498137),(1694,10552618576337483726880),(1697,1414163272303001629),(1698,8633913992243559088167),(1700,1360149213027319846),(1702,1441255797023572000),(1703,1085492319867273425),(1704,203417369329699),(1705,76473450479738993235148974),(1706,9335137990317962666160),(1707,12415934524),(1708,981899631356141706),(1709,109412029908202684592807978),(1710,1085481322938507406),(1711,1085481319381712967),(1712,93699351430003140235485206),(1714,8670996655768945770638),(1716,13825064993),(1719,96768164479022),(1722,130306893635789),(1723,27808651491857247890653213),(1724,16175112400),(1725,990912328505090187),(1726,1292580927314640918),(1727,11142342383907002245162),(1728,31133049948876929757265934),(1729,7600851288121295372422),(1730,120410416308363),(1732,1292583676697788442),(1733,100953939423919584016162830),(1734,79170608947215),(1735,1288072926284922897),(1736,8892344074954157195424),(1737,1504246261309030447),(1738,106390194929469433955590176),(1739,14020520895449146466411),(1740,138548935016509),(1742,79172488536113),(1743,1288061931168702478),(1744,17678365996683880259305353872605144617234569127132264407351302),(1745,936859786455957582),(1746,2351232),(1747,3121280),(1748,2629760),(1749,933921),(1750,1058448728514699406),(1751,62678672793648),(1752,1058466323519627465),(1753,4722884447410435317786),(1754,76473450484243694387601553),(1755,1504317179809054790),(1756,12765664862997775466522),(1757,1139544860908789941),(1758,132503030800430),(1759,1139531663547891798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521806,get4 s2521806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c419284c71565 0x24431683f507de 0xb5c07188f8848b 0x17fc43787930836) (w 0x15cc37288ff110b 0x2442dc81af02da 0x20460b48cf8932 0x23860ea81d90006)) (q (w 0x166447bc53b0dc9 0x24ec06c848091f3 0x4a412586310592 0x16446d8bfd1896) (w 0x33cc481841b043a 0x29d40018c169203 0x84c480493f83ae 0x25a41c5899d0c06))) (q (q (w 0x34ac2e5829d127e 0x238447c85e50b1e 0xfdc24c84d1119e 0x16e44818cf307e2) (w 0x69c60883fb1322 0x21a2109c2450122 0x7b42f748cf8bfe 0x1ab45f549018ae6)) (q (w 0x26e44908d2b0b02 0x16409486310c66 0x267430188db17fa 0x23e44b485550716) (w 0x233c48088e1127e 0x240c4c885b90426 0xfdc1f88c1119e6 0x6bc048824507f6)))) (q (q (q (w 0xe2c3854213834e 0x167459785710a72 0x17f444a42458b36 0x14042678bd88d5b) (w 0x217a480c0910c5a 0x25062fe884f0836 0x69c10982451201 0x32c38641a78122)) (q (w 0x17f442f88191006 0x4b424c81cd0242 0x1df405f845c8427 0x11fc1b183c50652) (w 0x195432b893b1242 0x22244018185040e 0x275c2fe884f10be 0x1ab44a0821300ba))) (q (q (w 0x6bc28085070932 0x1df2109c62d034e 0x1a0c18382458546 0x27540c282070ca6) (w 0x194e2fe812d00ba 0x5bc140853d0b95 0x222432981cd05f6 0x24447181af1006)) (q (w 0x28ba29ec5fd05a2 0x194e40c80ed0546 0x14f440182f50efa 0x4b42fe884f10be) (w 0x1ab42f385491212 0x16e40d384c70bd6 0xfbc2f883250122 0x84e109862d07ea))))) (q (q (q (q (w 0xc9a29ec16f1919 0x1526600899114ae 0x23fc18987a111f1 0x264c2a583631aee) (w 0x243416887931206 0x26842f4849909a2 0x30040d785490b72 0x24410985670bfe)) (q (w 0x1e846bc41a7834e 0x69e10981a71822 0x84e6bc83fb0dc1 0x6a414285bf0115) (w 0x24428685950b96 0x14362ff886a8627 0x329c02e81b91109 0x134424c850d1206))) (q (q (w 0x1fe22dfc2130122 0x19562ff886f145e 0x166467985bf0bcd 0x2442dc88f911fe) (w 0xc9c2dc8313034e 0x84c1fb809107e2 0x2fc48d45bf87f6 0x1fe43ba8307030a)) (q (w 0x1742ff88db16c2 0xa7414081d1175a 0x16fc2b9858f0b96 0x16e467981a705a2) (w 0xfdc1f88327119e 0x16fe1fd80910426 0x23fc32bcbab15d5 0x22a363c29d0d8e)))) (q (q (q (w 0x85a3d0c5cb0b1e 0x1745d68027804e 0x16fc3d0857f0d8e 0xc9c2dc81a70626) (w 0xfec10983f707e2 0x264c4cc43138122 0xc4e0d380910626 0x16fe29d81a90b39)) (q (w 0x16742b885391525 0x742442ccad0b36 0x238e0488b210502 0x22142c885c90bd1) (w 0x236c07686548b93 0x74413c82c711fe 0x238c2e485970ae6 0x2440d38cf31206))) (q (q (w 0x172618985bf053a 0x291419e81c71285 0x30042b985670486 0x23b426784cb121a) (w 0x69c2df85c9139e 0x24418988850426 0xcf62ff886e838f 0x233c2a185c98a16)) (q (w 0x23b647f850d0372 0x61447cc5ff0ff1 0x23b437c865b040e 0x233c11d805d0372) (w 0x140447f81d10a1a 0x16ec2ef85e115d6 0x15cc2b385910b96 0x246e04882210aaa)))))) (q (q (q (q (q (w 0x17b44d88b2103a1 0xe7c28089698122 0x14ec54789990716 0x30042cb870b1326) (w 0xc4c44281c71236 0x24040d3c1a70122 0x2440a98908838f 0xfd41f785f1064a)) (q (w 0xc4e0d3862d038e 0x194a480c2571031 0x17ac40186ad05ea 0xc4c3be85fd0122) (w 0x16e42fe884f10be 0x244484812d098e 0xfd41f785f1064a 0x69e0d3862d038e))) (q (q (w 0x5840e9853d05f5 0x2b42a989fd0212 0xdfc2b785eb0926 0x2acc59685b9132e) (w 0x327448f83f50be2 0x18b425c85010a06 0x4260d389930122 0x9b4390815b1665)) (q (w 0x2c9c2d685430a32 0x11645f6850b0b4e 0x18cc4dc870f1242 0x2ff402e81250c62) (w 0x17341618a9f11b6 0x71e06c8cf30122 0xa7447f8bd50db9 0x2c5c20981c68627)))) (q (q (q (w 0x2d20e3c091134a 0x2b8a05ac0fd0916 0x2d4591897f084e 0x36140e383c1043a) (w 0x6440d183131492 0x164c2e5828103a2 0x10b4467857f0b1e 0x2cb42aa8b0f0bd6)) (q (w 0x14341098321063a 0x42417385b91342 0x172a05ac091034e 0x11720e3c53b0b7e) (w 0xf34189c32917fa 0x14f65fe812887eb 0xfd402c865391b6 0x69c08482e719e6))) (q (q (w 0x1bcc1fc89210122 0x104c02e88ed0df2 0x1644470844d194e 0x7442e58ae1050e) (w 0x155405a81c711c6 0x2cb42f58b0f1342 0x84c18e83210b72 0x2440d3810905ce)) (q (w 0x17262e48540816b 0xf0c1fa86bb0dea 0x104c2148005005e 0x26444678cf30922) (w 0x14e41bf850d06c6 0xde41938c010aaa 0xb9c05a82130e46 0xfd60848091034e))))) (q (q (q (q (w 0x236c48d829d0ca9 0x3644d688ff1312 0x246e01089be8dbb 0x246c0b5816903a1) (w 0x16741fa848b0dba 0xc9c60085390ae6 0x26441bc838106fe 0x33cc10980b50e46)) (q (w 0x2440d3810905ce 0x2cbc040804e816b 0x1e22027c3811446 0x18cc06f861309f6) (w 0x16447f81290caa 0x228459e88db17fa 0xa742f2833d19e6 0x90c027816b0b96))) (q (q (w 0x131426080570b3a 0x15cc2ef81c703a2 0xfdc29c891b1802 0x69c17380b5125e) (w 0x5a608482130122 0x12241e1897d131d 0x90c017804f02d2 0x71c2e581d106ce)) (q (w 0x159c2ce891b00ae 0xfdc29c85730bbe 0x24bc26084c51802 0x42410982e7016a) (w 0x18b2017c091034e 0x2a4248404f88e6 0x11cc017405781ee 0x1be41fc86528153)))) (q (q (q (w 0xcf4467850b0a82 0x14341b180590aaa 0xc7c18e88c513f6 0xd642cb80a906a6) (w 0x2a6017835d009e 0x1cf205ac5bf11c5 0xd4c0278a2d0152 0xbc048831d063e)) (q (w 0x236c5fe81248153 0x10f42388b2301b2 0xde410983270122 0x49a084c02f0152) (w 0x26e42e4416991b6 0x143446781090c62 0x15541bf836308e2 0xde4109832713e6))) (q (q (w 0x426048802f0152 0x27a20d3c21f00b9 0x42431684b9123e 0x426048802f06f2) (w 0x18b425c84710e45 0xd760848091005e 0x2694056843d0851 0x244054802f125e)) (q (w 0x4261ae82130212 0x1c2a1aec3fb0e15 0x7c3d243798152 0x116431b830687eb) (w 0x1fe43ba80bf0546 0x117c2ff88db0cde 0x33cc19e841b005e 0x122e16881091206))))))) (q (q (q (q (q (q (w 0x2ff4329892308b1 0x1744ce860300b2 0x17ac4f985930916 0x2644223889f08be) (w 0x33cc19e841b06f2 0x2a4109835d1206 0xd760848091005e 0x18b41bcc3ef0be1)) (q (w 0x18b40548471163a 0x18b21aec35d005e 0xdec5a285f108e2 0xd74054802f0122) (w 0x2a44f18a42888f 0xd7401789e90122 0x16bc17a85e88917 0x1c3c45485a71032))) (q (q (w 0x160435f86b707f2 0x106c2858153017a 0x22243be888f0d5a 0x4b4245884f10be) (w 0x111c4f4850f0742 0xd74084845f0122 0x17f45b8802f0bfa 0x122c1fd83788917)) (q (w 0xde6054802f08e2 0x1ce459380b907e9 0x106c49089710b02 0x15042aa89f28173) (w 0xcf428580b90de6 0x10b41c587750066 0x2442e688c307e2 0x33cc316836308be)))) (q (q (q (w 0x209446781091206 0x21ac017835d0f72 0xde42ff86e1088e 0x2a3c58a838a8067) (w 0xde437084470066 0xd7408480a9005e 0xce2fe8818805f 0x217a054c5fd0f39)) (q (w 0x17f43be40b98bfa 0x38448780b88213 0x213a1aec09101b2 0x41402e43798bfa) (w 0x123402a83630cf2 0x1ab202ac555190e 0x116464e80b90836 0x4b450086331242))) (q (q (w 0x17c40a880a906ba 0x42405e847308e2 0x348c22f8379005e 0x24448f85010a0a) (w 0x1fc11e8218820b 0x15402e80310046 0x155424880d90cf2 0x104c5fe84588047)) (q (w 0x8c65b403188be 0x150437989210062 0x33cc58e88e106c6 0x2b8447f85710aaa) (w 0xcf428582f705a2 0x17ac46785670a1a 0x25a42b981d10afa 0xbc3168cd50122))))) (q (q (q (q (w 0x941e64023820a 0x109c0b5807d012a 0x1c2c442844d151e 0x172c29c8591064e) (w 0x2d417b82870046 0x15c40e8857d0bd6 0x18b466a89690ae6 0x24448f802f020a)) (q (w 0xffc1fe862c8047 0x24fc3634025805e 0x177c11e85cb00ba 0x15d42ce88e70bca) (w 0x24bc25e85391802 0x1b84012802f0122 0x172a018c62d0afe 0x17942c8882d0d8e))) (q (q (w 0x8f402e857f0ace 0x221411f81d10afa 0x335404880250062 0x266202ac62d005e) (w 0xe7c4c9838b03a6 0x30041a7870b151e 0x8fc11e81d100aa 0x8c0488031110a)) (q (w 0xbc3168cd5004a 0x1bc416288fe8063 0x16403e8a7502d6 0x231423683630912) (w 0x14341a9873d145a 0x15c42b385e5064e 0x88437080910aaa 0x3354222857503a2)))) (q (q (q (w 0xc4334823d00ba 0x18b401780250046 0x9431680311926 0x2b3404683cc8063) (w 0xa8c55040558b36 0x216c3fb885d101a 0x234441188570ee6 0x126409080f117fa)) (q (w 0x300c02e83290afe 0x2341e58363098e 0x159c52283551876 0x1cf447980550996) (w 0xc4109890d0972 0x24401780250046 0x1cfc04683cb0096 0x179452283551876))) (q (q (w 0x1cf447980550ace 0x12e40178213121a 0x8c01884cf0996 0x1ab2017c091004a) (w 0x18c449d84811282 0x12641bc8a0100ab 0x4b407081090172 0x2a405c831f0a1e)) (q (w 0x132c267802f0be2 0x8c01884b9098e 0x2912011c0250122 0xfe462a402586aa) (w 0x17fc419402f901a 0x2aec35d40318046 0xcc45538aed0aaa 0x1bec2b2408d8a16)))))) (q (q (q (q (q (w 0x2c9c21d8710812b 0x1504379897108f2 0x4162ff8864816b 0x18b422f808d19e5) (w 0x236481833d0062 0x74e4978a430fb9 0x277446c867f1789 0x23b437c86f30cb6)) (q (w 0x18b4120823b00ba 0xcf428582ad0062 0x84e110850d119e 0x65c37481b50c75) (w 0x14b452f854302ae 0x1aec37186f50a4e 0x7441338bfd08b6 0x414316857f0426))) (q (q (w 0xcc4286833d0a16 0xd0c6798031119e 0x2e0c2aa857308be 0x143404681d312de) (w 0x1b8431680230122 0x1714473408d919e 0x2363168091011a 0x239c5d285c70dc9)) (q (w 0x84e31680910ace 0x18b42cb85c711ed 0x240c553833c8433 0xb16679803108be) (w 0x65c37481b30c75 0x14b452f854302ae 0x65e37186f50a4e 0x192c163824b1931)))) (q (q (q (w 0x297c2a186e9035e 0x1adc37186f50e1e 0x99c5fe845b0d76 0x18b42bf845f0b9a) (w 0xc46798331020a 0xcf428580910686 0x13453041058a1a 0x2bac11d81d783ae)) (q (w 0x2bcc2f2810503a2 0x15c42b985550046 0x41618e80910c5a 0x25ba1a9c5df15e5) (w 0x155416281d3020a 0x23fc109850d0432 0x8c04888cf011a 0x1d4a046c6e10c5a))) (q (q (w 0xc403381058bfe 0x227c2c9872c83a7 0x23431680910dc2 0xcf449689028427) (w 0x18b40488db5119e 0x8661e880310dc2 0x2d1428682c5119d 0x8642aa8091080a)) (q (w 0x18b422f86e119e6 0x10f45a28a0d011a 0x8c04886c1080a 0x1b84046889f0c5a) (w 0x1c5c1fc81688433 0x3642d7850b0b4e 0x2c5c2f3850d0826 0x2d543708ad9091a))))) (q (q (q (q (w 0x8c19e840f074e 0x151a162c0910c5a 0xdac0dc83bb129e 0x23fc6a9850d0a16) (w 0x7f4018862d0122 0xb3c06c816886ab 0x151c2d481af0496 0x1a8c1fc89b90e1e)) (q (w 0x142c1b583bb0d56 0x16bc2e38bb90a1a 0x240c2f683550bce 0xcf44678993058a) (w 0x84c10c840f074e 0xc431680230122 0xd64370889f07a2 0x2a9c4674169811a))) (q (q (w 0x33cc018845f0aaa 0x2d1450689030a1a 0xcf4011889f080a 0x18b404686c1087a) (w 0x1b044f980910dc2 0x18b404886e1011a 0x5a60b481d30427 0x8dc11d89b103a1)) (q (w 0x16620e9c62d0122 0x103c1d381d31466 0xd640b4805d0426 0x18b4370808d113e) (w 0x11c4046c0230122 0x74e4c0808c82d3 0x74a109c91f0121 0x23427c821302d2)))) (q (q (q (w 0x84e25c8af283a7 0x2bb210cc9e90119 0x106c43a847f127a 0x21e442c849906d6) (w 0x86441b891f1092 0x117c01180910426 0x5a604680f102d2 0x2440b484cb1485)) (q (w 0x26820b4c08d03a6 0x239c28e85c7121a 0x11cc0e9809102d2 0x177c2cb4169811a) (w 0x84e2fe888883a7 0x78400c80a3173d 0xd427085471426 0x142c1988aa70a5a))) (q (q (w 0x1a9c41488891736 0x1c3c35d86f50dc6 0x116435b893b090a 0x8c2fe836b0836) (w 0xde435681fd08be 0x4241bc80bd02d2 0x4e449240bd82d2 0x174109833100ea)) (q (w 0x4241bc845f017a 0x35d439640bd82d2 0x132c05e80b90433 0x24402784710be2) (w 0x20f205ec169011a 0x1cb2162c0230bfa 0x132c2fe888f0ada 0x23402784710be2)))))))) (q (q (q (q (q (q (q (w 0x5a416280bd0122 0x133c0a88502809f 0x2f612b829a811b 0x106c3e0850b1501) (w 0xee43e2847e82d3 0x1721aac3310836 0xcc02c888f0c72 0xeac5c4817b030a)) (q (w 0x19c4353829909f6 0x2fc22e86bf0d76 0xcc42fe88030546 0x1ab41bc841b0426) (w 0x14041e885fd0efa 0xd6605c862d009e 0xca1aec2f902a5 0x13ec02e817b0c72))) (q (q (w 0x19b403a82a30532 0x23c5fe89490212 0xc7419084111566 0x14041e8887d0046) (w 0x18b40278503025a 0x17f4401809106b2 0xde410983310d5a 0x23e06580d28067)) (q (w 0xcc401982390eba 0x4b4401821306f2 0x13c280850307a2 0xce2fe887d0c5a) (w 0xde4675805514f5 0x12e405c85fd0932 0x18b401984cf0152 0x23cc09140338122)))) (q (q (q (w 0x26040e9893080ab 0x3102054c5b90b82 0xb242e581a904f2 0x179429c89a90596) (w 0x283205cc573121a 0x172a069c5710ace 0x13c048857d050a 0xe7c5d289688213)) (q (w 0x2442a58aa5073a 0xd430041238046 0x2e241dd8821066a 0x1c6428083d10f82) (w 0x56c05180b50932 0x1b242d6848508fe 0x1bcc37b89710d52 0x2d61b5850b0a82))) (q (q (w 0x24c20e9c5b912a5 0x74e0e985e70a42 0x84e2938a850909 0xd6625c8b5b1219) (w 0x1d0c05a8a090ffd 0x14e45c18c030aaa 0x131c02785cd121a 0xfe46bc8091099e)) (q (w 0x3c420d847f0d96 0x4b424c836b0066 0x14e460140b589fa 0x35e405a8751121a) (w 0xcc03a806500ba 0x2d627e8091098e 0x11721bcc5731705 0x24ec4908485023e))))) (q (q (q (q (w 0xcc43e086a30d4a 0x106c3ac83a786d6 0xf4420680650ea2 0x3c402780b50a02) (w 0x2ca44d040b58066 0x103403287570eb6 0xfd62808401080e 0x2432202c3590eb5)) (q (w 0x35e4202823d1352 0x13f403a806500ba 0x8c04880b507ea 0x15205ac033009e) (w 0x141c20680650eae 0xcc0278091016a 0xdac1aa833c816b 0xe944678af50a1a))) (q (q (w 0x240c011809107a2 0xcf21aac4990066 0x233c297850d186e 0x12641aa859d195a) (w 0xcc11e89030122 0x106c285821286ab 0x2b8447f80ed067a 0x143419881d106d6)) (q (w 0x233c297853b0ae6 0x2442ce859b195a 0x106c19e42138066 0x2684467850d074e) (w 0x84c1e886c10b72 0x174082823d06aa 0x1b84481807500ca 0x2d60198091016a)))) (q (q (q (w 0x1d5c486421399e6 0xd56203840d00ca 0x1721d2c0650e9d 0x1d429c83a51806) (w 0xd542638d79121a 0x140420683a486ab 0x24405a821306aa 0x2e8a05ac033009e)) (q (w 0x17ac2e582811792 0x16e42b9858f0b26 0x2e1c4c08b2d00ba 0x140448f8401080e) (w 0x317a109c0590972 0x19b42c785b90c2a 0x32c1e88db50d82 0x2e8c5708c5286ab))) (q (q (w 0x1674656853b160e 0x33cc0bd833106aa 0x26cc10e88f9119e 0x41411e86e100b2) (w 0x84c03a805d00ca 0xcc048804f016a 0xe9629c859c86ab 0xd5425e892f0d82)) (q (w 0x19402e8105047a 0x2d410986e100ea 0x2d6019804f0122 0x179436381d703a9) (w 0x7442be81090b96 0x8f411f824100ba 0x14e42ce88e70afe 0x1b8426084bd064e)))))) (q (q (q (q (q (w 0x24402780330972 0xd841a98acc8213 0x90c4ba81ab0b96 0x14e42ce88e70046) (w 0x1b8426084bd064e 0x24402780330972 0x12f419383790212 0x12e401986e10982)) (q (w 0x26e403041ab8122 0x194c0108631043e 0xd9c467850b0682 0x6ac11d8b830aaa) (w 0x239c286859d0212 0x14e419e80b50046 0x1b8426084bd064e 0x24425c804f0066))) (q (q (w 0x33cc198808e8043 0x102c08288f9119e 0x4d4193802107a2 0x130426284bd0dc2) (w 0x8604880330972 0x1a9c22e8ab7077d 0x32c31986351242 0x3640934061966e)) (q (w 0xcc403088f8811f 0x33cc01080b5119e 0x4162b9853080c3 0x184084c13911e9) (w 0x4846c0802880c3 0xa745fe815305ea 0x2cb42f5858f0b96 0x101c206812d0b72)))) (q (q (q (w 0x140c49883d10802 0x247c03080f10a02 0xcc02780910042 0x1a9c3354021816a) (w 0xf442dc86351342 0x1ffc2808931166e 0x2d4467885b1096 0x24402781710042)) (q (w 0x2d429e40298066 0x240c1b5850c80c3 0xefc1e8850111ce 0x18431a86a70756) (w 0x2d402780910662 0x186019853b0042 0x48449884f70a01 0x5c4027809119e6))) (q (q (w 0x18401441ab8066 0x2eec48140298356 0x18d435383bb1b16 0x2ee45fe83d10252) (w 0x5c405a81a90b3a 0xcc01080290a76 0xf440b440618122 0x233c091850d0b2e)) (q (w 0x177c481833d19e6 0x1842e585af0152 0xa429d899302e2 0x24402780330042) (w 0x4b402a81090053 0x13c04881710052 0x133c61940298066 0xcc02780910a06))))) (q (q (q (q (w 0x35f2030c109025a 0x2cdc065841b0662 0x2d419e88f919e6 0x233c010890300c2) (w 0x167426789508213 0x14e420388f31262 0x5d4084804f063a 0x242091c0330122)) (q (w 0xcc206850306ba 0x5a602781090a02 0x13c0b489f50bdd 0xcc2b981750212) (w 0x244091890d0122 0x1672091c1750212 0x24344c0853912a2 0x5d402a84c7099e))) (q (q (w 0x24402780330212 0x10345f3815282d3 0x24c4280831d0b72 0x2ad4498416982d2) (w 0x16ec6dd85ca8357 0x74c2b3858f001e 0x299443c41d18a02 0x21e20e9cd4f1302)) (q (w 0xc9a0eac51d11ce 0x131c0e981d51706 0x21320e9c1d10996 0x18c449d84810836) (w 0x159c3cd80e103ee 0x74424c84cf03a6 0x3b405c878a83a3 0x177c50280d901c2)))) (q (q (q (w 0x147c4988499099e 0xa0459b87e28173 0x1aac2f58dbf07f2 0xf442c783bb0b96) (w 0xdac2dc84c70a02 0x424078812303a2 0x2d4010802900c2 0x244011804f0066)) (q (w 0x3c409181d10172 0x8401480610212 0x8c0278033016a 0x266c2d340b98122) (w 0x1a8c49d870f08fe 0xdac2858331077e 0x280c46a41d38836 0xd3c40a41d581da))) (q (q (w 0x106c42541d78d02 0x7441b581d703aa 0x48c011802101e2 0x2e405a802900c2) (w 0x24402780330212 0x74c156812083ab 0x48c0e880b903aa 0x8c010802900c2)) (q (w 0x2d4019810901e2 0xeea0ebc091009e 0x1264353850107a2 0xdac0938a050c6a) (w 0x7540e98dbe83ef 0x18409181d10172 0x3c401180210052 0x13c05a80330212))))))) (q (q (q (q (q (q (w 0xd3c3c541d38122 0x133c0e941d58da2 0x75c0fb80e103aa 0x24409181d10172) (w 0x8405a804f0046 0x42407880610052 0x249c2e540b98066 0x14042f582810247)) (q (w 0x65c02e41d18b76 0x15541988c030c6a 0xa1442181530252 0x21742e5850b17fa) (w 0x24341ac83430a72 0x216c0e884c7099e 0x15fc01182670b76 0x215c0788061016a))) (q (q (w 0x8405c885900aa 0x24402780330212 0x1edc2b9816880c3 0x2e442c805500c2) (w 0xcc01080290212 0x6aa010c04f0122 0xc40278091106e 0xa601082c50046)) (q (w 0xab45508bd500b9 0x31144a34033853a 0x2bda030c7f3044e 0xa5c593822b049e) (w 0x19c44b8841b060e 0x1be437988310d12 0xb0c1c48543162e 0x1745d68045035e)))) (q (q (q (w 0x2fc019880900c2 0xa740d187f30ede 0x310c2e5882f0322 0x15542b9858f0b26) (w 0x20ec168850b0052 0x1d344d085eb1072 0x101c200842d0b72 0x140449881d1081a)) (q (w 0x1eb440f88350b9a 0x15409680f10bfa 0xb140188023106e 0xa6048804f0042) (w 0x1674267823d02a5 0xa4486853909fa 0x24441b804f00aa 0x8416280230062))) (q (q (w 0x310c26a88088067 0x15cc14e81a91376 0x2a45c185cb0aaa 0x17441d8539106e) (w 0x13f42ce87f30066 0xa41ac890d0a72 0x13c018805501e2 0x20e404882c5106e)) (q (w 0x2ba2010c0230042 0x18c09340238c36 0xc602c896c8053 0xce40d88d11019) (w 0xcc62388fd19f5 0xf341948bfd1196 0xd3c0908d530422 0xe2c4cc81af1882))))) (q (q (q (q (w 0x126426882d11642 0x17a41b18a8f073e 0x17042c8870b0bce 0x264c6bc85390a76) (w 0x4b40114033910a 0x10410f82430126 0x841c583c30006 0x844b640418442)) (q (w 0x5044848c68809f 0x1041e54061825a 0x2ff4030804f00b2 0x5bc5ff85731af2) (w 0x15c4392829d148a 0x172c44288e70b2e 0x342a020c5bb0066 0x3354167805d1b4a))) (q (q (w 0x2c511894304ca 0xf2c1c580030012 0x24620d845c8017 0x2ff403080310015) (w 0x1c942b98d790042 0x239c2cb8571110a 0x2cb2005c0410066 0x2cdc3a440339802)) (q (w 0xc4c1e6805900fa 0x248430b8733044e 0x329c02e890b0e26 0x4d422685910826) (w 0xbdc14381d90b96 0x840038ae10502 0xb442b382e71af2 0x16e40e38dbf0bd6)))) (q (q (q (w 0x109c22640078ae6 0x25b2020c28702d6 0x1f8c62880cb0282 0xcfc1e680590082) (w 0x17ac0e38dbf000e 0xc9c49783810b72 0x15cc17380210e16 0x1e6bc89550066)) (q (w 0x71c2e58d5718a1 0x1062b982d10bc2 0x50424880d9146d 0x1ea43dd84290196) (w 0x28da03ec02111e2 0x31644b889b912d6 0x2bac4858a3917fa 0x236c49f805d00ae))) (q (q (w 0x3466a823b00a6 0x846bd804100fa 0x159c4aa82e71af2 0x1062ce82210ae6) (w 0x4d42e5829d0045 0x8402084c50bbe 0x1062ce822105ce 0x15e243861f0161)) (q (w 0x15c1e58059009d 0x10a451189ae80af 0x33c030805702d6 0xa0c14085eb17fa) (w 0x1042dd85cb04f2 0x1c18e85391236 0x2c4aa80330ace 0x36a418540079af2)))))) (q (q (q (q (q (w 0xce45d8c508017 0x22ea020c3d10ae6 0xffc46d805787a2 0x1fe2030c02107f6) (w 0xbe45968c470892 0x338c433880f10de 0xb44020806118a2 0x236c1f883f70042)) (q (w 0x10600383ff07f6 0x8440787cd0f25 0x15cc04540619176 0x8401983f702ea) (w 0xffc1fd88db07a2 0xfdc4e989908067 0x1c020803280fb 0x846d480608067))) (q (q (w 0xc410e4041853a 0x1f40208aeb127e 0xfec46d83d10042 0x2ee40d1816d07fe) (w 0x14ec2e58bfd0352 0x1060b889910b72 0xb44030c0210015 0x16e42e5829d0082)) (q (w 0xcc0b8853b1322 0x1c1ff83fb11b6 0x17445d8b608067 0x36a4470830d194e) (w 0x1062ca83fb07a2 0x2152049c967146d 0x2032058c80f0e06 0x311c01740b598aa)))) (q (q (q (w 0x2c427a84df0db2 0x1042a5836317fa 0x172c4c9858f165a 0xb4414082f705de) (w 0xfc41fb83d10042 0x5dc1ff83fb11b6 0x2d2017c1730b76 0x137c06c897d19f6)) (q (w 0xf4427a86d907f2 0x31bc3d08bfd0126 0x5dc2dd802f00fa 0x236c1fb80210066) (w 0xbe00383ff07f6 0x182019c5211929 0xb441ff83fb11b6 0xcc2f58123053a))) (q (q (w 0x1e003802f0932 0xbe29d8bcd0b95 0x2992019c5670115 0x17b2020c54b073a) (w 0x15cc4cc846f03da 0x2c606985e68127 0x2e642e582d715f1 0x12e426285390f1a)) (q (w 0x106c41880b1125e 0x16b42d78413105e 0x25c441b82570b52 0x1fcc30d86831216) (w 0x292a05ac021000e 0x172c48a829d08a2 0x12e429c88331732 0x29240588499125e))))) (q (q (q (q (w 0x104c2d1841b1062 0x20fc01087f3106e 0x2c62d78007105e 0xa741e889c90045) (w 0x20cc5cc85cb1176 0x126449784b90a72 0x2e600388370042 0x2e412380d918c9)) (q (w 0x242c4b88a490f1a 0x1c4c30b8a391372 0x2d440487f30042 0x33e003882f107e) (w 0xa7418581450edd 0x310c3c6853b0b96 0x2b8416882f305ea 0xbc62140f18bd6))) (q (q (w 0xb2461f85e505e6 0x3c424c8db301b2 0x16b412580cf1062 0x242c4b885af0162) (w 0x2024010861b0d06 0x1c417883f016a 0x177c56f88ba805f 0x2c6450640b18932)) (q (w 0x2e6405880d3091a 0x33c05485c11066 0x104c20d88311492 0x20dc417802f0ca2) (w 0x2d4404853f0042 0x15a017c007107e 0x13145c188331732 0x142c01740578972)))) (q (q (q (w 0xbe0038839107e 0x26841c384c50171 0x26642b3854b009a 0x2c6003802f1076) (w 0xe7c1c38057064d 0x15e41b80210932 0x1b04110814f0e65 0x14ec5d28bb9155e)) (q (w 0x17b416881ed1886 0x2c42dd85b900ae 0x20dc4cc854b009a 0xbc41d85670042) (w 0x492017c993000e 0x15e0998069120a 0x1172058c32f0a4d 0x8438940b58d7a))) (q (q (w 0x33e11480228173 0x33e2069cb691471 0x1294251848509ca 0x22e4199832b1276) (w 0x3c61b587851472 0x42628c85130ca1 0x53e0ac815d0a8d 0x1e14084831101e1)) (q (w 0x28e44dc814f0836 0xedc22e40f186d6 0x2c42084c4850256 0x84399416981c2) (w 0x5be353873a82d7 0xffc2cd41978776 0x6a611387328347 0x2e8431e83650775))))))))) (q (q (q (q (q (q (q (q (w 0x8bc11586c50bba 0x1aa4344872b0442 0x1c4c2f9861b0e66 0x21340d4805d039a) (w 0x1ec40a482e51136 0x15fc417849907a2 0x243442980211086 0x21244f587a30f1e)) (q (w 0x49a0a4c40d0e9e 0x79c2ee41ab9b1a 0x7464c3830e838f 0x8a0e9c6f50e75) (w 0x346c2a141d5930e 0x7d461341d7942a 0x32040ea41d983f2 0x2ff452541f58fea))) (q (q (w 0x84e371873a83ef 0x29c43b8421f8a52 0x90e05782648483 0x33a123c3e909e9) (w 0x32442f940cf8bfa 0x9ac04f860a84f3 0x19c418582950532 0x17cc118822d0d12)) (q (w 0x73459842838046 0xb161ed88b0850b 0x14042f585b91225 0x84659827885cf) (w 0xb444c642798fea 0x8434187f51902 0xc1e0b98b0285ef 0x7de175826b03ed)))) (q (q (q (w 0x28c3b3803501e5 0x4a414b8a370032 0xb7c0b3862917fa 0x1dc4151830b1422) (w 0x320441087b1108e 0x9e409082ad0fea 0x17cc33887130c2e 0x299c11682310042)) (q (w 0x843fa8c810ee2 0x2c42079c8530d06 0x4843fa8bfd197e 0x8c411681f70ee2) (w 0x173465980230616 0x185c33882f701e6 0x1ec442387130be6 0x48415687f51902))) (q (q (w 0x8430d86830042 0xbbc50e85e881e7 0x9e60e6899883ef 0x15541a782930b31) (w 0xa4e0d781c50a86 0x320414989871661 0x186c34181210fea 0x213c010873b0dea)) (q (w 0x8840e8429381e6 0x142c30d86830526 0x21343fa8c811096 0x48442882790042) (w 0x2e9a0e8c0f3109e 0x2112149c59918f2 0x28742c88a550482 0x884424854d1756))))) (q (q (q (q (w 0xa2c3334241991e 0x29b42d486ed05ef 0x1ccc37189710542 0x142c39d890b0046) (w 0x32043d88847109a 0x73412043139096 0xcae42782210626 0xf041b18197105d)) (q (w 0x167402c855307a2 0x9c653821b17e6 0x4a20cbc0f3109e 0x14a42d48cc50522) (w 0x14bc1fc86e312e2 0x142c2f9873b1216 0x7144268ba70626 0x841958197039a))) (q (q (w 0x48442887f51902 0x74442980f3109e 0xfec422421b9096 0xf4419688bb105e) (w 0x15742cd86110d2a 0x6042aa855f0b9e 0x1bd429385290a86 0x142c39d852f0dc6)) (q (w 0x7340e2884d174e 0x211c0908197035e 0x1fd464088210f62 0x16cc42580f3109e) (w 0x65e42980210b62 0x1ccc37a85d10a85 0x734426850b0e76 0xc4e4258c81035e)))) (q (q (q (w 0x17442a08c310a85 0x8c39986f50542 0x904426850b0e76 0x840cb82210626) (w 0x214c425821b0b66 0x1fd4640884703a2 0x3cc4278121055a 0x65e4c981fd10a2)) (q (w 0x159c2f485bb0d69 0x1ad417780f3109e 0x3640d541d18242 0x86e57581208357) (w 0x9062ce822103e9 0xa8c2358a6d1591 0x1ec442384ad0ee2 0x48a189c7f51042))) (q (q (w 0x214c2dc85eb1a9a 0x1f6c64082250626 0x103442288490d82 0x117c24c80f3109e) (w 0x22ec30d868303ea 0x213c2068845117a 0x65c1e88c8101e6 0x32040d584928247)) (q (w 0x6bc32c884a8627 0x210c1b5884d0aa6 0x19c20381490626 0x5261b1882f0e9e) (w 0x89c6648a710029 0xe441a386950c3a 0x211445d88bd086a 0x19c1dd83bd0292)))))) (q (q (q (q (q (w 0xfe435481230e9e 0x1c4c34186210da6 0x484417861b0be6 0x1fd46408821108e) (w 0x65c3ed80f3109e 0x2c5a00ac3d11326 0x48e4248c810356 0x214c3c782f500f9)) (q (w 0x2114424849f0942 0x32040d5407d87f6 0x3cc003884e8293 0x320416881a88357) (w 0x5cc0f7821a8353 0x1e3c0d48119014e 0x124442984430962 0x210c09181490356))) (q (q (w 0xfe424c845f00fa 0x4842f988bb117a 0xf440cb87db1902 0x1d3c1fb88491322) (w 0x541fd884507fe 0x2aa200ac0f3109e 0x6b40e8407d8986 0x266465688e70392)) (q (w 0x264c079884f0242 0x9644c38294814f 0x1cc1128223062e 0x99c103852900da) (w 0x212c35a81850cb2 0x213c3fa852f0a76 0x19c432d885101e6 0x20bc39d86e30be6)))) (q (q (q (w 0x46612081970fb6 0x213c09081af0392 0x462091c01501e6 0x3cc4278b95002a) (w 0xa5208cc9930246 0x28f42ee85a105fe 0x1f641dd8691072a 0x19c430d872b0402)) (q (w 0x7d438986a90be6 0x14ac294842d065a 0x1ad40c2832704ce 0x14bc29d884b0a72) (w 0x1fd441087b1108e 0x2144079884f1092 0x65c3ed873b0dc6 0x8840ea414990a6))) (q (q (w 0x4640a4859d0353 0x20bc05387f51902 0x3cc4278b95002a 0x15542a98363170a) (w 0x29e4c981230a9a 0x212a08ccc810351 0x4642ce852f1a32 0x2144079884f0fea)) (q (w 0x1cec371884d002a 0x29e0cb87db014e 0x540798241109d 0x21341098d188233) (w 0x33bc093412390a2 0x30409241498cb2 0x5240378c8b0ece 0x99c3ec87470c8e))))) (q (q (q (q (w 0x88c2cd856b0d6a 0x211c29d81f50442 0xab464088210f62 0x210c1fc853f0242) (w 0x1b8c295832913f6 0x48c2f980a70e76 0x1fd40c281190a5e 0x65c3ed80151096)) (q (w 0x5601080f3109e 0x17ca053cda5024d 0x32f414940f38042 0x106c1b584848233) (w 0x48e3fb87f31002 0x920a4cda70bb9 0xe7c54840258636 0x6d44c141978e16))) (q (q (w 0x49c15e8037002e 0x23ec3898617146e 0x119434a41a99472 0xf5434a41ab88c2) (w 0x23f409341c987b2 0x17dc25888ba83a3 0x7be119873283ab 0x1c4a0fac2d702d5)) (q (w 0x260a103c331057e 0x66c00981e304ea 0x35c187809b01aa 0xb640a440138252) (w 0x3562b386448137 0x8a06bc1330f99 0x4c18541498442 0x66e09c877c8027)))) (q (q (q (w 0x229a109c0211471 0x74c2a3421b8266 0x906099879a83a7 0x9d639c8cf708b5) (w 0xa4e4028dab166d 0xc4e42f80ed1031 0x1bd4195c0210e75 0x142c0d783338a8e)) (q (w 0xcfe01089c6867b 0x1c4a1a0c257147d 0x2d1401743538bea 0xd66151877e86ab) (w 0x8a1aec5690a91 0x1f5c093436186b2 0x31c14f82a105aa 0x25b4011873307f2))) (q (q (w 0x18221b2c0210be6 0x47c48282bb05a6 0x292c3e48cca86cf 0x18641268367146e) (w 0x1c4126c0210be6 0xd9416a82a100d6 0x186c341830d061e 0xdfc02443658042)) (q (w 0xd9e05d88cc8093 0x6b665681ad11cd 0x172a1c3c9930a99 0x4e43c3438988be) (w 0x11c6ac439f8546 0x32c6be8b36808f 0xf0e44f8668874f 0x1c220b1c23702c5))))))) (q (q (q (q (q (q (w 0x246441743d587b6 0x20c441f883b1072 0xfd60a0886887b3 0x11621fbc96510d1) (w 0x242c4908915180a 0x101e11489da880b 0x1e8c53981511971 0x2461988090881f)) (q (w 0x24221d1c3a317ed 0x2e0442e441196f6 0x1e6a221c8610853 0x34dc43644479702) (w 0xafe15f80b888a3 0x110e2d5841b0885 0xc32236cc711061 0x504433446f99d2))) (q (q (w 0x334460d886c88f3 0x121e0e6854c8903 0x1c32245cda511a9 0x3222261c41b093e) (w 0x14d2263c7f31226 0x54449b44cb869a 0xae015897289ab 0x137e37785a3134d)) (q (w 0x23ec49d89330576 0x127c46a80ed0c62 0x13de03f83cc89c3 0x2caa286c3fb1af1) (w 0xb0c54f44c18982 0x14d60b98bae8a63 0x31ba29ecbd10af2 0x16722a4c31d0b72)))) (q (q (q (w 0x147c0f8456b8a76 0x15c61148d1c83e3 0x34ea2bcc31f1351 0x17e455c412f825e) (w 0x16862fe8c668afb 0x92123c5fb048d 0xc942a4402586b6 0xb162fd82c4864b)) (q (w 0xe6a1adc3a91ae9 0x764243439b8bf6 0xea660883c283b3 0x22a1e1cd791435) (w 0x321469e408b926a 0x168e0ac8afa8a93 0x339229ec53d0aed 0x17dc520413b8276))) (q (q (w 0x29618a80a48aef 0x11ba2dfc3151a1d 0x1ff4263446f8042 0x17262fb8da0898f) (w 0x26a2e7c0210619 0x17ec690409b8bf2 0x15e02b81268ba3 0x177e3138035166d)) (q (w 0x97a2f0c07500b9 0x326a12fc0350032 0x145429445eb8442 0x10f45a28a0c8be3) (w 0x344c48f89e10802 0x17d66238d308803 0x22f469381d508cd 0x21bc1fb821e8bf7))))) (q (q (q (q (w 0x110c4ac421f90d2 0x2e2221c0d30e1e 0x345c2cb45ff8c2e 0x2e142b480410b36) (w 0x1dd41b3880e8083 0x21a1b3c8550ff2 0x1e22043c0050012 0x2fa4431460b81c2)) (q (w 0x1dd405d8a368c2b 0xf7445d461d8ff2 0x45c09a413f827e 0x1045524117825a) (w 0x188624f88408c3f 0x1cc2314c0751079 0xb9440e462d8042 0x20c231bc95b0f16))) (q (q (w 0x8ec0b146218c42 0x18f6198845682c7 0x19162498b75092d 0x154a1bac38f06e9) (w 0x1de2325c54b03e2 0x69a329c7ff017e 0x279232ac17b030a 0x13c2222c445113e)) (q (w 0x1162278c4f312f2 0x4a334c63d0ca6 0x8ec2b5466b806a 0x2e345e086528ad7) (w 0x8d222bc45908ae 0xf5c1ed8c7d038e 0x1b140f38608838f 0xc3418581990bba)))) (q (q (q (w 0xec0ee85a2846b 0x41a336c2bb0572 0x3ec5fc41078696 0x3224204840e8cdf) (w 0x2344f889e68813 0x24745cb4679899e 0x11fc49d82128d47 0x846d946a586d6)) (q (w 0x194601086508d57 0x34ca356c36b0775 0x362409246b5988e 0x1fcc39b87488d6f) (w 0x28dc38980cb0c2e 0x1b1e0dc8a3a8d77 0x1fda365c2a30ee5 0x246444446d199fe))) (q (q (w 0x213c44a885f111e 0x22cc2328cf08db3 0x2fc10346dd89ea 0x1d1c65586088dc3) (w 0x952372c29f0542 0x11cc52c4255818a 0xe5c2a046e988e2 0x6542944397871e)) (q (w 0xc841ae46f1833e 0xc9c4c883a486bb 0xb5c47280d68de7 0x10656c80408def) (w 0x20522fbc5f71479 0x200237cc8170a16 0x2a0c31a47039786 0x18d66c783dd00ca)))))) (q (q (q (q (q (w 0xc9a386c1b9118d 0x14da388cb1f1b62 0x1aa41df47178dda 0x1cb632781c28e4b) (w 0x1cc62b38ac11549 0x228a10dc2210435 0x3b424247378a5e 0x18c5ac473d8836)) (q (w 0xfdc5a94227844e 0x211a39fc86d10d6 0x144c42b887f185a 0x110c51c47438a32) (w 0x1c4c45e8c6c8887 0x1d3e11385f28e9b 0x203c436868710e1 0x1dc63e48a008eaf))) (q (q (w 0x1622339c67310b5 0x26a2c4c0030102 0x1e1e40588bb0b0a 0x9ee0f2827b0fd9) (w 0xe9e1948059074d 0x30723c7ccd70a99 0x1fc40d441d983b2 0x56404f828d0ff6)) (q (w 0x19dc51b822f04d2 0xb64405800b1476 0x8cc3ad422f8bf2 0x57461287c28bf3) (w 0x17c3e4479382b2 0x2fba3d0c129024a 0x8e433c811b00a2 0x146267850514e6)))) (q (q (q (w 0x1c2208dc21700b9 0x32243af83d10466 0x367233cc8810812 0x7340ec47a582a2) (w 0x12dc4fb89ea83b3 0x12469647b1885e 0x1ede2628c348093 0x222c15181850d71)) (q (w 0x17cc3388851100a 0x1ae63bf80210fd6 0x186a3ddcbed10a1 0x8401147c18042) (w 0x1f6e6c885048f8b 0x182402b80db0c01 0x28424240578542 0x1c4c36480e7146e))) (q (q (w 0x1fae1b18a208fbb 0x754005862b020d 0x41e25887130aee 0x218426283250e45) (w 0xfe46d58851168e 0x257c40280210be6 0xb4435c8bcb1036 0x1acc2f6462b9326)) (q (w 0x13141bf86550d67 0x2d1c15888610536 0x1643f6881b12be 0x32c36d829301b2) (w 0x19c43158851100a 0x1ae401085f307f2 0x18ae44582d11b56 0x2ec51b82b1052d))))) (q (q (q (q (w 0x28da32ac5f30ce2 0x5a43bf481f8042 0x4a412f812482d3 0x884186425f9056) (w 0x208e1ed81d4861b 0x166a019c9610065 0x142045cacf0116 0x1462bf88810f4a)) (q (w 0xa5a412c1c50a69 0x201414180bb04be 0x1dfc3cf82d705ba 0x184c30b875f00a2) (w 0x8c48587130466 0x17f443f87cb0c56 0x30c084405185a2 0x114c1de4109883a))) (q (q (w 0x1eea12fc5d107b6 0x846d588bd09da 0xa142be881a8507 0x20121decdab0d72) (w 0x167444a441d9b5e 0xca41d88da28bfb 0x1d7a1d8c36307a2 0xf6c1f4883f09ee)) (q (w 0x214227bc3d10d72 0xec42958cc50526 0x222c01381af0a8a 0x166c65685551122) (w 0x242c4ee86b90ad6 0x1c4c30b873b0dea 0x88414183d10042 0x5ec295888a8763)))) (q (q (q (w 0x1d7c194807f043a 0xfa427bc4f7107e 0x1ae41d8889507b6 0xa0c010890b13ba) (w 0x161c2fe43b18442 0xa0c1e883b10a5e 0x24521d8c41d0442 0xf8c0b38c7704ee)) (q (w 0x99c3af822b07ce 0x85c10e81f100fe 0x20ac3e5817b0326 0x186c3958dab10fe) (w 0x15ac1d888990042 0x88435c859b0aaa 0x9de14183d1083a 0x10b41f1829314f1))) (q (q (w 0x1fc379801f0ebe 0xf341d080590062 0x14ac1948345078a 0x220443f83af04ee) (w 0x185c48589dd1b56 0x222c2cd80210e26 0xf4435c859d0a5e 0xc620e82210506)) (q (w 0x20fc445833110a1 0x19740e342778062 0xc5c300860f03c6 0x49c4b6803d003a) (w 0x1ec13386930132 0x11410e83bf03e2 0x5ec0c98cc5042e 0xf7413b852b0a4e)))))))) (q (q (q (q (q (w 0x14bc018883f1a5e 0x15ac2cd859d1116 0x7f443f882b0f96 0x1cac48589dd1b56) (w 0x185c39d86a70c36 0xa0c1e880210e26 0xec444c841d0442 0x161c27b401d8d72)) (q (w 0x7444a83db07d2 0x277435c841d0442 0x7614180211216 0xc610e8c090799) (w 0x1672019c0331959 0xac452540318062 0x1160108a370016 0x220448687a31b31))) (q (q (w 0xd820e3c01d10de 0x20fa10bcdab0042 0xa842da421d8dc2 0x1774005842d0abe) (w 0x71c19386c50bb6 0x1f2c28189ef0932 0x21bc6d5888110fe 0x1cac3418891003a)) (q (w 0x1d7a13bc0210c36 0x220438482330806 0xa0e1e8801d10de 0xa4e3bf80bf1a3d) (w 0x20fc2168851084a 0xa0c44a83fb1302 0x20ac3e5827708be 0x222c00e886f1102)))) (q (q (q (w 0x1af435483d11122 0x218213bc0210e26 0xfec20088510526 0x74437850308be) (w 0x74238886e8507 0x1d7c11982168527 0x225414982390763 0x226448685030506)) (q (w 0x74437888104ee 0x9de01087130d7a 0x2a8a141c3b11129 0x31ac525881b05a2) (w 0x2ec58882a318c6 0x21bc0a8879f0efe 0xfe430d8683003a 0x1cbc41f42938be6))) (q (q (w 0xfec3bf80bb1b56 0x9dc149875f0506 0x9de00e886f0042 0x22642ee830d1515) (w 0x220424c890d038e 0x8400e886f1b56 0x2144385821c838f 0x6bc2a283630efe)) (q (w 0x16742cd8ca70aaa 0x140422f82170442 0x1a0c39586f5038e 0x222c010861b0e76) (w 0x21bc35c82771122 0x185c0b441c7803a 0x1e7c44c886106a6 0x14043ea890d13d6))))) (q (q (q (w 0x9dc00e886f1102 0xb6a0b4c1c7112a 0x843cf861b0e56 0x126448687a31132) (w 0x224400e886f1102 0x19aa10ec1c7112a 0x2ec58881290546 0xfe43d2879f0efe)) (q (w 0x17cc10b86830c46 0x87428280210c36 0x20ac3e5816908be 0x744378dab10fe) (w 0x5a60e3889504ee 0x28443cf81510cf1 0xa8c00580511132 0x744378dab0efe))) (q (q (w 0x14630d86831122 0x1443af823306c1 0x8842bc40519b56 0x36ac3bf82a30046) (w 0x21bc0b48051112a 0x226200ec021003a 0xd6400583bd0c56 0x36ac010861b0d06)) (w 0xb803a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,139104395919567),(5,933943),(6,1026919682631073939),(7,1053941280395296874),(9,29233222134318968871025431756408151786084309843978),(10,86),(16,129),(18,1053970420540760265),(19,96768768688296),(20,1288055334098911249),(21,70730204160208885702017159),(22,1139543212648267957),(23,139104395919438),(24,8892267506061763010702),(25,9335137998015148032176),(32,72846451628441024945823924),(34,265743168031686678),(35,119860794843279),(36,71032804635591001771557038),(37,8154375214670621786268),(39,2147663886),(42,9335137994166656237728),(43,26125456894393832926306953222071927337765434376198),(46,1425454),(48,4026990624),(59,1582191371073917348503010435743750),(62,71032804604059206840443037),(66,316941969902793790644325793824),(67,113259563843727),(69,1139543212715114672),(70,1139534415279661201),(71,157240564908046),(72,103367400792108542871592982),(73,9335137998015013953709),(74,14315231909132372639788),(77,68726725247035),(82,2028471242300489109506482273075206),(83,70370891874318),(84,9335156015712192700632),(86,120960977551507),(88,13208337187768711700553),(90,1932092074401251350),(92,428),(94,11437499272096353927190),(103,62126165450784),(104,13577312604388663763017),(105,576524531696025650),(106,9335137998013403193519),(107,1441222253462618141),(119,122407096840672632358789126),(120,38690238431659348105814095),(121,432),(124,13355924648406880313355),(130,1139543211641249949),(131,174245343079435773286040180783739878744090),(132,856757880895007686586643202067),(133,623989789920938291659305222299),(137,544755278406032920444406988938),(138,9297595912347154038816),(139,8265132240304329556001),(140,76171219020335034714685615),(141,96768433111086),(144,1523798),(145,856725237389638826925274611738),(146,157232310468630),(147,157232310468622),(148,157232310435854),(149,157231907782670),(151,1288077326143430681),(152,10470162465),(154,15033663521),(157,576514084724989977),(159,576514084792033297),(161,123155772473377),(164,97315369451552),(167,199018785882147),(175,91819019944070),(176,94018043199622),(177,8892357563211104788655),(178,124806650757288),(179,14905419600110310195234),(181,4026925088),(183,2744448),(188,194620672491619),(191,2089335797133173826439968242941962),(197,10847144907794660253702),(198,788223404620783751),(199,11275657350),(203,8634071641874446803144),(205,16107044897),(208,96218677321870),(209,1085497266461343889),(211,93469629595694),(212,1427393350175690777636576004053539818221813778),(213,123314123386405015691821122),(214,1139543212648169641),(223,10994520702001000833034),(224,10994736874783114616842),(225,10994736881380184383498),(228,123314603015258981840576578),(231,1058470171944280203),(232,2213875024315052933134),(233,576519582752784426),(234,563003285104230429),(235,4036605040895039463498222948209950719916474408),(236,9298240006267967332527),(242,1058448728716075162),(247,576522878737186833),(248,130304208887976),(250,32438814507037),(251,1139540460647653546),(253,138554573168781),(259,4722830402015615115286),(265,416),(266,792729753094307879),(268,1139531666702409933),(269,11879292957),(271,8634085103188325433382),(275,1072094763337013064354354167825),(279,4612167936025257263121),(282,64475265903538122851603215419802140704),(284,1026944424327389329),(288,128653330300961),(289,14161445043),(290,131948911992887),(291,12987016787981905428497),(294,136123914096138964260731154650879536218118),(298,11437373171306787553299),(302,11289668611578937106450),(303,826978101976098343806891646990),(305,12483723443),(306,12081062034),(312,53329938096157),(313,1819518574713471015),(314,12618554794363924963398),(316,9335137998015013806255),(317,76170997447705630625464474),(319,139102986346675),(322,96722736381154323641860128),(324,8560302681626110263457),(340,14462504088657352523800),(341,1876184),(351,48384350666774),(354,12987016787981637378080),(365,14020088508102268911645),(371,76472970819353783790330044),(372,4564002723181297100501243107164215),(373,2515266397298923014271456770277404),(379,7302553856236453104770742550421544),(387,1139542662825083061),(388,589390329183402363656569190938310137233422),(393,1080983769819512859),(395,29922832695026112912244742),(396,247614909629780805311978291224),(402,139102919499964),(405,424),(409,58830449360938),(412,12027664488512367419398),(413,2068998919981883390543564107759622),(414,770178765380444234),(415,481918149437308975),(416,4722884429266077171738),(423,139104060137653),(424,8412701699742960402574),(425,28723617905),(426,9335137998015148163150),(429,15906595021),(430,1085496718115070157),(431,4722848400468722704410),(434,247611886577249404253492232224),(435,8265123232003817996320),(438,2028466290842674116885172300431366),(441,12175256455500821782538),(442,262473514573408822846990909450),(443,3813882065300745560858799776979029577131638818),(444,1139543210836172973),(446,129207717552333),(450,1139531116342124698),(451,15839617194),(452,134155989352537),(459,1630361895557537869),(460,76171219020324041007947980),(461,15200626076826045120544),(463,30239925411854),(465,111611974221965),(466,132505111437488),(467,7342448203917374709792),(468,132505983983792),(469,12322888959833724805134),(470,8412526041763293757582),(476,1504246261309063238),(477,1504246261309063182),(479,1504245711217672206),(481,9298244509318241820880),(484,53332287348790),(490,4612194984015663063088),(492,13651644576718465384498),(495,100949475365900790123339790),(501,2271877492634163252127011237855298),(505,1026937277300465809),(506,15033221153),(507,1053965465825337440),(508,3547423),(514,542264285573855104046893105174),(515,13577366650333239574575),(516,1026944420837302417),(519,1026944423521656977),(520,1139536065151492256),(529,12470404365078758055954),(532,916146359274931756155043266610),(535,1085492869623152800),(540,15089733922307694616582),(543,8634062628074497917066),(544,1103511116020621519),(545,70730203804396475780882482),(546,8892375604000712237256),(547,916146356987535491015058538524),(548,4722884429816101527578),(551,936862535436583047),(552,131956428636249),(555,1540344328164663378),(556,1540279456911474710),(557,1540279456911376406),(558,1540278906820018198),(563,85768417255452),(565,123314123386405014953541657),(566,846816880928945627130434871318),(567,96723363809133163582980128),(572,15369764897),(575,1558296054712647754),(576,1080987069696835665),(577,1558296054712582170),(578,1558295504352788506),(579,1062978719843836079),(581,576510784042172430),(583,8117553796213210980506),(586,990912328102002771),(595,2150183023526277184971203076702218),(608,139102919450829),(609,309519770017737215012013080598),(611,8301989684261767725110),(613,31738066265497961972989986),(616,1139536064882999453),(617,307042983687456028022492430370),(618,1026944423991419025),(619,12322934001327489499150),(620,106390084321065885076029457),(621,38689205287875036433350678),(622,12987016787981905813536),(623,63145347823026137458639241922992365619),(624,309519770017737200168606105614),(625,57491443542417847953778846112267059206),(626,1558304301049856011),(627,100949106403997718168084494),(628,114856807863553935649718301),(629,576504186167099414),(631,1612416773058781222),(632,106394327139756832751026255),(633,12987084341976316444704),(634,12987084341976316379168),(637,11437499272096421175318),(639,1013429227063165089),(646,132506520920271),(647,1139536065151500448),(664,8080525187430506422427),(666,139100771688618),(667,1621357445551554600),(670,1080994218401956027),(676,1288161447306821744),(679,71335294263840300300902575),(680,1062978719843696715),(689,13429734148749316948012),(690,13429788193594314162220),(693,132505111224489),(696,8855491099951259574315),(698,132505379643537),(699,563003285641101341),(700,132506252288176),(701,1135037413930541228),(702,1441220604195176480),(704,12618090910408166268950),(708,113812004266123),(720,1441214007192444960),(721,262473513392659557448776220682),(731,1675407238955171892),(735,2332724718724998253256490438705158),(740,2158003661430264906565246617357488003359393888857611157510),(743,175925887369248),(744,508960090113040416),(747,1053957225595887754),(751,3189129079498663883898924197570814065795809286),(752,11677589519),(757,96218407903247),(760,1612345298226266150),(761,3539072),(762,981886983817371675),(763,563013732344275036),(764,1053921485226065969),(765,9297861645066738204704),(767,287),(768,14351864145614343323654),(769,113813010628742),(770,14499438098204019736582),(771,14647012050793696149510),(772,14315123789751604543522),(773,85768014315547),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,3449143),(778,9298212975317508284491),(779,3514655),(780,3547451),(781,3383424),(782,1008876691717881882),(783,626470506330030860124707995828),(784,9298140911124588765262),(786,3547417),(787,1825580289944514897476308764278790),(788,1080977167783157775),(790,353),(791,3383583),(794,31133418915283601339891729),(795,138550948626493),(796,1058448728514674830),(797,14499591230488700059682),(798,12618036865563303231567),(799,14794739135668052885538),(800,3187043),(801,10884029392041627942946),(802,120410080493714),(803,3186987),(805,1058470170803470504),(808,63779392733266),(809,6845816855),(810,38687876996188294187581465),(811,103366643884202),(812,4722830383870988599310),(813,3547439),(815,2271877479334687806636249575604240),(816,3186995),(818,10551929466763845304337),(819,108816532138533191453835302),(820,1540279456911474767),(822,52174349017582079009859655311515041832),(823,8412728727936787808413),(824,3547447),(825,8043343422169838641184),(826,3383611),(827,576493741612089370),(830,13208332681418425950255),(831,108202661326189092844003375),(832,98967590600806),(835,563012079788089376),(836,3547457),(837,14647165200672710262850),(838,11142090152090762821673),(839,3318099),(840,14942313105852063088706),(842,15052993570294320398402),(845,3187019),(846,12212194965348715659298),(847,102265050841121),(848,3383631),(849,72846193360509345973526728),(850,481935743771099215),(851,3481935),(852,3514703),(853,517964540790104090),(854,12322906976431257542670),(856,1080944184179867760),(857,9335043406478376927403),(858,119859250954267),(859,3394610782210772647958),(861,7600707147089259528218),(862,3514711),(864,1085492868750647441),(865,3383643),(866,14020966716625668972576),(867,4722848401019082498074),(868,3514715),(869,119852807692343),(870,2515266406971510306941989988876316),(872,119859250118683),(874,3514721),(875,1441220604195176496),(876,13651671607113128214578),(877,1288077325875019802),(878,67797767510154071687691313062422511645),(879,581900130853547722569569075361),(881,3481959),(882,7870322672225898957079418149060642),(884,1058471271858905295),(887,1558296054712647739),(888,1612345298024603689),(889,8892357580805170102448),(890,3481963),(891,4722632226036804460570),(892,1053944575104409658),(897,128650578780214),(899,1134986279256711183),(900,563012083009585200),(901,114363102478536),(902,91277847448039477437923375),(903,3416435),(904,8670996655769617293516),(906,9298240005718076661856),(907,1837530227665338408),(909,563003285842886688),(913,120960977633482),(914,1932087675817869326),(915,1013423729370775712),(916,563003285842821152),(918,14905446625006609326090),(919,576504185160384529),(920,76473450479738995382894798),(921,70372771102752),(922,8634062630277010899082),(923,1612416773058781282),(924,12618090910408166268998),(925,3473536),(926,12765664862997775466555),(927,896344759624742161511382515786),(928,1179681),(929,24832065637),(931,14315123789751940145186),(934,67707889255344507332067350),(935,38689315873746291712589841),(939,76171182081785596146475040),(947,14942272563556993163270),(952,7890565463819542844999709120208902),(962,38688983926947801589170246),(963,38690238422646651359813664),(967,9298240006267967348906),(969,1630431714076123171),(976,963203791195364248659031146513),(977,1026944424931295389),(980,80273610948662),(983,927821796849270862),(984,1085492869623144608),(985,14315123807345938333762),(987,1139531115805499549),(992,413),(994,3758489632),(996,14351864159359312551942),(998,11806492700365767835677),(1000,1135006073687965820),(1002,8412728726288929980573),(1003,2028404386283927211470834052063238),(1004,14905419600110645796898),(1005,1085491219214500000),(1006,576510785048805395),(1007,102816485294234),(1008,27808651491857247890653210),(1009,98967590600758),(1010,1139531114798727325),(1011,128657893703713),(1012,1085481321395208337),(1013,12766061198457352970266),(1014,1058449279075868826),(1029,68723436552224),(1039,2147696662),(1041,4612194978516896579613),(1042,139100771705005),(1102,100949475365906288218857546),(1103,125359158403281),(1104,113813011112078),(1106,2629919),(1107,68722698223645),(1108,1288079525166710806),(1109,1058459725644046478),(1110,576491541783298065),(1111,1008908577555570715),(1112,12987084341976047943712),(1113,193520556769360),(1114,119859250511899),(1115,119857237147681),(1117,576514084792041504),(1118,576514084523606048),(1119,4722884455657577693222),(1120,34759975017706602023297038),(1123,11142297321521979711530),(1124,1441214006924009504),(1125,1277985),(1126,576510784042172438),(1128,34760011924705551143452694),(1129,1080949679992578107),(1131,1288082825849298958),(1133,15033565217),(1134,1013423728900579470),(1135,8855419053355559501905),(1140,8412728728488691105946),(1141,1139543212648317130),(1143,1139513522008596634),(1149,3416379),(1152,8855274888140710928435),(1154,14351864157160289263626),(1155,8412728729038447321295),(1157,3440768),(1158,1139536065151606984),(1159,1139531116141191322),(1160,3481903),(1161,1026944424327389391),(1162,576514084792107040),(1163,123159932780577),(1164,111829881547431942942285874),(1166,1085491219953033423),(1167,16980418780),(1168,3449175),(1172,2547999),(1173,4722830383871055749134),(1175,1139536064883155144),(1176,8892357587952868196564),(1177,3416445),(1180,9335137994166656278737),(1181,3416411),(1185,96218677100678),(1186,6510051384),(1189,104581381537576552160452686),(1190,109412398870107956041179215),(1194,120410483581133),(1195,1835041),(1198,102265051201597),(1200,1139543212648112304),(1201,11806492730052850417711),(1203,1008926173768187931),(1208,3449203),(1209,8634058125027579117706),(1211,119852807610407),(1213,1135037413930401964),(1214,102816753819802),(1216,1085492869623087313),(1218,2170465435547780508135207559380998),(1221,1630433364417462346),(1223,8633913992245169733770),(1224,1085492868750647503),(1225,227),(1226,129207784136843),(1227,129207784562827),(1228,1139543212648317098),(1230,932356185352691847),(1231,1058448728581857422),(1233,123151745228855),(1234,9335079442422691348680),(1235,14020088509750865256508),(1237,1914056233065988110),(1238,990912328639144083),(1242,842269349196808334),(1243,11585073225236054728730),(1244,3416427),(1246,138548935098401),(1247,1085481323139809415),(1249,13355960682153647882282),(1250,139102986403949),(1253,1950089428668301334),(1254,79167991635984),(1255,1085491220020134095),(1256,1058466323049865370),(1260,14020088508102268911676),(1262,3449191),(1268,125359426838732),(1269,1026944424931451080),(1273,139104060383445),(1276,1585329197751664657),(1277,1058466322915647686),(1279,79168461463567),(1283,576511335945879578),(1285,563003285842837578),(1287,13429788193594314154028),(1288,1441220603993653277),(1290,13356005721448725102666),(1292,12765709907790410670109),(1294,134702725243050),(1295,1288061931168702486),(1296,12765709902292852490266),(1298,62126433886240),(1299,262466865186225991416331452422),(1300,1139539913509298381),(1301,102816082509963),(1304,936862535235256395),(1306,13577312604388730871887),(1308,3408000),(1309,576493741612023834),(1310,576529479565672540),(1313,9335137989768072790221),(1315,262466865186225991416331493382),(1316,139102919286941),(1317,576491542320398358),(1318,123157785034785),(1319,13577312604388260962351),(1320,9298244509318241714380),(1321,130307229155533),(1325,1558296054712582203),(1326,896312544523829383),(1327,891425031278863905493223014470),(1329,1396163716999209010),(1332,9335151511563212128460),(1333,1012721393541574235948188811274),(1334,15089999657227509891106),(1335,16617114724944771795730637837180223498),(1336,53330005327897),(1337,123708816728209),(1339,442401),(1342,1085463728604979342),(1343,12175256455500821782571),(1348,120411087610010),(1354,940873120095320660024565923891),(1355,86447494243346117275418638),(1356,1139544860908806301),(1357,9298240006267967594703),(1358,9298240006267967471818),(1359,8080516174183870578843),(1362,76473450479738995181469900),(1365,1288077323928805393),(1366,71032730812578761746538634),(1368,120410079993883),(1369,76473413581748347780825288),(1374,76171182131347190535807180),(1375,1288114711418036256),(1377,1441220604195110944),(1378,1013430876330262673),(1379,3506273),(1381,1026944424058912928),(1385,1504253408134668358),(1386,8296332496021207130562548075782162),(1387,1378133375638200343),(1388,1085496717980950733),(1389,1630361895557636173),(1390,13318999609771288756258),(1392,139102986395829),(1394,102815746965650),(1395,1049453076279804103),(1397,103366643843242),(1398,103367400792108542938767439),(1399,247605539200129040543652315146),(1401,8634067138824843673804),(1406,1139544862318362829),(1407,1540294300318351379),(1408,1085496717980852429),(1410,120960977633355),(1412,103366643761299),(1413,38689869442725882091987023),(1414,8892393620597372199057),(1415,139104597278893),(1416,1288059731944095769),(1417,130306826453197),(1419,8412701700842472407194),(1421,1139544862318100653),(1424,1139543210836074669),(1426,8670987639222433071242),(1427,112443752373284640605765714),(1429,120960977592525),(1430,9335115476168116633800),(1434,18777373921608059924081185396179214370),(1435,1288077325875019790),(1436,113808983597131),(1437,35365286459720864111280180),(1440,76171219020332837369405644),(1441,16443138194),(1442,9335137998015148269772),(1443,10551947485560669921312),(1444,9298244509318241714379),(1445,1338782651207984607975840436797446),(1446,1666430276136091730),(1447,13208332681419164295238),(1448,131948911976471),(1451,38687840102695747849551898),(1452,8782600301256811027701615930114062),(1455,96723363286691963482791968),(1457,131948911910951),(1458,1058470171944542378),(1461,576487143736950822),(1462,11437499272096421175334),(1463,11806425144171730042905),(1467,123151745146919),(1468,68917073748281311054004381),(1470,8634058074443668545626),(1471,14564253830),(1473,132506990543049),(1474,129207784546474),(1475,1085491219280551951),(1476,12322906976431257542726),(1477,856757874586225719177231654945),(1478,1540279456911474743),(1479,1135030261869445181),(1480,927843788289327131),(1481,1080966175620202523),(1486,68723436568618),(1487,163425616307353245215308726278),(1489,8412526042313250930856),(1491,9298244509318241452204),(1492,15089733908563463725062),(1493,102816753819818),(1496,1139539913509134509),(1497,1139539913509036205),(1498,1080977166776803345),(1499,8412728729037641613469),(1502,247606446115881703097323814922),(1503,100953939941839588544659470),(1507,9335151511563211866284),(1509,1058470170803527855),(1511,7302553856236453113800483941245000),(1513,8633913992795529773222),(1515,1139544862318485692),(1516,1013428677374083216),(1517,12765628834750780792858),(1518,4722884455657577725994),(1519,990912328639144093),(1520,13355929156955920621615),(1521,1058466322915647630),(1522,1013423729169260689),(1528,8634058125027780444298),(1529,1135039612953428137),(1530,1080977166776803382),(1533,113253321924623),(1534,23),(1536,132506990534857),(1539,13208386729564038815782),(1541,59487841451501625295229686656497401895),(1542,108202698242195238399959087),(1543,96768767614991),(1544,16175112368),(1545,1135020364117237831),(1546,70730204160226477888061574),(1548,76473450479738993033724076),(1551,1135026965348057115),(1552,103371422700243763445039126),(1553,12618581872587074895894),(1554,13355924648408021327914),(1556,62871780364736984255660168),(1557,1139543211641364653),(1559,539769060099315557196938428422),(1562,990912328102273181),(1564,120410617364555),(1565,1085495068646301872),(1566,1058466322915647688),(1567,1139513522210095258),(1568,1026919682631098536),(1570,113254932537383),(1571,119857236893723),(1572,8265123242997524987979),(1574,450583),(1575,1053944571010342955),(1577,70729023428980979902242951),(1578,10552375365460568571926),(1579,6845554711),(1581,1085495067438088337),(1582,563012083009732650),(1583,1396163716999208998),(1584,3367548648892260790728930442054176270729756678),(1589,1441222253529718809),(1593,835617),(1594,1711436585126035516),(1597,747805852612901954708832616486),(1599,10847144907794660253719),(1600,704545),(1601,1914089222441812010),(1602,131951865233441),(1605,14942159963120948363279),(1611,8412728726285708402833),(1612,112443752373284640605503538),(1614,123709756661965),(1615,503638508409663170661393010583121042931746),(1616,792729752825872427),(1617,38689205310399632579715104),(1618,76473450448211049077776560),(1619,128104917229738),(1620,8412728728488490205391),(1622,1139543212648169648),(1623,123323641973908741550309414),(1624,1139540463197847709),(1626,59485224696296469153607600217912557602),(1629,8892357587952934846621),(1632,932341891634348167),(1633,1049437680767467574),(1635,936862535503691847),(1636,11806492698165737947153),(1638,1825612478804273427330400673480719),(1641,122407096840666035289022479),(1642,132505044066449),(1644,138546787065911),(1645,1085496717980688557),(1646,4722803382066446860314),(1647,68916815340722098231640220),(1651,9298140877039728304144),(1652,1135039057962598461),(1653,1080983767806246939),(1656,123314123386407213708361757),(1658,91276150149420264703877134),(1659,14630469655),(1662,119857237680263),(1664,13208332681419566997542),(1665,16616688715104353277841031299877453839),(1666,9298240005716868702286),(1667,1139540462795194525),(1668,1080962878159519856),(1670,986403780672307293),(1672,981870487519322139),(1674,1026919682966642856),(1676,108203104088588605979025455),(1678,8855491099955487432747),(1682,9298239962829606887517),(1683,138546787393625),(1692,128657893703769),(1697,1414163272303001629),(1698,8633913992243559088167),(1700,1360149213027319846),(1704,203417369329699),(1705,76473450479738993235148974),(1706,9335137990317962666160),(1709,109412029908202684592807978),(1710,1085481322938507406),(1711,1085481319381712967),(1712,93699351430003140235485206),(1714,8670996655768945770638),(1716,13825064993),(1719,96768164479022),(1727,11142342383907002245162),(1729,7600851288121295372422),(1735,1288072926284922897),(1737,1504246261309030447),(1738,106390194929469433955590176),(1739,14020520895449146466411),(1743,1288061931168702478),(1750,1058448728514699406),(1754,76473450484243694387601553),(1755,1504317179809054790),(1756,12765664862997775466522),(1758,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201200ec591194d 0x4dc6c7400b8016 0x124c6cb82ca8047 0x28542a18363035e) (w 0x10642d640518aae 0x1bf4300868b04a6 0x160c2b284d30df6 0xe400d81e7033a)) (q (w 0x301c1068b6b0692 0x1cec37185f30cb6 0x74c1c98a390e1e 0x177c09241698a16) (w 0x85e0b78b88838f 0x140a10ec71f164d 0x94e09688cb099e 0x9de119813d1015))) (q (q (w 0x1eca141c50b1299 0x1dd2149c49b093a 0x7fc15c430d8282 0x1fca1acc25716da) (w 0x308a1b0c74900ca 0x2d0a1d8c775017e 0xca451840ab8156 0xf7625c8490877b)) (q (w 0xf7a1f3c3fb0795 0x185c09243df80ca 0xf12200c2bd0cf6 0x17fc36d440395ce) (w 0x1a2c5a782168833 0x6fc5cf864d066a 0x242c4ee836b03a6 0x321439941d38042)))) (q (q (q (w 0x85e010881911a6 0x19dc503872b1529 0x29a20ec0210c36 0xc32053c02100ea) (w 0x844b14425817e 0x11c66c1805c885b 0x203224ec0210e5d 0xb6415d44f784ee)) (q (w 0x39c084452b81da 0x95c14f866c8213 0x8418745878332 0x164601088b0861f) (w 0x1632279c02109e5 0x842c5458d8042 0x16d601085d88b17 0xc2a27ac02109e9))) (q (q (w 0x8448a430b8042 0x176e0108a4a8bb3 0x242a2eec0210f09 0x8458545df8042) (w 0x17f601088bc8be7 0x22ea30dc021117d 0x8451e46238042 0x197601086768c57)) (q (w 0x2f72335c02118d5 0x845b5466d8042 0x19e60108ca28cef 0x13aa33dc0211255) (w 0x8466e44eb8042 0x1ae60108a3a8d27 0x136a370c0211991 0x8445644db8042))))) (q (q (q (q (w 0x4ee010813a8dfb 0x2332224c0210891 0x8404247138042 0x19660108658810b) (w 0xba2397c021140d 0x846ca42e98042 0x1cee0108b588e67 0x35a184c0210611)) (q (w 0x841a040d78042 0x6a601081a88683 0x4a3afc0210f99 0x8410340138042) (w 0x3c601080f0840f 0x1012142c0210509 0x842fd44058042 0x87e010821e8bf7))) (q (q (w 0x1aea069c02101a5 0x8427846bb8042 0x7be01081ee89e3 0x122a1afc02106bd) (w 0x8436e448b8042 0xd9e01083668dbb 0x8d230ec0210c39 0x840a442358042)) (q (w 0x1d3e010874e8293 0x1e1a363c0210d8d 0x8409f477f8042 0x110e0108442827f) (w 0x41a113c021044d 0x843a641078042 0x1bde01086f68e9b 0x1f7232ac0210ca9)))) (q (q (q (w 0x845ab47858042 0x5a601081688f0f 0x173a010c02102dd 0x182416a82b703ba) (w 0x1a24150829f051a 0x234c40c416f8c32 0x1e7e3e0872a856f 0x13d23d2c2a300c1)) (q (w 0xa8c3b547bb87a2 0x1f3612b85da8f97 0x1f76195850b1905 0x2052402c8391076) (w 0x162a40dc8170c36 0x1fba265c58d0996 0x20a640b88151a32 0xc32415c3e51669))) (q (q (w 0x1c7464c414d829a 0x203c2e88808905b 0xa8c3e6483f9032 0xd7a421c77d1006) (w 0x9c42ec435f84ae 0x51e0a38576908b 0x207a2bbc5d11005 0x1c0c4c5484797fa)) (q (w 0x1c8c19383631706 0x21264008b2b0ffa 0x15541b187030a81 0xc7421e89f3134a) (w 0x200419586f51092 0x21263fe8b2b0e22 0x27743ff8703179d 0x1fcc00a87fb0bbe)))))) (q (q (q (q (q (w 0x21465218b449097 0xf5c34886eb1095 0x1fc43fd88490fe6 0x200c42884ab095e) (w 0x1fdc22f859107a2 0x1ff424c87890942 0x1ffc5fe82068957 0x2126168816a895f)) (q (w 0x15042aa85850bda 0xc74391870306c6 0x2cac2bf87fd1566 0x1c4419586f51002) (w 0x12ac16287f31656 0x126422f87fd0b22 0x18b43c484a10fee 0x2112138c78904e2))) (q (q (w 0x9c6138878908be 0x2e435e8bfd0b01 0xb163fb801508be 0xb1425c821913d1) (w 0x8663fe82710ff2 0x104c24880d9103d 0x12dc3b4814508b2 0x16043fb87fd13d2)) (q (w 0x5422f80b90d7a 0x51c3b441458f12 0x1e2422f81450ff2 0x5165fe8219100e) (w 0x8c06c848f0fe5 0x104c20787491556 0x1af42c084590fee 0x13343b480b90c2e)))) (q (q (q (w 0x27a4239801517fa 0x51e0a2845f0ffa 0x160410cc9210bbd 0xb1611e83a484e3) (w 0x325a1d2cbfd009d 0x1641d2440f82a2 0x1ff40a8840888e7 0x201c16c8060891f)) (q (w 0x52250c7ef14ee 0x1d2426484c707be 0x200c0a3848f0a06 0x12ae5bc850287bf) (w 0x200c1a986a907bd 0x155c0eb43df8ffe 0xb8c0ec88010e06 0xa943e985cf0fde))) (q (q (w 0x8cc13b830f054e 0x5443b487490e9e 0xcac34186f507be 0x1e9c3fd88070f82) (w 0x200c4c98a770fe2 0xb444e2858c83af 0x8cc3e0816b0e0a 0x234280874907a2)) (q (w 0x29dc40181d7099e 0xd841d2408d828e 0x1fba0ebca77139e 0x2efc24582779796) (w 0xa9e53b83af00ca 0xa9c3f9847307cd 0xa9e05c86a914ee 0xe9623f841b0029))))) (q (q (q (q (w 0xe921efc7f706c6 0x20021d2c0b90d92 0xd841b5848b04ee 0x230213bca770fe6) (w 0xfac00a805908c6 0xe3c13b83af07ce 0x1f4c1ef82a7074a 0x1fec05c874f0d92)) (q (w 0x13b453b87f10f4e 0x1da43a4857f1326 0x1e8c25d87f70686 0x51c3fe81d70932) (w 0x236005808d091e 0x2c6c0f981751949 0x188c1e88b8283af 0x174033867a84ef))) (q (q (w 0x22c033c221046e 0x21a41bc86c10ea6 0x178c25e802f04ee 0x126425c81d7125e) (w 0x5220ebc57302ea 0x167c3ba82778546 0x75c22f889f09e6 0x126425c892f0a72)) (q (w 0x1f0436981750ae6 0xa9e2058b0c83af 0x14e4153814303ad 0x12e42b98175125e) (w 0xa2c2d441d7898a 0x205c37c8c0700c2 0x177c4b889dd102a 0x16ac06c8494871f)))) (q (q (q (w 0xe3a1d2c2570892 0x15d41ce83a50286 0x25c42d781051642 0x14e4596852f0bbe) (w 0x7b44c989991262 0x30ac2b985ed05a2 0x171c0ba85b90016 0x7cc2cc81d7161e)) (q (w 0x50e2b981d70bda 0x4b421789390a1d 0x7ce29c82a683af 0x5d40f984d10209) (w 0x4d446d81f38ae6 0x32c20ebc17503ae 0x1342153c2f90ae6 0xbe6082817506f2))) (q (q (w 0x7cc35680650ea5 0x188c353885510d6 0x12644c987310656 0xbe41e8802f075e) (w 0x41415381d70286 0x176449083b083e7 0x7cc22f80150bbe 0x50c15381050932)) (q (w 0x1b8c195410583ae 0x1bb417b8c9883e7 0xa8431f86110e3a 0xb4404542a7853e) (w 0x1eac153814900c2 0x76c2e6857f1022 0x25c44ee81d70ae6 0x89465a42f78bbe))))))) (q (q (q (q (q (q (w 0x9a1bcc18505f3 0xde20b6c16d038a 0x5b402e81850be2 0x76c2bf87c50292) (w 0x17c21bcc5df13ba 0x93c1bc82a70516 0x17a42d785a902b6 0x17342bf82f705e6)) (q (w 0x27740eb857303b6 0xd5217bc5df12e2 0x5d40498aa5075e 0x171c60084448127) (w 0x15cc0ba802f1076 0x15d4033875a86f3 0x16e41bc85730116 0x1be417985ed0bd2))) (q (q (w 0x24c2b982f70a16 0x22a033c1431326 0x22e17985730292 0x22c0a4c2a30ef1) (w 0x19e0eb8067102a 0x34443cc82d70891 0x26645be82a68117 0x38c0ac81af10ae)) (q (w 0xb5c3af89b70572 0x75c0ed85cd0afe 0x186434482571326 0x177c4b889dd01e6) (w 0x50c08280670116 0xbce285879a81c7 0x17a42d78093088d 0xbcc15340938ae6)))) (q (q (q (w 0xb440f680611332 0x38c3c187950126 0x177c4ee89710116 0x15fc4c9806704ae) (w 0x4140eb81db0b9a 0x5aa033c00b0286 0x1b4c27a408b8442 0xa5c63f82948127)) (q (w 0x1fbc24587f681c7 0x29dc1e885fc820b 0x50e0a387f908be 0x1f742a081bd06e5) (w 0x2f7c3f787ff0e06 0x11dc0a28327087a 0x1ff438888010aae 0x1a6c10989b90932))) (q (q (w 0xe5425483e50f66 0x117c53b85fd0bb2 0x1fec0a387f9075e 0x29fc2a041bd8fe2) (w 0x20043ff87030fba 0x1ecc401869b0aae 0x1fec18e83430732 0x20043f985cd0fe2)) (q (w 0xcdc3b887b283af 0x1ffc3818527065e 0x2f7c3f78a510a5e 0xc9c0de843d1006) (w 0x1fec3f9871103ae 0x50c0a287f10f4e 0x27742fe83950932 0x185c10989b90bbe))))) (q (q (q (q (w 0x1ff43b480150172 0x1fdc2ec84a90b9a 0x117c0a387f90e36 0x12bc00a414394ee) (w 0x1b320a1c14308be 0x1ffc3348aed082a 0x117c1eb87f10ff6 0x51c3fc81450206)) (q (w 0x1fda0dec015072a 0x1da400a87110276 0x50c0de87f30ffa 0x17642fe85df1242) (w 0x29dc22f81470ff2 0x51c09d87f8837b 0x194209dc769002a 0x8720ebc4150876))) (q (q (w 0x75c36686910836 0x1fec1f281bd0e06 0xe540a281030fe2 0x117c53b85fd0bb2) (w 0x177c4b881470ff2 0x2c20dec143002a 0x1c0c0eb86cd069a 0x6f44018b450276)) (q (w 0x540a188070ffe 0x40c3fe87f10ff6 0x17f42ec8395028a 0x51c3fc845f14ee) (w 0x11d2058c5df13ba 0x2c4190831b028e 0x1fcc2bb87f88163 0x4543fc413b94ee)))) (q (q (q (w 0x50e232836c822b 0x34a05ac0b50171 0x106c22486ab0ba6 0x1e7c4ec40d384ae) (w 0x51e1388858828b 0x1c2a0dec4b9123d 0x15041b1848d09f2 0x21f443c85570a16)) (q (w 0x11642868abd0826 0x81c49089b9106e 0x6f43e885df0426 0x117c3bb80bf028e) (w 0x1a0400a87fd0556 0xc7c28d81770016 0x51e191817502e2 0xd8c0d780ed0fc1))) (q (q (w 0x146c0bb864b0a9a 0x14842f482d102e2 0x204c48f84990a3e 0x22403b41bd90b2) (w 0x235c00b80a106e2 0x188c45486ef14b6 0x1ef41d7847902d6 0xb440a38867104e)) (q (w 0x84c49d80f307f2 0x204c42c81bd10f2 0x5dc17d84c50932 0x147c29085e902ea) (w 0x296a044c1fd123e 0x24ec044883706d6 0x21640de88790426 0xbec26284991026)))))) (q (q (q (q (q (w 0x14842f4817502ee 0x1b1a044c91f0a3e 0x21e4044805d01da 0xbec2628859037a) (w 0xb440ba81771026 0x247c28f85210bd2 0x6f614e83888113 0xb4428e80610bb2)) (q (w 0x1e5c0a5891f0932 0x147c29085e905ea 0x226044814710ce 0x13cc2fe84a91055) (w 0x172c608845f10fa 0x1b4c14e829f0442 0x14843e0806102d6 0x209c3de851d0a22))) (q (q (w 0x2243e8814710ce 0x1ff40ba817102ee 0x17f40de87c48297 0x165c60883d10442) (w 0x219c28f851d0a42 0x155c3ee41bd828e 0x121c6bf805c83db 0x6f443e81ed10f2)) (q (w 0xb644098aeb035e 0x3cc0a5865b05a2 0x2c3e8851f0a36 0x5c40ba86810112) (w 0x11e2044c7fd02ee 0x172044c089028e 0x12ec5ef4147890e 0xfa4119858c8297)))) (q (q (q (w 0x5d610c845882e3 0x13d20bbc0cf1031 0x1de20dec75319ce 0x224020421d96de) (w 0x22419340419602 0xbce044890c8557 0x24ba17bc08911d1 0x22448942fb8112)) (q (w 0xc8e0448980863f 0x32193c08913d1 0x2245a0400d8112 0xd360448b2c865f) (w 0x143a1bcc0891565 0x2243ea43898112 0xe660448b16871f 0x8e21a8c08906a1))) (q (q (w 0x22449842398112 0xe960448906873b 0x2e8a1d8c0891321 0x2245db43df8112) (w 0xfae0448c4087cf 0x1e8a205c08913d5 0x2246da443b8112 0x111e04486c0887b)) (q (w 0x337a1d6c0890759 0x22402a44758112 0x2a604480a880ab 0xb9a03ec08900f9) (w 0x22468a42e78112 0xfce04483f288f3 0x13521aac08906a9 0x22420844878112))))) (q (q (q (q (w 0x123e04486a28823 0x19ba24ac0890de5 0x22422244af8112 0x12de04486e8888b) (w 0x58a204c0890811 0x2241ae41638112 0x131e0448d6486bb 0x32a2266c0890c3d)) (q (w 0x22402444d18112 0x135604487b08093 0x2b2a217c089085d 0x22401944ed8112) (w 0x13ce0448cba8067 0x12aa207c089081d 0xa3c3e240898112 0x12ae05f876c851f))) (q (q (w 0xb642be85871585 0xc5418880b489f3 0xc4641084ab1042 0x129a18ac13d0f89) (w 0x12f41bc44a783be 0x12f616b8d428957 0xfe418785eb0251 0xc443f8450d8d12)) (q (w 0x1ac07581268623 0x1446223859a8a1f 0x63a18ac2330629 0x311228dc6391b5a) (w 0x18e42f0451d80ea 0x57e02c815f0f5e 0xeb2132c27f04c9 0x7346d689b50fbe)))) (q (q (q (w 0x147e5a8880284ff 0x172290c0a508b1 0x2f4c02e450d8a1a 0xe94041844e8ae7) (w 0x1fec39d444f8816 0x1d41058157051e 0xcac48880f309d6 0x1b430045758622)) (q (w 0x492036c31100e6 0x1ce188812919a6 0xd4073801b0675 0x13c40f80b508ca) (w 0xcee188841b04e2 0x1efa016c7310059 0x15de0ab815d1a02 0x1332078c0f11119))) (q (q (w 0xc44537402d805a 0x8ee11d859c899b 0xcf6005833d1611 0x1b6c02c80d904fd) (w 0x24a4092458d966e 0xe7c3be4297852e 0x860108d92873f 0x367a2c8c2b700c1)) (q (w 0x9440ee81991a06 0x1ae42c882170c2e 0x1f1c05c881f0cba 0xadc3ce881910f6) (w 0x1df210bc311190a 0x36405c86171622 0x3de40180f70f3a 0xade15f83b50bf9)))))))) (q (q (q (q (q (q (q (w 0xed6436845109e1 0x12641da84bb0a91 0x2e436986170922 0x20f405780f70f82) (w 0x1bc40c487d6876b 0x99c02c829b0256 0x98c4a180cb14c6 0x92c43d87c71006)) (q (w 0x6d40d7850b109e 0x1b8c05c86171032 0x1742ef86130656 0xd8c444866d1a3a) (w 0xc444e8888f092e 0x9cc0c4860c8257 0xc440658a630536 0x2c002812a84c7))) (q (q (w 0x4ae1da80f7015e 0x222210bcb93042d 0x1641cf4273867a 0x342440181a1067b) (w 0x5040a5886c873f 0xb04139414b990a 0x125c1b1824b073e 0x3dc4e8888f04c2)) (q (w 0x26d2139c0af0256 0x200c1258273067a 0x1df2139c0f70256 0x7a40b542c18cd6) (w 0x71c2a2829f00ae 0x1bc03482050406 0x32c5318b370536 0x177c309832b0dea)))) (q (q (q (w 0x11dc43d87c70622 0x213c05c8617055a 0x223c139805d0296 0x200c125809913a2) (w 0x2bc095849706c6 0x32c027405781ee 0xb44122806084e7 0x9ca19ec80315d6)) (q (w 0x98419e42738c52 0x986057812b0296 0x9840e6827300b9 0x15c39a88030296) (w 0x4ac07b80af0012 0xe9c4fd4057909e 0x15c164412b898e 0xb04401405781ee))) (q (q (w 0x1f04341805705a2 0x3de285888e80af 0xf4c1988ad30c45 0x183c32481ab0316) (w 0x3a403882b70c1a 0x1aa4275881f009e 0x210a0a5c3110172 0x2064401877d0176)) (q (w 0x172130c00b00ae 0x20f2139c3110e9e 0x200c62683e7093a 0xb063be875d026e) (w 0xc7c06c80b30225 0xfe42828aab07de 0x160403286bf107a 0xb04281845f1182))))) (q (q (q (q (w 0x243ae8137109e 0x1df4005826110be 0x9c2032c803189a 0x2c4018c4d08be) (w 0x194207826110be 0x294c29e4065909e 0x3d417a85ed0fda 0x95c14b40b3899e)) (q (w 0x4a07ac8190626 0x16c34483f90c4a 0xc442c088c10d7e 0x12941b488d08027) (w 0x25cc30083290f66 0x20f4447805900be 0x8c2c68b3701d6 0x1f1c04c80091556))) (q (q (w 0xc44130885f10f6 0x3d437e805d0bfe 0xa8c009846908c6 0x19409681510eba) (w 0x217c0058803189a 0x1df43e3887b04c2 0x2cc44b4023909e 0x213c009802308be)) (q (w 0xa8c37e805d01ea 0x19409681510eba 0x2c401877d189a 0x98442f887b0f8e) (w 0x4c675881e8027 0x31340098c8504c2 0x1c9a011c8030027 0x16c1f6405f8652)))) (q (q (q (w 0x1a2c48286af0a1e 0x196188849b0526 0x181a059c3111309 0xc4400041138622) (w 0x4de188860c8003 0x29aa130c3110c1d 0xc4436642978622 0xc7e18886908583)) (q (w 0x1a5219ec3110f65 0xc44300439f8622 0xed61888604874f 0x2cea1f6c31115a9) (w 0xc441bb43ef8622 0x1146188876686ef 0x2e7a21cc3110871 0xc440bf44638622))) (q (q (w 0x11a61888ba882ff 0x322a248c31118c1 0xc44482449d8622 0x141618887c889e3) (w 0x189a2a4c31119e1 0xc4466645918622 0x3be18880ee8b2f 0x11aa2cfc3110e75)) (q (w 0xc442e4446b8622 0xc2618883088b57 0x9320d4c3110351 0xc441b2424d8622) (w 0xc66188831886cb 0x7220d5c3110355 0xc4403b41c98622 0x16e618886dc80ef)))))) (q (q (q (q (q (w 0x89a2e3c3110e9d 0xc445a542278622 0x41e18881068b93 0x5a22e9c3110f41) (w 0xc440e341698622 0x74e18881d2838f 0x3ca149c3110525 0x200c02e8b631396)) (q (w 0x17861d981268623 0x8d22f1c0810d61 0x40c2fa45e985a2 0x13ce279842e8bd7) (w 0x173a2f6cc5317a5 0x196c09385f199ea 0x2e407986170d12 0x17fe06f86b88beb))) (q (q (w 0x180a300c38106a1 0x2061c080030102 0x1e9c3fd82730e91 0x1fe4123874884e7) (w 0x1e43a046059006 0x32c13946078c02 0x1640408015009e 0x1e6300860700f2)) (q (w 0x2cdc1e8862f0125 0xc30140938256 0xe03c80430702 0xa6a021c0d9108d) (w 0x1184160407984b2 0x188c4598ad308ca 0x1f04369832b0d4e 0x9ce1d3833c8257)))) (q (q (q (w 0x30942a081e108c5 0x263c02e41e186d6 0x7ce0f98c068583 0x2961a283950149) (w 0x13c15f806b0999 0x117c3e78883071a 0xe06420841f082a 0x117c15bc2b7009d)) (q (w 0x5d220ac1391082 0x105443883270702 0x5d622f87810272 0x19dc38285230b15) (w 0x1ec53e43818f82 0xcc457f859680f7 0xdbc07c44158122 0xae401d82ba81f3))) (q (q (w 0x1974146881e8577 0x1b8c4b882a6851b 0x177c3e2850b05aa 0x223c405816b0656) (w 0x3d2231c7c710f6 0x168a07ac2a30176 0x122c16a84cd806e 0xa8412b865d0682)) (q (w 0x3d43be45a3853e 0x18061d3860881eb 0x186427d83010571 0x95c2ef80f30c26) (w 0x183624c86aa8c0f 0x2d320b4c1690fb9 0x11841b6460f88fa 0x106c08485dd08ca))))) (q (q (q (q (w 0x1af430b83310be6 0x5aa084c0b90d92 0x186a083c2e5020e 0x1c9405c436d82f6) (w 0x113c35845dd8662 0x200a040c0230102 0xdc03b444f9202 0xe42108a268be7)) (q (w 0x21043108a210e5e 0x187e05c86c90f5a 0xf4c1dd83910c45 0x138a310c0b90d52) (w 0xc2a271c12700e2 0x194271426b84d6 0xa4a032c81f024e 0xeec00d8347074e))) (q (q (w 0x143c073847b0772 0xf5c1ed806489c7 0x2e4364861707a6 0x18962cf80f280cb) (w 0x1f12313c0bb09d5 0xed434b462d8546 0x18e60a08870876b 0x11221f9c3f30795)) (q (w 0x4c358464b988e 0x112418087cc8027 0x19be3f4805c8cd3 0x172345c07f00b9) (w 0xa8c14c4691847a 0xf5c21b83ee8d2b 0x1c6c4d3841d0d8a 0x1a4c16c849f0e52)))) (q (q (q (w 0x1f0434182131266 0x1e9432a817687df 0x8a4312441d8546 0x6c414582b88c4b) (w 0xc2403686090dca 0xc14150829f0602 0x1c421c406d8cb6 0x1646a2829a8517)) (q (w 0xc26079804f0ce2 0x186a34bc0e7103d 0xcca34dc0190036 0x1a32351c03b007a) (w 0x114c1f6468d8332 0x71402e43ed8186 0x114e4da805c838b 0x1632356c58d00b9))) (q (q (w 0xa1602e8285114a 0x207a13fc27f00b9 0x163604687f70c16 0x1482305c6a3024d) (w 0xd1400d8035072a 0x207c02785d90d7a 0x1d3442a80b9057e 0xd1613887b510ae)) (q (w 0x17f441a87ad0149 0xd400d82b70bb2 0x1af422c881f009e 0x1af4419845b0172) (w 0x21a2052c0b9040e 0x2960528839056e 0x11b21cac01b00ed 0x15ac02e427184e2))))))) (q (q (q (q (q (q (w 0x49c01e85dc88b3 0xf5c31e85bf00d6 0xfe449086a715a6 0xcac2ec85fd0192) (w 0xcc410380f30bbe 0x116e5e5805c840f 0x62e0c581370c91 0x11b612b841b1019)) (q (w 0x161a290c8af10a9 0x161e27d856b85fe 0xdda05ec0cb0179 0x13741ed833115a6) (w 0x1ffc332875886ef 0x1d241b084e68bb3 0x6043aa814a86c3 0xd8406580bd0c6a))) (q (q (w 0x19c44ee85770bb2 0x177c07286170d52 0xd8635d80b901e6 0x1fe4065858706c9) (w 0x1ee44328833101e 0x3cc338821311f6 0x1dc149824689cf 0x81c3f94635874e)) (q (w 0x32c3fd80cb0f4e 0x5b611b816c8c7b 0x1efc42d86530675 0x20e42e88888846f) (w 0x19262d786508677 0x110e2d7824b0885 0xcf2332c63d0149 0x1c429383a70a2a)))) (q (q (q (w 0x2bfc1b783ab0a16 0x22741ed837715a6 0xeae2bb84dd0662 0x1b621cdc39b0b7d) (w 0x113e109870f089e 0xcea357c3a70dcd 0x1d4219dc0a50c7a 0x13e227bc86309ee)) (q (w 0x84c47d87c10d06 0x201c5a3881c89f3 0x32c048463d90c6 0x1b0634384f88d7f) (w 0x117c08e860d0a11 0x1af40968739016a 0x83208ec41b0172 0x1e22284c15902ae))) (q (q (w 0x1b6c091460d811a 0x144611e85108247 0x6aa071c64301c5 0x15c410543ed87da) (w 0x4e43b94571841a 0x190e27886088273 0x1b1e26781511589 0x1b3628a85170b15)) (q (w 0x13d22f1c0830bc5 0x174a256c3d3095a 0x4dc32744f589e2 0x6aa0e0c1c10ba7) (w 0x1c43698439095a 0x13c15b87c1103e 0x1ac038824c856f 0xd94027822d0462))))) (q (q (q (q (w 0x145428b8a348db3 0x1ba606587cc8dbb 0x298a379c1b50571 0xa3406b46fd84ae) (w 0x1f0434180df05ae 0x1c2e0638128851b 0x101640f80d90809 0x1c460ab8d490f8d)) (q (w 0xa2e027828b103d 0xa2c06380c104c1 0x1c9603a86248e3b 0x17c428485050e8d) (w 0x313436c45f1824e 0xd405180768e4f 0x4b456287408e5f 0x17fe16b85fe8e63))) (q (q (w 0x17239ccca100b9 0x215c3044215842a 0x291a39dc0ed0a0a 0x1aac39e80c30722) (w 0x1ac0934391802e 0xe9c20b833c8d57 0x1414304473d8f0a 0x24cc26f852a8e9b)) (q (w 0x1a0c34286750d86 0x2ac463a44df85b2 0x1a1433a8933057a 0x1b043fb42bd8d06) (w 0x159233ac85710be 0x14142fa86fb0446 0x150a2b2c0a700ea 0x197a342c1b50abe)))) (q (q (q (w 0xcca27ac60909ea 0x32641578543141e 0xb5430887010e42 0x1b062ef897105a6) (w 0x79e0da81e70a85 0x1b040ce819303e5 0x150e28580610f8a 0xccc00b8039026d)) (q (w 0xac4157881f024e 0x59c3908c9904b6 0x185c16982d50c22 0xac62ef89710172) (w 0x367a37dc41307b9 0x2e430b85ff099a 0x5c12d81c0899b 0x56410081dd006e))) (q (q (w 0x17fc50f8d9f097a 0x3cc30c80b90c2e 0x27c12881a884b7 0x1ce20d4c81f0cba) (w 0x138c26e44bd8442 0x8b412644e387b6 0x1c061b2806b0462 0xc5402d84f102dd)) (q (w 0x1720b7c81f01e6 0x145c2da45118a22 0x16426345b58a32 0x1ce636d8b3701b2) (w 0x167a3a7c4991589 0xd123aac65b0a12 0x1884259475f8196 0x1c7421a811f0d9e)))))) (q (q (q (q (q (w 0x215c2fe86230db2 0x1b4407480ed0f6a 0x8c418744b38bd6 0x200c16c84488bd7) (w 0x17f618988971032 0x1b3e40687291039 0x1c2a2f5c2a10bd5 0x424090470b80e2)) (q (w 0x203440487ef0e16 0x185c40887ab102a 0xa7c2f841098172 0x13e4385857d00ea) (w 0x215c41887f710c6 0x2e430b87c10d06 0x48238ec0f30cb6 0x1a4c30f83ef0c7a))) (q (q (w 0x1c4c24580ed002e 0x14fc01681090e3a 0xfbe05c86171326 0x20fc27186db0241) (w 0x203440488190fde 0x1f0436988110f56 0x187e05c86a90c2e 0x1c2c38084b3024d)) (q (w 0x237c41887f710be 0x185c33a87b510ae 0x50c3f944b38172 0xcec23080c31aa2) (w 0x1d0c20d80cb1b72 0x122c07680170242 0xfbc30f84b30e26 0x2e42ef86c912e2)))) (q (q (q (w 0x4820a1c00b0a7e 0x1b2430b80ed0246 0x98a1f7c1090172 0x10a42d68121083e) (w 0x95c28580f903ce 0x20c43fb885d06ca 0xfbc42d87b510ae 0x177c4b886130212)) (q (w 0x2c0a182131372 0x7ac01940f986ce 0x4266a989991832 0x13a0a1c1ab040d) (w 0x7ae05c86a904be 0x32421c887b0285 0x1884027812703d6 0x4aa0f5c0b90c2e))) (q (q (w 0x85c0a1810307a6 0x1af41988aff10f6 0x16e409542078172 0x1b4c10383db0dba) (w 0x4ae19887c10e0a 0xb6425685b50285 0x1c403582610256 0x1b4c1988aff03d6)) (q (w 0x2e435e87c10e56 0x104c2308b268257 0x14141c280a50e32 0x202406c8b91023e) (w 0x17342ef89710f5a 0x159c21e8cac83d7 0x150c0f382a6840f 0xf4c2dc41e78a16))))) (q (q (q (q (w 0x1ac20a82610b7e 0x1c2c2328aff016a 0xcc40658b370db6 0x205440487ef0cca) (w 0x1f0436988110f56 0x85e05c86bd0c2e 0x1c840a585131931 0xa2c0728195053e)) (q (w 0x32c36d80bd14c6 0x184c05c861704ae 0x186a0a5c5df12e2 0x200438183311816) (w 0x8f4103814b0ffe 0x177c4ee857706c2 0x117c33242078b9a 0x159211ec839005e))) (q (q (w 0x13ac3108be10192 0x4245fd88010e06 0x15dc103814b00ba 0x17340908217047a) (w 0x26e42ef89dd0afe 0x81e07c89930426 0x8f643b84f91125 0xada12fcb9d1119)) (q (w 0x32c0a582d90b6a 0x9820a5c7c10e56 0x2bfc06484390d56 0xcc425682b70356) (w 0x1ffc3fd88070cca 0x1f0436985770296 0x277405c86bd0c2e 0x311425e428b8bbe)))) (q (q (q (w 0x202c5ce805902f6 0x210412b8b37017a 0x48410b828b0fe6 0x177c30b8613040e) (w 0x11ac15442078172 0x1b945b642a98c76 0x141443d8b6306c3 0x184c2ba80a70452)) (q (w 0x1c2c079865b0bbe 0x118a1b3c0b90c2e 0x2c4c2f341e783ce 0x16b42d7841314d2) (w 0x1e9c09543858b52 0x162a095c7ff0fe6 0xc5c0d585870ac2 0x20f4622850b0a46))) (q (q (w 0x52c0f58839106a 0x65400c829f04c2 0x11401a80e502ae 0x32c59b86db017a) (w 0x48419d82170256 0x1c1430b86130c32 0x1f0405c85df01e6 0x4ae10380f908ee)) (q (w 0x5743e18c5d0f9d 0x12b41f641eb82b2 0x201c09d8bf5056e 0x1fcc3fd87ef0f4e) (w 0x2e435487c10da6 0xa7c0ee874c8277 0x15f45ce84490542 0x21ec44b836505b2))))))))) (q (q (q (q (q (q (q (q (w 0x1c2c3e086830f8e 0xade12b80b90c2e 0x39416c81ef00ed 0x20f400c8c45006a) (w 0x2cdc36d87ad1082 0x85c09d828b017a 0x177c30b86130242 0x4ee103812b0172)) (q (w 0x55c0c542178016 0x10243a5418b832a 0x3940c5829a832b 0x201a0c5c25709f6) (w 0xa2e3fc87f70986 0x16b44ec84131a19 0x285415a82b306c6 0x3643ff870303da))) (q (q (w 0xf3c52e89428567 0x16a42198422856b 0xd8c33643658b5a 0xdc0ef81c0879f) (w 0x11241a080c102b2 0x13ac6b041c1802e 0xffc03f803087a7 0x13c607829a8063)) (q (w 0x49a03fc5df0c26 0x1244bb43ed8382 0xfbe02e83d30536 0x24e20984990125) (w 0x188409082970285 0x1b4402487f317f6 0x264c3d387fb01d2 0x1743ff80b90c2e)))) (q (q (q (w 0x1fdc3f583ca8287 0x1d2402c804907fe 0x29c01481270fe6 0x201c30b86c90286) (w 0x1744c981090172 0x50e16886b88053 0x301c12383490a91 0x1dc13085911036)) (q (w 0xc244c7825902f6 0x1eac40884770006 0x177c4ee87c10da6 0x16437c86a303fa) (w 0x205440b804f0d36 0xed419c4247875e 0xed606580c70182 0x2ca211c1ed02d1))) (q (q (w 0xa6c0378259049e 0x10a62ef8613009e 0x93c21183370165 0xa6c40d853304b2) (w 0x1eac40881851052 0x184c40b87ef102a 0x1cb2211c5df13ba 0x19ec01d81dd026e)) (q (w 0x304063811f0cb2 0x49c01e84d6887b 0x244404406b80d6 0x864235c815101a) (w 0xca45a483c48433 0x20a440a867d0a5e 0x136440c43c58df2 0x122e406874b103a))))) (q (q (q (q (w 0xcca259c7290fed 0x25c42d684131872 0x2fc23544bd8bbe 0x15542a840bf8ed6) (w 0xfec1ae84ec88d7 0x140429c83c286bb 0x130e1fd891d091e 0x1720e6c1cd00b9)) (q (w 0x72c02e40838106 0x846108805c8397 0x172107c20f00b9 0x7f459241a18342) (w 0x1366515805c89af 0x1720c6c18d00b9 0xf7c02e44fb955a 0x148e5f2805c87bf))) (q (q (w 0x1722a4c99d00b9 0x17b402e45519852 0x161e54f805c8acb 0x1222a7c54f00b9) (w 0x7f4084404983fa 0x73e0e7805c8213 0x1722dccca700b9 0x1fb402e43ad875a)) (q (w 0x7960f2805c8b7f 0x1722f3cbb300b9 0x9c02e427984f2 0x46608c805c804f) (w 0x17206ac0d500b9 0x267c02e45318a62 0x58e0b1805c8bdb 0x1722c4c58900b9)))) (q (q (q (w 0x9ec02e41d983b2 0x187e660805c84f7 0x172310c82500b9 0x5b402e401d803a) (w 0xb16162805c82db 0x17228dc51b00b9 0x7f4188423b8476 0x206040805c8623)) (q (w 0x172184c30900b9 0x91c02e407b80f6 0xa60fe8028848f 0x172018c03100b9) (w 0x1fc02e45e38bc6 0x7f60fe83ee80ff 0x1b202ec2b500b9 0x624397406d84aa))) (q (q (w 0xc5436d8b3714c6 0x19c41fc88151032 0x317c37e815701e6 0xad61d780f30ce2) (w 0x106c05a801b0c69 0xd14406846501ce 0x36401a8059098e 0x206436d8b370196)) (q (w 0x1b4c3d58811101e 0xebc07983f90f82 0x15840b8401b802a 0xd1439d83130356) (w 0x10e403b85210e86 0x1640ab8019098e 0x2f406c803501ca 0xebc36d8b370196)))))) (q (q (q (q (q (w 0xa8414f801b002a 0x84c3878015056a 0x19c41fc87c10e0a 0x139a072c00b01e6) (w 0x39429f80150256 0x1242072c9570016 0x2cdc3c2818500de 0x196c3d58815101a)) (q (w 0x1242095c0f307f2 0xa6c12a8159019a 0x21a21f7c185118e 0xabc1f74439846e) (w 0x8a45128d490256 0x61407986710cb6 0x317c150829f01ea 0x135c1b18439030a))) (q (q (w 0x12400a89970e86 0x3cc33889930016 0xebc07285df12e2 0x231c01b84a681eb) (w 0x4ae3d588150cf6 0xb541f787bf193d 0x33c137812b04ae 0x1a0c1148a250bd6)) (q (w 0x3cc338865b0f82 0x16a2157c5df12e2 0x20d21f7c5190a26 0xabc28a8873181a) (w 0x177c4ee85cd002a 0x129e06683a68873 0x9145b644d784aa 0x19c421c881916c6)))) (q (q (q (w 0x14fc07a800b01e6 0x27c2e940f581ca 0x5c0ac81df0386 0x2db414a8299006e) (w 0x9160c2867b118e 0x2db4169817d193d 0x20543df825705aa 0x10e6114842d048a)) (q (w 0x139e15c81b1193d 0x14fc21c82a30619 0x196c3e086830b9a 0x25c43a180f30ce2) (w 0x264c02480f50bbe 0x2c07a819b01ca 0x8a4122842c861b 0x293c235889c848b))) (q (q (w 0x1822216c80f1012 0x6c41f7829b094e 0xa7c216825704aa 0x5640d782450542) (w 0x61433d88c7006e 0x91611489930a7e 0xc04150829f09cd 0x1efc43982570872)) (q (w 0x173429f8245102a 0x1b45b642459902 0x10b65b1883d00db 0x9143e3887b1032) (w 0x196c3e087050d06 0x1aa407986190ce2 0x3942ef89710172 0x2c18680f51902))))) (q (q (q (q (w 0x543e582b481cb 0xb9c267876281eb 0x15ac0b582d105ae 0x95c1f782b50546) (w 0x177c4b880f30c32 0x28a400a80f5064e 0x9164c980e50a7e 0x86405a80d90df5)) (q (w 0x3cc1fc80cb0db6 0xad640a88090662 0x91600a824501ca 0x1b6c00c81570e99) (w 0xb54173cb37017a 0x1ba414f856b02d6 0x3cc30c867107f2 0x177c4b8825707de))) (q (q (w 0x914186c6e90542 0x94a122c53f002a 0xd8c2a5856d064e 0x205440483310772) (w 0xe241e884111902 0x29cc4654389825a 0x94e12983270e82 0x91600580e5048a)) (q (w 0x5220ec41d0ed5 0xfbc2e6853f055e 0xa6a157c5df12e2 0x95c1578b630a3e) (w 0x9140798671083a 0x17ac14f812a855f 0x20640bb8229144a 0x196c3e086831022)))) (q (q (q (w 0xe24072412b81e6 0xabc4c980b90d52 0xa6c00b83a68713 0x18240c2867b04aa) (w 0xae40ac81b1193e 0xc04150829f0576 0xfbc64082290872 0x1f1c216401784ae)) (q (w 0x95c1f78411002e 0xabc0968c810712 0x1a0c07285cd0a7e 0x1864338865b0f82) (w 0x9142ef897101e6 0x6c09d40e58016 0x14141f6401b901e 0x78c16980c70c12))) (q (q (w 0xfe44a287c5008a 0x177c4b883ef01e6 0x17ac66c804584ae 0x13e43e78871112e) (w 0x177c341897107de 0x95c072853f0f82 0x1bc126401b8036 0xb543e78a9700d2)) (q (w 0x1a0c2d086870bd6 0x17f407983f90f82 0xfbc4c980e50092 0x4ac12b85df12e2) (w 0x1d5c09d81b18a7e 0x2d7a00dc01b01ca 0x9163e086830d0e 0x320448b80ed01a5))))))) (q (q (q (q (q (q (w 0x126408b40d38c72 0x1e3c2aa81fb0136 0x11240d780d90a9a 0x95c31c82d9173a) (w 0x6c4c980e5149a 0x26e0a884088037 0x1d2c3b582a30629 0x540658c55090e)) (q (w 0x6c4c98a9b101a 0x207440c83530c2e 0x1e943b5411781ca 0xabe174863703f7) (w 0xb9417b84990469 0x105406c80db074e 0x2cdc36d8219006a 0x1c2c15780150196))) (q (q (w 0x1a0c39581171012 0xd4c3e086170d7a 0x204440a881d1032 0x45e00d80e50f56) (w 0x2a5c60f81c1103d 0xfe44b883ef09f2 0x70612b80f30bbe 0x264c072853f1536)) (q (w 0x103c3b042af822e 0x225c393884085d3 0x25c41f784f90f9e 0x45c12b82af0bbe) (w 0x65208bc0e50a7e 0x656096869f027a 0x320460f80cb0cd1 0x4b41f38730855f)))) (q (q (q (w 0x12d411c813085ef 0xc9c27685030976 0x13da098c12d06fa 0x1124325840901da) (w 0x65409882af05b2 0x4b400d80e50336 0x20f208bc1170037 0x6c412287c706ce)) (q (w 0x14fc08b812b01ca 0x33415d83a681cb 0x45e372829b04aa 0x5200dc01b01c9) (w 0x39607983f90e72 0x274424980590125 0x2a049c37f098e 0xbdc465401b8036))) (q (q (w 0x13b41d285028257 0x232a098cc9d064e 0x36404941b18812 0x3cc1fc80150db6) (w 0xebc51483548127 0xa8c05d850c8473 0x282c0758374848b 0x5420d86db08c2)) (q (w 0x2074367871b0696 0x203c049880d0472 0xebc00d853f1022 0x24e4c980f307f2) (w 0x8e429f80e50381 0xd82072c01b1326 0x1c4c0c2806909e2 0x1f3c4468a9710c6))))) (q (q (q (q (w 0x564321829a855f 0x88c112829f0576 0x15f416c8b9d030a 0x12415786731016) (w 0x24c12b83ef01ca 0xfe432d87c10d06 0x25c407986190ce2 0x6c4c982390bbe)) (q (w 0x61466c8b6c8127 0xabe0798671111a 0x166a049c0930015 0x15a41f8837b0a9e) (w 0x152c2c9854885ef 0xc63488030862b 0x34c526435391b6 0x264c11c804901a7))) (q (q (w 0x2c00d809306a6 0x123c36f85788127 0xfec17b84ed08b2 0x1dac13b857886a7) (w 0x106c35b86b50876 0x5424c880d0196 0xfec276812d01ca 0xd4c17b8327139e)) (q (w 0x2c00d80931326 0x313434a876a81cb 0x20540c280f30ce2 0x1b94278829a84ef) (w 0x5640db81ff0b6a 0x19c430c82d906b2 0x202c5ce872b0cb6 0x95c15787c101e6)))) (q (q (q (w 0x264c00d823904ee 0x4b41ae40e581ca 0x2c00d809301ca 0x396103880e8127) (w 0x11e416885bb17ad 0x6bc4b082b91b7a 0x2b642b38999069a 0x1f3c0a58870836f)) (q (w 0x6dc00a84f91082 0x177c30c897107de 0x95c4c9853f01e6 0x255c00d809301ca) (w 0x14fc0e080e48297 0x6c4c9814b005a 0x52c01680d30126 0x34e4c980930036))) (q (q (w 0xd341b18db71705 0x52e56c856711d6 0x19aa069c0d30015 0x1a0c3c082a30caa) (w 0x135c14d41c18f82 0x32c0fe42078dca 0x3cc3388477002a 0x24c072825701f2)) (q (w 0x396069801b1326 0x2ddc036414d829a 0x203c3dc88651066 0x19c40728c81029a) (w 0x24c06980f30c32 0x19fc404406d8016 0x6dc01640d3902a 0x52e0a5802c81cb)))))) (q (q (q (q (q (w 0x2bfc0e382e503f5 0x3cc1fc80cb0e16 0x11dc3d580b90d7a 0xcc40a580bf103a) (w 0x6c40a8809002a 0x1af435489930126 0x13e40e0414b8172 0x52c12b83ef01ca)) (q (w 0x3cc2ef861912e2 0x6c4c980930a7e 0x5640ff820681cb 0x202c5ce857d0576) (w 0xfbc00a82af05b2 0x18644b8814b04ae 0x177c341865b0ce2 0x39408487c101e6))) (q (q (w 0x396005801b1326 0x24c00d84d5017d 0x394640812d00da 0x2fc31b864a817f) (w 0x135401680b90d7a 0x39409680931326 0x4b4279801b00da 0x2c00d806d01ca)) (q (w 0x64c0ab80e28037 0x1f145b682d505a6 0xfbc079867100c2 0x1b612b85df12e2) (w 0x19c430c83590dad 0xa6a049c2d90d12 0x162a05fc0cd0306 0x11b432840e38452)))) (q (q (q (w 0x3962ef89710b52 0x426526813b101d 0x1b6a09dc0cb0611 0x206440780cb048e) (w 0x5400d80f307f2 0x53618e84aa8297 0x95c09dc01b0275 0x52e00a80030296)) (q (w 0x24322804d034d 0x4ec02c80d902f6 0x32c02786db017a 0x540a5810904ae) (w 0x26079867107f2 0x62c1b181b51385 0x3a400c8603049a 0x2cdc36d80bd00b2))) (q (q (w 0x3cc33883f90196 0xfbc00a82131372 0x1362ef897104ae 0x93428586851931) (w 0x3a40c5829f0e32 0x2cdc36d8a630a0a 0x3cc33883f90196 0x95c1f782131372)) (q (w 0x7ac2f585df12e2 0x42611e87c10d06 0x1a6c228871f0b6d 0x1b6c1278b8d086e) (w 0x246420d80e5166e 0x3cc1fc85cd002a 0x177c4b880b90d7a 0x205c37c88150f56))))) (q (q (q (q (w 0x2ce2072c80d0036 0x122c3678a150d16 0x206440780e5103a 0x1f0436986f9102e) (w 0x2400d82131372 0x217407685a281cb 0x95c1f787c3008a 0x1b2a09dc5df12e2)) (q (w 0xac40d4806101da 0x25c412b83ef0a16 0x1a0c2f585cd0bbe 0x31c2f9414b8f82) (w 0x235c1a0816f0182 0x52c42d88b51152 0x95c1f780f307f2 0x17ac09d85df12e2))) (q (q (w 0x5be00d87c10d06 0x53c3da847d0681 0x4ec0b781591aa2 0x25c43e086830bd6) (w 0x6c10989b90bbe 0x150c17f84488277 0x222444784630626 0xfbc10989b90f8e)) (q (w 0x6c2ef897104ae 0x21a40a5886a82df 0x5bc1d7813b0f72 0x39400485cd0036) (w 0x13400881088277 0x17f40f585eb002a 0x6c3e08683047a 0x3e409d80e50012)))) (q (q (q (w 0x3a433440098012 0x32c05e815704c6 0x95c64080f30ce2 0x16a410989b90d0a) (w 0x25c428585ad083e 0x13664082570bbe 0x1b2004c9570011 0x39628580bd8292)) (q (w 0x27743e381e71111 0x95c1f782131372 0x29a2074c5df12e2 0xf7448784130c92) (w 0x1b6c00a40f98972 0x3e406c80f307f2 0x3e6004801b0df2 0x2407c82b50029))) (q (q (w 0x42616f8bbc81f3 0x5ac14f822d15dd 0x285401f810900c2 0x17ac07c881d03da) (w 0x205437c88171032 0x26e43e086831022 0x5207cc01b0426 0x396072813b861a)) (q (w 0xe1207bc0f71111 0x177c4b884b901ca 0x3e412b80090036 0x16cc173801481cb) (w 0x19c41fc81c10d0a 0xfbc10989b901e6 0x95c2ef89710b52 0x5be3e086830bd6)))))))) (q (q (q (q (q (q (w 0x1d34224418b8a16 0x1a142d981990022 0x118c00982d90afa 0x16a40c587c7112e) (w 0x1f0434180bd0a16 0xfbc00482131372 0xc2ef897104ae 0x3e400d80e5047a)) (q (w 0x142c39388388027 0x95c1f7815d01ee 0x8f40b785df12e2 0x57415b883c82bb) (w 0x4c07280f90036 0x39648c80148027 0x12642c288490bdd 0x1a8c01b8bdb0776))) (q (q (w 0x10cc21085af03a6 0x1b2435485ad0b52 0x356c2ef89710172 0x15042ac855b0aaa) (w 0x3e610989b906d6 0x12141dd84310391 0x1844351803717b6 0x156c07c824f15de)) (q (w 0x20246ad836b0a82 0x2e436486a901ea 0x20443d582131372 0x203440b86f9102a) (w 0x1a0c40c85eb0026 0x1d2a07ac01b0f82 0x2024291810903de 0x28541418363007e)))) (q (q (q (w 0x17ac07a881d03da 0x1be440b8819101a 0x1f043418811102a 0x2400d82131372) (w 0x3e609d80f58026 0x3943da814b01d1 0x25c42e680bd01f2 0x95c009801b0bbe)) (q (w 0x121c3c840e981ea 0x39442f84f7051a 0x8f42ef8971017a 0x3a4004801304ae) (w 0x1b6205ec0f50036 0x541ec80cb0aee 0x25c412b83ef13ba 0x6c00980bd0bbe))) (q (q (w 0x6c009844f01ea 0x2464148881a8027 0x203410c88090662 0x2f600d8815102e) (w 0x39600982530011 0x3a600981950011 0x90409e84090eb5 0x5d417440f5825a)) (q (w 0x4f406588cb009a 0x4ac07a8c731902 0x4c07280e90012 0x96441640098036) (w 0x77c34d80b30c7e 0x168414f85711a92 0x20640bb81850a66 0x205437c8829102e))))) (q (q (q (q (w 0x1f0434187ab1022 0x25c44ee80f30cb6 0x4e004801b0bbe 0x2dbc026c01b0ef5) (w 0x243e08683111e 0xbfc5b640e58036 0x95c19f81850e1a 0x3bc683897681d3)) (q (w 0x132c0b381830aaa 0x8a406785eb1a92 0xb54074888912ba 0xcfc38882d105a6) (w 0xfbc07281b906be 0x1c14341801304ae 0x3cc338865b0f82 0x173400485df12e2))) (q (q (w 0x3be13686508027 0x352422a80b30b5a 0x19f429980cd018a 0x205c40c8423030a) (w 0x204440a86f91052 0x25c44ee80f30cb6 0x316004801b0bbe 0x1f043418017111d)) (q (w 0x3cc30c86710cb6 0x2400d85df12e2 0x4c64080c50b9a 0x3a43298606802f) (w 0x320406280170372 0x3cc338865b0026 0xf1c40440138012 0xd8c1db83d100b2)))) (q (q (q (w 0x285420385710652 0x206440e81850cfa 0x1c1440a86f9102e 0x2774079865b0f82) (w 0x6c10989b90bbe 0x97a00bc0130012 0x31612b81b901d2 0xb640c281171901)) (q (w 0x224c44380e50126 0x95c1f780c50f86 0x25c40048013002e 0x177c32d86710c32) (w 0xde2004c01b01e6 0x1d82009c4c105f6 0x4b44de813d0812 0x3360ac8710802f))) (q (q (w 0x3962ab82e30995 0x15ca004c0090015 0xbaa07cc17b0442 0xa540c88117849e) (w 0x15cc2b2817b031e 0x1843e2822103c6 0x1eac03385cd0036 0x3cc33880091022)) (q (w 0x40c3b582a30016 0xd2456e85368277 0x63c40d8c070322 0x8842b9856502f6) (w 0x1843e282e105ba 0x20443d580670afe 0x177c4ee8815102e 0x1f2c004801b0016)))))) (q (q (q (q (q (w 0x45a09dc13b0f16 0x1f1414a81e3044a 0x45e079867100c2 0x52e0d98223118d) (w 0x1f1408b82dd05f1 0x15fc37c82a700c2 0x20443d585cd0012 0x177c4b889dd030a)) (q (w 0x2054079865b0296 0x4ec005801b102e 0x150c022886a8277 0x2db403681570302) (w 0x84c4dc80f30ce2 0x177c4b8825707de 0x55e37982a6808b 0x6c5b680f90f89))) (q (q (w 0x24079867100ce 0x136151804c81f3 0x186428586c102ad 0x84c4dc89dd01e6) (w 0x177c4b8825707de 0x15fc3bc81578542 0x3e415180090b9a 0x3e4151804d0eca)) (q (w 0x17c2026c00b0276 0x1f140c182d30406 0x1f043418b6d00c2 0x3cc33883f90cb6) (w 0x177c4b8825707de 0x1dea07cc13b009a 0x3cc338865b01d2 0xa8c3bc80e98546)))) (q (q (q (w 0x13409d801b01f2 0x3e6526804d8016 0x3e412b84250bb5 0xfd209dc04d1902) (w 0xc0415c815902ae 0x186407c82570276 0x1734004857f01e6 0x94c026801b0fce)) (q (w 0x2bf2026c00b009a 0x182a07cc31b088a 0x4ee07983f900b6 0x4dc27882590bb5) (w 0x182437686670312 0xb7c1718a6d02ce 0x27743e086830616 0x1eec2cd415d8bbe))) (q (q (w 0x6bc3ee85550baa 0x1f141108bf3004e 0x1f0436986830616 0x205440e87cb02df) (w 0x6c0268817101e 0x15f402241758012 0x2232022c7c10d06 0x9a0abc7cf02ae)) (q (w 0x8840d7817797e6 0x1140ab880b173a 0x5d412b857f047a 0x11600d8009009a) (w 0x15f403687cf0a85 0x84c4dc87c10d06 0x177c4b8825707de 0x1f1416f82f880db))))) (q (q (q (w 0x27743e086830616 0xa8465a41758bbe 0x52c0ba829f0303 0x1be440a881d030a) (w 0x15fc3d58811102e 0x2774079865b0012 0x62600d804d0bbe 0x224c44380e90125)) (q (w 0x114074c189018a 0x134079865b0ce2 0x572022c9570036 0x5443a586e10276) (w 0x15fc185863709e6 0x1eac3e086830012 0x207400d88171022 0x1be402287cb009a))) (q (q (w 0x13d20a8c8150036 0x202c15d815903ba 0xa840ab82d9173a 0xfe42bf806d053e) (w 0x8f400480f30c32 0x25c40a8825707de 0x1b600d804d0bbe 0x4b400484d50179)) (q (w 0x25c4036812b1902 0x22da05ec0450bbe 0x1d04295840909aa 0x18640228009002e) (w 0x1b4096804d01e6 0x36c0bd04ae 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(3,139104395919567),(4,16107651127),(5,114),(6,98967590600851),(7,1053941280395296874),(9,9335133493865161023688),(10,86),(11,138553565610017),(13,15772106807),(14,1085497817961938990),(16,43985767284783),(17,131956496031856),(18,1053970420540760265),(19,96768433127470),(20,4888642602517810500999303041245216),(21,70730204160208885702017159),(22,9335137998015014060238),(23,139104395919438),(24,132505043869742),(25,1139543212648005808),(32,1085496717980836020),(33,1269792),(34,123157785501751),(35,119860794843279),(36,8670987648569691291695),(37,8154375214670621786268),(38,16980066359),(39,2147663886),(40,7708211984171665776226566818062434),(42,1139543211977146528),(43,1080984319642722416),(46,932356184949768238),(47,1013423729370464327),(48,4026990624),(50,19109680920556404512522981911174578202),(51,139104395567159),(53,100955857984391787460165643),(54,102262299353134),(57,122414291183444772698456086),(59,193132550029904561722414415878),(60,11437499269896189689875),(61,1085458779393286190),(62,8670956116774760177821),(63,6493501639416145510422),(64,72543851207126847845171246),(65,113809051148334),(66,29319845736440270149992480),(67,113259563843727),(68,1013428677307007133),(69,11878760480),(70,15100780598),(71,157240564908046),(72,103367400792108542871592982),(73,130870832177248432049020975),(74,14315231909132372639788),(77,15100780689),(82,8265069134929467801622),(83,43433863675930),(84,1139545412074217688),(85,16443138203),(86,120960977551507),(88,14563565622),(89,264949393471234821048244518918),(90,47834259308566),(92,428),(95,11437373169107428827143),(98,767614107553993660874740916271),(102,166042362306595),(103,62126165450784),(104,13577312604388663763017),(105,886427334670672626246354395183),(106,9335137998013403193390),(107,175925820325917),(113,1657386792527921199),(114,61147023387113378019959293590521643042),(116,71950753566627658327669347715020873760),(119,517967838720729139),(120,76166569868799832532639823),(121,432),(122,128657960812577),(123,1080992561147805795),(124,9335151512112833700045),(130,981886976972292110),(131,37782621648639761320222746),(132,309515235217599445516754944010),(133,623989789920938291659305222299),(137,1787947744971800582),(138,9298167869499830091808),(139,168799163673609464380221772162253975715868),(140,76171219020335034714685486),(141,96768433111086),(142,68009751716821545016410145),(144,1523798),(145,7018421895296153359879686324486170),(146,157232310468630),(147,157232310468622),(148,157232310435854),(149,15101190177),(151,1288077326143430681),(152,123709756661920),(154,15033663521),(155,1823976541990764550),(156,14630469665),(157,481939038346027019),(159,53332488609809),(161,103907808591898),(162,563012083009683516),(163,1062978719843835950),(164,6845571127),(165,11142315362309238022189),(166,9335133493865161072844),(167,199018785882147),(174,1393953123408228854834802493006576240403152906),(175,71031992803171236278485007),(176,94018043199622),(177,1085466478256726062),(178,124806650757288),(179,14905419600110310195234),(180,20605366676720917908702815054700265506),(181,4026925088),(182,132503701921838),(183,343044673596072358786630436827749192941600),(184,1657386792527863825),(186,170159794741746027358635914324319280578592),(187,9298244509314483306542),(188,194620672491619),(191,255045873156951779398740230154),(192,487302960712060675306537977972070140919842),(198,765704855117422638),(203,8634071641874446803144),(205,16107044897),(208,93469830922286),(209,1085497266461343889),(212,2332742053813708535521707353702426),(213,15052993577442018517068),(214,1139543212648169641),(216,123705796730913),(222,871585958248666644077842006032),(223,10994520702001000833034),(225,10994736881380184383498),(226,102815948431406),(229,102815813951534),(230,129205167022126),(231,1058470171943985198),(232,2213875024315052933134),(234,563003285104230429),(235,517967839459205205),(236,9298240006267967332398),(240,60149737269758787654810196241998233606),(242,1058448728715903022),(246,4612203994514123972650),(247,62126433763345),(248,130304208887976),(249,517972787999858726),(250,32438814507037),(251,1139540460647653546),(263,97318256042030),(264,97318255845422),(265,416),(266,792727002435403815),(267,1008919578711695392),(269,11879292957),(270,11806425170010790289440),(271,1053965465087115302),(275,15975330753636013965329),(279,4612167936025257263121),(282,7870515857365382719099762496520224),(283,65890700379554737363206176),(284,1139543212648317135),(285,1085495067505139758),(289,14161445043),(290,15975627995610272235545),(297,16980385825),(298,11437373171306787553299),(301,4243228550952579760157),(302,11289668611578937106450),(304,1841990940500246534),(306,139102986330258),(309,1441182670641324064),(312,103371201285271682865094678),(313,247613398103517339262421909510),(314,12618554794363924963398),(316,9335137998015013806126),(317,76170997447703980284264494),(319,1058448727105191982),(322,71031291376486988984467488),(324,8560302681626110263457),(325,5111721883148521109177712148480022),(327,247724370401951767),(329,14315123814493904920648),(331,123623216985037856403734538),(339,4126125166682962754164105734556009662746296354),(340,555357440132532991673537230454041986007074),(341,14228750536),(344,20605366676720011140506098388642840608),(345,4237645265776174821187930388118280944023420955),(349,1414163272303001611),(350,794823701362885652542287994922),(351,48384350666774),(352,8633913987295756763182),(354,1085481872895647790),(365,14020088508102268911645),(377,139103322218696),(379,1085496716705767470),(387,1139542662825083061),(391,175925618933792),(392,1080925486978555926),(394,596758131666325339417240199214),(395,29922832695026112912244742),(396,30226429398166602210934808),(399,1824012830304206920),(401,132506252378321),(402,139102919499964),(403,15101272268),(405,424),(407,9298244509316899528908),(409,58830449360938),(412,12027664488512367419398),(413,594278926303457476843066286112),(414,1747451636638908488),(418,67707889196797712646012950),(422,1139540462795325640),(423,139104060137653),(424,986402131404865678),(426,1139543212648136782),(429,15906595021),(434,916177787546131378791088799762),(438,752164366870962246),(441,12175256455500821782538),(443,32156849903345165088026223914710504380701331439648),(444,9335133493865228107976),(448,34156139364758386114945066),(451,15839617194),(455,1013428677374443677),(456,470969905621178990970224987485253708996623),(458,193140106259071069617402273802),(459,1630361895557537869),(460,986403230916870298),(461,37634949607943912820396177889016576816700924706822),(462,1085491220020134100),(463,1837523629186318408),(465,111611974221965),(467,1751918947952836614),(468,132505983983792),(469,267919560966108526460150633892024640165601439488999456),(470,810742502202130478),(472,132505379938511),(474,23576710133417695477161994),(476,1504246261309063238),(478,936862531476611143),(479,1504245711217672206),(481,9298244509318241820880),(482,487326225001291237819767447644620601090095),(484,53332287348790),(487,914293953456300074),(489,93699351326417599825444886),(490,4612194984015663063088),(495,810744701494034478),(501,98967590625448),(503,203417369485362),(505,954876934013198478),(506,15033221153),(507,1053965465825337440),(508,3547423),(512,2213875024315052933142),(513,128107064975562),(514,8080110801832988901398),(515,13577366650333239574575),(517,123709890977992),(522,465525387689586840804952077866808587239439),(524,47832447057946),(532,19109822904840388723010964683852349462),(535,132506252443808),(542,262474420308425731350481559575),(543,8634062628074497917066),(544,1103511116020621519),(545,9039958558289265844311),(547,132505379938449),(552,1824007879146037254),(553,842268248410013742),(555,1540344328164663378),(556,132505111175214),(557,1058470170803527726),(558,1540278906820018198),(563,85768417255452),(564,1841990941238583302),(567,96723363809133163582980128),(568,7600851284271393980462),(569,1171488),(570,8043622688235273388188),(572,98967926169768),(575,1558296054712647754),(576,1080987069696835665),(577,1558296054712582170),(584,411077715827796721407849408258558233034758),(586,1085484072322039984),(590,1823983689890152463),(592,138550947807286),(598,12987070831176561827872),(599,1013430325232271517),(601,8043343419422468915232),(603,129207717535951),(606,66194370739048437453832234),(608,139102919450829),(609,9298244509317772042447),(611,1058466322848104590),(614,2150183023828508648882609380917277),(616,1013430876934668495),(617,307042983687456028022492430370),(618,132506252435616),(620,102814673100846),(621,3579060206902842753046),(622,12987016787981905813536),(623,97020909228059708294389819),(624,309519770017737200168606105614),(625,3925385819705789055910756245440643864077795355),(626,1558304301049856011),(628,114856807863553935649718301),(629,43433863675926),(631,1612416773058781222),(632,1751930493898776586),(633,132506251952285),(637,71032730812578761746235438),(639,1013429227063165089),(642,1751932692922064902),(644,166029410197518),(647,1288079526508888075),(648,1085497266796634158),(653,1058448726299820078),(654,113252852097039),(655,16107044887),(657,1013423729169014830),(664,8080525187430506258478),(666,139100771688618),(670,1080994218401956027),(680,62871780364720491245666350),(689,13429734148749316948012),(698,43433930907680),(699,196818420490275),(701,1135037413930541228),(702,1441220604195176480),(704,12618090910408166268950),(707,8080516174183534911534),(708,113812003971118),(709,1657386792527921200),(710,1013429766549930006),(712,222846737750257574251306500102),(715,222853085496281288740656267279),(719,130869909538296972991266830),(725,263428181326936634102202956220395304184451595774312454),(732,128104917188654),(735,1058449279075696686),(739,450385803542265873),(740,143617366974359995321851920390),(743,175925887369248),(744,508960090113040416),(747,1053957225595887754),(748,10552186184589137010720),(750,463918595677175822),(751,420),(752,10551902445167423258650),(753,8855369480777396781102),(755,1139539913509019694),(756,7870515857367744014935588197384224),(757,1441214006856851488),(758,1058448728581586990),(762,265738769448304654),(763,563013732344275036),(764,1053921485226065969),(765,1134992874514546720),(767,3959767069),(768,247603725516224686323537100806),(769,113813010628742),(770,106394327572128235501568032),(772,14315123789751604543522),(774,15099936796),(775,111832242766699426004688923),(776,15089887040847405711394),(777,3449143),(778,9298212975317508284491),(779,3514655),(780,3547451),(781,517972787932479526),(782,123151745024026),(783,932341891030114350),(784,139100771688494),(785,53332488618016),(786,4169414546461900931086),(787,355814610286411801),(788,1080977167783157775),(789,68727262249052),(790,30239791251481),(791,3383583),(796,138553498501153),(800,3187043),(802,120410080493714),(803,3186987),(809,6845816855),(811,103366643884202),(812,463901001343385614),(813,3547439),(814,32989308665882),(815,2271877479334687806636249575604240),(816,3186995),(819,108816532138533191453835302),(822,517972787932512298),(823,1085481321059459118),(824,3547447),(827,26391433527334),(828,3579082731498989117472),(829,463901001410535438),(830,13208332681418425950255),(832,98967590600806),(834,13356005718149585920045),(835,563012079788089376),(836,3547457),(837,113809185431598),(838,1360118426701742121),(839,3318099),(840,132503030603822),(841,436899196801646618),(843,50029926727699),(845,517972787932028935),(846,12212194965348715659298),(848,3383631),(849,58830448975883),(850,481935743771099215),(851,3481935),(852,3514703),(854,86446866914381592246206496),(855,1625818158386462726),(856,1080944184179867760),(857,9335043406478376927403),(861,927820693914255386),(862,3514711),(863,103367400792108542871593015),(865,3383643),(866,14020966716625668972576),(867,1139534414675681425),(868,3514715),(869,119852807692343),(870,202317723639856),(872,119859250118683),(874,3514721),(877,1288077325875019802),(880,1441182120080048145),(881,3481959),(882,7870322672225898957079418149060642),(887,1558296054712647739),(888,1612345298024603689),(890,3481963),(891,265743167159246874),(892,1053944575104409658),(897,128650578780214),(899,1134986279256711183),(900,563012083009585200),(901,1288072927828508679),(903,3416435),(905,50031738748950),(906,9298240005718076661856),(907,1837530227665338408),(909,563003285842886688),(913,120960977633482),(914,4169414564054959407136),(916,563003285842821152),(921,12986944727088460570656),(922,8634062630277010899082),(923,1612416773058781282),(926,156546505979483799592708013790430352195590),(927,896344759624742161511382515786),(928,1179681),(929,24832065637),(931,14315123789751940145186),(935,1013423726350442589),(938,15975330754186642194446),(943,67707889196797712646201376),(959,4612194978517769216032),(962,50032745381907),(963,2213875027614258954266),(969,1630431714076123171),(978,32989040082969),(980,80273610948662),(987,1139531115805499549),(992,413),(994,3758489632),(1000,1135006073687965820),(1004,14905419600110645796898),(1005,1085491219214500000),(1006,517973337956999210),(1007,102816485294234),(1009,98967590600758),(1010,1139531114798727325),(1011,128657893703713),(1026,8634004031248475471914),(1029,68723436552224),(1039,2147696662),(1041,4612194978516896579613),(1059,262170),(1060,12683968544),(1104,113813011112078),(1106,2629919),(1107,68722698223645),(1109,1058459725644046478),(1123,11142297321521979711530),(1124,1441214006924009504),(1125,1277985),(1133,15033565217),(1134,1013423728900579470),(1143,1139513522008596634),(1159,1139531116141191322),(1160,3481903),(1164,111829881547431942942285874),(1168,3449175),(1177,3416445),(1181,3416411),(1186,6510051384),(1189,104581381537576552160452686),(1194,120410483581133),(1195,1835041),(1200,1139543212648112304),(1203,1008926173768187931),(1208,3449203),(1209,8634058125027579117706),(1213,1135037413930401964),(1214,102816753819802),(1225,227),(1226,129207784136843),(1228,1139543212648317098),(1233,123151745228855),(1237,1914056233065988110),(1238,990912328639144083),(1244,3416427),(1247,1085481323139809415),(1254,79167991635984),(1255,1085491220020134095),(1260,14020088508102268911676),(1262,3449191),(1276,1585329197751664657),(1279,79168461463567),(1285,563003285842837578),(1288,1441220603993653277),(1290,13356005721448725102666),(1292,12765709907790410670109),(1294,134702725243050),(1298,62126433886240),(1316,139102919286941),(1327,891425031278863905493223014470),(1334,15089999657227509891106),(1336,53330005327897),(1339,442401),(1348,120411087610010),(1356,1139544860908806301),(1357,9298240006267967594703),(1358,9298240006267967471818),(1375,1288114711418036256),(1377,1441220604195110944),(1379,3506273),(1387,1378133375638200343),(1388,1085496717980950733),(1389,1630361895557636173),(1392,139102986395829),(1394,102815746965650),(1397,103366643843242),(1399,247605539200129040543652315146),(1401,8634067138824843673804),(1407,1540294300318351379),(1410,120960977633355),(1412,103366643761299),(1427,112443752373284640605765714),(1435,1288077325875019790),(1441,16443138194),(1444,9298244509318241714379),(1457,131948911910951),(1458,1058470171944542378),(1463,11806425144171730042905),(1467,123151745146919),(1471,14564253830),(1473,132506990543049),(1474,129207784546474),(1475,1085491219280551951),(1477,856757874586225719177231654945),(1479,1135030261869445181),(1491,9298244509318241452204),(1493,102816753819818),(1496,1139539913509134509),(1498,1080977166776803345),(1502,247606446115881703097323814922),(1507,9335151511563211866284),(1516,1013428677374083216),(1521,1058466322915647630),(1528,8634058125027780444298),(1529,1135039612953428137),(1530,1080977166776803382),(1533,113253321924623),(1534,23),(1545,1135020364117237831),(1546,70730204160226477888061574),(1552,103371422700243763445039126),(1559,539769060099315557196938428422),(1562,990912328102273181),(1565,1085495068646301872),(1566,1058466322915647688),(1567,1139513522210095258),(1572,8265123242997524987979),(1574,450583),(1575,1053944571010342955),(1579,6845554711),(1581,1085495067438088337),(1583,1396163716999208998),(1593,835617),(1597,747805852612901954708832616486),(1600,704545),(1612,112443752373284640605503538),(1614,123709756661965),(1623,123323641973908741550309414),(1633,1049437680767467574),(1635,936862535503691847),(1642,132505044066449),(1645,1085496717980688557),(1652,1135039057962598461),(1659,14630469655),(1662,119857237680263),(1666,9298240005716868702286),(1668,1080962878159519856),(1676,108203104088588605979025455),(1682,9298239962829606887517),(1683,138546787393625),(1692,128657893703769),(1700,1360149213027319846),(1704,203417369329699),(1706,9335137990317962666160),(1709,109412029908202684592807978),(1710,1085481322938507406),(1711,1085481319381712967),(1716,13825064993),(1719,96768164479022),(1756,12765664862997775466522),(1758,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cc338865b01d1 0x2f6036801b009a 0x1be406983fb0789 0x177c4ee8009008a) (w 0x3204036801b009a 0x9541d34009817a 0xb640c286e50576 0x1f0c44988870126)) (q (w 0x95c1f780bf018a 0x1b405e8c810012 0x196c338861912e2 0x6c02680f30bbe) (w 0x255419740098016 0x1a443ed401b8762 0x127c3bf4045881a 0x200c3fc88070fee))) (q (q (w 0x50a026c0090fde 0xfcc263832501b2 0x6bc0b887490d16 0xdfc2a585530aaa) (w 0x52036c8031536 0x1fdc40f81270722 0x1b24382806d0da2 0x1fe456387c10c2e)) (q (w 0xebc00487ef0f4e 0x5aa036c53f1326 0x150429985830562 0x22840bd836303e6) (w 0x24e10989b90582 0x141456d81d70679 0x13c09386050192 0xd0c04980590d16)))) (q (q (q (w 0x1fd4260814d0556 0x200c3fd87a70fde 0x1b5430b80091002 0x173410989b90172) (w 0x243ff87030006 0x984390409380da 0x30c24d84e5164e 0x177c4b886790836)) (q (w 0x1fdc34d87f50e26 0x1fbc2e68093020a 0x1c0c40087f90f4e 0x1b43ff80b90d92) (w 0x1bc40d440938012 0x128416c82b3017b 0x1e9c0498807009a 0x1c0c40088030ff6))) (q (q (w 0x1fbc3ff87c10e56 0x177c4b889dd0012 0x2c03682131372 0x1b6190814c809b) (w 0x5aa026c9570099 0x243f782d704b6 0x8c413484cc8127 0x5ac32e806103ba)) (q (w 0x2fe06f82d70bfe 0x24e29f80930015 0x24026808d0f12 0x149a062c04d0256) (w 0xd8c19485410b06 0x1d24291868b11ba 0x7d44ee89b90466 0x1ffc28585df0426))))) (q (q (q (q (w 0x2004005808d0f12 0x13406287ef1006 0x30544b940c58012 0x13409580c481a7) (w 0x2f8c18a8602809b 0x8d2062c99306fe 0x137c1d386c30e56 0x30c064805b0dde)) (q (w 0xa2c270841b093e 0x1e9c09080c50fee 0xb6401887490ff6 0xebc17b8355100e) (w 0x243fc87ef009a 0x30f42c785ca80b7 0x15f418e8441053a 0x8442aa82bd092a))) (q (q (w 0xdfc5b2854b035e 0x16c02c84e10fee 0xbdc1aa880705b2 0x1fe43f7804d075e) (w 0x2c00480b11326 0x2341938bd880b7 0xbdc018805b07f6 0x1a7202dc009009a)) (q (w 0xae42ae837304a2 0x31634287dd0a8e 0x2fcc06281af004d 0x8bc0cc822101da) (w 0x18644dc8ac305b2 0x4ec34188070942 0x1f0401780f30426 0x1e9c3f780b10e06)))) (q (q (q (w 0x243ff88010ff6 0xebc01887490016 0x9e02d8009009a 0x9e013812b12ad) (w 0x482026c3d10779 0x1fdc36881250722 0x17d4024893b0c2e 0xebc4c982130172)) (q (w 0x8a453b87a70fde 0x14fc01380091006 0x196c34640498016 0x3cc51280cf0562) (w 0x29dc3fd87a70e06 0x200c3f7800b1002 0x1a1c0048027189e 0x200c53b87ef0092))) (q (q (w 0x2892024c0270012 0x16e046878905ae 0x1fbc01380290015 0x68a014c00914ee) (w 0x201c3a4880b0442 0x1f7401785550b8e 0x1fec3d383af0162 0x1fbc00587ff14ee)) (q (w 0xa44008027189e 0x29dc04940298012 0xa43fc808d0f12 0xa9430040938012) (w 0x8940378069016e 0x74420086f70446 0x1da40498c4f0f0e 0x2343c482d701be)))))) (q (q (q (q (q (w 0x29dc02480290ff2 0x243f787a70ff6 0x1c7c64c4027804e 0x1bc034849d0b92) (w 0x12613780e48053 0x200a049cb490795 0x16e00487ef00b6 0x9c00482170ff1)) (q (w 0x2de2598806804f 0xb5c371850b0179 0x1a0c05f80df01ae 0x1ffc3e087890656) (w 0x1fbc3d387fb011a 0x2440180270012 0x16e013805b0016 0x16c09681b112ae))) (q (q (w 0x2f43a0805a817b 0x116022874080b7 0x2343c4812f0ed1 0x3cc1fc80090fde) (w 0x255a004c121004e 0x2409688cb09e6 0x2443bc400980b6 0x9c2013c76f0ee6)) (q (w 0x186a02dc0b90d7a 0x2f644688931826 0x99205fc2ad0011 0x264c22d40c58912) (w 0x1fca06bc00906fe 0x2b9206fc0090d5a 0x26b2062c009018a 0x31458480af0bca)))) (q (q (q (w 0x6341d640c58012 0xefc240805902be 0x39600481cd0772 0x39419886530249) (w 0x1a0c31786a101be 0x36407e82210b9e 0xb3c16882ef0a62 0x4d400a80c5058e)) (q (w 0x154c2f387e506c6 0x264c0a381d9039e 0x37e00480d7039a 0x39643487150fb9) (w 0x2cdc06c805906a1 0x7b41b188070db6 0x1e62074c0150cda 0x3b60f688391046))) (q (q (w 0x207c59384f10e31 0x124c24680d90826 0x126421a833306c6 0x174426e806b0a16) (w 0x201c3e78841111a 0x3cc1fc87c10da6 0x177c4b8832b0d4e 0x1cd2076c0ed020b)) (q (w 0x1f7c16784d90486 0x34e420241218012 0x4be00a88010196 0x2cdc3024143826a) (w 0x228424c80590d16 0xa7c62f414d8926 0x6ac23486110032 0x156c36d8b37080a))))) (q (q (q (q (w 0x21cc3cc86530ab2 0x19b42a2814f0ffe 0x1bd4079867107f2 0x23a00cc0150656) (w 0xd8c450814d00b2 0xfe43e086d30032 0x23e09a801501e6 0x3640a7c36306a1)) (q (w 0x222436d85e30cda 0x50c047880300ae 0x540d780f307f2 0x64452481350026) (w 0x130429e834f07d6 0x23e00481c501be 0x19b406c83630299 0x1fe4434886b0db6))) (q (q (w 0x29240098135011e 0xfe43e086d3002a 0x240d780df01e6 0x1640a785448027) (w 0x1ffc4468b370aae 0x1bd407983f901d2 0x1912047c0150656 0x2402b8889079e)) (q (w 0x6bc07d808f0287 0x194c40f414d8012 0x5404780e901b2 0x3a60d780f307f2) (w 0x4411a80db074d 0x349467481070d46 0x225c07b86b10f3a 0x3a402b87c710f6)))) (q (q (q (w 0x72c3e0872b0d06 0x37c0978009029a 0x39443540578026 0xfd40f6863881b7) (w 0x36c02b819b0fce 0x4e0d780df0026 0x2202bc2ef0011 0x73400440e585da)) (q (w 0x3fe07f800881d3 0x2207ec0fd0011 0xb1c00440fb81f6 0x53e1658008825f) (w 0x220a8c2cd0011 0xbd400441578592 0x5c6167800882bf 0x9720c4c0bf0385))) (q (q (w 0x2fc0df418b817e 0x63e0e28008831b 0x220c9c1cb0011 0xb0c004419585e2) (w 0x69e4be80088333 0x220d4ca1d0011 0x26b400441b195c2 0x6de5848008836b)) (q (w 0x220dcc4d90011 0x2fc56b41bf89f6 0x70e22980088383 0x220e2c34f0011) (w 0x2eac00441c78fca 0x72e05f8aee8393 0x31ea0e6c0bf1779 0x30fc00441cf817e))))))) (q (q (q (q (q (q (w 0x74e2c3800883a3 0x16420ebc0bf185d 0x2fc2cb41e3817e 0x12e025800883cf) (w 0x220f5cc350011 0x195c00441f588ea 0x7f6575800883f7 0x22103c5bf0011)) (q (w 0x7dc00441e583ca 0x1f603e800883ef 0x220a3c1470011 0x464004421784f2) (w 0x35606a80088233 0x2210cc53d0011 0x17b4004422d9762 0x8c65728008845f))) (q (q (w 0x22119ccdb0011 0x12bc004423d8a6a 0x90e54c80088483 0x1722123c5890011) (w 0x764004424d817e 0x94613d800883b3 0x2212ac6210011 0x1f7c004405180a2)) (q (w 0x5b60b6800884af 0x2212dc51b0011 0x9fc004425d8f6e 0x98e356800884bf) (w 0x220f0c0bf03c1 0xa14004426591de 0x9c605f84148013 0x42213bc0bf0879)))) (q (q (q (w 0x2fc08b4109817e 0xa605f8028822f 0x20ec44383771099 0x11dc435888f0f86) (w 0xcac35387c10da6 0x4c06f80b90d7a 0x97426286b2817f 0xa7c3e2427982be)) (q (w 0x1fcc3d6858502ce 0x118426e8623063e 0x1c8c19d849908ca 0x7141f58191002a) (w 0x145c2ac855b06c6 0x142c3ee83330aaa 0x9ee0d787c10da6 0x137424c8b050031))) (q (q (w 0x9ec3ff88390bd6 0x6bc3e086d30d06 0x37c03680bf031e 0x50a00cc01304f2) (w 0xfe44018015157e 0x1cd20a1c1af01e6 0xcc406c845d0826 0x20cc00a86db0196)) (q (w 0x50c00c87f910d2 0x2e435e80f307f2 0x2fc009819301be 0xd8c24c81ea8033) (w 0x155c402854509ba 0x1f0436980ed020a 0x1782076c32b0dea 0x126412c862303c6))))) (q (q (q (q (w 0x40c07d81eb097a 0x3cc1fc870b08ee 0x40e199836f06c6 0x1b1409f82a10cbd) (w 0x1e74692846f1422 0x3dc3ee855f0206 0x21ec41e8889112e 0x1a0c07688030f8e)) (q (w 0x6406d87c10e56 0x4c0d780df017e 0xd8c12e86388027 0x4d41fa866d03da) (w 0x6bc009819b0fce 0x6841d6401381be 0x200c0f787488033 0x1643458b37017f))) (q (q (w 0x7140fe82d10032 0xfe400a84c10432 0x1fca076c23d01e6 0x194c23284610756) (w 0x1f04369833b0db6 0x1b8c35380f307f2 0x207c05c86bd0656 0x28438185ac8207)) (q (w 0x5204fc0c1013e 0x48406c84770206 0x147c0e3813501da 0x48406c881f0c3a) (w 0x2860e3813501da 0x53c0ca84730031 0x62076c0fb04ae 0x164081c2570386)))) (q (q (q (w 0x41636d8b3701b2 0x20043c484b109d1 0x5408287f9100e 0xfe43e0872b01da) (w 0x37c00980a101e6 0x3ec285805081db 0x1f9c09a83f50c72 0x4c05080ed0336)) (q (w 0x1f04195872b0dea 0x852009c00b01be 0x32c59b829b00b2 0x1e22028c67107f2) (w 0x1e9c3fd8807020e 0x26fc4aa82aa8143 0x12f206fc0830762 0x25a076c86b07ee))) (q (q (w 0x25e17e810f021a 0x25c22384bf04a1 0x340da811b034a 0x95c04380af02c6) (w 0x21e12f82070462 0x8ea04bc6890b9d 0x6424b85b90782 0x5c40578163001a)) (q (w 0x5b4118812104ae 0x3a404381e4820b 0x173c4528262820f 0x6a40e485cb0162) (w 0x3a400a82d105fa 0x117c5fe80a4821b 0x7ec0978b430b96 0x3f40e98221021a)))))) (q (q (q (q (q (w 0x85c00e810701f6 0x3a406b838712ae 0x2c4c9801502da 0x2dfc1e640a58026) (w 0x125406f83b10422 0x41e48780071512 0x394086c5fb043d 0x55408885fa81cb)) (q (w 0x55c125827d01da 0xf046b7817b01ca 0xfac1e883990a5e 0x5b45f9859b0b32) (w 0x2c08281af0062 0x349c453846681cb 0x2ff40aa8111057e 0x55c125827d01da))) (q (q (w 0x16541e683291092 0x11e40d385bd0b96 0x3941108dbd0422 0xc84544897b00a6) (w 0x6bc083801b063a 0x29400a816d020a 0x4c01880030016 0x14bc0bd810c8037)) (q (w 0x166c2cc861f07a2 0xfe436d80a080a7 0x3cc04b8b8f01e6 0x25ec0298221012f) (w 0x58406f8321064a 0x29400a816d0332 0x3ec06c80030026 0x2c2001c01b01fa)))) (q (q (q (w 0x88404b80070832 0x36407d800303a6 0x4c00580150036 0xe009803111b6) (w 0x166405683a115e5 0x346de853b1aaa 0xaaa003c15703a2 0x11c429c851106b6)) (q (w 0x1c0028bf30232 0x10fc39a80af084e 0x22c003c16d0372 0x10fc057815705a2) (w 0xc00981b90e6a 0xdb403d400d814a 0x20043f987a90662 0x1aec40f86db0ca6))) (q (q (w 0x3fc07e80f307f2 0x2c00a800d01b2 0x3605280030026 0x236c07d8691000d) (w 0x294001800d026a 0xac30f40038026 0x7b4403400d8106 0x2fd405b40138ffe)) (q (w 0x1fdc6ad87f28037 0x356c41e402b8ffe 0x6fa029c88910be 0x77c2e7407b932a) (w 0x13c06580be8107 0x97c16880590d16 0x33da04bc0e9029e 0x2e440f86c91b72))))) (q (q (q (q (w 0x25c06c80a1802a 0x264c074855306c6 0xe6c42f4097802a 0x88405a841b0f6a) (w 0x25cc008800d0652 0x16401a846501a6 0x1f040658b37068a 0x25c43a180f307f2)) (q (w 0x9943c4400d8bbe 0x1fdc48c80e10496 0x54123800d1002 0x932052c5df12e2) (w 0x1c0c20d891901de 0x30c06487a71002 0x1b6c093803919ee 0x5405280a1024a))) (q (q (w 0x177c4b880f307f2 0x25c00a83af046e 0x1a4c0d589f8812f 0x1e9c401807704c2) (w 0xe467b80c30192 0x28409286db024e 0x1b4c07983f9002a 0x177c4b887430f82)) (q (w 0x2c04b80d900ef 0x6e40df4097875e 0xcca03dc99300f6 0x1e3428582650c1e) (w 0x6bc2ef89711076 0x1e340af814f1072 0x217c1d5885a8143 0x1afc40140a59062)))) (q (q (q (w 0x354405084e31112 0x1184052841b01c2 0x1d0c19d812308ca 0x1b243718971002a) (w 0xfe436986a90d7a 0x1f0405c832b0bbe 0x2c04b807b01e6 0x48c00a40a58006)) (q (w 0x1b2407983f901b2 0x2c04b807b0172 0x75a04bc003014a 0x27406383e903aa) (w 0x1a2c093804f0ea2 0xfc1b1805d00b2 0x142c0f68a15035e 0x217c42d885d10c6))) (q (q (w 0x1bd407983f90fee 0xfe4c981d90656 0x13c41da86e714bd 0xda4330833c814b) (w 0x1194230826d0316 0x45448c8a150b4e 0x200c4008703100e 0x8dc20d800d01ce)) (q (w 0xfc00a874300ee 0xcac37a8247075e 0x264c0ec85df12e2 0x3600580970006) (w 0x1c2c01fc78503c1 0x210430a850b00d6 0x225c431888d1126 0x3cc1fc899303b2)))))))) (q (q (q (q (q (q (q (w 0xcac37a80b90d52 0xcf4323818c80ef 0xf5425480d103ba 0x137403581ed0aae) (w 0x217c42d885d095a 0x3cc1fc883110ae 0x1aa43e087050da6 0x3414402406b8172)) (q (w 0xf6c029888e815b 0xecc1ca4053815a 0x39c075847f08ba 0x48c20d80cb166e) (w 0x2ed40298159002a 0x1dc0358729093e 0xfe435e86c90dea 0x3cc05c832b0036))) (q (q (w 0x34005899303b2 0x364ab8003012e 0x5407983f904c5 0x99200dc00d0ff2) (w 0x246406c89670496 0x1fe400580150db6 0x11ec093405390aa 0x174084805913b2)) (q (w 0x1cfc0d7836306e2 0x21ac432886d01b6 0x21a4029800b10e2 0x1cac1fc886b10aa) (w 0x25c419586f50f82 0x1a2443685eb0bbe 0x1fe4001801b01e6 0xfdc005405d801a)))) (q (q (q (w 0x143c385878503c2 0x1bd402e88331892 0x21ac079832b07f2 0x3442a87f90036) (w 0x6b2006c9570006 0x7dc0b28019008e 0x3a44cc856701aa 0x2636580088033)) (q (w 0xa4c4468337074d 0x39c0758465093e 0x16046a8845d08fe 0x1d0c004841b1b72) (w 0x18cc49d870f1242 0xd8c06582630c62 0x2607489930aa6 0x106c24f83c90109))) (q (q (w 0x5400587f7100e 0x3a44c9855306c6 0x6400580150012 0x26001800d02da) (w 0x128c1a3833704e5 0x117407380eb094a 0x24846dc847f1842 0x106c31886331276)) (q (w 0x541b180cb04c6 0x21c400589930aa6 0x21a443287b910aa 0x6407480090ff2) (w 0x26001800d02da 0x34004866f11b5 0x26001807b01d2 0x5200cc22b02d5))))) (q (q (q (q (w 0x2c22f80b10ebe 0x3400183af005e 0x11e2af81ca8037 0x217443186cb02dd) (w 0x99c3e8405d90b6 0x7a411084d317e6 0x1f3c2bf89450f8a 0xa9c0f4801880d7)) (q (w 0x1f74199836900d6 0x25c419586e30afe 0x142c44187cf0bbe 0x3cc34486e11126) (w 0x1f1414f81cc8033 0x6bc0bb822102d6 0x142c370813b0032 0x220c44688930ec2))) (q (q (w 0x66079868902da 0x166c4bd83a10805 0x17da035c16d174e 0xc6203bc5190a2e) (w 0x282c1c6841b082e 0x52042c3630716 0x2141e58059166e 0x1ac1108a7100ee)) (q (w 0x127c39483d10696 0xc412380190e36 0xc02e80f307f2 0x6600680090036) (w 0x5ac1718a6d0551 0x1b141e8806b0442 0x127c39483e30de2 0x201c3a4816f0e36)))) (q (q (q (w 0x1ffc40087f70e06 0x1b8c00c87a70ff6 0x1f0419586890e56 0x6c001803101e6) (w 0x66005800d0012 0xfdc09d89a302b9 0x3cc34486e10016 0x1ee4438886b0ea6)) (q (w 0x643fc886910ca 0x24018857f0036 0x3401888db001a 0x297c23486ec8033) (w 0xcc428584db04e2 0x217467b8b370e16 0x1fdc41887b510b6 0x1d0c19586e30d7a))) (q (q (w 0x5409185df12e2 0x2e436480f307f2 0x98403882968037 0x1ccc22b8d510356) (w 0x39c07580e10142 0x1f04369801b0836 0x177c4b887430d7a 0xfe400a812301b2)) (q (w 0x6e05c86c901e6 0x6c434805310d5 0x25c407983f90afe 0x1fda00dc00b0bbe) (w 0x982018c00b00ba 0x6ac35180e70d36 0xe5c4178123166e 0x20ec285871b0e52)))))) (q (q (q (q (q (w 0x20e43d688351082 0x2e436480f307f2 0x2c018832b0dea 0x1854285803e80a7) (w 0xcac37a888d1126 0x17607983f90a1e 0xb8c31586a50ac5 0xe7c11a85b1082e)) (q (w 0x114413083a70dfe 0x1dc1eb806501ce 0x1c2c02e849f0e52 0x14c3c9850f0e66) (w 0x3cc1fc86890afe 0x1bd43e0872b0da6 0x14e018800b0656 0x1bc42a086c5008d))) (q (q (w 0x5bc1b5850f093e 0x1c0c3f988070056 0x14c3fd87ff1002 0x3cc1fc86890062) (w 0x1bd437187c10e56 0x6e00d800b0656 0x143c3858c49007d 0x2154419886b07ee)) (q (w 0xfe437a801b0ff2 0xc00580f30656 0x255c0048019001a 0x24c39b83cc8007) (w 0x175c28040098a16 0x16e461d400d8926 0x218c0f6885c8033 0x173a00dc85f10b6)))) (q (q (q (w 0x2343c4880705ca 0x33dc070860c8063 0x540278127166e 0x16401fc0b90c2e) (w 0x201c50c87f2808f 0x1fdc04688010f12 0x2004009880280a7 0xae01588008027)) (q (w 0x8bc67e86c70491 0x90a02ec25b0342 0x4bc08080ab099e 0xca44b94065836e) (w 0x4b4022406b88ba 0x51c06281d8808b 0x1c607481e50aa6 0x1b603684b909a1))) (q (q (w 0x15443cd821b1125 0x102c0408357011e 0x26c46e85010746 0x3274193806d07fa) (w 0xd44001899300e2 0x1de08181af0386 0x17e43bd82a3061d 0x1dc0a9814d111e)) (q (w 0x16408181af0026 0x1a2405c86170252 0xc9c036813101e6 0x2ff44c98071193a) (w 0x115c00a406d8006 0xb6c443407788be 0x8c609833103ce 0x5421f845d0132))))) (q (q (q (q (w 0x11dc626881f0252 0x1c3c6a886171266 0x2b400984990426 0x3409081af0972) (w 0x1af439a841300ee 0x264c03881b90172 0x412006c00300da 0xc06b84c3020e)) (q (w 0x7944cc80868047 0x8c0b6899301d2 0xa2429c840a80db 0x1dc0ab81a7073a) (w 0x109c05783eb0d7a 0x10fc6de80b90826 0x1b408280070e6a 0x340b684d50046))) (q (q (w 0x1e02180030372 0x361e085e50a01 0x192011c25f040e 0x15bc011805d001a) (w 0x1ec0ec8383064e 0x3a42a98b85028e 0x1342006c9930006 0x9d41bc845f0642)) (q (w 0x25cc5f8832905e6 0x1af40018047002a 0x91c003800d0172 0x32c02c806a8047) (w 0x6c009841b007e 0x5412380b90d7a 0x6bc023810280bb 0x34001802300ba)))) (q (q (q (w 0x110c5e34023800e 0x1e94013404782ae 0x54065804705a2 0x84c4dc81af0056) (w 0x1c00680b90d7a 0x1632015c2550046 0xfc110811f00a2 0xb4400a816b108e)) (q (w 0xac0b8814f0496 0xae00380f30006 0x2b404880f1110d 0x22c028401b8036) (w 0x5c40a7824b05a2 0x32c00d81af01e6 0x2e435e893b00a6 0xc011802b002a))) (q (q (w 0x10c003800d0426 0x17142e180f8801b 0x10340a9401b864e 0x54a011c5010486) (w 0x133c17984fd058a 0x6c02a80a90046 0x58a00dc00d0006 0x3a40f2801904ae)) (q (w 0x65c01283c28033 0x13fc2e28b488047 0xfec011842f139e 0x34001801b000e) (w 0x12c14081f48047 0x273c264844b0b96 0x12dc00c810b003a 0x3a42a98b85028e))))))) (q (q (q (q (q (q (w 0xc1fd84590046 0x340b680071326 0xa1c22640198036 0x14125842b02ae) (w 0x11c41ef807f0b82 0xc8c0b6811917e6 0x84c49d8053081a 0x1ec01f8847023e)) (q (w 0x1c006801b0032 0x91401340058006 0x17a405e401d841e 0x5ec24c8157074e) (w 0x440ad824b04b2 0x11c403f8d6f000a 0x164081801d17e6 0xfc0298035023e))) (q (q (w 0x1af4499893b108e 0x5407986890172 0x84c387801b0e86 0x1034003801900f6) (w 0x9c2002c003001a 0x1c1c2ec8577114e 0xe3c11086911296 0x14042bd8b830b36)) (q (w 0x84c49d816d000a 0x1b8c05c86bd0c2e 0x47c02d845f0656 0x5403d803f108e) (w 0xc003800d0036 0x1642380d90032 0x2a003c1af029d 0x9044654005800a)))) (q (q (q (w 0x4ac002400d825a 0xc0c0a240118006 0x66c07a80170e12 0x126428383d104a6) (w 0x1ec022812d0a06 0xc002800d0022 0x16c02f82be8023 0x3422f832717fa)) (q (w 0x320409680030022 0x822001c00b000a 0x161148d490a3a 0x460278277024d) (w 0xc11488c70ef1 0xb443418b6f000e 0x1f041958911144a 0x2bfc01440178006))) (q (q (w 0x1c1407183810a4a 0x24446a482290f82 0x30c03940198656 0x640f4816702fe) (w 0x9bc19589111a92 0x167c0348a25019e 0x1c1411486cd01e6 0x540c880070f82)) (q (w 0x131c11687f70fc6 0x16400b87ff0fe6 0x17344c985750b3e 0x2e435e861701e6) (w 0x244406682130e1e 0x1b3451282d10656 0xc3e087050452 0x6bc05184bc8033))))) (q (q (q (q (w 0x1a5c0a7881f0fee 0x1c0c4008029013e 0x3cc2e6859f002e 0x244406682130e1e) (w 0x33c13782d10656 0x1c1411486cd144a 0x5e00c80030f82 0x5aa00cc007118d)) (q (w 0xa7c3ec801b8922 0x32c62f80730d2e 0x217c68480150322 0x18a403784c7045a) (w 0x2444309801100b2 0x2e419585df0c2e 0x200c43d87c71326 0x5c0018b631112))) (q (q (w 0xb74059401d8a7e 0x184112809f018e 0xa9c08b87c50622 0x244437181690296) (w 0x84c195861b0e1e 0x2d8c00e80f7111e 0x1f1c43d88031112 0x5e00185cd002e)) (q (w 0x7642d845102cd 0x223454d881f05c6 0x19dc4638005051e 0xa7c34185eb144a) (w 0x1b34312806f019e 0x3343e087050452 0x1c002c32b1222 0x1e4c98a2505a2)))) (q (q (q (w 0xf841b1873d08fd 0x2a74394849f07ca 0x2a6c45587f90fee 0x1bc0348bfb0062) (w 0x1894114874900b2 0x1e9c3fd88070b8e 0x2e43648993000e 0x622003c7c10d06)) (q (w 0x12444640238c8e 0xb4400c8025910e 0x8a451280cf019a 0xcac48887c10e0a) (w 0x1640268bfa8033 0x101c50a82050c36 0x1c0c00988010c4a 0x1e9c3fd87ff100e))) (q (q (w 0x1c1410989b90032 0xa52003c0070f82 0x73a00cc24f053e 0x19343ec816b05c6) (w 0xd8c3c28113093a 0x2a6c455885f153a 0x164314806f00d2 0x1d7444b853f0022)) (q (w 0x244443d87c70b8e 0x6040ba40278656 0xa607b888f0296 0x1b8c3098019004e) (w 0xcac2ef86171222 0x222444b8b630172 0x1c3e3887b1006 0x1e0018993002e)))))) (q (q (q (q (q (w 0x1e6200bc1af02e1 0x6144e68b770136 0x92c00b402b8006 0x4f4015829b1a92) (w 0x320406581410266 0x184c195891114ee 0x1c0cd80030bbe 0xae62b804e800f)) (q (w 0x8940f985150165 0x19ec008809f018e 0x25c405c8617009e 0x5642ef86130032) (w 0x8140ff87548033 0x15d41108960806b 0x159c0168355069a 0xb600182390082))) (q (q (w 0x1d6c0078cd51075 0x1eb40d18744801f 0x1f7428a81690aaa 0x8840078d190c36) (w 0x1964463807500c6 0x1454153403f830a 0x1f142858d190296 0x1d40318201001e)) (q (w 0x61401f81590032 0xcac37189110afe 0x1de2007c5df12e2 0x1d6466a88390c4e) (w 0x1efc4398681044e 0x3cc2e68067001e 0xe4c1d38094801f 0x8343ee8333030e)))) (q (q (q (w 0x1aba01fc32b1222 0x7fc30d8667066a 0x1a8c1128223007e 0x13ac03a8575013a) (w 0x1c0c400802f014e 0x3c3d387ff0162 0xcac37185cd0afe 0x1c4c98003005a)) (q (w 0x185c2848010801f 0x4619589110172 0xb6106803b0311 0x6740dd8261195d) (w 0x19ec32c809f018e 0x14a42ef8971009e 0xee19586e3030a 0x1a6c2af80390c01))) (q (q (w 0xe632c87dd0666 0x184c0c28c4d0535 0x317a01fc0030bbe 0x199c1a48339033e) (w 0x1060c2867d0a52 0xf445c383ff0379 0x11e05a8014808b 0xc26380450799)) (q (w 0x1d1c00d404580b2 0x1a6402085130542 0x127413083a70dd6 0x2444034806f0afe) (w 0x96429f801100ea 0x313414c803f049e 0x177c309832b0dc6 0xfc0ad8003030a))))) (q (q (q (q (w 0x20e466a87588037 0xac024c07500c6 0x8cc001801b0d02 0xea00dc993000e) (w 0x244428480110a16 0x357c023403b8656 0x10428585a50eb6 0x127413086eb0d32)) (q (w 0x313401f815b04b2 0x184c19586e30afe 0x1d403780590bbe 0x12e001806300d2) (w 0x9a437880b30071 0x207c14c829b0146 0x346430d8349014a 0x210441a87ad0a16))) (q (q (w 0x1d4034804b1076 0x15fc0c2803b00de 0x177c309832b0dc6 0x12e01580398006) (w 0x166c0fc81f1029d 0x1d6434083ff047e 0x1d403180491072 0x6c00180390096)) (q (w 0x16aa00dc007001e 0x843fc832d003e 0x8842ce83d1081a 0x13c093809d0eaa) (w 0x1b54354861701e6 0x1fec2e387490172 0x33543f98bfb0f4e 0x1f8c66185c70e92)))) (q (q (q (w 0x1fec3d3857f0466 0x16a40e0826a8073 0x1fec0ed817f0b66 0x177c4b887c10d06) (w 0x1e9c0c380010cc6 0x2fcc110859e8003 0x1263fd87a70fc6 0xd240ce82610e2d)) (q (w 0x186c0f9820b003e 0x12c00080488097 0x13c093809f0d46 0x3cc40387a70afe) (w 0xcac48880b90c2e 0x1c0c3ff85df12e2 0xffc00440019002 0x2602c8bfb13fe))) (q (q (w 0x1b8c01c88010002 0x6c3ff88070656 0x1c4c98003001e 0x3e00b86588003) (w 0xca43a08d5d1ad1 0x1a6402085a5008e 0x1a424e82610dd6 0x3c02c806f00ea)) (q (w 0xa6c0ad824b04b2 0xcac2ef86e30c26 0x32c2bf8003030a 0x1c0008c8114ee) (w 0x742000c00118e6 0x2222003c03f0496 0x1a0c0008007043a 0x12003c0030f82))))))))) (q (q (q (q (q (q (w 0x61401340059326 0x1444480b90c2e 0x264c0038257035e 0x16001800104ce) (w 0x162a003c0230c11 0x16ec2aa85cb0a5e 0x5fa007c29d038a 0x6bc1b18d490f0a)) (q (w 0x201c12b8a9d05c6 0x131c45587f7001e 0x1640348bfb13fe 0x8a451286251192) (w 0x1fec3ff80b11006 0x99c4c980050f4e 0x1f0438286830002 0x16001832b1222))) (q (q (w 0xc1a007c1af04ad 0xed4214401780ae 0x6ec0ac85330e4a 0x1b8c68c83490a2a) (w 0x6e0c2861b0656 0x77c00d8069000d 0xa846a480190d9a 0x8a451288c9019a)) (q (w 0x24443e087050d06 0x225a003c1850656 0x1c3e3887b0052 0x24441338185002e) (w 0x92003c32b0dc6 0x289446482d1060e 0x1c3df88890452 0x1e3e087050d06)))) (q (q (q (w 0xf441b18cc70c35 0x4c2038a15006a 0x1645fd8307100e 0x2004512862505a2) (w 0x1fec3ff88030e06 0x1bd400280070f4e 0x1f0419580f30e0a 0x19da002c0010006)) (q (w 0x26ac1954007830a 0x494263801c8027 0xa3c02c82e31072 0x15d430b818302fa) (w 0x2e433b801302d6 0x1efc00082670006 0xd9200bc88d10e6 0x49c060829108a2))) (q (q (w 0x60c101804f166e 0x25c405c86170d1e 0x13c403c40198bbe 0x641068069093a) (w 0xcac2ef89110c26 0x1f643a3864102f2 0x41338003002e 0x5e43987bf0a7e)) (q (w 0x2ec3168201009d 0x5e00180170ef2 0x5c00cc5670389 0x173a00bc0050002) (w 0xfc125815105a2 0x1f043418007035e 0x13bc022401b8006 0xc5c33e401d98b6))))) (q (q (q (q (w 0x11401f832904b2 0x1a4037800104ce 0x440318223044a 0x1b5419586e30a7e) (w 0x1400b801b0172 0x9641e940238006 0x1f643a3849d09e2 0x6c01187ad106a)) (q (w 0x177c309800104ce 0x5c008806900ea 0x1e2008c0030a7e 0x884003401b8182) (w 0x15c4cc8033035e 0x264c00180170022 0x73a008c0050002 0x1e14228817f0c9e))) (q (q (w 0xf2c24f83630906 0xb8c26383ff0fee 0x164037806917f6 0x1d540b587f90e92) (w 0x14fc13380310b8e 0x1b2407987fb0f4e 0x24443e086830172 0x5e40380030656)) (q (w 0x8e24a831d00f9 0x8c3f985dd0029 0xf43fb878915b2 0x61c0bf845101ba) (w 0x1fec3d389930006 0x49c04e802d0ffe 0x2e430b853f009e 0x56001832b1222)))) (q (q (q (w 0x545fd82030039 0x1d1c11187490c8e 0x5c11085c70fb2 0x1e9c002800104ce) (w 0x1b8c05c86d50ff6 0xc00887ff0656 0x4600280010032 0x127200ac1490f89)) (q (w 0x1f6401582030036 0x184c0008267002a 0x21cc3df80030bbe 0x142c0418188802b) (w 0x193434c86ed0082 0x1bc03a811304c2 0x5640c2857f0036 0x1a0c003867b006e))) (q (q (w 0x184c19586e30f82 0xc00a80178bbe 0x14bc5d34019800a 0x89411183170a52) (w 0x6c01d806f00d2 0x1b8c2bf826702e6 0x6142ef86130656 0x1400080190442)) (q (w 0x6600180150022 0xec03a83a9005d 0x8842bf80030362 0x400a8019002e) (w 0x560018011000a 0x6ec0d9809f02fd 0x2444009820b009e 0x4e2ef89710656)))))) (q (q (q (q (w 0x200419586e30011 0x12c111817e8013 0x1fec3d3857f04ce 0x49c009809f0d46) (w 0x185c1338009009e 0x25c419589110172 0x1c0c3ff87fb0bbe 0xd430d40099002)) (q (w 0xf341b183290a8e 0x2fec4ff83ff0796 0x3cc133801300b2 0x1ffc3fd832b0dea) (w 0x14b2009c8010e06 0x1a8c09b817f003e 0x185c0278127013e 0x25c419586e30172))) (q (q (w 0x5a429640178bbe 0x1f6400b82030402 0x242e680130446 0x1fec3ff87031002) (w 0xcac37180150f4e 0x99c00180050022 0x3c00340058002 0x1453b800318e6)) (q (w 0xc1462f40018002 0x31cc0c285df0c26 0x1453b8c810006 0x34000c0430002) (w 0x2002c00112ae 0x4744ab40079196 0x1409c802107a2 0xc6398d690662)))) (q (w 0x2001c0011902 0x1d3c5c5400992ae 0x1af4096808908be 0x1d0464080b90d92) (w 0xc00480070272 0x580050002 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2521806 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4045 u91 91),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1132,Z2051,Z3317⟩,⟨⟨Z342,(R Z4148 u121 121),Z342,Z342⟩,(R u82 Z1325 82),(R Z2299 u61 61),Z3613⟩,⟨(R Z666 u79 79),(R u32 Z1618 32),(R (R Z2482 u111 111) u128 128),Z3817⟩,⟨Z926,Z1893,Z2871,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4081 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,Z2083,Z3392⟩,⟨(R u1 Z421 1),(R u32 Z1399 32),Z2333,Z3680⟩,⟨(R u15 Z737 15),(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z2921,Z3960⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4113,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1227,(R u98 Z2151 98),Z3493⟩,⟨(R u15 Z524 15),Z1478,Z2363,Z3726⟩,⟨(R u32 (R u15 Z787 15) 32),(R (R (R Z1798 u97 97) u107 107) u115 115),(R (R Z2721 u55 55) u61 61),(R Z3895 u76 76)⟩,⟨Z1046,Z1988,(R u124 (R u123 Z3099 123) 124),(R Z4006 u115 115)⟩⟩,⟨⟨⟨Z307,(R Z4130 u121 121),Z307,Z307⟩,Z1267,Z2224,Z3553⟩,⟨(R u15 Z622 15),(R u32 Z1514 32),(R u63 Z2394 63),Z3787⟩,⟨(R u82 (R u65 Z862 65) 82),Z1850,Z2769,Z3917⟩,⟨(R u18 Z1083 18),Z2025,Z3221,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4053,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1153 u31 31) u55 55),Z2055,Z3323⟩,⟨⟨Z363,(R Z4154 u115 115),Z363,Z363⟩,(R u82 Z1332 82),Z2311,Z3619⟩,⟨Z700,(R u32 (R Z1628 u31 31) 32),(R Z2487 u128 128),Z3829⟩,⟨Z937,(R Z1901 u97 97),(R Z2880 u55 55),(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4095,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1191 32),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3447⟩,⟨(R u65 Z441 65),(R Z1418 u60 60),Z2341,Z3686⟩,⟨(R (R u15 Z749 15) u31 31),Z1746,(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R (R Z2934 u59 59) u61 61),(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4117 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1234 u96 96),(R u98 Z2158 98),Z3505⟩,⟨(R u15 Z530 15),(R (R Z1496 u95 95) u125 125),Z2368,Z3739⟩,⟨(R u32 Z791 32),(R u34 Z1802 34),Z2736,(R Z3901 u91 91)⟩,⟨Z1058,(R Z2007 u119 119),(R u124 Z3112 124),Z4010⟩⟩,⟨⟨⟨(R u15 Z314 15),(R Z4135 u115 115),(R u15 Z314 15),(R u15 Z314 15)⟩,(R u18 Z1290 18),Z2232,Z3574⟩,⟨(R u15 Z632 15),Z1520,(R u63 (R u15 Z2401 15) 63),Z3794⟩,⟨(R u82 Z901 82),Z1860,Z2782,(R (R Z3923 u76 76) u91 91)⟩,⟨(R u18 Z1094 18),Z2031,(R (R Z3225 u125 125) u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,Z1158,Z2060,Z3328⟩,⟨⟨Z393,(R Z4159 u121 121),Z393,Z393⟩,Z1355,(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),Z2541,Z3837⟩,⟨Z970,(R u34 Z1910 34),Z2898,Z3951⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4104,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u32 Z1200 32),(R u34 Z2122 34),Z3462⟩,⟨Z455,Z1453,Z2345,Z3704⟩,⟨(R u15 Z779 15),Z1763,Z2653,Z3879⟩,⟨Z1025,Z1959,Z2971,(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z287,(R (R Z4121 u107 107) u121 121),Z287,Z287⟩,Z1242,Z2174,Z3525⟩,⟨(R (R (R (R Z563 u76 76) u79 79) u91 91) u107 107),Z1500,Z2374,Z3756⟩,⟨Z818,(R u98 Z1826 98),(R Z2751 u125 125),Z3908⟩,⟨Z1069,Z2011,Z3195,Z4016⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4140,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u18 Z1302 18),(R u124 Z2261 124),Z3579⟩,⟨Z638,Z1534,Z2456,Z3803⟩,⟨(R u82 Z909 82),Z1872,Z2793,(R (R Z3929 u76 76) u107 107)⟩,⟨(R u82 Z1109 82),Z2040,(R u63 Z3235 63),(R Z4036 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4061,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1178 u119 119),Z2074,Z3339⟩,⟨⟨Z406,(R Z4166 u121 121),Z406,Z406⟩,(R (R Z1366 u31 31) u59 59),Z2329,Z3651⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3842⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),(R (R Z2907 u119 119) u128 128),(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4108 u115 115),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1214,(R u34 Z2132 34),Z3467⟩,⟨Z516,(R (R Z1469 u31 31) u61 61),Z2358,Z3719⟩,⟨(R u32 (R u15 Z783 15) 32),Z1768,(R u124 Z2690 124),Z3883⟩,⟨Z1038,(R Z1979 u55 55),(R u124 Z3003 124),Z3999⟩⟩,⟨⟨⟨Z300,Z4126,Z300,Z300⟩,Z1251,(R Z2193 u59 59),Z3540⟩,⟨Z618,(R u32 Z1504 32),(R u63 Z2385 63),Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),Z2756,(R Z3912 u115 115)⟩,⟨Z1074,Z2017,(R Z3199 u61 61),Z4022⟩⟩,⟨⟨⟨Z330,Z4144,Z330,Z330⟩,(R u82 Z1316 82),Z2283,Z3594⟩,⟨Z653,Z1546,Z2472,Z3809⟩,⟨(R u82 (R Z916 u66 66) 82),Z1880,Z2802,(R (R Z3934 u76 76) u115 115)⟩,⟨(R u82 Z1120 82),Z2044,(R u63 (R u32 Z3268 32) 63),(R Z4041 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4046 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1135,Z2052,Z3318⟩,⟨⟨Z345,Z4151,Z345,Z345⟩,(R u82 Z1328 82),(R Z2300 u61 61),Z3614⟩,⟨Z671,(R u32 Z1620 32),(R (R Z2484 u111 111) u128 128),Z3823⟩,⟨Z934,Z1894,Z2872,Z3941⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4083,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1184 32),Z2086,Z3432⟩,⟨(R u1 Z423 1),(R u32 Z1400 32),Z2335,Z3682⟩,⟨(R u15 Z739 15),(R u98 Z1740 98),Z2598,Z3854⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),Z2922,Z3981⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4114 u107 107),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1229 u96 96),(R u98 Z2152 98),Z3495⟩,⟨(R u15 Z525 15),Z1481,Z2364,Z3733⟩,⟨Z788,Z1799,(R (R Z2722 u55 55) u61 61),Z3896⟩,⟨Z1048,Z1997,(R u124 (R u123 Z3100 123) 124),Z4007⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4132,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1283 u91 91) u121 121),Z2227,Z3559⟩,⟨Z628,(R u32 Z1515 32),(R u63 Z2396 63),Z3789⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z2776,(R Z3918 u76 76)⟩,⟨(R u18 Z1087 18),Z2026,Z3222,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4054 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1154 u31 31) u55 55),Z2056,Z3324⟩,⟨⟨Z378,(R (R Z4155 u115 115) u121 121),Z378,Z378⟩,Z1343,Z2320,Z3620⟩,⟨Z701,(R u32 (R Z1629 u31 31) 32),Z2499,Z3830⟩,⟨Z940,(R Z1903 u97 97),(R Z2881 u55 55),Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4097 u121 121),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1196 32),(R (R (R Z2116 u97 97) u107 107) u121 121),Z3456⟩,⟨(R u65 Z449 65),(R (R (R Z1441 u76 76) u91 91) u96 96),Z2342,Z3688⟩,⟨(R (R u15 Z750 15) u31 31),Z1751,(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),(R (R Z2935 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4118 u107 107) u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1235,(R u98 Z2160 98),Z3517⟩,⟨(R u15 Z531 15),(R (R Z1497 u95 95) u125 125),Z2369,Z3741⟩,⟨(R u32 Z793 32),(R u34 Z1810 34),(R (R Z2747 u119 119) u125 125),Z3902⟩,⟨Z1063,(R (R Z2008 u111 111) u119 119),(R (R u124 Z3123 124) u128 128),(R Z4011 u121 121)⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4136,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u18 Z1293 18),Z2236,Z3575⟩,⟨(R u15 Z633 15),Z1525,(R u63 (R u15 Z2402 15) 63),Z3799⟩,⟨(R u82 Z903 82),Z1866,Z2783,(R Z3924 u76 76)⟩,⟨(R u82 Z1103 82),Z2032,(R (R Z3226 u125 125) u128 128),(R Z4031 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4058,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1167,Z2064,Z3333⟩,⟨⟨Z401,Z4161,Z401,Z401⟩,(R Z1362 u31 31),(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3839⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),Z2901,Z3952⟩⟩,⟨⟨⟨Z194,Z4105,Z194,Z194⟩,(R u32 Z1202 32),(R u34 Z2125 34),Z3463⟩,⟨Z492,Z1455,Z2354,Z3706⟩,⟨(R u32 (R u15 Z780 15) 32),Z1764,Z2654,Z3880⟩,⟨Z1027,Z1962,Z2972,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4123 u107 107),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1245,Z2179,Z3536⟩,⟨Z569,(R u32 Z1501 32),Z2375,Z3758⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u98 Z1827 98),(R (R Z2752 u119 119) u125 125),Z3909⟩,⟨Z1070,Z2013,Z3196,(R Z4017 u91 91)⟩⟩,⟨⟨⟨Z319,(R Z4141 u115 115),Z319,Z319⟩,(R u18 Z1303 18),(R u124 Z2266 124),Z3582⟩,⟨Z643,Z1535,Z2458,Z3805⟩,⟨(R u82 Z910 82),Z1874,Z2794,(R Z3930 u76 76)⟩,⟨(R u82 Z1113 82),Z2041,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4038 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4062 u121 121),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1179 u95 95) u119 119),Z2076,Z3341⟩,⟨(R u1 Z411 1),(R (R Z1367 u31 31) u59 59),Z2330,Z3661⟩,⟨Z723,(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),Z3843⟩,⟨(R u18 Z982 18),(R u34 Z1922 34),(R (R Z2909 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4109,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1215,(R u34 Z2134 34),Z3488⟩,⟨(R u15 Z518 15),(R (R Z1470 u31 31) u61 61),Z2359,Z3721⟩,⟨(R u15 Z784 15),Z1769,(R u124 Z2691 124),Z3884⟩,⟨Z1039,(R Z1982 u55 55),(R u124 Z3004 124),Z4000⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4127 u115 115),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1254,(R Z2195 u59 59),Z3543⟩,⟨(R u15 Z619 15),Z1510,(R u63 Z2388 63),Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),Z2757,Z3913⟩,⟨Z1076,Z2019,(R Z3200 u61 61),(R Z4023 u107 107)⟩⟩,⟨⟨⟨Z332,Z4145,Z332,Z332⟩,(R u82 Z1319 82),Z2285,Z3595⟩,⟨Z654,(R Z1547 u96 96),Z2474,Z3810⟩,⟨Z917,Z1881,Z2804,(R Z3935 u76 76)⟩,⟨(R u82 Z1121 82),Z2045,(R u63 Z3272 63),(R Z4042 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4047 u91 91) u121 121),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1141,Z2053,Z3319⟩,⟨⟨(R Z347 u79 79),Z4152,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u82 Z1329 82),(R Z2302 u61 61),Z3615⟩,⟨Z694,(R u32 Z1623 32),(R (R Z2485 u111 111) u128 128),Z3826⟩,⟨Z935,Z1898,Z2875,Z3942⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4085,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1187 32),Z2089,Z3439⟩,⟨(R u1 Z424 1),(R u32 Z1406 32),Z2337,Z3683⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1742 98),Z2604,Z3861⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),Z2932,Z3982⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4115 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1232 u96 96),(R u98 Z2154 98),Z3496⟩,⟨Z528,(R Z1494 u95 95),Z2365,Z3735⟩,⟨(R u32 Z789 32),(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3898⟩,⟨Z1051,(R (R Z2005 u111 111) u119 119),(R u124 (R u123 Z3105 123) 124),Z4008⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4133,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1285 u91 91) u121 121),Z2228,Z3560⟩,⟨(R u15 Z630 15),(R u32 Z1516 32),(R u63 (R u15 Z2398 15) 63),Z3791⟩,⟨(R u82 (R u65 Z866 65) 82),Z1854,Z2779,(R Z3920 u76 76)⟩,⟨(R u18 Z1088 18),Z2028,Z3223,(R Z4028 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1155 u31 31) u55 55),Z2057,Z3325⟩,⟨⟨Z387,(R Z4157 u115 115),Z387,Z387⟩,Z1344,(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨Z713,(R u32 (R Z1630 u31 31) 32),Z2511,Z3833⟩,⟨Z949,Z1905,(R Z2883 u55 55),Z3949⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4101,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u32 Z1197 32),Z2117,Z3458⟩,⟨(R u65 Z450 65),Z1447,Z2343,Z3690⟩,⟨Z777,Z1752,(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨(R u82 Z1009 82),Z1955,(R (R Z2938 u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4119 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1236,Z2166,Z3521⟩,⟨Z532,(R Z1498 u125 125),Z2370,Z3745⟩,⟨(R u32 Z796 32),(R u34 Z1811 34),(R (R Z2748 u119 119) u125 125),Z3906⟩,⟨Z1064,(R (R Z2009 u111 111) u119 119),Z3177,(R Z4012 u121 121)⟩⟩,⟨⟨⟨Z316,Z4137,Z316,Z316⟩,(R u18 Z1297 18),Z2241,Z3577⟩,⟨(R u15 Z634 15),Z1532,Z2435,Z3800⟩,⟨(R u82 Z906 82),Z1867,Z2787,(R Z3926 u76 76)⟩,⟨(R u82 Z1107 82),Z2034,(R (R Z3227 u125 125) u128 128),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4059 u115 115),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1176 u95 95),Z2067,Z3335⟩,⟨⟨Z402,(R Z4162 u121 121),Z402,Z402⟩,(R (R Z1363 u31 31) u59 59),(R Z2327 u125 125),Z3641⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),Z2904,Z3953⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4106,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1205,(R u34 Z2128 34),Z3464⟩,⟨(R (R Z506 u66 66) u76 76),Z1464,Z2356,Z3716⟩,⟨(R u15 Z781 15),Z1765,(R Z2671 u60 60),Z3881⟩,⟨Z1032,Z1965,(R Z2989 u60 60),Z3997⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4124,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1247,Z2185,Z3538⟩,⟨Z588,(R u32 Z1502 32),Z2377,Z3762⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),(R u98 Z1828 98),Z2753,Z3910⟩,⟨Z1071,Z2014,Z3197,Z4018⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z4142 u115 115),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u18 Z1305 18),(R (R Z2271 u76 76) u107 107),Z3589⟩,⟨Z650,Z1536,Z2459,Z3806⟩,⟨(R u82 Z912 82),Z1875,Z2795,(R Z3931 u76 76)⟩,⟨(R u82 Z1115 82),Z2042,(R u63 Z3266 63),(R (R Z4039 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4064,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1180 u95 95) u119 119),Z2077,Z3359⟩,⟨(R u1 Z417 1),Z1394,Z2331,Z3665⟩,⟨(R u15 Z725 15),(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4110,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1218,(R u98 Z2145 98),Z3489⟩,⟨(R u15 Z519 15),(R (R Z1471 u31 31) u61 61),Z2361,Z3722⟩,⟨(R u32 (R u15 Z785 15) 32),Z1779,(R Z2696 u115 115),Z3885⟩,⟨Z1043,(R Z1983 u55 55),(R u124 Z3007 124),Z4002⟩⟩,⟨⟨⟨Z304,Z4128,Z304,Z304⟩,Z1256,(R Z2196 u59 59),Z3545⟩,⟨(R u15 Z620 15),(R u32 Z1512 32),(R u63 Z2390 63),Z3784⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2761,Z3914⟩,⟨(R u18 Z1077 18),Z2020,(R Z3201 u61 61),Z4024⟩⟩,⟨⟨⟨Z333,Z4146,Z333,Z333⟩,(R u82 Z1322 82),Z2294,Z3596⟩,⟨Z663,(R Z1552 u96 96),Z2476,Z3813⟩,⟨Z922,Z1886,Z2805,(R Z3936 u76 76)⟩,⟨Z1129,Z2046,(R u63 (R u32 Z3273 32) 63),(R Z4043 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4049 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1151 u31 31) u55 55),Z2054,Z3321⟩,⟨⟨(R Z348 u79 79),(R Z4153 u115 115),(R Z348 u79 79),(R Z348 u79 79)⟩,(R u82 Z1331 82),Z2307,Z3618⟩,⟨Z695,(R u32 (R Z1627 u31 31) 32),(R (R Z2486 u111 111) u128 128),Z3827⟩,⟨Z936,(R Z1900 u97 97),Z2878,Z3943⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1190 32),Z2097,Z3445⟩,⟨(R u1 Z426 1),(R u32 Z1411 32),Z2339,Z3684⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4116 u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1233 u96 96),(R u98 Z2157 98),Z3498⟩,⟨(R u15 Z529 15),(R (R Z1495 u95 95) u125 125),Z2367,Z3737⟩,⟨Z790,(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3900⟩,⟨Z1053,(R Z2006 u111 111),(R u124 Z3111 124),Z4009⟩⟩,⟨⟨⟨Z310,Z4134,Z310,Z310⟩,Z1288,Z2230,Z3572⟩,⟨(R u15 Z631 15),Z1519,(R u63 Z2399 63),Z3793⟩,⟨(R u18 (R Z900 u2 2) 18),Z1855,Z2781,(R Z3922 u76 76)⟩,⟨(R u18 Z1089 18),Z2029,(R (R Z3224 u125 125) u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4056,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1156,Z2059,Z3327⟩,⟨⟨Z388,Z4158,Z388,Z388⟩,Z1349,(R Z2324 u111 111),Z3633⟩,⟨Z717,(R u32 (R Z1631 u31 31) 32),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3835⟩,⟨(R (R Z967 u91 91) u115 115),(R u34 Z1906 34),Z2897,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R Z4103 u107 107),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u32 Z1199 32),(R u34 Z2119 34),Z3460⟩,⟨(R u65 Z452 65),Z1452,Z2344,Z3691⟩,⟨(R u15 Z778 15),Z1754,Z2647,Z3875⟩,⟨Z1023,Z1958,Z2965,Z3994⟩⟩,⟨⟨⟨Z244,(R Z4120 u107 107),Z244,Z244⟩,Z1239,Z2172,Z3524⟩,⟨(R (R (R (R Z561 u76 76) u79 79) u91 91) u107 107),(R (R Z1499 u95 95) u125 125),Z2371,Z3749⟩,⟨(R u32 Z797 32),(R u34 Z1814 34),(R (R Z2750 u119 119) u125 125),(R Z3907 u107 107)⟩,⟨Z1065,(R (R Z2010 u111 111) u119 119),Z3194,Z4015⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z4138 u121 121),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u18 Z1299 18),(R Z2247 u60 60),Z3578⟩,⟨Z637,Z1533,Z2453,Z3801⟩,⟨(R u82 Z907 82),Z1868,Z2788,(R Z3928 u76 76)⟩,⟨(R u82 Z1108 82),Z2039,(R Z3229 u128 128),(R Z4034 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1177 u95 95) u119 119),Z2070,Z3337⟩,⟨⟨Z405,Z4164,Z405,Z405⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R (R Z2906 u119 119) u128 128),Z3954⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4107,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1212,(R u34 Z2131 34),Z3465⟩,⟨(R u15 Z513 15),(R Z1468 u31 31),Z2357,Z3718⟩,⟨(R u15 Z782 15),Z1766,(R Z2673 u60 60),Z3882⟩,⟨Z1037,Z1971,(R Z2991 u60 60),Z3998⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4125,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1248,(R Z2191 u59 59),Z3539⟩,⟨Z590,(R u32 Z1503 32),Z2380,Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),Z2755,Z3911⟩,⟨Z1072,Z2016,(R Z3198 u61 61),Z4020⟩⟩,⟨⟨⟨Z323,Z4143,Z323,Z323⟩,(R u18 Z1306 18),Z2276,Z3591⟩,⟨Z651,Z1545,Z2460,Z3808⟩,⟨(R u82 Z914 82),Z1877,Z2800,(R Z3933 u76 76)⟩,⟨(R u82 Z1119 82),Z2043,(R u63 Z3267 63),(R Z4040 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4079,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1181 u95 95) u119 119),Z2080,Z3385⟩,⟨(R u1 Z420 1),(R u32 Z1395 32),Z2332,Z3670⟩,⟨(R u15 Z735 15),(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R Z2911 u128 128),(R Z3958 u121 121)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4111 u121 121),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1224,(R u98 Z2148 98),Z3491⟩,⟨Z522,(R (R Z1473 u31 31) u61 61),Z2362,Z3724⟩,⟨(R u15 Z786 15),(R (R (R Z1796 u97 97) u107 107) u115 115),Z2700,Z3886⟩,⟨Z1044,(R Z1984 u55 55),(R Z3016 u121 121),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4129,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1260,Z2223,Z3546⟩,⟨(R u15 Z621 15),(R u32 Z1513 32),(R u63 (R u15 Z2392 15) 63),Z3786⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),Z2762,(R Z3915 u121 121)⟩,⟨(R u18 Z1081 18),Z2021,Z3220,Z4025⟩⟩,⟨⟨⟨Z336,(R Z4147 u121 121),Z336,Z336⟩,(R u82 Z1323 82),(R Z2297 u61 61),Z3602⟩,⟨Z664,(R u32 Z1617 32),Z2479,Z3816⟩,⟨Z924,Z1892,Z2859,(R (R Z3937 u76 76) u121 121)⟩,⟨Z1130,Z2047,(R u63 (R u32 Z3274 32) 63),(R (R Z4044 u91 91) u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
