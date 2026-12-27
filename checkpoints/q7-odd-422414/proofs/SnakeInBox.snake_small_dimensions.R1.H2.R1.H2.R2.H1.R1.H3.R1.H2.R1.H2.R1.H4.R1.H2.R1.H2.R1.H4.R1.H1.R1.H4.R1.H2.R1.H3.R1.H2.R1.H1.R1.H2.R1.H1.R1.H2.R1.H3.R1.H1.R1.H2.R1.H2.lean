import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2539082 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362001475) (lf 90119) (lf 90119)) (lf 792729753094504590) (lf 5973385299) (lf 3359007)) (node (lf 945853788618670228) (lf 101167352037526) (lf 53332555817037) (lf 3457359)) (node (lf 720663361889681550) (lf 1876173) (lf 860261) (lf 3219847)) (node (lf 3288670247) (lf 15906480331) (lf 64329148555347) (lf 10603487262))) (node (node (node (lf 5033517067) (lf 133054732320846) (lf 5033517067) (lf 5033517067)) (lf 97318323159184) (lf 48934106587207) (lf 3309867)) (node (lf 48932092846103) (lf 1414163272303001642) (lf 121510733389981) (lf 3490139)) (node (lf 53328528777241) (lf 127008023060679) (lf 128108608413863) (lf 86871082516496)) (node (lf 1400875) (lf 114912858300615) (lf 7852679221) (lf 12214255651))) (node (node (node (lf 43433863536647) (lf 16644784218) (lf 43433863536647) (lf 43433863536647)) (lf 16308953267) (lf 53332287348821) (lf 3522871)) (node (lf 12550643867) (lf 4094124061) (lf 6376054815) (lf 3424615)) (node (lf 352291) (lf 14564335817) (lf 59930564976683) (lf 10603446296)) (node (lf 128654538801323) (lf 6510223437) (lf 7852630109) (lf 119858445107246))) (node (node (node (lf 114910844690577) (lf 133056342933606) (lf 114910844690577) (lf 114910844690577)) (lf 16443220149) (lf 51133398212635) (lf 3178821)) (node (lf 8117414157133615939724) (lf 3825606689) (lf 15101272273) (lf 3408241)) (node (lf 30239724199943) (lf 129206509478091) (lf 893035) (lf 86871887822876)) (node (lf 11879686285) (lf 63228026200147) (lf 3285391) (lf 126456051843126)))) (node (node (node (node (lf 1543626759) (lf 1876035) (lf 1543626759) (lf 1543626759)) (lf 96218677297294) (lf 5973385237) (lf 3490079)) (node (lf 30238650343447) (lf 3825655849) (lf 6241869901) (lf 3342675)) (node (lf 87421510402190) (lf 47834058006599) (lf 1908965) (lf 3473789)) (node (lf 7046832169) (lf 15906611405) (lf 1666395641519816786) (lf 10603749406))) (node (node (node (lf 112161730035853) (lf 14362124374) (lf 112161730035853) (lf 112161730035853)) (lf 63225878454323) (lf 12617996333166656897094) (lf 3440943)) (node (lf 50029859676187) (lf 103916399648939) (lf 1008927827197329564) (lf 3375457)) (node (lf 2214797329) (lf 126458200129735) (lf 127558852591782) (lf 9664225296)) (node (lf 32438747488267) (lf 936862535504150670) (lf 136905641074869) (lf 14630469667))) (node (node (node (lf 96217938927759) (lf 128657893703776) (lf 96217938927759) (lf 96217938927759)) (lf 7852171315) (lf 53332287234073) (lf 3391803)) (node (lf 14698143899) (lf 499765) (lf 53332555800609) (lf 3178857)) (node (lf 434217) (lf 1663051) (lf 1630362445917274154) (lf 12482723864)) (node (lf 4094009387) (lf 114912858316945) (lf 208914994790492) (lf 126455514972206))) (node (node (node (lf 7674638256168252850316) (lf 16644980850) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 31339772796951) (lf 12765570287405265141786) (lf 3293509)) (node (lf 18144022454287) (lf 175925618933792) (lf 1013430876934635680) (lf 3539313)) (node (lf 88858040197222780681601030) (lf 128656686547147) (lf 892973) (lf 102265050841116)) (node (lf 15906218125) (lf 12470512453668838203458) (lf 3449251) (lf 12482797626)))) (node (node (node (node (lf 4764917767) (lf 2031683) (lf 4764917767) (lf 4764917767)) (lf 3288719377) (lf 14832804051) (lf 3227941)) (node (lf 47830836371463) (lf 11511025036863824265240) (lf 6510321741) (lf 3473751)) (node (lf 53328528793629) (lf 47834057990151) (lf 57731273482311) (lf 3383707)) (node (lf 11342766217) (lf 44535523139655) (lf 134706483585203) (lf 123155906297886))) (node (node (node (lf 25840603766799) (lf 133055269191766) (lf 25840603766799) (lf 25840603766799)) (lf 11289920815357093109794) (lf 119311441748167) (lf 3162419)) (node (lf 50031738740763) (lf 103366643826858) (lf 6510338139) (lf 3490145)) (node (lf 88521357631633) (lf 7047028807) (lf 7047274537) (lf 123154966773776)) (node (lf 90067113590792198824411146) (lf 1712209) (lf 16712114393) (lf 15704342563))) (node (node (node (lf 95668115996815) (lf 15436914790) (lf 95668115996815) (lf 95668115996815)) (lf 7852236853) (lf 136903762043093) (lf 3522875)) (node (lf 51131384602653) (lf 103916399599773) (lf 12986944728738600517664) (lf 3359083)) (node (lf 1876137) (lf 58829979639883) (lf 129207851638955) (lf 14630469656)) (node (lf 7315267629) (lf 123709085556881) (lf 3129438) (lf 102266795671606))) (node (node (lf 1466517) (lf 1396146674501828630) (lf 120960977617098) (lf 3342663)) (node (lf 10551960966121102983190) (lf 680003) (lf 106994141352965631956762658) (lf 3506547)) (node (lf 127005338443943) (lf 5436448843) (lf 7315726385) (lf 119857237147676)) (node (lf 26941189316623) (lf 133605361361107) (lf 3383707) (lf 123157785346106)))) (node (node (node (node (lf 2885804043) (lf 13825253454) (lf 2885804043) (lf 2885804043)) (lf 401449) (lf 14564368533) (lf 3162407)) (node (lf 14429708439) (lf 1531963) (lf 123709890978005) (lf 3211609)) (node (lf 2214846481) (lf 98531217785703672605851654) (lf 1612345848116068390) (lf 3506559)) (node (lf 15637815465) (lf 12322848423588720623686) (lf 134156727763122) (lf 128653464518686))) (node (node (node (lf 43432789794827) (lf 15369715802) (lf 43432789794827) (lf 43432789794827)) (lf 133603213615283) (lf 118761685926038) (lf 3408183)) (node (lf 10404369013426366930954) (lf 102816283967642) (lf 6376087639) (lf 3309923)) (node (lf 123156108132508) (lf 14027399367) (lf 1049465172316979368) (lf 128652524994576)) (node (lf 129204361732267) (lf 5436465225) (lf 16712016057) (lf 102266258800686))) (node (node (node (lf 26940249612303) (lf 16242221170) (lf 26940249612303) (lf 26940249612303)) (lf 16443154611) (lf 1117015867454554312) (lf 3473729)) (node (lf 103914654638229) (lf 103915929829532) (lf 123709890961617) (lf 3506539)) (node (lf 125356406571176) (lf 99739700883462732043010058) (lf 129758144315562) (lf 15435874328)) (node (lf 12684992683) (lf 1008921229187940496) (lf 3187075) (lf 119858981978166))) (node (node (lf 1728663) (lf 828762948696850582) (lf 990912328639266970) (lf 3342667)) (node (lf 88521357615255) (lf 1679561) (lf 133056343867619) (lf 3342709)) (node (lf 126455515512999) (lf 5436448781) (lf 202317388120112) (lf 126454307012636)) (node (lf 1360113478899384334) (lf 14698602707) (lf 3277083) (lf 128655343566906))))) (node (node (node (node (node (lf 548871) (lf 14630469699) (lf 548871) (lf 548871)) (lf 96768768688294) (lf 6241820755) (lf 3408159)) (node (lf 12147990677) (lf 100617260679318) (lf 6510321755) (lf 3490127)) (node (lf 87971601793174) (lf 1876181) (lf 893029) (lf 3375485)) (node (lf 3825541159) (lf 13758980237) (lf 64329148555315) (lf 95668115193886))) (node (node (node (lf 112710479126669) (lf 16644685902) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 48934106587159) (lf 3326251)) (node (lf 1269787) (lf 1414163272303001626) (lf 123709890928797) (lf 3539291)) (node (lf 2214830097) (lf 127008023109831) (lf 127008828350631) (lf 95667175669776)) (node (lf 32438747504683) (lf 114912858267791) (lf 13724904574675183108148) (lf 12482723875))) (node (node (node (lf 43433863667727) (lf 15033213024) (lf 43433863667727) (lf 43433863667727)) (lf 16308986035) (lf 53332287348809) (lf 3211577)) (node (lf 14698127515) (lf 499771) (lf 6375989279) (lf 3457383)) (node (lf 417827) (lf 15638077641) (lf 58830516477995) (lf 286744)) (node (lf 128655344107691) (lf 6510223433) (lf 7852630077) (lf 123156980039726))) (node (node (node (lf 6493974569610265067656) (lf 16644882534) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9002857885867424759956) (lf 12765570287955625001034) (lf 3195205)) (node (lf 8117414155484147122316) (lf 175925887434800) (lf 123709622460577) (lf 3457393)) (node (lf 56628540203047) (lf 129207314784459) (lf 7315742765) (lf 10469269532)) (node (lf 15906250925) (lf 63228026216531) (lf 3293443) (lf 128655075131446)))) (node (node (node (node (lf 2617368583) (lf 15435874371) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 7852499029) (lf 3522847)) (node (lf 47830836387863) (lf 3825655833) (lf 6241869853) (lf 3359063)) (node (lf 1318945) (lf 56630151028807) (lf 1941733) (lf 3506557)) (node (lf 7046897705) (lf 15906480269) (lf 1666395641519816754) (lf 113260301500446))) (node (node (node (lf 1171471) (lf 15369683030) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 12617996333166656897046) (lf 3457327)) (node (lf 50031738724379) (lf 103916399583387) (lf 1008927827197264028) (lf 3408225)) (node (lf 53328528744465) (lf 1646665) (lf 127008761233574) (lf 113259361976336)) (node (lf 58827831894059) (lf 114363102478478) (lf 1103514964915290292) (lf 15033172003))) (node (node (node (lf 113810124972175) (lf 133055940280416) (lf 113810124972175) (lf 113810124972175)) (lf 4094107701) (lf 12691760790363645214744) (lf 3440955)) (node (lf 120409073901723) (lf 499757) (lf 53332555735073) (lf 3211625)) (node (lf 10773348927599370633250) (lf 50033081294923) (lf 1630361895557480490) (lf 548888)) (node (lf 7315234859) (lf 123709085573321) (lf 208914994790460) (lf 128654538260526))) (node (node (lf 7674638256168252850312) (lf 31339772698647) (lf 121510733439179) (lf 3342661)) (node (lf 18144022421519) (lf 1441184869865881632) (lf 1859683) (lf 3391859)) (node (lf 88859811084653856798556166) (lf 128657491853515) (lf 130307900154029) (lf 10469531676)) (node (lf 1433647) (lf 120410953392339) (lf 3482023) (lf 113262180548666)))) (node (node (node (node (lf 4765048839) (lf 117661569302606) (lf 4765048839) (lf 4765048839)) (lf 401455) (lf 16443416787) (lf 3260709)) (node (lf 47832447049751) (lf 136901614297269) (lf 53332555702301) (lf 3490135)) (node (lf 18144022437905) (lf 56630151012359) (lf 57731273482279) (lf 3408255)) (node (lf 15637749927) (lf 44535523139599) (lf 133605898215603) (lf 10604027934))) (node (node (node (lf 43432789811215) (lf 16644751446) (lf 43432789811215) (lf 43432789811215)) (lf 102816619602099) (lf 119311441649815) (lf 3277107)) (node (lf 50031738707979) (lf 103366643826842) (lf 6510338135) (lf 3514795)) (node (lf 123705863954589) (lf 5973352521) (lf 13282128667113555558440) (lf 9664503824)) (node (lf 90068884478223274941366282) (lf 53331750412365) (lf 16712114361) (lf 16241279011))) (node (node (node (lf 113260302041231) (lf 15704342629) (lf 113260302041231) (lf 113260302041231)) (lf 7852171285) (lf 123709622509769) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 103916332548268) (lf 12986944728738600452128) (lf 3391851)) (node (lf 1482925) (lf 50033081278475) (lf 129758144512202) (lf 15033171992)) (node (lf 7315365933) (lf 123709085524113) (lf 2040033) (lf 12214362166))) (node (node (lf 1728661) (lf 1396146674501730326) (lf 990912328639266970) (lf 3162443)) (node (lf 10551960966121102983182) (lf 811075) (lf 106994141370980030466244642) (lf 3539315)) (node (lf 127005875314855) (lf 6241755211) (lf 7315529777) (lf 123155772080156)) (node (lf 25841409253391) (lf 14698586323) (lf 3211535) (lf 12483076154)))) (node (node (node (node (lf 5033287691) (lf 15369617486) (lf 5033287691) (lf 5033287691)) (lf 401425) (lf 16443482325) (lf 3309863)) (node (lf 14429905047) (lf 33539064487963) (lf 123709890977997) (lf 3359067)) (node (lf 53328528793617) (lf 98531217821732469624815622) (lf 1612345298024710182) (lf 3539327)) (node (lf 12416524425) (lf 12322848423588720623630) (lf 133605831098546) (lf 133051511095326))) (node (node (node (lf 43433863536651) (lf 126458467762266) (lf 43433863536651) (lf 43433863536651)) (lf 16308936883) (lf 118761685827734) (lf 3424567)) (node (lf 10671595675) (lf 1548349) (lf 6376087631) (lf 3342691)) (node (lf 123156108132496) (lf 14564270279) (lf 1117020815994978472) (lf 133050571571216)) (node (lf 129205167038635) (lf 6510223439) (lf 16711884985) (lf 11677491246))) (node (node (node (lf 114908697059469) (lf 2031717) (lf 114908697059469) (lf 114908697059469)) (lf 12685090997) (lf 1794139) (lf 3506497)) (node (lf 121508719763613) (lf 4094107697) (lf 15101305049) (lf 3539307)) (node (lf 1368103) (lf 99740291179273090748661770) (lf 1062978719843958954) (lf 15704342552)) (node (lf 11611234445) (lf 1728595) (lf 3195139) (lf 123157516910646))) (node (node (lf 1466523) (lf 101167352135846) (lf 120410617757850) (lf 3359055)) (node (lf 88521357615247) (lf 1745097) (lf 133056612303075) (lf 3252619)) (node (lf 126456052383911) (lf 7315628109) (lf 202317387923504) (lf 128653330300956)) (node (lf 1360112928808026126) (lf 16309215443) (lf 3293467) (lf 133053390143546))))) (node (node (node (node (node (lf 548875) (lf 15033172035) (lf 548875) (lf 548875)) (lf 96768768688270) (lf 6241853525) (lf 3440927)) (node (lf 116560313417877) (lf 1515577) (lf 53332555816989) (lf 3539279)) (node (lf 87971601793166) (lf 125358554317000) (lf 958565) (lf 3391869)) (node (lf 7046766631) (lf 14832771277) (lf 64329148424243) (lf 100066161770526))) (node (node (node (lf 94568470151309) (lf 119861129461846) (lf 94568470151309) (lf 94568470151309)) (lf 32439284441139) (lf 48934106488855) (lf 3359023)) (node (lf 17044376608779) (lf 1414163272302936090) (lf 123709890863261) (lf 3342685)) (node (lf 53328528777233) (lf 117661570236615) (lf 127558852821190) (lf 100065222246416)) (node (lf 58827026571307) (lf 113813078204559) (lf 136905641320661) (lf 13825064995))) (node (node (node (lf 81605370651179753903570950) (lf 15369764960) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1482805) (lf 53332287348761) (lf 3326265)) (node (lf 120409073885339) (lf 4094124085) (lf 1843297) (lf 3506535)) (node (lf 811043) (lf 14027399305) (lf 1630362445917470794) (lf 11677319192)) (node (lf 1417261) (lf 6510223377) (lf 7852499005) (lf 11677769774))) (node (node (node (lf 7674566190327676371080) (lf 133056611369066) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1499191) (lf 12765570287955625000986) (lf 3227973)) (node (lf 1302559) (lf 175925887434784) (lf 15101272225) (lf 3482023)) (node (lf 56628003266567) (lf 129207314800843) (lf 7315742765) (lf 95667980976156)) (node (lf 12684992653) (lf 12470404365078758056002) (lf 3326211) (lf 133053121708086)))) (node (node (node (node (lf 4764852231) (lf 15704342595) (lf 4764852231) (lf 4764852231)) (lf 3288719405) (lf 7852433429) (lf 3178789)) (node (lf 47832447000599) (lf 3825639449) (lf 6510321749) (lf 3408215)) (node (lf 18144022470681) (lf 56630687899719) (lf 2007269) (lf 3539325)) (node (lf 11879653543) (lf 8707854109071898132620) (lf 1666395641519685682) (lf 117658348077086))) (node (node (node (lf 17043571204107) (lf 126458199326806) (lf 17043571204107) (lf 17043571204107)) (lf 11289668611578937106466) (lf 12617996333166656798742) (lf 3506479)) (node (lf 32437673615371) (lf 102816351084699) (lf 995415378645057692) (lf 3440993)) (node (lf 6509830169) (lf 5436416071) (lf 1908841) (lf 117657408552976)) (node (lf 58827026554891) (lf 114363102445710) (lf 1117027413064843444) (lf 1876003))) (node (node (node (lf 113811198713999) (lf 16644833376) (lf 113811198713999) (lf 113811198713999)) (lf 3825639445) (lf 12691792317210304249880) (lf 3473723)) (node (lf 14698373275) (lf 499741) (lf 53332287299617) (lf 3309929)) (node (lf 1417385) (lf 58829174317131) (lf 130307900334283) (lf 13825064984)) (node (lf 4094042157) (lf 114912858284177) (lf 208914994659388) (lf 133052584837166))) (node (node (lf 7674638256168252833928) (lf 30239992635415) (lf 121510733373595) (lf 3162439)) (node (lf 17044242358287) (lf 581699) (lf 63229100089443) (lf 3424627)) (node (lf 88859811120682653817520134) (lf 128657491869899) (lf 130307430383788) (lf 113260167282716)) (node (lf 26941189349415) (lf 133605092925651) (lf 3514795) (lf 117660227125306)))) (node (node (node (node (lf 13423149193) (lf 119860592590926) (lf 13423149193) (lf 13423149193)) (lf 3288719377) (lf 14832836821) (lf 3309861)) (node (lf 47832446984199) (lf 136901614297257) (lf 6510321693) (lf 3539287)) (node (lf 2214846489) (lf 56630687883271) (lf 1612345848116297798) (lf 3441023)) (node (lf 12416589993) (lf 44535523106831) (lf 134156727894226) (lf 15369224222))) (node (node (node (lf 43433863553039) (lf 123159932829786) (lf 43433863553039) (lf 43433863553039)) (lf 12282405043) (lf 118211661586583) (lf 3309875)) (node (lf 10404224882845128286218) (lf 103366643761306) (lf 6510338127) (lf 3539297)) (node (lf 123705863954577) (lf 7047094345) (lf 136904835915977) (lf 15369109520)) (node (lf 90068884532266470469812234) (lf 5436465229) (lf 136905641238713) (lf 2031651))) (node (node (node (lf 113261375783055) (lf 15705350250) (lf 113261375783055) (lf 113261375783055)) (lf 12416622771) (lf 136904298930391) (lf 3375425)) (node (lf 85837127663781805736280076) (lf 103916332548252) (lf 12986944728738332016672) (lf 3441003)) (node (lf 1876141) (lf 58829174300683) (lf 129758144512170) (lf 827416)) (node (lf 7315234829) (lf 1008921229322191048) (lf 2031840) (lf 113261912113206))) (node (node (lf 1269911) (lf 1396146124410372118) (lf 120960977617050) (lf 3195211)) (node (lf 10551960966121102950414) (lf 630857) (lf 133606435250403) (lf 3277173)) (node (lf 127005875364007) (lf 6241787981) (lf 7047094321) (lf 10469810204)) (node (lf 1360113478899417126) (lf 16309199059) (lf 3244303) (lf 15369453626)))) (node (node (node (node (lf 2885902347) (lf 126457662455886) (lf 2885902347) (lf 2885902347)) (lf 97318524526737) (lf 9003002018649834406036) (lf 3162411)) (node (lf 118209782210711) (lf 33539064422427) (lf 123709890977949) (lf 3391835)) (node (lf 6509830175) (lf 118211393167559) (lf 128108608643271) (lf 9663873040)) (node (lf 15637881001) (lf 12322848423588720590862) (lf 2007157) (lf 16644292638))) (node (node (node (lf 25840603750407) (lf 128657491050586) (lf 25840603750407) (lf 25840603750407)) (lf 12550856883) (lf 118211594469526) (lf 3473719)) (node (lf 102815008792731) (lf 4094124085) (lf 6376087583) (lf 3359079)) (node (lf 123156108116112) (lf 15638012103) (lf 1925227) (lf 16644177936)) (node (lf 129205167055019) (lf 53331750412305) (lf 136904835801273) (lf 113261375242286))) (node (node (node (lf 88520417992841) (lf 2031845) (lf 88520417992841) (lf 88520417992841)) (lf 16443187381) (lf 51133398278219) (lf 3522881)) (node (lf 8117288054694580748428) (lf 4094107681) (lf 15101305041) (lf 3285391)) (node (lf 30239724216359) (lf 99740291233316286277107722) (lf 129207784521898) (lf 16241279000)) (node (lf 15906218155) (lf 50033618231379) (lf 3227907) (lf 12214640694))) (node (node (lf 1728667) (lf 101167352135830) (lf 1810525) (lf 3408207)) (node (lf 88521357582479) (lf 1876169) (lf 1876069) (lf 3449251)) (node (lf 126456052433063) (lf 14027432139) (lf 202317119488048) (lf 133051376877596)) (node (lf 97318524510375) (lf 16309248211) (lf 3326235) (lf 16644522042))))) (node (node (node (node (node (lf 1161964990027087878) (lf 827459) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 96768768655502) (lf 7852466261) (lf 3473695)) (node (lf 1237015) (lf 3825655861) (lf 6241869909) (lf 3277139)) (node (lf 87971601760398) (lf 1630279) (lf 1876195) (lf 3416479)) (node (lf 3825606697) (lf 15906513101) (lf 63228563054643) (lf 102265185058846))) (node (node (node (lf 112161729937549) (lf 123159664394326) (lf 112161729937549) (lf 112161729937549)) (lf 63225610018867) (lf 47834326425623) (lf 3408175)) (node (lf 32437673631771) (lf 1414162721943142426) (lf 1008927827197329612) (lf 3318163)) (node (lf 6509830173) (lf 126457663258823) (lf 127558852821158) (lf 102264245534736)) (node (lf 58827831877675) (lf 114363102478534) (lf 136905641320629) (lf 14362001443))) (node (node (node (lf 81605370723237347941498886) (lf 126458870415456) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3825639475) (lf 53332287332377) (lf 3359035)) (node (lf 12550660251) (lf 4094124061) (lf 53332555800657) (lf 3539303)) (node (lf 368681) (lf 15638143177) (lf 1630362445917470762) (lf 12214255640)) (node (lf 3288703019) (lf 123709085573325) (lf 7315628093) (lf 15369355310))) (node (node (node (lf 7674638247921714299016) (lf 16644915306) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772796967) (lf 12765570287955624935450) (lf 3260741)) (node (lf 18144022454295) (lf 175925887369248) (lf 15101206689) (lf 3506545)) (node (lf 56628540137479) (lf 119860593524939) (lf 893005) (lf 100066027552796)) (node (lf 15906349229) (lf 12470512451469814947906) (lf 3350935) (lf 16644489270)))) (node (node (node (node (lf 2617434119) (lf 16241279043) (lf 2617434119) (lf 2617434119)) (lf 3288719401) (lf 14564368595) (lf 3195173)) (node (lf 30238650327047) (lf 3825541145) (lf 53332555767837) (lf 3424599)) (node (lf 2214846493) (lf 56630687948871) (lf 1892455) (lf 3359103)) (node (lf 12416524455) (lf 1695823) (lf 1666395090623021106) (lf 119857371365406))) (node (node (node (lf 25839664226311) (lf 128657222615126) (lf 25839664226311) (lf 25839664226311)) (lf 11289920813158069854242) (lf 12617996332616565440534) (lf 3522863)) (node (lf 50029859659787) (lf 846779546229620890) (lf 1008927826794610844) (lf 3473761)) (node (lf 6509830161) (lf 5973286983) (lf 7047274569) (lf 119856431841296)) (node (lf 58827831861259) (lf 113813011087502) (lf 16712114409) (lf 15435874339))) (node (node (node (lf 113811198828687) (lf 15435874405) (lf 113811198828687) (lf 113811198828687)) (lf 7852204085) (lf 123709622509781) (lf 3506491)) (node (lf 1286173) (lf 103916399665309) (lf 12986944728738600517712) (lf 3342697)) (node (lf 1482921) (lf 58829979623499) (lf 130307900137643) (lf 14362001432)) (node (lf 3288702989) (lf 123709085573265) (lf 208914457788476) (lf 16644423726))) (node (node (lf 1237141) (lf 1396146674501828646) (lf 120410684874907) (lf 3211591)) (node (lf 10551681742394114621454) (lf 614467) (lf 106993846205060452603936802) (lf 3473779)) (node (lf 100617059377319) (lf 1679437) (lf 7315726417) (lf 117658213859356)) (node (lf 26941189349391) (lf 14430150867) (lf 3547567) (lf 119859250413626)))) (node (node (node (node (lf 1812062219) (lf 123159127523406) (lf 1812062219) (lf 1812062219)) (lf 401453) (lf 16443449557) (lf 3326245)) (node (lf 12282224791) (lf 136351858458792) (lf 105180088500219139439820828) (lf 3178841)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 1612345848116297766) (lf 3473791)) (node (lf 11879653513) (lf 43435743043599) (lf 134156727894194) (lf 126454441230366))) (node (node (node (lf 25840603750411) (lf 14630559834) (lf 25840603750411) (lf 25840603750411)) (lf 12550840499) (lf 118761685926086) (lf 3359031)) (node (lf 10404368998033204142090) (lf 846779546229620890) (lf 6510338079) (lf 3162467)) (node (lf 123705863938193) (lf 7047159881) (lf 136904835915945) (lf 126453501706256)) (node (lf 102816082665643) (lf 53331750412361) (lf 16712016089) (lf 100067235512366))) (node (node (node (lf 1187857) (lf 16241279077) (lf 1187857) (lf 1187857)) (lf 12685058227) (lf 136903762043081) (lf 3408193)) (node (lf 121508719730843) (lf 103916332482716) (lf 12986944727638820388896) (lf 3457387)) (node (lf 1876149) (lf 58829979607051) (lf 1062978719843958954) (lf 1875992)) (node (lf 11879686315) (lf 941365585509941392) (lf 3162371) (lf 117659958689846))) (node (node (lf 1466519) (lf 101717107859607) (lf 120960977551514) (lf 3244363)) (node (lf 10551960965571011592206) (lf 11953940565911115726914) (lf 128658297356515) (lf 3309941)) (node (lf 100067236446375) (lf 7315529805) (lf 202317388120144) (lf 15369207836)) (node (lf 1360113478899417102) (lf 133605361377491) (lf 3244315) (lf 126456320278586)))) (node (node (node (node (lf 5033385995) (lf 128656685744206) (lf 5033385995) (lf 5033385995)) (lf 97318524493969) (lf 1761367) (lf 3244331)) (node (lf 31337759301653) (lf 32439015923739) (lf 121510733455517) (lf 3440987)) (node (lf 2214830105) (lf 127007486189767) (lf 128108608643239) (lf 85771570872336)) (node (lf 8560118009301034123400) (lf 12322848423038629232654) (lf 7852679253) (lf 11677319203))) (node (node (node (lf 43432789794823) (lf 133055537627226) (lf 43432789794823) (lf 43432789794823)) (lf 133603213631667) (lf 1777753) (lf 3506487)) (node (lf 120407194837147) (lf 4094124077) (lf 6376054863) (lf 3408231)) (node (lf 319523) (lf 13490512009) (lf 59930565173323) (lf 10469212184)) (node (lf 102266259734699) (lf 5436465169) (lf 1121530463204868280) (lf 117659421818926))) (node (node (node (lf 114909770817679) (lf 128658296356966) (lf 114909770817679) (lf 114909770817679)) (lf 12685058197) (lf 51133398278171) (lf 3547567)) (node (lf 8117414157133615939732) (lf 4094042145) (lf 15101304993) (lf 3375473)) (node (lf 56628003282983) (lf 120410416455883) (lf 1941613) (lf 2031640)) (node (lf 12685025453) (lf 63227757764691) (lf 3260675) (lf 15369420854))) (node (node (lf 1728691) (lf 828762948696850582) (lf 53332555817045) (lf 3440975)) (node (lf 87421577519247) (lf 1745101) (lf 827491) (lf 3187075)) (node (lf 1384489) (lf 14832738507) (lf 1990771) (lf 16644276252)) (node (lf 96218744414351) (lf 1744981) (lf 3490077) (lf 13825065027))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8a435c3f7086d 0xe62436c21b0426 0xc12437c3bb096a 0xce41d548718682) (w 0x86c39e4873875e 0x21de01881f690eb 0x180235ec7110d79 0x21e632a86018e22)) (q (w 0x1bf4314487b81e2 0x21f638886548c53 0xaca43fc0b101e1 0xf241d5488180ea) (w 0x1972442c04d1107 0x221e174865d8bde 0x182417485ed0cb5 0x222e05182b29113))) (q (q (w 0x1fc2446c21b05d1 0x13d4292488f8162 0x224e38886249123 0x225608e84b709a9) (w 0x225e41d80b10fed 0x174244cc6010d51 0x22762f6889b8e32 0x228607a889f8c12)) (q (w 0x228e2f8870f0ba1 0x2252452c7110d51 0x1c4438748a79132 0x22ae2e888a98d52) (w 0x1c4432348ad89aa 0x22be1e287208c8f 0x146c361c5eb0d85 0x22ce0c7827c9163)))) (q (q (q (w 0x5da453c8a701e1 0x21f431248b58482 0x22de1b284708c4b 0x11c245cc1930a75) (w 0xdf443848bb87ee 0x1b7a45fc3ad117b 0x230e38788c18e22 0x23161e483cd0609)) (q (w 0x231e1d788730651 0x822305c5ef0c15 0x58c0fa48c9837a 0x233611f82b09197) (w 0x1dfa467c21305d1 0x1b9430348d18582 0xa2c3af48d38c56 0x1d4246bc7e711ab))) (q (q (w 0x1d408248d98116 0x6340bd48db820e 0x13c46ec2050412 0x2386043827c91bf) (w 0x238e28d815b0505 0x239625884b31049 0x20d2473c0c908e9 0x239647288270972)) (q (w 0xeba474c0b101e5 0x67413d48bf917e 0x1e3a475c1730a52 0x1e42476c4b1096e) (w 0x23be4768835097a 0x1cc2478c1ab03ed 0xeb2479c11d0232 0x4d408348f5879e))))) (q (q (q (q (w 0x18c637f863091ef 0x8be0a5822f0c1a 0xb8a47cc09d0211 0x9742d648fb8586) (w 0xce41a0843a91fb 0x222e15d888a91ff 0x240608b808901e9 0x1dea481c6470ca9)) (q (w 0x24163b8876d06ca 0x149a45ec40f1179 0x21e407a490782ea 0x1c1c355490985ce) (w 0x13c082490b8e0a 0x1edc02787d4921b 0x244635986b0921f 0x245626989138cb6))) (q (q (w 0x1a0a48bc6e50d01 0x246631686838d66 0x134a2f4c5e90c75 0x1c1c32b491b9132) (w 0x12e43c7491d8e0a 0x2486388869a923f 0x1c1c32449238d52 0x1fba493c603124b)) (q (w 0x1c0a494c0c10186 0x179c335492b9242 0xc12496c61705ee 0xc8c1d3492f8796) (w 0x24be24d892e9263 0x2052499c7150ba1 0x18aa49ac7c1009e 0x19640fc89378bd6)))) (q (q (q (w 0x12d425f88269273 0x205c02787c29277 0x204c02787be927b 0x1f0a49fc93d0966) (w 0xc124a0c7bf0966 0x13044094943878e 0x12fc3c649458f16 0x18da4a2c9450986)) (q (w 0x251e32a86378e22 0x88c151494984e6 0x25362f6863e9297 0x18144a7c6fd0d1d) (w 0x254e388868a92a3 0x9d2302c5e90c09 0x1c5a4a6c609129a 0x18ae2e8862b0dca))) (q (q (w 0x17bc317495583f2 0x255e0ba82828c5f 0x18224acc7070e09 0x13c10245ed8bda) (w 0x8c42f086328c13 0x20ac0ac45e18c26 0x256e33082f68c67 0x179e0a585e70c2d)) (q (w 0x93617b824d0cd6 0x185e26084b30f21 0x141c4aec50d0b2d 0x258644986a892bf) (w 0x1fb24b1c91305cd 0x10e24b2c7f10966 0x6f42ac496787f2 0x25ae027810892d3)))))) (q (q (q (q (q (w 0xa8c31cc9250c71 0x242c26b496d84ea 0x25c627a855492df 0x40a4b9c93905cd) (w 0x25de04b89758192 0x19ea4bcc4b309a5 0x25f6354897b8e22 0x1c1c34e497f873a)) (q (w 0x166a346c68d1303 0xc741d6498389ea 0x261e2c3851a930b 0x18ea4c4c9170c0d) (w 0x13043df46298c52 0x1441d6463b8f06 0x1e54260882a9317 0x247e48f878c931b))) (q (q (w 0x247c26084bd1049 0x263e0ba8528923f 0x1c3a4c8c1750411 0x21f62e882e710fa) (w 0xb343b24993859a 0x265e166877a932b 0x26663ce84bd1081 0x266e3ce84c31045)) (q (w 0x26763ce84c11065 0x1e324cfc88901e9 0x185e30b8827096e 0x268642384b70f2d) (w 0x1e6c4d1c4ed0f31 0x269e2768848934b 0x26964d284b71096 0x26a63ca84b71089)))) (q (q (q (w 0x26ae3b980a91069 0x26b6283850d0b29 0x26be0fc88d301e9 0xd840dc856b0aad) (w 0x1c6635987189363 0x1b8a4d9c23d04f9 0x122c41a49b58bd6 0x79c2ac49b78ee6)) (q (w 0xbfc1ec49b983b2 0x1c4436849bb85f6 0x84449c82e8937b 0x26fe1ed847a9273) (w 0x1bf437649c18692 0x270e1be836a8ddb 0xda24e2c8c10da1 0x271e23a847b06fe))) (q (q (w 0x1cba4e4c23d0565 0x24d402581631272 0xac25a84b1102a 0x173448e82e49397) (w 0x1f640b1883a939b 0x27460b18938939f 0x15144e9c9bd0e05 0x275e1d883ac93ab)) (q (w 0x276612a825b0565 0x276e17289030545 0x1fb24eec12d0e9d 0x18a40fd49df8572) (w 0x205c25d883493c3 0x279637f85d693c7 0x279e0a580070c1a 0x1c9a0d2c1a5035a))))) (q (q (q (q (w 0x6b63f587870096 0x146a375c7070dd5 0xa2c3a749e982b6 0x7dc31282e693d7) (w 0x27be10882c313db 0x175e2ec85d7000d 0x17662f886d10a8d 0x9d2368c9590dc1)) (q (w 0x8ac31cc2a10c72 0x75c0e146e19096 0x240e48182a493e3 0x27ce3fe81ab0f9d) (w 0x27d63ed84b50fa9 0x20524fbc0cb08e9 0x278e4f184b1096a 0x7ea4fcc22b054d))) (q (q (w 0x17bc32849fb82c6 0x125416385cc8bdf 0x27fe1b2855293fb 0x280613980870211) (w 0x13e2501c1630a35 0x191c38144f98a0e 0x281e1b283ae940b 0x282640b84b31025)) (q (w 0x282e49d88e506ca 0x1962460c8c10cf5 0x12dc3c545eb8bd6 0x130c3c84a0d896a) (w 0xd94506ca0d102e 0xb044ed4a0f91de 0x284e0de82049423 0x28422f5c5eb0dc5)))) (q (q (q (w 0x12dc3a946e38456 0xac0fb4a118e82 0x1f6c25b8784942b 0x2866115858e942f) (w 0x282250dc28b0ea5 0xfe423d4a099276 0x1e40814a1d819a 0x28864a38270943f)) (q (w 0x12dc3c14a2385ca 0x33423a4a258f86 0x212425b8798944f 0x1b5e37286d69453) (w 0x27e42a58a2b8c9a 0x28b642587f10356 0x28be0ec81df0409 0xa8a518c18d0409))) (q (q (w 0x28ac1524a338456 0x1c1c3694a358a92 0xa9451585468da7 0x28de276854a9457) (w 0x1fc251cc5ef0541 0x31c51dc7ef0962 0x12c441d4a3d8192 0x12c441e4a3f908e)) (q (w 0x1bfc3394a419092 0xbdc1ac86610ce7 0x291604687529487 0x24ba523c0c91081) (w 0xd9423d492f8932 0xcfc19e819e9493 0x29362b085ce9497 0x10e418e844f0609))))))) (q (q (q (q (q (q (w 0xcec1934a4f887a 0x10ea528c43d0872 0x11ea529c453063a 0x15842bd4a5587ee) (w 0x296637e86c094af 0x5e252dc4e50205 0xc8c1d748b39166 0x297e24d847694bb)) (q (w 0x11c2530c49b0609 0x10541824a638936 0xe1447f843914cb 0x299e02783aa91ff) (w 0x11d2534c31d074d 0x3240844a6b86fe 0x29be03a847494db 0x10ea538c1530441))) (q (q (w 0x114c18248bd917a 0x53414b4a73889e 0x29de539843a94eb 0x298253cc4110609) (w 0xe8421b4a7b8932 0x27564ea85ce94fb 0x250a53fc6d70a91 0x13c1d749438796)) (q (w 0x22ce45982829503 0x25c541c10300f6 0x206c25d8838950b 0x17c438185ce950f) (w 0x1c4f286608be3 0x8944f3466185ee 0x2a2613085ac93cb 0x2a2e41184bb1081)))) (q (q (q (w 0xa0a515c1ab1455 0x8fc15c4a8d847e 0x2a46496814a951f 0x2a4e3df84b90f81) (w 0x13da54ac1350209 0x12d43e144f78a0e 0xcec1924a978f7a 0x258e4b184d09533)) (q (w 0x12a625482ff0955 0x1b9a255c3c509a9 0xfdc21c46e78d66 0x2a7620d85949537) (w 0xe9a54fc3f108ea 0x251c1744aa186ca 0xc43924aa384e2 0x17862f0814a954b))) (q (q (w 0x11f4078889909a1 0xfdc52a84710146 0x29ae535847a954f 0x2aa6260808b01e1) (w 0x13e2555c23f0b35 0x1c1c3014aad8a46 0x2ac645584d0955f 0x118c559c9810e25)) (q (w 0x12c42418ab58ba2 0xd2c1a98660956f 0x2aee1b484709573 0xaca55ec2cd05c9) (w 0x17c434d4abf8196 0x15842a245f188c6 0xcfe19f80148d37 0x2abc34e419b8336))))) (q (q (q (q (w 0x2b061ee8660955f 0x146c28a853102d1 0x96413082b082d3 0x2b1609888da9587) (w 0x2b1e18283eb06cd 0x119a564c3230879 0x28c41044acb8906 0x179432986789463)) (q (w 0x1ac2566c00706b6 0x8642bc46e78dce 0x1a9c30a814b0a62 0x94416582f70cd2) (w 0x1c0c2e485cf080e 0x8fc2cb4acf8dbe 0x2b4e12782e495a3 0x25c0844ad58592))) (q (q (w 0x32404c810895af 0x28943df804b15b3 0x173a56dc4c50966 0x172a56ec4d305be) (w 0x15da56ac2c915aa 0x41256fc52f0786 0x62c1744ae1817a 0x1b7c32a82190af2)) (q (w 0x12c456d87c095c7 0x123456784d115b7 0x1b2c334853305ee 0x183c30a87010d4e) (w 0xb9c12582cb0296 0xf0c3de872305d2 0x15ec1dd83c1078a 0x1f143cf87bb0af2)))) (q (q (q (w 0x2b8c36f86a90caa 0x52c203892c95cb 0x1e7c3dd8ae309a2 0xf0c1e086a90f8a) (w 0x1e0c0258ae0925b 0x1722570c10b023a 0x1c8c56d8703125a 0x24b61dd87bd078a)) (q (w 0x4c456dc0bf0209 0x1f04025899515c7 0x12c45128a970b9e 0xb242e74995898a) (w 0x21b44ca84d3125a 0x24b638186a915ca 0x1d124cac5a50a75 0x45c3a24a978112))) (q (q (w 0x13544be839895cb 0x2ba615d82b495cf 0x1352575c3bb0aed 0x1c3c38886a90776) (w 0x13cc28a4aed8ba2 0x38c3b24aef8d72 0x174438c869295e3 0x21fa579c42d0e33)) (q (w 0x1c4c2e84af5913e 0x2be624a8ab095ef 0x1e0a57dc4831561 0x1c1c3894afd95ca) (w 0x2bfe2e887058e0a 0x19ac17b4b018b92 0x2c0e09687448cd7 0x1a82582c09b0871)))))) (q (q (q (q (q (w 0x1dc21c489d913a 0x16942288599160f 0x2c2e38b85d09613 0x2c243e74b0d8dca) (w 0x24c08e88a09613 0xac1ec804b0f06 0x1edc3df82ff098a 0x16642e987c30482)) (q (w 0xca41d383af0b4a 0x2c265848a930f9e 0x15ea587c10b0205 0x1aa436f870315ba) (w 0x120c2e8870f0e22 0x2b7625d855f0776 0x120c38788a5099d 0x11143a248a58ba2))) (q (q (w 0x2c4e2e987c29623 0x1acc3494add95ba 0x2bce0498af28d27 0x1c162e887050b9d) (w 0x2c243de8add0f9d 0x17bc38d4add8f82 0x1662584c5d1054e 0x11ec238841b00f6)) (q (w 0x16943e74add95ba 0x2b742a68b158b2a 0x1ad432e8abc8a9b 0x2c5e081878295bb) (w 0x190258cc10b0209 0x9c438d86418cbe 0x4b45584b1b8ba2 0x2c7e58887be963b)))) (q (q (q (w 0x1ee2590c2c70545 0x22d42934b238562 0x13d40a68995116b 0x166c3e382ff0ada) (w 0x15362a684f50b2a 0x1c8a193c327086d 0x164085820b00d2 0x44457840598056)) (q (w 0x12c3c1807b00e2 0x173c1e282bb0e46 0x1c443548703099e 0x26562e88ab10e1e) (w 0x1b7c578cadf159d 0x17444ca870f0e22 0x1f243e2879f0f76 0x1c8c0258782932b))) (q (q (w 0x26564ca83aa964b 0x1aa436f8af1099d 0x1eec2e8870f0e22 0xeec3e487c50f3e) (w 0x26564ca8af18f7a 0x2652593c329074d 0x9f24cac4830962 0x1c1c57b4b298136)) (q (w 0x2cb62ce8b009657 0xdbc2af89950b32 0xe2c1c383890702 0x153418284830962) (w 0xeec2bd49958f8e 0x2cc612181be965f 0x1f0c599c5d30f9d 0x5e413d4995932a))))) (q (q (q (q (w 0x265423887c0966b 0x153418283890702 0x2cc42ae49958f8e 0x15ac4ca84f50b36) (w 0x1f1c2a683050702 0x2bc41fd8b268a9b 0x9f24cac54d0abe 0x2cde2d98af180f2)) (q (w 0x2c8e15d82c31645 0x265259ccb0309a5 0x12c41b783870906 0x164c5918704932b) (w 0x15b424181dd0aba 0x15342af87c7132a 0xc124cac7c30962 0x1f1c1c08b2387ea))) (q (q (w 0xe724cac9950a9a 0x19fc26a857b00b2 0x1c4437e86a90dbe 0x12cc214868b0d1e) (w 0x3c202ccb110776 0xf6c02c467f8126 0xe2c59387bd061e 0xc143e18381070e)) (q (w 0xfdc3df87c707e2 0x1f242a689950f82 0x174202cc5d30abe 0x1643e7468f9186) (w 0x15ac0df855c80b3 0x1f02461c3050702 0x1fc2cb499587fa 0x199633282f69677)))) (q (q (q (w 0x120c258855f1659 0x165c03f854c965b 0x2c4c02c84f5165a 0x14924cac54d132a) (w 0x22e42954b2d864a 0x2cac32448b98a4a 0xaca595c2a50c93 0x1fc2cb85ad04c2)) (q (w 0x13d42a688c300fa 0xfd44ca80590f8e 0xb0c15040598a9a 0x16642d884388a9b) (w 0x2bf2461c2410136 0xf141d587230096 0x1c4435484cf0762 0x120c55885d10e1e))) (q (q (w 0x1e0a4cac3610962 0x1c8c015804b1142 0xec41e284cd0756 0x2bf604c8afc967b) (w 0x1c443548b3d09a6 0x12c424185d10e1e 0x10fc21c808706c2 0x22ac2674995932a)) (q (w 0xeec25888a4967b 0x2654193843f0f7a 0x2a9a452c7c7060a 0x44421f87b7152e) (w 0x1e0c51284391186 0x1d9426280c900ea 0x29ac1b184710942 0x1f1c18288a50f82)))))))) (q (q (q (q (q (q (q (w 0x2c415348a59626 0x1aa457284d2854f 0x230e2e8870f0e22 0x1c4409786a912f1) (w 0xec41e4870f0e46 0x12cc1b08b270ba2 0x59c55c49798f7e 0x1a9c35c84f30a36)) (q (w 0x110c22082f70cd2 0x1b0434084cf10de 0x1c4437e86e50d52 0x12cc38787150e2e) (w 0x26562e883bb061e 0x1e7c3dd89790f7a 0xc141b7853d0f8a 0x12cc3db87c90f8e))) (q (q (w 0x133a54bc4830f7e 0x1c3c38886a91622 0x1ef41dd85d10966 0x11c423e8385164e) (w 0x12cc54b87c106c6 0x2a5e3df87c7060a 0x2c4a553c361164d 0x2a5e452857f152e)) (q (w 0x146a531c36314c5 0x186c27981690016 0xbdc33486a70d72 0x133c1ce84430882) (w 0x1b9435486c10d02 0x1c5438b87110dfa 0x1f143cf87bb0e1e 0x5a61dd830f0966)))) (q (q (q (w 0x178c29786a715dd 0xd4c00480071582 0x21bc1ce8429085a 0x1c44362867b0d16) (w 0x133c35886a90d66 0x2c441dd830f0966 0x1e7c3dd89790f7a 0xdbc29e857f0f8a)) (q (w 0x19ee24187bf0f92 0x5a43df84b30ba1 0x11f41c28b270f7a 0x19ec3e0836308e2) (w 0xc141b7853d0afe 0x1f2445287bf0f8e 0x5a65898a9704ca 0x1e7c3dd89950f6d))) (q (q (w 0x2c4233467b8f8a 0x19a633482f68d17 0x1652358c4bd0ba1 0x9642d646c589d6) (w 0x1f3a452c5950b36 0x444268416982d2 0x4740978b2492f3 0x25fe4bf84d4932b)) (q (w 0x1a8254bc451160d 0x2b843b246a18d66 0x134c2a681270f72 0x1c4432f86a90ca2) (w 0x120c2e8870f0e36 0x2a4c59383b107b2 0x19ea570c7c308b6 0x1ef4187886f0696))))) (q (q (q (q (w 0x15343dc823f15c2 0x14f42bf85590342 0x1f0c241822300b2 0x1a0438d865f0ca2) (w 0x1efc2e887170dca 0x153622d8a930f92 0xf0428a856f159d 0x2ac426984430842)) (q (w 0x1b0438787110d52 0x2c0c2e887150dfa 0x1a742a6834908c6 0x120c2e887130e0e) (w 0x1f143cf87bb0f86 0x1efc22d8a9305fe 0x13ac54b85d30f92 0x5a42d285990b2a))) (q (q (w 0x194620a84708a9b 0x28c1568b090f71 0x88c2ac847b0342 0x21bc58686808cbf) (w 0xd241b287bd061e 0x12cc2d285990cbe 0x174c3e18a970f7e 0x1f2402c854d0f82)) (q (w 0x5a60b485a50b32 0xc9a2a6c09304e1 0x2b74268465f889e 0x1a761b385528cf7) (w 0xeaa360c6490545 0x5a43e746fd932a 0x1ac445484d282d3 0x2acc23246b18906)))) (q (q (q (w 0x126445b47078ba2 0x1c46187886e8e1f 0x2c52389c323086d 0x2cb238ac16909ea) (w 0x1f3c2d885af160e 0x1732454c59b0b2a 0xd844544a93940a 0x154c3e38715060a)) (q (w 0x5a602c816909ea 0x10ec34083070739 0x228438b80870dca 0xa2c17446818ba2) (w 0x16ae28685aa8dcb 0x16b238ac50d11f9 0x142429c45ad8a1a 0x14ee284853a8a73))) (q (q (w 0x2a222b6c50b0ad9 0x5040d947178836 0xc6e176831a8367 0xd6a1aec2ef06b9) (w 0xbbc1ac435b85de 0x6d60a081b486b3 0x168a299c5010a65 0x50c11845a38a0a)) (q (w 0x8b60a1822c8463 0xf921f4c2f107d1 0xbc41f343e585e2 0x6c60a081b087cf) (w 0x5aa0b6c13f02d9 0xbb418c416b827e 0xc5e17683168633 0x13ba278c14509e1)))))) (q (q (q (q (q (w 0x51427944ef828a 0x22a625b890089e7 0x21fa47ec93f0c2d 0x12c4565487f897a) (w 0x8be0a1822e9203 0x23b249fc2ef1599 0x5040d248ed9396 0x272e1778ab8834b)) (q (w 0x2bea544c4b515cd 0xbc45604a978962 0x229e25b88a69567 0x1a358c4b70d61) (w 0x179400345e38bc6 0x176e2ed80068bcb 0x1a2eec5dd000d 0x18340a540078bbe))) (q (q (w 0x1836307814a8bbf 0x52a307c6110295 0x18540a546118c26 0x184e33182f68297) (w 0x174217bc66705ed 0x1acc2ff45d18e36 0x185637f86b68bff 0x1862331c6ff0cd9)) (q (w 0x1bfc30e46198dfe 0x199e38086748c3b 0x18322edc7010bb5 0x1c04309460d8e02) (w 0x177637d85dc8c27 0x1992307c6fb0c1d 0x1b7400346658df6 0x184636e8610800f)))) (q (q (q (w 0x17ea17bc6dd05ed 0x1a9c2f145fb8d4e 0x19a635386688bc7 0x188a2fec6530bf9) (w 0x194c32246238ca6 0x179632985e48c8b 0x13ba278c2f309e1 0xbcc27944ef85e6)) (q (w 0x13c627f84f089e7 0x13ca277c4ff09dd 0x141c27d44f389fe 0x194e286871689f7) (w 0x19fa336c93b11f9 0x130457946758982 0x1a9e18383a68cff 0x11a421780ed073d))) (q (q (w 0x2c2c4c0894f122e 0x2c82359caf71266 0xb0417246b78156 0x1bee1a88ab48dbb) (w 0x70237fc0791165 0xae4159870183b2 0x195238dc07d0e2f 0x222c23248fd9146)) (q (w 0x2bdc38189810b9a 0x1a3c2bd488b9146 0x2ae62f5857a956b 0x2a7231ac5e30c69) (w 0x104c2cd4a9d8822 0x26240794ac18b2e 0x28c0824989873e 0x2b361b583a69597))))) (q (q (q (q (w 0x1f2c34d86d71615 0x2b8604885e495bb 0xb2c2f34ae781ea 0xc44184866095df) (w 0xb0c2f582e695e7 0x1a3e347857695f7 0xba2362c3db0d89 0x13ac2cd4b0d91fa)) (q (w 0x2c562f286ba9627 0x1a2255ccab905cd 0xf6c2cc4b218bca 0x2cfe0438100964b) (w 0x2c4a44fc89f01e1 0x2a42589c22307b6 0x15843824b41834e 0x281415247058f96))) (q (q (w 0x90404b827c940b 0x2ad62b08ab49687 0x11d25a2c02106b1 0xdf42384b4787b6) (w 0x2d2e1fd843c9693 0xb9235fc9590d7d 0xd442f84b4d8cba 0x23f417245f18ac2)) (q (w 0x1c3432e82ea969f 0x1adc2c2846485d7 0x88c2c64b518b9a 0x222e57b888b0dd6) (w 0x15b25a9c0970205 0x2d5e2ae8b5583ba 0x21c21d4b598aa6 0x2d76046842a96b7)))) (q (q (q (w 0x272a5afc22311c1 0x1b325b0c3110612 0xd9423b4b638cd2 0x2d9e537843896cb) (w 0x159c5484b6987d6 0x15842bb4b6b8ad2 0x2dbe2f786b696db 0x2dc62f286710631)) (q (w 0xe641ed834908e1 0x226c4a78683085e 0xd945ac4b739266 0x2dde1ed843896eb) (w 0x2d425bcc2c310f9 0x1bfa5a8c48b0156 0xc1c21e46ff80fe 0x2df6093896296f7))) (q (q (w 0x2cf25bfc911099d 0x13ac2c74b3d8776 0x2e0e09682e49703 0x10da5c2c5610b91) (w 0x21bc231830707b6 0x10ec03c8436970f 0x2e2e19085249713 0x22925c6cb031561)) (q (w 0x241cf4b8f89ea 0x154a5c8c311085a 0xdcc1cc4b9389ea 0x242f24b9586ea) (w 0x2e5e1ce83990036 0x1a225ccc3e90851 0x10a421683e9172e 0x2e761db83091737))))))) (q (q (q (q (q (q (w 0x1a1c0b4832b05ed 0x1f142148b9907b6 0x5a217bc7cd0f76 0x1a1e3e3830507e2) (w 0x11c25ccc3e50b11 0x6c1ae4b9f87f2 0x13525d0c39d0732 0x30c23a4ba395ca)) (q (w 0x1d9423e83f7174b 0xdcc2a24ba7892a 0xfdc5b34ba986f6 0x1b3e2f386ce96cf) (w 0x13425d5c3630d0d 0x1342485c5cd1216 0x2c845cc4bad9226 0x77417c856c975f))) (q (q (w 0x13d45c9855d00b2 0x14ac19e85269763 0x2df61608b7c9767 0x25e25dac2610b59) (w 0x32c3b28783092a 0xdfc34e4979818a 0x3c25dbc4f51726 0x90c15c491b9236)) (q (w 0x2eee32a82e89773 0x9f25dec07d08ed 0x2f0603a8bbf80f6 0x10a25e1caff0b99) (w 0x1fc38d4bc5861e 0x2f1e44887c88e37 0x11da5bbc08716ed 0x8fc13d4bc98692)))) (q (q (q (w 0x244458884d49797 0x2c0c3e183bb1136 0x127c1824bcd8f86 0xe245aa4bcf8942) (w 0x6ca5aac5530aba 0x11d2307c60f0c3e 0x1d9405f861f87f2 0x226c48884d3092a)) (q (w 0x40a5e8c7830776 0x3240858afd95fa 0x134a5e8c78317a2 0x2f561dd8bd39156) (w 0x2f343df8bd108fa 0x2bf43c14bd18f86 0x2f44064810b0f7e 0x2bf63c187c3179a))) (q (q (w 0x2f365d0867312b5 0x1c44221830f06e6 0x1f025e8c4050776 0x2d8c2994afd95fa) (w 0xcdc246849116c7 0x15ec26984d50312 0x226c4da89110aee 0x23042bd4bd79616)) (q (w 0x2f662b08bd69183 0xd242c485c10a89 0x2fc23a847707b6 0x134a5edc4950eca) (w 0x5dc2934bdd8776 0x2e8e21f8ba297bf 0x2f8622b84510609 0x3ac26a8bd109a5))))) (q (q (q (q (w 0x14f41878b73073a 0x226c4888b0b122e 0xfe421b4b738776 0x10842c44be3860e) (w 0x185433984ef1742 0x110422185c112b6 0x24442b3889509a6 0x226c5eb86ed122e)) (q (w 0x4741dd89331616 0x2f9e29a852497cb 0xd8c4378305060e 0x2eba5f4c5530692) (w 0x12342e08be909d6 0x157c01c803f09a6 0x1a0437689171222 0x24cc585889b17ae))) (q (q (w 0x2e2a340c3bb0a1e 0x2da43404b8b8a6a 0x1e7c3dd87c50f8e 0x1f3c3e08afd0f9a) (w 0x2e7a340c7bf0f86 0x1efc3408be106c6 0x1f143e3811d17ca 0x2bf43e187cd0f76)) (q (w 0x1f3c28787c10a7a 0x123422084ce8d03 0x149419d8b2c96d3 0x1eec3e28b72973f) (w 0x2f8c1cc4b738f82 0x85c2f34baf8692 0x15dc2bd866b0a62 0x1eec3e28adf15aa)))) (q (q (q (w 0x2ebc2a94ad58f3e 0x12342488ad50abe 0x2bdc4ac811d09a6 0x244458589b5122e) (w 0xeec2e8865d1136 0x2dcc3df83bb1746 0x13e43e08afd0f86 0x1a043e4889b1222)) (q (w 0x10541c288708d03 0x1f0c1dd88c290e3 0x1a0657e868108fa 0x2f5a461cbbd08e1) (w 0x143c3dd87c515ca 0x2b9616182e495ab 0x2e925b1c18916c5 0x158456a4b7387f2))) (q (q (w 0xb0c1734ba38776 0x2e8e5d187ca975f 0x6c42d082290b15 0x1e7c3e286230bce) (w 0x12342cf85c897c7 0x71c2988be30cd6 0x2b7c2a385770af6 0xeec2b08355069a)) (q (w 0x13b43dd87c515ba 0x1bb445187030dbe 0x1f2c57b86d31266 0x1f0c3e68ba30f92) (w 0x19a340c68115fa 0x1ec15a40678052 0x15cc2e74afd8562 0xfc2f286789747)))))) (q (q (q (q (q (w 0xc3c1ce8ba10072 0x177c30e81b097c7 0x24cc376858897cb 0x2fae296852497d3) (w 0x1a063e785d30d01 0x26c5f6c23d0505 0xeec5818bd297df 0x1f0c3408bf18906)) (q (w 0x2fce13085aa8d03 0x1a0257dcafb0af9 0x13ac2aa46819666 0x2fde1a4855a97eb) (w 0xa025fcc9bd0d35 0x2f125fdc5bd0a3e 0x120c59e4bc587c6 0x1c6638c8bc497fb))) (q (q (w 0xcec5cf843102d1 0x2ec25e2c89109ea 0x166a5d5c5351756 0x24845c34bb187fa) (w 0x2240784b8792f6 0xe241c0847097ff 0x300e1c283049803 0x1f0a602c23f0565)) (q (w 0x2cf25fec43f17fa 0x1f0421f87c3174e 0x154a5d3c68117fa 0x1a44361851509d6) (w 0x2e4c3e4830f0852 0x16434383db06c6 0x2db202cc7c102d2 0x228c36f86878776)))) (q (q (q (w 0x14b41a380590f96 0x1a045fe843f0f86 0x2e6a02ccba70f7e 0x2cf43418693091a) (w 0x2e6e1dd830f1136 0x1f0c2bf879f0f76 0x2f143e48bfd087e 0x1efc1c7868100b2)) (q (w 0x8e42cc4059974e 0x2e745b14bc58b4e 0x2cf45b4857b0922 0xeec2b086871736) (w 0x1a0c45186df0d52 0x1f2c5b1c89b0d26 0x2ff45d387bf00b2 0x15fc3cf87bb0f8a))) (q (q (w 0x16621f87c30d02 0x1f0a59cc3bb1671 0x2ce43e14b9d97e2 0x2f1a59cc8a30d52) (w 0x2e6a5d3c307061e 0x1f2c5d587c917a2 0x1e7c3dd87c50d0e 0x228c36f87c30afe)) (q (w 0x2d9c3df889b0d06 0x1f043e78b3908fa 0x14b402c8681173a 0x19dc22186649737) (w 0x14f45d38ba105ee 0xbde2bf87bb0f8a 0xbdc3e58b1116c5 0x1e7c3dd87c50776))))) (q (q (q (q (w 0x226c34986830afe 0x1efc3e18491091a 0x1f0459c847d16ce 0x2e6c02c8681173a) (w 0x1e0c062810480b3 0x42c093811d0eca 0x199659d859485ef 0x2e2a340c23f1669)) (q (w 0x174c02c4b3589ea 0xd2435340598f9e 0x2ce61f18ab70852 0x4125a8c2c716a1) (w 0x230a5b1c04b0262 0xec459c4b9b96aa 0x226c3548693099e 0xc8c2924b399146))) (q (q (w 0x2e9e0258104973b 0x1e0c3b28723017e 0x42c08b81210256 0x84521412b8e8a) (w 0x2f1e20788b69757 0x230a58bc0e7162d 0x2c0c54b4bd186be 0x4ac5584bf1887e)) (q (w 0x1ef421f8bf10f82 0x6fa095c7c300b2 0xc8c5c44bf183ba 0x256c339835a97fb) (w 0x10bc0438b1686b7 0x42c05183a7060e 0x2d762228b5c962f 0x10e4603c0770565)))) (q (q (q (w 0x222c23383db0146 0x1ee415d85c30692 0x1f2c5d782e70aa6 0x2b3c2af85610ae6) (w 0x1aa426983c30782 0x2a5c45189810cba 0x1f2427c8af70ba2 0x1eec3e28b0317fa)) (q (w 0x1f0c02c87bd0f3e 0x222e3e087cd0256 0x7c26983c106b5 0x1aa41a48465162e) (w 0x253c4c084430882 0x2bdc59c88a3156e 0x1ef43dd87c51266 0x16fa58bc3e300b2))) (q (q (w 0x30262ce8b39850a 0x24b258bc53d162d 0x2adc16583490dfa 0x1f2c38285611146) (w 0xf8c02c87bd162e 0x47408287828dfb 0x134c051810b132a 0x228c4c086a908ca)) (q (w 0x2c5e02c87bd15ee 0x1d943c18ac50e45 0x2654093811d025e 0x1bf41d88b16958b) (w 0x1f0444587bf07c6 0x1c4a37ec7cd0f86 0x27fc3e5488b87f2 0xf04567855f0ac2))))))))) (q (q (q (q (q (q (q (q (w 0x2ac435484d30786 0x1f143e484f91146 0x1643de879f0f76 0x2b3e1d88bd293ff) (w 0x1ef4581888b13fd 0x294573488b80b2 0x1e0c3b280a581e6 0x19ac461804b179e)) (q (w 0x134c1e283c10e46 0x182c35484430882 0x1f1c2e888a31562 0x1efc3cf87bb0f8a) (w 0x1643de83ab0056 0x27fe1b28b9a8f8f 0xe9c562831f0f8d 0x222c02c87bd06ca))) (q (q (w 0x24b44ca82f68f8f 0x228c16182cb0f72 0x1ef43e587050ac2 0x2b3c3e342f780b2) (w 0xbdc4ff84f9158a 0x1f0c02c87bd0dfa 0x1b9c2bd412b8256 0x1bf65e7847685ef)) (q (w 0x10ac21480110631 0x222e18e8b888f8f 0xe9a496c415178d 0x2ef445b4995863e) (w 0xe842384ac586ca 0x2c5e309866e959f 0x2ef610b82190bcd 0x8ba5e3c09301e9)))) (q (q (q (w 0xd241d54c0b848e 0x5a618e8168981b 0x1bde33486f70b45 0xc625c6cb8d0f85) (w 0xdfc5324c0f801a 0x2c7e5fe8b1e9823 0x1ef2609c02b0755 0x2c7e21f8059163e)) (q (w 0x305612884070ded 0x1652582c3fb1609 0x30542e44c178b4a 0x5a421b4c158b9e) (w 0x1643de87bf07f6 0x5a65c6843f0256 0x30661fe80cd08f5 0x1f0c5c68b1102d1))) (q (q (w 0x14c40e6861082d3 0x168c2bb857b0dea 0x305420382510782 0x1b7c3818adf0b92) (w 0x1f2c2b088a30e0a 0x1f1458f87c902d2 0x15fc3e1879f0f76 0x220a095cb8d0256)) (q (w 0x10c41d3416986c2 0x18461b083a68863 0x2a9a37ac3fb0871 0x221c35a470585f2) (w 0x221e049887e9107 0x2eaa53cc37f14f1 0x1b4c4da854715be 0x13b457b8b0b15ba))))) (q (q (q (q (w 0x158402c87bb0f8a 0x303c4504aa78f96 0x2b76499894f085a 0x2b42a4801b01e5) (w 0x2b8456e4b11835e 0xf0c335895b0cc6 0x2b76248848d098e 0x2b8621e83a508e5)) (q (w 0x12543b2847d16e5 0x1f0c09584830f82 0x10a44bc8b46963f 0x2c4433183190f72) (w 0xf0c56e895b0002 0x1e7c3dd87c509aa 0x1f04248848d08fa 0x1643e1812b0906))) (q (q (w 0x17b445186a90ac2 0x2bdc369889b0d26 0x42638ad48003 0x1f2c55385610f92) (w 0x1ef458f87bf158a 0x1244246847d00b2 0x1f0c09584830f82 0xfcc23a40018f9a)) (q (w 0x15841e28bd68633 0x1f2c3dd87c5154e 0x4c459f842a8f3f 0x226c39186930096) (w 0x2fc02c87bd0f3e 0xf6c58f87bf0f82 0x2fc23b836508ea 0x1643de87c108fa)))) (q (q (q (w 0x1d943e680010f06 0x120c2468491092a 0x2f6a391c7c30256 0x13b457b86d30dd6) (w 0x2fc23b83650f96 0x1f0423e84950eca 0x1ef43e1812b0906 0x131c5ec479f80b2)) (q (w 0xd943e5879f0e46 0x43c180bf08ee 0x11f43dd87c50f9a 0x120c3e084950eca) (w 0x1643de87c30256 0x1661fe8ba48003 0x1f0424a87650002 0x4ac23e87c30906))) (q (q (w 0x4ae03c87128003 0x1c8e03e80751591 0x1d9629283471171 0xc123cfc31f17cd) (w 0xf8c21547b9870e 0x1f0c58180008f7b 0x1f161f184288003 0x10ba3e4c2430565)) (q (w 0x2346c4630d1a 0xc7421b40019666 0x25e6111827a8f97 0xbde1e282f70955) (w 0x151a553c3490e21 0x13d445c4ad58342 0x16b40a9856c95bb 0x2c4622287469607)))))) (q (q (q (q (q (w 0x2c7e2ef861d0369 0x10aa59fc12d0e8d 0x1f641a583531566 0xc24188834908f6) (w 0x25ec4a9839d0736 0x1f743d084d50d52 0x1f5c3a384450776 0x1f544fa80790132)) (q (w 0x131401580ff0096 0x1f425a3cb3f010e 0x2e3615d8b73856a 0x9325d5c3bb0fa9) (w 0x61c0e783790812 0x1f8a0e7c0d501a6 0x9362af85610ab2 0x10261738baf1719))) (q (q (w 0x10245c6c1a103ed 0x1742204c65d0c5e 0x2f43b34bd7897e 0x2ebc17387d1059a) (w 0x2f5e59f8bd70cba 0x11dc23d84df143d 0x2f6e2e987e697b3 0xac5f3c4090ba1)) (q (w 0x1f6c59f84b30422 0xb0443e4c0f97b6 0x2ec06387670fa2 0x1f6c2598b3f181e) (w 0x1f6a607c21117b6 0x84c3f385d317ae 0x19ee24a867a97af 0xaec16081a116e5)))) (q (q (q (w 0x197431782e703ee 0x1d9c22284d50d6a 0xeec08181310e8e 0x84c25f8b3f168e) (w 0xac02587d517ae 0x1f6a5a3cc0f0e4a 0x2d1e5a38b7397b6 0x2f5e166849512c5)) (q (w 0x12fc1de8b3f1159 0x2c443ed4c0f96e6 0x243c60787e70ba6 0x2d1c3db80490e4a) (w 0x2d1e0de87e29623 0x2a5c3ec80c917cd 0x1d9a607c2110056 0x42c09281030176))) (q (q (w 0x10f41d2847a9837 0x1f640648c1d87f2 0x15460d8c0f0962 0x1f5c04c81eb00ae) (w 0x84c4b14c0f9622 0x4c43b382cd092a 0x2ec57c8766983f 0x27d459f8c1f0206)) (q (w 0x26460787250096 0x27d62628b110fae 0xac392821117cd 0xfe43ec84b10216) (w 0x10fc21c807d0206 0x27d458887d70132 0x102435a84d2967f 0x1d9c24282130776))))) (q (q (q (q (w 0x2cfc02581310faa 0x40c3ec810b0962 0x10fc21c807d07f2 0x1f5c04c802b13ea) (w 0x25fa204cb731622 0x10e421e843f060e 0x6f415c497f896a 0x243c25a88aa93eb)) (q (w 0x120c26948ab8812 0xfe43ec88ab167f 0x12d41de8c1b12fe 0x124392890f0056) (w 0x1f5c20487b70132 0x2eba204cb731622 0x1572455c483122a 0x684102490f89ea))) (q (q (w 0x17bc10987b7054a 0x1f44160820b0146 0x1d408381310ece 0x134a48ac7250812) (w 0x12542e74b11892a 0x23dc3ed8be78ae6 0x4c43b387d10582 0x1c942048075020e)) (q (w 0x1ad458889150e1a 0x1f6425880c7122a 0x23dc3ed810b0192 0x1d408381310ece) (w 0x1f5a48ac7250812 0x2df421f84450872 0x1f643e884b10916 0x1f6c06480c700fa)))) (q (q (q (w 0x4c43b3874711ee 0x1c942048075020e 0x2d1c1264915922a 0x4f2126c7b70ac2) (w 0x131448a80570176 0x24565b9840911b6 0x2c4625980990fad 0x11f424188e70fb1)) (q (w 0x42403c8bdb0fb6 0x1f5a5a3c409122a 0x2df604c8747088a 0x102448a8b110211) (w 0x2ac2588cbdb0fb6 0x42c0848b7d168e 0x2c442048915020a 0x295a48acbdb0fb6))) (q (q (w 0x2b42f24b118bd6 0xb9412785cc968f 0x83c2ef4b7d8592 0x2bc2f14c0f841a) (w 0x129425183049837 0xaf414682e48947 0x30861b08884983f 0x308e15a82570571)) (q (w 0x16525f5c4eb17d5 0x1d1a612c417081e 0x6f415a4c278116 0x30ae27a8c249853) (w 0x24fa616c9150f09 0x15fc5564c2f8036 0x298620a8a609863 0x27c610389f10411))))))) (q (q (q (q (q (q (w 0x412619c1710a4d 0x13c1d64c358266 0x13444918462986f 0x15541c083669247) (w 0xe6a61dc55d1873 0x30406f4c3d92fa 0x1a40cb833e987f 0x20c61f419780ca)) (q (w 0x2e4c27a8b568107 0x2d5e1218bb0867f 0x30fe11c85a70b2d 0x80a362c6c50d35) (w 0x7940134c4182e2 0x3ca0f2c0dd01be 0x3ba621c0a9097a 0xa8c32785ed1826))) (q (q (w 0x68450240ef941a 0x13dc2ce85590b9a 0x212c2cd8599140b 0x21c416380ef0456) (w 0xd7c60088c308fa 0x10e403d80a31352 0x28341fc80750e46 0x30c3b987910c2e)) (q (w 0x3be47780cd0fe2 0x2132609c15b0411 0x4340778c4597c2 0x1e443b98a110112) (w 0x1d421c80c31352 0x285c30b88ef07f2 0x311e5f0879c81df 0x312650687230c2d)))) (q (q (q (w 0x2b3a625c2bb05cd 0x11ea567c43d11fe 0xfac5678c4d80ea 0x185c50688ef060a) (w 0x21c45374c4f9352 0x2b3c62783a1086e 0x26a418283eb141a 0xf241e688ef0c2e)) (q (w 0x1d42394acf941a 0x10e462688ee989f 0x23bc18286510c2e 0xb1c3b046519352) (w 0x314e23888ee98a3 0x166c4d282c71455 0x23bc066807b0f0e 0x158427b853d0146))) (q (q (w 0x2a4a515c9a10a7a 0x166416382a50b3a 0x684066807b0f0e 0x28a45aa855909f2) (w 0x1d8423d80a31456 0x314c23e8bcf0712 0x26a43288885144a 0x2834567893111de)) (q (w 0x283430b8a690c2e 0x1c0c4fe4651959e 0x1664152859d0c8e 0x27f62ac84f90342) (w 0x185c47783f90ca1 0x28ae20a84748ca3 0x26c30b4a69860a 0x2b3e62384369527))))) (q (q (q (q (w 0x315603a8c470871 0xb343b04c5787f2 0x11d423e8bcf13aa 0xfe462b8a9f134a) (w 0xc744d084f7060a 0xd2430b89a90646 0x158450688ef06be 0x315e3288a0f1452)) (q (w 0x185c4d483f9159d 0x194450688ef06be 0xacc3c3465198ae 0x26a4567861698af) (w 0x21c462788ee959f 0xd7c62cc3a7189f 0x26a421b843d159e 0x2b3e4778a0d0c2e))) (q (q (w 0x25be1e2896f1499 0x1c0c14186bd13d1 0x1e1c163896e93d3 0x49423e8a29019a) (w 0x2b3c18e8bcf0ec2 0x26a44778617141a 0x11ec32887210f22 0x496477843f18a6)) (q (w 0x494328cc4d0871 0xf62092c61711de 0xb1c62b43d9870a 0x1dc2b089d50576) (w 0x2a743b08439134a 0x11f42368bcf082a 0xd2428784f71452 0x26a418e835f060a)))) (q (q (q (w 0x185c56788ef024a 0x315423a496f941a 0x4944d4835f12de 0x496506861711de) (w 0x25be30b83f911dd 0x21c421b4125824a 0x154a567c8b71542 0xb1c1828c0113fa)) (q (w 0x1ec21c8787082a 0x2f3c3b08075019a 0x11ec0518acf063a 0x494507896f116e) (w 0x23bc50686171352 0x15ea092c50f0f22 0x1d421c49fd8abe 0x26a46238b8898a7))) (q (q (w 0x185c09287970646 0x311e50688ef06be 0x2e2443883f908e5 0xc8c49888ef1352) (w 0x311c6248a0d0c2e 0x2132092c1250f2e 0x12dc389847388a2 0x311e5068617024a)) (q (w 0x2954624c35f1889 0x49425b87130e46 0x283430b89a911de 0xd7c627893098ab) (w 0x13ec2928347060a 0x1c4c5678c4718aa 0x185c4d483231592 0x10f2567c8ef141a)))))) (q (q (q (q (q (w 0x283430b843718b2 0x23bc5068c491352 0x12dc4d48617086e 0xb1c5024c47824a) (w 0x1ec3f8859b0b32 0x11f45e78773019a 0x29ac60084710146 0x49425b89a906be)) (q (w 0x2834623831d159e 0x2952502c8ef0c2e 0x23bc507892d18a6 0x311c18e8a05060a) (w 0x30064d48617141a 0x30966128b071581 0x28141828c0109ee 0x311c18e8acf1352))) (q (q (w 0x10e2502c617141a 0x28ae03b807b1456 0x29c51688dd1449 0x26844d28a290fe2) (w 0xae450b8125096e 0xacc1058c4a945b 0x29c4fc4c01840e 0x58c5128c010fe2)) (q (w 0x17bc52c851b02b6 0x152c36d86d50cba 0xd241d28a2d0342 0x2a4c086847b142e) (w 0x127c21c877300ea 0x12dc4258307082a 0x28144d28a29024a 0x28ac5088acf1342)))) (q (q (q (w 0x185c4778a0d188e 0x1d46228438893f 0x23bc4d4849f08ea 0x185c17f8125096e) (w 0x283c4968650893f 0x283430b88ef093e 0xd7c5aa88b6893f 0xb1c4f48a4c8ca3)) (q (w 0x33403d80ef0fe2 0x11f45e7877300ea 0x28a4183847b08e2 0xc141af8651134a) (w 0x185c623831d093e 0x13e409284b71352 0x26845028a0d11de 0x29a2077c96f159e))) (q (q (w 0x10e419d812594d6 0xfe4064849f887a 0x13c33689e30132 0x185e42280ef03d6) (w 0x19464f18ad91411 0x684160890305cd 0x42c10382090416 0x3bc30b86508dab)) (q (w 0x1b6e1458a228ca3 0x77c12bc25705b1 0x25be16086da91df 0xae415d82230db5) (w 0x15842a449a1856a 0x1e423d8349134b 0x27d44de81a11092 0xb9411186550572))))) (q (q (q (q (w 0x21c085828b0db6 0x1fc406581090ea6 0x24524d4c0ef0c2e 0x32c08489a9012e) (w 0x26a607787f10c2e 0x4224f4c09901dd 0x23944fcc9e9147a 0x26a607786171352)) (q (w 0x27e6077861713f1 0x422502c28b1545 0x23940658a0d980e 0x3bc4d482bb13f2) (w 0xba24d4c7f10c2e 0x28f408249499292 0x26a630b89a901de 0x11ec23b84111805))) (q (q (w 0x1844dd43398672 0xb1c37049bb875a 0x2f3c20d87730b32 0x26ec10281a108ea) (w 0x1dc043884505f6 0x1f6c03a810500f2 0x282c4f8815b012e 0x19444d482990132)) (q (w 0x70a370c0ef0c2e 0x27c446e817b029a 0x158416189d49377 0x1494275847508fa) (w 0xeb437083050686 0xd2403a8079108a 0x282c4dd884906be 0x26a414c80970132)))) (q (q (q (w 0x1b8607786170ca2 0x684102820b175d 0x1b5c32a85610a92 0x8ac13a863d0c6e) (w 0x148c1828a9f1096 0x56c4dd86e1063e 0x282c1af884913e2 0x26404388450692)) (q (w 0x41408580970fb6 0x19444d4829900ea 0x1e423d861701de 0x185c0778a6d00ea) (w 0x10e42dd884c8c7b 0x26ec03d807d04fa 0x4244d482990e46 0x194431e88e501de))) (q (q (w 0x270c1d646e18c2e 0xeb24e1ca811353 0x308409e48bd917a 0x1b840838473060a) (w 0x10f418e84390176 0x3bc084884500fa 0x18f447286510c2e 0x3bc31e88e50132)) (q (w 0x185e56c80ee88e7 0x2644ba463d93c6 0x28244f180ef0ca3 0x27e61fc8a508dc3) (w 0x279a507c3f70b35 0x1b445264a118392 0x12d430b88128da3 0x185e4f184730966)))))))) (q (q (q (q (q (q (q (w 0x278c09e8bcf08e9 0x10e419d84b51036 0x3ec07e83f9087a 0x204c07786170092) (w 0x278c23984b3096a 0x32407746178dc2 0x2c445d74a1793c6 0x5d41404a238436)) (q (w 0x28a60278ad6944b 0x1fb2515c0ef0c2e 0x28b615d82c30566 0x173441785830a95) (w 0x11f40d081bd0692 0x256451382b908f6 0x195432b87ed137a 0x28b436d82e50456))) (q (q (w 0x21c082810b13d6 0x1e403b8a2b0fae 0x185c02781090e9e 0x11cc259883101de) (w 0x27ac51689cc8db7 0x166423a859d08fa 0x1f5c03b80790db6 0x42c08484730966)) (q (w 0x3bc30b804f020a 0x185c0278ad91456 0x1b6e07780c901de 0x273613e85bb148d) (w 0x10e4391807b11ba 0x1b6c259882500fa 0x13c08484730962 0x19a4f5c0ef0c2e)))) (q (q (q (w 0xa5c09e82ff02a6 0x5bc2dd819b08b2 0x2f84523406784fa 0x19c4dd83610337) (w 0x41c36a89eb03fa 0x1ec06387ef0146 0xe8405d87710e46 0x1f421c843d063a)) (q (w 0x185c02781091072 0x12c436d882501de 0x66a033c4730966 0x20e427c8553070e) (w 0x105c2d885ac8337 0x53c0cd859913d7 0x31c02789bb02f6 0x1ec540832314ce))) (q (q (w 0x10e436a89cd00fa 0x2ec03d807d0ee2 0x31c3f780a3020e 0x19c412804f0212) (w 0x12c436d84b301de 0x2522033c61708e6 0x264033419b8516 0x12cc25886db104a)) (q (w 0x40a033c0ef08e6 0x278c07780990e46 0x64c0bb447391ca 0x1d4230bc5250a56) (w 0x2c5427946d58516 0x6ac0d480090456 0x7e4139826f0a36 0x224c31b86bd03ea))))) (q (q (q (q (w 0x1af60b182e90caa 0x41a36dc12d0ea1 0x1b5436d88ed0132 0x28fc41a88e501de) (w 0x27454148ed88e6 0x11cc472806701de 0x252447687d89293 0x25260d5884891db)) (q (w 0x56c0b182830fb5 0xb9c32a889303f2 0x1dcc10881230582 0x28f405d807b0e62) (w 0x41c081802b0096 0x3bc2398a3f0132 0x12c43e188e513c6 0x1f6a239c06711da))) (q (q (w 0x4a444648ed9436 0x84409486bc911b 0x2d4c07746bd8516 0x273623980ef0192) (w 0xae41b289490fe1 0x224c0fb81a108f6 0xa2c09482e90caa 0x40c03b80790ea6)) (q (w 0xac4e687db08e6 0x3bc02587310422 0x3bc08280670f86 0x252623980ef0192) (w 0x285c4e6c0990205 0x252607789491412 0x154a50bc617108d 0x1d3a515c55d17e2)))) (q (q (q (w 0x3fc5a94a2d8132 0xc8c2954a4781de 0x6840d589de94d3 0x20bc32a889303ee) (w 0x11ec108836505d2 0x26403c866d0e5a 0x2524259812d0516 0x3fc03b804b0056)) (q (w 0x1b84523891508e6 0x25242598a2d01de 0x25d423940ff81de 0x146a07fc0ff01de) (w 0xce41d5466d860e 0xc841824339875e 0x3fc06481048dc3 0x185a07fc47301de))) (q (q (w 0x84c0fa44738646 0x19c10987c29293 0x5940af89e692eb 0x146c35f85cc82bf) (w 0x166c2cc84eb0b3a 0x34c04f826e8d7f 0x192c2ff85e90ea6 0x8ac35b896d0c9e)) (q (w 0x122c16386bf1096 0x10f418380a30216 0x20d407f80ef01f2 0x1f6c03387c302c6) (w 0x19c4598a3f0ee6 0x27e07f80ef01f2 0x75419a818b1521 0x173c129840d06f2)))))) (q (q (q (q (q (w 0x35426b826f0b9a 0x17a4381851901a6 0x191c36185ff1222 0xa8c326864f0c96) (w 0xb1c35f883f0456 0x3fc051810b092a 0x58c40187a9106e 0x1f6403384b10f82)) (q (w 0x10fc04f84b10ee2 0x22cc21e8439060e 0x2ec03d807d147e 0x19c0648723147a) (w 0x27e07f80ef01f2 0xd24069c55f0ab1 0x75630e85de81ab 0x94e1768b17062d))) (q (q (w 0x1632067c0cf0279 0x18bc0fa43798dd6 0x1cc4258872e881b 0x1d4c258875089af) (w 0x1f0c25887c08b1b 0x1936115826e8c97 0x27c07789e90211 0x14245ce8850813f)) (q (w 0x42c4d0464f8a0e 0x1afe10986e48d6f 0x1b963ed84b10fb1 0x2b22325c0670c95) (w 0x1f0e1918a5d117a 0x20fa312c62503e9 0x163245ec84b0962 0x13fc4f3458d8516)))) (q (q (q (w 0xc8c29449a185e6 0x206c25a884493bf 0xd1c19e843a93d3 0x27e04f863c867b) (w 0x1bac2a589c10b1d 0x13b44fd86270da6 0x270623e8a4c8c7b 0x3fc07780fd13f1)) (q (w 0x15b24fdc9e3013e 0xc840924a2d83ce 0xfe4092c43d0872 0xcf42db8458947b) (w 0x3ec4f48a3c948f 0x27c07e89fb13c6 0x27b24f1c0ff01de 0x27ee0d089e98576))) (q (q (w 0x3072540c3fb09f5 0x278c07f80fd01f6 0x192a541c0ef013e 0x16344e84a918422) (w 0x192c07f802b0216 0x27c4f1804b09ae 0x28aa2c6ca8301de 0x1fc27c843d074a)) (q (w 0x1024459823d0482 0x3f40338a3f0b1a 0x2a0c07789e301fe 0x103c5234a93813e) (w 0xc8c5648bfd0a52 0x3fc07780fd1526 0x14aa523c09f13c6 0x2a061918ac91502))))) (q (q (q (q (w 0x8f451d81ab13dd 0x28fc2c684091166 0x135c5238a411502 0x42c0338a830c96) (w 0x12c07f80fd0056 0x1026077809f13c6 0x135a2c6c211175d 0x3bc04f804b1522)) (q (w 0x27ec1594a4793c6 0x8ac51d8a818572 0x99430b84eb0b1e 0xc8c07d810b00ce) (w 0xfec45e807f07b6 0x3bc07e89e31592 0x7e431386eb01fe 0x192c204815b148e))) (q (q (w 0x24e251dc09f0056 0x28ec372827d050a 0xac0858ac900fe 0x3fc07e840902b6) (w 0x278c02584d70c96 0x2902372c0ef013e 0x56c28d84ed1456 0x22f427c823d147e)) (q (w 0x10f41d283070482 0x1b940be88b300fe 0x3bc07e840900ce 0x5f604f89e301fe) (w 0x1b1c3178a9103f1 0xac32584d702fa 0x278c204815b0096 0x278c60e80ef013e)))) (q (q (q (w 0x3bc04f80fb01fa 0x19c4a0409f81fe 0x34c2bd417d813e 0x68441789b51416) (w 0x16344f78a230cb2 0x85404f80ff0216 0x10261e284b302fa 0x135e06480790211)) (q (w 0x2592039c07301c5 0xae2204c09f0812 0x18bc0fb81a100ee 0xd944178a570dd2) (w 0x163426b847a8b1b 0x32c084817d1412 0x102404f88e501de 0xf140be82150966))) (q (q (w 0xa140ad89388813 0x11ec03f827d0506 0x8f43f6458d8216 0x7dc0ad81ab0506) (w 0x1b7c52b464b83f2 0x20bc32586c79126 0x3ec10a858d06ca 0x854363464b81fa)) (q (w 0x1b96259882f078a 0x13ec23d83a50a55 0x20b415c8bb900fe 0x7dc0ad81630342) (w 0x85425986e503f2 0x11ec03f8a808dcb 0x3ec08586e51416 0x102410a864b0fae))))))) (q (q (q (q (q (q (w 0x2824472817d078a 0x27c25980ef01fe 0x15ec0d080d28dcb 0x1bbc31789b503ee) (w 0x20c4115858f0de6 0x11ec27583db07fa 0x23940338a0b1456 0x34e04f896502fa)) (q (w 0x20bc0d586c703ed 0x1f5c372896501a6 0xf1420480fb0c96 0x282407f80ef042a) (w 0x12cc0be809f11ca 0x10261d8857a81a7 0x282c2ac83ab0abe 0x6840d589b5105e))) (q (q (w 0xb0417389ed0cb2 0x27c50480ff0216 0xce2325c17d0426 0x20ac363ca091416) (w 0x27c47280ef0196 0x224c5c682b88dcb 0x1afc50286550446 0x6844f646e98426)) (q (w 0x22f604b87d68de7 0x32c08480870dd2 0x1d3c3b7864b0fda 0x34c396804b0262) (w 0x282407f810b01de 0x12cc0be809f11ca 0x192e0658ad681a7 0x88c49cca050e9d)))) (q (q (q (w 0x192c3eb87010566 0x32c08480870216 0x42404389388c97 0xae411188bd0196) (w 0x32c084810b0c96 0x1b463688a568c97 0x1b9407f80670c95 0x3bc069802b0966)) (q (w 0x295a325c09f11ca 0x32447246e5878a 0x239245ec09f01de 0x2682363c09f0d8e) (w 0x57400b82250ac6 0xa842a4854b0016 0x191c4de81f5054a 0xb0c17386551126))) (q (q (w 0xce41a48ad70fae 0x1e9c4728a090216 0x22f4363882f0356 0x259441580d30056) (w 0x5f425982130c96 0x34e04f80ef01fe 0x11405b8057019d 0x176c00385f30bf2)) (q (w 0x7d4152800b002e 0x3bc064833880af 0x211404f88e51412 0x192e0d08a14819f) (w 0x21245058559019e 0x5f404f855f0ac2 0x1bda067c0d312ea 0x524144815d0c9a))))) (q (q (q (q (w 0xcd433486cd0a66 0x15ec2bc840b06ea 0x143c06785cf0b96 0x224c421880502fa) (w 0x195c4ac86550c6e 0x25d41738659136a 0x34c16180ff0216 0x212406486c6819f)) (q (w 0x7d40fc81ab0056 0x5f404f88e501de 0xb9c32a8893108a 0x3fc08580d312ea) (w 0x33c42341498586 0x34c0be814902c6 0x7da067c0d30fb6 0x116c49d80e500ae))) (q (q (w 0x20140be809f11ca 0x191c44980ef0f56 0x34c4ba82e70caa 0x15e16180ff0216) (w 0x3f4025858d0e61 0xec41d5802b01f6 0x282c2ac855f0af6 0x15c0d081ab1092)) (q (w 0x42c1738659136a 0x27c4728a0901fe 0xb0c069897502fa 0x9ea02bc0ef019e) (w 0x3f614080cf80ee 0x27b401586c70381 0xae415d81a103b2 0x42c033823d0566)))) (q (q (q (w 0x25d4422817d01fe 0x259407780cb01a6 0x52604f88e500ae 0x212427d863d142d) (w 0x212c23d8365074a 0x88c121807f0342 0x5f403382b3056a 0x239402b89650196)) (q (w 0x282401581490fb6 0x1636069809f01de 0x13b431ec56113a9 0x212427d8617108e) (w 0xd241b283a508fa 0x1fc425847b08ea 0x259406580670486 0x28240a488e500ae))) (q (q (w 0xaec069809f01de 0x1bcc15c48bd8b1a 0xac2c682bb117a 0x25d40be80ff0216) (w 0x259407780cb01a6 0x5f604f88e500ae 0x163606587010571 0x163415486b70ea5)) (q (w 0x5243ed80ff00ce 0x21c06988450d8e 0x2594065817d0212 0x27c47280ef00ae) (w 0x88c502875280cf 0x42404380670566 0x32c0a487db02fa 0x34c4ba805712ca)))))) (w 0x239407f810b01de 0x57813e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(3,1805979736741068806),(43,1835103),(44,133605428519069),(57,8117517755318208249996),(65,8117414171978633576605),(82,67962582286409492337299852447543697422),(103,101167352037527),(106,129204025663563),(126,12349530278),(146,69823878784448976383066262),(149,1040450275608486039),(165,14905419600110310195234),(175,2089335797133173826439968243073034),(180,1058459725644046478),(181,10847144907794660253702),(182,10847144912192706764806),(203,7674741838959682371724),(205,2029358041783033077782),(210,264949393987766175309473579014),(214,6862832853051513225232),(216,10994520702001000833034),(217,10994736874783114616842),(218,10994736881380184383498),(231,212523165492200682788326650029407069528578917757329434),(234,11031603344631304355874),(242,66498447071048940483936400),(278,1378133375436881971),(279,34458075451054643992690728),(280,1378164162030895155),(294,7453326878971850571822),(297,247614002861602096447494873094),(299,103915862720668),(339,11584965138294637936671),(373,1715904447135481888),(379,32644576221332034076016657),(395,12027664488512367419398),(396,120960977641626),(397,12027736550504451858438),(403,8486475169637500305608),(412,8412701699742960402574),(414,128107534688406),(415,1094503917571113162),(428,12175256455500821782538),(429,2150183031385254387290908018622474),(430,12175328519691929477130),(444,1878064824006098994),(492,1008927826593251472),(498,1522266157846528083),(499,1522279351986061395),(500,1522279352254496851),(516,202324166148144),(518,1950085030084952102),(536,8006855317922267128010),(569,8523413693780991590574),(591,8412701704141543784598),(593,1026944424931295389),(596,123160135155868),(597,12986944728738331623441),(619,120410684514446),(631,194620672491619),(632,194621209362531),(633,194621209395299),(635,15705358563),(636,16242229475),(637,16242262243),(665,1621353597059530792),(668,128108541313192),(669,136355079848104),(678,11437373169657520209951),(694,15906472108),(721,1675403390463148084),(725,134706416484532),(726,136355885252788),(744,3539038),(747,1751936541212622854),(748,1860046026913366058),(749,1769950939722104838),(750,1787965338231586822),(751,14315123789751604543522),(752,282280554242613596177798856738),(753,1823994135250550790),(754,1842008533760032774),(755,15089887040847405711394),(756,3449143),(757,3023169),(758,3514655),(759,3547451),(760,32342234076958386819817532),(765,3318043),(766,3350811),(767,3514653),(768,3383583),(770,2547999),(772,932341891634380959),(773,3547423),(774,14499591230488700059682),(775,2150183021712667094620374800023562),(776,1058460275534569670),(777,14499591248083033849922),(778,3187043),(779,1040455772025569454),(780,3186983),(782,3186987),(783,120960977658010),(785,3350827),(786,1445681871819456550),(788,2548015),(789,2482270),(791,3547439),(792,3186995),(793,963869287847886934),(794,1382641371768242182),(795,3383607),(796,18136064257745605462638614),(797,963865988372881454),(798,481939042373025852),(800,3547447),(802,3350841),(803,3383611),(804,2580574),(805,1360181105307025455),(806,11437499272096421175334),(807,125908511481958),(808,120410952958111),(809,136355885326525),(814,3547457),(815,69521536631065378811396296),(816,247613398103517356855681695750),(817,3187015),(818,16376553698),(819,3219787),(820,14942313105852063088706),(821,15052993570294320398402),(822,1612398074918617126),(825,3187019),(826,10551929453568162258970),(829,3579091737046895820829),(831,396364600662482975),(832,73450729886136926427529384),(833,3514703),(835,1657383493724545103),(837,104575551798932479471476767),(838,232760536037201907819716591638),(839,59380607991888),(841,3514711),(845,199018786078794),(846,8707921672962785788108),(848,3514715),(851,114363102478407),(856,436899197002973215),(857,232760233658150531925342208031),(862,2089261520731074994070952180129809),(863,1441182120482701337),(864,423371354281492506),(865,3481959),(866,13356541721272637874250),(871,13318999609771288756258),(872,481935743032721456),(873,3416427),(874,119852807692343),(875,3481963),(877,119853277724705),(878,1441184320109936669),(880,8523422700980582056135),(881,34758794281953104350126106),(882,1657383493254381585),(883,3023201),(884,463036120366140920919899684878),(885,3416435),(886,3449203),(890,133605160050838),(891,289712427268365160154757873716),(893,3948026620722459328591),(894,8412701696994047139994),(895,126457998663854),(898,8671005660219488985293),(899,423388948615282714),(903,8670983144970466771151),(904,12322888965331752706122),(905,1040450275608510671),(906,136355885252793),(907,1053945129088696474),(908,34760417766588171598618703),(909,128657021952174),(913,127008023109787),(946,9150625517433354133702),(975,1121523315976560841),(988,1067478470241165512),(990,103367400751576146292432918),(993,8523422700980246069390),(994,103367400751576146292432966),(995,6937391252185562137352696987500616),(996,133603280773274),(997,972895731106570441),(1077,1094495120471548102),(1078,11678122033),(1079,1504255607157899334),(1080,125359158403281),(1081,113813011112078),(1082,16644177969),(1083,11142049619144025038865),(1084,2629919),(1085,11843233051280771596310),(1086,51681073430560),(1087,10551947470165694996502),(1088,103366643826839),(1089,194067560792096),(1090,932357836364963985),(1091,86441553801713007995387935),(1092,157783677075488),(1093,118761685901513),(1094,175925618745361),(1095,8264979067335235330075),(1096,1094503917638443206),(1097,3383599),(1098,1585320401054597151),(1099,8486484160886587252763),(1100,2892063),(1101,3506270),(1102,2842718),(1103,423355959239458838),(1104,423355959239426062),(1105,3383390),(1106,9150679560628882538706),(1107,29319698112917294823981078),(1108,10551974489564368805902),(1109,29319919523412165397970976),(1110,436900846807679008),(1111,711647912471961630),(1112,1914086473058533414),(1113,1035928531555958934),(1114,73450803871294694345785512),(1115,1058466873409683663),(1116,9150625517433353994438),(1117,1094495670428688586),(1119,8412692695292820635790),(1120,184175446065200),(1121,14765744330),(1122,1026937277300465809),(1123,1035945575932575886),(1124,1058448728514674830),(1125,11142297321521979711530),(1126,1094478076094898346),(1127,175925618925600),(1128,136349911326779),(1129,2482463),(1130,16643465271),(1131,16644489273),(1132,981834202628743191),(1133,10738720910),(1134,1035927981598785678),(1135,8486434619096563007647),(1136,101167352135703),(1137,108205613165563492789141574),(1139,120960977617055),(1140,86441664500191847218667534),(1141,1040440377856114857),(1142,123157516910649),(1143,103915862761628),(1144,11142315338119512449038),(1145,123154966257695),(1146,1013423728900579470),(1147,1013397337400287374),(1148,968374535870169230),(1149,175925820325936),(1150,2629726),(1151,8412710711340798976150),(1152,1558298803491651610),(1153,1445688469694529562),(1154,7490080713748104462364),(1155,1044962122311065775),(1156,28411970586423007132172302),(1157,35062427860563494133268512),(1158,932341340871843994),(1159,1094503917571096746),(1160,3514721),(1161,2892097),(1162,12215115830),(1163,3481935),(1164,2744623),(1165,240188780772685932243049463830),(1166,3121473),(1167,119861130018911),(1168,3383643),(1169,240188780772735502628699062304),(1170,3416379),(1171,2580767),(1172,86322065391674),(1173,3121499),(1174,1058466323519676623),(1175,8412728729038447321295),(1176,1040449725382910154),(1177,3440734),(1178,8043496567099238236206),(1179,3481903),(1182,8264857495984155508782),(1183,32039412254177977467748358),(1185,1026944424327389391),(1186,117661569892447),(1187,2629943),(1188,166029410254886),(1189,1414228693312036890),(1190,1292563332980850710),(1191,3449175),(1192,2810143),(1193,3383639),(1194,423364756406321166),(1195,1040432131183337622),(1196,3416445),(1197,14315123807345938333762),(1198,133606032556210),(1199,16309330098),(1200,2892079),(1201,29319919527920163138961440),(1203,120411020517526),(1204,1062978718233223343),(1205,932341340804694166),(1206,18136064257745605194104854),(1207,17833685206361463878524950),(1208,1094504467595583658),(1209,2213825487468333629454),(1211,120408805474463),(1212,101167352037427),(1213,3383631),(1214,2892111),(1215,532377691032703401500782886926),(1216,3416411),(1217,1094503917571162290),(1218,968388282987126926),(1219,108203104070562660382826534),(1220,232756606401022273084432007182),(1221,7674777888649368551568),(1222,125908443971679),(1223,1044962120432017583),(1224,1040432130981970062),(1225,51680267993117),(1226,1040445877025063113),(1227,128653330300989),(1228,136354072871007),(1229,136353267564639),(1230,136353804435551),(1231,28411823012470417455759374),(1233,8633787858466026315806),(1234,199018785882154),(1235,8634085096041432768608),(1236,8634058125027915120782),(1237,8265123215508995563547),(1238,16309330130),(1239,232747236229651964539936358414),(1240,8670987641972487217325),(1241,102816686727318),(1242,3481969),(1243,1008926173768187997),(1244,129206173802669),(1245,8634112156677162000526),(1246,3383659),(1247,120410080493651),(1248,208922041212988),(1249,70730204160225930347012238),(1250,3023211),(1251,1053962723422486682),(1252,103366643867802),(1253,247615514018881117783834509318),(1254,118208238706842),(1255,8486484158686758821927),(1256,31131906138136776894717966),(1257,3121515),(1258,3984978658963636174908),(1259,113812742193233),(1260,102816753819802),(1261,2213875032012842336282),(1262,117654254436385),(1263,1044962121573064870),(1264,1400645325454360590),(1266,16616688732438838669006218255830958086),(1267,247607957051759260403119505414),(1268,6973085458485666381838),(1269,16443449524),(1272,1053944579131490446),(1273,1116994973847085099),(1274,1058448728716075162),(1275,990912328639144095),(1276,1035948325248549014),(1277,6973639401789924311054),(1278,202326044966960),(1279,129207784661199),(1280,93697617778381612376317990),(1281,13208332681418425950255),(1283,1058466322848465038),(1286,846779544954421390),(1287,1094498968963571890),(1288,2028404386888390116774549011906566),(1289,1058448728581857422),(1292,13651108582383788974135),(1293,123151745228855),(1294,120410953302203),(1295,116009215451290),(1296,1445686270402904086),(1297,481929144553439249),(1298,1040432681274695830),(1299,120960977617083),(1300,932345739924988058),(1301,1058470170803519662),(1302,15906472125),(1303,103915594293390),(1304,96218677321870),(1305,11585073225236054728730),(1306,32644945066126123295129626),(1307,13355960682153647882282),(1308,1950091627960090666),(1310,8523422703179806228630),(1313,2028463814962558657141726528421898),(1314,1008859098928046103),(1316,1058466323049865370),(1317,7416487435123968778406),(1318,208914390679612),(1319,68917073721256414755258518),(1320,1035946125889749142),(1321,1013428127551529110),(1322,1094495120404332698),(1323,202317320814640),(1324,3449191),(1325,1013429223841546390),(1326,1040449725315760270),(1327,1013430326440575130),(1328,8412728729038447386824),(1329,1058469622188753101),(1330,1026942225639637192),(1331,936862535503962271),(1332,1040455773166624934),(1333,120410617782426),(1334,120407194779790),(1335,120960977617047),(1336,99517681959056),(1337,1026944424662982860),(1338,136351858458797),(1339,8412728725738905714838),(1340,1026942225236975816),(1341,1026944424931451080),(1342,7969961829225159319755),(1343,1914089222441615402),(1344,56523849801454888566390798),(1346,1035928531287408799),(1347,125908712800351),(1348,29319698112943136233275424),(1349,136354073264223),(1350,1094477526070509718),(1351,1094477526070542490),(1354,1013397337668722830),(1355,53332421574688),(1356,119311374598343),(1357,1094495120471548054),(1358,133605831188693),(1359,1094498968963555482),(1360,1058466322915647686),(1362,6715263390866586460175),(1363,12323339328593695793231),(1364,10551929440923711389721),(1365,1094498968359362743),(1366,133056142303399),(1367,2842911),(1368,436900847076180000),(1369,2028466291749516060052333485178886),(1370,58830180974640),(1371,53332421525578),(1372,486432744248049696),(1373,8634067138824709456076),(1374,175925618802717),(1375,986391685037965471),(1376,133605831123122),(1377,134702725243050),(1378,129207382008015),(1379,68916704768358342830153928),(1380,1040449725517127830),(1381,87971601694747),(1382,8634058125577939419334),(1384,1099011914909311159),(1385,1441216206215749664),(1386,1630397080600928354),(1387,100615985512590),(1388,120410952949902),(1389,986376289995956366),(1390,74962366992199753001402566),(1391,1657384043413250121),(1392,544759813907237043329574289551),(1393,986375740105826446),(1394,175925820325920),(1395,67962582286409492337299852447543574538),(1396,102815746965565),(1397,1657384043480358991),(1398,436900846807670816),(1399,15089887045795744907298),(1400,116010826260658),(1401,2028456387322359838346025126608906),(1402,3468397745861227175958),(1403,3407966),(1404,436900846807285789),(1405,468418345671458848),(1406,12617998506),(1407,3121246),(1408,63778922938460),(1409,1117027413668823244),(1410,133605160050871),(1411,118761685926067),(1412,423370803921633306),(1413,3473502),(1414,51680804995104),(1415,87421510402081),(1416,176478797561904),(1417,133597307232307),(1420,87421510336545),(1421,423369154989801494),(1422,436900847076179993),(1423,2150183023526277184971203076702218),(1424,1526756559844098054),(1425,1094500067938238664),(1426,134156727500883),(1427,8486466158589753508040),(1428,118209849516210),(1429,423371354281426970),(1430,8560329705974331457736),(1431,1657384043010449456),(1432,1094473127420068011),(1433,15100919854),(1434,9187573052624927908041),(1435,1121531011551125682),(1436,1121530463204868153),(1437,134156727894227),(1438,436900847076180047),(1439,12986944728738533343264),(1440,145657470096019569166547312004427082432546),(1441,133603012305055),(1442,12175256455500821782571),(1443,123615100291544634567647238),(1444,990912328639324365),(1445,133605092802710),(1446,238048294404128),(1447,51681073496096),(1448,940939013525358918276846411805),(1449,100616052662426),(1450,129207784677578),(1451,133605831172283),(1452,129207784538314),(1453,118761685827607),(1454,103366736668787293322403865),(1455,101167351095319),(1456,247615514129584102423453556770),(1457,932332544577454225),(1458,1058466873409659034),(1459,1094495670428696791),(1460,12986944728738264948816),(1461,269901154809080565501125787682),(1462,202317321011280),(1463,1950108670390321181),(1464,252563344724350999822212349958),(1465,12214599734),(1466,1058470171944542412),(1467,118761684885527),(1468,51681006321696),(1469,118211594076231),(1470,1711543786435682336),(1471,15827743316089871466576),(1472,1666456664415027250),(1473,1441205211099496473),(1474,208914994782300),(1475,8377170021388453065394537611518026),(1476,14497276102),(1477,1121523315976626377),(1479,74962366992199753001500882),(1480,846851935645522180025751257095),(1481,1094504467595583690),(1482,12322848430735546228806),(1483,8296332500252484433236495423520791),(1484,916177787583101432530488442964),(1485,129207784661194),(1487,8560329705974532849870),(1488,6775141880085588885621298107613254),(1489,1711418441371975729),(1490,120960977617053),(1491,932333094467485841),(1492,1630361895557636173),(1493,927841585306673206),(1494,11843246596168608317472),(1495,175925820260384),(1496,133605831172274),(1497,127008761258150),(1498,136355885252797),(1499,73450951463264434129682638),(1500,133603213525146),(1501,226503153811488),(1502,1842027226665984034),(1503,101167351947414),(1504,12349530267),(1505,63777983397948),(1506,1121529911972421813),(1507,86441664482175249685929998),(1508,120960977158219),(1509,1094477526137757862),(1510,3724368744495445259213762556098501381221564482),(1511,1026942225773822109),(1512,120960977592525),(1513,436900847076114464),(1514,436900847076106272),(1515,3579091737046358949917),(1516,1013430326238896282),(1517,15100985398),(1518,12986944728738600443936),(1519,8560329705972183711912),(1520,1121521666105204940),(1521,3724368744993905757634012702802140000304775199),(1522,2028384577127457100133599765872650),(1523,14019962389717362024477),(1524,522480785271013458),(1525,127006881423459),(1526,102816619479190),(1527,118210050842790),(1529,134706416484541),(1530,129758144053347),(1531,1062978719843696715),(1532,227056332587082),(1533,75264229494205337832972438),(1534,127008090284239),(1535,86441664338047417159204889),(1538,1094478076094898330),(1539,103366643630231),(1540,1121523865060548665),(1541,34458075464566542386429992),(1542,114363101986891),(1543,14315123789751940145186),(1544,1026942225639629000),(1545,96218677100583),(1546,7707597932361278720592461202784322),(1547,1121529913046376658),(1548,133605361270971),(1549,122407096840658888262115334),(1550,8080642292014457733263),(1551,1441184319908610073),(1552,1058459725644292241),(1553,102816485294234),(1554,1094498968695120082),(1555,819702964561371159),(1556,1058449279075868826),(1557,1094503917571219669),(1558,12214255646),(1559,32039412254177977467789318),(1560,124807925784691),(1561,1044962122311000233),(1562,1013397337870123150),(1563,936862535235526815),(1564,8670987648019868508330),(1565,1058470171877425322),(1566,13023824698389683585038),(1567,1121529913046163637),(1568,1040428282691272873),(1569,10551947455322220896270),(1574,120410617757847),(1576,711654507125628958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539082,get4 s2539082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1662033c163108d 0xb14150409f80f2 0x174c42040d3844a 0x25ba077c0570972) (w 0x174c02b40ff8456 0x5f62b085ca8293 0xaa62aa83810ab9 0x1caa2c6c30f0739)) (q (w 0x10c45046b78776 0x19e03387da8d8f 0x1bce1dd8c3d09a9 0x297a380c2cd0ee5) (w 0x2244cf48bd86c6 0x24e61dd839a91cb 0xaa42aa8a2d0569 0x250651c85d09277))) (q (q (w 0x230443749658586 0x15742aa83490abe 0x178c31048c18776 0x32c15c496f8362) (w 0x26860db8afc92eb 0x29324f1c79502b1 0xb34091848b05d6 0x27b630a84f285d7)) (q (w 0x27be2cb8ac10e29 0x5e6083804f02f1 0x14aa502cbb30649 0x13d42934a0989ea) (w 0x285612d82b09417 0x80a50bc07d0b31 0x14aa516c195031e 0x1ec1414a39860e)))) (q (q (q (w 0x6dc51782b49477 0x285612a8a14947f 0x152520c0c70fe1 0x1ff2523ca5102ea) (w 0xd441cc4a5f8ba6 0x2a4605d89cc9507 0x2732549c3fb14a1 0x63c10349cd818e)) (q (w 0x2b3e1f783049547 0x1dc258ac0cb0569 0x1f8258bc483092a 0xd2c5594b8d89da) (w 0x6f461d4b9d86a6 0x30060de855c97e3 0x2cb2592c59d1649 0x2cb628382fd0a12))) (q (q (w 0x12b2601ca1f138d 0x26da61dc2f905f6 0x285c3e449b7962e 0x30f62b08798942f) (w 0xf461e883d30609 0xf4e0a681c31459 0xd4444d86830735 0xa2c3a04c458976)) (q (w 0x2c72624c785188f 0x1d0258ec4c500ae 0xd442334c4b825a 0x1a3e2b0868e989f) (w 0x1d02629c4830f1d 0x224262ac7610242 0x28aa1a3c3470676 0x169c12189e302e2))))) (q (q (q (q (w 0x315e27a85950b36 0x1f24109810b13d1 0x28ac3c1806d00fa 0x5c40c8802b00a2) (w 0xe1c1c583ab031a 0xd8429b8b930a4e 0x16942d3830513c6 0x13d459d84f50f2a)) (q (w 0x2c8a036c1a1063e 0x1b40ee8b9306c2 0x2c8a036c31f0f2a 0x13d43ca806d0552) (w 0x14dc293406d863e 0xe1e62b89e30323 0xc141b08b930ad6 0x1b42ca85a50b4e))) (q (q (w 0x1b618f84f50f2a 0x6e43c1c53b17bd 0x1b43ce49e9829a 0x2c8e0718c5080db) (w 0x7e259dc3fd06cd 0x27bc13e4c519232 0xbe459d833e98af 0x1b41fd832500da)) (q (w 0x2e4c0ee83869677 0x2cc21c3c79d09ea 0x278c29b852702e2 0x1a12598c79d09ea) (w 0x38c437876116de 0x174c03d80710f22 0x1e1c111878b060e 0x1e3c59881d90376)))) (q (q (q (w 0xd241b1837f0706 0x1e5418282a9070e 0x1e742d385a500da 0x2c8a071c4f50b36) (w 0x1c0c2e485cb08fa 0x228c2af81e903ce 0x53445a81b90aaa 0x15b42aa438789ea)) (q (w 0x1c43c383871662 0xc844a2824300f6 0x166c07182f90a6a 0x13d42ce85a71676) (w 0x13d4332879d00da 0x1c62d3866480db 0x1e72071c27d0c2d 0x38a038c4f500e2))) (q (q (w 0x104c2c885ad0b6a 0x64c03889e30372 0x1b429580791122 0x13d403f859709ea) (w 0xe1e120861681c7 0x6e41c380e30b35 0x14ac0c9807113c6 0x1c6036889109ea)) (q (w 0x38e17d85a515b9 0x38c45285350609 0x22443ca807f0b2a 0x13d403882a900da) (w 0xc1429a8b0281c7 0xaa407185971582 0x1b444880710aaa 0xeaa036c79509ea)))))) (q (q (q (q (q (w 0x1341d5407186ca 0x54c16b40e3879e 0xa2c58642d585aa 0x22c458542d7825a) (w 0xf8c346438789da 0x16d61a1853a8b23 0x172604b8a3b16a5 0x1a363a684451025)) (q (w 0x1d6a458c07d0871 0x166a45ac849088a 0x1b43cd4a3b89ee 0x2c36046874095bb) (w 0x2c8e0cc8193040d 0x2cc617c836b10e5 0x26ca59dc10d17fd 0x31c08449b3812e))) (q (q (w 0x11f423a89b696df 0x184c001816c97ff 0x14cc36486cb0c32 0x1e42001c501030a) (w 0x6164798721025e 0x1f5a364c0430fa9 0x114c53046cb984e 0x298620d8bf291e7)) (q (w 0x1a2a5ecc0c917b1 0xb3c041468b897a 0x1ef625c87bc8107 0x23a25b4c4b316d1) (w 0x13045e348e9897a 0x309e25b889a978f 0x1bda452c9ad1149 0xbbc1ad46f78a0a)))) (q (q (q (w 0x1c6625d871886b7 0x3fa4b7c14112dd 0x49c5eb40ff823e 0x300e0648c0297af) (w 0x2daa5c8c4bf1721 0x12c44554b6b8a06 0x57e09f815e9157 0x1aca573c4c115cd)) (q (w 0x130c5f146b38986 0x12ce2598b5c97c7 0x222a3e2c4b90f89 0x12d449c488b88ae) (w 0x2d7625a8bdc9273 0x1bca50bc243142d 0x12d459e46f3896a 0x1bee25d86fa967b))) (q (q (w 0xbaa4e1c04f1385 0x12e42c842eb8436 0x17742fa80468b23 0x3166236836a97bb) (w 0x316e56085ad0b2d 0x31763e880890e91 0x11d2071c36501c5 0xc944484c5f88fa)) (q (w 0x318e276851698c3 0x81a632c3650671 0x1a72633c02b02b6 0x25645264c698a16) (w 0x2ec5a94c6b8d56 0x25c120828298db 0x31c6598832898df 0x2ecc29d49c39386))))) (q (q (q (q (w 0x2efc5a94c738a4e 0x1341d64c75812e 0x31e60df855498ef 0x205a367c6cf0a65) (w 0x23da63dc731077e 0x8d413d48f78092 0x1554154856c98fb 0x320642e815898ff)) (q (w 0x2efa502ca050a55 0x25c4b58bbf812e 0x27f64da89fc9907 0x212c41a87bd104d) (w 0x321e1a8854a990b 0x27ba644c1bd15f9 0xf8c2c449ef847e 0x32362528a729917))) (q (q (w 0x562647c50702b1 0x104c2d542338466 0x1dfc24588408827 0x324e0e48be49923) (w 0x31ac5ae4c958042 0x325e062847698d7 0xae415a82d10465 0x326603a82b88467)) (q (w 0x299264dcbbd0cd5 0x299621c843d0676 0x155264ec23d0561 0x1c8264fcc7f03c6) (w 0x1d413e4ca1842a 0x32961a4847a9947 0x317a653c17504f5 0x2c942e64c5f87b6)))) (q (q (q (w 0x1a843818b2588ca 0x1e2a654c89b1146 0x1b43cc4cab861e 0x274512406d8f36) (w 0x32be1158270995b 0x285650a8a2d191d 0x28b644d8683073d 0x32c62b082cd0b9d)) (q (w 0xe9a0a4c1490ebd 0x562235c43708d6 0x206c0ac4cb390aa 0x20740b187d4996b) (w 0x32e60538770996f 0x20d251ac1ab1469 0x32e265dc81706a2 0x2243a74cb98162))) (q (q (w 0x2c43b04cbd8126 0x12f43c54cbf8156 0x22c3f64cc18976 0x1b2a661c7490f0e) (w 0x2243ac46cb997a 0x21140ac4cbd82c6 0x25864b081f6998b 0xe6a428c85102b1)) (q (w 0x152248cc1f71232 0x10342e84cc78692 0x1f9c0b18862881b 0x127e1fb849e9993) (w 0x9ca4c4c4c31311 0x645084ccb8126 0x2cea666c1f903ea 0x24c4a64b3b814e))))))) (q (q (q (q (q (q (w 0xae42a88aaa929b 0x333e0668c1907fa 0x27be4f785b315a1 0x1c52568c5b30b31) (w 0x84c1734715882e 0x334e08a875299a3 0x3356145811505c9 0xa84151801d0365)) (q (w 0x90404f827c99af 0x27e03b809e99b3 0x205a1c5c38b0ad9 0x10c4d74cdb8086) (w 0x32163498c84935f 0xe6c187835110bd 0x8fc2cc4cdd873a 0xa2c51086be99bf))) (q (q (w 0x2c1e03f8b069443 0x228a53ac15314e9 0x25943f64ce180ae 0x20ba671c223047e) (w 0x13ac2af853f0aa6 0x2cdc2cb453f8692 0x15c2758ce30b36 0x15744174b378ba6)) (q (w 0xd2427581a10a86 0x204c3828b7499c7 0x1f5c0b1840c8e0b 0x174c02b8ce3166e) (w 0xeec3824b378426 0x84c20647058762 0x1f5c0b185d300ae 0x339e246866899cb)))) (q (q (q (w 0x2bba674c3651049 0x32243f64aef8592 0x40a675c2bb0586 0x33be05e8ced980e) (w 0x155463f81e715f9 0x6842a44cf1837a 0xeac0d08cc699e7 0x1be2663c04d040a)) (q (w 0x33bc3b74cf5977a 0x42c08e81270f1a 0x1fb417182e90576 0x15c2e84cef91f6) (w 0x33de32e88330ba6 0x7d467cc0190369 0x15ec28981f90ad2 0x27745d74cfb8afa))) (q (q (w 0xa341f08b6a99fb 0x20943a78ab7051e 0x15f429f87050786 0x143c3d388010af2) (w 0x1b7c41884eb104e 0x20cc2e980571146 0x33a64808ce899ff 0x24ec46080a31026)) (q (w 0x7d40d08ce30aba 0x174c41385110a26 0x13ac4198cf10f7e 0x18bc3508cff0a27) (w 0x174c02b85d11136 0x2aac67248c19066 0x2adc2aa83db0342 0x1c142bc88250abe))))) (q (q (q (q (w 0x18bc3508cfb0a26 0x228c2e8889b0dbe 0x33c43df8b370a1e 0x15fc27986bb0c46) (w 0x15c67e87ed1182 0x209c67b8cef09d6 0x144e41788330ba6 0x1c0c460cba317a5)) (q (w 0x8a45b54b379146 0x21bc0d0832f12ca 0x20042af853f0aaa 0x245c41384eb0f4e) (w 0x20cc2e980571616 0x2b7c2888bcc8a7f 0x27fc409853f0aee 0x26d441488011062))) (q (q (w 0x1c1402b8b0b122e 0x174c413882f104a 0x1446275850f1066 0x188c5de824719ad) (w 0x14442bf84f30d76 0x12344128705115a 0x17bc59b84830922 0x143c3d388290ba2)) (q (w 0x1fb410c821700ae 0x277467b82e519e2 0x1efc67585d3104e 0x20bc41985130426) (w 0x132c526451189d6 0x1c0c32a82c3175e 0x2a5a289c6df14ae 0x120c5268c1505ba)))) (q (q (q (w 0x2d5c412453f8ac2 0xf0428987ed0a7e 0x1c0c6778a5715be 0x200445186550dbe) (w 0x209c02b84eb1052 0x20c441985610ba6 0x1bda29fc51109da 0xb94248848d049e)) (q (w 0x1c162b08a4d0b96 0x2e8e248848d0cd5 0x2ac41e084070ded 0x2ef45d18bd31602) (w 0x1c0c56f87050592 0x158445186550dbe 0x204c1d88cc68e0b 0x93c67a85a2998f))) (q (q (w 0x14fc4ee870499c7 0x20a4400851109da 0x174c41380570f4e 0x68463f45119066) (w 0x1c162e988328a7f 0x33960fa8cf903f1 0x3382673c49119cd 0xa3c3a74cf58e0a)) (q (w 0xb9c16482cb0bce 0x27743d3882919de 0x1c144138cf719f3 0x33ee28884ef0d76) (w 0x33f667882130f7d 0xb94123864919ad 0x84c10b8bbd13ba 0x20a42e98057104e)))))) (q (q (q (q (q (w 0x192616186230f4e 0x1aec67d8cf71066 0x1fb267fc51109de 0x20bc2758cff19fa) (w 0x174c6704cfb99f6 0x3384289882699c3 0x33ec4198cfd8ba6 0x1a3c19b88ac99ff)) (q (w 0x93c5de8ba30786 0x277452685cb05ca 0x338402b88270e06 0x1e9c41488010ba6) (w 0x33fc4198d018ac2 0x1fb41618cf719f6 0x277468082e699ff 0x20cc681c5d3104e))) (q (q (w 0x1b3a682ccfb19ee 0x295c2bc83c30316 0x15843d3882919de 0x2d7466384d29a0f) (w 0x120c64b8824998f 0x15241a48cc708fa 0x1efc3968afd0342 0x341c10582130436)) (q (w 0x27742b08b0b0dae 0x15c41386a90dbe 0x1dbc41985d319c2 0xaec16482cb059a) (w 0x33ec67b8cff1a0a 0x2c0b645118a22 0xaca0b6c1f503ee 0x5aa663c0c1046e)))) (q (q (q (w 0x2c8c6394cf7801e 0x1b2c3c64cfb8a4e 0x5d42dc80fc99ff 0x21f2682c9070b73) (w 0x209c4ee805719d6 0xeec5214ceb8ba6 0x842418491091a 0x151c5268a5715be)) (q (w 0x26f44ac89b50d36 0x2ebc28986570cb2 0x2f92289c5610586 0xb2416585310042) (w 0xb9c2bc869b0a8e 0x2c2c32a86df0dae 0x20b428985611146 0x2774675882f1a0a))) (q (q (w 0x20042e98057104e 0x7ac28887a71052 0x33e0678a248a27 0x241c0ba8c73033a) (w 0x144e2898832833b 0x15c6788b790fd9 0x290e2e9882713ba 0x151c14482871929)) (q (w 0x1b5c67782e70d36 0x20a44518b0b0caa 0x33f42b085110f4e 0x209c4ee8a43105e) (w 0x1f5c0f585d300ae 0x20c2289c5131066 0x9ec5e582230b16 0xb9c0ad82850b86))))) (q (q (q (q (w 0x1bac32a81f519de 0x2c2c57b88a3126e 0x15c5bc87ed0a22 0x15540d0882713ba) (w 0x290e2e987bf0abe 0x19a414884471561 0x18340a5864319ce 0xf040c582c90596)) (q (w 0x15ec67782e7066a 0x228c4da86550af2 0x1e9c41488011616 0x174c41389dd00ae) (w 0x290e1328a430c1b 0x33ae05e813319d9 0x144e2898a431065 0x15c3eb82d70e9d))) (q (q (w 0x2d92521c5d3104e 0x290c4194b65818a 0x20ca289c82f0a26 0x99428985610c1a) (w 0x2c042038ab09487 0xf0c0a58ce70cd2 0xa2414382cb0782 0x27746778d0314ae)) (q (w 0x15c41386550dbe 0x20a440085d319c2 0x20cc677c5610f4e 0x144e52187d70a26) (w 0x5b62ef861902d9 0x1dba3ebc3f10609 0x120c24a882516ca 0x1340384a4388fa)))) (q (q (q (w 0xeec1e288130e5a 0xcbc5d04b658762 0x12445218ba31026 0x200426a84d30906) (w 0x33f633c882f1052 0x154415a80a319d1 0xff45134ce98692 0x34164ee88269a07)) (q (w 0x341e0ba804d13e1 0x19545d787051a09 0x10045f44d0599ea 0x19ac5d1859f1562) (w 0x245c67e83c10786 0x209c58589dd19f2 0x1444414880100ae 0x144c27a88310e0a))) (q (q (w 0x1fb467a86a90caa 0x134a382c82f1a0a 0x145267cc57b0b8e 0x26042b78ce90d4e) (w 0x2c2c57b8c150d86 0xec428888291002 0x204c52183c30782 0x204c52184d10776)) (q (w 0xb9c15d8cf90776 0x174c02b882713ba 0x20b427c857f1066 0x144c68287ed0e0a) (w 0x1c0c36f86a90caa 0x1832289c82f19ea 0x144c419856119de 0x22dc3eb88308a27)))))))) (q (q (q (q (q (q (q (w 0x17044098b991842 0xcdc19785771742 0x1a245b2832b115a 0x1924412866b0cf2) (w 0x11f42418491091a 0x26d448b865d0dd6 0x2c2c2e88af7166e 0x20ac41488010586)) (q (w 0x15c10d872d0a22 0x1efc2e9882713ba 0x15be41785130426 0x1fc513847d166d) (w 0x1ac441280cd0572 0x124409878d0776 0x2bf410282bb009a 0x27742b787ed037a))) (q (q (w 0x82c2e98057104e 0x86c39682130f7e 0x4122b7c82f0a26 0x15bc419460d8092) (w 0xb241618c948adf 0x1b5c680869b0a8e 0x15846708b0b0caa 0x1e9c41485d300ae)) (q (w 0x144c10c82130a22 0x151a288c8330ade 0x19c418d45138dae 0xa144bc456f8bca) (w 0x25c5f6464982ea 0xff42cc46a782ea 0x1e9e05685d68e0b 0x13d40c8c1710321)))) (q (q (q (w 0x1f5e053876e8f7f 0x209e2b085131615 0x20ae25b811d169d 0x247a4bcc32f0a29) (w 0x25aa4eec94506ca 0xec45334a438146 0x25644c08b24966f 0x2d960158206964b)) (q (w 0x8025ccc49b17a1 0x56c31c4bd182b6 0x18e610282070342 0x175a59fc3c5167d) (w 0xfc2eb4c95811e 0x120c48d4ce1815a 0x326a674c4b70162 0x18642ef4c9b8782))) (q (q (w 0x21cc1ec83aa8c33 0x33be1098b7887b3 0x250267ac7a70bbd 0xdc2f149418356) (w 0x68c0fa4cf9807a 0x15e419a853299fb 0x34060e681d30af6 0x7da682ccf90295)) (q (w 0x2c459248d391a6 0x3426058894b0906 0x342e30986990895 0x78e0eb81e30ab1) (w 0xa82686c1ab0541 0xedc1cc4c0b9816 0x19e4335835d0616 0x3446043887e9a1f))))) (q (q (q (q (w 0x2ef4689c22919ad 0x5d40674d158c46 0x345e276858e819f 0x152a68cc3490751) (w 0x346e2768af70da6 0x2ec268ec30b0a29 0x5bc07e4bb18482 0x8c631a82309a3f)) (q (w 0xacc15c81d905b1 0x17742fb80b88c6b 0xbb4178842e8173 0x7c410380008bef) (w 0x3486105802b02b6 0x1732118c1430461 0x15ac2ac4d238906 0x3496166876c8ad7))) (q (q (w 0x177a693c30f1405 0xfc05c4d29850e 0xf1435b4d2b8072 0x34b64c188468d6f) (w 0x2f0a697c5370a51 0x8741024bc38906 0x1e12699c1b71a63 0x1ea405c46c98d92)) (q (w 0x107c3658b0c9a6b 0x34de02180f4961b 0x34e610f816f040d 0x119269dc21310f9) (w 0x255269ec6a10846 0x34f444f495582c6 0x10aa69ecab11136 0x2ac444f869308be)))) (q (q (q (w 0x26b442c4d3f9136 0x26b61098b2e90b3 0x2cbe4d686e716b9 0x233a6a0c4830e5d) (w 0x19aa6a1cb5d1226 0x175a247c493091e 0x34f2249c0410076 0x31442c64d3d8162)) (q (w 0x88c3604c5182c6 0x17b40f788e89a8b 0xb0c44d8b791656 0xa141404d478162) (w 0x35260fc82e902b6 0x352e41280930fb1 0x119a6a6c5ed1885 0x2bdc5e9898106e2))) (q (q (w 0x2bbc5d14d4f8902 0x354e166877e9aa3 0x219a6aac0b10fa1 0xcd437b49f393e6) (w 0x27864f082749aaf 0x146a6acc22b0d81 0x158440f4d5b861e 0x8ac1f1858e9abb)) (q (w 0x3586241883c9abf 0xea26b1c0b30bc5 0x11f423c4d658056 0x359e1ef866088f3) (w 0x11a2153c1ab054d 0x5626b4c0af06ae 0x58c63141d783ae 0x1fac02187869ad7)))))) (q (q (q (q (q (w 0x35be2858c789adb 0x312a3ebc7d70fd9 0x22c69f4c4b823a 0x22c3af4d3f888a) (w 0x45c088873e9ae3 0x20e40ac411198aa 0x35ce39a815898ab 0x1d626bac4950ed9)) (q (w 0x35742e74d77888a 0x35ee1b28a2a9af3 0x10ea6bec5230879 0x10c3794d7f8eca) (w 0xc8c3278d7e8de7 0x193c3b2812a9aff 0x35fa095c50f0646 0x14242924d7f8a1e))) (q (q (w 0x360e191843a9b03 0x1d326c2c323117d 0x15845804d878776 0x362e3bb81589b13) (w 0x20ba6c6c3c50e3d 0x11143f64d8f916a 0x11143b74d918e92 0x1c8c02a4d938e7e)) (q (w 0x1a41a2801480ab 0x154083406380c6 0x208a02ac09d0206 0x3162034c73d006a) (w 0x7a41c5434586fe 0xe2e1678cc683d3 0x1632586c2651619 0x12ec541458d897e)))) (q (q (q (w 0x12f625e8d689507 0x26ba440c0771101 0x90c66749af8986 0x2cfe2588b3e98b3) (w 0x2f92367c5010d9d 0x5046494be58282 0x331e4018d349927 0x337225bc4b71235)) (q (w 0x51c68044b98972 0x246e0a189e4828f 0x28b2363c4c30d8d 0x130405249e58976) (w 0x28b62588d08814b 0x313a2cac4f50b29 0x12c45e144bb8976 0x19ee093867a8963))) (q (q (w 0xe6a25ac4b51a1d 0xef42c64bc3877a 0x333e0ee8158989f 0x1e5a66ec5611091) (w 0xc3c41d4cab9956 0x34261df858c9a03 0x1cf443180691046 0x17de2fb880080d3)) (q (w 0x94a63fc1e718fd 0x1dca129c5170026 0xc1c5ad410d821a 0x343e1e28d4096b7) (w 0xa8a095c12b1afd 0x2ca269ac2c7014e 0x46c2554d69847a 0x35fe0db81588237))))) (q (q (q (q (w 0x259a6cac2411651 0x4b43a449678136 0x36660988b529b2f 0x4f26cdc07f0505) (w 0x1bfc23a4d9d8092 0x189631282e68dff 0x367e0de823d0571 0x17526d0c11d0f15)) (q (w 0x120c4604da3898a 0x228c3818b790586 0x36961b288c69183 0x163a6d3c09d0f39) (w 0x345a6d4c143028a 0x36740844d1787c6 0x1fc5784d9d8206 0x1ec03e859a95e3))) (q (q (w 0x36b623e84709b57 0x36be097812d0e39 0x36c63cc84bb0f15 0x129a6d9c4ed190d) (w 0x4743ca4db5953a 0x36de04d849e8f2b 0x34326dcc133020d 0x195414186470446)) (q (w 0x6ac31282e702b6 0x1e64260882e9b77 0x1e3c26188149b7b 0xb046dd44c39982) (w 0x23ae11f88ea9983 0x35fa6ddc1150e99 0x36fe1038209032a 0x35ba6e0c0ef0a21)))) (q (q (q (w 0x26726b7c50702aa 0x174c4524dc38ba6 0x219c660877e9b8b 0x370c02b4cc18ffa) (w 0x294c5678a4e9b8f 0x294e53e8470949f 0x29f61af885d149d 0x115453e84db1185)) (q (w 0x26c1fc896714a2 0x266253ecdc700ae 0x29f602b8a7d0ba6 0x27162a289c50aed) (w 0x230a567c0c90631 0x12fc41143818702 0x2744fc44bf9066 0x32451486fe9b8f))) (q (q (w 0x137c4bb46ff94fa 0x15c37f8a7d1b93 0x1bfc6e384bf0dff 0x1bfe02b85d314fa) (w 0x2c1c4594dcb9b82 0x373604e8a2914b6 0xa0c272816f02f1 0x1f403d84391166)) (q (w 0x5e604e80571b9a 0x29f2459ccc10f9d 0x2a2a0bccdcb02f2 0x330602b8a7d8ba6) (w 0x27e20bcc6ff02f2 0xb1c51a46ff8136 0x13043eb87ed0ede 0xc7c3b247d78f3a))))))) (q (q (q (q (q (q (w 0x103c1fe830509f6 0x28d40ba863a8fdb 0x1d403d82c30506 0x289c23a87870146) (w 0x27746de834902f2 0x1f5a4fcc91f1186 0x18ec38d898b026e 0xc14274819d063e)) (q (w 0xff41f987ed09f6 0xd7c6de856113f2 0x1304461834913ba 0x247c02b85d30a22) (w 0x4de0bc8945131a 0x56c3ebc21303f1 0x6745d9862f0c76 0x27542e784eb0e1a))) (q (q (w 0x14442608761059a 0xd2401585610ba6 0x2a841d383ad1b7a 0x126424e8305063e) (w 0x15c09b847d0936 0x5e44a2898d123e 0x1d966c08764826f 0x21b41b2871b1165)) (q (w 0x239c0858133026a 0x3244bb8a291186 0x4dc02b85d3012e 0x1fb46e480568fdb) (w 0x12fa09bcdc1026e 0x4de09b80570ba6 0x13ec3f6c09b1695 0x114c53986111172)))) (q (q (q (w 0x193c1918bfd08aa 0x4dc0bc850f00ae 0x262e1fc8a269167 0x266a4eac2130af1) (w 0x296c4b349f99166 0x4dc064809d00ae 0x29f402b85d313f2 0x40a09bc0571166)) (q (w 0x13844b348b380fa 0x25144fcc13700ae 0x130439644c38986 0x2ff2260c2151942) (w 0xf1c287864f14e6 0x5e42618057026e 0x22e41d088c28e5b 0x247c1e5817909f6))) (q (q (w 0x174c09b84c3131a 0x277446148b980ae 0x22e6396891f1172 0x15c26c8bfd02f1) (w 0x263449744d9826e 0x4dc02b84d9123e 0x295a26cc8b90986 0x263c36f863b0982)) (q (w 0x27142a2852d137a 0xe842b08bb109d6 0x1c3c2388dbd0692 0x26344a1892f07e2) (w 0xf3c26c872d123e 0xec40bc80570986 0x5d42e444c1826e 0x113c27183d100aa))))) (q (q (q (q (w 0x5e4260813700ae 0x22cc2604055950e 0x130c27381368987 0x2744fc80550872) (w 0x29da02ac0570982 0x1541e3864f0646 0x5e42878057013a 0x25da02ac4c1026e)) (q (w 0x4dc02b84c109ce 0x2e2202ac0551b82 0x174c4cd41378642 0x2d2455d417980ae) (w 0x130e1af8a728983 0x293a218c43108e1 0x15c42e83f914de 0x5e42e988c306be))) (q (q (w 0x136602b8dc300ae 0x138e22a885d14e5 0x29ca26cc4d91331 0x174c26c45c986c2) (w 0x2c3467f44d980ae 0x1c3e42e83048c77 0x25ca396c45508a6 0x1dfc3e782cd1992)) (q (w 0xc7438748b380aa 0x126c2e984db08d6 0x13640bc80570932 0x15c26e84d882f3) (w 0x15c2e9899d02f2 0x29e45aa41799332 0x5e2235ca9d114a 0x33b20bcc0570ba6)))) (q (q (q (w 0x48c38e449b8196 0x2a2c601817889b3 0x9226ec05709ca 0x962ac838d03b6) (w 0x1ff43bf811f0dc5 0x28c06580bf10d2 0x1d7c53188bd07ee 0x15446b89150e5a)) (q (w 0x137402b844f02f2 0x15446b41db9516 0x13761df8b10871b 0x137207cc0f908e9) (w 0x1dfc39e8abd0436 0x13a40858133026a 0xe3453d817900ae 0x15c411885d10ce))) (q (q (w 0xd8c01244dd83b6 0x5e407c8438804b 0x19644fe802481f3 0x2af410d83bf060a) (w 0x3e43bf873d07d6 0x13a40858133026a 0xe3442e817900ae 0x1374411885d14f6)) (q (w 0x12fc54581db00ae 0x47c094871e804b 0x42c46b8abc83b7 0x31c4dd438d80aa) (w 0x13c61b843312d6 0x1bd226ec17900aa 0x1bd60bc86e38132 0x219c3bf82eb0e79)))))) (q (q (q (q (q (w 0x4d446a82eb9082 0x1540bc89150266 0x1c8c52d470f80ae 0x1cb602b81790132) (w 0x1cb427b83fb1b89 0x15c01286f5089e 0x4141a283aa8deb 0x12c175434582f2)) (q (w 0x13a4251834511aa 0x1c3c02a8179122a 0x1cfa175c057004a 0x10cc45f434589b2) (w 0x15c2278179020e 0x1f3c09489d08867 0x12c3af873d10c6 0x137446a84330056))) (q (q (w 0x1bd427d812b05d6 0x1540bc8915004a 0x293a175c85d0e1e 0x299c1b084d98132) (w 0x15a26ec17900ae 0x22ca26cc17909b2 0xeac015804b10da 0x42c26e84d906c2)) (q (w 0x10e403e81030266 0x15c0bc8bfd0132 0x218a26ec85d09b3 0x20443af873d0d7a) (w 0x2ccc4e687fd0f6a 0x12c183817900ae 0x17242198a67074e 0xbac26e872d09ca)))) (q (q (q (w 0x1540bc8915004a 0x3e2175c85d00ae 0x29ec27480f987f2 0x10c2219c05705d6) (w 0x217453d84330986 0xbae012805705d6 0x5e423b80fb0755 0x10c6567830481f7)) (q (w 0x10c2219c3fd11cd 0x15c0bc8a7b1732 0xbac28880ef004a 0x1364566402590ba) (w 0x15c2888453063a 0x3bc01282fd05f2 0x86c36842eb9516 0xbac26f80f88863))) (q (q (w 0x3e602b802508a6 0xbac07c865102f1 0xa2229c4bf01f3 0x196032806b03c2) (w 0xbac02b84df0865 0x30dc30b406b82f2 0x940bc8055063e 0x2fe432a41e188a6)) (q (w 0x218c433838d09da 0x13ec0f088690efe 0x3ec1a4836500d6 0x4cc22982eb09be) (w 0x18f2035c05702f2 0x12743bf8867059a 0x3241fe847508fa 0x2a841d384eb0692))))) (q (q (q (q (w 0x5e402b831f03c2 0x3ee1758453004a 0xbec27b83fd1149 0x9607d82eb004a) (w 0x15c012836517b1 0x9622982eb02f2 0xac02786e90f9d 0x47c3fe80cb020a)) (q (w 0x21a43bf808d01fe 0x5e402a88330fce 0x9403580f908a6 0x5241758057093a) (w 0x32450f88e6804b 0x1ac1758179004a 0x1ae370886a804b 0x3e63b48cb10ff1))) (q (q (w 0x9602b85d30049 0xec410d8b111119 0x3fe43380fb804a 0xf3c39e805511ae) (w 0x1d7c01280571982 0xda20f0c0570ba6 0x1cf2175c47706fa 0xf440a488d701fe)) (q (w 0x9402a80570932 0xbac01240ff83c2 0x48c511414983c2 0x219c39e87fd0efe) (w 0xf440a480cb017e 0x15c07f84c107d6 0x78401283b102f2 0x5e409a865081ff)))) (q (q (q (w 0xbf418083d700ae 0x3fe0f0802501fe 0x48e012892f00ad 0xc1453983eb14a5) (w 0x9402b83cb078e 0x217407f81e10246 0x3fe25f80570ba6 0x1f9c3af88d501f5)) (q (w 0xf3c39e886700aa 0x174c012805701fe 0x139c328405580ae 0x12fc012817900ae) (w 0x3ee02b85d31982 0x26446d83a30875 0x15c0bc84e109ce 0x3ec0778511004a))) (q (q (w 0x141c53d88c281df 0x154077836516ea 0x15c07d83cb078e 0x76c1a24025804a) (w 0x1d2408f876880ab 0x3be01288a280af 0x1e6207dca4d1079 0x3fe3c7878b0df6)) (q (w 0x48e01280b108c9 0x21220a4cda1102d 0x31ec2184179823a 0x76e42487310586) (w 0x29320f0c12f0e5d 0x1e44161868b1256 0xbae41a88491976 0x1e6217ec11d0f1d))))))))) (q (q (q (q (q (q (q (q (w 0x248425d434582f2 0xe3605184ba86d3 0xe8e1428c7511d9 0x12ec1e5c0251139) (w 0x1d4408f877087af 0x10ce08a873e8863 0x1d6a229c12d0e99 0x114c26844bf825a)) (q (w 0xb0c6bc870b1222 0x130616180fa88a7 0xeec261cb7f0e15 0x2ac2260c0250982) (w 0x130c52644d9804a 0xd1401282c30776 0x32a2261c4c509b2 0x12b2262c0251a8a))) (q (q (w 0x2edc27a8389153a 0x3354044887a89bb 0x141c63444e1804a 0x18f64a58b2489cf) (w 0x129a328c02516f1 0x118a345c2f905f6 0x6ac686854b1626 0x26f4490864706a2)) (q (w 0x1b6c41a46bd804a 0x1ba646b8ae48dc3 0x36bc3a981290e61 0x2c416184c48deb) (w 0x58c31581fa8e17 0x312c3c8462b804a 0xbf617e88348e1f 0x2edc27a83891b69)))) (q (q (q (w 0x195c323863c8e5b 0x474669463d8caa 0x21ae10d87388f9f 0x1c722f8c0250be1) (w 0x223608c887b822a 0x131405886e30f39 0x18f2262c47d0586 0x141c62d463d804a)) (q (w 0x1314420489d82ae 0x212425f88c0898b 0x256416185cf0ac2 0x11f42e9802515ee) (w 0x142c25148b3898a 0x2edc59a84dd0e5a 0x1e2a45cc4c51166 0xcdc68e470b8e16))) (q (q (w 0x68415082490dee 0x101c2a9855909d6 0xe241618b3d0962 0x1e243c883490696) (w 0x48c23184a70f2e 0x9423e83db0822 0x1a2c371870b064e 0x260452c88b30ba6)) (q (w 0x174457b89330bde 0x13142bf847d1172 0x1af4381470b804a 0xc1c5f546bd949a) (w 0x26d454185450d0e 0x1c0c384897b137a 0xd4452685610776 0x293449584ba8e13))))) (q (q (q (q (w 0x22e64928a2c9167 0x2f4a262c5d30989 0x11f436d88bd804a 0x205426288350776) (w 0x945c344c58e16 0x10ce08784328e17 0xbaa45fc4db0989 0x1a2c22c42eb8986)) (q (w 0x116645f84c5082a 0x114e0128453102d 0x25642e78b3d19b9 0x2122261c02515ee) (w 0x4b445548c18d7a 0x1af43ad83bb0426 0x20d235ec2c31182 0x12456544c18982))) (q (q (w 0x76c42488b30262 0x19741458b8283b7 0x1d6c1dd84cf0d6a 0x32b448a81db0e12) (w 0xb0c35e80010b76 0x116422982eb0982 0x12a421f847d0e5a 0x76e01288bf098a)) (q (w 0x10fc23e82c30985 0x131421f88bf08a6 0x164c2ad42eb88fa 0x274528827d0342) (w 0xa3c0e887d51816 0x2e0c2e782850516 0x1aac32e85ef12b2 0x4b426889630d6a)))) (q (q (q (w 0x205c40c874d0586 0x302a229c0250afe 0x86410b8ae50516 0x17445bc89250cba) (w 0x68401282c315ee 0x1d4c421857f0ab2 0x130602488da88b3 0x84c1d188fd05c5)) (q (w 0x42c37a84c10002 0xe8e01282c308b2 0xe8c21f847d1679 0xbac23e843f08a6) (w 0x129c1c4837f03b6 0x76e2628415117e 0x1f6c57282851b29 0x2c408a84e10c7a))) (q (q (w 0x20d43c887530586 0x312c55842eb88fa 0x10fc23e81db05d6 0x76e01284c5117e) (w 0x1a6a175c3bb1029 0x1bec43343a386a2 0x5442848bde88a7 0x12fc42444598a0e)) (q (w 0x2d7438586a8897f 0x1dcc08787908983 0x334c3c844c38222 0xeec3c544c59896) (w 0x18f609387708ab7 0x2f4a35ec21305c5 0x185a385c0250ab6 0x1d32459c4f50642)))))) (q (q (q (q (q (w 0x235c17448bf963a 0x229427583a29183 0x17c438183db137a 0x1fe43b482cd01f2) (w 0x235c5a740f98fd6 0x47c3b045f1804a 0x17c246dc4330e82 0x12a426d8b051aa6)) (q (w 0x239c4e688da91cf 0x76c07c84a909be 0x2bfc6bc40f988fa 0x167436248e7804a) (w 0x2bdc6c486fb0da6 0x1dc2cc46c586a2 0x104420d8a6511fb 0x3e607c830305fe))) (q (q (w 0xc9a181c4110cbd 0x30ec26e865f87f6 0x3e625484db01f2 0x3ea48fc11f0ea1) (w 0xb3423e892b95fe 0x250e01280f90ee2 0x25a4599891f1a75 0xc0c256838906fe)) (q (w 0x1dc4166894309ba 0x30ec0ed80f90fde 0x1b1207cc0250952 0x58c3924303804a) (w 0x174c07c44ad8e6e 0x8e46bf40f98952 0xa0a11cc2b50566 0x90c38b44a98136)))) (q (q (q (w 0x1b166cb87f089bb 0x128a48fc6fb1091 0x4de42e84db026e 0x1752251c0c10f91) (w 0x295a09bc0f9026e 0x244436f8b5d05be 0x136e1dd86d9137a 0x295c00e83690dbd)) (q (w 0x1aec3118bbd0362 0x136c34d854909e2 0x15841dd82cb0592 0x1fcc3f883510e12) (w 0x143c3d187eb0ff2 0x2bc5f2436983d6 0x3c42a38287042e 0x182c4de82e505ce))) (q (q (w 0x1c34381817f0cba 0xaec1688d79191e 0x2f1421c80870946 0x207c40c84eb03d6) (w 0x17620bfc0251aba 0x35e415c87030342 0x164c25182bb01ae 0x1f540a4878b02fe)) (q (w 0x1b8c275881f1aba 0x11f42bf85d306d2 0xe8c4e98a4c82ff 0x36fc2df44db9092) (w 0x3d4691802b0b3a 0x1ad4355860b12b2 0x13041a8879916ba 0x136c62580250a0e))))) (q (q (q (q (w 0x128c291851d0576 0x2f1421c8437010e 0x1b8c27585d308fa 0x174c1b483fb02fe) (w 0x16620bfc47d0afe 0xfec0bf85b10486 0x11f42bf85d306d2 0x5d42d98bca82ff)) (q (w 0xda41fd817f19be 0x5fe23e857f0ba6 0x130640f8d5d0a8d 0x56226dc1711a5d) (w 0xc0425182d10322 0x5fc54e8c3f094e 0x76c2bf847d06d2 0x5fe07c81370ba6))) (q (q (w 0x1d340968bad0d7d 0xda601288170faa 0x176601283bb0739 0x42b08d97165d) (w 0x943f587f90fe2 0x11f42e984a30db3 0x1c2406b84dc8e13 0x1b6623e85d30db2)) (q (w 0x1d4c109804311c9 0x943ed88ed0f22 0x1c263c88753022a 0x76c09b817f0db1) (w 0x13ac56a413781f2 0x5c40c889bd0406 0x1b4462a87030416 0xaec16782d101f6)))) (q (q (q (w 0xeec41e85610946 0x1f0436d8b2e82ff 0x21042e9883502fe 0x20543f7883d0ac2) (w 0x3e40ed847d026e 0x3e425187fc826f 0x114c473417f83b6 0x22941ed847d0576)) (q (w 0x4dc0bf84f7153a 0x11f415d892a82ff 0x5fc3f784a3004a 0xc0a0bfc0f903b6) (w 0x114e3f587f908fa 0x22fa0bfc5d302fd 0x256436f8adf182a 0x357440e8af71146))) (q (q (w 0x9440b88190ffe 0x128c06d89cc8da3 0xc0c59e88488db3 0xeec3584303887e) (w 0x247c07f86fb02f2 0x1b64181832707b6 0x129c1b786d10d16 0x114c0bf84f7153a)) (q (w 0x15fc07c813703b6 0x14bc60a40ff88fa 0x2bdc59e868f12b2 0xeec2b088371006) (w 0x129c41a836f004a 0x2a742bf847d02fe 0x3fc41d883d102a 0x1ff207fc13709ee))))))) (q (q (q (q (q (q (w 0x2f45dc413783b6 0xb9415d8afc82f3 0x128c06b8bb882ff 0x35e07f81bd01f2) (w 0xc0e1c4837f12d1 0x114e2088415064d 0x11aa06bc0d7026d 0x116627a84591166)) (q (w 0x1e7466480430fad 0x2c2c49b80011046 0x9407f80d708b2 0x139c07c8c8d0dc6) (w 0x35e07c84a501fe 0x8fc44e8c8d1609 0x175409b80f901ae 0x104420d8cde81af))) (q (q (w 0x10462e980d6826f 0x228c35486c516b9 0x76c23e87eb0fe2 0x22020edc0250822) (w 0x2f4082810901b6 0xac10981f681b7 0x40bc81a101b6 0x36e01285d10c5e)) (q (w 0x1c2c5ae804312c1 0x36c38482131896 0x11f432f843f06d2 0x156401281a10002) (w 0xe2407c81db0606 0x1cb422984a706fe 0x36e208868b01fe 0x2c142dd85b119b1)))) (q (q (q (w 0x35e06b80db01f3 0x1e7206dc02517a9 0x1e1207fc84d023a 0x1c1a0bcc7db023a) (w 0x88c4ed41db804a 0x5d45128283050a 0x3c601280f08607 0x10a207ac02501e9)) (q (w 0x9426a437f804a 0x106e01284d08823 0x3da079c02501e5 0x9423340f7804a) (w 0x114e01284648853 0x134a22cc02508c5 0x942674463804a 0x10b6012842c88cb))) (q (q (w 0x10aa217c025085d 0x94234442b804a 0xe6e012839a88cf 0xe621cec0250739) (w 0x941cf4399804a 0x11a60128908873f 0x267a235c0251141 0x944c944a5804a)) (q (w 0x12ae01284aa894f 0x1742267c0251635 0x9449944d1804a 0x13560128af689a7) (w 0x2c2a273c0251135 0x945d045d1804a 0x1a2e0128b968cbf 0x227a368c0251611))))) (q (q (q (q (w 0x945a846d9804a 0x1c1e0128b948db7 0x2384c0251799 0x9417b4001804a) (w 0x1c2e01287c685ef 0x2592386c0251159 0x945eb472d804a 0x1a3e012868e8f83)) (q (w 0x2fa21c3c025070d 0x9416b47c7804a 0x226e012891885af 0x1b0244ec0251601) (w 0x9459d46c1804a 0x209e0128826913f 0x2ad2450c0251281 0x9467748a3804a))) (q (q (w 0x21f6012887c915b 0x346a459c0251649 0x9420648bf804a 0x23960128d3c881b) (w 0x3142473c02512a9 0x9433d4909804a 0x24660128d208cf7 0x2caa48fc0251a9d)) (q (w 0x946a3492b804a 0x25060128d3e9267 0x35624a1c0251a75 0x946c44945804a) (w 0x25560128bc29297 0x17da4b0c02515f1 0x9448545f7804a 0x258e0128aec9217)))) (q (q (q (w 0x34da4b2c02515e9 0x9408d498d804a 0x9601289228237 0x2491cd4d09cd) (w 0x1a4c216498f840a 0x1b2c31d87849327 0x19942d381588c77 0x266e10380009333)) (q (w 0x20ba4a8c951085d 0x3d225cc3510972 0xd7c498499d8066 0x26ee5f08bfc933f) (w 0xe724e2c9310792 0x226423149d196b6 0xcc10d84689133 0x111c224866a93a7))) (q (q (w 0x1126183839c888f 0x24edc9130821 0xb9414289dd819e 0x6e427d49f999a2) (w 0x27f610e8203140a 0x15ea511c2351651 0x1aa436f846306f6 0x1204231437b8782)) (q (w 0x9642094a298766 0x14e212cc27d0872 0x244420d433d867a 0x234c07a44138cb6) (w 0x234e096875c8a73 0x28b630086a90821 0x198251ac98d0776 0x60c0fa4a4f8806)))))) (q (q (q (q (q (w 0x3c0c18a1083eb 0x3cc0fc81f7003a 0x92c305862f01ea 0x28464be8462801f) (w 0x5b2529c18b0d9d 0x3c173416d83ea 0x3522007c65d05d2 0x16fa531c65d0c5e)) (q (w 0xaf4171425984b2 0x6a42f1814b050e 0x7dc0ae81610346 0x29be32e862f03f2) (w 0x3dc539c60b09a1 0x29e64ac84d494ef 0x21a253ec65d09a1 0x234c543c84b0ba6))) (q (q (w 0x2a2e0de8a3091a7 0x125a4edc3bb13b5 0x82c43e4a9d8d4a 0x10444be839c9563) (w 0xb346684ab58776 0xd0419d8aa09577 0x85610a88768683 0x326243bc48308b1)) (q (w 0x26042334acb847a 0x26a64d483ae959b 0x2b3e0668079138d 0x25524e0c2bb1381) (w 0x25561de846312fa 0x119a4bec3e303b5 0x2abc2334ad587c6 0x1a1430580f295db)))) (q (q (q (w 0x2bde0158d1895eb 0xe6a57cc0170bad 0x2bb44744af595ea 0x3bc5dd4aff8162) (w 0x2c261f184529603 0x1dca585c3e3085d 0x1382586c7f10dba 0x2c463ed87531356)) (q (w 0x118a589c6ed09a5 0x4542704b1b88fa 0x2c9607786de89c3 0x6f40bf4b2b8afa) (w 0x2cbe045874c82ff 0x22ca599c21b0af5 0x6e469848b38916 0x2cee08a8aa8966b))) (q (q (w 0x172a59ec69309cd 0x24c36c4b4994f2 0x3dc213839e9697 0x84c5804b4f8d06) (w 0x12e625c839a96a3 0x19821bcc37909a9 0x26042448487097a 0x135437d83110612)) (q (w 0x1f1a244c3510d66 0x152a25ec50509fe 0x12225aac141028a 0xf8c35984bd05da) (w 0xd4426a86d316aa 0x12f65a684d08913 0xaec5a6ca791499 0x29fe53f85d096b7))))) (q (q (q (q (w 0x3ca5bcc4830835 0x1f45e248899112 0x2e1e36b85d096ff 0x14a25a4c5611691) (w 0x8240cc802b0892 0x80a224c1711882 0xf142314b8982f6 0x2e5e1dd8410972b)) (q (w 0x139a372c21b0dc9 0xd4453f4b998d06 0x2eb624188bc9743 0x2ece16882cf02b1) (w 0xf8c5dbc35108cd 0x1f643ea87e31777 0x1e645dd879a9787 0x173a3cdc78b0f1e))) (q (q (w 0x3d43c24a7994f2 0x240d389e69777 0x1b6407982a50032 0x135449284e70bda) (w 0x1104221866a93cf 0xee41da866a978b 0xee603b89f4876b 0x22f25e6c4450821)) (q (w 0x264c2734bd3892a 0x19425eac30f1327 0xb0c53c4bd78436 0x2f66559837e94f3) (w 0xeac1d6833b1821 0x13cc0b2851a97d3 0x2fae08786dc82cb 0x5d403c84f71555)))) (q (q (q (w 0x129a5fcc1bd1796 0x2e1c2a54c3b821e 0x10b46a5878e970f 0x43c3bf4c518f8a) (w 0xaec4a1800098d3 0x9d263ac2b313ea 0x1fc4328822b1232 0x1344320846b18ea)) (q (w 0x1d403b808719a6 0x64442349199096 0x20c425815909da 0x11f45ff84eb013e) (w 0x2d2452685470b3a 0x1c5c15d81d90342 0x1dc42282b30572 0x174436b807900ea))) (q (q (w 0x337442484d512b2 0x212c50d8cae8107 0xb0c5a4859d013e 0x21242688641010e) (w 0x42c50d82e498eb 0x1fc415980830576 0x197403a807718ea 0x232c6964c7589a2)) (q (w 0x9ec3c881791232 0x56c0158285020a 0x10340fb82e30216 0x84c4a1865d0c5e) (w 0xaec0d0800109a2 0x1dc15982b913ea 0x37a0bcc07900ea 0x130c0dc847d05a6)))))))) (q (q (q (q (q (q (q (w 0x169c30682030b9a 0x166439880010b3a 0x212c105821b0426 0x32bc47d810b02b6) (w 0x21c50d82e504e6 0x1e4037807500ee 0x1344320865d0586 0x5e43f884d512b2)) (q (w 0x205c01f85e281bf 0x85c10c8a490296 0xb9c2358c1f106a 0x2cec08a80b1015a) (w 0x26c3a987910a22 0x182c06f87db012e 0x1fc416184d10cba 0x210c3d5880502f2))) (q (q (w 0x37e03c8075010e 0x21fc23e84751069 0xe2c0ac417994f2 0x76409d81391a72) (w 0xacc15c87170106 0x182c01581790fe2 0x1e4408a84d108d6 0x31d43ed80970ea6)) (q (w 0x21c42280df19ba 0x213403c807500ee 0x2c3416089028107 0x4ee11586d081bf) (w 0x8ac44f89271a69 0x32bc4a38ae482f3 0xbcc2a2880c85a7 0x102c2d1489f85de)))) (q (q (q (w 0x1c0c1618a790b96 0x17ac4d6490381de 0xafc67a80f28bd7 0x182c04782870512) (w 0x13442358b0110fa 0xa8c15e85de9233 0x34a2493c0ed192a 0x249c36c84cf0f4e)) (q (w 0x249e26885ef1236 0xafc1448039007e 0x195417382e91232 0x1c6c4e3491981de) (w 0x2244b2471b819a 0x17ae2f58cd0928f 0x129250dc36510e5 0x2fc263ac28b0112))) (q (q (w 0x87c0268c4109f2 0x2882646ca8b037a 0x10c1cf4c99811a 0x82c109899a9943) (w 0x24c4a88bc69953 0x274e08c89d292a3 0x228a660c2bb10f9 0x345c4094cd38776)) (q (w 0x2054410881f103a 0x211c08b875899ab 0x269c4234cef8f2e 0xb9c48e8d22934f) (w 0x1e64343878a923b 0x3436222871c99ff 0x253c26c8c5f0855 0x84c52b4d1b89a6))))) (q (q (q (q (w 0x2c2e1878b0a9a3b 0x2f92014c3830051 0x4b46c343838ac6 0x348615d89428ac7) (w 0x2472629cc530f21 0x24763c8878f0426 0x1e5a690cd210569 0x1e544224d2d8086)) (q (w 0x1ade35b8c7a8f2b 0x155263dcc531179 0xeec3464d2f837a 0x23a653988e89a63) (w 0x294a69bc48311c9 0x27640ac4d3b866a 0x5d45024d3d831e 0x11ac67086d89a7f))) (q (q (w 0xcb4198857699c3 0x1114046842c9a8b 0x243403a81069a8f 0x5f43cc4d49809e) (w 0x5f6077846b0e06 0xdf61d7837d0759 0x48e09185851a45 0x2d7e36c8b5f0d81)) (q (w 0xa0a3f6c3230fd9 0x8fc04f8cd91a7a 0x1f46028a8f03b2 0x29f41714cd999be) (w 0x29f636185d085c7 0x206c41185b319b1 0x2b2c0ec888099bf 0x35366dd878a9a47)))) (q (q (q (w 0x41098625012e 0xaec56581a117f2 0x8fc66f827d02b6 0x8fc66f827d1102) (w 0x32d414a882299bf 0x220412d8acb03b2 0x2a3666f8a8d1796 0x257266fc2bb0979)) (q (w 0x2a3c0ec8d3d191e 0x76612d818f047e 0x96e12e85b3052d 0x9f40c7850719b2) (w 0x9f44f7823f0506 0x1e45554297847e 0x16c09b80dc92bb 0x247202dc05f118a))) (q (q (w 0x1f3c07a405f8e1e 0xbec2d685d300be 0x18b42f6805b164e 0x231c015805103f6) (w 0x40e08c590aa2 0x2f2c5fc815b02e6 0x25c04d82bb010e 0x2b2c0d0859d00de)) (q (w 0x8fc31a8d23191e 0x141c66c826100ea 0x16e14b888112ba 0x231c59383cf00a1) (w 0x17e0e084f50aa2 0xac0f2810b02f9 0x17c6df81bd009a 0x16b42ea82fb05fe)))))) (q (q (q (q (q (w 0x16c13b85b30ca6 0x348c2ce82610c6a 0x2b2c03a809700de 0x2574283809b19b2) (w 0xa5c04388810576 0x301202dc23f151a 0x8fc13e828303b2 0x4de11e827a80bf)) (q (w 0x1d6a0b9c28b0eb5 0x142c667417d822a 0xfdc6be84f68383 0x2ec6cc41d9941e) (w 0x9de1c4838083cb 0x183a14bc11518e9 0x13c4e143818282 0x16ce08b89408713))) (q (q (w 0x3142307c2f1149d 0xbc46b34653883e 0x1f3e0de893a8e1f 0xeaa48ec20b16c9) (w 0x20923dcc8730f72 0x12e625c839d1a02 0x20963868bd31b25 0x1da24a0cb991a11)) (q (w 0x11f424a84771252 0x120c3a8495d88b6 0x270e2088463088a 0x436088810d0ea5) (w 0x3ca088c28b0979 0x114a527c453155e 0x15b434e445387b6 0x1d4404487d8951b)))) (q (q (q (w 0x30cc0cc8c40955f 0x1e3c45587869597 0x2d960588bb6964f 0x1f6c3a989470fe1) (w 0x166a5dbc791106a 0x1d325fcc3fb0486 0x29cc0794947928e 0x316604486d898a3)) (q (w 0x205c4248cdd1741 0x91c1184c75906a 0x42c07084c2999f 0x251e4a387ea81c3) (w 0x1f5266cc2871779 0x251e3c58815128e 0x2c9c680c21b0e41 0x28b651680f2964f))) (q (q (w 0x21f2684cc7b0f21 0x336c3c84d238436 0x353e16b874c99b7 0x1da26a9c02b1151) (w 0x20526acc2c3059a 0x90c3824d678906 0x35f6187837e8e0b 0x52c5de828f05d1)) (q (w 0x35fe68586690cd6 0x36062698a590a35 0x15726c3c02b0c55 0x1d620e0c5530382) (w 0x24c3cb4d89811a 0xbbc3844d958fc2 0x21f2384c39906e6 0xedc5d14d9990da))))) (q (q (q (q (w 0xe026d0c41b0822 0xa8c150801d038e 0xa146d3827c9b5f 0x73e19981ce9b4f) (w 0x13146dac5d30f39 0xfec3f68a3a9b77 0x340443e47ed8482 0x36f61a8839a9477)) (q (w 0x1fbc0548cbf0ed1 0x17b45a74cb99972 0x32fe6aa87d8969f 0x13542738b4f1599) (w 0x2cca566c04306a2 0x84c2bd4b4f877e 0x94e12985149aab 0x118c44a8443091d))) (q (q (w 0x370608f875e891f 0x24aa06bca5501ad 0x1cf26e1c0ab0582 0x177a6e2c84d025e) (w 0xa1c1448c0f19fa 0x6a401d862a981f 0xdc41bb854499fb 0x62c0c185169b93)) (q (w 0x90403a89569b97 0x373e27a8daa9b9b 0x23ea1f6c3ed1849 0x2284206865504ce) (w 0x228616181ab01de 0x309639f81270ea5 0x3094096811f0ee5 0x1fe427687f69ba3)))) (q (q (q (w 0x2e365c687e29ba7 0xd0649683410609 0x349a6eac683073d 0x18ac269854314b2) (w 0x18ae1878b99073e 0x10ba6ebc6210369 0x90c4fa4dd9967a 0x7418986609bb7)) (q (w 0x372419683e1190e 0x1bec27684bb073e 0x1b5c48b83511b7a 0x198627386a10ba2) (w 0x377629285b70ec9 0xd1e61583470609 0x30ae1f98bcf1749 0x119a50fc0bb143d))) (q (q (w 0x37861f18ddf8162 0x3a6f1cb130b1d 0x1a6a018c2110062 0x1926f2c849134e) (w 0x322c41440658272 0x141427f883710ae 0x2b5425387709053 0x139c3868c84894f)) (q (w 0x21b64368b00990b 0x322e3af81150f39 0x2c026f3c28516a1 0xd845154de9850a) (w 0xc601884d09bd7 0x26f6c8ad0fe1 0x21e443f4def96a2 0x1e402f487995ca))))))) (q (q (q (q (q (q (w 0x2922555caab00fa 0x26f8c07900ea 0xaec6ac8df39342 0x13626fac2e5119e) (w 0x1d45ff84c31b26 0x9f403c80971ad2 0x37de2e98773047a 0x194445e857314f1)) (q (w 0x1da42e987731bf3 0x2d4c2614df79bee 0x174c5ff8df70216 0x30925a9cbc115e2) (w 0x22e426a4bc1825a 0x1dc465c89450efa 0x2d4c3b385d30ee6 0x22e607282c30532))) (q (q (w 0x2d4c3b384e10e7d 0x2ffc6fc44e18586 0x1dcc1fe84e10146 0x18e2270c8b90ba6) (w 0x177c670876d009a 0x1d8c3ba82d3050e 0x1df411582c30ed6 0x1cfa31ccb530ece)) (q (w 0x1d9c27086390112 0x85c10c820b16a6 0x86c38f82130002 0x28c50044e18ca2) (w 0x195431b8647054a 0x68439f828b05ca 0x124103820502b6 0x84c10d80010e3e)))) (q (q (q (w 0xb0c5a987670416 0x2f0432884e10ec2 0x104a152c5d30ee6 0x1e4270c2e517fe) (w 0x273408182bb1b26 0x1dcc5e080c719da 0xaec27046398ba6 0x37ba270c88100f2)) (q (w 0x31c6c984e11b3a 0x1cfc14587731782 0x13862e98b530ece 0xeec540807f12fd) (w 0x12c000876d0426 0x2640848d9d0056 0xa2c31c813d09c2 0x31c5a987670e7e))) (q (q (w 0x1da42e987731782 0x85400044e1854a 0x1dec57e8c290342 0x26d41738a570576) (w 0x1ad4357865d0c5e 0x86c2e987731b1a 0x262c6c942158e3e 0x118c208847d162e)) (q (w 0x1d843b98d8d042a 0x1b3a10ac5d30986 0x346c19b8219042e 0x1dec34788a3117e) (w 0x6844a1800113ea 0xae404982bb048a 0x1df43b782b30c6a 0x340c4c5807f0692))))) (q (q (q (q (w 0x11f458b8bff1186 0x2d4c3b387730ec6 0x22f42e984c30ec2 0x13842e984c30ee6) (w 0x30a245cc2a50ed2 0x29fa12bc9f504ae 0x15845ad8afd0342 0xeac1a482570ef6)) (q (w 0x25fe10a804d147e 0xb2400782891a09 0x250c2688b010596 0x19fc3b74a018426) (w 0x2c5c26383071316 0x1344bf83ad08fa 0x1d8c3ba8a010002 0x1d845a987670ed6))) (q (q (w 0x1db41d882150986 0x22e42e987730776 0x85627082a50ed2 0xd2427386a10851) (w 0x36343b6804d0756 0x435883b10776 0x1dac3b187751402 0x2d4c3b385d30ee6)) (q (w 0x28c0668771136e 0x13843b084c3042a 0x85615287690ba6 0x263a152cba70de9) (w 0x1dca270c20b0426 0x1db2358c5d31782 0x24445ae8463166e 0x174c3b98df50cb6)))) (q (q (q (w 0x1dcc5e08215050a 0x4f431c476f8ba6 0x362c0c78dbf0092 0x85414285d30eee) (w 0x247c5de84468c73 0x2f043b88b01163a 0x276405180cb0e7e 0x1dd43b78639048a)) (q (w 0x174c3b9876b0ec6 0x1cfa3b1c215050a 0xa4c051876718b2 0x1dea3b7c21513b2) (w 0xaec4dc8959149a 0xa146fa89a10cae 0x174c3b184c3042a 0x224015846a8eeb))) (q (q (w 0x63c3b3873f1b7e 0x1dbc3ba8d8b052a 0x1ddc3b187610986 0x2c023b1c2150ba6) (w 0xa142e987731782 0x1d8c0008213042a 0x1340fb80008ec7 0x15641d581a10056)) (q (w 0x1db41d88d8d0ae6 0x2d74231877b0abe 0x25644888a4d0b9e 0x195432b865b1126) (w 0xa142e9877305ca 0x2f043b18d59042a 0x2c5a3b1c5d30ee6 0x11f42e987731186)))))) (q (q (q (q (w 0x86c58047638ec6 0x1dc41e589008edf 0x174c3b980cd0eeb 0x2a8a45cc7630692) (w 0x82c0008d8b0056 0xba44678df501e6 0x854142865d0c16 0x1d8445c89d909a2)) (q (w 0x1b9438f48b9842a 0x24e43b689050096 0x1d9a025c3490056 0x424043823d04e2) (w 0x32c31a82230096 0x24844da89010ee2 0x195432c863712f6 0x85414285d30ee6))) (q (q (w 0x2025c7630692 0x12c4678df50c72 0x12e45c8215050a 0x12c4ec80cb0ee9) (w 0x8542e987731172 0x1c7a025c7630692 0x25ac024876d12aa 0x4240158b510002)) (q (w 0x1dcc03f807717fe 0x1d8c1a482850ba6 0x12c05189d90c6a 0x18d231cc2150d62) (w 0x12c05189d9047a 0x144238fc2150d62 0x195431b854d160e 0x18d411185bb050a)))) (q (q (q (w 0x1ac402580a313b2 0x1d9c31c8761042a 0x158453f404b8e3e 0x322457e877b0342) (w 0x233c17280010576 0x85414286b10096 0x12f2025c7630692 0x356410a85bb850a)) (q (w 0x174c3b98bc10096 0x8560a78a708097 0x18e6183802b12a1 0x36ac1fe8a9f1149) (w 0x12e025877e8d63 0x155238fc9db119d 0x16c42ca476398fe 0x22961be83048eeb))) (q (q (w 0x21fa45cc0890ebd 0x26456449058112 0x13c6c2497f87f6 0x193c45249a18c9e) (w 0x35dc42348a58646 0x28060998c6c93b7 0xe72538c1350c19 0xac5094a7f8056)) (q (w 0x51464387b09503 0xf5c40b4aa38282 0x1be44814b1d9092 0x1cb45de85831207) (w 0x1b5c2b080d30a8e 0x2d2426885ef0ba2 0xb378586 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,31738066279019207557824551),(3,1805979736741068806),(7,8782530966338077492384473463119886),(18,29319845736440270149992480),(20,111611974221965),(24,30225580672271335360290833),(37,1277980),(42,10470162465),(43,102265050841121),(44,133605428519069),(45,133603213631566),(47,1094477526070411414),(49,6494010606653822582924),(50,554660009269453560458152886408),(51,8486511180284925698087),(52,100954456558823269682831407),(53,601708682971479263127449272524),(54,1040418382992457758),(56,1058466322915647630),(57,8117517755318208249996),(65,15033622624),(79,16376553623),(82,8296213655892576140887563882962958),(92,222849156487367541195838406662),(103,127005942538415),(105,1414162722278776874),(106,129204025663563),(107,8966113033551817031834),(109,53332488609824),(111,37222156796430232305682874114060296218),(112,67707963312575267686416417),(113,8670983144970063831185),(119,413),(120,1288047087694594070),(121,1288047087694594062),(122,1288047087694561294),(123,1288046537603203086),(124,136905506873527),(125,14020579458185006104636),(126,12349530278),(127,136354475524129),(134,1008893188418838559),(136,32989040082969),(141,1585320401054195729),(145,63145347798261896322271409214503411743),(146,69823878784448976383066262),(149,1117019716349255887),(155,102816686727334),(157,517946396431958042),(163,1657522581810946093),(164,1008919576832491553),(165,14905419600110310195234),(175,255045873673483133110347685898),(178,886472062269703258505560317959),(180,1058459725644046478),(181,10847144907794660253702),(182,411078048925822023393198867443441444667426),(185,128649974456375),(188,4243016879569862107161),(190,128649974259743),(191,11806974655902626807840),(194,123155906691105),(200,1121523315976298665),(203,7674741838959682371724),(205,2029358041783033077782),(206,1117019716348993711),(210,264949393987766175309473579014),(214,6862832853051513225232),(216,10994520702001000833034),(217,10994736874783114616842),(218,10994736881380184383498),(224,1058470170803470504),(231,25942769225122153660669548427196984680334556897306),(234,11031603344631304355874),(235,1026919682966642856),(236,73450877604221746274427030),(237,50583642456090),(240,981863890114265121),(241,129206173704365),(242,100615985537169),(244,1941645),(250,11142090152090762821673),(266,12148154512),(278,1378133375436881971),(279,34458075451054643992690728),(280,34456821090472030252384262),(281,68915671624569631903293594),(284,73450656103665879947215002),(294,7453326878971850571822),(297,59485062437019639940397353020015870024),(299,8670811983992618975386),(300,616567288136468207895427080342),(301,16443187368),(315,15906595021),(331,247724369865023502),(338,8265073678116346609697),(339,94904624852840169098043423),(340,129207784546474),(361,4243016880121228558358),(362,12685099164),(363,53330005327897),(369,4026990640),(373,981897974974726225),(379,3984933617466851196945),(382,1008926173902356513),(385,571983612963129055019895357466),(395,12027664488512367419398),(396,120960977641626),(397,12027736550504451858438),(403,8486475169637500305608),(412,8412701699742960402574),(414,1049465171444301974),(415,1094503917571113162),(416,8670996655769617293516),(418,1053965468711075873),(419,8966176092744169758924),(428,12175256455500821782538),(429,262473514573395310948597170186),(430,12175328519691929477130),(436,67707446776683317741338671),(444,63779392602162),(445,1855536377958367264),(446,113813212414094),(447,1540279456911474758),(448,262473513392659557448776220682),(449,2211047596191724694479830755115018),(451,517972787932479526),(452,70730646931632093517963423),(453,12550840477),(454,12765845015779298992207),(460,1504246261309063238),(461,1504246261309063182),(462,1504246261309030414),(463,1504245711217672206),(465,1630361895557619791),(474,15052993570294656000066),(476,1058448728514576535),(485,347),(488,1026944424327389329),(489,1053944579802652841),(491,481935743771074586),(492,8265136754352538648718),(498,1522266157846528083),(499,1522279351986061395),(500,1522279352254496851),(502,133605831139541),(516,202324166148144),(518,26391433527334),(520,1585320401054597152),(521,1445708812874612768),(525,1585320401323098144),(532,1558296054712582170),(533,1540279456911474710),(534,1540279456911376406),(535,1540278906820018198),(536,119857237147681),(537,10469253151),(547,123314123386405014953541657),(548,100953829121806994521063503),(553,1558361475721682970),(556,1558296054712647754),(561,1585320401323032608),(562,1585320401323098192),(563,1558295504352788506),(564,2213825479221526577166),(565,17594266599438),(569,8523413693780991590574),(572,986403780672307293),(580,4243233072146943696927),(583,67797767440828522424378892325744795677),(585,14351922710003631538191),(589,986391685037818015),(591,8966144560948835467414),(593,133603280773277),(594,2066251526631850164238),(595,7018253511872956500446948706484250),(596,118209782366374),(597,1585320401054203921),(598,8486322008206566809616),(600,63778184716348),(601,12618009843415447429145),(602,4549806655356813774617112663118893514687528970),(603,29319845686869884500394006),(604,827014676889565655717609332750),(605,12765628834750780792858),(606,4026990624),(607,128657893703713),(608,13356496664934795034666),(609,123155906789409),(610,15033679905),(615,30790016974870),(616,432),(617,420),(618,416),(619,120410684514446),(620,53332488683552),(621,1121523314097250473),(622,1094503364862263450),(624,11409670193),(625,123709622509772),(627,428),(631,194620672491619),(632,194621209362531),(633,194621209395299),(635,15705358563),(636,16242229475),(637,16242262243),(648,1753174),(649,1914089222441812010),(665,1621353597059530792),(668,14508844018487257410486286),(669,136355079848104),(671,129207784276011),(678,11437373169657520209951),(685,927828391167139870),(689,113256207884321),(693,1058458625931321514),(694,15906472108),(695,252565762575990229080561762310),(710,12322888959833724805134),(712,34760011924705551143452694),(714,1099011915513651410),(721,1675403390463148084),(725,134706416484532),(726,136355885252788),(729,436899197472727065),(730,136355079921832),(732,1121524415823536303),(733,12415631392),(740,71032804631086303169601739),(744,424),(747,1751936541212622854),(748,1504255607157866510),(749,1769950939722104838),(750,1787965338231586822),(751,14315123789751604543522),(752,282280554242613596177798856738),(753,1823994135250550790),(754,1842008533760032774),(755,15089887040847405711394),(756,3449143),(757,3984933612519854301216),(758,3514655),(759,3547451),(760,136351656149024),(763,188030850195478),(765,3318043),(766,3350811),(767,3514653),(768,3383583),(770,2547999),(772,932341891634380959),(773,3547423),(774,788217906391629969),(775,247616118444883924500302872582),(776,1058460275534569670),(777,14499591248083033849922),(778,3187043),(779,1040455772025569454),(780,10884029392041627942946),(782,3186987),(783,120960977658010),(785,3350827),(786,2213825487468602114080),(788,2548015),(789,32342566095827116572925966),(791,3547439),(792,3186995),(793,963869287847886934),(794,842272098311438490),(795,3383607),(796,60149335686491133622616095),(797,117659959279639),(798,981870487184031777),(800,3547447),(802,3350841),(803,3383611),(804,1040432130981044275),(805,1360181105307025455),(806,11437499272096421175334),(807,125908511481958),(808,3959816224),(809,846816880043695580120248672326),(814,3547457),(815,827043686533867342118183862342),(816,19109822912281631034617071769791774734),(817,3187015),(818,16376553698),(819,3219787),(820,14942313105852063088706),(821,15052993570294320398402),(822,1612398074918617126),(825,3187019),(826,10551929453568162258970),(829,53332219985949),(831,396364600662482975),(832,73450729886136926427529384),(833,3514703),(835,1657383493724545103),(837,1012735900393213761054998544407),(838,963883576465236046),(839,7181500496),(841,3514711),(845,199018786078794),(846,8707921672962785788108),(848,3514715),(851,1040434330542137503),(856,136355751149787),(857,27506272499040244306853919),(859,123159127916625),(862,175925887434799),(863,1441182120482701337),(864,32989308665882),(865,3481959),(866,123157785034785),(867,355810211233259542),(868,7600878300365559554063),(869,117659958239255),(871,31738066224962816010682402),(872,32438948806682),(873,3416427),(874,119852807692343),(875,3481963),(876,17594266632214),(877,114860719424482289627127837),(878,1441184320109936669),(880,123159932780577),(881,133605160050847),(882,202317320953873),(883,3023201),(884,1441288232414699552),(885,3416435),(886,3449203),(889,29319698108436786014584863),(890,15033565217),(891,35365286459720864111280180),(893,481935743771099215),(894,8412701696994047139994),(895,1035948325248549047),(896,123155772080189),(898,134156727836859),(899,1504253408134668358),(900,55497419007054343473973257905663180870),(901,846849518089030855946956030024),(902,53332220182560),(903,2332724718724998253256490438705158),(904,12322888965331752706122),(905,1040450275608510671),(906,136355885293753),(907,1053945129088696474),(908,4243215057748501389391),(909,1053962723153895598),(911,3579064710501329395744),(913,127008023109787),(918,3959832618),(945,129207784415402),(946,1117019716349272262),(951,3758358545),(954,9187573052624927924434),(961,74961924229792541808378024),(970,125909115060257),(973,7018312956572696246439134701535258),(975,1121523315976560841),(979,117570471193471488694116358),(988,8744783628215493673102),(990,12618090910408166268950),(991,9187573052624927580329),(992,53332219920413),(993,8523422700980246069390),(994,12618090910408166268998),(995,63779392733266),(996,133603280773274),(997,972895731106570441),(999,1058470169796796570),(1003,166029410222094),(1014,1094503366741582007),(1042,963856088674467872),(1043,7181451306),(1044,1666464917665529957),(1045,53330340937759),(1064,1035926881885814886),(1068,15369650290),(1077,128652524994609),(1078,95667175751712),(1079,1504255607157899334),(1080,125359158403281),(1081,113813011112078),(1082,16644177969),(1083,1558298803491717194),(1084,3357573164581626568726),(1085,79167052046352),(1086,4026925088),(1087,10551947470165694996502),(1088,12617998487),(1089,194067560792096),(1090,932357836364963985),(1091,86441553801713007995387935),(1092,2066251526631850197006),(1093,136903627759817),(1094,9663946783),(1095,8264979067335235330075),(1096,1094503917638443206),(1097,3383599),(1098,1585320401054597151),(1099,8486484160886587252763),(1100,1292586425543950368),(1101,24181431311148993462222862),(1102,7785513052),(1103,199027308986435),(1104,481917599413043247),(1105,7181303856),(1106,69823399137573463825432678),(1107,29319698112917294823981078),(1108,10551974489564368805902),(1109,3579078221850168655904),(1110,3959808032),(1111,711647912471961630),(1112,118761685475478),(1113,126039482614135679782985754),(1114,1053965465221275735),(1115,1058466873409683663),(1116,136343133085719),(1117,1094495670428688586),(1118,53332488618016),(1119,517972787932512298),(1120,1441288232414609440),(1121,14765744330),(1122,1026937277300465809),(1123,1035945575932575886),(1124,1058448728514674830),(1125,11142297321521979711530),(1126,1094478076094898346),(1127,175925618925600),(1128,136349911326779),(1129,16241279009),(1130,16643465271),(1131,16644489273),(1132,981834202628743191),(1133,10604478497),(1134,1035927981598785678),(1135,8486434619096563007647),(1136,101167352135703),(1137,108205613165563492789141574),(1138,29319845736439718850330655),(1139,463901001410535438),(1140,409860003831472142),(1141,8966158060200966676649),(1142,123157516910649),(1143,103915862761628),(1144,11142315338119512449038),(1145,8412728729038447386839),(1146,1013423728900579470),(1147,1013406134097330321),(1148,968374535870169230),(1149,175925820325936),(1150,134156727763095),(1151,8412710711340798976150),(1152,1558298803491651610),(1153,1837531327378186292),(1154,86441553675610017862246425),(1155,1044962122311065775),(1156,255041945181199821217651351566),(1157,4280081524847911862304),(1158,932341340871843994),(1159,1094503917571096746),(1160,3514721),(1161,2892097),(1162,12215115830),(1163,3481935),(1164,2028436574840827119644608366379039),(1165,2028404386284037923462673126735878),(1166,96218407903247),(1167,436899196801646618),(1168,3383643),(1169,409845160357371918),(1170,3416379),(1171,1115127104275570395223909618900013957127421958),(1172,86322065391674),(1173,32989308600346),(1174,1058466323519676623),(1175,8412728729038447321295),(1176,1040449725382910154),(1177,409860004838113311),(1178,8043496567099238236206),(1179,3481903),(1180,1504255607157899278),(1181,1058470169796755610),(1182,8264857495984155508782),(1183,32039412254177977467748358),(1184,463918595676708878),(1185,4026916896),(1186,517946946456313882),(1187,65894058065325255209631776),(1188,166029410254886),(1189,7785504860),(1190,10588822941716789379103),(1191,3449175),(1192,26297162157928485549760526),(1193,3383639),(1194,29319845682389374684241934),(1195,1040432131183337622),(1196,3416445),(1197,14315123807345938333762),(1198,8080583733670604152890),(1199,16309330098),(1200,53332219789341),(1201,53332220174368),(1202,409860003831472150),(1203,120411020517559),(1204,1062978718233223343),(1205,932341340804694166),(1206,18136064257745605194104854),(1207,19949416053143706691256326),(1208,1094504467595583658),(1209,2213825487468333629454),(1210,986391134678106271),(1211,120408805474463),(1212,13208337187768711716937),(1213,3383631),(1214,517964540790104090),(1215,1094501717474140319),(1216,3416411),(1217,1094503917571162290),(1218,968388282987126926),(1219,108203104070562660382826534),(1220,23879015370781403396653070),(1221,120960977658043),(1222,10551893420373096783894),(1223,96768432914478),(1224,1040432130981970062),(1225,48384350666774),(1226,1040445877025063113),(1227,128653330300989),(1228,9187573048776301314216),(1229,96768164479022),(1230,10551893412126692392977),(1231,8523382168583667310797),(1232,571993890308614609263431770214),(1233,8633787858466026315806),(1234,199018785882154),(1235,8634112177563386011744),(1236,1053962173465280654),(1237,8265123215508995563547),(1238,1657384043010449455),(1239,23878056036510077672480790),(1240,8670987641972487217325),(1241,102816686727327),(1242,3481969),(1243,123159933321309),(1244,129206173802669),(1245,9187519005580034957516),(1246,3383659),(1247,120410080493651),(1248,208922041884779),(1249,12987489665942444179488),(1250,75264155693711646371954833),(1251,1053962723422486682),(1252,103366643867802),(1253,247615514018881117783834509318),(1254,118210050654367),(1255,8486484158686758821927),(1256,100953275899579284265820174),(1257,355817357991657489),(1258,202317388120111),(1259,113812742193233),(1260,102816753819802),(1261,1035951066443358295),(1262,127005942538286),(1263,1044962121573064870),(1264,16624574905800796888285198),(1265,810742502202261534),(1266,409871001766641678),(1267,145657469730896578290034604044681839108122),(1268,614089292400864661346956189867),(1269,16443449524),(1270,213862662881379),(1271,1094498966815842487),(1272,1053944579131490446),(1273,1117021362932006955),(1274,1058448728716075162),(1275,990912328639144095),(1276,1441278886632980512),(1277,6973639401789924311054),(1278,599232802376341099175820443793),(1279,129207784661199),(1280,123707340349597),(1281,13208332681418425950255),(1282,1040455773099507878),(1283,1058466322848465038),(1284,1094503917571063974),(1285,1094503917638443174),(1286,846779544954421390),(1287,1094498968963571890),(1288,1508759207657734176),(1289,1058448728581857422),(1290,8375664084311025746090),(1291,134156727582907),(1292,13651108582383788974135),(1293,1058466322848489614),(1294,120410953302203),(1295,116009215451293),(1296,2029367053930090143766),(1297,118209849516213),(1298,1040432681274695830),(1299,120960977617083),(1300,12986944727088460570656),(1301,1058470170803519662),(1302,29319698112917294823981070),(1303,103915594293390),(1304,96218677321870),(1305,11585073225236054728730),(1306,29319698108421941600968726),(1307,13355960682153647882282),(1308,127008760971335),(1309,711647909988532254),(1310,8523422703179806228630),(1311,842269349196808334),(1312,1008893738108059706),(1313,932341340804661275),(1314,1008859098928046103),(1315,532377693099126095157727985807),(1316,1058466323049865370),(1317,7416487435123968778406),(1318,208914390679612),(1319,27808651527870649867649038),(1320,1035946125889749142),(1321,31738066224965565326655522),(1322,1094495120404332698),(1323,202317320814640),(1324,3449191),(1325,1013429223841546390),(1326,1040449725315760270),(1327,15101018170),(1328,134706416558269),(1329,130872972157180921396854798),(1330,8412710711340798935190),(1331,936862535503962271),(1332,1040455773166624934),(1333,120410617782426),(1334,120407194779790),(1335,8782530966338483356790589680271374),(1336,1013406134097363089),(1337,287),(1338,16644513965),(1339,17044175241230),(1340,7248511035),(1341,1026944424931451080),(1342,359),(1343,1504280895992488006),(1344,1058448728581857295),(1345,12322906976431257542726),(1346,1035928531287408799),(1347,16241279072),(1348,29319698112943136233275424),(1349,1058448728514699406),(1350,8670987648019868516524),(1351,1094477526070542490),(1352,118208238706845),(1353,1094501167718318230),(1354,1013397337668722830),(1355,53332421574688),(1356,119311374598343),(1357,1094495120471548054),(1358,123313975794438577060413468),(1359,1094498968963555482),(1360,1058466322915647686),(1361,1630431714076123171),(1362,6715263390866586460175),(1363,12323339328593695793231),(1364,10551929440923711389721),(1365,133605830910135),(1366,133056142303399),(1367,981884780364947479),(1368,11878760480),(1369,2028466291749516060052333485178886),(1370,3579064710502268796942),(1371,53332421525578),(1372,486432744248049696),(1373,175925014822941),(1374,175925618802717),(1375,986391685037965471),(1376,133605831123122),(1377,134702725243050),(1378,129207382008015),(1379,68916704768358342830153928),(1380,1040449725517127830),(1381,1040455770481967273),(1382,32342123373969347006685210),(1383,1053962723153895575),(1384,1121529911972405426),(1385,1441216206215749664),(1386,12765664862997775466522),(1387,100615985512590),(1388,120410952949902),(1389,986376289995956366),(1390,1058472916629209118),(1391,1657384043413250121),(1392,544759813907237043329574289551),(1393,986375740105826446),(1394,175925820325920),(1395,8296213655892576140887563882840074),(1396,102815746965565),(1397,1657384043480358991),(1398,1292583126337929242),(1399,1842027227269890082),(1400,14161477815),(1401,2028456387322359838346025126608906),(1402,24181431311140196295327758),(1403,936862535234707471),(1404,14351864145614947344390),(1405,468418345671458848),(1406,12617998506),(1407,27506087995559712257204238),(1408,3758489632),(1409,1117027413668823244),(1410,133605160050871),(1411,14497276083),(1412,12765664863547799822362),(1413,103367400792108542871592982),(1414,96722330548270654896406560),(1415,87421510402081),(1416,554663030772336817597560651807),(1417,371),(1418,986391685037899935),(1419,119857237205085),(1420,87421510336545),(1421,1585388571379499040),(1422,70730425516595134570651674),(1423,2150183023526277184971203076702218),(1424,1526756559844098054),(1425,128104850071694),(1426,369),(1427,539798078008857579082884579358),(1428,118209849516210),(1429,6979977264),(1430,127008962691278),(1431,927789357228875799),(1432,1053962173465305230),(1433,202317387923473),(1434,1058442131310518414),(1435,32342455289248690207014946),(1436,1121530463204868153),(1437,1288077324264357913),(1438,343),(1439,1585320401255530513),(1440,145657470096019569166547312004427082432546),(1441,133603012305055),(1442,12175256455500821782571),(1443,123615100291544634567647238),(1444,7785504828),(1445,391843406298734618),(1446,7181402172),(1447,202317387915281),(1448,3758481440),(1450,199018785882147),(1451,133605831172283),(1452,129207784538314),(1454,1585320401323024416),(1455,55617339480852335115362330),(1456,247615514129584102423453556770),(1457,932332544577454225),(1458,104576031409769848825667615),(1459,1094495670428696791),(1460,1585320400987529296),(1461,32946327961798488759795746),(1462,202317321011280),(1463,102815008735374),(1464,252563344724350999822212349958),(1465,12214599734),(1466,1058470171944542412),(1467,118761684885527),(1468,1585320401255989280),(1469,118211594076231),(1470,1711543786435682336),(1471,1121529910428868763),(1472,1666456664415027250),(1473,1441205211099496473),(1474,208914994782300),(1475,58830449360938),(1476,8486322025807343861928),(1477,1121523315976626377),(1478,8634112154473641828406),(1479,74962366992199753001500882),(1480,103375480398456633684475911),(1481,1094504467595583690),(1482,1585320401322639377),(1483,1585320401054588960),(1484,335),(1485,129207784661194),(1486,2028466291749516073564784185065478),(1487,8560329705974532849870),(1488,486447589735653418),(1489,15052993577442286829634),(1490,120960977617053),(1492,1630361895557636173),(1493,927841585306673206),(1494,53332421509152),(1495,175925820260384),(1496,133605831172279),(1497,1026924631440031901),(1498,136355885252797),(1499,67707889516604968001077280),(1500,133603213525146),(1501,86444911428887246354432014),(1502,1842027226665984034),(1503,101167351980187),(1505,7018293144695921571928420030791706),(1506,123314123386405015691821122),(1507,10551929453568162258958),(1508,120960977158219),(1509,1094477526137757862),(1510,12986944724889504055321),(1511,1026942225773822109),(1512,792729753094307879),(1513,53331682918429),(1514,463919145969901590),(1515,3959685137),(1516,465522895143708307142464802077541291606022),(1517,15100985398),(1518,193138595101796550231355113478),(1519,8560329705972183711912),(1520,1121521666105204940),(1521,454634856566628982002666284584574281596959),(1522,247605539200129040543652315146),(1523,14019962389717362024477),(1524,8412710712440176369806),(1525,1441184320109928477),(1526,102816619479190),(1527,118210050842790),(1528,8670987648019868377263),(1529,134706416484541),(1530,129758144053347),(1531,1062978719843696715),(1532,133605831139515),(1533,75264229494205337832972438),(1534,127008090284239),(1535,1008921775722152029),(1536,1058470170803527855),(1537,1053962723153674399),(1538,1094478076094898330),(1539,103366643630231),(1540,1121523865060548665),(1541,52174511276858908223245567086349860904),(1542,114363101986891),(1543,7870322672225898957079418149060642),(1544,1026942225639629000),(1545,96218677100583),(1546,7707597932361278720592461202784322),(1547,1121529913046376658),(1548,133605361270971),(1549,122407096840658888262115334),(1550,8080642292014457733263),(1551,1441184319908610073),(1552,1058459725644292241),(1553,102816485294234),(1554,123155771564056),(1555,28723388447),(1556,1058449279075868826),(1557,1026941125859541149),(1558,12214255646),(1559,32039412254177977467789318),(1560,124807925784691),(1561,1044962122311000233),(1562,1013397337870123150),(1563,936862535235526815),(1564,8670987648019868508330),(1565,3221479453),(1566,128653464543262),(1567,1121529913046163637),(1568,1040428282691272873),(1569,10551947455322220896270),(1570,481935193277063182),(1571,86865244250142),(1572,100066161795102),(1573,10603995169),(1574,120410617757847),(1575,100949106403997718168084494),(1576,17594266632206),(1577,1008926173902381086),(1578,981883686357368922),(1579,9150679559526484951190),(1580,247715573772009497),(1581,1117026313418735794),(1582,837769590141607959),(1583,120406858768467),(1584,73450914556265487358607560),(1585,13208386729564038815782),(1586,8670996655768945770638),(1587,96768767614991),(1588,136349911097375),(1589,3948040131520535953440),(1590,100616052662429),(1591,133602945056927),(1592,70730646931632093518160014),(1593,1117019716348870822),(1594,8634085152673193787434),(1595,936862535235526801),(1596,8707921672960638042284),(1597,67707889390457443955507230),(1598,101167352160422),(1600,136351522848936),(1601,932346290217803935),(1602,599230686903766707126462054422),(1603,13355924648408021327914),(1604,129205234262191),(1605,16644292641),(1606,73148683038287243408384145),(1607,124806650757288),(1608,136354072854621),(1609,247606446115881703097323814922),(1610,117570471175457090184601610),(1611,990912328102273181),(1612,3209981194295912431641),(1613,2028481146123219314910669719347234),(1614,103366643867818),(1615,129207784317098),(1616,12322780866295170981919),(1617,101167352135835),(1618,120410617364555),(1619,1040432681274720431),(1620,11141234737),(1621,8486430102296889712670),(1622,8523364137141049614495),(1623,11437499272096421175318),(1624,208914390679581),(1625,1053941280395296874),(1626,927840490828922958),(1627,8486430115490425069607),(1629,8265123242997524987979),(1630,8485749997727039873047),(1631,8043618185727237677083),(1632,12683968544),(1633,963872585442344983),(1634,1008905284121591904),(1635,65889777844154731103076358),(1636,1117019163639275559),(1637,11437373169657520111647),(1638,411077715929231053555777641852316439298054),(1639,34456821090474779031453702),(1640,175925887361056),(1641,58830382293040),(1642,7505090787060779112545627602010162),(1643,777516413555760094553181634604),(1644,15089887043596923052066),(1645,8265069173412978876431),(1646,128657893728352),(1647,12684034080),(1649,35365286531782855188946978),(1650,747805852612901954708832616486),(1651,14942313113000029519938),(1652,29319808793396580555415574),(1653,1013413282802032797),(1654,846779545021571226),(1655,1035951070201561121),(1656,129207784399023),(1657,1630397080600928330),(1658,16616688732437931716369072554770653190),(1659,10847144907794660253719),(1660,14942159963120948469775),(1661,9150625516330419536014),(1662,3800385095994014294027),(1663,111229809408600771780157470),(1664,86871082672158),(1665,133605428519099),(1667,70730683775565250262589585),(1668,8265123216607433457694),(1669,247614909629780805311978291224),(1670,648571678628700176),(1671,981863890114289745),(1672,10552217703737335218207),(1673,6369414462570566893675908771987500),(1674,556754126814229462107722296951594960650274),(1675,111829881547431942942285874),(1676,936862535235256395),(1677,66194370657973198062354454),(1678,202317320814639),(1679,101167352111273),(1680,842266599141793824),(1681,4026794001),(1682,113260167282749),(1683,108202661326189092844003375),(1684,117269494108169190139822114),(1685,1825612478804273427332050008104975),(1686,8486213898727913283599),(1687,1062978719843836079),(1688,963883576465236049),(1689,842269349196734606),(1690,1414162721943052317),(1691,3579078225698459222047),(1692,824254950418817166),(1693,31738066265497961972989986),(1694,8412557572458243481754),(1695,8523413693231168676015),(1696,981863890114289680),(1697,3579082724899838877728),(1698,202317387866183),(1699,12618009843414642122777),(1700,113811198836895),(1701,8043744286519219970071),(1702,113260301500449),(1703,927794854787211312),(1704,247617327739620402908436430882),(1705,10552181678238582693913),(1706,202317387923503),(1707,289712427452832603640900894772),(1708,12483526717),(1709,13208332681419566997542),(1710,128656685768782),(1711,111829881506892948957519927),(1712,1053962166686457949),(1713,122407096840672632358789126),(1714,936862535504150543),(1715,981897974974750798),(1716,118210050850999),(1717,108203104088588605979025455),(1718,7600896314764337471503),(1719,129207985717422),(1720,136345280569367),(1721,810742502202146832),(1722,927827291655610446),(1724,14020579451587936239676),(1725,8670987648569691291822),(1726,12618036865563303231567),(1727,3568255359501074026361102250323000474680442912),(1728,56631426072614),(1729,1040450275608486038),(1731,644071375254183978),(1732,1035883995227152407),(1735,1053965472469172313),(1736,963872581348958266),(1738,8486322015906839584791),(1739,102261091418145),(1740,95667175784480),(1741,116010759012502),(1743,1058448729051619482),(1744,1010265461218782103974638534688),(1745,2031713),(1746,8671005662968670707854),(1747,9150553435097082044446),(1748,203417369329699),(1749,16309305499),(1750,120410617757789),(1751,52174349017582079009859655311515041832),(1752,856725236946700783730016108570),(1753,109412029908202684592807978),(1754,15100788766),(1755,8966144560948835704986),(1756,1013397337870090382),(1757,10603470878),(1758,12322906976431257542670),(1760,16643268637),(1761,50031738830877),(1762,136354475409441),(1763,8486488680436113793183),(1764,1630361895557537869),(1765,1612345298024603689),(1766,1094501715326394523),(1767,133606435250331),(1768,15033663521),(1769,8634112156672665083962),(1770,1932087675817869326),(1771,14905446625006609326090),(1772,47834259308566),(1773,1094503914618085530),(1774,127008761389254),(1775,12765556771658043711519),(1776,104576326557677776622018591),(1777,63228495937586),(1778,109416420787301503696896074),(1779,12415524896),(1780,12415533088),(1781,8670987641972487307438),(1782,1008908577555210272),(1784,129207314800791),(1785,103366643785774),(1788,53332488445984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c2481cbbd1205 0x89457286c101ce 0x1344320865d050e 0x2c424b4b538586) (w 0x8ac51983c31a6a 0x2ef448186a50cd6 0xdd416184d10bde 0x15e224bcb5314f2)) (q (w 0x1cb459b85831aae 0x1b5c4da80d30a8e 0x102c26885ef0ba2 0x29e41ba82c31692) (w 0xcd45a040d38ac2 0x15e4144837501a6 0x17444da88fb1146 0x2d2420584d10cba))) (q (q (w 0x34e2b08a790586 0xdfc411812b0a21 0x1a0c2a185810732 0x2421645438d26) (w 0xd641f285e3073a 0x150c2c7869b08ba 0xcc419b852f10c6 0x216c40887b50cd6)) (q (w 0x1b5c27386930d06 0x102c26a86eb0ba2 0x158453c82c31692 0x1a2433c87fd035e) (w 0x2ea427686ce835f 0x1b5c2ba81af05ea 0x240c5de8a790ba2 0x85c0a587fd0ac2)))) (q (q (q (w 0x6be42d82190f6a 0xed43ce86091045 0x13ec0d7868f092e 0x40d0857f0456) (w 0x84c59b8bbd1206 0x20443da80d30416 0xb0c5a4840b10b6 0x1ff4433856114f2)) (q (w 0x21c0518b0e835f 0x2b9413886c10f3a 0x6bc143822516a6 0xb0c26886410cba) (w 0x4a43af41af8ffa 0xf7437d42f590fa 0x307c67a4359890e 0xf9605186d8876b))) (q (q (w 0x125e062813119d9 0x56c20681a11939 0x1f3415d8213026e 0x150c45687fa8a87) (w 0x250c16b82850fca 0x4b43e6821316a2 0xa3c58042d78eba 0x174c425428f841e)) (q (w 0xe6a16bc86905ae 0x11d41a4847d1422 0x2c6c238454388f6 0x2bd430083490d52) (w 0x11c62a180a301e6 0x73a2a1c3491201 0x25845e984bd0bfe 0x21f22c0c49509ce))))) (q (q (q (q (w 0xeec5e945838b8e 0x82c54080f28d4b 0x1b3e268887d0c16 0xe723aec45d0731) (w 0x258c1dd87cd884a 0x21a612a89569097 0x12f2480c8d31759 0x2ef45778b49049e)) (q (w 0x2a0619b8ba31423 0x62440788bd0e1a 0x3bc36f8a570d1e 0x1ecc42b88d310ca) (w 0x52c16287fa95eb 0x172c15d81cd1912 0x215c3d981890ae2 0x160c2bd418985ae))) (q (q (w 0x73607786df11a6 0x6242e28ad30ded 0x3bc3818655039a 0x124457a870d080a) (w 0x234c45e880f19ce 0x33449d418990ae 0x33c3fd84f9037a 0xa1c12387e519ae)) (q (w 0x234c0f584bd050a 0xb5c29e84d5124a 0x171c0e880cf977a 0x18840c485770afa) (w 0x203c3d98ce71746 0x22f407786df10ae 0x2bd4480883f11a6 0x20845fe88608313)))) (q (q (q (w 0x19e4279865f0a2a 0x188c06741cd8d76 0x15f42e381d1039a 0xcbc19b88310aee) (w 0x1ecc24881890886 0x1b7c2698a5910ae 0x10fc2e8891701de 0x14f446988bd0e1a)) (q (w 0x33e480883f15ea 0xb5c0bf8ae50ff5 0x3224432418991a6 0x203c1bd8c150ac2) (w 0xaec38182d710ae 0x19545d787fb10fa 0x131c19988d301de 0x33cc43241cd819e))) (q (q (w 0x3141a48c29056a 0x20fc23e85c7192e 0x1fec0e68a9709b2 0xb5c1668baf0efa) (w 0x174436b80ef0caa 0x736469887d0576 0xf144108c770e75 0x7461d882d70776)) (q (w 0x1fea162c17517d9 0x33c43f282871206 0x218443281750312 0x2ab40d085190a92) (w 0x81c102834902b6 0x1cec183804d0756 0x15cc2ba81d11042 0x73410583bb078a)))))) (q (q (q (q (q (w 0x296416b88570f66 0x1b5c077865509a6 0x33e06783b10ba2 0x6260cc818d0a51) (w 0x80a0c6c3c70c21 0x73667881bd155a 0x2852067c0cf150d 0xa6c26741d183be)) (q (w 0xac216bc6d9097a 0x5d41018ca703a2 0x96e12d859883a3 0x68423b89c10569) (w 0x158434d85470692 0x318c2b8840c878f 0x2a0a294c5d10d86 0x174c3af45839732))) (q (q (w 0x86c08c86508c23 0x1df627683a28e77 0xce01989d11339 0xe623d9ca09019d) (w 0x10bc22184cd173a 0x1a4c341830f17aa 0xc441ce47e589ce 0x132422c89cb0082)) (q (w 0x132622184cd0882 0x1fee23f848112b5 0x1f92407c4c91af9 0x1334211858d0082) (w 0x1a0c34986a1101e 0x1d74232404189ce 0xd440b28b9c8847 0x256c30a8493073e)))) (q (q (q (w 0x1b0c21183b70766 0xf8c27385d11222 0x18320b2c30f07ba 0x312c61283dd8176) (w 0x108e08586f50ea6 0x1d14273868302c9 0x1d543a587430846 0x2a443a741658ea6)) (q (w 0x312c61281650ebb 0x1d720b2c7530216 0x59421187450082 0x312c61287550e86) (w 0x3092020c10b0ea6 0x42c3a98c4b1522 0x29bc16f892a82cb 0x2ce01d81a90166))) (q (q (w 0x108e24083b308c9 0x2f426e82431305 0x1d0c0f580b31b2e 0x2ce62587550e96) (w 0x2acc05983dd0e89 0xc2418884210846 0x312c08587550e86 0x2ce1f180cf07b6)) (q (w 0xe7c26580170851 0x2f62188c3530732 0xedc1d984cd1722 0x167444e43dd8732) (w 0x1d6c5c985950abe 0xf741a4835108ba 0x1a4c35080b30622 0x3bc27386a90d06))))) (q (q (q (q (w 0x1d543a1874709a2 0xf6c37a8753184a 0xf8c06780410eb2 0x10aa020c1650e9e) (w 0x1a0c34986a10992 0x40c3a7808709ce 0x1d143aa87431522 0x2ec625810b0c1a)) (q (w 0x309463680411896 0x42c37a87531896 0xdf401181968083 0x2ec5b140b38792) (w 0x312c61280410e9a 0x2d8a020c6f50ea6 0x30940208751017e 0x59637a87531896))) (q (q (w 0x8ac32681ed0541 0x29bc15c8d96832f 0x24e444d86850342 0x11ec1a485630426) (w 0x40c015807700f2 0x1d543a5874315b6 0x2fc30687450e8e 0x42c63680410ea2)) (q (w 0x1bd43a98c4b184a 0x33a0b2c1650e9a 0x29143ed41ed941e 0x10bc1f188408623) (w 0xf7604486108793 0x33a210c3071a31 0x13ac2c384238b36 0x1f45bd445d87b6)))) (q (q (q (w 0x12060de8867070e 0x30414288db1601 0x1204102820b1ad2 0x16c0678bef02b6) (w 0x1c8c43180c7071e 0x2bf415d86ce8903 0x120419444c98f3a 0xac46e89a91662)) (q (w 0x132427385ed01e6 0x1e7406680750146 0x1e74634850f018e 0x1f9a194c0c1018e) (w 0x132641984819696 0xca4431872312ae 0x31c060879d18d2 0xca6051807500f6))) (q (q (w 0xac02780f50f39 0x13c235879c8997 0x2ac410244cd8056 0xca415a82bb099a) (w 0x82c6608afc899b 0x13c3ce82030232 0x158e518804d0e7a 0x132c089c1130ebd)) (q (w 0x22e413a863f0bda 0x13c3ce82b90446 0xca40ad804d0e7a 0x158c0b787e71462) (w 0x133404988328997 0x1e745c48c691592 0x1f9c4b581df05a2 0x8f403b807f1902))))))) (q (q (q (q (q (q (w 0xca457e82b91846 0x311442043298996 0x1b5c3be44cb90ce 0x33c43188230ba2) (w 0x2102266c3291772 0x1fc43384cd138e 0x11f42e744cd8652 0xe7c18788331316)) (q (w 0x79c6408a8b0056 0x2fc469783490abe 0x1a0c38184cd1802 0x218c41184e701de) (w 0x8dc5dc84f90652 0x1f1a266cafd0576 0x1b5c2a286fb0b82 0xae22b1c3510ba2))) (q (q (w 0x32442e644cd899a 0xad464082bb05a2 0xcb433445879846 0x167c1cf839b06de) (w 0x26e4067834906ce 0xc6a0f3c1e712e2 0xe7c213832d0022 0x219c26583510df6)) (q (w 0x177c0a5866303ce 0x9bc2c3824f0512 0x1a0c320870304ea 0x204427384d101de) (w 0xca441187b510b6 0x88c42081c50a1e 0x324451f802b0572 0x5d43f3815b05a2)))) (q (q (q (w 0x79e15a81df0406 0x11222c3c4cd1902 0x11261df84e70d06 0x208c2c38c8d0e7a) (w 0x6f42668c230652 0xca422488228b0f 0x1752224c1bd099a 0x1fc4fb810309be)) (q (w 0x3204517807700a6 0x308c15c82b50652 0x6f426684f50b0e 0x422224c73d0892) (w 0x28fc64044df8092 0x161e0de8c231516 0x31a4419894d178d 0x1f9c03f879d024a))) (q (q (w 0x56c0ba804900ee 0x79c3e782030892 0x217464081df05a2 0x88c61182b5099a) (w 0x161c01581bd0572 0x1dc587887c83cf 0xad415d82b900a6 0x310410f820b0b0e)) (q (w 0x6f419481e7099a 0x17b463480f283cf 0x28c01580c109ce 0x79e0f380c70f3a) (w 0x1fc4e383bf0995 0xbd2224c8230566 0xac22482bb0436 0x1cf40f3804f018e))))) (q (q (q (q (w 0x9e43f342f58092 0x322c1728bc7050a 0xaec0ff86550bda 0xacc15c80ef09ce) (w 0x2b3c1fc807f1066 0x1e7401580cd138e 0x1e72224c1e705ea 0x3142089c73d0226)) (q (w 0x2ee406745878146 0x166e17a8c8a8b2b 0x19842e0ca93019d 0x109c419831b0a1e) (w 0x1ed442d88110df6 0x245c1cf8011010e 0xc6e41183510ba2 0xc6c1ba848712b5))) (q (q (w 0x2bc2eb85e50ce2 0xe7c079832d0022 0x139c23589170bda 0x216c40884cb0ba2) (w 0x219c42083510f6a 0xac224859b1046 0x79e17a879d03ce 0x165c5608bb50f91)) (q (w 0x1f9a18dc2431b56 0x35c44198bef1172 0xca40ff82f50f3a 0x44c235444983ce) (w 0x79c02684490f3a 0x314217ac02b05ea 0x2340b244498086 0x1fac0bc876c890f)))) (q (q (q (w 0x5e63c5874d0faa 0x1d02265c87b0e41 0x4a626581290232 0x5040a1813f13c1) (w 0x2c416182a28997 0x17365b0839a8b37 0x36ba330c2cf191d 0x19c60c3822b050e)) (q (w 0x33a367c971019d 0x8ec06743f787ee 0x169e2d380ce8477 0x33a2cbc597019d) (w 0x13d406745998b32 0x16ae2bf85aa89eb 0x13ea121c243019d 0x164c06744fb8afe))) (q (q (w 0xfc61f880ce8b27 0x33a1fac3f5019d 0xfec06743fd87fa 0x8fe11f80ce87f7) (w 0x33a2d2c5a5019d 0x295406742418482 0x13e62bf84f88e8b 0x33a3a7ca9f019d)) (q (w 0x2244067475d971e 0x203e5a180ce8fcb 0x33a410cac1019d 0x199406748319726) (w 0x20ce58280ce8ccb 0x33a340c681019d 0x164067483f9832 0xcfe19f80ce80b3)))))) (q (q (q (q (q (w 0x2fca42bcc3f019d 0x2d5c06748618afe 0x21ee2bf8a6090cb 0x33a3e4c7c9019d) (w 0x316c0674891942e 0x22e663080ce9137 0x33a466c8cd019d 0x2a6c06748d39796)) (q (w 0x127e24f80ce9203 0x33a49dc9ef019d 0x243c067409f813e 0x25c662b80ce921f) (w 0x33a4e0cd03019d 0x2ec406747bf8f7e 0x27be6db80ce93c3 0x33a504cdab019d))) (q (q (w 0x22ec06744a38946 0x8e611c80ce9177 0x33a035c06b019d 0x137406746e38dc6) (w 0x283e54780ce89bb 0x33a12cc57f04b1 0x26640674a1795a2 0x27f62bf89fc9333)) (q (w 0x3232522cb7f019d 0x260c0674a558afe 0x282e50580ce9307 0x1e6a530cc05019d) (w 0x16c067479b8afe 0x2a0e2bf8cd480b7 0x33a459c8b3019d 0x764067405f80be)))) (q (q (q (w 0x257e4af80ce83b3 0x33a543cc17019d 0x2d9c06748eb91d6 0x35e06b80ce951f) (w 0x33a3f6c7ed019d 0x1c140674a9397f2 0x2a6e6e780ce8e0b 0x33a1a3c347019d)) (q (w 0x15fc414497f92fe 0x23f647e80ce9053 0x33a54fcddb019d 0x373406743ed87da) (w 0x3e607c80ce955b 0x3212555caab019d 0x1ac40674ab38afe 0x1dd63ba80ce8d63))) (q (q (w 0x732560cc6f019d 0x96c06741cd8afe 0x33e18d80ce84b7 0x211c52389410a21) (w 0x1cc4512828115e2 0x7ac49e804f0056 0x42c5804281812e 0x2efc1428097020e)) (q (w 0x1dca18dc0970212 0x2ec0d0828501be 0x28c0638bbf1482 0x41c08482050216) (w 0x37e04b831b0416 0x1bd4142876f0e61 0x37e06f80490502 0xf5a140ccbb1bc9))))) (q (q (q (q (w 0xfdc4e3431b8916 0x82c0e6843c87af 0x42c077865505ce 0x2bf415d8099139a) (w 0x73606382b900fe 0xaec0e681730979 0x7364e6810b15fa 0x139418385d91091)) (q (w 0x207c015843d0872 0x27344b584e70d06 0x6f406380990212 0x36416c44e5839a) (w 0x21f22bfc08104be 0x1fc15982bb10d6 0x42c0e681bd09ca 0x2640848049139a))) (q (q (w 0x6dc2bf41cd818e 0x165412187c907f6 0x31c04c89cd039a 0x36412f8084839b) (w 0x21621c80810832 0x16fa06cc6b70d1d 0x21843868419887e 0x79c2e986b718ea)) (q (w 0x68415d84bd050a 0xfbc03f82b90566 0xfbe29e83f907f6 0x2eca042c0850565) (w 0x1adc09e870d108a 0x7fc57e843f0216 0x90c27d85271866 0x294421c8a5b010a)))) (q (q (q (w 0x2734085896b07de 0x4240e6853d0092 0x362042c0c70132 0x1244b581e70ba6) (w 0x14b406380990212 0xaba042c1cd010a 0x2fb414281ff19be 0x42c48a8d69047a)) (q (w 0x21404c89cd0212 0x32451e4085818e 0x7361fc89c681b3 0x1d2208fc11f0095) (w 0x2e843ea41e78516 0x17442768512855f 0x139640e881f07df 0x352a157c2af0fc5))) (q (q (w 0x15e2289c08712ae 0x275a2bfc57b1a76 0xf0c64d476f8056 0x250623e84d8927b) (w 0x106662812d0081 0x27363f889630fd5 0x25824ebc9630fa9 0x6845c341218242)) (q (w 0x1f6c090874692c3 0x1f9c3b3843f0ba6 0x1ef659e87bc8243 0x81a51ec01b15a9) (w 0x29060b8821f0092 0x1d1c48a81150f09 0x296e1118598948f 0x291c568c2c30979)))))))) (q (q (q (q (q (q (q (w 0x360c31d4ad38fa2 0x25ec0194af5810e 0x12745e44b058c02 0xb0c52385f09637) (w 0x325a598c5d30fa2 0x13d46784b3786c6 0x3bc36f85789683 0x35425a1c7e30ac2)) (q (w 0x162a19ac3350316 0x37043bf4b4b84ce 0x2d5e01588e696a7 0x2d6e3b481270fe1) (w 0x9ba5b0c12d02c9 0x65a5b3c27119ee 0x42c5484b7b85be 0x211c093877896ff))) (q (q (w 0x282403b849e9713 0x2e3e3ef81ed83da 0xac36489f10f6d 0xd8c3ea81d91312) (w 0xcec20b830506be 0x10f44808599060e 0x32403a807b0f0a 0x11d41a480a31382)) (q (w 0xfdc3ef8a471176 0xa8c2ce8a5a83b3 0x291c3e882c71216 0x1d9c06b80a3107e) (w 0x11f41fb8bcf1822 0x1f6c5cb86b50bde 0x1f543ef81d911e6 0x1f9a163ca47087e)))) (q (q (q (w 0x2eea163c2c708ae 0x11b424f80870132 0x1f6c20d86b50c16 0x10fc52387df11e6) (w 0xcee01581d908fa 0x28c07980c90f09 0x2fa4015833b0e8a 0x106c35a860b10e2)) (q (w 0x291c3ef88f30fb6 0xb1c0ec847d087e 0x1c4c6f884f6858f 0xb1c4808b8f07ee) (w 0x11f452380da858f 0x2dcc16387d503b2 0x230a0ecc6cb01b7 0xb1e1af81210942))) (q (q (w 0x1f7c182840f1749 0x1f6c26c847d0242 0x486523843f17b6 0x2e341f78b450a89) (w 0x19cc2b087e30fc2 0x1f74195879f12b6 0x13ec3f187d50fa6 0xdd43ea83410242)) (q (w 0x1f7c26a86d30e1a 0x2a5c3ec84d9091a 0x291c21f8bdb0fb6 0x10fc523870d0776) (w 0x1f1a090cbdb0fb6 0x1c2a19dc3df0816 0x4843f3434187c6 0x48416389d68243))))) (q (q (q (q (w 0x10fc5238a970fb2 0x562090cbdb0fb6 0x304c13742c79646 0x28cc09d82dd0342) (w 0x135449284d30bd2 0x34c426c43df8456 0x258c3ed440f917a 0x13ea20bca470faa)) (q (w 0x36444e644579192 0x1a3440b446d8fe2 0x12866868730893f 0x31d2236c6c508d9) (w 0x2832207c9b7081e 0x19ce0638afd03fe 0x2c042c886d51685 0x21f415d8abf136e))) (q (q (w 0x2d8c0308a670692 0x42c1058221026a 0x352411b8109010e 0xb1c0cc8307018e) (w 0x149c295852d0a12 0x18627d804f040e 0xf2417282bb157d 0x18fc31b86930caa)) (q (w 0x21c08588d704e6 0x32040848105046e 0x88602787e7018e 0x9842df843f1325) (w 0x1cd22c8c63513b2 0x16440988bb30436 0x19cc08582bb10fa 0x21c03b80c702e2)))) (q (q (q (w 0x13c0638d490212 0xc1c1108521060e 0x186030817102b6 0x42408588250105) (w 0x135c51384991856 0xc144d480c71a92 0xdf428483430762 0x13ec0308525186e)) (q (w 0x31c6114061809e 0x2a2c64f8c8f0443 0x13c03081bd1426 0xde2030c6a70a22) (w 0x13ec502434387c6 0x16fa31fc1bd0b23 0xc942ea82fb0b56 0x6640c481331532))) (q (q (w 0x95c03b8c8f0206 0x31c50a89f51846 0x80c0308a0509f6 0x5620c4c0610c7e) (w 0x7fc59681998442 0x626030818902e2 0xaac082810b0be1 0xb8a110c2bb040a)) (q (w 0xaec110820b11ae 0x31c58c84bc8443 0x19cc464425791ae 0x2afc51c83c88b57) (w 0x235c3f384cf0446 0x13ec28884d3129e 0xd4442045f18b56 0x219c2538d250c7f)))))) (q (q (q (q (q (w 0x28c06580bd0216 0x13544c08109020e 0x129c04385f0894f 0x81c10585ab0a22) (w 0x18411082570ce6 0x18450242218312 0xb3c207425789f6 0x308c33981a10ba6)) (q (w 0x4144e3810b018e 0x95c5b780c700f2 0x2cb427d819102b2 0x2a2c0cc425780c2) (w 0x8845968257037a 0x34fa0ccc18900c2 0x6240cc817508ae 0xde2030c00100c2))) (q (q (w 0xf8c4a2897d0b8a 0xd241cc41898456 0x95e46a88fa8333 0x1d5a1bcc56107dd) (w 0x174c42e440f825a 0x129e0e581b488af 0x21622d5c087161d 0x21f22e2c95f00fe)) (q (w 0x17c622b8845081e 0x1ddc6b980bf0c19 0x42c093812f0f2a 0x21140aa815702a2) (w 0x84c2f8467388ae 0x1046fc45f18002 0x1fd422b88450906 0x1060ab815102aa)))) (q (q (q (w 0x1a9e22b840f1089 0x1a9c6fc847d0c3d 0x187e22b87f5108a 0x1d5c5c182851945) (w 0x251436087df0446 0x115c422861f0146 0x1fd407786550586 0x2e8a020c0411072)) (q (w 0x13f42b08a1115be 0x115c42288090f5a 0x2a9c40d461f8432 0x187c42a8b750382) (w 0x37e45d784831072 0x115c42283010a0e 0x54427386830fea 0x104319840f02ae))) (q (q (w 0x214407786550dbe 0x5540a88457108a 0x14fc396404182ae 0x8ac28381550fea) (w 0x141c6b789070fbe 0x70602087f50a12 0x24f414284190821 0x8ac069826f0ce6)) (q (w 0x241c29387df02b6 0x142427e850d0a0e 0x244402088090f5a 0x1684246885d09ce) (w 0x20e426886411692 0x70442a8b4d0906 0x115c42287f50586 0x17143fa82c30be2))))) (q (q (q (q (w 0x1a1c10c8a808083 0x13f4669896316ba 0x115c42288090f5a 0x2bba0e0c0ef0dbe) (w 0x21f458085790316 0x1eb427e861f1746 0x3bc36f8adf1012 0x106622b88450ac2)) (q (w 0xb2c20383c11afd 0x252c26c846316fa 0x193c56f8419169a 0x13f42b081c11036) (w 0x1a9c20f88090f5a 0x2144f18c271222 0x21140aa815702a2 0x1c0c36f865508ae))) (q (q (w 0x141c697885501de 0x21720e0c0410a16 0x143426c843f0b7e 0xa1422b88450a12) (w 0x70400086a716a2 0x355419a85788833 0x20243d684fd0b8e 0x250c1098457108a)) (q (w 0x3bc36f86a716a2 0x70620c81c10002 0x24f45de8bc50e19 0x13f425e887d049e) (w 0x70431988090f5a 0x5540a88491091a 0x19cc22b884502ae 0x141c69788551692)))) (q (q (q (w 0x120c41c80410a16 0x250a127c457108a 0x21141278001081e 0x126c3ca424f88ae) (w 0x120c41c80410216 0x93c15d8457108a 0x27dc0138072866b 0x3141808155092e)) (q (w 0x1ce1e28b32804f 0x18cc222808b1a35 0x278c19a80c50382 0x1ddc12782bb004e) (w 0x21142418839092a 0x544020847d08ae 0x9e3ab815702aa 0x2df42df893d1bd1))) (q (q (w 0x1c0c21f8c810882 0x3bc26c88bd0caa 0x1eb428484fd0a1a 0x18cc22b88451012) (w 0x5440ab81550382 0x115c422840f004e 0x21fc0588aec804f 0x1cc46a084628083)) (q (w 0x55646b8b5082a3 0x9ea0abc02b1351 0x1b9c59f41c1850a 0x1662127c3c514ae) (w 0x9c182427b976a 0xc1601388fe8603 0x1d7219ac027158d 0x9c0ac440f804e))))))) (q (q (q (q (q (q (w 0x10660138be082b3 0x2f3a22bc02710e1 0x9c3e14497804e 0xce6013833889fb) (w 0xf42092c0270249 0x9c49743d1804e 0x8ce01382328a0f 0x1bf2284c02714c9)) (q (w 0x9c4f7450b804e 0x171601385c88a1b 0x1aa11cc0270471 0x9c53d406b804e) (w 0x17c601389c48b93 0x2eca30fc0271331 0x9c5f44633804e 0x75e01381d68c9f))) (q (q (w 0x34f2339c0271189 0x9c3dc46a7804e 0x1bf60138c648d97 0x30aa1a3c027068d) (w 0x9c4dd470b804e 0x36601380d88e27 0xb1a0f6c02703d9 0xff44e34027804e)) (q (w 0x100459083e8858f 0xfc1878bd51bb2 0xfa623586d9002e 0x12f443e840b19c5) (w 0xe72205cb49169a 0x9ac580439d8b9a 0x1fa45748cd08b9b 0x28c2a581a10356)))) (q (q (q (w 0x1b4c2f6865501e6 0xbbc313862d1126 0x161c690454b85e6 0x7dc0d088f10fd2) (w 0x2e64650454b8a96 0x200404985f68b0f 0x40d58b868c4f 0x18b63f482f305de)) (q (w 0x1d2a39ac4450e95 0x20042fb8757811a 0xbc41798a188ebb 0xbc41778dde8eef) (w 0xbbc17685868f2b 0x21da3d6c7ff0b0f 0x200a3dbc2f105de 0x232437e87e9110e))) (q (q (w 0x2544078802b0146 0x1ee604982f105da 0xc161828087096d 0x1e542338a430f11) (w 0x280a25bc2f105de 0x1d2a3e1c2f305da 0x1b5c34d47c7822a 0xbcc17787df8ba2)) (q (w 0x20262e988048feb 0x1d2a40dc789023a 0x3bc32a87c70d7e 0x1bf23e3c7890f76) (w 0x1ffc06589750c96 0x20143db886f1006 0x1a842c782230ba6 0x139c376862f122e))))) (q (q (q (q (w 0xbb426984d10ba2 0x1f1c17882f305de 0x1fd440682131022 0x72458f464b8f76) (w 0x1b3c0dd81588f8f 0x14b429b85790abe 0x103241cc4f510ae 0x2f7c0ad814d0a7e)) (q (w 0x1b7c40888391416 0x1eec109826501de 0x1f0a29fc80d09ea 0x14fc3e1c80b14fa) (w 0x14fe3dd87f50c96 0x20140518a950e51 0x21bc233802b006a 0x245c3508789073e))) (q (q (w 0x200c2e884e70b0e 0x192e17882ef05da 0x192c0f684f50f85 0x14fc316880d0f76) (w 0x1dde58987768c97 0x192e29f87e90c96 0x14fc3bbc7770fd1 0xbb43ab8dd88feb)) (q (w 0x192e325880105e2 0x11ca3abc45517f9 0x9943e1883989ea 0x1fd432587ff0f76) (w 0x1d7429f862d101a 0x37c4480453f967a 0xf2e1e587948c5b 0x1fa4316864b9006)))) (q (q (q (w 0x119c0518a9e8c5b 0xbc417784e70d42 0x2a7c03a88b08f87 0x2a4a316c53f0c5a) (w 0x7b432547f589ee 0x192e27b87f50fd2 0x2b0c4f5462d8c5a 0x2a7c121807d0b32)) (q (w 0x46a3fac53f037a 0x115407788050d52 0xc0461088110e52 0x14fc03a843d063a) (w 0xfec316864b087e 0x200c49683fb1492 0x192c3fa87e90796 0x26425b431d8c5a))) (q (q (w 0x2b6440184e70d42 0x1e2402780850fd2 0x12da18ec53f063a 0x139c6ec86a1010e) (w 0x237a1e5c2f105da 0xbbc3e1880d12c2 0x200c1e587e905e6 0x14fc132831d1002)) (q (w 0x25ac0438dd88797 0xc7440082f105da 0x42c36e44b78a7e 0x21c28d810704d6) (w 0x13446ec8a590cba 0x32c3b587e909a6 0x13c1e584b7017e 0x202c17882f305da)))))) (q (q (q (q (q (w 0x9ae18e88010a7e 0x1ee41e5c69b1019 0x14fc17982ef1036 0x146c408815b0f12) (w 0x1a4430586c30dae 0x9ac3c486270d2a 0xbcc176831d1002 0xe0c5c3426b9016)) (q (w 0x89c678880d113e 0x1b5c28a858f0a62 0x134c2e88a590dda 0xbcc17782ed0532) (w 0x7ac1788005100e 0x9ac27c87770a7e 0x202440840059016 0x174448b826b90de))) (q (q (w 0x143ff82ef05da 0x2a6c1fe8a48800b 0x3242338802863b 0x1e24043896b0146) (w 0xbc417786270bee 0x139c35086930a7e 0x1e2408b89048707 0x1d2c40188050fd2)) (q (w 0x281c2e283b90132 0x17b429f8a5d09fa 0x1c8c1918bfd09ce 0x138a08bc0050706) (w 0x46c402818d831a 0x13c02687890e52 0x139c488853f022e 0xe0c5fe843f0646)))) (q (q (q (w 0x22a43c44117800a 0x20143a589a10056 0x1c4c22a845106fa 0xc8c08b84fb0eca) (w 0x14287838317fa 0xe0e27385ed0a7e 0x1ffa1dcc5d31021 0xbbc176838304d6)) (q (w 0x1daa135c4e70d06 0x1e2405180ab186a 0xbc4177879508ce 0x200c0f6875c8157) (w 0x139c35086930156 0x9ac5a087e909ea 0xac402853f000a 0x45c3ff839f10de))) (q (q (w 0x139c34182ef05da 0x143ef880c800b 0x2782002c2f305de 0x143e980ab89ea) (w 0x9ae045874a822f 0x253c1bfc73506fd 0xe0e17882ed09a6 0x115640083b9100a)) (q (w 0x115400286ff0fa5 0x45c1e544b7871e 0x19f436982f3096e 0xbbc1dc880510de) (w 0xec4182411785da 0x1aa420d430588fa 0x3cc4198601087e 0x47418280710056))))) (q (q (q (q (w 0x11f405180c90f12 0x143e988b71492 0x11541fb83b9100a 0x1ffc3f681170ffe) (w 0x143e98455022e 0x1404d87d2822f 0x174c3db8804860b 0x45c40184d51302)) (q (w 0xfe440141179022 0x2a2421f84390906 0x4c439483bd12aa 0x23e4081802b0216) (w 0x1f4c04e82ef05da 0x13421e5c0bb000a 0x13c3dd821114c6 0x23e401583cb0ffe))) (q (q (w 0x40c09887290216 0x143e9809d0176 0xf2c1c188008797 0x1156098860c8797) (w 0x378a1e5c3cb1009 0x12de08b82f105e6 0xbb46c044e38446 0x2d443dd453f85e6)) (q (w 0x56c29f880b12ae 0x138c13e8283050a 0x49c1c18801013a 0x143e983cb0ed6) (w 0xdfc4004383900a 0x1fa21bfc2f105da 0x2c0414d8285026e 0x20143c4811d10fa)))) (q (q (q (w 0x296428d815b096e 0x143e9838309a6 0x4de40582ed05e6 0x82c0f882070f75) (w 0xac28d815b026e 0x134c23586d914b2 0x1e2408e82f305da 0x21c40588050706)) (q (w 0x88c52c88e2826f 0x202c09b84b709a6 0x143e982f305da 0x253c27e837e826f) (w 0x2bfc043869f0056 0xbc417780410f2a 0x20141c18789023a 0x379c13f4041826e))) (q (q (w 0x45c0158a071862 0x20141c18789023a 0x27e213fc0050fa6 0x197413f80f30536) (w 0x12dc26885ed0446 0xe0c3c4811d184e 0x4dc40280050fa6 0x292213fc0411006)) (q (w 0x9fc043807907ca 0x20141c18789023a 0x200c6bd80411006 0x1063f481eb0082) (w 0x9fe1b1833508e9 0xe0c3c480410f59 0xe0c2c387888083 0x2ff422b89308537))))))))) (q (q (q (q (q (q (q (q (w 0x2bc44dc86a6866b 0x1f4c52489c917da 0x1ffc0668365000a 0x92020c0410536) (w 0xbbc5fe843f0906 0xe0c3c4811d05e2 0x964018137100a 0xbbc176804313c9)) (q (w 0x10440183830f12 0x20142d9874a8537 0x200440183830f12 0x10414d87ff004a) (w 0xc146ec8800804b 0x10604382f105da 0xbb46ec4025804a 0x84c2a5429b85e2))) (q (q (w 0x20141c18789023a 0x4dc40684fd0056 0x2004135829a860b 0xe0c3c48041060a) (w 0xe0c3c487ad004a 0xbbc176886e804b 0x26c5fd4041900a 0x2ff44ef881104d7)) (q (w 0xdfc02087ff14d2 0x1bbc37889170d26 0xbc417982230b1e 0x1eec0ba8805022e) (w 0x143e98137004a 0xba448e80f48083 0xdfa08bc65d0c16 0xa1408b86950136)))) (q (q (q (w 0x1044ab8ca7010e 0x20141c18789023a 0x1eec00287d302ea 0x161dc8137004a) (w 0x2c0c2aa81ff0759 0xbec19f866506ce 0x174c29d85b505f2 0x185c3d987e50326)) (q (w 0xbe419f402589ea 0x9040a9889a8083 0x5d427a8aab037e 0x4de2e987b3004a) (w 0x19920c9c2411041 0x4dc36782a91606 0x13d401281930ba6 0xc0418f8366804b))) (q (q (w 0x9427a82a9121e 0x8140a68782826f 0xd9c1d2856d193e 0xaa448786cf0482) (w 0x4dc41082fb004a 0xc0209bc5d309ea 0xc920c9c31f06c2 0x8162e9840f07f6)) (q (w 0x13d40c9869d05f2 0x30ca0c9c831004a 0x27a40df8159004e 0x90c2e982410476) (w 0xbfc410869d074a 0x13d4418819305f6 0xcfa013c137004a 0x4dc013854f05fe))))) (q (q (q (q (w 0x64c10280248327 0x9c2a78040804b 0x174c2d64041826e 0x37ac5558177029e) (w 0x13d4332830103fe 0x153c02080250d96 0x960c98137004e 0x1060a785370b59)) (q (w 0x149c020861f18e5 0x7740c980250cca 0x9627a8137004e 0x9e01c80af01e5) (w 0x15ba020c6610471 0x28b40088331003e 0x10c3798a35156a 0xda2008c0050776))) (q (q (w 0x31643c841379ace 0x2cec40941778ea6 0x46458041938e9a 0x127427441198436) (w 0x8160d082a883bb 0x32da14dc3d109d1 0x308c0ac42a99a5a 0xbb60de8a8b147e)) (q (w 0x20d2177c3650e89 0xbc626c87f112ca 0x333a179c60f0855 0x2f1c13a8ccb002e) (w 0x1430586410cea 0xaec2518700860b 0x104468784d88663 0x1fc219fc0ef0d52)))) (q (q (q (w 0xda63c887310e76 0x12821bfc8af164d 0x1aa419f89c3078a 0x2a5c3ed433f81de) (w 0x1d4c04684ce8707 0x4bc4418b948773 0xc8c33f85108797 0xfec21c43e5860e)) (q (w 0x1c3424282ea88af 0xfb420744b789b2 0x1dd21f6c4f507f6 0xfb61f6845707f6) (w 0x4fc2e687dd001d 0x1344363804303f2 0x103e00285d1126e 0x13f222bc0050925))) (q (q (w 0x7c41824493810e 0x11ac2688b01007a 0x345b841f18126 0x1b646ec8443002e) (w 0x141f187bd08d6 0x119c57c869689c7 0x144e5844d073e 0x5146ad87ae889b)) (q (w 0x276c4164467827e 0x9c64a87fa8a77 0x1c3426c85ed076e 0x160a29fc00509ce) (w 0x1426387fb065e 0x152e0028af2898f 0x19d401580a305d9 0x1814078454f978e)))))) (q (q (q (q (q (w 0x100422c456f84e2 0xb440dd8afc8b0f 0x2a2c52a80528b5b 0x264c1ca870c8b6b) (w 0xe1c136842e8b8b 0x1bf431c8aa08bef 0x22408a82d28c0b 0xb845bd42d38516)) (q (w 0x139c341839c8c4f 0x18b60ba8ac0873b 0x2e0231cc09907d9 0x3e438a464b87b6) (w 0x1b8c40782410b32 0xec41ce466187f6 0x69600281a4873b 0x1a2eec0050bb9))) (q (q (w 0x142f14007800a 0x179600285e48bc7 0x19a2332c00515cd 0x144ad4669800a) (w 0x19ae002866a8cfb 0x175a309c0050c25 0x142ed45d7800a 0x19fe002868a8bb7)) (q (w 0x1bda345c0051829 0x145f14691800a 0x1a760028b6a8d2f 0x2d1a34fc0051835) (w 0x144b746cb800a 0x57e002815e8dbb 0x3332371c00519cd 0x145d146ef800a)))) (q (q (q (w 0x12d600284b48de3 0x3252379c00519f1 0x1448d46f7800a 0x1ca600287a68e2b) (w 0x8c205cc0050171 0x140524231800a 0x1cd60028d2a814b 0x3a3a2c0051ac5)) (q (w 0x14223400f800a 0x1d2e0028a6e888f 0x249a3aec00513cd 0x1448c4765800a) (w 0x1dd60028d0a8ed7 0x2f723bbc0051789 0x1449e4783800a 0x73e00281ce8f13))) (q (q (w 0x123a3cac0051b41 0x14018448f800a 0x34e00280d28063 0x16021dac0050769) (w 0x146a84581800a 0x1eb600287fa8f4f 0x9ca002c00507d1 0x283a1f4c4d10c82)) (q (w 0x39408647b38182 0x214110410d9622 0x1ede32a89f88443 0x21f20bdc14d02f5) (w 0x2aec3b047b990ea 0x1f6c5ca87248f77 0x1f4e1d888bc8f87 0x22623efc09308d5))))) (q (q (q (q (w 0x18163028bc70762 0x1f963c88bd30ec1 0x11d23f4c63b0db1 0x175c33e47f587ee) (w 0x15140e586dc8ff7 0x23ffc351190e 0xd40fb480193e2 0x220413e42118422)) (q (w 0x1c1c3bb423f847e 0x1094402c67f1007 0xcb41ba860e900f 0x202608a87488c1f) (w 0x238a405cb0b0e69 0x2036120897109d6 0x203e150801d0545 0x204636082690db1))) (q (q (w 0x106a27ec4fd0a21 0x254c488842b18be 0x177a40dc6550cb6 0x13c395482d8bae) (w 0x4743c348318092 0x211623e897c9067 0x2e82238c3bb08e1 0x14a41f748558ac2)) (q (w 0x70c0bd89f08a53 0xb342c0887c82f7 0x16060ad83868387 0x21661878dd509cd) (w 0x294a06cc09901b1 0x2e5c125885d866e 0x195435482e705d2 0x21a64348a2490e3)))) (q (q (q (w 0x20ac43e85ff039d 0x73e61384d9117a 0x15f42bd81d310e1 0x15ee00786b483a7) (w 0x17fe01f8313073d 0x3419785d70f59 0x9c23083990736 0x21de224800090eb)) (q (w 0x612440c00f09a1 0x30c5244883843a 0x169c2cc40c387f2 0x9542cc48878476) (w 0x14142ef425584ba 0x68c0d4858b0bae 0x1c5212ec1410456 0xa8c49581a30352))) (q (q (w 0x9ca151c4d10bde 0x13d45ef46298c52 0x19be2ed866e8e2b 0x107244cc15b04e9) (w 0x107623e89b707d6 0x52a44dc3210601 0x4bc423489f8dc6 0x20cc3f848af8e6e)) (q (w 0x8240ca81d69067 0x12745d24195840e 0x22c66ac8944840f 0x3742462c6730755) (w 0x2a4408f48e396fe 0x47e47186110216 0x2471c28b0c21 0x13400042018402))))))) (q (q (q (q (q (q (w 0x23fe08f8c8a91e7 0x23fc482c5d30989 0x174c645411f823e 0xfa2485c4c511ff) (w 0x4c454843e98516 0x246614582728263 0xa82440c2131101 0x177c60781a304ce)) (q (w 0xa1c16e874b08ae 0x115e31782e10512 0x76a48dcd490001 0xd7248ec6d916ee) (w 0x10421aec5dd0cee 0x1bc43bb842d065a 0xfc36546778922 0xd6e057835a924f))) (q (q (w 0x24b6005800d070d 0x24be00e801f170d 0x20d2498c22b04e9 0x7d23b8c7710f82) (w 0x109433f41f5830e 0x6de0db8000884b 0x249ec30f0a75 0x136c0004951947e)) (q (w 0x1ea4002883a89b7 0x2556161811092a7 0x349c13a822308b9 0x1714235445d82c6) (w 0x256e15f816c8b8b 0x24afc2bf05cd 0xbb4000454f8a9e 0x104168823885db)))) (q (q (q (w 0x25865a080008083 0xbca497c92f01e5 0xcb4006801706ea 0x1b6423584d90d26) (w 0x2acc41a84e71326 0xbce3de87a9106e 0x1c3440c87a50c1d 0x5c00685c509b2)) (q (w 0x1a4c21586d908d6 0xb0c4fc437589ce 0x20d42f286768c1f 0xbc422f87a9106e) (w 0x1b6421580171222 0x139c349842d001a 0xdd421642f188d6 0x139c5ea8693102e))) (q (q (w 0x20742e2884686eb 0x5fc000437586ea 0x10b6006878282ff 0x1eb222fc7a70221) (w 0x1f1419683410cc6 0x139c26c870d0d26 0xd0669f8000865b 0x198e1ba8cab1325)) (q (w 0xe4079801f10b1 0x1c1c1db8d7d0e1e 0x244305894f122e 0x134c2e884d90e1a) (w 0xede1878bd509a2 0x186a3decc010001 0x20d20b5c16b0bc6 0x30bc079461b911e))))) (q (q (q (q (w 0x1a842f6891f15aa 0xb6c338485989ce 0x19c6049893085b7 0xeec18787070d2d) (w 0x1eb45ca469796ba 0x17923d6c5d70f06 0x138c48f87770122 0xedc3ea432d865a)) (q (w 0x24c3ee80930f42 0x20ec6ca84e2911f 0x2072498c7970f5e 0x200c5ae496f92c6) (w 0x223c3314803884a 0x175c280867c8cc7 0x1634276803f0a2a 0xeec34b870706aa))) (q (q (w 0x119c5ae830f0e22 0x1cbc39d87ee8e0f 0xf8c2b147118f1e 0x1e344d1878f0f32) (w 0x194416d8ae48ac7 0x135449280ef0caa 0x13a24b8c8ad111f 0x376421f80e7108a)) (q (w 0x139c349810b0f8a 0x4fc0fd44e987c6 0x28f447448458282 0x1f6c3e88cbf065a) (w 0x1bac6d484e70d42 0x186a196c3e309aa 0xcb4049867509c6 0x17b437588291b52)))) (q (q (q (w 0x14441f184e709aa 0x262633a8bc2865b 0x28924c9c20b05cd 0xb0c2054999832a) (w 0x210c4ddc8491343 0x314c6fc49c18f56 0x272e17c8324938b 0x1f8a3f2c55b0fc9)) (q (w 0x1f743d087d11342 0x278e48180d293af 0x208a0ecc09303b1 0x27963da8863000a) (w 0x1dda30cc61916cd 0x179435d4425884a 0x21a44cc49e789e6 0x21c015899982ea))) (q (q (w 0x139c2f686d901e6 0x14fc37b84c693d3 0x9c42d87e710ce 0xca29fc4e70bda) (w 0x39407f4033887e 0xc0e043830281ff 0x249443c86490b35 0xb0c181887f0c06)) (q (w 0xf742b743038162 0x24c1f685108adf 0xac24943ed810e 0xb9a249c96511d2) (w 0xc0c00046498cba 0xc0c43b48799266 0x26c4cc43038162 0x21fe181882290ef)))))) (q (q (q (q (q (w 0x2102499cd671bf1 0x177a43fc7fd10fe 0x6410c86f78dee 0x23a44b282bf057a) (w 0x8ac36086d10ed6 0x2c442d87b50fce 0x210443f87fd1046 0x27ae1ee8bda8da3)) (q (w 0xac3008d111331 0x2c417488890caa 0x26665fe85109113 0x27be268865d0c1d) (w 0x124c3fe49f78ffa 0x1b441c7850f065a 0x15ba249c84113ee 0x1f9c058822b11ae))) (q (q (w 0xc8c0c6456f8ffa 0x15bc249418d97fa 0x322a249c84113ee 0x124e249856f81ca) (w 0x8ac4a282dd099d 0xeec438857c8da3 0x21c627a819c8afb 0x1ed43f383ed0a7d)) (q (w 0x3bc354896516ba 0x124c43f87fd109a 0x1f8a29fc8411046 0x24c5984a0787ba) (w 0x100c2f2868907ce 0xfc5038b650976 0x1ff405888e912ca 0x134430580271546)))) (q (q (q (w 0x135436984e70d42 0x9443f8841128e 0xf9e24980e50a7e 0x21c425dc8ad0001) (w 0xaf4117453f8ffa 0x233c15381f5057e 0x17bc00089f313f2 0x13444f4865d0c5e)) (q (w 0x2c4132885b10ce 0x7d6249853f0ffa 0xa9e28085030af1 0x13f20fac1f51081) (w 0x259401580870126 0x7d41f387e711d2 0x20240fac8410ffa 0x13f661c890e87cf))) (q (q (w 0x134431781f70342 0x52400082130086 0x39401284f510e2 0x15e60ba89f08a7f) (w 0x21c344c2410505 0x5d42bc802b01ee 0x2c429f84d10c16 0x3de0fa849307ce)) (q (w 0x40be8acd1a99 0xf9c058853f01ee 0x124c072811f0a22 0x7d408a875103ea) (w 0x124c012884c81ef 0xf9e0d78a4682fb 0x7d408e80f702fa 0x39401284c481ef))))) (q (q (q (q (w 0x7d20bec1f50926 0xdac1d540ff81fe 0x1d6c478802b0166 0x410984d10c5e) (w 0x1d244468d07079e 0x236c085817d01fe 0x3dc0fa811501ca 0x2cc0be83e68167)) (q (w 0x124423140b383ea 0x111c3ca40f78766 0x3dc14685e701ff 0x7d62f1862082fb) (w 0x1c3430586830065 0x142a019c4d109ce 0x1b7c2be427f84fe 0x216c4b887e686d7))) (q (q (w 0x1b2c07b8776879f 0x3bc36c803f0d52 0x1d921f3c46b0b8a 0x85c10c8039007e) (w 0xdaa223c76b08d6 0x1f9a1b5c65512be 0x124e42d87b5088e 0x292229fc0431101)) (q (w 0x5d44ab8d9b00f6 0x27dc1e787fc80f7 0x2ac05943cf8a7a 0x2a6c3a740ab879e) (w 0x124c3fe457989ea 0x13d40f6851103b2 0x208c05983cf0156 0x172428389948157)))) (q (q (q (w 0x175405583651186 0xf341d340ab8166 0x125c46143a7863e 0x2ae2b780aa879f) (w 0xca21ac4351b35 0x140c5754033877a 0x50c39643bd8a02 0x1ff44f9895a8927)) (q (w 0x92c000885b0f6a 0x2d4410989430a0f 0x143c132819d0002 0x2ac27d84d10c5e) (w 0xb044088bea8b8b 0x17260778655014e 0x346a3cac08f01e9 0x2522404c6d90146))) (q (q (w 0x249c36c4871827e 0x35b4440487f88d6 0x223607287f30f46 0x195424e8d5913f1) (w 0x21c23548f181de 0x27c42c9802b12ae 0x27a40ce80a308ea 0x15bc2e2459382ea)) (q (w 0x356407787b68b8b 0x2cc47885d48f6f 0x84c28388ce91e3 0x1954317800113f2) (w 0x143c07784d10b26 0x171405588f104ca 0x2ce0728c8b0166 0x175405581af17b5)))))))) (q (q (q (q (q (q (q (w 0x1fd428840b38166 0x164e58e88348a0f 0x177a2e2cbd10001 0x1ca60588729106e) (w 0x25f46f08373185d 0xe407943738012 0xf2e10d83ca8feb 0x23c62eb83e10cf9)) (q (w 0x24844ac81230b35 0xb0c32a86570c8e 0x191e6d1884c8247 0x69e0d385650a8d) (w 0x15842b2cadf0de1 0x38c411490f9422 0xed42358841007e 0x1444554808b0162))) (q (q (w 0xa346d782231652 0x19543fe87b510b6 0x61c26885ef01de 0x429e84bd050a) (w 0x14f444787e70ebe 0x1cec39e88ad10b6 0x1ff432882170586 0x14bc6a285148117)) (q (w 0x28445d4859f0cd6 0x15842768b4d1692 0x1b5c0c3808b10ce 0x12f42f689b50d86) (w 0xb0c27385d10ca2 0x216c3da88630ffa 0x1d72045c0b30c8e 0x2d72071c6c10452)))) (q (q (q (w 0x21021dac3bb10ea 0x261418045158162 0x85c3b246738ce6 0x1d763b580390432) (w 0x5623b2c28516bd 0x55a493cb351a72 0x13820abc02b18e2 0x11f454749478342)) (q (w 0x256e5cb8b5d087e 0xb0c3b2c7650979 0x2616165887c92bf 0x134c52c830f1019) (w 0x1d92406c6d9010e 0x14563fe82c30a2a 0x120c54b843f1239 0x195437487fc932b))) (q (q (w 0x145628a86e981de 0xe7c1b8801f06b9 0x28c286435d8b1a 0x3b4048835c86e3) (w 0x1a0c41189e5061e 0x143643187b509ce 0x136445e83770eed 0xac23e866514f2)) (q (w 0x14341b286fd08ee 0x2b4051845b0a7a 0x1ed442d84e70bda 0x13dc4f04377909a) (w 0xdc428883770a1b 0xdc424e805886e3 0x172a053c0a70efe 0x29a1b8c5050a06))))) (q (q (q (q (w 0x1ff428a808b0166 0x71c1b8822e814f 0x24ac0c38703048e 0x194407784bd0d82) (w 0x9943fe82c3014e 0x1cd4235408b8116 0x22e04586e8814f 0x1bf2117c25502b1)) (q (w 0x2f1c12ac0a30056 0x3ac1ce43778cea 0x2c2c38c84e9080a 0x2104411830f12fa) (w 0x1a4c28887b510c6 0x134c376882909ce 0x3542e740eb823e 0x15bc04540d58852))) (q (q (w 0xf4421f81dc8117 0x11d41ed83f10856 0x144408580a301ce 0x3a0eec49d023e) (w 0x1d72007c62f108a 0x1f6c22388e90012 0xf4601f875c873b 0x210c40b839d1069)) (q (w 0xef21cec7f10f56 0x48c4fc4429964a 0xeec3f58d670586 0xc0c41a412385d6) (w 0xba2181c7f1102e 0xb0c3f742e98432 0x3bc32a89f9175a 0x48e181812309d3)))) (q (q (q (w 0x17bc3f5822b0b35 0x2eac17584d10776 0x15be5d687ee8a2b 0x1aa421c892108a5) (w 0x144423180870242 0x34dc2418ce9128a 0xa1c39444538162 0x12f410c8217011e)) (q (w 0x1f644a2876b088e 0x10a416184530f52 0xb0c22944638ade 0x14542b78463102a) (w 0x1faa091c123073a 0xbac43c839d8776 0xcdc5b6865e88a7 0x118e3338613065e))) (q (q (w 0xc0e181845309d1 0x114e1ce83bb1265 0x1e52174c28905d1 0x114c5d644e9807e) (w 0x20dc3d4844688a7 0x20543ec8aaf0fde 0x1456181845388a6 0x1f6c4b283ed1375)) (q (w 0x1fc43d58843106a 0x48e09183030a2a 0xd72181c2931445 0x26c2e0435d8d06) (w 0x14561ce8bac8137 0x163628a80b11329 0x131c18980270bad 0x1c342c188bd0bda)))))) (q (q (q (q (q (w 0x1fac1ce87f909ce 0xc4e3f987a30fee 0x152c2f287770f89 0x11fc00d800906e6) (w 0x37844b288e9123e 0x14f428a80b111ca 0x36a427386a10d26 0xdce1f184d30dda)) (q (w 0x1ddc4b7830d0f89 0x6c00485e50cd6 0x2594474891f08fe 0xc4c05888e51bc2) (w 0x1bb44148da906e6 0x139c26986930d42 0x48c2c6851107c6 0xcbc33f887e861b))) (q (q (w 0x2b40be844b096a 0x1d9410c82170d32 0x194457280f708c6 0x101441b87a90586) (w 0x139c341870d117a 0x195429e86970a7a 0x1a0c07786df0d52 0x3022189c7a909ce)) (q (w 0x1a3c5a48ae50a5a 0x110c38343738586 0xdcc41e447f8a22 0x1c3432a843f0626) (w 0x20ec175881501de 0x22c091830d0fde 0x182c4e880f4861b 0xc4e354897b0d6a)))) (q (q (q (w 0x145404d8d370a21 0xd7225ac30d0246 0x1d94187809101da 0x14444a982c309ce) (w 0x20543f7853d0136 0x1fba04dc83b0f52 0x20f43d488371342 0x48c18684b50136)) (q (w 0x186c4af87f08137 0xe742b7409b8136 0x2edc04d84528247 0x11c204dc0e50136) (w 0x21dc000430d87f2 0x394186802b1ada 0x1c32186c09b0fd6 0xc361ce830d1b22))) (q (q (w 0x21aec21315f5 0x10d429544538b72 0x1954307830c886b 0x16843c4430d81de) (w 0x1e944d044b5891a 0x1d9228ac81f1032 0x213c16183e701da 0x16362698a5908ce)) (q (w 0x11fa1dbc777076d 0x1aa43418a590dfe 0x3bc27384d3080a 0x1fdc1ce88bd0e1a) (w 0xa5468f447f88b6 0x26c18686fe852b 0x1a0c425846a8b37 0x276c4b745b989ce))))) (q (q (q (q (w 0x3dc1b883b68b97 0xfc01c85e50586 0x3bc38186a90b72 0x134c52c84670b96) (w 0x26c23f859b0a22 0x2cbc235447f861a 0x172e37f809a8b37 0x1e0c33b892d1a29)) (q (w 0x1d9410b80ad01da 0xb0c328873b1bf2 0x1e9440c81eb0b36 0x1fac40e80ef0d52) (w 0x13442f784e70d26 0xc3423f85cb0a22 0x11fe23f87eb0976 0x3bc354809b12b6))) (q (q (w 0x1440189628977 0x1fcc3fb839d061e 0x139c34180ef0d52 0x166e2698a5908ce) (w 0x163418788050009 0xeec4b18b5d077a 0x1444233859b0b72 0x1b7c3418a590976)) (q (w 0x3bc27384d30d52 0x26c23f830d08b6 0x11f402c8d74861b 0x11fc18687eb1bf2) (w 0x27bc3f8430d8136 0x251c1bc447f861a 0x11fc2e544bb8ca2 0x14642ba83988b1b)))) (q (q (q (w 0x3f423d815b0692 0x1d9414280a315e2 0xc3c161865115ca 0x1a0c52c858d0a22) (w 0x3bc32a84e709a6 0x1fc404d847f108e 0x1b62186c30d102e 0xecc24740a7814e)) (q (w 0xe440585e50e1e 0x19d427484431bb2 0x198c1878093178e 0x1e8c3fb87eb0fa2) (w 0x3bc35480e50fe6 0xe6627386930bda 0x1d321d9c853111d 0xdc41f342d385a6))) (q (q (w 0x3bc38180930586 0x1b2c3fa85e488ff 0x3dc1f387770122 0x11fc3f087dd0cc6) (w 0x3bc35480e508ce 0x134c52c84e70bda 0x1b7c0e9887c891f 0x2c141b541d381de)) (q (w 0x1b2c07945758436 0x139c2f684e90eba 0x8242a88c4c8b1b 0x10e421b802b1862) (w 0x16e61fc84fb08e2 0xa2e5c7d50242 0x159c5ae8337091a 0x17ac189801112e6))))))) (q (q (q (w 0x107c021835d0426 0xf5403240038586 0x11d45358015092e 0x11c421c802b00ea) (w 0x2e2c0c880e507f2 0xc00085cb0023 0x4845d585750e4a 0x26c3ea87d10f42)) (q (w 0xe045830d0a1e 0x223421f85b90001 0x2ce416b4015939a 0x10e421b80870a3a) (w 0x106c1b18dac80cb 0xf6c032843f0832 0x8ac2c5858f0b3a 0x134c37680ef0d52))) (w 0x32c4fb09d6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,38386002170417147239402827366042697759),(2,2312449737668424247267662166745110),(3,220454363152390),(7,130869909538296972857040910),(8,186345023690220252973552430972848990393979091558858783),(10,2531439509425964500191939816853497896163868703),(18,1058472921126355058),(19,10551947481160811274251),(20,111611974221965),(24,3689560502618242146321),(25,7932536844291819167761),(32,68613440133636077340803186),(37,1277980),(42,10470162465),(43,102265050841121),(44,120960977182834),(45,102816619053134),(47,842273745968218226),(48,69823362131476081516896302),(49,6494010606653822582924),(50,338959623516282261805493381532213068431391),(51,8486511180284925698087),(52,100954456558823269682831407),(53,69823546729544850863652978),(54,1040418382992457758),(56,1058466322915647630),(57,202317388062737),(61,71032915284523647956803734),(65,15033622624),(66,118210050777247),(69,16644522015),(77,8265123243002826063903),(79,16375799922),(82,1012721393541430119660534341646),(83,222853085496281290939948040214),(85,1117021915707818015),(89,136354945515551),(92,27202970916779489044283398),(97,1058466323385409693),(103,136354609979506),(105,32342455289248690408390690),(106,940939010611021051510731014170),(107,8154429267762761384050),(108,127008291610783),(109,986406528108871734),(111,1008906933590286432),(112,67707963312575267686416417),(113,19109822904841900322993826641530314778),(117,5030607102133806601609147729567770),(119,413),(120,1288047087694594070),(121,1288047087694594062),(122,1288047087694561294),(123,1585320400450592800),(124,136903627563122),(125,14020579458185006104636),(126,12349530278),(127,1010265461218782099026634604569),(134,67707889498576271679389727),(136,32989040082969),(137,136350046224417),(139,130872677081337733121826838),(140,3758350353),(141,1585320401054195729),(143,1761313),(144,119309226369078),(145,8043708259921694244896),(146,8523382168583801094294),(148,10604380193),(149,1117019716349255887),(152,118208171581585),(155,554663031657897627277566001199),(157,517946396431958042),(163,1657522581810946093),(164,1008919576832491553),(165,14905419600110310195234),(168,106393737249296278226206736),(170,136351656042528),(171,8634112174271495790607),(172,12081004712),(175,31133529438104465258635274),(178,15032655896),(180,1058459725644046478),(181,30829305680793253087100934),(182,411078048925822023393198867443441444667426),(185,128649974456375),(187,8264852966543253045274),(188,62266542718690826520518734),(189,70730646787499311108546702),(190,58488060295680909584238072413102014489),(191,11806974655894640771104),(194,123155906691105),(196,4243161012352003268634),(198,1058472921126330575),(200,1121523315976298665),(201,10552501493737053216794),(202,833264898855452814),(203,6369444173129812637842476311650351),(204,1504313881341321286),(205,2029358041783033077782),(206,1117019716348993711),(210,32342455257719094366240774),(211,1630361895557357613),(214,6862832853051513225232),(215,136355146842167),(216,10994520702001000833034),(217,10994736874783114616842),(218,10994736881380184383498),(219,102815948431406),(224,100617260679225),(225,3689785682599610654746),(230,1053962723758031002),(231,2028481148540296019733353320390682),(232,69823841746828046554751146),(233,30831187428854747728461856),(234,11031603344631304355874),(235,98967926169768),(236,8080493622094966546455),(237,50583642456090),(238,6937141223661031260738377006440475),(240,981863890114265121),(241,129206173704365),(242,100615985537169),(243,102258474164279),(244,1941645),(246,124259512541298),(248,282276625233717865230715060255),(250,164379270135814),(256,792727004046802990),(258,129207784546347),(259,123709756686493),(264,1360130521329647633),(266,12148154512),(272,614088081851533396103170089075),(278,1378133375436881971),(279,945857638117474418),(280,4206118886174890213382),(281,6899906535768945041562),(284,6936818041063652671602),(285,12148170866),(287,846779546632380530),(288,12282388594),(289,12550824050),(294,7453326878971850571822),(295,3948040130968699535377),(297,59485062437019639940397353020015870024),(298,1058466322847064079),(299,1441288224160276528),(300,616564265231618840321659682931),(301,945857638520127602),(302,61479127524810860449049741262502297606),(309,75264229494205337833234615),(315,15906595021),(317,9150539939142346096754),(319,581898317464849825274986209434),(320,7342811701981790002521733363228768),(327,25841274978329),(330,136901480013993),(331,247724369865023502),(333,8302025743848803926161),(337,247606143921333798935885725702),(338,8265073678116346609697),(339,24696889392),(340,569514684466311547505743290383),(343,70729761325728686972256298),(354,1040434330542137494),(355,1053962723153625202),(361,7600576515210396229663),(362,12685099164),(363,2176968032515577339926),(365,6368961373795883984928796530057262),(369,4026990640),(372,175925551767584),(373,981897974974726225),(374,1058448727105191982),(375,8670956121173276180594),(376,554663030919604520462894489622),(377,4543799557756877097648252462030870),(378,136351992635535),(379,3984933617466851196945),(382,1008926173902356513),(384,14228750536),(385,136903627563189),(386,71946777681972486200700469567958466566),(390,8265069188811980013599),(392,1008906378532282391),(395,12027664488512367419398),(396,120960977641626),(397,481935193209544730),(398,1058472920723611762),(403,8486475169637500305608),(404,1117006519592149162),(406,304929226564942226107159912208006857883679),(408,1008909128519385149),(410,1040453024387555530),(412,986402131404865678),(413,517967839459205205),(414,1049465171444301974),(415,8265123208911993364512),(416,8523413693231168675886),(417,522480784801194034),(418,1053965468711075873),(419,1058472920589369458),(428,481935193746874447),(429,17614299410440977953203345825040949275),(436,1008908581716754528),(437,1020093423558577686669863174176),(440,25502195772),(441,96723253020555390086504480),(442,569520125517628268653828104214),(443,708172734943746073946409402399),(444,63229100089386),(445,1855536377958367264),(446,113813212414094),(447,65893320069440622446247966),(448,262473513392659557448776220682),(449,8264961050187745640480),(451,517972787932479526),(452,70730646931632093517963423),(453,12550840477),(454,12765845015779298992207),(460,313097000129782311087972194729887992643615),(461,1504246261309063182),(462,927843784329928762),(463,1504245711217672206),(465,1630361895557619791),(467,1040445326933696657),(473,70726403676006759702839328),(474,3925385819705525377156455075451391926396510235),(475,555359932556746787041540696226421193048095),(476,8264573738418621046834),(478,202316918300751),(483,114861309292490270379434082),(484,103372308143959300899389462),(485,53332488421393),(487,120410080870557),(488,247611886318976961277103169551),(489,1053944579802652841),(491,8634062633025789968498),(492,8265136754352538648718),(494,123698749366295),(495,52895744001403356337938458),(498,8523328116583991533599),(499,2028481147029839834080958077984790),(500,30239120105494),(502,8671010108833265868823),(503,517973337956999210),(504,120410819158130),(506,14295916658),(507,120410953375858),(509,14430134386),(510,14698569842),(516,202324166148144),(517,4206339588945514610720),(518,26391433527334),(519,6714970653592272502815),(520,1585320401054597152),(521,1445708812874612768),(523,1008919578443186230),(524,136903762043084),(525,1585320401323098144),(526,604182446987125824255425675357),(528,936862531476611143),(529,124258908258418),(530,55497297305167872291720338552861769751),(532,6778789967),(533,1540279456911474710),(534,23576673127328011293679626),(535,1540278906820018198),(536,119857237147681),(537,10469253151),(538,8523413693781260034214),(547,247611886318976961277103169558),(548,355810211233259546),(550,258938448018291339841239269359849318492178955393761286),(553,1121524415823536174),(554,788217356501598353),(555,71950834196086004564417656596814118945),(556,1558296054712647754),(558,7261870192064704909931283600498710),(559,2028481148842970291074770065948697),(561,65305790046642308780054723606140805196),(562,1585320401323098192),(563,1612415116274950179),(564,2213825479221526577166),(565,17594266599438),(566,1008923978101112890),(568,66196436693304502038814734),(569,8523413693780991590574),(572,986403780672307293),(575,240186664672791697777955700767),(576,9150404763523022577690),(579,1008854148978057239),(580,4243233072146943696927),(583,313097000129772387317486305315602326355999),(585,3959767075),(587,121510733349021),(589,986391685037818015),(591,1008923978100318286),(592,1008885487341592592),(593,103366643654770),(594,2066251526631850164238),(595,10994750418568285085706),(596,118209782366374),(597,1585320401054203921),(598,8486322008206566809616),(600,63778184716348),(601,12618009843415447429145),(602,289712729499878619953660043298),(603,8043708210992822616093),(604,827014676889565655717609332750),(605,5239393289721445048352),(606,4026990624),(607,128657893703713),(608,13356496664934795034666),(609,123155906789409),(610,15033679905),(611,960673812940915499691307376719),(612,9150548930937900752922),(613,247723820377620494),(614,9150620991290315456666),(615,30790016974870),(616,432),(617,420),(618,416),(619,120410684514446),(620,53332488683552),(621,1121523314097201198),(622,1053945128820097138),(623,788217356300238993),(624,11409670193),(625,19109721485375612037220243545558081558),(626,70730646877534465519370282),(627,428),(628,10551893424771143294983),(631,194620672491619),(632,194621209362531),(633,194621209395299),(634,129208120270962),(635,15705358563),(636,15436898419),(637,15705333875),(638,71032915316054894205812850),(643,990912324880449622),(644,995413729243398294),(645,986399382491603098),(646,1053968771340230770),(648,1753174),(649,571994192503022884788084400151),(650,8634004030696706236448),(660,4243233078741328805926),(665,1621353597059530792),(668,14508844018487257410486286),(669,1035951073959657561),(671,3689704624953277808671),(673,1558357078010716186),(677,247614305093061503704348508170),(678,11437373169657520209951),(679,708172733762614003680923615263),(685,927828391167139870),(689,579421832738645061460455710750),(690,123324010890775817366544477),(693,1058458625931321514),(694,15906472108),(695,8043618138999738548256),(700,1058472920723660914),(701,874015892652067958760598134798),(702,8357263911404589678882698687692832),(703,911156513674562002119505051682),(704,752164366870962246),(705,481935193277063238),(707,12765561280206480253002),(710,1012665178195782736859827011615),(712,8634116675671562698867),(713,70730425570698803507068954),(714,102815746965618),(715,134155586650226),(716,134154512908402),(717,313094008960965313897971608870522101956639),(721,1675403390463148084),(722,136905641074802),(723,136905640812658),(725,87421509443607),(726,129205167038621),(729,436899197472727065),(730,581897712522198554209873543283),(733,12415631392),(736,1035946125620854898),(738,792727002435403815),(740,265742616732360733),(742,247724370401951767),(744,424),(747,213857293385734),(748,1504255607157866510),(749,216056316641286),(750,218255339896838),(751,14315123789751604543522),(752,282280554242613596177798856738),(753,222653386407942),(754,224852409663494),(755,15089887040847405711394),(756,3449143),(758,3514655),(759,3547451),(760,9187518998432672465041),(763,6936868843000473018281953585455155),(765,3318043),(766,3350811),(767,12322888955435275247623),(768,3383583),(770,2620635682577669083426277507141292302430101518),(772,932341891634380959),(773,3547423),(774,788217906391629969),(775,1441278886632972320),(776,1843224),(778,3187043),(779,1040455772025569454),(780,421967084667289578646179748031015021772834),(781,8265123232001669980187),(782,3186987),(783,1121520563573293170),(785,3350827),(786,2213825487468602114080),(787,777520040665255825968759955489),(788,1364621477110136854),(789,32342566095827116572925966),(790,1040432130981879922),(791,3547439),(792,3186995),(793,103916399558813),(794,842272098311438490),(795,3383607),(796,1058472920454783090),(797,117659959279639),(798,981870487184031777),(799,1117012561536606283),(800,3547447),(802,3350841),(803,2031840),(804,238048294338592),(805,1666456670857748530),(806,11437499272096421175334),(807,995414828620832910),(808,3959816224),(809,846816880043695580120248672326),(814,3547457),(815,827043686533867342118183862342),(816,118209782210674),(818,1012721393541430119660534218762),(820,1824012830304206920),(821,1837523629186318408),(822,1612398074918617126),(823,179772432924678),(824,93695994163116321102151711),(825,7933054828629254611086),(826,10551929453568162258970),(827,8276094731444385803449840840212502),(829,53332219985949),(830,1747451636638908488),(831,123624987840968476691021847),(832,69520134538887693346340978),(833,3514703),(835,1657383493724545103),(836,100616455241842),(837,940868888227695156322321924168),(838,963883576465236046),(839,7181500496),(840,4317051569790144544820),(841,3514711),(843,479173070043695839749066965928359980433439),(845,199018786078794),(846,4021768550023289962530),(847,14942272545964605792262),(848,3514715),(850,53331615809565),(851,842274846687944858),(856,136354610241650),(857,27506272499040244306853919),(859,123159127916625),(862,175925887434799),(863,1441182120482701337),(864,32989308665882),(865,3481959),(866,123157785034785),(867,355810211233259542),(868,7600878300365559554063),(871,1062978720179241074),(872,4243016879569996300310),(873,3416427),(874,119852807692343),(875,3481963),(876,17594266632214),(877,114860719424482289627127837),(878,2140029502325308604422),(880,123159932780577),(881,1824012831176761416),(882,202317320953873),(883,3023201),(885,3416435),(886,3449203),(887,50180385232885341968731617219062284294),(888,1837523630058872904),(889,1823983689890258959),(890,15033565217),(891,2028377149487147582856308617043978),(893,481935743771099215),(894,1058466322848104590),(896,123155772080189),(898,134155116961906),(900,55497419007054343473973257905663180870),(901,120410819068061),(902,53332220182560),(903,2332724718724998253256490438705158),(904,981886983952531546),(905,1121523315238363340),(906,71032952232041246404968562),(907,1053945129088696474),(908,4243215057748501389391),(909,1053962723153895598),(911,3579064710501329395744),(913,127008023109787),(918,3959832618),(925,3959676945),(930,14942272559708702466054),(933,1072086299343593208860675162126),(935,1017933926604423282),(939,1121523315909517519),(942,2028436572725059266782029164961798),(945,129207784415402),(946,6751778579393078878234),(951,113812741693455),(952,8265123215508593377328),(954,30226429398166602210934808),(955,15052993577442018517068),(958,13355960682153648021583),(961,23575750736071234615853062),(964,30226724537062931430776866),(973,7018293144695921463842028973703194),(975,1121523315976560841),(979,30226724577590380878692386),(982,3925067284006893389602117517322305109313536006),(985,842273747042017394),(987,1040433780786167840),(988,136349106012192),(989,11806627861680298917918),(990,1058470170803527726),(991,9187537021625127215218),(992,53332219920413),(993,106393737087166692446355488),(995,2150183024433192946639856491315210),(996,103366643630194),(997,972895731106570441),(998,100948589850123809736286222),(999,1058470169796796570),(1001,114905475416096),(1003,166029410222094),(1007,391843406298734606),(1010,67707446668632111660138526),(1012,7896026205543435853850),(1014,1053960524197716082),(1021,30226244885683268952866822),(1023,7342497225312352008643822783381510),(1024,1053944578527313966),(1027,55497297305169081291358455224223416343),(1028,66192267688615845080326166),(1030,5030490702218178994472247483424794),(1031,1414163272303001611),(1032,18136064266755552825303066),(1037,794823699591872109683300106262),(1040,124259109585010),(1042,963856088674467872),(1043,7181451306),(1044,1666451723256750181),(1045,53330340937759),(1046,30225064149929771279663110),(1048,788217355561451536),(1049,1008908581716049953),(1052,71032915266509249380204658),(1055,120410080764018),(1058,166029410197518),(1061,100948884998028436179181582),(1064,1035926881885814886),(1066,58829979639850),(1067,1121520564580032626),(1068,156547503022194906266844687028741944328198),(1070,31738066301526758991953954),(1072,134704403030131),(1074,124259512311922),(1076,1040432131384664214),(1077,128652524994609),(1078,95667175751712),(1079,1504255607157899334),(1080,166029410254883),(1081,113813011112078),(1082,30512035821975053840924863109280808301809214152731),(1085,134705007009907),(1086,4026925088),(1088,3689560502618242146318),(1089,8264938578374802260001),(1090,932357836364963985),(1091,136903292002418),(1092,4685689757391776498417037220249631),(1093,136903627759817),(1094,7600896259788017762335),(1095,34760528474056617219178528),(1096,134153036587122),(1097,3383599),(1098,1585320401054597151),(1099,8486484160886587252763),(1100,1396207697397170198),(1101,1040449725651321031),(1102,7785513052),(1103,247617327739620395210714185762),(1104,481917599413043247),(1105,7181303856),(1106,69823399137573463825432678),(1107,29319698112917294823981078),(1108,10551974489564368805902),(1109,3579078221850168655904),(1110,3959808032),(1111,1035951069262037025),(1112,6862891420187701469210),(1113,126037084249175721389563930),(1114,1053965465221275735),(1115,1058466873409683663),(1116,71032952232058840738758770),(1117,990912328974811250),(1118,53332488618016),(1119,517972787932512298),(1120,1441288232414609440),(1121,14765744330),(1122,954876934013198478),(1123,1035945575932575886),(1124,1058448728514674830),(1125,11142297321521979711530),(1126,846779546565165170),(1127,175925618925600),(1128,136349911326779),(1129,842274297670320242),(1130,16643465271),(1131,16644489273),(1132,981834202628743191),(1133,10604478497),(1134,1035927981598785678),(1135,8486434619096563007647),(1136,101167352135703),(1137,15099961399),(1139,463901001410535438),(1140,409860003831472142),(1141,8523287577596651708530),(1142,123157516910649),(1143,103915862761628),(1144,2332724719933924072871119613411334),(1145,113809185431598),(1146,1013423728900579470),(1147,1013406134097330321),(1148,968374535870169230),(1149,175925820325936),(1150,134154512687218),(1151,15100788769),(1152,986407080079573106),(1153,34458370806129254562406434),(1154,16711401505),(1155,1044962122311065775),(1156,255041945181199821217651351566),(1157,1294369),(1158,932341340871843994),(1159,61146658278979595699676401493088682016),(1160,3514721),(1161,2892097),(1162,12215115830),(1163,3481935),(1164,1396146123604959254),(1165,113810192195630),(1166,65289926773522866186215450),(1167,436899196801646618),(1169,409845160357371918),(1170,3416379),(1171,8670793972343089799310),(1172,86322065391674),(1173,32989308600346),(1174,517972787932028935),(1175,86442144147048117584379915),(1176,38219726894767858523100628846864089120),(1178,8043496567099238236206),(1179,3481903),(1180,1504255607157899278),(1181,1017916332539568242),(1182,69521499733005453788569671),(1183,32039412254177977467748358),(1184,121502545149984),(1185,4026916896),(1186,517946946456313882),(1188,166029410254886),(1189,7785504860),(1190,10588822941716789379103),(1191,3449175),(1192,842268248410013742),(1193,4665493985154719288114523450630166),(1194,32439284269081),(1195,1040432131183337622),(1196,3416445),(1197,106393552768328250715398176),(1198,8080583733670604152890),(1199,824191169549557786),(1200,1058472918575366190),(1201,53332220174368),(1203,120411020517559),(1204,1062978718233223343),(1205,932341340804694166),(1206,18136064257745605194104854),(1207,8486430071511235362848),(1208,4243228573493239406624),(1210,986391134678106271),(1211,120408805474463),(1212,13208337187768711716937),(1213,3383631),(1214,517964540790104090),(1215,1040449725315407986),(1216,3416411),(1217,1058472920119394418),(1218,3221594144),(1219,108203104070562660382826534),(1220,470998320466051795553780915749505871372314),(1221,120960977658043),(1222,10551893420373096783894),(1223,96768432914478),(1224,1040432130981970062),(1225,175933739204640),(1226,7932536850888888934426),(1227,128653330300989),(1228,127008090218582),(1229,96768164479022),(1230,10551893412126692392977),(1231,8523382168583667310797),(1232,4206339588945447501856),(1233,8633787858466026315806),(1234,199018785882154),(1235,8634112177563386011744),(1236,1053962173465280654),(1237,8265123215508995563547),(1238,1657384043010449455),(1239,23878056036510077672480790),(1240,8670987641972487217325),(1241,102816686727327),(1242,3481969),(1243,123159933321309),(1244,129206173802669),(1246,3383659),(1247,120410080493651),(1248,8634085095491206864928),(1249,12987489665942444179488),(1250,67707889390457442546221086),(1251,1053962723422486682),(1252,103366643867802),(1253,117661570277575),(1254,8265069188805604884512),(1255,8486484158686758821927),(1257,355817357991657489),(1258,202317388120111),(1259,8633913996089970049056),(1260,102816753819802),(1261,1035951066443358295),(1262,127005942538286),(1263,1044962121573064870),(1264,124259512279154),(1265,282282973902249921840582918178),(1267,4206335084794386399238),(1269,123707272192023),(1270,213862662881379),(1274,1058448728716075162),(1276,1441278886632980512),(1277,6973639401789924311054),(1278,571992983282041853086264336499),(1279,129207784661199),(1280,123707340349597),(1281,13208332681418425950255),(1282,1040455773099507878),(1284,15167873138),(1285,1058473471284396146),(1286,846779544954421390),(1287,842273747041992818),(1288,123616613109214510414315552),(1290,8375664084311025746090),(1291,1121511768352768114),(1293,1058466322848489614),(1294,120410953302203),(1295,116009215451293),(1296,2029367053930090143766),(1297,118209849516213),(1300,12986944727088460570656),(1301,1058470170803519662),(1303,103915594293390),(1304,96218677321870),(1307,13355960682153647882282),(1309,711647909988532254),(1312,1040427732532715665),(1314,1121499123700424818),(1315,12214255649),(1316,1058466323049865370),(1317,7416487435123968778406),(1318,208914390679612),(1319,27808651527870649867649038),(1320,1035946125889749142),(1323,202317320814640),(1324,3449191),(1327,15101018170),(1328,846779546565034098),(1329,130872972157180921396854798),(1332,1040455773166624934),(1333,120410617782426),(1334,120407194779790),(1336,1013406134097363089),(1337,287),(1338,16644513965),(1339,17044175241230),(1340,7248511035),(1343,1504280895992488006),(1345,7505070978810781986970028349177906),(1346,1035928531287408799),(1347,1121520566325100658),(1350,8670987648019868516524),(1353,124259243876466),(1355,53332421574688),(1357,129208119681138),(1358,123313975794438577060413468),(1359,1058448728514576498),(1360,1058466322915647686),(1361,1630431714076123171),(1362,6715263390866586460175),(1365,124257364795506),(1366,1040432130981847154),(1367,981884780364947479),(1368,11878760480),(1370,3579064710502268796942),(1371,53332421525578),(1372,486432744248049696),(1373,175925014822941),(1374,175925618802717),(1375,986391685037965471),(1376,100616455315570),(1377,134702725243050),(1378,129207382008015),(1380,1040449725517127830),(1381,1040455770481967273),(1382,32342123373969347006685210),(1383,1053962723153895575),(1384,3959881760),(1385,102266795655222),(1386,12765664862997775466522),(1387,100615985512590),(1389,986376289995956366),(1390,1058472916629209118),(1391,1657384043413250121),(1392,544759813907237043329574289551),(1393,986375740105826446),(1394,175925820325920),(1399,1842027227269890082),(1400,14161477815),(1402,8523368653384993456151),(1403,936862535234707471),(1406,12617998506),(1408,3758489632),(1411,14497276083),(1412,12765664863547799822362),(1413,103367400792108542871592982),(1414,96722330548270654896406560),(1415,87421510402081),(1417,371),(1418,986391685037899935),(1419,119857237205085),(1421,1013430323218956363),(1428,118209849516210),(1429,6979977264),(1435,8670960626971792859293),(1438,343),(1439,1585320401255530513),(1444,7785504828),(1445,111829918476946136319320103),(1446,7181402172),(1447,202317387915281),(1448,3758481440),(1449,16644276257),(1450,199018785882147),(1451,644071375254192175),(1452,129207784538314),(1453,1008908581581832225),(1454,1585320401323024416),(1456,15033180193),(1457,932332544577454225),(1460,1585320400987529296),(1465,12214599734),(1468,1585320401255989280),(1470,1711543786435682336),(1474,208914994782300),(1475,58830449360938),(1476,1035951070067343393),(1477,1121523315976626377),(1478,8634112154473641828406),(1482,1585320401322639377),(1483,1585320401054588960),(1485,129207784661194),(1487,8560329705974532849870),(1488,486447589735653418),(1490,120960977617053),(1493,927841585306673206),(1494,53332421509152),(1495,175925820260384),(1498,136355885252797),(1502,1842027226665984034),(1503,101167351980187),(1507,10551929453568162258958),(1510,12986944724889504055321),(1513,53331682918429),(1515,3959685137),(1517,15100985398),(1522,247605539200129040543652315146),(1523,14019962389717362024477),(1526,102816619479190),(1527,118210050842790),(1528,8670987648019868377263),(1530,129758144053347),(1531,1062978719843696715),(1534,127008090284239),(1535,1008921775722152029),(1537,1053962723153674399),(1539,103366643630231),(1541,52174511276858908223245567086349860904),(1542,114363101986891),(1543,7870322672225898957079418149060642),(1550,8080642292014457733263),(1552,1058459725644292241),(1553,102816485294234),(1556,1058449279075868826),(1558,12214255646),(1560,124807925784691),(1562,1013397337870123150),(1565,3221479453),(1566,128653464543262),(1568,1040428282691272873),(1569,10551947455322220896270),(1571,86865244250142),(1572,100066161795102),(1575,100949106403997718168084494),(1577,1008926173902381086),(1578,981883686357368922),(1582,837769590141607959),(1587,96768767614991),(1588,136349911097375),(1589,3948040131520535953440),(1590,100616052662429),(1592,70730646931632093518160014),(1594,8634085152673193787434),(1596,8707921672960638042284),(1597,67707889390457443955507230),(1598,101167352160422),(1601,932346290217803935),(1605,16644292641),(1609,247606446115881703097323814922),(1611,990912328102273181),(1612,3209981194295912431641),(1615,129207784317098),(1618,120410617364555),(1619,1040432681274720431),(1620,11141234737),(1621,8486430102296889712670),(1622,8523364137141049614495),(1623,11437499272096421175318),(1624,208914390679581),(1625,1053941280395296874),(1626,927840490828922958),(1627,8486430115490425069607),(1630,8485749997727039873047),(1632,12683968544),(1633,963872585442344983),(1635,65889777844154731103076358),(1636,1117019163639275559),(1637,11437373169657520111647),(1640,175925887361056),(1641,58830382293040),(1644,15089887043596923052066),(1645,8265069173412978876431),(1646,128657893728352),(1650,747805852612901954708832616486),(1653,1013413282802032797),(1654,846779545021571226),(1655,1035951070201561121),(1656,129207784399023),(1661,9150625516330419536014),(1662,3800385095994014294027),(1663,111229809408600771780157470),(1664,86871082672158),(1668,8265123216607433457694),(1673,6369414462570566893675908771987500),(1675,111829881547431942942285874),(1677,66194370657973198062354454),(1678,202317320814639),(1681,4026794001),(1682,113260167282749),(1683,108202661326189092844003375),(1684,117269494108169190139822114),(1688,963883576465236049),(1689,842269349196734606),(1696,981863890114289680),(1697,3579082724899838877728),(1699,12618009843414642122777),(1701,8043744286519219970071),(1702,113260301500449),(1703,927794854787211312),(1705,10552181678238582693913),(1706,202317387923503),(1708,12483526717),(1710,128656685768782),(1711,111829881506892948957519927),(1712,1053962166686457949),(1714,936862535504150543),(1715,981897974974750798),(1716,118210050850999),(1717,108203104088588605979025455),(1722,927827291655610446),(1724,14020579451587936239676),(1725,8670987648569691291822),(1731,644071375254183978),(1732,1035883995227152407),(1735,1053965472469172313),(1736,963872581348958266),(1738,8486322015906839584791),(1740,95667175784480),(1741,116010759012502),(1743,1058448729051619482),(1745,2031713),(1746,8671005662968670707854),(1747,9150553435097082044446),(1748,203417369329699),(1751,52174349017582079009859655311515041832),(1752,856725236946700783730016108570),(1753,109412029908202684592807978),(1754,15100788766),(1756,1013397337870090382),(1757,10603470878),(1758,12322906976431257542670),(1761,50031738830877),(1762,136354475409441),(1763,8486488680436113793183),(1764,1630361895557537869),(1765,1612345298024603689),(1768,15033663521),(1769,8634112156672665083962),(1771,14905446625006609326090),(1772,47834259308566),(1774,127008761389254),(1776,104576326557677776622018591),(1778,109416420787301503696896074),(1781,8670987641972487307438),(1782,1008908577555210272),(1784,129207314800791),(1785,103366643785774),(1788,53332488445984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5603280150fd5 0x1c9c21f80110001 0x26c00a89cd111a 0x46001808b0066) (w 0x5629e842912e1 0x195429f83730765 0xce21483bb01de 0x5040a288270f61)) (q (w 0x19421f803280cb 0xc008801512c6 0xb4c3f540118116 0x1092001c0030022) (w 0x105c5d583e701ee 0x1f543ee87d10f42 0x139c34180ef0d52 0x1e8c35280a68023))) (q (q (w 0x4fc23f40158126 0x134c2f480150ce2 0x348c00587828067 0x1e9433888ad0586) (w 0x19d400b80330fd6 0x17b42f48011178e 0xc28884e709a6 0xe186809b08b6)) (q (w 0xcac36080a304fd 0x1f8c148844b0452 0x85c321869902fa 0x61c1b9876708fa) (w 0x194407b848d08c6 0x2eac16186a51bf2 0x1e84090841715a6 0x116c3ea87dd0fa2)))) (q (q (q (w 0x3bc36f86a90caa 0x29e20f84e70d06 0x157c0448adf0ee9 0x11bc05185530db2) (w 0x3bc36f832704fe 0x1dd2114c43f083e 0x1fe213fc40508be 0xcac297868f0452)) (q (w 0x1da423e840504fe 0x1a9407b82e916ba 0x1e8c3fb89cd073a 0x3bc35486550fe6) (w 0x8a627c80a7083e 0x3bc32a837312e1 0x10a4169c963087e 0x8a605382290776))) (q (q (w 0x243a189ca110ac9 0x25c46fc865105d2 0x207440c87eb0f4a 0x1b7c32a80a70452) (w 0x348c3c140a781de 0x32dc00b82c30453 0x2f1c33a87a50016 0xe64008848f0ce2)) (q (w 0x17b42f480a70a22 0x22c00184e709a6 0x29aa001c30d0136 0x23f42d2806b00ea) (w 0x229a035c3f71202 0x1d2453580890146 0xe74035843f0832 0x1d72035c0db07ee))))) (q (q (q (q (w 0x13a42388065077a 0x3bc27386df0bda 0x1ac28a84f507ee 0x26c06d81ed09ea) (w 0x1ae0458003061a 0x124a008c0110a21 0x541de875d0282 0x1b7c049846b007e)) (q (w 0x336433b401581de 0x1e9416b86511bf2 0x1a4c00a88190fd6 0x24c07784e70d52) (w 0x116c03585110022 0x12008c30d0136 0x1e8406d851103b2 0x1622d87e10faa))) (q (q (w 0x560c1813f02d5 0x1ae2088b7905d5 0x10e421d83eb1135 0x32bc00a827482d7) (w 0xec438640158456 0x11ac3b7870c83b3 0x114445242d787ca 0x108a193c50f17fa)) (q (w 0x612195c07900ee 0xd761b28497074e 0x29341ccc3db08f1 0xa7c14e83490b1e) (w 0x1f845c683790d36 0xf04345429d8146 0xf964ca883a87ab 0x1bc45ae8b95008d)))) (q (q (q (w 0x11e2ee85e50bea 0x18120a2c14513cd 0x141a1f3c3db08fa 0xed423e87ef0b36) (w 0x1fcc3f5896316ba 0x17b407786a90f46 0xed605184e70d06 0x24c047866f062d)) (q (w 0x9cc1238230862f 0x5c0b1803d04ea 0x91e2f18dd68463 0xe4079801f1271) (w 0x3c411880f4803f 0x201cc60b0c82 0xf7436c423198ce 0xff427c8a2a87d7))) (q (q (w 0xd9452486fd009a 0x1142ed85f2809b 0xfde21f8940808b 0xec4562847d1179) (w 0xf8c55b44119542 0x10a659f84ac884b 0x112e3f78b3f0e4d 0x11463c78b3f0e41)) (q (w 0x267c1af83851175 0xc3c1de8708870b 0x110c22083bb16ba 0x118e2ad8c7a88bf) (w 0x11be4ad845f0a21 0x51404a845d1bb1 0x14f41878d2719fa 0x134c52c84d10c82)))))) (q (q (q (q (q (w 0x11c65d687d8828b 0xd9402783d91185 0x11e6445832687b3 0x163c1ed8ca5170d) (w 0x210223fc4d30dda 0x2fda247c7fd0db6 0x2343a444938abe 0x5be0b78000895b)) (q (w 0x20dcc1b90001 0x7ac02841bd837a 0x80e101800080a3 0x20dfc1eb037d) (w 0x5d400042098412 0x126024800082eb 0x20ffc1ff0001 0x5c4000404f809e))) (q (q (w 0x87e10f800082e3 0x210ec21d0001 0x26c400041fd83fa 0x145651780008a0f) (w 0x229fc8850001 0x7ac34045539462 0x166e4b480008aeb 0x22dccc210001)) (q (w 0x7ac51545cb91ba 0x17760f586168bb7 0x2239c1eb08e5 0x2fc400045eb9882) (w 0x17d646480008be7 0x21e9c3d30001 0x320c000460592d6 0x185e4c880008c27)))) (q (q (q (w 0x2321c8f70001 0x241c00043898712 0x199e65680008cc7 0x2337ca150001) (w 0x7ac63c419d833a 0x1a663df80008d03 0x2a12365cd330001 0x7ac6bd46db83d6)) (q (w 0x1bfe6cf80008dd3 0x211cc2390001 0x7ac38b41918322 0x13760f584dc8e0f) (w 0x2306c60d0001 0x27d400047099852 0x1ca63e780008e2f 0x2304c6090001))) (q (q (w 0x2434000473593fa 0x1dae4ab80008ebb 0x238dc1eb0e35 0x7ac6cc476f994e) (w 0x1dfe56580008eeb 0x23cac1eb10d9 0x2a7c00047bf91be 0x1f3e55680008f8b)) (q (w 0x37aa3faccf10001 0x29c4000480383d6 0xb161628000900b 0x20e8c1d10001) (w 0xbd400044cd899a 0xca6194800085eb 0x226fc4df0001 0xf7c00045138a26))))) (q (q (q (q (w 0x202e67d800087bf 0x2413ca410001 0x21400040df81be 0x8861108000810b) (w 0x241cc1eb1071 0x1040004117822e 0x16d62da80008083 0x2316c62d0001)) (q (w 0x654000445588aa 0x5ee0bd8000832b 0x2436c8830001 0x7ac38a486990d2) (w 0x1c56418800083d7 0x21ecc3d90001 0xa540004831924e 0x1ee03d8000852b))) (q (q (w 0x1442000c8890001 0x351c3a44877823e 0x1fdc3f887eb061e 0x1ba432588b690f3) (w 0xd941d384968c97 0x12cc3a4464b8c96 0x21fe3f887ef07c6 0x220e2758d5f09e9)) (q (w 0x176c2ee89cb06cd 0x221658485108bbb 0x222621f84451331 0x25b212ec25d0541) (w 0x22c3ce488b82b6 0x226e105899a911b 0x19043268b0102b6 0x12439e48a589a2)))) (q (q (q (w 0x229658088a50436 0x1822160c2c10095 0x132453c1a10416 0x13cc501404d817e) (w 0xa7c6c38100916f 0x25410782a30146 0x9cc171826f010e 0x82214fc4d10c82)) (q (w 0x1d440242a382b6 0x95c10d873d0c86 0x13ca12bc0ef0caa 0x3413a8a030456) (w 0x303c30a85d7012a 0x1af40fc81a910ee 0x33241098949115a 0x190452c82c304ae))) (q (q (w 0x134426986550c5e 0x175429e826501de 0x1ed4045879d0ffa 0x1eb212bc86310b6) (w 0x110c1f18dd9001a 0xac37e82f30fde 0x2f1c04980a3002e 0x1fcc3c387f10cea)) (q (w 0x182c07786a90f46 0xb8e288838f09a2 0x266c0ad84ad04e5 0x13443208b010416) (w 0x232c00c87c685e7 0x12b63d187f711ce 0x13fe28284ff0b15 0x240a081c9048d))))))) (q (q (q (q (q (q (w 0x232c32682730032 0x84c35e816311ce 0x3940978044848f 0x205c3d283150032) (w 0x280c47388cb0292 0x2964268862f1a4e 0x1c9a18ac87709a6 0x2c04179821b0092)) (q (w 0xba414384ac85e7 0x1fcc5a882131286 0x134431780ef0caa 0x19cc1ff8788895b) (w 0x30c2dc88f30ade 0x4643b482c90e4e 0x1e8c55e882b1602 0x79c07786550fe6))) (q (q (w 0x1fc43c3800305c6 0x86c098872685c7 0xbcc58087690a22 0xffe0778655157a) (w 0xb8e171850583ce 0x1bb42b7c4ff111d 0x8ac29e867389a6 0xf3a171c2e30f5b)) (q (w 0x22b425643cf86ca 0xb8e171853d095b 0x2adc53c81a10925 0x2c43c88c530e5a) (w 0x21dc17e83e30312 0x11f407040b18456 0x1d8c2af81e914f2 0x25140d080a30aaa)))) (q (q (q (w 0x20cc11582c30e5a 0xf7a070c2e309f2 0x13c3ae81898146 0x183437a41e98216) (w 0xb0c4a280a307bf 0xb8c08580e10d8a 0x1d7636282e28aab 0xa2414381611059)) (q (w 0x28c2d584cf04ea 0x251440781410346 0x8ac27f82c30e5a 0x17bc37680e10eba) (w 0x155426884d30c82 0x38612b85d305c6 0x175a171c22b0ce5 0x303c13a8095101e))) (q (q (w 0x28c4ae81ce8aab 0x30c1778d590ed2 0x30e1b287f30f46 0x38406183770a21) (w 0x161a061c4e70bda 0xeac345869d0692 0xec41e183c116fa 0x23cc5d68a970906)) (q (w 0x384061844b0fde 0x244435087f30f46 0x1954174870309ce 0x256c28840c381de) (w 0x1fac1da81230cea 0x139c2f689110186 0x30e07087f10f0e 0x73e408825508d5))))) (q (q (q (q (w 0x1e5c3c8866d0821 0x36bc1338269039e 0x2b941b88187050e 0x27fc27582c30ca2) (w 0x3bc38186550a7a 0x134c52c84d10bde 0x9560068518839f 0x348c48187830ae2)) (q (w 0x11ac4088017112e 0xdc432884d314b2 0x2b9414387030586 0x1e421bbc0ef0caa) (w 0x9a41bb83b5938a 0xa1c6d7814304ce 0x19445728371030e 0x14f41c781cf0586))) (q (q (w 0x1c0c32a80c301c2 0x73e26885ef01de 0x20721bbc46f12c5 0x111c3c1857104aa) (w 0x134c52c873b1206 0xa1c38183710ca2 0x2b9440880ad08d6 0x50c16180ef0caa)) (q (w 0xa1c6d7826904ce 0x19440c384d10bde 0x1c0c1b8865515ca 0x144212ac2c301de) (w 0x2ef46fc895b0cee 0x9a412a87910f16 0x61c1438daf0286 0xb0c3288ae506e2)))) (q (q (q (w 0x1c0c35486550a7a 0x1a4c26885ef01de 0x118c3c8425589ce 0x9542c3c09b04d3) (w 0x30e06180e1039e 0x292423b802b07cd 0x19da0e7c3650dfa 0x317401c4255977a)) (q (w 0x38413287f70f0e 0x30c45680c309a2 0x1bf2061c2570ba6 0x1faa1f3c04f0192) (w 0x14f43f887f706ee 0x1a0c07786df0d52 0x1d621bbc45b09ce 0x15c435d84f30a2e))) (q (q (w 0x296429e8903177a 0x1c0c161837109a6 0x28c0e1447781de 0x50c13384768cdb) (w 0xdc414482871b5e 0xb0c4aa865115ca 0x38429e83e706ee 0x3bc38186550186)) (q (w 0x30a1bbc4d10bde 0x154446343e78a0a 0x28c30280990656 0x82c30481a11256) (w 0x13c1f382c30ca2 0x1fc2061c0c301c2 0x2eb441d41238246 0x1aec2798517108e)))))) (q (q (q (q (q (w 0x240c5de85730ae2 0xdc432884d314b2 0x99c07787030586 0xa241438daf0286) (w 0xb0c3288ae506e2 0x17bc1bb80c30246 0x3bc26886550e06 0x14f425680e10a7a)) (q (w 0x1314061c2570ba6 0x37440248ada8657 0x32a21bbc10b0dea 0x12447d827302b6) (w 0x59424386f50516 0x30c43b832b0d8a 0x134432080ef0caa 0x2a841e683ce82cb))) (q (q (w 0x1ba4275851b060e 0x2d6c09781630e4e 0x296406187f10fee 0xeba1e6c16509a6) (w 0xa7c18382e116ae 0x21dc08581631406 0x2e221f3c4d314b2 0xdc41f388af009a)) (q (w 0xd9427583cd0586 0x3bc38180c30dd2 0x21e2026c32b02ca 0x21dc02684e70d26) (w 0x27b418a43cd8186 0xa7c3d282e1181e 0x42c29e8163028a 0xdc419584d10c5e)))) (q (q (q (w 0x59402683cd0586 0x1c0c07080c310ee 0x115c35e431581de 0xc543d7881d07cf) (w 0x1341e682c306e2 0x3bc38186550186 0x1360b284d10bde 0x22da18ac6c50185)) (q (w 0x303c0228615001a 0x232c47381410352 0x42c0b1829f05c2 0x2964268862f10ee) (w 0x175a022c0e509a6 0x7e4607802f0352 0x11410986bd1292 0x2d843d5884700ce))) (q (q (w 0xe3c18a82c306e2 0x30c07082650a7a 0x18bc07787030caa 0xbe195816509a2) (w 0x21dc29e81450089 0xa1c2218690808b 0x12c45b484650ace 0xeec4d686bd0906)) (q (w 0x4bc022883b103a 0x1b7c354865510ee 0x3bc38182c306e2 0x211c0a28816808b) (w 0x1340178315008a 0x21dc07081650656 0xbe12b85d30186 0x11633a80a3039d))))) (q (q (q (q (w 0x1361458089022d 0x17e2061c22b0add 0x203c04a80b7000e 0x13442f784cf0d82) (w 0xbc055879c800f 0x99446b88a481c3 0x11d20a2c7fd01c2 0x4cc24e80bf143e)) (q (w 0x60409f86188267 0x2c0432682bf057a 0x13fc2688641097a 0x59611584d30dda) (w 0x18320c0c35d1589 0x42c6e280490312 0x6260a280e10d8a 0x1d120d4c0bb0b55))) (q (q (w 0x1b4413a8dd90026 0x357c27786b90352 0x4cc3da884107c6 0x190443b850f0a7a) (w 0x8ac26986ed09a2 0x3840a2802f16a6 0x22b4070c7fd0312 0x7cc3a541338ffa)) (q (w 0x28c360813b05be 0x193427f813f161e 0x133c32086ed010e 0x51611584d109a6) (w 0x19042f7819711f5 0x178a0c4c2c30cba 0x16ac0a5827502c2 0xa8440780a30346)))) (q (q (q (w 0xa1c32085ef0d82 0x51426882dd0512 0x1ff43da885b0456 0xbc055879d0266) (w 0x2fc28540ab81c2 0x2540b0827481c3 0x65e0d1882c8267 0x920d1c18909a1)) (q (w 0x2ac27a85d50d62 0x2d7458640ab805e 0x3bc14286550d52 0x5e420e82d504c6) (w 0x1dc03780990e16 0x1064180816b0b52 0x5e64ff811f1716 0x1e1c3f880330fd5))) (q (q (w 0x1bb429e80c30067 0x2ef43bb40c389a6 0x1fac1ce81d301ee 0x1e8c3f987f1139a) (w 0xb8c0d4c0ef0d52 0x9144ff850f0a7a 0x1444017819102b2 0xddc26241cf8156)) (q (w 0x6440ac8179039e 0xbc055856d0d02 0xd8c5cd417984ca 0x28c4df417982f2) (w 0x1bb4115813b0b1e 0xc3c341cf89a6 0x147421b42578fe2 0xa142ce83db0b7e)))))))) (q (q (q (q (q (q (q (w 0x8ac657858b0b1e 0x1bb4268864109d6 0x36412b426389a6 0x1c4c08f817904c6) (w 0x2ac20c816b010e 0x84c0e9416b805e 0x98e3d187eb073a 0x1fc43c388330089)) (q (w 0x32426f83d8808b 0x6840e78df1008a 0x134430583650ab2 0xce4198032853f) (w 0x13ac0d08551039d 0xac1518274839f 0xa8e4378939084e 0x3a400a8013073d))) (q (q (w 0x19c40498945101e 0xd2415187910586 0x30c0a481cf0ab2 0x143c019822b0b1e) (w 0x17bc320845b005e 0x1bb4273868309a2 0x4e275829f09a6 0x143c0d4828705e5)) (q (w 0x4c1bb82e3005e 0x4e275853d053e 0x30e1b281bf0ab1 0x35543c085670e1d) (w 0xeec021803b0612 0x62201dc93910de 0x52401d87ab08ae 0x13fc2ac8349115a)))) (q (q (q (w 0x8ac0e781330b1e 0x1b7c275845b0066 0x13442f7864101de 0x134c37684e70d06) (w 0xa1c144825c8067 0x13442f7814505ba 0x22b411584d30dda 0xcc236822b0266)) (q (w 0x134432080130186 0x4e288817909d6 0x130a019c0c90c09 0x5ac009403b8302) (w 0x20cc12b40c38ada 0x230c19a801281d3 0x51601780c306c6 0x95c35280e10ed1))) (q (q (w 0x47c0e787f10fd6 0x5e42ac81450026 0x9dc061836305f2 0x10943f740138186) (w 0x246c05840c38fe2 0x7a417e40e18216 0xbc3d680e11106 0x1a4c43f84d30dda)) (q (w 0x1c4c288801309ce 0x48a070c0ab005e 0x38400981458f5a 0x2c444182fc82d7) (w 0x7fc50240b190ee 0x68409d80a3020a 0x1b8209dc3670aae 0x1bb4058813b1106))))) (q (q (q (q (w 0x15b4009802f09a6 0x1b1443b811f0216 0xf2a070c0e102d6 0x1fbc393848303ce) (w 0xdfc3c8413b8fe2 0x16e43d6813a82d7 0x16e437a801301c2 0x1bb4058417981c2)) (q (w 0x60601780b189a6 0x78422a80a30d81 0x6a641a863d0586 0x6a444182050e59) (w 0x8ac43b84d30dda 0x5143628181037f 0x4c01780e102f2 0x5e60f38b5081c3))) (q (q (w 0x2c441941cf915a 0xc1c6ec40b1805e 0xd2408083af010e 0x6b44be80c30146) (w 0x1fbc097848307c6 0x21dc085838f0fe2 0x5040cb410181ca 0xa1c14482a1101e)) (q (w 0x4cc27f81a305ba 0x134c32085ef0dda 0x65e115887709a2 0x4060e780b10202) (w 0x48e08088ad0245 0x1b34672815d0a65 0x110c3bb86690c46 0x1194595834b0ad2)))) (q (q (q (w 0x84c24189ad16d2 0x1fbc3f5839d0186 0x21dc41481970fe2 0x18bc3768123023e) (w 0x134426986a90dbe 0x14f4070810101de 0x4e009802f0a1e 0x11f453c8a730089)) (q (w 0x1c4c30488c30a22 0x15642b581e30abe 0x6e4055802f06ca 0xcb43c340458026) (w 0x8742dc86090e26 0x143c13287ef0276 0x6e41c780ab005e 0x1163d680450026))) (q (q (w 0x15fc67285c31695 0x1b7c31786ed0c3a 0x3bc26884d30bbe 0x84c4a182870512) (w 0x14f43d187f316a2 0x13ac456802f0a1e 0x71402281010dd2 0x115439340458026)) (q (w 0x1da4109821b017e 0xe74352825703a6 0x3863d187f10fd6 0x19e4335832f0cbd) (w 0x38445687ac82bb 0x38601780450a1e 0x11407081230289 0xf3c0d68a1a808b)))))) (q (q (q (q (q (w 0x1fc45ad812f023a 0xddc01d40e1871e 0x130c589864a8077 0x3245874123830a) (w 0x38411581231be2 0xee01780450076 0xe02064c55f0afd 0x1c00e82870512)) (q (w 0x1e4c161872d0d82 0x21dc29e83770f02 0x1e08e812708b6 0x13fc15081411059) (w 0xa1c1448133101e 0x19042f786ed05ba 0x1c26884d30346 0x34a2003c22b10ee))) (q (q (w 0x1874338854d0306 0x14f41bb81b30f22 0x210c3d5822b10ee 0x195432085ef07ce) (w 0x3bc26886c1003a 0x210c40b82c30e5a 0x1b1411580070f56 0xec0228013038a)) (q (w 0x186c4458200800f 0x21b43c888f30126 0x1b140dc8877030a 0x8ac5b082c31236) (w 0x11408580130d8a 0xee0038101000e 0x173c22c88830925 0x1bb4161848307c6)))) (q (q (q (w 0x134c0d487030d42 0x8ac43b80ef09ce 0xd9c441855c81c3 0x20d426981bf0dda) (w 0x6e4362818101c2 0x11443b8013005e 0x2d2009c03b000e 0xd4c58487770bfa)) (q (w 0x49c24184650696 0x1fbc3f5839d0186 0x1bb40cb88290fe2 0x134c07286a90d42) (w 0x4c05880ef09ce 0x1c0228877023e 0x1e05585d30076 0xc04009c3f5150d))) (q (q (w 0x1e7c4ff813b0b72 0xbc00384f50156 0xf04577866a8077 0x250c22084430512) (w 0x144417881f1175a 0x1fc43f7803b1072 0x27fc1f687a30fe6 0x994017800709ea)) (q (w 0x187c28383008077 0x13d43cf86990026 0x2ac01d88ad008b 0xbc003853d00da) (w 0x2c600887f08077 0x1eac42183d1102d 0x2c41f6801108d6 0x1c29e806d0076))))) (q (q (q (q (w 0x1a742bf403b805e 0xa241e186df0882 0x3bc54b82c90596 0x84c4a18b51175a) (w 0xbc28787a30fde 0x18e42888ded115a 0x2ac27a89ff008a 0x1b601d8007005e)) (q (w 0x1a0c349880704a9 0x74c45e82870d52 0xffc07784e712c6 0x1fc43f987a30a1e) (w 0x18e428840b1805e 0x1fc43f5839d0162 0xbc003803b00da 0x157c0dc86ce8077))) (q (q (w 0x36bc0a189030c3e 0xdc457282870512 0x1c0c2f782c30ca2 0x14f407784d10caa) (w 0x2ac01d84f50d32 0x98a01dc007005e 0x1b401d8ded115a 0x2ac2e9802f0a1e)) (q (w 0x4c40183008077 0x1b62b686808027 0x13d43cf80130089 0x2d6262803a8163) (w 0xbc05a8a9b07bd 0x174c01d810b000e 0x53403640b58156 0xd8c180853503d6)))) (q (q (q (w 0x1b627a85790bb6 0x2d403684f50bb9 0x2ac01d811f0162 0x1e0038265005e) (w 0x1c9c017c8f30b95 0x1fc41bc86e50342 0x1b7c13287f70ff2 0x1d4a01dc00701de)) (q (w 0x194453c87590626 0xecc174856112aa 0x13fc07786df0caa 0x19426986ed0456) (w 0x227a01dc0070076 0x100c54e406d95be 0x29e42c6858f069a 0x337440b89a71bca))) (q (q (w 0x99405385c90f56 0x13fc22d84d50da6 0x1c26986ed0456 0x3dc297827e814f) (w 0x33fc6fc896305d2 0x1e5c3c887810f16 0x1aa432a841f014e 0x13fc44680ef0dbe)) (q (w 0x3a426986ed0456 0x111c40b40a7800e 0x13fc00180930f56 0x2ae26986ed0456) (w 0x1e443c5855b05a5 0xecc05385110156 0xec074822b09fe 0x223400384d30dda))))))) (q (q (q (q (q (q (w 0x2ae44b83e4814f 0x1314053803b0b0d 0x68402485ca8077 0x1fc437283790e4e) (w 0x1b7c13287f70ff2 0x29e01d800701de 0x2c605180bf1161 0x181440080871131)) (q (w 0xe6205ac007009e 0x6ba05fc58f0692 0x168403640c3800e 0x162c0d385611bf2) (w 0x135436986df09da 0x134c376822b09fe 0x1b6077865505d2 0x1a1c070c21710b9))) (q (q (w 0x25bc40e836b050e 0x1b7c032806d02ca 0x190405a83b301de 0x8ac01d80b109a2) (w 0x29e2036c0a7000e 0x33744d38de5017e 0x134c37680b100da 0xec00384d50da6)) (q (w 0x1efa036c0a70456 0x1c132804f02f6 0x28c22a40b18076 0x37e46a08945136e) (w 0x3bc36f86e50586 0x1c03683b30076 0x2c41d98281014e 0x135436980a700da)))) (q (q (q (w 0x42c601406d800e 0x21c05186d0814f 0x2c60858107020a 0xac02486b70971) (w 0x139c3418a830162 0x8ac08f84d30dda 0x42c362891b014e 0xee003803b00da)) (q (w 0x1cda036c2c91925 0x174c04540a797ae 0x2fe2e980c2816b 0x174c446403b8076) (w 0x1afc003875a8187 0x40601d80ef0caa 0xec401583a90fd5 0x1f5c1838349072e))) (q (q (w 0x58c501869b1a3a 0x1b7c3fb8dd30ff2 0x2964268862f01de 0x1c26a86d309a6) (w 0x6ac39641238076 0x21da097c22b024f 0x62416181630aaa 0x4bc3d8885f0202)) (q (w 0xec091822b09fe 0x18bc32085ef0dda 0xee00384d109a6 0x19d4056800b0029) (w 0x563388093178e 0x1d22080c3070b05 0x1e1c12b83271aa6 0x1fc4268860b0076))))) (q (q (q (q (w 0x143c46a81648247 0x23cc255871c825f 0x2ff4193843f11da 0x543a041339716) (w 0x40421d40158a22 0x2e5c1b5843f05b6 0x1e72080c6a90776 0x12437a40b38166)) (q (w 0x252c3d38b488277 0x3413a8dd90b0a 0x5c22187830016 0x24c5e3867505ae) (w 0xe3c3cf81230a22 0x13ec3f880e90dca 0x1344320860b0dbe 0xba43fc87f30f46))) (q (q (w 0x22c00380ef0caa 0x22c2e9803b0f0e 0xcdc378400b8f0e 0x85c40786f68247) (w 0x205c06982c3088e 0x17bc01d80110f56 0x1bb411584ff09a2 0x3845cb40d389a6)) (q (w 0x1e043c5865119fe 0xec28780d30f22 0x1c07786df0d52 0x52069c289050e) (w 0x13ec13280d30266 0x190430580ef0d52 0xa2c00383b309a2 0x2c097850f02ca)))) (q (q (q (w 0x238c0b240158076 0xec287800b002a 0x2da00ac5050017 0x1c5439886a50202) (w 0x52c4c785fb0092 0x82c10b821b0342 0x19443968945101e 0x17bc07780650586)) (q (w 0x8ac27f80e509a2 0xa2414384d30dda 0x2de287809902ca 0x1c5413a884b0e61) (w 0x263c0ad802b0092 0x82c10d81a10406 0x134432086510e5a 0x144411584e70d06))) (q (q (w 0x2c003803b016e 0x174c097400b802a 0x2e01d80150016 0x2cc01d4015898a) (w 0x2c200ac0150ba6 0x5405f86c50276 0x504438400b8016 0x1584165857e802b)) (q (w 0x2c60bc800a8077 0x1bb411584ff12e1 0x2c4115812709a6 0x297c36280b18016) (w 0x19540b988fa8167 0x2284059800701de 0x2cc313800b0166 0x134432085ef0162)))))) (q (q (q (q (q (w 0x101c2d1400b8016 0x1a3a058c94b09b2 0x1e9c1e1870d066e 0xb2457786f90162) (w 0x1fcc3d187f10816 0x3bc32a82e914be 0x2ce00580070ff2 0xa1c16586df0afd)) (q (w 0x84c5a8894301de 0x1e9c34584d8816f 0xf0c1e082890e06 0x228c5a8894301de) (w 0x1b12069c5610426 0xe6a059c0b314be 0x2d3c01a83bf0a82 0x26843ad40358422))) (q (q (w 0x3bc381837100ca 0x1c00589550586 0x8941dc40e18166 0x210c66e89e3050e) (w 0x21dc25f8b610f56 0x384003800b0166 0x1e043c989a0800f 0x2fc003400b8f32)) (q (w 0x182c016892e800f 0x83c2f0402d89a2 0xb94580826f0592 0x134432080ef0caa) (w 0x22c6d187908167 0x2ec16084bc8117 0x184c6d182850fe2 0x22c48a80970c0a)))) (q (q (q (w 0xed43c3408b800e 0x1f642418df8817f 0x38600387d10fb6 0x2452072c0bb0c09) (w 0x27fc0704101800e 0x2ca46c8412789f2 0x23cc4188293046a 0x1aa43f7844b152e)) (q (w 0x327c4c7412f81de 0x4ce18181590372 0xac47988e90e21 0x4ce27c81328287) (w 0x123412287891385 0x1c443288df91062 0x231c1a48de10f52 0x50c09985111052))) (q (q (w 0x260437586a9025e 0xa5426a80ef017e 0x49c04584f913fe 0x1e4430d895e817f) (w 0x49c4ff80bf0fe2 0x20c409e40bf89f2 0x41c07286130526 0x13c0938133812e)) (q (w 0x38a05fc08b017e 0x2b4c161829d1b96 0x1f743d0878501c2 0x3bc3818b8d0fc6) (w 0x296400387d10fc2 0x135436984d30dda 0x372c18940e3817e 0x49e2b086511bf2))))) (q (q (q (q (w 0x38e003891501c5 0x263c1d5820b0811 0x6841a4872711e6 0x15841bc869b0dca) (w 0x1fe43fb87f11ba6 0x135436980ef0dbe 0xeac0ec8368827b 0x10fc20c835f0a7e)) (q (w 0x516071808b12ce 0x12ec0b2cd611bf1 0x2122055c0ab02e7 0x51405588470976) (w 0x2b82055c0bf027a 0x50c1fc896707ee 0x3cc1b480870146 0x2ac01588f308d6))) (q (q (w 0x38c09e84d10c16 0x2bc423a40ab817e 0x1d9423e82850146 0x19541618df915ca) (w 0x5cc41d414581de 0xd246f28de1028a 0x1b4c27386a1118e 0x2fc071813d09aa)) (q (w 0x19420a2c0ab0a22 0xdc42b2417390d6 0x5cc2b082c31bf2 0x1b7c0328665014e) (w 0x3cc05680ef0e06 0x23cc1b484d10c16 0x2ac28881450056 0x2b42032c0bf027a)))) (q (q (q (w 0x1e443cc89a3024e 0x1943cb87810f26 0x134c36f8a59027a 0x24aa032c0bf01de) (w 0x28c6ac887d114e 0x13c04e88f901ca 0xce04b8032814f 0x2fc09e80a70711)) (q (w 0x19607180650066 0x19407080db1b49 0x1c03289d7000e 0x23cc39d8724814f) (w 0x1c3e88785014e 0x22c09787f0814f 0x13840d08c0a8157 0x19445728219042e))) (q (q (w 0x1c0c2f782c306e2 0x1c07784d10caa 0x3e446383650156 0x2b6053808b00ca) (w 0x2eb454b8adf07a9 0x1fc43f785610906 0x1b7c3f987f90fee 0x1cba05fc0ef0e06)) (q (w 0x1fb2070c83d0dca 0x38e0538065015a 0x1c0c4d082c306e1 0x13543698b5501de) (w 0xd2405f89c102ca 0x13dc4f080e3118e 0x2b603280a7015a 0x37c41fe8a1704f9))))))))) (q (q (q (q (q (q (q (q (w 0x2aa071c50d0482 0x29c071816b0286 0x2b4479808b00ca 0x2ac0a180be8157) (w 0x2b447980e302d6 0x29e0458065014e 0x13c09940ab8202 0x2b43308388815b)) (q (w 0x19405380ab0066 0x1f4c03840658116 0x1c61b288c308fa 0x86c35a865d175d) (w 0x1c447987250f86 0x1f6c1b288c308fa 0xdcc25a8b4880e3 0x195416186511bf2))) (q (q (w 0x1e8403887e301de 0x1c609087db0fba 0x2ff4038832d0fb1 0x1c3e881210f0a) (w 0x194287808b071e 0x75c14989dc80e3 0x5d414a86171336 0x330c6cd8ac8814f)) (q (w 0x1c9c10d84a5010e 0x9ac4ef40ab8f0e 0x2b60ba8bfd14d2 0x236203dcdf100f5) (w 0x80c10584a50002 0xac0ba81590372 0x2b4288807b02d6 0x277414282930156)))) (q (q (q (w 0xa54053802b11e6 0x22c032807102ea 0x13ec22985268003 0x1c40ba800100f7) (w 0x404000c08b00ca 0x194000804f014e 0x1144eb40018116 0x1c04580650002)) (q (w 0x1dbc1e9825a80e3 0x2002055c24107fa 0x1940388175008a 0x1342056c08b0002) (w 0x1dac1428087022e 0x23cc0b582410ede 0x402280ab015a 0x194038808b02ea))) (q (q (w 0x2ac02788008157 0x40388175008a 0x41a000c08b00ca 0x42c262813b012e) (w 0x60038001148e 0x1160038c2d016a 0x19644685d30001 0x1a84381848f0095)) (q (w 0x134427380ef0bde 0x25c6dc803300e3 0x114032804f0002 0x8ba019c0010ba6) (w 0x2b0403e8a75031e 0x181401985d30c26 0x40228065012e 0xce63889a88003))))) (q (q (q (q (w 0x30d2022c3b10841 0x22b43fe40658176 0x1c5ed408b8002 0x2b645680008157) (w 0x42c4468c6d16a5 0x22e003808b148e 0x291c05ac8ad0fa1 0x19f205dc001000e)) (q (w 0xd2455b85d70802 0x2eb419983b10756 0x38e3f987a3152e 0xdec015803d006e) (w 0x1fbc10980ef1102 0x1e8c3f987870fe2 0x2b400084f90dd2 0x24a41778da481cb))) (q (q (w 0xf401b80e30fde 0x22041bd8d590056 0x1fcc3d180ef1286 0x1fc400082130f0e) (w 0x142071c0ad01ca 0x1c4c23c83610be2 0xf4076885880a3 0x1fc43f7888109c6)) (q (w 0xe3c3d187f30f0e 0xdc43bb40e58002 0x12c6ac87bb014a 0xac18f8845079e) (w 0x195431783ab1542 0xec41e089590bda 0x135427380ef09a2 0x14446f684d9117a)))) (q (q (q (w 0xd94461847d066a 0x144207cc0e30002 0x22c00080e500a2 0x3e4071850f0a7a) (w 0x1e7c0094051815a 0x4071805109ea 0x131404585d30116 0x692009c08b0ba6)) (q (w 0x22046e58379007a 0x1fcc3fc87f71ba6 0x250c12584d314b2 0x54456800116a2) (w 0x14600084d10c5e 0x144071c8ad0f0d 0x2fa028c0130002 0x2fe000850d115a))) (q (q (w 0x1c0c1bd868b0835 0x2fc05d40e58d52 0xea028c0510026 0x84c5a8803b8496) (w 0x195428787f913f2 0x18bc00a80ef0dbe 0x144056800109a2 0x22c2e980bb0026)) (q (w 0x4e04585d3098a 0x2d2028c3fb110d 0x2b5a056c001000e 0x298c142802b177e) (w 0x25c268821316a2 0x4c0568001016b 0x42c6368dd08003 0x1c52385d3015b)))))) (q (q (q (q (q (w 0x22c00980010177 0x1e1400187da8003 0x344a001c001000e 0x85c0ae85e70c46) (w 0x249420284910432 0x22f43288bad122e 0xeec2e884d50e1a 0x1e4c3c587910586)) (q (w 0x412b830d0f02 0x12009c0030a7a 0x1e143ed809b0022 0x11ba002c001000e) (w 0x258c4da89170d52 0x116c29e85d101de 0x2b743cb80010f16 0x4186879108c6))) (q (q (w 0x3a2008c013000a 0x4e0008011115a 0x4c002830d01c5 0x48a008c0010022) (w 0x1e044b1868f1422 0x2ae410c83bb0f26 0x95c61e82c318d6 0x1e443c583bb0f32)) (q (w 0xc0008011061a 0x14000830c8007 0x2c3c340058006 0xe0018011000a) (w 0x371c0a840058202 0x2c046ac821b03ca 0x10fc12c8285097a 0x4077870d0d52)))) (q (q (q (w 0xa5419e800b813a 0x14001809d1b46 0x1fac45589348023 0xc1c1018ab50416) (w 0x10e421e81b9087e 0x366c015815901b2 0x440ba80a710d2 0x2746d182950002)) (q (w 0x1db2008c0050006 0x1240f288f90cda 0xeec35b87a51032 0x1400180010022) (w 0x2eb422f89da8023 0x1b7c354870d0d1a 0x4e273868301de 0x1246b38ae31ae9))) (q (q (w 0xeec1ce86b71bf2 0x3642045c0030002 0x22c38680130c1e 0x144400080ef0caa) (w 0x46002853d0022 0x23e402486b70015 0xa54528833d00fa 0xc04e80011b46)) (q (w 0x16f421c400b800a 0x5d43338663086a 0x14001809d0016 0x2e00884fb1b46) (w 0x22c000868d0e19 0x864508409b8016 0x110c0098cd30de2 0x119c4b18b5d077a))))) (q (q (q (q (w 0x1b7c52c809b0776 0xd0407784d30d52 0x4427d800b0a22 0x1f6a005c0050002) (w 0x1c005801181be 0x2efc47c400b8006 0x13441428a630056 0xc002809d16a2)) (q (w 0x1faa04dc00b0426 0x2c053c001115a 0x14c43228290817f 0x2cac5e681d30eee) (w 0x92c1bd83bb12c6 0x1b7c1538b511286 0x2fc06cc21301de 0x1344488862f002a))) (q (q (w 0x1c04d851109ce 0x84c531409b8016 0x37b205fc09d0056 0x112a005c00b0136) (w 0x2d744ad89b703ca 0x1aa4001800b0fd6 0x1204dc00101de 0x37e001800b0cc2)) (q (w 0x2f3421f83730e91 0x1954354870d0026 0x428880ef0116 0x1431680df1b46) (w 0x1f62002c00b0006 0x2eac06d82131156 0x4e00080070fa2 0x2c00988ad0135)))) (q (q (q (w 0x5406c400b800a 0x139c26889110c5e 0x2c28880a7000e 0x1c0084005800a) (w 0x37b2001c003000a 0x2ac001c003000a 0x1ff45eb873c800b 0x4604b86428017)) (q (w 0x223400280030016 0xa005c0030ba6 0x174c00140138186 0x26e09a89768117) (w 0x1b6a053c8d11285 0x2c0028013026a 0x36e405340ab8006 0xc04e84d1017e))) (q (q (w 0x143fe800b0026 0x174448b8068800b 0x14288800b0002 0x1eda000c08b0156) (w 0x223408080011402 0x600185d30006 0x1bd40004003898a 0x40088a46800b)) (q (w 0x2e323888d000e 0x4523810b0db5 0x2e446800b000e 0x191c009ca0100a9) (w 0x4523888d0016 0x7946e8400b800e 0x1c0008a47111a 0x794038802480d3))))))) (q (q (q (q (q (q (w 0x223400580690136 0x2e0038001148e 0x219c02581ab1b85 0x440f280570862) (w 0x291c034809b0016 0x2e44680070002 0x291c4468013000a 0x160058001000e)) (q (w 0x2ec00285d30005 0x3fa000c001000a 0x313c3ac400381ee 0x2002c74d0e3a) (w 0xd9441f40078532 0x1ef427c800b8002 0x1fd2008c00106ca 0x2009c00109f2))) (q (q (w 0x4c06680578f8a 0x22fc43340698002 0x22e194800080e3 0xfba04dc37910c5) (w 0x1de204ec84719ba 0x29e1bc881d0d4a 0x415c807f138d 0x24c6c788088157)) (q (w 0x2fe1a483388177 0xd7c24b84190f95 0x450e898b07f2 0x2e542e380728187) (w 0x1aa4435873910fa 0x144206cc0ef0dbe 0x1e643f180c30176 0x21f45f38bd28177)))) (q (q (q (w 0x1c0c05d89970ef6 0x2fc2a440bb81de 0x1f845e385610056 0x1b5c268860b06f2) (w 0x1e5a05fc5110ba2 0x30c05f80db86f2 0x30e00081a1018a 0x12c4c5847d1961)) (q (w 0x37e00080ef0e06 0xde40518d950db1 0x68406f8511017e 0x1a405d80db0186) (w 0x212205dc1a10baa 0xde4677409d813a 0x27405d80bf897e 0x205dc1a100d2))) (q (q (w 0xb3c00040c3846e 0x37e0dd800081b7 0x2071c1bd0001 0x33400040e98486) (w 0x3160628000819b 0x2065c0cb0001 0x2f400040f9855a 0x31e0638000817b)) (q (w 0x2060c0c10001 0xad400041018562 0x45e15b8000820f 0x2091c2b30001) (w 0x1c0da41278572 0x4ce003822c825f 0x209ac0070361 0x8f4000413b836e))))) (q (q (q (q (w 0x50e1688000827b 0x20a2c2ab0001 0x15d4000415d9586 0x5ae2cd800082cb) (w 0x20b9c5950001 0x215c000417995fa 0x60600386dc82f7 0x20c1c8650001)) (q (w 0x2fb40004189962a 0x65e6768000831f 0x20d1c5f30001 0x17d400041a79122) (w 0x6ae4a880008353 0x20d6c9d90001 0x8cc00041af980e 0x6ce12680008363))) (q (q (w 0x20dac00717c9 0x234c00041b7919a 0x6ee0038ce48373 0x20decdf30001) (w 0x19bc00041bf9276 0x73e1c58000838b 0x2e20ebc007198d 0x1b2c00040b9800e)) (q (w 0x7866b4800083b3 0x20f1c9c90001 0x26cc00041e58dfe 0x7a6251800083cf) (w 0x20f5cceb0001 0x18d400042018472 0x8463838000840b 0x210cc4dd0001)))) (q (q (q (w 0x2fbc0004225992e 0x8b650780008457 0x2117c7090001 0x1ca400042338e2e) (w 0x8de5678000846b 0x211cca450001 0x18cc000423d8936 0x93653080008487)) (q (w 0x212ac71b0001 0x16c000417f82fe 0x95e353800080b7 0x212cca0d0001) (w 0x2afc000405f80be 0x976475800084b7 0x2131ca930001 0x1fd400042658e0a))) (q (q (w 0x9de555800084d7 0x213ec2c50001 0x33c0004281878e 0x7460e88000819f) (w 0x2148c4cd0001 0xbd400042999846 0xa7e4ba8000853b 0x2150c007094d)) (q (w 0x21400042a38f92 0x8861108000810b 0x2030c0610001 0x258400042ab966e) (w 0x1060208000855b 0x2158c7b30001 0x1c18242b385da 0xade1988000856b)))))) (q (q (q (q (q (w 0x20f8c00703e1 0x16b400042b98a9e 0xafe2da8000857b 0x2160c0070ffd) (w 0x1c01c4001847e 0x1b6003806c8073 0x662003c0070165 0x1dec13f82250616)) (q (w 0xeec23e8bd301ee 0xba434b896316ba 0x1e6440f885f10a6 0x116c3f188490f62) (w 0x245c07786a90caa 0x2ce05d80690ba2 0x2d741a4847d0449 0x29c2b084e50a92))) (q (q (w 0x174436b80ef0d52 0x1a4059809d014f 0x68405f80bb0342 0x154c0ac40b380d2) (w 0x2fe69187248177 0x21f20ccc7a50451 0x640c081c70392 0x5de0bb87da844b)) (q (w 0x1424114c63b08d5 0x2ec5d28a6b0056 0x49c0a1807f00ee 0x8fe0628299020e) (w 0x11ac05180871839 0x182c2e5802b01e6 0x6ac05d42c389a2 0x28c01581ab8532)))) (q (q (q (w 0x32c2162c675178e 0x1f6c3f18767092a 0x8fc1618511058a 0x134430580ef0e06) (w 0x1c8211fc0690166 0x1e443cc86e5005e 0x2cc07786df047e 0x1a9440f402f80d2)) (q (w 0x894053423f8ef6 0x240628177047e 0x1b64268860b01e6 0x1e42053c0ab0146) (w 0x2ac06280a70fca 0xbe03480b3005e 0x33bc06284ed0501 0x1b5c01784bf0986))) (q (q (w 0x1a407785d10e06 0x29e4d28866805f 0x1a4059c4f70305 0xac2e2402f805e) (w 0x182c0498bc704ea 0x102c3cc41778c82 0x3c2112c7810f26 0x70c3b3423f8c76)) (q (w 0x3f2161c7a10fba 0x18c25042c582de 0x144401484d9078a 0x7fc23d8bff104a) (w 0x2bc404e813903fa 0xa4c0e7830318fa 0x4ec06689e102b2 0xa5403484f70342))))) (q (q (q (q (w 0x49a014c02f0c8e 0xbc09e8029019a 0x1e4c0e14029898a 0xbe33a804b0f02) (w 0xb0a031c2bb1561 0xbe268860b005e 0x4e6115825703c1 0x4020f0ccc10245)) (q (w 0x23cc01941fd8576 0x61608f81850457 0x219a167c3790fc1 0xaec08342d18136) (w 0xb5647983aa85a7 0x11c216bc3bd1031 0x18fc43342db9756 0x31d216ec0a71046))) (q (q (w 0x40216fc1a101c6 0x24c05f42e181d2 0x2b546a540bf88d6 0x144427386d90d42) (w 0x55e0ab8bc685c7 0x46a176c4d10c16 0x1e0c2f2891f0eee 0x6c6a580910f42)) (q (w 0xb8c078867501e6 0x1aa4268860b0a22 0x134c376882901de 0x2d7455188748037) (w 0x134430583bb12c6 0x139c34180ef0d52 0xb5c048c5d10dae 0x75a078c0ef0dbe)))) (q (q (q (w 0x1cbc04783c517a6 0xac47980f308d6 0x1a6c0d080210b96 0x20ec41e84ed06f2) (w 0x1b5c268860b0fb2 0x8627c826b0ba2 0xde45a681c90301 0xf6c55b8da9127e)) (q (w 0x120c1e0843f0872 0x21c0478bad152e 0x134c376838f08d6 0x261c13a411b815e) (w 0x11c1a48167156e 0xf0c3d888530756 0x6845d683790762 0x3b44d483070b96))) (q (q (w 0x1344320811b0056 0x174436180ef0d52 0x8405784f904d6 0xaec5838122808f) (w 0x2a5c24185cf087e 0x3bc381885f0ac2 0xec416a87248237 0x1a6c5d68b3f0692)) (q (w 0x46c02387e3171a 0x174436b80ef0d52 0x265401084f904d6 0x18c433e40478042) (w 0x11041248133069e 0x345c34d85890886 0xbb43f18b8d0706 0x1444414893107c6)))))))) (q (q (q (q (q (q (w 0x1b5c1c78021008e 0x9ac26986ed0ba2 0x23cc606404789f2 0x11444d183b10a8a) (w 0x1e5c6848799187a 0x174436b80ef0d52 0x6a08dc4f904d6 0x8402380a3132a)) (q (w 0x861c780290236 0x182c079802b0b95 0x1d82023c0e309a2 0x1e4c0e1811b8182) (w 0x5cc05180470f02 0x1f62023c02101c6 0x1344305851102ae 0xf042b0868a8267))) (q (q (w 0xbb40abc7dd0fc6 0x2eb454b84830886 0x144426a89590266 0x1a2a099c4f704c6) (w 0x13641e083c312b2 0x314c6848c3d09aa 0x8402381330f26 0x187409a40218052)) (q (w 0x123456f81c70cfa 0x7c1bc856119a6 0x20ec41e80f716ba 0x13443058815106e) (w 0x1a0c07786df0d52 0x3574272401f89ce 0x94a099c3bb008f 0x9442cf81b50a62)))) (q (q (q (w 0x227427681358392 0x20746ae881f1af2 0x9ac16b80f10782 0x3bc38186df09f2) (w 0x120c5d685d10d86 0x107c4ca8167815e 0x10bc1c9842c8303 0x24c5e380af08b2)) (q (w 0x604288898907c6 0xf1419981330282 0x1ac00f8bad0906 0x182c35486930d42) (w 0x134407784e705b6 0x4ce27c846304d6 0x2d7413f833712f1 0x20543d4883b01ee))) (q (q (w 0xba42e886c30d52 0x1b7c16b84d10cba 0x28c02b414181de 0x1aa40358141132a) (w 0x107c13584eb01de 0xa4010813305b6 0x144453982b880d7 0x8401482db00d6)) (q (w 0x2b7c298827e80d7 0x2d7407b85610d0e 0x1ea441d883d12c6 0xb5c20f86a9102a) (w 0x1a2a0a0c0ef0dbe 0xeec0c0c3c11aba 0x2de45d684830666 0x1b7c35482d70282))))) (q (q (q (q (w 0x20520a0c0ef0e06 0x120c0c041b592a6 0x1b7c16b80f1175a 0x110c0da80ef0e06) (w 0x144433a809306ea 0xb6c268860b0282 0x84099846300d6 0x5fa010c4c50052)) (q (w 0x84268865d11da 0x293423080f280d7 0xd5c2e5806d0056 0x210c04e8de50342) (w 0xadc20541339092 0x1eac42187910266 0x1c0c3058849106a 0xba42e886d701de))) (q (q (w 0xa403584d10cba 0x8626280210fb6 0x1602035c4f90345 0x35845ae4133860e) (w 0x4cc1044141903e 0x23cc1a481a1075e 0x13b4070869b06f2 0x21f2070c83b107a)) (q (w 0x19ac3c4853115de 0x2adc0ad83e10a32 0xa4c1a4830701fa 0xf0c0ac83ab075a) (w 0x23cc0ec83b10782 0x358406c88bd16fa 0xa543d8885f10a6 0x1b0c38184d10cba)))) (q (q (q (w 0x1b7c2e886d701c2 0x36627c826b01de 0x23cc0ec830302b1 0xf0c09a4133852a) (w 0x2d345c28357069e 0x120c34d8bad06f2 0x1b5c36180ef0e06 0x1cca09ac4ed0ba2)) (q (w 0x4cc09a850300e6 0x3bc36f838f083e 0xaec051811680e7 0x88c0ed81178342) (w 0xf8c2418379169a 0x1cc41481351a2e 0x38426986ed071e 0x3bc36f85d10dae))) (q (q (w 0x1ce06c84f904d6 0x167c3c4857f1601 0x2d345c28b7d0596 0x213c2418bad0ac2) (w 0x38406c80730f5e 0x197436f87030dae 0x9ac26880ef0ba2 0x23cc0ec407389f2)) (q (w 0x56414980fc81b3 0x38614a813b03fe 0x13e4135818500e5 0x1ce01480210c8e) (w 0x46443e8dcb00d9 0x1b62e886c30436 0x13e413581330455 0x210c036809c8233)))))) (q (q (q (w 0x211c42489a7005a 0x1cc3c881190e62 0x13e41358029030a 0xeda016c0210c8e) (w 0x28a41878b0b0cfe 0x20f440f882f0776 0x1a0c35487b110be 0x1b7c16b84e70d26)) (q (w 0x2b7c0b3406d81de 0x107c6ae8047132a 0x13b41d180ef0dbe 0x50400f85d10dae) (w 0xf92039c0ef0d52 0x7c039881d01e2 0x45c584407388c6 0x359c02382231af2))) (q (q (w 0x175a04ec8131506 0x36f42638aa3001a 0x258c2c1802716ba 0x1bb416b809d0776) (w 0x1c0c34186a10dae 0x7c30586a90dbe 0x1744269807300da 0x118c26880ef09ce)) (w 0x13e4135802d0052 0x13b42ff82c0803f 0x6d86a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,103366442541170),(1,123323420558933361697226777),(2,827013467077968994856989818894),(3,2312442299751138332531257260654624),(5,129207314800754),(7,130869909538296972857040910),(8,1058472370967797806),(9,129208052244526),(10,20267261987),(13,36225803771439073490311464117971705882),(15,69521499480818168977801248),(16,1035951071812632622),(18,1058472921126355058),(19,10551947481160811274251),(20,1035951074295660590),(22,8486511194032982351918),(23,55011954666207793689919514),(24,3689560502618242146321),(25,8634112174271495790734),(26,111233499189733038693408785),(28,1072090532207275337998464704534),(29,111225123467178358839050274),(32,8375578500523533156398),(34,932323193627697223),(35,8634112167667781189674),(36,87420906364974),(37,1277980),(38,130872344540039350153633817),(39,113810124955694),(40,136903627546738),(42,10470162465),(43,129202951962670),(44,120960977182834),(45,12281856078),(47,100615649935474),(48,8523359626942741372974),(49,12685025312),(50,123705729720462),(51,8486511180284925698087),(52,129208053096494),(53,8671005662418377269294),(54,60154341418833614508570172600891990026),(56,9150638966101573713962),(61,75264266387669292573155374),(65,15033622624),(66,14429708334),(69,136353334771758),(72,579386165110126555680758554651),(77,1117019159143473194),(79,16375799922),(82,1012721393541430119660534341646),(83,1630439420254044202),(85,1053962723153756314),(86,123157584535585),(88,112434307563747811642474528),(89,128658297282674),(90,100615984635936),(91,3984956117322979098656),(92,3320567071050024697862),(93,810742502336348206),(94,10671595675),(95,55011437846605010877800462),(96,1286299),(97,1482931),(98,14698127515),(99,1302683),(100,911195501532244573910389325858),(101,14698143899),(102,1794203),(103,16644849778),(105,282282671412527088152913133600),(106,940939010611021051510731014170),(107,8154429267762761384050),(108,113811064496174),(109,12685058205),(111,15772000427),(112,1121496924005982254),(113,15771983918),(114,8356635039678132196678420379598880),(116,1466482),(117,5030607102133806601609147729567770),(119,413),(121,1288047087694594062),(122,1288047087694561294),(123,1585320400450592800),(124,12013887643),(125,14020579458185006104636),(126,12349530278),(127,1010265461218782099026634604569),(128,12617924778),(131,12617859226),(134,67707889498576271679389727),(136,32989040082969),(137,136350046224417),(141,86871820714012),(143,1761313),(144,119309226369078),(145,12617924762),(146,8523382168583801094294),(147,11946770586),(148,10604380193),(149,1117019716349255887),(151,1342130966025822218),(152,118208171581585),(155,554663031657897627277566001199),(156,118209782317210),(157,11611234350),(158,1499315),(161,12684992669),(162,12684976283),(163,1657522581810946093),(164,1008919576832491553),(165,14905419600110310195234),(168,106393737249296278226206736),(170,136351656042528),(171,63143076334275390718630206413952581686),(172,12081004712),(174,16443154602),(175,31133529438104465258635274),(178,8486331036854419079215),(180,1058459725644046478),(181,129758144315438),(182,411078048925822023393198867443441444667426),(183,100616656707630),(184,127004935774254),(185,11409768562),(186,127005875298350),(187,8782719164657559062241960068907039),(188,1540266),(189,136904365744242),(190,58488060295680909584238072413102014489),(193,15168397426),(196,120409141100703),(198,1058472921126330575),(199,12282282134),(200,1121523315976249390),(201,10552501493737053216794),(202,833264898251276334),(203,103364831731866),(204,510054872452875630548543946758),(205,2029358041783033077782),(206,1117019716348993582),(209,1058470171877425198),(210,32342455257719094366240774),(211,16376103026),(212,129203757498414),(213,93468824289326),(214,12416622746),(215,12617728151),(216,824252201572737178),(217,909827187602276398),(219,103366375325810),(220,101167352037490),(221,91284894117780385517895718),(222,12617883694),(223,124257230577778),(224,100617260679225),(226,1022418831782789166),(230,1053962723758031002),(231,1482909),(232,8523418179786486661166),(233,30831187428854747728461856),(234,11031603344631304355874),(236,95117487751214),(238,6937141223661031260738377006440475),(240,97866870030368),(241,12617965722),(242,129204898447406),(243,12349530271),(244,12617752690),(245,123707675893917),(246,124259512541298),(248,34457595844717575797997599),(250,164379270135814),(254,11946770493),(255,94019452526638),(256,846769099258085422),(257,96768433111086),(258,98967993155738),(259,123709756686493),(260,93469629595694),(264,128654807089199),(266,12148154512),(268,128653196148783),(270,97318390079534),(271,97318121644078),(272,74961924031618763497300014),(274,8633787857913384271902),(276,7896026205543435853838),(278,100616723710066),(279,129205233991726),(280,96760110571535),(281,129204562903086),(282,129207784128558),(283,128657558978711),(284,136901345632370),(285,12148170866),(286,120409141018783),(287,86446092128651529427345434),(288,12282388594),(289,12684951709),(291,6491138687271034080913202864381999),(294,103366375194738),(295,3948040130968699535377),(298,128657558978607),(299,101716369662106),(300,103364764582030),(301,120409141166239),(302,1040440377856041074),(305,15168364658),(306,16376356978),(308,8265123243000947015710),(309,15772434478),(315,15168102514),(317,9150539939142346096754),(318,127005875159086),(320,14021155919491226230882),(327,25841274978329),(328,1117019162834845742),(330,136901479964718),(331,247724369865023502),(332,12148097178),(333,8302025743848803926161),(334,16644169774),(335,120408470012063),(336,1342132619454013450),(337,12617728114),(338,8265073678116346609697),(339,24696889392),(340,569514684466311547505743290383),(341,1058466873409642653),(342,129208119345198),(343,70729761325728686972256298),(344,100616723734642),(345,129202952192046),(346,8782565635006296249892509514383366),(348,86446866464004036719018015),(350,15772000413),(351,71032435610610043953504302),(353,6715317457702084673562),(354,101167352061998),(355,1053962723153625202),(359,8486321992267674861610),(360,1117021365884313642),(361,11409768509),(365,8043708257722670956576),(366,13356559730730795122730),(367,8265123243001819955246),(368,12617859186),(372,175925551767584),(373,981897974974726225),(379,3984933617466851196945),(382,1008926173902356513),(384,14228750536),(392,1008906378532282391),(395,193140409412957761349448032266),(396,120960977641626),(397,481935193209544730),(398,1058472920723611762),(412,986402131404865678),(413,517967839459205205),(415,8265123208911993364512),(417,522480784801194034),(418,1053965468711075873),(419,1058472920589369458),(428,481935193746874447),(429,17614299410440977953203345825040949275),(440,25502195772),(444,63229100089386),(446,113813212414094),(449,8264961050187745640480),(450,8523382168583600185458),(451,517972787932479526),(454,12765845015779298992207),(461,1504246261309063182),(463,1504245711217672206),(467,1040445326933696657),(484,103372308143959300899389462),(487,1058466322848481437),(491,8634062633025789968498),(494,123698749366295),(495,8264862008383767953441),(500,30239120105494),(501,1013340154875863066),(504,120410819158130),(506,14295916658),(509,14430134386),(510,14698569842),(517,4206339588945514610720),(518,26391433527334),(519,6714970653592272502815),(520,8670956116774625222688),(521,1445708812874612768),(523,1008919578443186230),(529,124258908258418),(532,7139977687914897155813936638255136),(533,1540279456911474710),(535,1540278906820018198),(536,119857237147681),(537,10469253151),(548,355810211233259546),(550,258938448018291339841239269359849318492178955393761286),(552,106393515618151417210208286),(556,1558296054712647754),(558,7261870192064704909931283600498710),(564,2213825479221526577166),(565,17594266599438),(569,8523413693780991590447),(572,1121523315238363278),(575,66194370739048437453832234),(576,9150404763523022577690),(580,4243233072146943696927),(591,1008923978100318286),(594,2066251526631850164238),(596,118209782366374),(601,12618009843415447429145),(603,8043708210992822616093),(606,4026990624),(607,128657893703713),(608,13356496664934795034666),(609,123155906789409),(610,15033679905),(612,9150548930937900752922),(613,247723820377620494),(616,432),(617,420),(618,416),(619,120410684514446),(620,53332488683552),(621,1121523314097201198),(623,716157013214765102),(624,11409670193),(627,428),(628,10551893424771143294983),(632,194621209362531),(634,129208120270962),(635,15705358563),(636,15436898419),(637,15705333875),(638,71032915316054894205812850),(645,986399382491603098),(648,1753174),(649,571994192503022838055887429655),(650,103915459821614),(660,4243233078741328805926),(668,14508844018487257410486286),(669,1035951073959657561),(673,1558357078010716186),(677,247614305093061503704348508170),(689,579421832738645061460455710750),(694,15906472108),(701,874015892652067958760598134798),(702,8357263911404589678882698687692832),(703,911156513674562002119505051682),(705,481935193277063238),(712,8634116675671562698867),(713,70730425570698803507068954),(715,134155586650226),(716,134154512908402),(722,136905641074802),(723,136905640812658),(729,436899197472727065),(733,12415631392),(736,1035946125620854898),(741,1035927981263011886),(742,247724370401951767),(744,424),(748,1504255607157866510),(751,14315123789751604543522),(753,222653386407942),(754,224852409663494),(756,3449143),(757,1040428282355720238),(758,3514655),(763,6936868843000473018281953585455155),(768,3383583),(770,932332544376094766),(773,3547423),(776,1843224),(779,1040432130646196270),(782,3186987),(785,3350827),(786,2213825487468602114080),(788,1364621477110136854),(789,32342566095827116572925966),(790,1040432129907769390),(791,3547439),(795,3383607),(796,1058472920454783090),(797,117659959279639),(800,3547447),(804,238048294338592),(807,995414828620832910),(809,846816880043695580120248672326),(814,3547457),(826,10551929453568162258970),(829,53332219985949),(833,3514703),(836,100616455241842),(838,963883576465236046),(841,3514711),(845,199018786078794),(847,14942272545964605792262),(848,3514715),(857,27506272499040244306853919),(859,123159127916625),(862,175925887434799),(863,1441182120482701337),(867,355810211233259542),(868,7600878300365559554063),(871,1062978720179241074),(873,3416427),(874,119852807692343),(875,3481963),(876,17594266632214),(877,1035928530347876399),(881,1824012831176761416),(882,202317320953873),(883,3023201),(886,3449203),(887,50180385232885341968731617219062284294),(888,1837523630058872904),(889,1823983689890258959),(890,15033565217),(893,481935743771099215),(894,1058466322848104590),(896,123155772080189),(905,1121523315238363340),(908,4243215057748501389391),(911,3579064710501329395744),(913,127008023109787),(922,571992983282032842037309366318),(935,1017933926604423282),(939,1121523315909517519),(952,8265123215508593377328),(954,79168864116768),(955,15052993577442018517068),(958,13355960682153648021583),(959,1040455770146414638),(970,79168595681312),(973,7018293144695921463842028973703194),(975,1121523315976560841),(988,136349106012192),(989,11806627861680298917918),(992,53332219920413),(998,100948589850123809736286222),(999,1040432129639333934),(1003,166029410222094),(1007,391843406298734606),(1012,7896026205543435853850),(1021,30226244885683268952866822),(1026,1013397337668722734),(1028,66192267688615845080326166),(1029,9150625516329815359534),(1030,5030490702218178994472247483424794),(1037,794823699591872109683300106262),(1040,124259109585010),(1043,1040424433326628910),(1044,1666451723256750181),(1046,30225064149929771279663110),(1064,1035926881885814886),(1066,58829979639850),(1072,134704403030131),(1077,128652524994609),(1081,113813011112078),(1083,704545),(1085,134705007009907),(1086,4026925088),(1088,3689560502618242146318),(1090,12766110732555360362522),(1091,136903292002418),(1092,1040445319886348313),(1097,3383599),(1098,1585320401054597151),(1101,91268994965550),(1108,10551974489564368805902),(1113,126037084249175721389563930),(1114,1053965465221275735),(1116,71032952232058840738758770),(1118,53332488618016),(1120,1441288232414609440),(1122,954876934013198478),(1125,11142297321521979711530),(1127,175925618925600),(1131,16644489273),(1133,10604478497),(1136,101167352135703),(1143,103915862761628),(1144,2332724719933924072871119613411334),(1145,113809185431598),(1146,1013423728900579470),(1151,15100788769),(1154,16711401505),(1156,255041945181199821217651351566),(1157,1294369),(1160,3514721),(1161,2892097),(1162,12215115830),(1164,1396146123604959254),(1166,65289926773522866186215450),(1169,409845160357371918),(1174,517972787932028935),(1179,3481903),(1182,69521499733005453788569671),(1185,4026916896),(1188,166029410254886),(1190,10588822941716789379103),(1191,3449175),(1213,3383631),(1214,517964540790104090),(1215,1040449725315407986),(1216,3416411),(1217,1058472920119394418),(1218,3221594144),(1220,470998320466051795553780915749505871372314),(1222,10551893420373096783894),(1223,96768432914478),(1225,175933739204640),(1226,7932536850888888934426),(1227,128653330300989),(1229,96768164479022),(1230,10551893412126692392977),(1233,8633787858466026315806),(1235,8634112177563386011744),(1236,1053962173465280654),(1237,8265123215508995563547),(1239,23878056036510077672480790),(1242,3481969),(1243,123159933321309),(1244,129206173802669),(1246,3383659),(1249,12987489665942444179488),(1251,1053962723422486682),(1255,8486484158686758821927),(1257,355817357991657489),(1258,202317388120111),(1269,123707272192023),(1277,6973639401789924311054),(1279,129207784661199),(1284,15167873138),(1285,1058473471284396146),(1291,1121511768352768114),(1296,2029367053930090143766),(1297,118209849516213),(1307,13355960682153647882282),(1309,711647909988532254),(1315,12214255649),(1317,7416487435123968778406),(1319,27808651527870649867649038),(1323,202317320814640),(1324,3449191),(1333,120410617782426),(1334,120407194779790),(1337,287),(1339,17044175241230),(1343,1504280895992488006),(1350,8670987648019868516524),(1355,53332421574688),(1361,1630431714076123171),(1362,6715263390866586460175),(1367,981884780364947479),(1372,486432744248049696),(1373,175925014822941),(1380,1040449725517127830),(1382,32342123373969347006685210),(1390,1058472916629209118),(1399,1842027227269890082),(1400,14161477815),(1402,8523368653384993456151),(1403,936862535234707471),(1408,3758489632),(1413,103367400792108542871592982),(1419,119857237205085),(1421,1013430323218956363),(1438,343),(1448,3758481440),(1452,129207784538314),(1454,1585320401323024416),(1456,15033180193),(1457,932332544577454225),(1465,12214599734),(1468,1585320401255989280),(1478,8634112154473641828406),(1483,1585320401054588960),(1487,8560329705974532849870),(1488,486447589735653418),(1494,53332421509152),(1498,136355885252797),(1507,10551929453568162258958),(1510,12986944724889504055321),(1517,15100985398),(1530,129758144053347),(1534,127008090284239),(1535,1008921775722152029),(1560,124807925784691),(1565,3221479453),(1566,128653464543262),(1569,10551947455322220896270),(1571,86865244250142),(1572,100066161795102),(1577,1008926173902381086),(1578,981883686357368922),(1588,136349911097375),(1594,8634085152673193787434),(1605,16644292641),(1612,3209981194295912431641),(1620,11141234737),(1621,8486430102296889712670),(1624,208914390679581),(1625,1053941280395296874),(1626,927840490828922958),(1627,8486430115490425069607),(1630,8485749997727039873047),(1632,12683968544),(1636,1117019163639275559),(1637,11437373169657520111647),(1640,175925887361056),(1645,8265069173412978876431),(1646,128657893728352),(1655,1035951070201561121),(1663,111229809408600771780157470),(1664,86871082672158),(1677,66194370657973198062354454),(1678,202317320814639),(1682,113260167282749),(1688,963883576465236049),(1696,981863890114289680),(1697,3579082724899838877728),(1701,8043744286519219970071),(1702,113260301500449),(1703,927794854787211312),(1710,128656685768782),(1712,1053962166686457949),(1714,936862535504150543),(1715,981897974974750798),(1717,108203104088588605979025455),(1724,14020579451587936239676),(1732,1035883995227152407),(1735,1053965472469172313),(1747,9150553435097082044446),(1748,203417369329699),(1752,856725236946700783730016108570),(1753,109412029908202684592807978),(1754,15100788766),(1757,10603470878),(1758,12322906976431257542670),(1764,1630361895557537869),(1765,1612345298024603689),(1768,15033663521),(1772,47834259308566),(1774,127008761389254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539082 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c1f183510d65 0x33bc17e81491b76 0x1b2039c877097e 0x17b434186d7004e) (w 0x212440b84e70ba2 0x7c3c88847106a 0x13e4135802d00e6 0xac270401f8052)) (q (w 0x1e3c07982e7005b 0x1aac32e860b1166 0xaec4db8b5d0d6a 0x6dc158804b0146) (w 0x90402d80e30466 0x1ce27b827680db 0x8400f802900da 0xb9c0168c4280db))) (q (q (w 0xaec45986570c06 0x6dc158804b0146 0x1cc12080e30466 0xa40368791106a) (w 0x7e2628021003e 0x25f2010c07110c5 0x42c1ef4029890a 0x363c51b853a805b)) (q (w 0x14442e88d1b0dae 0x172c03b81a10846 0x21c00884f7010a 0x1e402783390692) (w 0x1b600f80cb0c0a 0x1c602b84f90469 0x12039c01f0196 0x137c01589150966)))) (q (q (q (w 0x271c11b83db09ae 0x1a4c34180cb0a22 0x1cc00f808509ce 0x24f4346400580da) (w 0x1b62888dd91a36 0x6bc15d81110ea5 0x27600f80cb0c0a 0x11fc4e383db0bed)) (q (w 0x32c05589a70342 0x205c18788490fb6 0x139c34988470a22 0xaec20540f1810a) (w 0x32c07882a3022f 0x1cc42487ab1086 0x1400f87db013a 0x13c1598032800b))) (q (q (w 0x1ac02b4073810a 0x2a5c175409d80e6 0x3bc35489c31a62 0x7c042851100e6) (w 0x3c600f80c7000a 0x1400f80c700e5 0xccc19d844c80e7 0x1a0c3508095011a)) (q (w 0x269c6ec85830df6 0xf8c38c884909ce 0x1eac42187db00d6 0x211c40b830f106a) (w 0x41c08b884880d7 0xb7c3d58843013a 0x7c042851100d6 0x1ae00280f100e6))))) (q (q (q (q (w 0x26dc2c9870101a9 0x1c0c03580a3017a 0xb7c27380ef0d42 0x14078883500e6) (w 0x31c00f802d003e 0xa140f34005803e 0xaec0f1406b897a 0x31c002801f00d6)) (q (w 0x7c00280ad003e 0x7e0d082d0800b 0x732008c2910022 0x38c168406b81c6) (w 0x8d405540738342 0x4600884f900e6 0x25624c83f108e9 0x2ca04ec0bf0f39))) (q (q (w 0x165a008c01100ae 0x248c5574057976a 0x2b627385ed01ea 0x2ce3cb83790f31) (w 0x35641d83791079 0xf22078c02b1245 0x230207ac5110c76 0x36cc3c741178416)) (q (w 0x4663cb87990f16 0xaba039c0730521 0x23cc04e41338366 0x144401981358056) (w 0x1cc15182bb04c6 0x50600880e309ee 0x24c15a84e91045 0x1f620a4cbc70462)))) (q (q (q (w 0x98c28881490266 0x504071836d0342 0x13dc26884e70bda 0x4ce008807301c6) (w 0x1e2c3c78c3d1741 0x45c09941498f32 0x3bc32a81410292 0x5cc07181a10022)) (q (w 0xb3c3f1401180e6 0x45e1aa882c80e7 0x1436c83dd0fcd 0x463ce80110146) (w 0x1e72099c0750b81 0x15c0804141847e 0x59e06288da80af 0x440bfc0c111b5))) (q (q (w 0x684045418180e2 0x26e0c088670136 0x33a0c2c8f30251 0x26c0d9c18109ee) (w 0x26c00f80aa8137 0x122406a41b58302 0x21dc08c8867008e 0x26c2e886d70022)) (q (w 0xa4208cc1b50302 0x1e6a08cc1190342 0x464051816701d6 0x21dc00284e70d42) (w 0x6cc0c0809b0022 0x1e5c2b1878a8023 0x2c2c244885e8137 0x41a08cc0d5008e)))))) (q (q (q (q (q (w 0x6ce15d81818342 0x4600285d30021 0x6d6008829d0209 0x14443f3808d0ebd) (w 0x48c15d82e48387 0x70c3f382710446 0x134432e864111ae 0x440638011010a)) (q (w 0x70c08581b48387 0x142e98011018e 0x6d62e980048023 0x2144659877d1969) (w 0x4c02d41c398aa 0x20ea009c011071e 0x1354459879d101a 0xaec288824100b6))) (q (q (w 0x236c0258133036e 0x68c27c80c10ba6 0x38c008800500d2 0x4e03880a30026) (w 0x5bc03c85bb04f1 0xaec0028243040e 0x1a6008813d03c6 0x2bc423d83490041)) (q (w 0x49c0d08205035a 0x441c7805b027a 0x63a010c01300d2 0x90c103816f00f2) (w 0x174c01080b30866 0x78c09e81270342 0xe3c02d8013000a 0xb140ac40218022)))) (q (q (q (w 0x36c0a184bd050a 0x1a600881e30576 0x35405980f10065 0x49c10281a11446) (w 0x12c25e8285027a 0x8400981e30576 0x1a4008838f00b6 0x47c0c2803280d3)) (q (w 0x86009802100d2 0x8dc57882570505 0x271c09d8011027a 0x49a019c0210026) (w 0x440198069827a 0x1c60e084bc8067 0x2ce008813b0271 0x52c491803f0bc5))) (q (q (w 0x70c12182450096 0x21f40b78187042e 0x4ec0138071097a 0x1b5c55184e70bda) (w 0x68406a80470ba2 0x39c07540278576 0x139c34988770232 0x1bb441481a1004e)) (q (w 0x48c27b827709a6 0x9dc04d8011000a 0x8401980b309ee 0x4409e80130022) (w 0x142e9801100d2 0x3cc00486d8800b 0x7a004c4e70bda 0x4c27b8a090026))))) (q (q (q (q (w 0x334002401f800a 0x23cc0798a3a8043 0x21f4105898f0056 0x28c0fe84e70bda) (w 0x10ca013c01f000a 0x14013879d0182 0xce6d3809a804f 0xa1401988e10db1)) (q (w 0x7f4268865d05ca 0x9c00f80050146 0x8600880130042 0x43c02580c10009) (w 0x4409e80210f3a 0x3cc0158208800b 0x15a010c4e70bda 0x4400282411042))) (q (q (w 0x6d400f801309ee 0x4240ff818e800b 0x49c0028011012e 0x140638011027a) (w 0x464c9899a800b 0x4d419c8349014d 0x3d2009c5d10dae 0x144200fc9a9060e)) (q (w 0x13ec002812b0026 0x4e11981230576 0x144415d8135003d 0x1a4c27d80050256) (w 0x4c119812309ce 0xa7440540138342 0x73c00fc15902e2 0x236c27d813b000a)))) (q (q (q (w 0x42009c0130466 0x4626881350cba 0x9e04a83fd04f5 0x2ff41fd844f04f5) (w 0x4429189a88067 0xaec1198011826a 0x48c0198511019e 0x266c10f81128067)) (q (w 0xfc4798112807f 0xcc46d804102e2 0x48c06785d5004e 0x226a009c0050026) (w 0x45a013c87d0056 0x216c3da80a709d2 0x208c4338287042e 0x1f9c17484bd10fa))) (q (q (w 0x17b40d082bb0f3a 0x1b5c268865d09ce 0xce11980130ba2 0x21ac39588550e5d) (w 0xce0198122807f 0x1e740538b1b18d1 0x1b5c0d082dd0466 0xcc26282330ba2)) (q (w 0xa0401f40138026 0x4c09340338e72 0x14061801e8027 0x4c07184fb0276) (w 0x17aa009c01301d2 0xa740d5401f843e 0x1442009c013007f 0x14844d44047813a))))))) (q (q (q (q (q (q (w 0xc6a02bc0e31336 0x1f543ec87670152 0x1e72034c7850fc6 0x122c4be40718902) (w 0x1c428840978f1e 0x38c27d80050256 0x4a038c0130146 0xfac16f409b819a)) (q (w 0x10fc09084b70292 0x30403e804b0872 0x4c0d080a300ea 0x27604d80e300e2) (w 0x27428889890f35 0x139c2f686a10136 0x38c00980a300e2 0x1f6a038c01302fe))) (q (q (w 0x24c28987670052 0x42014c5110db2 0x12c28880e3059a 0x7a406687231412) (w 0x140388013028a 0x134402680688023 0x148c2ea86110292 0x282403a807d087a)) (q (w 0x5140d080cd03d2 0x4400280e30026 0x28c0a0401180e2 0x4c00884e70bda) (w 0x4c0a281e88023 0x46038801111b6 0x1f421e404d8116 0x22e618807180ea)))) (q (q (q (w 0x68c3ce80a30042 0x26c0098011009a 0x4c051879d0992 0x30461d804a8043) (w 0x3cc015898f0416 0x17b400880130146 0xc6c08d409d89ce 0x2743cc878f0f16)) (q (w 0x28c010809b009a 0x5fc00940218026 0x23d42ea40218042 0x8ec0ae85970a46) (w 0x36447982090176 0x1c8c15d8046809b 0x4c4c781790056 0x140088021009a))) (q (q (w 0xb840ef82d8808f 0x3040268047042a 0x1401080110026 0x1e7403887e8808f) (w 0x441018a090a46 0x4c05180050042 0x8ec6608100809b 0x82c10f821d02b2)) (q (w 0x860108011009a 0x5c40ac851502f1 0x14c02682150412 0x4400280470042) (w 0x742008c01302fe 0x67427d80e3027a 0x27a009c0050022 0x97419282fb176a))))) (q (q (q (q (w 0x1a2412681ad02b2 0x4ec02d838f0372 0x1f3c0ba82410952 0x674009824103a2) (w 0x1d32008c0050022 0x1a0c16d88a90bb2 0x52427382df0bda 0x20a009c0e30342)) (q (w 0xfcc0408bff117a 0xeb41be83b10602 0x149429581ff00ae 0x48c12f81cf0ba6) (w 0x4ec0c881590186 0x13ec00280110f3e 0x193c18c402181c6 0xe841af85bf0602))) (q (q (w 0x144cd83390a42 0x16dc57a846a808f 0x7fc47985271476 0xaec0d680470056) (w 0x564061812304c2 0x443cf813b0322 0x2cf43294047800a 0x28ea026c511087e)) (q (w 0x15c01588f3015a 0xc8c023804d0b7e 0x12c0d68021060e 0x48c13082bb039e) (w 0x13ec0c881590186 0x4ec002801101c6 0x105c3bb87da8043 0x11e0528bc70fba)))) (q (q (q (w 0x3b404982c30fb5 0x140c3bb8cdc809b 0x6641ca857680af 0x3400b85e500ae) (w 0x1346ec842b0db2 0x139c34985ed008e 0x1e42006c0ef0dbe 0xc041b7800d19fe)) (q (w 0x44002852d0a6a 0x16fa006c0ef0dbe 0x1bb46d4800d173e 0xf6c1f9851109a6) (w 0x6b42e989c700d6 0x98415d81cf0096 0x6440ac80c30246 0x4ec002801109f6))) (q (q (w 0x2472006c0e30042 0x12dc175843f0152 0x6840a482df117a 0x2a4175401781c6) (w 0x5c0148047917a 0x344db814905be 0x174c0e7804b0042 0x6440ac80c30342)) (q (w 0x1400880e309f6 0x30c0f0400d8276 0x82c09d819102b2 0x38c27d8011001a) (w 0x73c261400d800a 0x13ec0c881590ba6 0x4409d800501c6 0x86066800d801a)))))) (q (q (q (q (q (w 0xa62888029012d 0x26dc0148723002d 0x28c01080c10096 0x1400685d301f2) (w 0x442e984c50022 0x23cc05f8a3a801b 0x16ec2df40178056 0x1cd4257851f082a)) (q (w 0x9ac00f81590486 0x144400b89c700a6 0x11d4535812510f6 0x174c03b807f0576) (w 0xa6409381070356 0x5e00680050022 0x136c0ac8143020d 0x192434a401f8646))) (q (q (w 0x21842df843f0ca6 0x82c0b5856d05fe 0x14dc2f58307074a 0xaec12181c509b6) (w 0x9ac159822f057a 0x1f6c37287248043 0x3bc0bb86df0fc6 0x93c390402989a2)) (q (w 0x34043c887990f1e 0x15e1218106809b 0x84035c4fb0efe 0x14008801f0a22) (w 0xae200fc017001a 0x2a45274021929a 0x8601087d907c6 0x1e44173891308a1)))) (q (q (q (w 0x14440ad80211a02 0x23bc4db8ac90406 0x1dc01588f30576 0x174c025822300fe) (w 0x4411982b3045e 0x7c00b800d000a 0x2ff41918ddc80e3 0xa2040c4fb000a)) (q (w 0x41c026822311de 0x20428880d9024e 0x1427d877f02b2 0x7c03885d3001a) (w 0x3414c80170022 0xaf415f8158803f 0x5c006800500d6 0x841344029803e))) (q (q (w 0x56c618843d0a22 0xac47789b70406 0x1fc03b85d30096 0x8cc159822f0446) (w 0x5c006801104d6 0x26aa010c029003e 0x3cc07d83710122 0x35e40ac85150056)) (q (w 0x1c0c27385ed0576 0x1ae13489b701de 0x13ec3bf8029020e 0x7c010800d000a) (w 0x174c0084017802e 0x360068299002e 0x1d8200bc67517b5 0x20d200bc017012e))))) (q (q (q (q (w 0x26dc4be878f0036 0x139c2f680170a22 0x30406687230a22 0x340518005071e) (w 0x1d842458db0802f 0x22c0d4401b8f1e 0x139c2f680f30056 0x22146a5401f8146)) (q (w 0x135436c801f1302 0x26dc13580a304d2 0x2654175401f8ba6 0x18444db8593117a) (w 0x144405186d90112 0x17b4350801b0cea 0x7c051806909ce 0x3400b80cd0182))) (q (q (w 0x23cc05d400d8022 0x2414008401781b2 0x87c4cd400d801a 0x9c05f401b91e6) (w 0x144415d82250576 0x5c4191801b003f 0x34156801109b6 0x17406e4021800a)) (q (w 0x87c011819f1336 0x274c48881508047 0x2ae41738d5d0cb6 0x14c02686b71952) (w 0xc04043806f0046 0x285c2d885a50872 0x35c1fd83210b32 0x14dc0b884db0ba6)))) (q (q (q (w 0x4a011c0050022 0x4e2e9899b0056 0x564009821f003d 0xb1c1b680230276) (w 0x3a415d82d90042 0x5c400682ad0546 0x4ec0ac84db060e 0x3502009c0050022)) (q (w 0x17b40498d67133a 0x31d427382db117a 0x5ca00fc6b7009a 0x132009c00d0026) (w 0xc8c00d80cd0fd2 0xab40b880a30ba6 0x1400884db001a 0x7c10f8a4a8037))) (q (q (w 0x16c421c8511064a 0x1f40d380cd142e 0x68415685d300ea 0x4426d80f9028a) (w 0x3400d800502e2 0x6e009813b02b2 0x3a408080c105b1 0x860a181e8803f)) (q (w 0xac06682290099 0x3415685d30a2a 0x6f400280110e46 0x4c0068017003e) (w 0xb6417040178036 0x3340358178803f 0x174c060801f029a 0x4c00282ad0022)))))))) (q (q (q (q (q (q (q (w 0x4e00680170036 0x5642a384eb0321 0x140b980210342 0x15842e886d70182) (w 0x174c00988db097e 0x1400682ad0022 0x116432486a28027 0x16fc105843f0ee2)) (q (w 0x148c28e83491336 0x169c47989a9118a 0xaec0d683db055a 0xff44db83f50402) (w 0x53c02085d3110e 0x44006801302f6 0xcfc0864017800a 0xba00dc511009a))) (q (q (w 0x89400b82df008e 0xff428889b70036 0x221c15685d300a2 0x12c10082bb0532) (w 0x4c0bd814f0082 0x8e4002800d0022 0x131400680110026 0x23ba006c0110ba6)) (q (w 0x1ec119822f0362 0x38411682950406 0x5d407e8293032a 0x4600680050022) (w 0x34008807504f9 0xa74032400d800a 0xa8c16c800d0baa 0x34002813b0442)))) (q (q (q (w 0x13c28a81068023 0x46008803e8027 0x40a00bc0790c09 0x20143dc810b013e) (w 0x8042ea82bb04c2 0x440a781530442 0x32008c00d000a 0x31c008401b818e)) (q (w 0xe6c40b4011801a 0x2ffc27388bd0d06 0xd2401580490d6e 0x26e415985d300fe) (w 0x4c0bc8233057a 0x7e04280610276 0x1dca010c04903b1 0x26dc45e88491962))) (q (q (w 0x1c0c05580570d6e 0x4c00f85d301de 0x4ec00d80210022 0x340428061029a) (w 0x50c02a4013800a 0x6c0108013020e 0x21400280610276 0x18c0d74013801a)) (q (w 0x3402786051336 0x266a00fc00502e2 0x1b5c10584c114fe 0x139c2e8887d0d06) (w 0x7c35b81a10576 0x13ac18382a30dea 0x64426d882702e2 0xab400885d302b2))))) (q (q (q (q (w 0x4ec00680050026 0x12404f8108803f 0x86c0194021801a 0x174436b80ef0e06) (w 0xb443e40218042 0x13ac00b82bb0042 0x5ec44385a70402 0x174c0d0801f029e)) (q (w 0x1400982ad0022 0x31c0098173001a 0x13c2c84011801a 0x4ec00d861703ca) (w 0x5d4006808500c2 0x4431680050022 0x19a002c005001a 0x12006c9cf0852))) (q (q (w 0x55400240119286 0x24dc66489488027 0x5e00281a10ba2 0x25240fb88cb0551) (w 0xb4c4a1401b8426 0x5e6458017000a 0x7e0e481d50375 0x1d02010c1811195)) (q (w 0x75415040238d7e 0x1a7c0a540278396 0x27fc36c82cb1076 0x1034465801b0b9a) (w 0xa1c32a82e91286 0xa9c440803d16a2 0x5407786df0426 0x60400dc5d1126e)))) (q (q (q (w 0xa627c89430576 0xf041a488f108b1 0x2d645d684830786 0x27fc0b487db0fb2) (w 0xf401b86c917b6 0xc444087250056 0x13e401487a10fba 0x4ba014c4e70d42)) (q (w 0xb242ef80190c3a 0xba44a481f90596 0x1e140b182131286 0xa43c087930f2e) (w 0x3bc2e88655126e 0xec42f40198a7a 0x2d4400a82bb0042 0x3bc36f82131286))) (q (q (w 0x1b22010c5d1126e 0x7cc1c3802b008a 0x1f8c4408d1d0d36 0x1f743f08b8d00e6) (w 0x135436980210f42 0x1e2a010c0ef0dbe 0xe440fc83491aca 0x84c34d83070762)) (q (w 0x58c4d183871a3a 0x843cb87850f32 0x174436986df126e 0x6600c84d501de) (w 0x86113828704dd 0x49a00cc0190009 0x174c03340298342 0x88c014402d800a)))))) (q (q (q (q (q (w 0x47401682751292 0x24dc52388770126 0x1426985e90ba2 0x1e5c62382468053) (w 0x1954523853d0052 0x17a42e8893701de 0xd12014c00509a6 0xa2401e81a50ba6)) (q (w 0x332c010894903f2 0x84c08e82a7005a 0x1b7c5238877000a 0x17a42e8893701de) (w 0xec457b402d89a6 0x1a6c0fc83071956 0x58c1c38d1d0426 0xb43cb87991346))) (q (q (w 0x1b4c36f89370052 0x1426a80ef0ba2 0x5c00c8a4710ee 0xa2400f8948802f) (w 0x661098943119e 0x7e2e8893703ed 0x7600e81f5025d 0x1b22014c6210375)) (q (w 0xb6002802b0dfa 0x9a017c45d085d 0x2dc00d82e90592 0x14f43d7884f1286) (w 0xa200dc0ef0caa 0x250c37982cb0426 0x174449b853d002a 0x28c27385ed01e6)))) (q (q (q (w 0xdc00d800502c6 0x5c05184f901e6 0x6e00284e70bda 0x58c013c0210031) (w 0x6c3c087930f2e 0x24dc07786550a7a 0x1426985e90ba2 0x1f642a18b588037)) (q (w 0x2f6c4ff81690fb6 0x220401586c9154a 0x6c3d087dd0f0a 0x13e400284e70d42) (w 0xc5a00dc0170146 0x58c6b583870a5e 0xa442980268053 0xdc3ac8163002a))) (q (q (w 0x1b6422480f30112 0x18bc07786550146 0x296426886410c16 0x692013c00509a6) (w 0x24b40f78b010316 0x14a42698a591ad6 0x134432081630042 0x58c268862f0fae)) (q (w 0x9c3cb87930f32 0x8600d8005002e 0x7cc6e5824b0ddd 0x1cc46789430426) (w 0x134431780ef0caa 0x1e845c684d314b2 0x2407987e10fba 0x134430580210f0a))))) (q (q (q (q (w 0x1400b801b0146 0x1b340a3814a8013 0x6e2398004802f 0x12010c5cd03f1) (w 0x8e07786550046 0x11ac31782130041 0x1442010c00509a2 0x1bcc00b40278fbe)) (q (w 0x18bc36f8015054e 0x13440778289050e 0x5e1098b511286 0x99c0d08bf50b15) (w 0x157c2e1801f03f2 0x2dc1098b511286 0x134c37684d10c5e 0x1401087810053))) (q (q (w 0x72018c0090a1e 0x760fc81fb038e 0xa2414386f30295 0x143c05b8b510ad2) (w 0xc402187a51032 0x336a019c009000a 0x84c2e982cb0afa 0x1e2c3c0850f19a2)) (q (w 0x19743ce86df000a 0xcc00480ef09a2 0x357405b40318062 0x143c01080430f4a) (w 0x8601880050012 0xce2878c3d016d 0xc43c080050012 0x9b400e40218042)))) (q (q (q (w 0x2b2427583db0b1e 0x3cc00a85110036 0x1bb40438093011e 0x134c23585ed0c5e) (w 0x14f400284e709a2 0x13ec00d8026803b 0x5c002401b803a 0x24010801b0a1e)) (q (w 0x2a5c208878e802f 0xc8c5fe8791087e 0xac439401b831a 0x143c3dd8029079e) (w 0x14268865d0f02 0x841b280170012 0x641338342803b 0x33445a882c90b86))) (q (q (w 0x1344317865d016e 0x6c3c6801d0f1e 0x1e04010850f000a 0x14f400b80090f26) (w 0x243c080328037 0x5e00280170036 0x143ee87a11101 0x5c3c280050d92)) (q (w 0xb406287668037 0x1e843c288811576 0x14268865d0fba 0x11041ad8458803b) (w 0xf8c19983c112fa 0x1f645d68483152e 0xe3c3ee8785003a 0x2ff428884e70d42))))))) (q (q (q (q (q (q (w 0x5c09080090036 0x6e00b8b730a7a 0x84c467803b1285 0x3bc36f84d10cba) (w 0x1f8c3d0850f003b 0x5c00480050036 0x5e57780fe8013 0x2d444a186df0075)) (q (w 0x8640f801b81de 0x3dc0be80170979 0xb9200bc4e71222 0x834107817d15de) (w 0xe32a86a90006 0x25240d0813d0201 0xa1415d80fd02b6 0x13443178b511286))) (q (q (w 0x2752004c009000a 0x1dda013c5010a06 0xa8466e84d90c46 0x5b42e985670b8e) (w 0xec165882f0afe 0x2d444a182130496 0x1b7c01384d10c5e 0x842014c00501de)) (q (w 0x22016c005027a 0x260048c8b120a 0xc606283a70a15 0x684019c213003d) (w 0xac00f403b824e 0xaec08382590342 0x2400282131286 0x34945ae8700803f)))) (q (q (q (w 0x26dc27389111286 0x1cfa020c0bd007f 0x116467828b1576 0x3742023c0b50009) (w 0x6840c44049817a 0x18bc66881f70576 0x24643a6404d8cba 0x11743a3404f996e)) (q (w 0x346c24f853b088a 0x1344320851100da 0xba028c4d314b2 0x42c152402f861e) (w 0xec00240498092 0x40c08280770056 0x31c004801f0216 0x13d413140098012))) (q (q (w 0x1b24021804e803f 0x84c32a84a50c6e 0x28c02f403b919e 0x144c680f3010e) (w 0x14021800900b6 0x29cc027c00900b6 0x64c33d80b880a7 0x1e943a6849f0b66)) (q (w 0xf40218cdb0c02 0x233c2528655006e 0x15631d85110426 0x92c4da80c90d9d) (w 0x181c09f81a10392 0x26344d7853908d2 0x84c28780090086 0xa2c3ea4057800a))))) (q (q (q (q (w 0x15402b805d8e9a 0x7c31d8add000a 0x1202ac4c50012 0x2456e88230d8e) (w 0x1d3c1a3829a80af 0x4a4062849d0556 0x9427a810b11b6 0x1542e980570012)) (q (w 0x7e004801f0c76 0x131402acb510009 0x14109840e80af 0x131402b8c4900ba) (w 0xe601c84d080af 0x14145802f0eb1 0xbe52c894f0bd2 0x15c00289eb0075))) (q (q (w 0x834003403b803e 0x1e143cb81631602 0x2401d87810f26 0x235a00fc01f000a) (w 0x23fc02b801f0ba6 0x6fc578401f80ae 0x2412084f51306 0xac40d086248077)) (q (w 0x56c15d82d90426 0x6e4000814f029a 0x131402a828502ca 0x7c01d80050012) (w 0x40298db48003 0x10c0194053803e 0xac40d0800500b6 0x236c2e9879d0012)))) (q (q (q (w 0x600f800100a6 0x1e08882cb000d 0x1e1400fc28b16a1 0x7c5ed40338e82) (w 0x14e02b8611000a 0x1ae42a584f11b91 0x1a7c6de80af073e 0x1d440b0835906a2)) (q (w 0x190436981dd1996 0x18ac53b86830d26 0x1d6c27384d109aa 0x235c26581150eaa) (w 0x353431d85d30086 0x21dc46d8a470252 0x40048053023e 0x152021c057000a))) (q (q (w 0x8c3c240538516 0x8e02b804311fe 0xa3c0018985002d 0x1e043c987410f22) (w 0x139c07785ed009e 0x8c004805b000a 0x11240024003898a 0x1d4200bc00900b6)) (q (w 0x4540b3875b159a 0x16c002801710ee 0x8c01680a30012 0x174c00140018002) (w 0x18e2000c0010f3a 0x2f410c40038012 0x5e00480051ba2 0x48c093802b13f5)))))) (q (q (q (q (q (w 0x1702011c0050212 0x26400480010006 0x13d40c140038002 0x2d84008402d8012) (w 0x46000825b0576 0x19c14586291291 0x68400887530fb6 0x460008005053e)) (q (w 0x10e06580510009 0x4604380770021 0xeec02187cd172d 0x13435a86850a22) (w 0x10e002810b0426 0x10c3a98c990fb5 0x1410980230446 0x42c536802b0a22))) (q (q (w 0x400880cb0206 0x4b440d86be8023 0x1d343ea849f011a 0x32c0168011102e) (w 0x40018511000a 0xbe429b88b88047 0x5ec06f8a8d02b2 0xb627a84fd09ea)) (q (w 0x1ab432e802f119d 0x1416d89c309a2 0xfa2017cb610776 0xbc3a987db00ce) (w 0x24246c4402f800a 0xac18883bb05b6 0x21c08181090216 0x40028213005e)))) (q (q (q (w 0x205c24f8136805f 0x2f46e8803e8087 0x8c0168043005e 0x400480030a22) (w 0x2d840094003800a 0x542001c003109a 0x26d44888131006a 0x358458b889312f6)) (q (w 0x350c32a86590cb6 0x8e1dd811f119e 0x1b52016c0cb07ad 0x47c1dd8023175a) (w 0xd600f87528047 0xb401a80231a9d 0x408f8213122a 0x8e0048003000a))) (q (q (w 0xa2c4da8a570fc5 0x11145e6871f0d5e 0x74a016c3bb0426 0x84c1dd802d0e86) (w 0x1eac00d8848805b 0x1e9401040358426 0x861098035005a 0x143c0088041005d)) (q (w 0xc00080170042 0x460118511000a 0x1e9440b80d3103d 0x5c48a80111032) (w 0xc00280010012 0x19c14580068007 0x1eac42187530fb6 0xa003c009000a))))) (q (q (q (q (w 0x2ed413240118ba6 0x860088012802f 0x32c11e8095002d 0x9ca00bc10b0012) (w 0x23426886411992 0x235c3af800510ee 0x240108017004a 0x245400880030002)) (q (w 0x1412a80178002 0x265c1c681968047 0x12c06882bb1a4a 0x1af415d81eb0862) (w 0x3bc27386550d42 0xc00080210216 0x235c0118005002e 0x31c10840038022))) (q (q (w 0x460048241000a 0x5e00180470001 0x44002803b0db5 0x400180170216) (w 0x1b7c013800e8003 0x2de2001c0ef09a2 0x1d0c3a8800f8af6 0x1414b87530eaa)) (q (w 0x2438983850eae 0x2ff421f84790056 0x1f6400787da8023 0x1400887a10fba) (w 0xe143ab838f00b6 0x11e401580090e26 0x1afa007cbfd087e 0x1e1462987910826)))) (q (q (q (w 0x10fc109800f0e82 0x1d5c3898bfd070a 0x41c7805b000a 0x1d0c00d400f8012) (w 0x22d410980351112 0x7c2008c5110a1e 0x5e00280090516 0x4400b88090ea5)) (q (w 0x14004831d0a22 0x347437388948023 0x11f44de80e48037 0x60c27580590d36) (w 0xc41a4801b0786 0x1f0417b87670e4a 0x1f8c10988890ac2 0x443ee87470fb6))) (q (q (w 0x2418e838f00b6 0x3c31d8033000a 0x24000838f00b6 0x158405b4011800a) (w 0x1400b87430eb6 0x462e980108037 0x159c01e80370ff5 0x11ac5d683330882)) (q (w 0x1d0c3a88a97016e 0x1400b87530eaa 0x1f642d987da802f 0x2b7401280170e8e) (w 0x4431d85110a1e 0x41c7805b001e 0xdc01440118012 0x54019846b0036))))))))) (q (q (q (q (q (w 0x18ec00884d10c5e 0x16c002800f0a22 0x143c0048001071e 0x2e004800a801f) (w 0x240f640118002 0x1401c801a802f 0x1b8c058401b8012 0x52c37c87db0a5e)) (q (w 0xb2c5778bdb13aa 0xa3c4a186df051a 0x1f8c2b080ef16a2 0x1e843ee87470fc2) (w 0x144431d80330036 0x1400884f7002e 0x24000838f00b6 0xe43ac4011801e))) (q (q (w 0x5e0048005003e 0xa34165815f0ddd 0x250c317803d006e 0x1344235828f16a2) (w 0x1e843ee87470fc2 0x5e0028213002e 0x92c65e82890ddd 0x2f6c05083828037)) (q (w 0x9c00a801b0e8e 0x2abc36f862f007a 0x13445a889430006 0xe3c02d801701de) (w 0x1410980090002 0xe3c02d80050066 0x4400780090002 0x41c7805b0026)))) (q (q (q (w 0x282a001c90b0012 0x88c0ad85970b5e 0x141098a210336 0x3e046800909ea) (w 0x159c1448aef0eed 0x2dc5a88943152e 0x1d543a187530ea2 0x143c002831d001e)) (q (w 0x1d6a007c0090a22 0x3c0298743003a 0x144bf85d30a1e 0xe3c02d8003122a) (w 0x16c00980090002 0x3e0048001071e 0x1e5400682870031 0x9c00a80bd16c6))) (q (q (w 0x1aa436f862f008a 0x14f407784d10caa 0x241c7805b122a 0xc005800f000a) (w 0x862005c5d30002 0x2c00480050196 0x6cc20640118006 0x174c00682130eea)) (q (w 0x16c02280bd16c6 0x1aa432a8009071e 0x4001801101de 0x55a006c00f000a) (w 0x1c1c1852f0de2 0x34745ed89d515de 0x1f8c14785610816 0x343a387e10fb2))))) (q (q (w 0x1c0c3178027002a 0x16c07784d10dbe 0x440048005071e 0x4c0058001001e) (w 0x24000838f00b6 0x1c2e98048800f 0x65a005c0010006 0xc003810b018e)) (q (w 0xc15d86bc8007 0x2c46b80ef0caa 0x14000838f00b6 0x12) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h56 h59 h60 h61 h62 h67 h69 h73 h76 h95 h96 h97 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539082 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4081,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1176 u95 95),(R u34 Z2119 34),Z3460⟩,⟨(R u73 Z455 73),(R (R Z1392 u95 95) u123 123),Z2331,Z3684⟩,⟨(R Z772 u111 111),(R u98 Z1740 98),(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z2920,Z3961⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4111,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1234 u96 96) u120 120),Z2172,Z3524⟩,⟨Z575,(R (R Z1469 u31 31) u61 61),Z2364,Z3739⟩,⟨Z790,Z1780,Z2630,Z3897⟩,⟨Z1023,Z1985,(R u62 Z2972 62),Z3983⟩⟩,⟨⟨⟨Z319,(R Z4131 u60 60),Z319,Z319⟩,(R u73 Z1277 73),Z2224,Z3579⟩,⟨(R u73 Z650 73),(R u32 Z1503 32),(R u63 Z2401 63),Z3787⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),Z2710,(R Z3919 u76 76)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u56 Z2025 56),(R u62 Z3194 62),Z4024⟩⟩,⟨⟨⟨Z399,Z4155,Z399,Z399⟩,(R u82 Z1332 82),Z2285,Z3632⟩,⟨Z721,(R u32 Z1623 32),(R u128 Z2478 128),Z3827⟩,⟨Z934,Z1881,(R u62 (R u56 Z2755 56) 62),Z3940⟩,⟨(R u82 Z1114 82),Z2070,Z3324,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4088,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2132 34),Z3465⟩,⟨Z518,(R u32 Z1399 32),(R u62 Z2337 62),Z3706⟩,⟨(R (R Z776 u95 95) u111 111),Z1751,(R u98 (R u82 Z2583 82) 98),Z3877⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61),Z3967⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4116,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1242,(R Z2191 u59 59),Z3539⟩,⟨Z622,Z1478,(R Z2378 u126 126),Z3758⟩,⟨(R u32 Z794 32),(R (R Z1796 u67 67) u97 97),(R (R Z2645 u119 119) u123 123),Z3904⟩,⟨Z1037,(R Z2006 u111 111),Z3007,Z3997⟩⟩,⟨⟨⟨Z334,Z4136,Z334,Z334⟩,(R u18 Z1297 18),Z2241,Z3591⟩,⟨(R u73 Z657 73),(R u62 (R u32 Z1513 32) 62),Z2448,Z3793⟩,⟨(R u18 Z891 18),Z1852,(R (R Z2724 u55 55) u61 61),(R Z3924 u76 76)⟩,⟨(R u18 Z1081 18),Z2041,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4028⟩⟩,⟨⟨⟨Z403,(R Z4165 u60 60),Z403,Z403⟩,Z1344,(R Z2302 u61 61),Z3639⟩,⟨Z726,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2483 u111 111),Z3832⟩,⟨Z938,(R (R Z1901 u69 69) u97 97),(R u62 (R u56 Z2768 56) 62),Z3945⟩,⟨(R u82 Z1121 82),(R Z2089 u9 9),Z3333,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4099 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1190 32),(R u98 Z2148 98),Z3491⟩,⟨Z530,(R Z1418 u60 60),(R u62 Z2343 62),Z3721⟩,⟨Z781,Z1764,Z2597,Z3881⟩,⟨(R u82 Z999 82),Z1959,Z2948,Z3972⟩⟩,⟨⟨⟨Z308,Z4121,Z308,Z308⟩,(R Z1260 u9 9),Z2198,Z3553⟩,⟨Z634,(R (R Z1495 u95 95) u125 125),(R u63 Z2385 63),Z3762⟩,⟨Z805,(R u34 Z1802 34),(R u56 Z2654 56),Z3909⟩,⟨Z1044,Z2011,(R u128 Z3109 128),Z4007⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4142,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u18 Z1306 18),Z2252,Z3596⟩,⟨Z687,Z1534,(R Z2458 u64 64),Z3801⟩,⟨(R u82 Z909 82),Z1866,Z2745,(R Z3930 u76 76)⟩,⟨(R u18 Z1089 18),Z2052,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4034⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3651⟩,⟨(R Z747 u31 31),(R u34 (R u1 Z1668 1) 34),Z2512,Z3840⟩,⟨Z950,(R u34 Z1906 34),(R u56 Z2872 56),Z3951⟩,⟨Z1135,Z2096,Z3341,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4106,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u56 (R u32 Z1200 32) 56),(R u98 Z2158 98),Z3498⟩,⟨(R u73 Z551 73),Z1447,Z2356,Z3726⟩,⟨(R u32 Z785 32),Z1769,(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨(R u82 Z1009 82),(R Z1979 u55 55),(R (R Z2961 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨Z315,Z4126,Z315,Z315⟩,Z1268,(R (R Z2219 u111 111) u123 123),Z3574⟩,⟨(R Z643 u9 9),(R (R Z1499 u95 95) u125 125),(R u63 Z2394 63),Z3773⟩,⟨(R (R Z826 u76 76) u96 96),(R u98 Z1826 98),(R Z2696 u120 120),Z3913⟩,⟨Z1053,(R u56 Z2017 56),(R u128 Z3115 128),Z4018⟩⟩,⟨⟨⟨Z361,Z4148,Z361,Z361⟩,(R u82 Z1323 82),(R Z2275 u76 76),Z3617⟩,⟨Z709,(R (R Z1552 u96 96) u126 126),Z2472,Z3808⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1874,(R (R Z2750 u119 119) u125 125),(R Z3934 u76 76)⟩,⟨(R u82 Z1107 82),(R Z2063 u120 120),Z3318,Z4040⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1388 u95 95),(R Z2327 u125 125),Z3670⟩,⟨Z751,(R u98 Z1735 98),(R (R Z2538 u81 81) u97 97),Z3849⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1918 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3955⟩,⟨(R (R Z1154 u31 31) u55 55),(R u73 Z2103 73),Z3446,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4083,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3462⟩,⟨(R u73 Z491 73),(R (R Z1393 u95 95) u123 123),(R u62 Z2332 62),Z3686⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1742 98),(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),Z2921,Z3963⟩⟩,⟨⟨⟨Z288,(R Z4112 u60 60),Z288,Z288⟩,Z1235,Z2174,Z3525⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),Z2368,Z3741⟩,⟨(R u32 Z791 32),Z1789,Z2636,Z3900⟩,⟨Z1025,Z1991,(R Z2989 u60 60),Z3985⟩⟩,⟨⟨⟨Z320,Z4133,Z320,Z320⟩,(R u73 Z1280 73),Z2228,Z3582⟩,⟨(R u73 Z651 73),(R u62 (R u32 Z1504 32) 62),(R u63 Z2402 63),Z3789⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),Z2719,(R Z3920 u76 76)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u56 Z2028 56),(R u62 Z3195 62),Z4025⟩⟩,⟨⟨⟨Z400,(R Z4156 u60 60),Z400,Z400⟩,Z1337,(R Z2297 u61 61),Z3633⟩,⟨Z722,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2479,Z3829⟩,⟨Z935,Z1886,(R u56 Z2757 56),Z3941⟩,⟨(R u82 Z1115 82),Z2076,Z3325,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4091,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,(R u34 Z2134 34),Z3467⟩,⟨Z519,(R u32 Z1400 32),(R u62 Z2339 62),Z3716⟩,⟨Z777,Z1752,(R u98 (R u82 Z2586 82) 98),Z3878⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61),Z3969⟩⟩,⟨⟨⟨Z300,Z4117,Z300,Z300⟩,Z1248,(R Z2193 u59 59),Z3540⟩,⟨Z628,Z1481,(R Z2379 u126 126),Z3759⟩,⟨Z795,Z1799,(R (R Z2646 u119 119) u123 123),Z3906⟩,⟨Z1038,(R (R Z2008 u111 111) u119 119),(R Z3016 u126 126),Z3999⟩⟩,⟨⟨⟨Z335,Z4138,Z335,Z335⟩,(R u18 Z1299 18),(R Z2247 u60 60),Z3593⟩,⟨Z660,(R u62 (R u32 Z1515 32) 62),Z2450,Z3794⟩,⟨(R u18 (R Z900 u2 2) 18),Z1854,(R (R Z2726 u55 55) u61 61),(R Z3926 u76 76)⟩,⟨(R u18 Z1083 18),Z2042,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4029⟩⟩,⟨⟨Z404,Z1349,Z2307,Z3641⟩,⟨Z729,(R (R u32 Z1632 32) u64 64),Z2488,Z3835⟩,⟨Z940,(R (R Z1903 u69 69) u97 97),Z2789,Z3947⟩,⟨Z1129,Z2091,Z3335,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4103,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 (R u32 Z1191 32) 56),(R u98 Z2151 98),Z3493⟩,⟨Z531,Z1424,Z2344,Z3722⟩,⟨Z782,Z1765,Z2598,Z3882⟩,⟨(R u82 Z1000 82),Z1962,Z2958,Z3973⟩⟩,⟨⟨⟨Z309,(R Z4122 u60 60),Z309,Z309⟩,Z1262,Z2205,Z3559⟩,⟨Z638,(R (R Z1496 u95 95) u125 125),(R u63 Z2388 63),Z3763⟩,⟨Z807,(R u34 Z1810 34),(R Z2671 u60 60),Z3910⟩,⟨Z1046,Z2013,(R u128 Z3110 128),Z4011⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4143,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u18 Z1308 18),Z2254,Z3613⟩,⟨Z694,(R (R Z1548 u96 96) u126 126),(R Z2459 u64 64),Z3803⟩,⟨(R u82 Z910 82),Z1867,(R (R Z2747 u119 119) u125 125),(R Z3931 u76 76)⟩,⟨(R u18 Z1094 18),Z2055,(R u128 (R u127 Z3296 127) 128),Z4036⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1366 u31 31) u59 59),(R Z2324 u111 111),Z3661⟩,⟨(R Z748 u31 31),(R u34 (R u1 Z1669 1) 34),Z2513,Z3841⟩,⟨Z952,(R u34 Z1910 34),(R u56 Z2875 56),Z3952⟩,⟨Z1141,(R u73 Z2097 73),Z3384,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4107,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u56 (R u32 Z1202 32) 56),(R u98 Z2160 98),Z3505⟩,⟨(R u73 Z554 73),Z1453,Z2357,Z3733⟩,⟨Z786,Z1770,(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨(R u82 Z1010 82),(R Z1982 u55 55),(R (R Z2964 u123 123) u125 125),Z3978⟩⟩,⟨⟨⟨Z316,Z4127,Z316,Z316⟩,(R u73 Z1271 73),(R (R Z2221 u111 111) u123 123),Z3575⟩,⟨(R u73 Z645 73),Z1500,(R u63 Z2396 63),Z3774⟩,⟨(R (R Z828 u76 76) u96 96),(R u98 Z1827 98),(R Z2699 u120 120),Z3915⟩,⟨Z1058,(R u56 Z2019 56),(R u128 Z3116 128),Z4020⟩⟩,⟨⟨⟨Z383,(R Z4149 u60 60),Z383,Z383⟩,(R u82 Z1325 82),Z2276,Z3618⟩,⟨Z713,(R u32 Z1617 32),(R u128 Z2473 128),Z3809⟩,⟨Z917,Z1875,(R Z2751 u125 125),(R Z3935 u76 76)⟩,⟨(R u82 Z1108 82),Z2064,Z3319,Z4041⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1389 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3680⟩,⟨Z752,(R u98 Z1736 98),(R (R Z2539 u81 81) u97 97),Z3854⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1922 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3956⟩,⟨(R (R Z1155 u31 31) u55 55),(R u73 Z2106 73),Z3447,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4085,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2128 34),Z3463⟩,⟨(R (R Z511 u66 66) u76 76),Z1394,Z2333,Z3688⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨(R u18 Z974 18),(R u98 Z1942 98),Z2922,Z3964⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4114,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1236,Z2179,Z3536⟩,⟨Z620,(R (R Z1471 u31 31) u61 61),Z2370,Z3749⟩,⟨Z792,(R (R Z1794 u67 67) u97 97),(R (R Z2641 u119 119) u123 123),Z3901⟩,⟨Z1027,Z1997,Z2994,Z3993⟩⟩,⟨⟨⟨Z322,Z4134,Z322,Z322⟩,Z1288,Z2230,Z3587⟩,⟨Z654,(R u62 Z1507 62),Z2435,Z3791⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1838 98),(R (R Z2721 u55 55) u61 61),(R Z3922 u76 76)⟩,⟨Z1076,(R u56 Z2031 56),(R u62 Z3196 62),Z4026⟩⟩,⟨⟨⟨Z401,Z4159,Z401,Z401⟩,Z1341,(R Z2299 u61 61),Z3635⟩,⟨Z724,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u128 Z2480 128),Z3830⟩,⟨Z936,Z1892,(R u62 Z2762 62),Z3943⟩,⟨(R u82 Z1119 82),(R Z2086 u9 9),Z3327,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4093,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1184 32),(R u34 Z2137 34),Z3488⟩,⟨Z522,(R u32 Z1406 32),(R u62 Z2341 62),Z3718⟩,⟨Z778,Z1754,(R u98 (R u82 Z2587 82) 98),Z3879⟩,⟨(R u82 Z997 82),Z1955,(R (R Z2935 u59 59) u61 61),Z3970⟩⟩,⟨⟨⟨Z302,Z4118,Z302,Z302⟩,(R Z1256 u9 9),(R Z2195 u59 59),Z3542⟩,⟨Z632,Z1490,(R Z2380 u126 126),Z3760⟩,⟨(R u32 Z796 32),(R u34 Z1800 34),Z2647,Z3907⟩,⟨Z1039,(R (R Z2009 u111 111) u119 119),(R Z3017 u126 126),Z4002⟩⟩,⟨⟨⟨Z336,(R Z4139 u60 60),Z336,Z336⟩,(R u18 Z1302 18),(R Z2249 u60 60),Z3594⟩,⟨(R u73 Z663 73),(R u62 (R u32 Z1516 32) 62),Z2453,Z3799⟩,⟨(R u82 Z906 82),Z1855,Z2732,(R Z3928 u76 76)⟩,⟨(R u18 Z1087 18),Z2044,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4031⟩⟩,⟨⟨Z405,Z1355,Z2311,Z3642⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),Z2499,Z3837⟩,⟨Z941,(R (R Z1904 u69 69) u97 97),(R (R Z2805 u120 120) u126 126),Z3949⟩,⟨Z1130,Z2093,Z3337,Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4104,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,(R u56 Z1192 56),(R u98 Z2154 98),Z3495⟩,⟨Z532,Z1429,(R u62 Z2345 62),Z3724⟩,⟨(R u32 Z783 32),Z1766,(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨(R u82 Z1007 82),Z1965,(R (R Z2959 u123 123) u125 125),Z3974⟩⟩,⟨⟨⟨Z310,Z4124,Z310,Z310⟩,(R u73 Z1264 73),Z2211,Z3560⟩,⟨(R Z639 u9 9),(R (R Z1497 u95 95) u125 125),(R u63 Z2390 63),Z3764⟩,⟨Z812,(R u34 Z1811 34),Z2681,Z3911⟩,⟨Z1048,(R u56 Z2014 56),Z3112,(R Z4013 u60 60)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4144,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u82 Z1316 82),Z2255,Z3614⟩,⟨Z695,(R (R Z1549 u96 96) u126 126),(R Z2460 u64 64),Z3805⟩,⟨(R u82 Z912 82),Z1868,(R (R Z2748 u119 119) u125 125),(R Z3932 u76 76)⟩,⟨(R u18 Z1095 18),(R Z2058 u120 120),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z4038⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1367 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3663⟩,⟨(R Z749 u31 31),(R u34 Z1719 34),Z2525,Z3847⟩,⟨Z961,(R u34 Z1916 34),(R u56 Z2878 56),Z3953⟩,⟨(R (R Z1151 u31 31) u55 55),(R u73 Z2100 73),Z3385,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4108,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1211,Z2166,Z3517⟩,⟨Z557,Z1455,Z2359,Z3735⟩,⟨(R u32 Z787 32),Z1777,Z2623,(R Z3895 u76 76)⟩,⟨(R u82 Z1011 82),(R Z1983 u55 55),Z2965,(R Z3979 u60 60)⟩⟩,⟨⟨⟨Z317,Z4128,Z317,Z317⟩,(R u73 Z1273 73),(R (R Z2222 u111 111) u123 123),Z3577⟩,⟨Z647,(R u32 Z1501 32),(R u63 Z2398 63),Z3784⟩,⟨(R (R Z829 u76 76) u96 96),(R u98 Z1828 98),Z2700,(R Z3916 u60 60)⟩,⟨Z1064,Z2020,Z3117,Z4022⟩⟩,⟨⟨⟨Z384,(R Z4150 u60 60),Z384,Z384⟩,(R u82 Z1329 82),Z2281,Z3619⟩,⟨Z719,(R u32 Z1618 32),(R u128 Z2475 128),Z3823⟩,⟨Z922,Z1877,(R (R Z2752 u119 119) u125 125),(R Z3937 u76 76)⟩,⟨(R u82 Z1109 82),Z2065,Z3321,Z4042⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1390 u95 95) u123 123),Z2329,Z3682⟩,⟨Z755,(R u98 Z1737 98),Z2541,Z3861⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1932 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3958⟩,⟨Z1156,(R u73 Z2109 73),Z3449,(R Z4063 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4087,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2131 34),Z3464⟩,⟨Z512,(R u32 Z1395 32),(R u62 Z2335 62),Z3703⟩,⟨(R (R Z775 u95 95) u111 111),Z1746,(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),Z2932,Z3965⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4115,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1239,Z2185,Z3538⟩,⟨Z621,(R (R Z1473 u31 31) u61 61),(R Z2376 u126 126),Z3756⟩,⟨(R u32 Z793 32),(R (R Z1795 u67 67) u97 97),(R (R Z2642 u119 119) u123 123),Z3902⟩,⟨Z1032,(R (R Z2005 u111 111) u119 119),Z2995,Z3995⟩⟩,⟨⟨⟨Z323,Z4135,Z323,Z323⟩,(R u18 Z1290 18),Z2236,Z3589⟩,⟨(R u73 Z656 73),(R u62 Z1510 62),Z2446,Z3792⟩,⟨(R u18 Z890 18),(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61),(R Z3923 u76 76)⟩,⟨(R u18 Z1077 18),Z2039,(R u62 Z3197 62),Z4027⟩⟩,⟨⟨⟨Z402,(R Z4160 u60 60),Z402,Z402⟩,Z1343,(R Z2300 u61 61),Z3637⟩,⟨Z725,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u128 Z2481 128),Z3831⟩,⟨Z937,(R (R Z1900 u69 69) u97 97),(R u62 (R u56 Z2767 56) 62),Z3944⟩,⟨(R u82 Z1120 82),(R Z2088 u9 9),Z3328,(R Z4048 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1187 32),(R u98 Z2145 98),Z3489⟩,⟨Z529,(R u32 Z1411 32),Z2342,Z3719⟩,⟨(R u32 Z780 32),Z1763,Z2594,Z3880⟩,⟨(R u82 Z998 82),Z1958,(R (R Z2938 u59 59) u61 61),Z3971⟩⟩,⟨⟨⟨Z306,Z4119,Z306,Z306⟩,(R Z1259 u9 9),(R Z2196 u59 59),Z3543⟩,⟨Z633,(R Z1494 u95 95),(R Z2381 u126 126),Z3761⟩,⟨(R u32 Z797 32),(R u34 Z1801 34),(R u56 Z2653 56),Z3908⟩,⟨Z1043,(R (R Z2010 u111 111) u119 119),(R u128 Z3108 128),Z4005⟩⟩,⟨⟨⟨Z346,Z4141,Z346,Z346⟩,(R u18 Z1303 18),Z2250,Z3595⟩,⟨Z671,Z1532,(R Z2456 u64 64),Z3800⟩,⟨(R u82 Z907 82),Z1860,Z2736,(R Z3929 u76 76)⟩,⟨(R u18 Z1088 18),Z2046,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4032 u60 60)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1363 u31 31) u59 59),Z2320,Z3644⟩,⟨(R Z745 u31 31),(R u34 (R u1 Z1666 1) 34),Z2511,Z3839⟩,⟨Z948,Z1905,(R u56 Z2871 56),Z3950⟩,⟨Z1132,(R u73 Z2094 73),Z3339,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4105,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u56 (R u32 Z1197 32) 56),(R u98 Z2157 98),Z3496⟩,⟨(R u73 Z550 73),(R (R Z1446 u76 76) u96 96),Z2351,Z3725⟩,⟨Z784,Z1768,(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨(R u82 Z1008 82),Z1971,(R (R Z2960 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨Z314,Z4125,Z314,Z314⟩,(R u73 Z1267 73),(R (R Z2217 u111 111) u123 123),Z3572⟩,⟨(R Z640 u9 9),(R Z1498 u125 125),(R u63 Z2392 63),Z3765⟩,⟨Z818,(R u34 Z1813 34),Z2682,Z3912⟩,⟨Z1051,Z2016,(R u128 Z3114 128),Z4017⟩⟩,⟨⟨⟨Z353,Z4147,Z353,Z353⟩,(R u82 Z1319 82),Z2257,Z3615⟩,⟨Z707,(R (R Z1550 u96 96) u126 126),(R Z2461 u64 64),Z3806⟩,⟨(R u82 Z914 82),Z1872,(R Z2749 u119 119),(R Z3933 u76 76)⟩,⟨(R u82 Z1103 82),(R Z2060 u120 120),Z3317,Z4039⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1375,(R (R Z2326 u111 111) u125 125),Z3665⟩,⟨(R Z750 u31 31),(R u34 (R Z1729 u2 2) 34),(R (R Z2537 u81 81) u97 97),Z3848⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1917 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3954⟩,⟨(R (R Z1153 u31 31) u55 55),Z2102,Z3445,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z4109,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1214,Z2170,Z3521⟩,⟨Z568,Z1464,Z2362,Z3737⟩,⟨(R u32 Z789 32),Z1778,Z2624,Z3896⟩,⟨Z1021,(R Z1984 u55 55),(R u62 Z2971 62),Z3981⟩⟩,⟨⟨⟨Z318,Z4130,Z318,Z318⟩,Z1274,Z2223,Z3578⟩,⟨Z648,(R u32 Z1502 32),(R u63 Z2399 63),Z3786⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),Z2706,(R Z3918 u76 76)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u56 Z2021 56),(R Z3121 u123 123),Z4023⟩⟩,⟨⟨⟨Z388,Z4153,Z388,Z388⟩,(R u82 Z1331 82),Z2283,Z3620⟩,⟨Z720,(R u32 Z1620 32),(R u128 Z2477 128),Z3826⟩,⟨Z924,Z1880,Z2753,(R (R Z3938 u60 60) u76 76)⟩,⟨(R u82 Z1113 82),Z2067,Z3323,Z4043⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z1391 u123 123),Z2330,Z3683⟩,⟨Z761,(R u98 Z1739 98),(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z970,(R u98 Z1936 98),Z2912,(R Z3959 u60 60)⟩,⟨Z1167,Z2117,Z3456,Z4079⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
