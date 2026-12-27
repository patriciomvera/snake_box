import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2456165 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 103916399665309) (lf 141303956283577) (lf 141838208024582)) (node (lf 117108257235091) (lf 43985767317518) (lf 128655075131446) (lf 117108257235091)) (node (lf 56628540137479) (lf 136903762026649) (lf 56628540137479) (lf 56628540137479)) (node (lf 1089973376486105234) (lf 127008761233574) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 11342651529) (lf 6912860231) (lf 17249018081) (lf 11342651529)) (node (lf 48930482233367) (lf 6510223437) (lf 48930482233367) (lf 48930482233367)) (node (lf 15637749897) (lf 6510321749) (lf 15637749897) (lf 15637749897)) (node (lf 30790016974886) (lf 129207851638955) (lf 30790016974886) (lf 30790016974886))) (node (node (lf 10537246859) (lf 13490512009) (lf 3350935) (lf 10537246859)) (node (lf 102814874558603) (lf 7852466261) (lf 102814874558603) (lf 102814874558603)) (node (lf 15906218155) (lf 123710025179345) (lf 15906218155) (lf 15906218155)) (node (lf 3825639449) (lf 1990771) (lf 3825639449) (lf 3825639449))) (node (node (lf 87970460827784) (lf 5436448843) (lf 1245208) (lf 87970460827784)) (node (lf 8117414157133615890572) (lf 5906251798) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 63225878470707) (lf 15705358563) (lf 63225878470707) (lf 63225878470707)) (node (lf 32989308665882) (lf 7852679253) (lf 32989308665882) (lf 32989308665882)))) (node (node (node (lf 9799024774) (lf 499769) (lf 1153058410180968664) (lf 9799024774)) (node (lf 1237015) (lf 113813078204559) (lf 123159127523406) (lf 1237015)) (node (lf 15503532199) (lf 136903761928345) (lf 15503532199) (lf 15503532199)) (node (lf 12416622771) (lf 1621361843598311496) (lf 12416622771) (lf 12416622771))) (node (node (lf 1812062219) (lf 127007083520135) (lf 3293443) (lf 1812062219)) (node (lf 119309428007049) (lf 123709085573321) (lf 119309428007049) (lf 119309428007049)) (node (lf 12550774955) (lf 123709890863261) (lf 12550774955) (lf 12550774955)) (node (lf 101717107957911) (lf 1062978719843958954) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 918828892453707914) (lf 15638143177) (lf 3162439) (lf 918828892453707914)) (node (lf 102264984453258) (lf 14832804051) (lf 102264984453258) (lf 102264984453258)) (node (lf 1062952877763674252) (lf 9445746397716005191888) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 136901614297269) (lf 63228495937586) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 114359947853960) (lf 7315628109) (lf 1277980) (lf 114359947853960)) (node (lf 6509830169) (lf 6510288981) (lf 6509830169) (lf 6509830169)) (node (lf 102816619602099) (lf 57181517660230) (lf 102816619602099) (lf 102816619602099)) (node (lf 102816351084699) (lf 136905641320661) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 10134610055) (lf 4026990624) (lf 1153058409375531192) (lf 10134610055)) (node (lf 3691175943) (lf 936862535504150670) (lf 136354475212896) (lf 3691175943)) (node (lf 15503646887) (lf 5503533082) (lf 15503646887) (lf 15503646887)) (node (lf 12685090997) (lf 128108541313192) (lf 12685090997) (lf 12685090997))) (node (node (lf 11476770955) (lf 126457663250566) (lf 3326241) (lf 11476770955)) (node (lf 7969822186296669536392) (lf 15101206729) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 129205167038635) (lf 1843297) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352135830) (lf 893005) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1171591) (lf 5302231115) (lf 3309923) (lf 1171591)) (node (lf 3394471143134332141588) (lf 16443449557) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 11409866894) (lf 9445746397715736690848) (lf 11409866894) (lf 11409866894)) (node (lf 136901614280857) (lf 134156727894226) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 14161191059) (lf 13758980237) (lf 1523770) (lf 14161191059)) (node (lf 15100813469) (lf 8120967257) (lf 15100813469) (lf 15100813469)) (node (lf 133603213615283) (lf 128108608643271) (lf 133603213615283) (lf 133603213615283)) (node (lf 102816283967642) (lf 134706416484532) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 13355901063) (lf 1745101) (lf 7785381948) (lf 13355901063)) (node (lf 100065759912082) (lf 1712209) (lf 100065759912082) (lf 100065759912082)) (node (lf 12416524455) (lf 794717) (lf 12416524455) (lf 12416524455)) (node (lf 16443220149) (lf 59380809351210) (lf 16443220149) (lf 16443220149))) (node (node (lf 13624270987) (lf 7047159881) (lf 3326245) (lf 13624270987)) (node (lf 3959660571) (lf 133604958691475) (lf 3959660571) (lf 3959660571)) (node (lf 15771984011) (lf 53332488618016) (lf 15771984011) (lf 15771984011)) (node (lf 3825655861) (lf 15906472108) (lf 3825655861) (lf 3825655861))) (node (node (lf 14026924173) (lf 129206509478091) (lf 3342709) (lf 14026924173)) (node (lf 8117288054694580748428) (lf 9003002018649834406036) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1466419) (lf 194620672491619) (lf 1466419) (lf 1466419)) (node (lf 1116994424494424216) (lf 133605831098546) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 12013756563) (lf 15906611405) (lf 1917034) (lf 12013756563)) (node (lf 1482921) (lf 8120901657) (lf 1482921) (lf 1482921)) (node (lf 133602945163411) (lf 127558852821190) (lf 133602945163411) (lf 133602945163411)) (node (lf 4094124085) (lf 66528238960728) (lf 4094124085) (lf 4094124085))))) (node (node (node (node (lf 1138823) (lf 103916399599773) (lf 136905641238745) (lf 1138823)) (node (lf 99516339658901) (lf 43985767284750) (lf 136351656640566) (lf 99516339658901)) (node (lf 161635054706694) (lf 136904298930377) (lf 161635054706694) (lf 161635054706694)) (node (lf 3825639445) (lf 1908841) (lf 3825639445) (lf 3825639445))) (node (node (lf 13490135177) (lf 5302181895) (lf 17249009888) (lf 13490135177)) (node (lf 48932092846103) (lf 6510223433) (lf 48932092846103) (lf 48932092846103)) (node (lf 1044936279962468488) (lf 6510321741) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 30790016974870) (lf 129758144512202) (lf 30790016974870) (lf 30790016974870))) (node (node (lf 11610988683) (lf 14564335817) (lf 3178821) (lf 11610988683)) (node (lf 85772310036618) (lf 5973385237) (lf 85772310036618) (lf 85772310036618)) (node (lf 12684992653) (lf 123710025179297) (lf 12684992653) (lf 12684992653)) (node (lf 8120639541) (lf 64329148424243) (lf 8120639541) (lf 8120639541))) (node (node (lf 114358739894408) (lf 6241755211) (lf 102264782405656) (lf 114358739894408)) (node (lf 1318945) (lf 5906153494) (lf 1318945) (lf 1318945)) (node (lf 63225610002451) (lf 16242229475) (lf 63225610002451) (lf 63225610002451)) (node (lf 32989308600346) (lf 8121131093) (lf 32989308600346) (lf 32989308600346)))) (node (node (node (lf 2617434119) (lf 4094107681) (lf 1153058410180968632) (lf 2617434119)) (node (lf 1677910035) (lf 122609439694991) (lf 136353267253326) (lf 1677910035)) (node (lf 100616656707719) (lf 6174687306) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685058227) (lf 136904835915977) (lf 12685058227) (lf 12685058227))) (node (node (lf 2885902347) (lf 127007486173319) (lf 3326211) (lf 2885902347)) (node (lf 6789122479188201341064) (lf 14027448521) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11611234443) (lf 121510263619740) (lf 11611234443) (lf 11611234443)) (node (lf 101717107859607) (lf 129207784521898) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 1171471) (lf 15638012041) (lf 3211591) (lf 1171471)) (node (lf 1286173) (lf 16443416787) (lf 1286173) (lf 1286173)) (node (lf 11476983951) (lf 8302034753247350751392) (lf 11476983951) (lf 11476983951)) (node (lf 101717107875993) (lf 134706483716275) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1204243) (lf 14027432139) (lf 102265050841116) (lf 1204243)) (node (lf 1297089471455658008) (lf 8120901717) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 100617462112403) (lf 57181517660198) (lf 100617462112403) (lf 100617462112403)) (node (lf 103366643826858) (lf 136905641320629) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 11208351879) (lf 178126521466952) (lf 7852630109) (lf 11208351879)) (node (lf 100615582834835) (lf 999913480378728590) (lf 128658296356966) (lf 100615582834835)) (node (lf 15503515783) (lf 1810525) (lf 15503515783) (lf 15503515783)) (node (lf 12416622741) (lf 136355079848104) (lf 12416622741) (lf 12416622741))) (node (node (lf 13624254603) (lf 1646665) (lf 3178789) (lf 13624254603)) (node (lf 7969822190145161576584) (lf 1728595) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 129204227498123) (lf 53332555800609) (lf 129204227498123) (lf 129204227498123)) (node (lf 101167352037526) (lf 130307900154029) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1695887) (lf 7181279307) (lf 3342691) (lf 1695887)) (node (lf 3394471143134332141580) (lf 16443482325) (lf 3394471143134332141580) (lf 3394471143134332141580)) (node (lf 1392782) (lf 9445746396616225063072) (lf 1392782) (lf 1392782)) (node (lf 136901614182553) (lf 134156727894194) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 10403111059) (lf 14832771277) (lf 1687630) (lf 10403111059)) (node (lf 15100813465) (lf 6510288921) (lf 15100813465) (lf 15100813465)) (node (lf 133602810945683) (lf 128108608643239) (lf 133602810945683) (lf 133602810945683)) (node (lf 1548349) (lf 136355885252788) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13356032135) (lf 14228750536) (lf 7248511036) (lf 13356032135)) (node (lf 100065759912070) (lf 5436465229) (lf 100065759912070) (lf 100065759912070)) (node (lf 15637749927) (lf 761941) (lf 15637749927) (lf 15637749927)) (node (lf 16443154581) (lf 59380809154602) (lf 16443154581) (lf 16443154581))) (node (node (lf 11476885643) (lf 14027399367) (lf 3162407) (lf 11476885643)) (node (lf 3959644179) (lf 14228807826) (lf 3959644179) (lf 3959644179)) (node (lf 129205167022219) (lf 53332220182560) (lf 129205167022219) (lf 129205167022219)) (node (lf 3825655833) (lf 893033) (lf 3825655833) (lf 3825655833))) (node (node (lf 10805698697) (lf 129206509461643) (lf 3252619) (lf 10805698697)) (node (lf 8117414157133615939732) (lf 5973368903) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 32439284441139) (lf 194621209362531) (lf 32439284441139) (lf 32439284441139)) (node (lf 1531963) (lf 2007157) (lf 1531963) (lf 1531963))) (node (node (lf 14161240211) (lf 15906480269) (lf 1982578) (lf 14161240211)) (node (lf 1482925) (lf 66526963769369) (lf 1482925) (lf 1482925)) (node (lf 133603213598867) (lf 127558852821158) (lf 133603213598867) (lf 133603213598867)) (node (lf 4094124061) (lf 66528238960696) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 1204359) (lf 103916332548268) (lf 136905641238713) (lf 1204359)) (node (lf 117108525703317) (lf 43435675926542) (lf 123157785346106) (lf 117108525703317)) (node (lf 12282306727) (lf 123709622395033) (lf 12282306727) (lf 12282306727)) (node (lf 7852204085) (lf 8121032807) (lf 7852204085) (lf 7852204085))) (node (node (lf 13490266249) (lf 12027736546106405347334) (lf 3162371) (lf 13490266249)) (node (lf 48932092911641) (lf 123709085573325) (lf 48932092911641) (lf 48932092911641)) (node (lf 1400875) (lf 6510321693) (lf 1400875) (lf 1400875)) (node (lf 30790016876566) (lf 129758144512170) (lf 30790016876566) (lf 30790016876566))) (node (node (lf 11611119757) (lf 15638077641) (lf 3293509) (lf 11611119757)) (node (lf 102265051635858) (lf 7852499029) (lf 102265051635858) (lf 102265051635858)) (node (lf 15906349229) (lf 123710025113761) (lf 15906349229) (lf 15906349229)) (node (lf 8120639513) (lf 63779392733266) (lf 8120639513) (lf 8120639513))) (node (node (lf 114359947870348) (lf 6241787981) (lf 113259898847256) (lf 114359947870348)) (node (lf 2214830105) (lf 5503500310) (lf 2214830105) (lf 2214830105)) (node (lf 63225878437907) (lf 16242262243) (lf 63225878437907) (lf 63225878437907)) (node (lf 32438948806682) (lf 8121131061) (lf 32438948806682) (lf 32438948806682)))) (node (node (node (lf 4764917767) (lf 499745) (lf 1153058410180837560) (lf 4764917767)) (node (lf 1677910023) (lf 122609439662223) (lf 126458870415456) (lf 1677910023)) (node (lf 127005875314855) (lf 6174687258) (lf 127005875314855) (lf 127005875314855)) (node (lf 12148170901) (lf 136904835915945) (lf 12148170901) (lf 12148170901))) (node (node (lf 5033517067) (lf 113263121064070) (lf 3350935) (lf 5033517067)) (node (lf 7969714099905612644488) (lf 15101206735) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15772000427) (lf 15101321423) (lf 15772000427) (lf 15772000427)) (node (lf 100617327796375) (lf 1941613) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 1171595) (lf 8560262142083443769480) (lf 3318163) (lf 1171595)) (node (lf 33537319477275) (lf 14295916693) (lf 33537319477275) (lf 33537319477275)) (node (lf 11409866894) (lf 9445746397716005191840) (lf 11409866894) (lf 11409866894)) (node (lf 136901614297257) (lf 134706483585203) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 10403094675) (lf 14832738507) (lf 123155772080156) (lf 10403094675)) (node (lf 10805813401) (lf 5973385241) (lf 10805813401) (lf 10805813401)) (node (lf 133602945179827) (lf 57181517430822) (lf 133602945179827) (lf 133602945179827)) (node (lf 103366643826842) (lf 134706483601589) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 13355835527) (lf 1679561) (lf 7785513052) (lf 13355835527)) (node (lf 100615582834823) (lf 999913480378695822) (lf 100615582834823) (lf 100615582834823)) (node (lf 127005875298439) (lf 6510321749) (lf 127005875298439) (lf 127005875298439)) (node (lf 16443187381) (lf 1925227) (lf 16443187381) (lf 16443187381))) (node (node (lf 10403045515) (lf 5436416071) (lf 3227941) (lf 10403045515)) (node (lf 7969822190145161560200) (lf 696403) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550758539) (lf 53332488683600) (lf 12550758539) (lf 12550758539)) (node (lf 100617260679318) (lf 15906717900) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 13892706443) (lf 7181295691) (lf 3342697) (lf 13892706443)) (node (lf 121508719730829) (lf 14832803989) (lf 121508719730829) (lf 121508719730829)) (node (lf 1360014) (lf 1859683) (lf 1360014) (lf 1360014)) (node (lf 833265998702641304) (lf 134156727763122) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 12013723795) (lf 15906513101) (lf 1835104) (lf 12013723795)) (node (lf 2392116) (lf 8120901705) (lf 2392116) (lf 2392116)) (node (lf 102816619585683) (lf 128108608413863) (lf 102816619585683) (lf 102816619585683)) (node (lf 4094124085) (lf 2039929) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 7305658333200028598407) (lf 1630279) (lf 2105567) (lf 7305658333200028598407)) (node (lf 100065692762246) (lf 5436465225) (lf 100065692762246) (lf 100065692762246)) (node (lf 12416524425) (lf 761933) (lf 12416524425) (lf 12416524425)) (node (lf 9002857885867424759956) (lf 58830449360938) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 13624369291) (lf 14564270279) (lf 3244331) (lf 13624369291)) (node (lf 3959644171) (lf 16242073746) (lf 3959644171) (lf 3959644171)) (node (lf 1053944578930204810) (lf 123710025212121) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8120639543) (lf 893009) (lf 8120639543) (lf 8120639543))) (node (node (lf 14026924169) (lf 113263389532298) (lf 3187075) (lf 14026924169)) (node (lf 8117414157133615939724) (lf 5973368855) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 63225610018867) (lf 194621209395299) (lf 63225610018867) (lf 63225610018867)) (node (lf 33539064422427) (lf 8121131123) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 14161436819) (lf 1695823) (lf 2031736) (lf 14161436819)) (node (lf 12081004712) (lf 136904298930389) (lf 12081004712) (lf 12081004712)) (node (lf 837769598330101906) (lf 1044962122311188646) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 499765) (lf 66528238829624) (lf 499765) (lf 499765))))) (node (node (node (node (lf 1204363) (lf 103915929829532) (lf 141303956185273) (lf 1204363)) (node (lf 954862087250813074) (lf 114912858300559) (lf 128655343566906) (lf 954862087250813074)) (node (lf 11342766215) (lf 136904298930329) (lf 11342766215) (lf 11342766215)) (node (lf 7852236853) (lf 8121032777) (lf 7852236853) (lf 7852236853))) (node (node (lf 900812294652502150) (lf 127007486189767) (lf 3195139) (lf 900812294652502150)) (node (lf 119307280490633) (lf 14027448525) (lf 119307280490633) (lf 119307280490633)) (node (lf 163834346430474) (lf 123709890928797) (lf 163834346430474) (lf 163834346430474)) (node (lf 101717107957927) (lf 129758144315562) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 13758603405) (lf 14027399305) (lf 3342661) (lf 13758603405)) (node (lf 102265051635850) (lf 14564368595) (lf 102265051635850) (lf 102265051635850)) (node (lf 15906218125) (lf 141302345474257) (lf 15906218125) (lf 15906218125)) (node (lf 101717107974297) (lf 63779392602162) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 114359947870344) (lf 5436448781) (lf 123155503644696) (lf 114359947870344)) (node (lf 6509830173) (lf 1777753) (lf 6509830173) (lf 6509830173)) (node (lf 11289920813158069854226) (lf 1892455) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 103916399648939) (lf 13724918087124272185396) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 9597689991) (lf 466977) (lf 1121530463204868280) (lf 9597689991)) (node (lf 3691192343) (lf 999913480378728646) (lf 128657893703776) (lf 3691192343)) (node (lf 12282290311) (lf 6174621722) (lf 12282290311) (lf 12282290311)) (node (lf 16443154611) (lf 136904835670185) (lf 16443154611) (lf 16443154611))) (node (node (lf 10403029131) (lf 126457260597382) (lf 3293473) (lf 10403029131)) (node (lf 7969822190145161576596) (lf 15101206733) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102815948431499) (lf 15034212558) (lf 102815948431499) (lf 102815948431499)) (node (lf 101167352135846) (lf 893035) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13892706443) (lf 1663051) (lf 3162467) (lf 13892706443)) (node (lf 51129505521691) (lf 14832836821) (lf 51129505521691) (lf 51129505521691)) (node (lf 1392806) (lf 9445746397716005126304) (lf 1392806) (lf 1392806)) (node (lf 136901614297241) (lf 133605898215603) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 12013707411) (lf 15906480331) (lf 1490998) (lf 12013707411)) (node (lf 123705863938201) (lf 6510288969) (lf 123705863938201) (lf 123705863938201)) (node (lf 102816485367955) (lf 56631426072614) (lf 102816485367955) (lf 102816485367955)) (node (lf 103366643761306) (lf 136905641074869) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 11208417415) (lf 1745097) (lf 7785513020) (lf 11208417415)) (node (lf 83573018345606) (lf 999912930287337614) (lf 83573018345606) (lf 83573018345606)) (node (lf 1035927981128999046) (lf 6510321741) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12685058197) (lf 59380809351242) (lf 12685058197) (lf 12685058197))) (node (node (lf 11476787339) (lf 5973352521) (lf 3309861) (lf 11476787339)) (node (lf 1269787) (lf 942163) (lf 1269787) (lf 1269787)) (node (lf 15772115115) (lf 53332488683552) (lf 15772115115) (lf 15772115115)) (node (lf 1515577) (lf 15906717868) (lf 1515577) (lf 1515577))) (node (node (lf 13892706439) (lf 5302214667) (lf 3309941) (lf 13892706439)) (node (lf 6936696433977169445004) (lf 16443416725) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11409866894) (lf 63229100089443) (lf 11409866894) (lf 11409866894)) (node (lf 1116994424628740264) (lf 1099011914909499570) (lf 1116994424628740264) (lf 1116994424628740264))) (node (node (lf 14161207443) (lf 14027432077) (lf 1884262) (lf 14161207443)) (node (lf 1417385) (lf 5973286937) (lf 1417385) (lf 1417385)) (node (lf 133603213631667) (lf 127008828350631) (lf 133603213631667) (lf 133603213631667)) (node (lf 499771) (lf 66528306077753) (lf 499771) (lf 499771)))) (node (node (node (lf 10268778631) (lf 5302198343) (lf 2097374) (lf 10268778631)) (node (lf 1253401) (lf 6510223439) (lf 1253401) (lf 1253401)) (node (lf 15637881001) (lf 761885) (lf 15637881001) (lf 15637881001)) (node (lf 1499191) (lf 130307900137643) (lf 1499191) (lf 1499191))) (node (node (lf 13624500363) (lf 15638012103) (lf 3162419) (lf 13624500363)) (node (lf 102814874558611) (lf 1744981) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684992683) (lf 123710025212113) (lf 12684992683) (lf 12684992683)) (node (lf 66524279136281) (lf 7248609360) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 14026907785) (lf 128656552321162) (lf 3219847) (lf 14026907785)) (node (lf 8117414155484147122316) (lf 5906251846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 32439284424723) (lf 133606435250403) (lf 32439284424723) (lf 32439284424723)) (node (lf 32989308665898) (lf 66528306159669) (lf 32989308665898) (lf 32989308665898))) (node (node (lf 86321931657363) (lf 43985767317574) (lf 123157516910646) (lf 86321931657363)) (node (lf 1368103) (lf 123709622493337) (lf 1368103) (lf 1368103)) (node (lf 1089971177462849682) (lf 127558852591782) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 499741) (lf 66527433523256) (lf 499741) (lf 499741))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86a24ac29f04fd 0x8ec14944978486 0x1cc0f64499852e 0x127615382928937) (w 0xfe224fc35f06f1 0x4640d844a1870a 0x46c1c944a3836a 0xa9c155821a894b)) (q (w 0x24c0bc81b0854f 0x129e09b81568557 0x12a604a810f0365 0x11c2255c17703d5) (w 0x5ec00444ad826e 0x12c61568294895f 0x117421f44b3883a 0x59e07a81670866))) (q (q (w 0x5f221fc19507e5 0x4441bd44b58312 0x12e60778474896f 0x10e4109842d088d) (w 0x12f6088814e8977 0x31606380070189 0x782063c2a50435 0x1cc04e42a582b2)) (q (w 0x13060958152897f 0x11f2261c1110369 0x131e23a84c585e2 0x84a264c11b01f9) (w 0x10b421c44cb8886 0x60c223842d81ea 0xfac26441838426 0x53a21cc40d0822)))) (q (q (q (w 0x4dc1d344c9826e 0x133e1af83a4899b 0x55a268c11102a9 0xe141b644d38222) (w 0x135e1ab847889ab 0xd5c24744d988f6 0x137609a815289b7 0x5d40d844df80aa)) (q (w 0xc7c23644e18126 0x4fc0a283a689c7 0xc401b806089cb 0x3dc07d81d689cf) (w 0x13a61d7841a83af 0x13ae0c4819103d9 0x1092276c12902a5 0x4219842588ba))) (q (q (w 0xf7423e44ef81ea 0x13ce07f836e89e3 0xf1a27ac23b045d 0x13d414944f787ba) (w 0xebc20b44f5852e 0x13ee1d7841489f3 0x106227ec3af072d 0xf41d544ff87ba)) (q (w 0x7fc20c45018076 0xdc01c83aa8a07 0x141e1c283fe8a0b 0x54a284c13702a5) (w 0x5840f0450b827e 0x143e0ac81a08a1b 0x48e120823f0245 0x86a120c2cf0435))))) (q (q (q (q (w 0x3dc0ec45118606 0x10440ca83f08a27 0xbe41fe45158812 0x14661ed84088a2f) (w 0x1024206811f0721 0x31e15480c68a37 0x84c00084250885 0x56c0af84ee8553)) (q (w 0x10960cc83f282bf 0x7c2221c1770369 0x12ec07a44ef82ee 0x96012821a8977) (w 0xf4228ec23d0459 0x47c206451f85a6 0x5dc1ec45218812 0x14960b581b08a47))) (q (q (w 0xaa2293c3190615 0x842294c25104ae 0xbfc10d452b83fe 0xbf4288452d860a) (w 0x63c0cc81ea8a23 0x19400780268a5f 0x7141ff453180d2 0x10dc07a4533870a)) (q (w 0x14d60bb83d2886f 0xf441ec818f07e5 0x14e61c283688a6f 0xb8a29dc29f0675) (w 0xc9419b453d8442 0x150618c83368a7f 0x106a223c4470425 0x4ec257454383ee)))) (q (q (q (w 0x151e18f84148a8b 0xa3a2a4c423083d 0x7822a5c293002a 0x152c117454d83f6) (w 0x8bc148428f851e 0x153e18c85428a97 0x77a2a8c421083d 0x88416f455383ee)) (q (w 0x155e03b81b08aab 0xe341bd81190821 0xfac0b683d28ab3 0xdec00d822c8ab7) (w 0xe022afc3790abb 0x12941c045618456 0x6640f644a586f2 0x159614f83348ac7))) (q (q (w 0x10622b3c11b0721 0x5b41ea456987b6 0x1114109456b87d6 0x11161c183688427) (w 0xe941d1803f04b9 0xec418e84148adb 0x125611084948adf 0x6ba2b8c38307f1)) (q (w 0x10922b9c1b1002e 0x10a4000457585a6 0x10ae21580008853 0x3d2000c4270001) (w 0x10d407a44278866 0x10ce22e844e81eb 0x10ea21ac45d0891 0x117c000443b88ba)))))) (q (q (q (q (q (w 0x3d622d80f48003 0x10a2217c44d085d 0x11341094429889a 0x10c622084308427) (w 0x84a215c4410855 0xaea220c2f505d6 0x2e42a6444980fa 0x113e22483d2889b)) (q (w 0x147a22dc13f040d 0xb2c1ec445d8592 0xfdc108445f87a6 0x7ec18f841a87ef) (w 0x88c10f82a88a3f 0x15de1c384ba8a9b 0xca415780f1069d 0x15ee15983d48af3))) (q (q (w 0x15f62058373035d 0xc2a2bfc2b70619 0x8bc14a458184aa 0xc322c1c0390006) (w 0xf0e20c844d0786 0xeac226c1410771 0x161e00980088b0b 0x14a22c4c1bf07f9)) (q (w 0xf6c1e2458b843e 0x163e1d884ba8b1b 0x10322c8c3af077d 0x2e41e1459387b6) (w 0x8542b643c3863e 0x165e1af85368b2b 0x6ca2ccc35f0745 0x98c13f459b821a)))) (q (q (q (w 0x98c1cb459d84ca 0x10b422a426384d2 0xe0411f837a84d3 0x1664136856c88ab) (w 0x3040f7459f86be 0x168e1dd83fa8b43 0x16961f283e30b1d 0xaea2d3c41b0832)) (q (w 0xee22d4c25d000e 0x16ae1d583a30262 0xec614d83b1077d 0x11622d6c177035d) (w 0x9e422645af885a 0x49a226c3a30756 0x60207ac0f5087a 0x49e0da81b30312))) (q (q (w 0x10f60db82e70819 0xc8619082e90669 0x16c61bc823d0abd 0x16ce18483010435) (w 0x9ce1678273092d 0x5fa167c1f70421 0x125e0f581ef00f2 0x16d610b82450a29)) (q (w 0x10422dbc1c90819 0x8405945b9839a 0x3e41f840b383a6 0xa7c2c845bb8722) (w 0x16fe00c851c8b7b 0x16da2e0c2b70aa9 0x73c20645b787d6 0x17160bb81ec8b87))))) (q (q (q (q (w 0x171e1f5817107a9 0xf422e4c1fd0859 0x7ec1e1444f889e 0x172e03a81ec8787) (w 0x8922e6c18f0ac5 0x3617082df001a 0xf9a112c2b90435 0x90222bc21308ae)) (q (w 0xa8c25d424184da 0x16bc1f345cf8542 0x61c16084568b5f 0xb061f483d0830f) (w 0x61e20d81870829 0x68c0d080910205 0x127612c849c8ba3 0x10422e9c17b03e1))) (q (q (w 0x86a2eac38d03a6 0xadc17045d784ea 0x176e15b83108bb3 0x7b22eec2b705bd) (w 0xd7c25245df895e 0xfcc07d83b88bc3 0x5c03b80088bc7 0x55408983608bcb)) (q (w 0xb0c0c145e7826e 0x34606980d104ce 0x1502069c13703e1 0xd7c1d5418385f6) (w 0xb0e1c3858e84cf 0x7f410881850831 0xca4193821a83fb 0x7d40e0821085f7)))) (q (q (q (w 0x7bc0c581f08bd3 0xb4416383d08bd7 0x17be02881548bdb 0xaea2f8c13703dd) (w 0x4241bd42c7858e 0x17d6135825e8be7 0x9722fbc01702a9 0x17e61d583a504de)) (q (w 0x7b22fdc2ad069d 0x15e429645fd82f6 0x37403680e08bff 0x48412585308c03) (w 0x46c08b412180d2 0x16641af85848497 0x5c41f583d28b0b 0x1816084814e8c07))) (q (q (w 0x181e0f7807903d5 0x11a2304c0ff02a1 0x16ec28d460b83f6 0x3fc0aa45bb8a2a) (w 0x183e03a80088c1b 0xf641e8818f02f9 0x17d62fa82948c23 0x54a0a6c10f0299)) (q (w 0x43c0aa46138272 0x185e08881b28c2b 0xf1a30cc3910815 0x5840d0461b82c2) (w 0x4c00a83808c3b 0x188603b83d48c3f 0x7e60ad81f903bd 0xeaa11ec23d045d))))))) (q (q (q (q (q (q (w 0x11b2137c3a504de 0x17b4227446d83fe 0x189608981548c47 0x187c0a946278c3e) (w 0xeac0f7803d0012 0x4c428d83a5028a 0x12d4290818901fa 0x188c1e9807d081a)) (q (w 0x85c227462387a2 0xd42c346238c46 0x181c2c3c153029e 0x18ae094862983de) (w 0xe141fd462d81fa 0xf4c22f843e87f7 0x7c409f81ec8c5f 0x18ce22a822c8c63))) (q (q (w 0x7aa31ac35f0701 0x1ec1ea46378322 0x18ee08c814e8c73 0xd6a31bc1890c6d) (w 0x9fa229c42d08a6 0x9dc024463d84aa 0x17e231fc06100ce 0x4dc1d54641826e)) (q (w 0x15ee1ed857a8c87 0xcae10a82170655 0x18ea271c31909c5 0x18e42fe4645826e) (w 0x191e1d784788c73 0x3f4324c1070bdd 0x4a409a80090c97 0x14402680088c9b)))) (q (q (q (w 0x1934328c1530c9f 0xabc158821a8c9b 0x17de00885f68ca7 0x6cc0d786558c1e) (w 0x18ae0a2862a8caf 0x102c20682490acd 0x85c2b384108493 0x159e12483f105a2)) (q (w 0x19661d2803f0745 0x664297803b03d9 0xdc09e465b831e 0x954140465d82aa) (w 0x198612a830e8cbf 0xfac331c10901f9 0x17ca332c35f07a2 0x19a607e8667871a))) (q (q (w 0x113a335c35f07d6 0x96c2c2835f0432 0x19ac1e9807d0012 0x892335c22b06be) (w 0x4cc2cc800904b2 0x89c115866b0282 0x86c15c8008844b 0x8941d5826f04b6)) (q (w 0x896113822b06be 0x199407e838d06f5 0x86c12c85990766 0x8941e883e907d6) (w 0x11a2112c22706be 0x66403d80df0a8e 0x1c422783db07e6 0x9e413d85370576))))) (q (q (q (q (w 0x86412c8599075a 0x4e41d5407186be 0xae400483b384b6 0x37c234454786be) (w 0xee428f8147028a 0x4240aa451f875a 0x147c267812d01fa 0x24257807908e2)) (q (w 0xb5c2c2828904b6 0x117c2a383d107da 0x894038821b08ba 0x1c61af822b044e) (w 0x97410c84490a6d 0x8961af8071007e 0x3f2224c0df0c15 0x1415d451f825a))) (q (q (w 0x117c2ca8547845a 0xd7c1cf822507b2 0x16a429b422580e2 0x8941378071042e) (w 0xc116459586be 0x894137859504ba 0x14da112c07106be 0x16122cac35f0a8e)) (q (w 0x89403885950432 0x162617c85888b2b 0x1654305c2150b09 0x16a42c24225844a) (w 0x8941f48071042a 0x8941f480710a8e 0x8941af86688b2b 0x19a60d9817c8ccb)))) (q (q (q (w 0x86c137812d0cc9 0xd7c11283eb07d2 0x105c18984488cd7 0xeb40a38145082a) (w 0x19941af812d074a 0x12bc03c806f08e2 0xf6433582290012 0xd7c1ed83eb0b2a)) (q (w 0x6c0aa4225844a 0xf4c03e80090c3e 0x8961af822507a2 0x4cc114c50502a5) (w 0x11c2099c35f044a 0x9bc09285450aa6 0x56409986590772 0x4ce112800306be))) (q (q (w 0x1c41d5826f0b51 0xd7c099845f07b2 0xe4a038c2250272 0x44c00441338c16) (w 0x8961e883d300fa 0x3f4099844987d6 0xe0408d8141073e 0x4e4038849f06be)) (q (w 0x11a425c80da8267 0xc2c05c83130632 0x1ec2c484610622 0x11bc08984ad0012) (w 0x14dc15985e50362 0x63c0cc81950336 0x89423e83db07da 0x1c41af83810892)))))) (q (q (q (q (q (w 0x4cc2cc824f0272 0xd7c1c0811b0a3e 0x5f2099c071093e 0x66e07d81110c56) (w 0xe4c10b83f307a6 0x1c424f83810236 0xe9413783b901f6 0x117a112c35f0266)) (q (w 0x8941c5821b0336 0x1c41c0849f0772 0xd7c099826f074a 0x85c1f485e08337) (w 0x14dc1c5821a844b 0x127c03e83d1044a 0xd7c099826f00e2 0xe2c2f1419b8336))) (q (q (w 0x66c1e9845f0436 0x127c09983a504de 0xa4a038c35f00e2 0x4ce19682ad00a6) (w 0xe4a0cdc35706dd 0x63c0d74225848a 0x112601b814e87db 0x6cc0d780750301)) (q (w 0x112622481548973 0x55228fc07108f5 0x97c24c45378236 0x198c1b04545842a) (w 0x14be09b852e8b13 0x2d2024c0330091 0x1404d45958106 0x5ec31c40998132)))) (q (q (q (w 0x117c1f983d28137 0x182e08781268b53 0x157624f835f0ab9 0xdaa315c53701f9) (w 0xdd4125463986ae 0x9ac12e424b8036 0xdec22a83928cb3 0x19ae22e844e8ccb)) (q (w 0x22134c2690711 0x19b602b838980aa 0x19be1d2826f0771 0x13d2319c6330701) (w 0xe72338c00304b6 0x14c031467384aa 0x19d60bb862e80c7 0x16b42d4810d06c1))) (q (q (w 0xadc1e2467782ee 0x19ee0b480fc8cf3 0x181c0f7803d0185 0x19fe09b86288cfb) (w 0x13a2340c01b0529 0xf5423d468383fe 0x15a62b4840c8d0b 0x5dc2d680170361)) (q (w 0x1a26094814e8d0f 0x6ca345c0510011 0x142a346c0130022 0x1a3e0f581f1006a) (w 0x129a348c07303e1 0x1a340aa46938a0a 0x4440d74695821e 0xc342bd84188d2f))))) (q (q (q (q (w 0x1a6611084728af7 0x11ec34dc07108f1 0xb0c17a83f88d3b 0x18ec07e42c38b1e) (w 0x73407e43f98c6e 0x158c29a458f8392 0x72c08281b28ac7 0x181e09486068d3f)) (q (w 0x11a20b5c16b035d 0x93c1cd46a18172 0x19d420085348d47 0x5e431081b08d4b) (w 0x188630786208d4f 0x2213dc27b0771 0x5c0cc865b0936 0x63c0ca81af0362))) (q (q (w 0x186e15b861a8937 0xa0411082550925 0x1c0be42818506 0x196e0bb83d48927) (w 0x144a354c2210505 0x51c032451381f6 0x41e08381548d57 0x54c14981250d45)) (q (w 0x16ba351c41d00a6 0xf0425c45af830a 0xf741f284528d5b 0x1586089856088a7) (w 0x1992357c387088d 0x1a3a358c37b0a6e 0x54307468f826a 0x14dc2248617035e)))) (q (q (q (w 0x4441c08665023e 0x4940fc44b7896e 0x99613283be83f3 0x40a2d1c5a3082d) (w 0x184a081c4270876 0x13426e46b38a0a 0x130602684c089bb 0x4e435ac05502a5)) (q (w 0x1ae630f86328d6f 0x103235dc05702a9 0xd7c33346bd860e 0xcb415683508d7f) (w 0x17fe19685ff0d83 0xd441a683270ca5 0xaea361c5790a5a 0x1812362c3d908be))) (q (q (w 0x194c1a846c78cba 0x10ee21d84268d93 0xd341a782ff0ca5 0x31c28883508d97) (w 0x1442063c3270652 0x1b361a783510652 0x18ca367c6270c65 0x112432a46d186be)) (q (w 0x19560888617035e 0xf2232bc4490cad 0x8c05846d386ae 0xdb607f836c8dab) (w 0x6ba36bc3570739 0x12e236cc18b0322 0x14441a646db820a 0x1b7e15785108dbb)))))))) (q (q (q (q (q (q (q (w 0x842365c0f30d95 0x4d42d046e1837a 0x7b422d81f08b43 0x1b8e025860c88b7) (w 0xa42312c0570c49 0xc6420c46e5843a 0xf341e786228dcf 0xf3e02b8156879b)) (q (w 0x1182374c38d06fd 0x4140aa408f811e 0x72c0e380fc8dd7 0x11ba376c67b0362) (w 0xc3a377c47d0dc2 0x98618b833904c2 0x30a097c12f03dd 0x4ba378c003000a))) (q (q (w 0x63c07e412f8406 0xc00280c88de7 0x1bde02380d88deb 0x2ba37cc08501b1) (w 0x72c2cd46fb8106 0x1bf605f80088b37 0x24c36246ff8182 0x4641bd47018362)) (q (w 0x24c0044703823e 0x7441f5840c8e0b 0x6f417883fe8e0f 0x80c10080fc8e13) (w 0xc0404280ae8e17 0x58415b83c88e1b 0x8140a180d88793 0x2ec05e84288e1f)))) (q (q (q (w 0x178610a85e08e23 0xf4a389c0170159 0x1c1238ac18b0332 0x118238bc1b10ae6) (w 0x1a6c23b40e981d2 0x12e636c84b88e33 0x35c06e82d5010d 0x1c6e008844285ab)) (q (w 0x14920c0c18f0301 0xbcc23145258126 0xed413a86aa88c7 0x91c01343b5876e) (w 0x9ea013c06100ca 0x3040974147828e 0x91e21086bc825f 0x188213dc1690ac5))) (q (q (w 0x3b42ff43b7800a 0x17fe21086cc8ac7 0x31a310c0ed0d85 0x3e433b40c7865a) (w 0x90e12185b48cef 0x3f2063c421018d 0x1a6423b45b58282 0x19be0a2866e8d33)) (q (w 0x22264c1050991 0x44433246ab82ea 0x19c602a86708d7b 0x1b6a361c12d02a5) (w 0x19740a746cd81f2 0x184e02686128cbb 0x7b236dc3310a91 0x3b4055471d8d56))))) (q (q (q (q (w 0x3b406b471f80fe 0x39e073846881af 0xd40a947218dfa 0xadc36947238076) (w 0x155e03e85568da7 0x1e603c807b07b1 0x11ca143c28704b9 0x1c82392c4790cc2)) (q (w 0x1aea060c0e70182 0x19d43434721821e 0x121e1d784868ceb 0xf5e16482d307ad) (w 0x1c9e239858108f1 0xe6c33081dd09d1 0xa942bd41dd875e 0x15a60db8568854b))) (q (q (w 0xa920eec25503b9 0x13f205cc1fb0172 0x3cc1a842a584aa 0x39c23a44fd8562) (w 0xa7e14f847281cf 0x14e423b47298672 0x5f425a85948e57 0x12d635081e082fb)) (q (w 0x39623080e508d1 0x16560b8812901f9 0x7b22efc5a10bbd 0x17ba2cac1ef0b2a) (w 0xec37e45ef8226 0x3f2396c4ab0b8a 0x424374472f8406 0x168437e85de8dd3)))) (q (q (q (w 0x1bf615284788bbf 0x22398c12f01f9 0x7cc3144733826a 0x9b426647358422) (w 0xb4c32d473784f2 0x49433942c98592 0x3a607484748e73 0x12aa39dc25508f1)) (q (w 0x6c239ec5c50076 0x1cfe07e867b0c6e 0x1cfc082863b0365 0x536008814c8e7f) (w 0x3f2047c08f08dd 0x18f23a0c44f07d6 0x18f623c84730d32 0xeaa3a1c013022d))) (q (q (w 0x75233ec1370cfa 0x6dc32a4745832a 0x10323a4c2110e8f 0xd921f6c1c907da) (w 0x17bc0a78633025a 0x13e02782948e97 0x1d360018007012d 0x2b2139c2730169)) (q (w 0x7dc2d3474f80ba 0x1d4e127844c8ea3 0x11c06c80a700d1 0x3cc2968352814f) (w 0xa1e13582868eab 0xe223abc28d02a9 0x5d43484389879e 0x5360a6809682eb)))))) (q (q (q (q (q (w 0x1a4622481a70d1d 0x107a2fac5f5052d 0x6c23acc3d50802 0x4441c0475b839a) (w 0x1d7e1ee85168ebb 0xcb432085a10cf9 0x50e0a180688cfb 0x3f2136c26d04b9)) (q (w 0x10340c88521027e 0x74c0e880fc8ec3 0x1d9615b82e48ec7 0x1d9e1d1826b0ad9) (w 0x1da60e681050cad 0x8ee2af823b06f1 0x8c05482fb06a5 0x2e2011c04500d2))) (q (q (w 0x1c5433140b9863e 0x19f401c86930a16 0xcb41af82670bf2 0xc7c2bd455f826e) (w 0x3fc1aa837a8af7 0x19f609b83a48cc7 0x1b12349c32d08e5 0x9542ed476b80f2)) (q (w 0x1dbe15b83c68edb 0x1dc60cc818b07a9 0x1dce0d985bf0821 0x1dd619e86f70a59) (w 0x2237bc3290ded 0x10423bbc5c700f6 0x7b23a2c4090e8a 0x1c560b887150ed6)))) (q (q (q (w 0x53a3b5c1450cfd 0x5fa3a1c1530e86 0xc1427e407d80fa 0xc1609b873482ff) (w 0x68a1e7c113079d 0x9541cd44fd811e 0xf6403c82ba8ef3 0x4dc1b0477b83da)) (q (w 0x1db423d477d83d6 0x111a3b6c47308f2 0x111a3bfc2e905de 0xce214dc29d0536) (w 0xf7420a429d864a 0x1e0e1af85f88f03 0x4442f283610a45 0x179609a81370b5a))) (q (q (w 0xf9a0f2c16103c9 0x7dc2a18417058a 0x105e03985ca87cf 0x2ba2e5c06b0855) (w 0xa1a02dc0b100b6 0x6b422440398072 0x6a434a86aa8163 0x6b626d848c8353)) (q (w 0xa1e23c85bd08e5 0xbec2bc80f10db9 0x8843b244db8842 0x12613880488af3) (w 0x11d2058c0b10351 0x10c01341a98632 0x4442b340278006 0x4d439f84490d22))))) (q (q (q (q (w 0x10e058816902ee 0x109a2b3c4210d91 0x13ac07e41fd83fa 0x44436744278232) (w 0x3f4082865c8b7b 0xa5c13582948cbb 0x1a4610a825e84d7 0x6ca34ac0530529)) (q (w 0x109c0da40b18162 0x4fc0bb83b70d4e 0x196c03d85c509de 0x6c00c84428d4f) (w 0x97e001825e8d93 0x6d4085872f0de1 0x2540a6410b82ee 0x12ac0f886370216))) (q (q (w 0x1a1c00281770742 0x1b24135829704be 0x1c6a085c6870d4a 0xbe41ff414d8026) (w 0xdfc1c184070916 0x11940db86a506c2 0x1b242218095094e 0x42c087814d0d0e)) (q (w 0x72c07e410b829a 0x1b642d6813f0e9a 0xd40a8425f8e7a 0x97e0bb825f03e2) (w 0x4341bb827b01f9 0xdc01f829709ea 0x97c39184ef027e 0x4fc21340378e7a)))) (q (q (q (w 0x1a3c07e413f89de 0x6d40d881190322 0xde0bb873d006e 0x4640ca850b01f9) (w 0x6c400486a7036a 0x1d3c1a5425f82ee 0xb4412f821101c6 0x15d40368423087e)) (q (w 0x7640db81f3027e 0x2435381950802 0x6d40d88119006e 0x65407e860702ee) (w 0x46401b80090d4e 0x97e0bb81b50362 0x97c00485e502e9 0x14c0aa4037806e))) (q (q (w 0x97c01b81ab02eb 0x171201bc10b08e6 0x5dc0d881b5027e 0xde01b841e8217) (w 0xeda058c0b1035d 0x254382413f800e 0x97e0e385248357 0x19f2135c0f10ded)) (q (w 0x3dc013427b8ed6 0xe862c1828e804f 0x1dea053c0ed014d 0xfd436d43b787ae) (w 0x8e076802287af 0x11ba076c057020d 0x175c1494107837a 0x1a6426a44018932))))))) (q (q (q (q (q (q (w 0x11ea203c47d08ee 0xadc27b442389fe 0x60c23e442788fa 0x1e0c24985a88307) (w 0x3f435e812d04f6 0xee42b6427b86be 0x38c06d80e488cb 0x11840c184748917)) (q (w 0x17e428081ee8307 0x31401780e08927 0x1c3c06d402f8192 0x126608f8664818b) (w 0x1d0a292c12d0f05 0x160e07e8575825a 0x17e22ebc5010191 0x179609682298452))) (q (q (w 0x122e071802f0915 0xce201ac0350191 0x41c23e45f98352 0x11dc1fd847c8c6f) (w 0x78e35081e287f7 0xfca347c63707f5 0xd7c2c142d185a2 0x1a9e0d487288d4b)) (q (w 0x1b1a2fcc5f908e9 0x162607b83610b12 0x11ae0fb81ff08d5 0x55a017c02f01b5) (w 0x10741a943898712 0xe8c2da83aa8d7b 0x97c25480088747 0x12c0a941c7838e)))) (q (q (q (w 0x144421084108b6b 0xd7c2ac83a28d8f 0xfac2ad86228d9f 0xdb61c1836c8db3) (w 0x7840ef802b01e9 0x11840e2847c81eb 0x34611b80d08db7 0x1bc0f3863b0155)) (q (w 0x18cc34c41e780ea 0x52c1ce8355050a 0x8de09284730096 0x10b41cec6af07fd) (w 0xf8c27483230666 0xc8e23c84f907ca 0x11f419184ad029d 0x76c0db81d30232))) (q (q (w 0x3040f380d287c7 0x8428480510c9a 0x18dc19140c181c6 0x14f423b86e908fa) (w 0x2240d585bf05ce 0x841f1871f016a 0x39c03f800708ea 0x16fe029847301c6)) (q (w 0x11dc23e86370a0d 0xb9c13b81090b66 0x1bac033806102aa 0x193403f85bf016a) (w 0xf8c06080e70042 0x186071847503e6 0x134004820d0b7d 0xadc39340c180a2))))) (q (q (q (q (w 0x30633f80c084ef 0x1fc08c827301b5 0x19c3268155017e 0x18406082738042) (w 0x18fa030c0e301ce 0x1c01080f704e6 0x1dd405640c18c9a 0x188405f807f082e)) (q (w 0x11ec18f827684e7 0xc1c21f427788d2 0x1b405680ab05fe 0x9dc2fe809b082e) (w 0x19fc060827300a6 0x55204dc64d0042 0x2d412a8119046e 0x11cc069877508f2))) (q (q (w 0x158c05f807f03e2 0x26c10381e70c42 0x1924326802101ee 0xf6c27886848137) (w 0x14b4056807709f2 0x1fc069826b08f2 0x7cc10381e7017e 0x79e326802101ee)) (q (w 0x14c092877908e5 0x18a423c82378c8e 0x10840f3867f0182 0x18607180610136) (w 0x56423781bb09f9 0x11840f6871d0137 0x1407280bf000e 0x6ec28780d28183)))) (q (q (q (w 0x53c23786ff01fe 0x142425684c900a2 0x23c0d241e783b6 0x3fc082846f0376) (w 0x552082c4610e16 0x11e4082814f046e 0x1184072870b03ce 0x17fc15884da820b)) (q (w 0x18a439c847283cf 0x180c26c81e7065a 0xd8423b84790c9a 0x6940508506846f) (w 0x3fc087846f037e 0x14411b847d02aa 0x118407180c10012 0x3a408285a108ee))) (q (q (w 0x13740608008837f 0x19fc08281bf0bde 0x101a060c0e5020a 0x41607f81d70222) (w 0x2dc18f857b0845 0x18dc0d0815908b6 0x3fc08284e108de 0x13b40a7847d00a6)) (q (w 0x4a423484210c9a 0x11ec32d86a4820b 0x11f423c84ff0cfa 0xbfc183866107e6) (w 0x1cc036805b063e 0x11cc32680b700f6 0x1b607e84ed00a6 0x13fc02d830708f9)))))) (q (q (q (q (q (w 0x7c423d807500de 0x4a4036831f0ba6 0x16e07e84ed0c9a 0x9b427284e908f1) (w 0x50c0548353063e 0x1d40f8406d83e6 0x20405681ab097e 0x1b4329805d05fe)) (q (w 0x13b4002805300b6 0x4a40f984dd0c9a 0x3f408280fd028a 0x38c06080e708d2) (w 0x5fc120405b83e6 0xcb409986c10d96 0x2dc069872680db 0x11ec1ea857b0566))) (q (q (w 0xc7c123847d09fe 0x1a12037c06d03e6 0xc7c2c084ff0566 0x108423e81f308f2) (w 0x108a03ac06f08e6 0x161c03d831f07aa 0x76c03a84ad01a6 0x1bc210847d03e6)) (q (w 0x14c024806480df 0x64403782ad0266 0x16c07d818b0332 0x38c06080e708d2) (w 0x7fc18f84e88093 0x12433f805b88f2 0x3e4030404988d2 0x12602480618182)))) (q (q (q (w 0x2ac044820f0345 0x6242378009003e 0x38c0ac816902de 0x158423b406f8106) (w 0x1de4239839909b2 0xc8a03ac47906ca 0x19d423a8107041a 0x93c301813308fa)) (q (w 0x11cc1cc839b06aa 0x19fc32384790ef2 0x1d402480610e16 0x7b409280bf0012) (w 0x19fc323806f03d6 0x124030870b0b42 0x1a2c1da406f8182 0x4a402281490c0e))) (q (q (w 0x38c2d0806f01fa 0x124030870b0cfe 0x11a4072852a8093 0x11a4189868280c3) (w 0x11e2037c69b05f6 0xbec23483130d06 0xbec0ff846880eb 0xc2c12784cc8153)) (q (w 0xbec23483c308e2 0x2a420d83ad08f6 0xadc189806f00ea 0x91a037c06f08f6) (w 0xeb433e40a9839e 0x7fc341841b08f2 0x11ec1e1847106c6 0x1bc17d84690626))))) (q (q (q (q (w 0x3061aa87668157 0x11a418983db0a05 0x1a041c4410585f6 0x34c2e984af0cda) (w 0x188a099c471095a 0xdbc23e83550842 0x1a84099414589aa 0xe84127830f016e)) (q (w 0xbec189832d051e 0x86a099c0ab00de 0x2e423887370592 0x95c2e5864e8173) (w 0xafc14182850536 0x1cdc253821b0096 0xc3c016815e8293 0x7ec35081e3096a))) (q (q (w 0x3fc080814908e2 0x1a6405c846f028a 0x11a4189813308e6 0x2ac037847705f6) (w 0x107a016c075020a 0xb60168347067e 0xda412783550899 0xd5c29c406f84fe)) (q (w 0x194c3aa40758442 0x2e61ac83c48157 0x40632f86a90e31 0x11ec082c6990ec9) (w 0x51633c847a8267 0xdfa0a4c6c90459 0x57e08685ad023e 0x11f40b4c6990e55)))) (q (q (q (w 0x7ac1e5849282ff 0x11f417c84608317 0x75e34f86ec837f 0x76e0bc80730985) (w 0xc2a0fdc4af01a5 0xf6c27d42378ea6 0x9ce00f87128483 0xfea0cbc19701b9)) (q (w 0x1b4c23c427789e2 0x14305427f88ee 0x1ec03b810a8507 0x42e0bb85230d8a) (w 0x150a147c0a909e1 0x9a214dc339077a 0x14430a42398472 0x187c08986b084d3))) (q (q (w 0xbfe24c837a8593 0xa0a187c2f10a0d 0xc742234095812a 0xc8e33783a48507) (w 0x14a422883e10171 0x2e612b82550852 0xea212bc16d0d89 0x11641f34339875a)) (q (w 0xad42c04347885a 0xc8c33f42b58636 0x344108436f826e 0x346192853f053a) (w 0x3d214ec1bb0421 0x7440ce432582ce 0x73c0d8419d8106 0x54c14583aa8713))))))))) (q (q (q (q (q (q (q (q (w 0xe860c484c28737 0xa5e14b803f0be9 0x8bc27a803f0a89 0xed60fb87488753) (w 0x4f400480930a25 0x33c06684fe827b 0x33e1ee84f8819b 0xf0e0fb8569059d)) (q (w 0x132a1f0c63508f5 0x11d218bc315062e 0xf6423d43e38676 0xf9e2cf847a87b3) (w 0xa1220bc05302a5 0x104c1e244238442 0x95612a83970b02 0x2aa209c5d308f5))) (q (q (w 0x146c10a82170656 0x1a0c20c869b07b6 0xc1c23481ff063e 0x2ae073842101ca) (w 0xffa21fc2250475 0xe1c17a83ff841e 0x11f418f81ff0b4e 0xffa055c0ab08d2)) (q (w 0x16c2344387870e 0xfdc205847c80b7 0xf6c1ae83690706 0x6dc0fe84190866) (w 0xc7c23b86990422 0xf04234807103fe 0xe54196841d0156 0x85c252407180b6)))) (q (q (q (w 0xd7c13d818f089e 0x7f6368824b0212 0x92e1af85e108c9 0x12423886470a9d) (w 0xd76029832e84f7 0x146c1fbc3e90ca5 0xffe158841d0d9e 0xcc329803d0df1)) (q (w 0xba019c2af04ba 0x16c09780850a16 0xfa4383852101fa 0xd141a0833f083a) (w 0xfbc07e403d800e 0x139c3b18021048e 0x194c1a281530256 0x7441f78246825f))) (q (q (w 0x4be026812e8867 0xa0208bc273022d 0x160c025c1550096 0xd1414c81d3022e) (w 0x146c16b84330d26 0x10741a082b10b76 0x2d40108390822f 0x45a139c41d0822)) (q (w 0x146c16b8273039e 0xd141a0841d0b76 0xd540a241178562 0xcb41ed84050476) (w 0x121c1df4273822e 0x54c092846b03c6 0x31402e86c303c7 0x1dc07e8631015a))))) (q (q (q (q (w 0xe0c15e807d00f6 0xa64139840905b2 0x45c2ea8345067e 0x73c0e8841d0682) (w 0x4bc313800880fb 0x86c03e808106ca 0x20615882af022e 0xcb41d186130cb1)) (q (w 0x2b41b9874a815b 0xb5c204808101fa 0xcb40e8821b00fa 0x45c2ea82af0562) (w 0x3f203ec41d0682 0x107408b85d50d86 0xfc416b80b500ba 0xd1403e8341048e))) (q (q (w 0x18c406c81e28103 0x183c07e800900e6 0x7c02f8081025e 0xb5c05780b500ba) (w 0xd1419f829907e2 0xe0c12381170baa 0x10741a0807d0822 0x1741f7865280bb)) (q (w 0x91a02ec07d048e 0x322039c05d07ee 0xae41018035007a 0x21416c80d901c2) (w 0x1141ff865307d2 0x74c07e80710066 0x107402e870700e6 0xd041a2833f065a)))) (q (q (q (w 0x107429081d50067 0x1d8425e403d8682 0x32202ec341083a 0x180406e8035004e) (w 0xcc1a2833f00ba 0xd0420e82b10a36 0x38201ac071008a 0xd4101865b059a)) (q (w 0x3f401e8071008a 0xcfc20e83e90a42 0xd63298341068a 0x62c01ec20300e1) (w 0x9a02ec32d0262 0x18f2013c6590072 0xa6419683650b7a 0xcc01a80f703aa))) (q (q (w 0x1ce09684bc8073 0xe401383a306c6 0xd1419680f703aa 0x8b2013c0350066) (w 0xcb41b1837f0bde 0x11942ac804a8073 0x3f408f81190072 0x90c1578693004e)) (q (w 0xa64196841d006a 0x7400440278682 0x10402c805f00f6 0x38406d837306e2) (w 0xcfc03883d307aa 0x36c030401d868a 0x194c16c82bd00f6 0xd1419f851b003a)))))) (q (q (q (q (q (w 0x6440c98189036e 0x91401981c90132 0x107401381950812 0x21c017401d8682) (w 0x3043234027840a 0xcb41df83ad028a 0xf6c20883830532 0x10741a0801d081a)) (q (w 0x741fb840c805f 0x76017841d0682 0x11f40b482a50d35 0x72c21f8276805f) (w 0x13c40a28355036e 0xce196801d08f6 0x8b404484a50265 0xac401985730362))) (q (q (w 0x5141aa842702b2 0xcb400e847b09e2 0xefc18e85768067 0x11bc0ae82c30f02) (w 0x11ec27884270066 0x194c15f847d0532 0x1d9c3234033803a 0x145a01ac32d075a)) (q (w 0xcc27884610db6 0xce00e847d08f6 0x1b8c1c1823b080d 0x4041aa8035077e) (w 0xa641968033005e 0xf1200ec693003a 0x16d2017c2b707ba 0x6e407a4033824a)))) (q (q (q (w 0x133c23d403582c2 0x1061af86d88073 0x11ea025c16d08f5 0x5cc23d405982e2) (w 0x1861f5847a80bf 0x11ea03ec3d308f5 0xd7c23d408187a2 0x21e257847a810b)) (q (w 0x11ea04cc3c106c9 0xae423d40ad8796 0x2d60bb847a815f 0x11ea060c3e908f5) (w 0x5e423d40c582f6 0x36621c847a8193 0x145206dc3c106c5 0x110c23d40dd8782))) (q (q (w 0x3d62b5847a81c3 0x11ea080c59708f5 0x117423d4117893e 0x4be22f847a823f) (w 0x11ea099c59908f5 0x16dc23d4145889e 0x5b62f6847a82d3 0x11ea093c3c1024d)) (q (w 0x18bc23d41718b0a 0x5de2d4847a82e7 0x11ea0bcc55d08f5 0x14d423d417b8d0e) (w 0x646255847a8317 0x11ea0c9c5ad08f5 0x171c23d41d58cee 0x816308847a83c7))))) (q (q (q (q (w 0x11ea09fc13f08f5 0x1b1423d423b8ab6 0x916133847a8487 0x11ea133c2ab08f5) (w 0xf0424b42738d7e 0xa96380847a8503 0x1b32155c3c10971 0x19d423d42af8782)) (q (w 0x1e603c847a8563 0x11ea15cc5df08f5 0x165423d42bd8e5a 0xb0e1e6847a857f) (w 0x11ea16bc4ef08f5 0x1d0423d42d98eb2 0xd061e0874a867f 0x11ea1a2c77708f5))) (q (q (w 0x157c23d435f8e2a 0xd961db847a86c7 0x11ea1b8c5c508f5 0xf043b643918ee2) (w 0xde01b847a8747 0x11ea1dbc66b08f5 0x53423d43bf8af6 0xb06160847a829b)) (q (w 0x11ea0afc15f08f5 0x1b6423d43cb8a4a 0x5260a4847a879b 0x25212bc25708f5) (w 0x7ec23d40958782 0x76e0ed847a83f7 0x11ea0c0c3c10301 0x1c1c23d410b8216)))) (q (q (q (w 0x2ae055847a8783 0x11ea0fec1fd08f5 0x1c423d424b8496 0xf601e847a80e3) (w 0x11ea02ec05d08f5 0x1af41a540418082 0xf4618486d48697 0x103a1e9c2b30621)) (q (w 0xd5c1cc43d585ce 0xfa61c2863887bb 0x1b2a1f5c307011d 0xf021f7c755003a) (w 0xacc04043f1860e 0xffe092815287ef 0x11c2219c08506dd 0x4ac35a44398c3a))) (q (q (w 0x3615b800c8257 0x82c09286090341 0x6860b0850d03ca 0x1ae2039c0730131) (w 0x53c0aa81370132 0x85c1c580dc83cb 0x82e18f857e81bb 0x19b21eec3af07b9)) (q (w 0x12cc1a8443f80ee 0xb8417382ad01e6 0x22415982e5043a 0x103c1c1859081e7) (w 0x13c14c82a70596 0xb8417282e7043a 0x73c159867108f2 0x22423a83d708fa))))))) (q (q (q (q (q (q (w 0x10fc079404f8356 0x1c8404b404f809e 0x13e03b804f012f 0xb8204bc077012d) (w 0x170c23a847d05e2 0xb1c15d82cb012e 0xacc044841d065a 0x19b4268409780ee)) (q (w 0x13e04b804f00ee 0x1dc04e80170d75 0xc6427d4017809e 0x84416285ae809f) (w 0x18b203bc4f909d2 0xacc0f140978e16 0xf4a04ec57f061a 0xe8c0f140f3816e))) (q (q (w 0xcb4239873b01e6 0x2740d48551016e 0x5b40a2409d816e 0xb2e08983e081e7) (w 0x178c1d2814b0529 0x85c0b8814504ba 0x1acc1c98225042a 0x45c08d841d0842)) (q (w 0x107c186c08507c2 0x90c16181fc86a3 0x92a0fec085040a 0x1c1e580fd0082) (w 0xd44196836303fa 0xf8408b811b061a 0x1061f081110596 0x2208bc21502e1)))) (q (q (q (w 0x4020fec12f0192 0x86c22a81a70d8e 0x8120d3c08504de 0x90c15d81a706de) (w 0x89c11f825d000e 0x21413782450436 0x37c03841a78082 0x62c0a385d7083e)) (q (w 0xc8c05782c3059a 0xe421082c10182 0x2140d3811f025e 0x2412d8178815f) (w 0x3dc33283930036 0x91401c80850772 0x69c10b804104de 0x54a01cc0af010a))) (q (q (w 0xe4003825d0512 0x214020826f048a 0xe61568766800f 0x2be11382590435) (w 0x204080840302f1 0x37e02080850a8e 0x6c00c84050cd1 0x5e402e83d9000a)) (q (w 0x3f40a28547045a 0x10841e685590692 0x6606f8041010a 0x6600c85470201) (w 0x2bc2b683e7042a 0x4cc02080850072 0x3f431585f28073 0x8ac004805f025a))))) (q (q (q (q (w 0x864097856d0512 0x214099803f0072 0x5c201cc0070082 0x1c01c839f0432) (w 0x9e413a8018807f 0xfc01c80410436 0xe41cf81168033 0x52c2004041800e)) (q (w 0xe7c0208019065a 0x6601f80070072 0x10607c838d07e5 0xdec020833f0cc9) (w 0x50401f8019028a 0x1e04280070072 0x35a00cc38b0e89 0x10f2018c03b0062))) (q (q (w 0xf1c0d185d907b6 0x1bfc1fc817a8073 0x15d201dc1910406 0xe3c17d403f81ee) (w 0x1c4183841106a6 0x11da020c1d3083a 0x1da404780af8a7a 0x11cc324851d0dd2)) (q (w 0x35e17380e9065a 0x9cc33382b90b11 0x934034823101aa 0xbec3248025071e) (w 0xcb403883530652 0x30407c80e3003a 0x35c074841d0a42 0x1a61ae8154804b)))) (q (q (q (w 0x364034801d0081 0x74c07180f7083a 0xa9c03340c1804a 0x38c197802100a6) (w 0x940608301060e 0x7cc15c846c804b 0x4243ab86e880cf 0x16cc13880628183)) (q (w 0xc0402982a70a96 0x14c29b84110612 0x74c20e80210c92 0x102010c32f0182) (w 0x8400e807101de 0x2240d9808e8043 0xbec07883528083 0x1c400e8411071e))) (q (q (w 0x1a641724063883a 0x68c0ac83d90566 0x6dc0e6808f08de 0x9a060c32d06c2) (w 0x23c25180c90216 0x1c407b80f90112 0xd0c19e80af004f 0x30403182e702da)) (q (w 0x2be349802106c2 0x734086877306fd 0x1bf2060c38d083a 0x18c2d880d586aa) (w 0x18e196838d0d26 0x2bc03180d50e05 0x540aa40638d26 0x46408e824d0462)))))) (q (q (q (q (q (w 0xd4c17d838f0822 0x2be196801d083a 0xb9c06ac69905c5 0x9a057c32d015e) (w 0x102c19e82fd015a 0x734020811b01b2 0x2bc044808f0eb6 0x1c401080f7083a)) (q (w 0x1c40788063000e 0x941738540804f 0xb3a020c02708ea 0x119c23f84850376) (w 0x1b9a057c54100c7 0x2bc031846303ee 0x18e20e852107b6 0x1b9c2e4856f0efd))) (q (q (w 0x107429083db066e 0x2be01280410632 0x191409b80d9029d 0x19a06bc0f7083a) (w 0x35c24784f90c92 0xf6c3b48063015e 0x8401380410a42 0x86a010c41d004a)) (q (w 0x1674154402584de 0xa1418583110052 0xadc17a82eb0a52 0x10638582bc8053) (w 0x7342dc811b0161 0x19e0b586ac80c7 0x17ea057c41d01b9 0xec16b40d7865a)))) (q (q (q (w 0x36621083f08077 0x392021c41d0085 0x1b607180e700da 0xb1a06ec1cf0ca9) (w 0x3d40e480df8aae 0x50c16a410182d2 0x8a078c04501e2 0x6240ec801d083a)) (q (w 0x3dc038868d036a 0x140088013024e 0x8c0e780f08047 0x62400786f5003a) (w 0x49c038868d036a 0x192c00280110026 0x4434681b50312 0x792007c6150026))) (q (q (w 0x4608a800f065a 0x3c08a85f701c1 0x43c34440118022 0x19ec0da4013801e) (w 0x15e404480510dd6 0x42c23b810f0d26 0x3c009801106c2 0x129c06d814c8027)) (q (w 0x4408780130c82 0x3e001832d001e 0x1acc1aa84f302ad 0xf6c1fb40118272) (w 0x782009c4a10aaa 0x342011c1df0056 0xe8430b402b83fe 0x3c6094873481a3))))) (q (q (q (q (w 0x1a1207bc0b70c61 0x1a1202fc05f00c2 0x11d2086c1950312 0x65c135410f866a) (w 0x14dc1124047808e 0x45e350850c822b 0x4660e4849b0819 0x462021c0430d55)) (q (w 0xbcc2304119883a 0x10b4141411b88ea 0x8440e083c3023b 0xd54222411f83ee) (w 0x4141da8470824f 0x1bcc0d880890232 0x3e407d81c9081a 0x6fc19682e7083a))) (q (q (w 0x195408241198236 0x11c416781b70146 0x7aa051c11b065a 0x82c09884690e16) (w 0x10c31880b70746 0x464051806301fa 0x6fc19682e7083a 0x18e230811b001e)) (q (w 0x11bc15b81610071 0x23c0df841d08e2 0x173420640a380c6 0x162a08cc41d09d6) (w 0xb9401c822302c6 0x11bc23982b70bb6 0xa72098c32d083a 0xe40ac81ed03e6)))) (q (q (q (w 0x4c405b846f056e 0x6fc20e82ed0146 0x118408d8063011e 0x414057802c80c7) (w 0x38c1a5832d0142 0x46c03182e7003a 0x47a031c461037e 0xbdc1738471083a)) (q (w 0x18c2051c1bf05da 0x2d403880fd0dfe 0x9c20e800f02d2 0x7bc05b8724823f) (w 0x3f4109803d063a 0xd6c092835f08a2 0x191c37e877906aa 0x9c1b380070d3a))) (q (q (w 0x18b2098c32d08e6 0xacc0f180fd007a 0x23c098869905ca 0xbdc17680a3023e) (w 0xcb417381bf004e 0xf623080630236 0x1ba051c2f908f9 0xef41dd84770d32)) (q (w 0x7742a184790d3a 0xcb423980630626 0xf4071834b08e2 0x1be08d82e7003a) (w 0x1d1423b8699024d 0x564385813106ca 0x11bc01681a30656 0x28c013806f023e)))))))) (q (q (q (q (q (q (q (w 0x28405282f705da 0xd2c031832d083a 0x46c00e803d01c6 0x60a013c46105ce) (w 0xa7c1f1403d81d2 0x1b6c3af406388ea 0x14cc23b406f88fa 0xf4037800708fa)) (q (w 0x9c06a40a1804e 0x1bf2051c08f065a 0x11cc1fe853d08a6 0x9c23e81c5065a) (w 0x11c2052c0a1007a 0x84416781f3057a 0xe1c08e40d5811e 0x11e415a86470a86))) (q (q (w 0x3541fe83e508e6 0xcb4047800f038a 0x9c23e805b014a 0x35601e80a100de) (w 0x11c405a84a30081 0x224047800f01aa 0x1bc050805b014a 0x9c2a0403d807a)) (q (w 0xf601e846080b7 0x3d2037c41d0201 0x3f42c7816901be 0x15f2050c769083a) (w 0x3f4030823b0096 0x1422025c41d0b1e 0x23a052c6430516 0x9c2ec808901a2)))) (q (q (q (w 0xb3c3a3808e81ab 0x37e01384710bb2 0x10c07e80f70bb5 0x87c00780c10172) (w 0xb7c045808f011a 0x9c19782b70bb2 0x10e2398367007a 0xc5a060c0d501be)) (q (w 0x177411a800d086a 0x11d406ac3370676 0xd9c13e832d01bf 0x11ca060c0c1004e) (w 0x30407ac4770b82 0x16c23a40c1804e 0x306060805b865a 0x11c40c8809b03d5))) (q (q (w 0x1de40f981f7024a 0x1a74239864700ee 0xf406083f50a3e 0x59c01184288137) (w 0x2340fb85e9086e 0x10429e84710116 0x11cc1978071001e 0x67c04d802708ee)) (q (w 0x8e060803d0042 0x11dc239808f0a79 0x16c011809b004e 0x11c02184708047) (w 0xd2c2a68511017a 0x2dc189831d0636 0x87c05c85db0616 0x7419684730bba))))) (q (q (q (q (w 0x3a4072808b011a 0xf401382b70bb2 0x10e011836701c6 0x10340c6833d0915) (w 0x4341c8805f0d0a 0x23c17082b303c6 0x107407e804b00c2 0x3a401e8021004e)) (q (w 0xd2c1818530808f 0x774238404b808a 0x8400780410d3a 0xcf417d80190626) (w 0xcb423980470096 0x107407480e5003a 0x10c010802301c6 0x3a40114019807a))) (q (q (w 0x48428c84188087 0x12c0fb8313067a 0x10407e8471008a 0x3c07a802100de) (w 0x7419680a301ca 0xf4013841d0086 0x118400c802301c6 0x8e26380628033)) (q (w 0x3f414680730eb9 0x4442cd80d102aa 0x9f406f40278032 0x8e26383670046) (w 0xd201ec2530615 0x24c0c040358412 0x9c2e186970162 0x6420e81cf0222)))) (q (q (q (w 0x2dc18c857e804f 0x13a021c47101a6 0x6940db840d07b6 0x26423c838101fe) (w 0x8740ac81610086 0x107415b82e50072 0x84c3888260808f 0x12e1e4835908a2)) (q (w 0x5640db85930edd 0x12c2388043060a 0x10e20e8367072a 0x6dc21c80530c19) (w 0x11c430d83db081a 0x27408c404b883a 0x7cc0d484e8809f 0x13c07e81290502))) (q (q (w 0x24402184790096 0x1754013846f008e 0x35417382e905de 0x107423a832f04fa) (w 0x8e01183670032 0x1342013c1d10df5 0xe0c331404380a6 0x18dc38483c90c3a)) (q (w 0x11d423e804308de 0xc2023c04908e2 0x1ab415581ab0106 0x73c08884d30c2e) (w 0xf43bf40318032 0xc64087403d8666 0xf42ee800d046a 0x10ac228844b06b2)))))) (q (q (q (q (q (w 0xe404887110002 0xf240b080bb017a 0x11c018846f0342 0xadc23a804908e2) (w 0x1074197827d00a6 0x601180e706ce 0x36272828b0a15 0x8e00c81cb055d)) (q (w 0x3f2018c12d0735 0x640e380a50046 0x6a414d403d8766 0x294023c47508e2) (w 0x12e00080db065e 0x1074208836d07d9 0x170a02dc019039e 0x107417382db0b1a))) (q (q (w 0xb9c02d84d70032 0x17e26f800880b7 0x3f423b805b0989 0x150402580230002) (w 0x3fc26b836a80b7 0x73c20886ad0706 0x6420e82e7098a 0x3ec000804b08ee)) (q (w 0x17a02dc54100b6 0x6439081d70126 0x17c094841680bf 0x1ab202dc32f00b6) (w 0x73c0d7840b031e 0xda424880ff0706 0x107411080750336 0x73c058405f8032)))) (q (q (q (w 0x1d40cd849101fe 0x16c23a40638442 0x135c1e4847080b7 0x12c000847708de) (w 0x3c407e406f80b6 0xf6c2068521036e 0x11f415b804f078a 0x107417382f109ae)) (q (w 0x4025847700de 0xc540ae85ce809f 0xcdc19d846f04fe 0x16c0258001009e) (w 0xc401e404b88ea 0xc600080db065e 0xb9c17885c308f9 0xc3a01ec019083a))) (q (q (w 0xe240d8847d036e 0xf6c01e85d90112 0x1b4c1ab83c502b2 0xc423c8477056e) (w 0x123a01ec0010032 0x64244806300be 0xfa423e404f891e 0x10740d780ff0492)) (q (w 0xc42478001091a 0x3fc1f4405b807a 0x16c0e7815508fa 0x123c000848d0032) (w 0x5641ed803d0062 0x14c15b86d3078a 0x6b4247848d009e 0xc6000803d0062))))) (q (q (q (q (w 0xf60b0820d03bd 0x49401e864308e1 0x11cc24a824f0756 0x11dc018846f01b6) (w 0xc3a01ec04b0002 0x3f2027c47d0c6e 0x6420e80270a42 0xa9c12c86e480b7)) (q (w 0xb9c18085b30bba 0xf6c044805a80bf 0x10740b0861b0072 0x2942384039856e) (w 0x1b0c027805f0072 0x11dc073803d00a6 0x11bc07180db0032 0xe6000804b0062))) (q (q (w 0xd5c1e4804908e1 0x11e4018846f08ee 0x11d4000804b0072 0xf141ed828e8003) (w 0x44431983550032 0x415b832d001e 0x8c0e380fc8063 0x8a41b785e50272)) (q (w 0xc406d832d0032 0xadc12a40238002 0x11dc01cc4d708f2 0x8c00086930062) (w 0xc601a82ce8047 0x18dc1e283db048d 0xdbc1828355036e 0x11c400082b70032)))) (q (q (q (w 0x8c23783950062 0xfbc053834a8047 0xc7c05b846901de 0x8c39383a30626) (w 0x7400c841d056e 0x82a011c001065a 0x10bc0754035819a 0xbc01a835908a2)) (q (w 0xd9c1988019013e 0x2bc016834a805f 0xd600e8019060e 0x38c01a802f08f9) (w 0xbe00083950046 0xb9c1a58313046d 0x7401780db01ea 0x415b80e3065a))) (q (q (w 0x13c42b8402f8046 0xd417385b108fa 0xe418984770696 0xadc01780990e4e) (w 0x7401180e308e6 0x1862000c001065a 0x7441e080610612 0x32404984c28047)) (q (w 0x1c840aa80550012 0xbe00c81110002 0x8a01ac1f700ed 0x40108019083a) (w 0x71c30983608047 0x400c825f04ae 0xd840fe82a6807b 0x114361812b00ca))))))) (q (q (q (q (q (q (w 0x1bac017803d01fa 0x2ac071832f0e42 0x13a2017c35d0002 0xbc42a0403d83ee) (w 0xf2022c47508fa 0x12e34e803d8352 0xbc31b830f08ee 0x11d4000847d008a)) (q (w 0x12c238402f88e2 0x1b0c13d40458002 0xd74022802301fa 0x11d40178021008e) (w 0x131419b40238002 0xbe00080ab09c6 0x8941c986910521 0x8ac02b811306fe))) (q (q (w 0x3e410085a10572 0xae2022c0010866 0x3f40948203079e 0x1a2022c0450002) (w 0xcbc01780450212 0xdcc0ba40458046 0xd7c03081d10816 0x41978023083a)) (q (w 0x13b2025c019008a 0x8c02580fd06ba 0x11600080450042 0x1a1403d84df0185) (w 0x1641b0852f01a6 0xd82025c00106be 0x40858191001a 0x3f409487430252)))) (q (q (q (w 0x22025c04b001b 0x3140bb404f81da 0x8c025832e80b7 0x114000802f0042) (w 0x164100877c805f 0x34025c00106be 0xcbc0118045005e 0x15c37f81fa801b)) (q (w 0x13a02fc3610a12 0x8c197800d09be 0x8426f805f00b6 0x12c000832f001a) (w 0x11d40118045005e 0x4f406484c2801b 0x195c25e85ef0012 0x8e00081110892))) (q (q (w 0x1c5a017c1f70ddd 0x430980090192 0x1742022c0190952 0x1c011404f8876) (w 0x11c2011c001001a 0x8e011802f805e 0x10241ed86470829 0xc9c194821b0716)) (q (w 0x8c183834b0626 0x3bc00e841d000e 0x3400c800100e2 0xb3c0db80448047) (w 0x5cc152404588e2 0x108a02dc0010032 0x11cc39d85530066 0x16c0ac847108ee))))) (q (q (q (q (w 0x8c196804506c2 0x11c2011c02f001a 0xc1c1a583130786 0x107403880ef0046) (w 0x3400e80010032 0x2840e581d48047 0x2d437f86310082 0x340038019001e)) (q (w 0x72c38b40338002 0xec1b0813b0082 0x64007810b016a 0x3e019800d0002) (w 0xae433983550c4d 0x1bbc39a81f3024a 0x1c400784730c6e 0x434e832d0046))) (q (q (w 0x8cc0164033801a 0x74183834b0262 0xad400c807101de 0xcb423980010d3a) (w 0xce019800d0046 0x7cc15c86490c59 0x1c4025800f0dde 0xcc0118001001a)) (q (w 0x3c0108096801f 0x401180710096 0xeda007c033001a 0x34000832707e6) (w 0xd2c16880f28047 0x74000835f0046 0x8e00780e3001a 0x1a7437e845309f1)))) (q (q (q (w 0x11f42398367000e 0x11c40fb832d0002 0x10c42234033801a 0x4c07582eb05ea) (w 0x5fc1c283550762 0x6404f803308ee 0x1c4065800f0662 0xcb4000847d08e6)) (q (w 0x1c37e4013801a 0x3419684730002 0x4c011835502fe 0x34196800100e2) (w 0x1c32385428027 0xc1c1a583130002 0x3400e80190026 0x1022003c00f01c6))) (q (q (w 0xf6c0a28023824e 0x1c23b86990832 0xc4c196841d03ee 0x4c183834b064e) (w 0x3c071801d0032 0x1e006800100e2 0x11cc34e82b50261 0xc1c1a5802d0466)) (q (w 0x38c00e80190026 0x40038471001e 0x8a016c00d065a 0x3f420e85ab00ba) (w 0x84398826d0652 0x4c183834b01b2 0x11c4071801d0032 0x11dc0008071000e)))))) (q (q (q (q (q (w 0xcb4007802d0d32 0x9041db4007801a 0xb4003836108f2 0x4c183834b0626) (w 0x3400e80010032 0x1524000c00f01c6 0x4440338008800f 0x3e000841e801b)) (q (w 0x1a52009c0e301ad 0xf942d140198002 0x130432e401d8386 0x1b0c37580fc8043) (w 0xb60e682ae8047 0xd32019c0010529 0x41a7403b8002 0x11600082928083))) (q (q (w 0x1272025c00109e9 0x4365405b8002 0x17e000862080bb 0xb62031c0010ce1) (w 0x42fa40658002 0xde000803680d3 0x1542037c0010acd 0x40f340718002)) (q (w 0x1d600083a880e7 0x12c2041c001052d 0xf2404240018002 0x67c017408586aa) (w 0x169413284ba805f 0xbd43a883fb003a 0x11dc1c2850705d6 0x67c31b808b83ee)))) (q (q (q (w 0x3f2046c47d08e2 0xc2013c0270166 0xce2018c471072a 0x149c2a18125049e) (w 0xadc23a81a90aa6 0x36c238808f82c2 0x10840638012812f 0x1cc08b401381c6)) (q (w 0x23404b847103ee 0x11d2018c03101c6 0x1c404640978d4e 0x7c0be409b808e) (w 0x5c09f86850012 0x1b9c1ed803f004e 0x16c2d981f708ea 0x2ac23880e900a6))) (q (q (w 0x26c03180e3011a 0x115a00bc19f0062 0xeb417783a703f2 0x1594190824f04a2) (w 0xa7c37384950a86 0x11cc23a81f70632 0xc41fa847708e2 0x2340388017011a)) (q (w 0x8440fa804e802f 0x40c21c401f82c2 0x68c1fe809107be 0xb7427b402782c2) (w 0x67c08381a3004e 0xd9c23e847102c2 0x5a018c017004f 0x23a018c0310a3e))))) (q (w 0x1c42388017010a 0x4c03640318062 0xc428f40138842 0x49420b4017802e) (w 0x11612780448063 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123708951281806),(3,2031840),(6,69822329100303200804716659),(7,256),(8,1058423987086614598),(9,136904298848289),(11,15772106807),(12,13960339654),(14,8120664117),(15,4243210536554540228640),(16,1053944579668476043),(17,129204898660494),(18,1058470171474722986),(19,1117019713664081975),(20,36574249195343287974772742),(21,53328461668378),(22,1121498574078943347),(23,136351924543520),(24,1695787),(25,114363102445710),(26,540494634628374560),(27,102816619053134),(28,128650578813007),(29,1153045214430691488),(30,15033262139),(31,129208052793517),(32,1153045214430625952),(33,15503843511),(34,114363101986891),(35,15033909280),(36,1531937),(37,1035941727305842822),(44,102816485367922),(46,140752589652121),(47,140752589136025),(48,136905640812658),(49,129208052998283),(50,1121511768352768114),(51,6863017558367844589683),(52,1053956125546889354),(55,1121520016770629792),(56,2040033),(57,136904298463389),(58,70730646882084248863490182),(59,540494634628382752),(60,124255217016946),(62,134155586650226),(64,134155586912370),(65,1053956125547126926),(67,842271545871089778),(69,1117019159545733176),(74,837770146273615987),(75,15034073120),(76,15705333875),(84,1121530462734835865),(85,10469916705),(86,134705409581170),(90,102816619585650),(98,102816350888050),(103,66528171876412),(104,127005875413142),(105,129205167079578),(109,15436898419),(110,136904701304985),(112,842273746773524594),(114,10470228001),(115,15033663521),(116,15033630753),(122,126457662562392),(130,126457662562326),(131,12214804537),(133,124257364795506),(138,136355079921806),(139,702624767815409719),(145,905332938857848998),(149,13892952203),(151,124259109585010),(159,134150553231474),(164,7600959387707767185522),(166,842273745229897842),(175,8523287577596651708530),(186,1695910),(192,1103484175300837491),(195,36271980932527024283156552),(200,846779546565165170),(201,842274297670320242),(205,517972787932479526),(206,75264635128894884081279129),(212,1835101),(213,100615582834826),(223,16644243545),(237,1040432129639604338),(241,1121511768487010418),(261,7717756954),(284,540489686490751028),(285,1121520564311597170),(286,126458401448070),(303,100617461899411),(305,58830449516621),(307,828762947018973298),(308,1499271),(315,136354877825080),(323,128656685727841),(344,9150602976892342558834),(348,846779544820039794),(351,846779545558401138),(356,136354945843335),(359,3959881760),(363,842273747041992818),(383,1117019716349010086),(402,34458296839008974763622418),(416,1040444775231438963),(418,75262532168530987465097330),(419,540494634695483444),(421,1013430876934635680),(439,15772434619),(440,846779546565034098),(462,15053088148086055338040),(465,128656685817882),(474,127005874413600),(479,801703409861500954),(484,63228495749175),(488,9187383873397796814996),(490,1121530463204606041),(494,63229100089386),(501,1121520016837492759),(511,1163307),(515,136354878570534),(521,842266599142613106),(523,1695914),(530,136355885252797),(531,16643940402),(534,3350580),(539,3309620),(544,222659225526348),(548,1360011),(553,66528306053219),(595,129205166981262),(596,101167351931015),(603,136354945843383),(606,15503646890),(619,128650578813027),(623,13893066891),(628,7181402172),(629,102816753819802),(630,12550774926),(632,16643956851),(636,7785504828),(640,129207784136843),(642,129207784038539),(643,66527366414392),(644,15772115086),(651,66528238567449),(654,119310837670022),(655,15772475506),(669,53332220174368),(670,56630755057686),(681,3959832618),(688,127008761307271),(707,11409776786),(712,7181500496),(750,7718240326),(755,1022419931227078791),(757,102816485294234),(760,129205234262170),(764,15033040928),(770,15503540393),(786,15503843463),(787,15503999111),(793,1040455772562309254),(795,16644489273),(797,12416532649),(800,1058470171071963274),(803,1917037),(805,12081004679),(807,1196175),(808,1392786),(810,15503655095),(819,136904701657257),(831,15772123323),(839,136354878374004),(849,1157539467335925867),(851,123159127531552),(853,842273747645841542),(856,1117019716348854414),(859,15772278923),(861,13892894855),(875,517972787932512298),(877,16644243513),(879,136904298930385),(880,66524480462880),(884,136904701427881),(885,12282306702),(887,136351656149024),(895,102814874558598),(901,103916399558813),(902,75263491412736369298186390),(912,13893034119),(913,1269899),(921,102815814008966),(922,102815746162720),(925,15704121419),(929,126456052400296),(936,66526628085819),(956,59380809195562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2456165,get4 s2456165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2456165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x11dc23883570791 0x18da027c01708f2 0x16e1b3801f033e 0x11cc14382390a75) (w 0x5c027836708ea 0x154a036c1b9037a 0x7c0b0806d0062 0xc6027847106ce)) (q (w 0x11840fb805f022d 0x16c0dd80310842 0x13c1b38471003e 0x5c01e8478803f) (w 0x9c027403188e2 0xec36f8040804f 0x10840fb84e90626 0x11c4018802708f2))) (q (q (w 0x7e00b801f01c6 0xbc1fa803508f1 0x9e00b801f08e2 0x114c13184410739) (w 0x13e42168437058a 0x7dc00e84e906ce 0x18dc23e84790116 0xbe00b8471033e)) (q (w 0x56c01d83eb0345 0x13e41a38313030a 0x11e40fb83af0836 0x67c01783f50842) (w 0x38c0188471003e 0x1d4200bc017004e 0x73c133401f8626 0xbe00b846e804f)))) (q (q (q (w 0x24029825f0045 0x11bc031872101d2 0x1b5a018c017008e 0x14c025824f07fe) (w 0x1a201ac72108ee 0x4ac01dc15300ea 0x1bac01a823b01fa 0x11e4003836100a6)) (q (w 0x5c23787210062 0x5c021846e8063 0x1b6a018c031006b 0x9dc004802304be) (w 0x14c01782690d6e 0x8c03880308047 0x7dc00e83248047 0x11f4004847100d6))) (q (q (w 0x5c01180710d6e 0xc40178269072a 0xa64351805c803b 0x13a42c886db0626) (w 0xb3c1c281f70c8e 0x11f4238847908ee 0xc40388031003a 0x8cc00f834a803b)) (q (w 0x14c000822f047a 0x11c4009847d055a 0x74071846f0e42 0x601a8031002e) (w 0x4068834101f9 0x59421340138222 0x3d400582210052 0x11cc23e8105080e))))) (q (q (q (q (w 0x1c4000847108ee 0x6fc283400b808e 0x193a00ec47d0db6 0x22c0db815504ce) (w 0x11c420380ff003a 0xbc005800108fa 0x2c03880468017 0x11bc23883b508ee)) (q (w 0x83c045400b802e 0x76005847108fa 0x6ac00681cb0025 0x3600b846f012a) (w 0x3423084f10a2d 0x44423e820f0892 0x7428f801708de 0x1cec1cb400d8016))) (q (q (w 0x195417f864706aa 0x5c23784730222 0x74006800108f2 0x460268010801b) (w 0x92009c4770442 0x3f438683d1025a 0x24049807f04be 0x39c23980e30026)) (q (w 0xb406d8001039e 0x5c237800d012a 0x14f2009c00b01d2 0xe0c044818107aa) (w 0xda40d981af00ce 0x11e40cd835701fe 0x88407481cf0026 0x34000847708e6)))) (q (q (q (w 0x4e00b800b08de 0x12a401380110011 0x82008c0e9039e 0x73c25480090476) (w 0x884008836101d2 0x11bc000847708e6 0x4c133800b002e 0x2c23780e9039e)) (q (w 0x1ba000c00d002e 0xc1c054805d05a6 0x46210807301ca 0x11bc00680e30002) (w 0x3a406e80170016 0x3400b800b08de 0x11bc00680e30022 0x5bc000c0170016))) (q (q (w 0x3602c80008017 0x2008c2010001 0x21c0004013826e 0x760f48000802f) (w 0x200fc0bf0001 0x7bc000402183d6 0x960f680008047 0x2013c1f10001)) (q (w 0x4a40004029816a 0xbe09a8000805b 0x2018c0c50001 0x137c00040358406) (w 0x1062758000807b 0x2021c0e10001 0x104c00040478bce 0x13632080008097)))))) (q (q (q (q (q (w 0x2027c4a70001 0x64c00040598322 0x1760f1800080b7 0x202fc4ed0001) (w 0xac400040638dfe 0x1ae15c800080cf 0x2036c7350001 0xb5c000406f857e)) (q (w 0x1d62f8800080e7 0x203fc0d30001 0x1c2c0004085868a 0x22633f8000810f) (w 0x2045c3710001 0xdc000408d8a12 0x23e0a68000806f 0x2024c0490001))) (q (q (w 0x524000409182be 0x2561b780008127 0x204dc10b0001 0x1ccc000409d8bd6) (w 0x63558000813f 0x11e2050c05702a5 0x6c034407780ee 0x22034c0570d76)) (q (w 0x252050c04b0142 0x140402640a381b6 0xe5c0298044809b 0x11e432384d70532) (w 0x36c04a84770bf2 0x18c00d804e808b 0xa6423480530032 0x28405b85f90056)))) (q (q (q (w 0x66022803d0026 0xcdc15082a3030d 0x640d485f90c8e 0x1a9c00383f5008a) (w 0x17a003c4750092 0x41c13b401980a6 0xae212807c8037 0x49423b83dd08f1)) (q (w 0xea027c0a3008b 0x1a4009802f00a6 0x1de201dc013005e 0x17e23c84730c8e) (w 0x1a600981250076 0x8c03ec1f30ddd 0x33c240406980d2 0x6c23e40958906))) (q (q (w 0xee01d84168037 0x1d0c00f80f9040d 0x4c01f80890b0e 0xf6c347403f80d2) (w 0xae01580208113 0xc4415980890101 0xd8400d84730e76 0xec01f8069016e)) (q (w 0x192c04f401b8092 0xe4239403b805a 0x1c400d403988ee 0x1c4003401b800e) (w 0x9f40518036800f 0x36c282403f8036 0x23403f80730002 0x1a6009801b04d2))))) (q (q (q (q (w 0x1640f98029077d 0x13406d806308d2 0xfc009801b04d2 0x9a01fc069016e) (w 0x1c8401e8001008a 0x6c13e8037007e 0xd8401c809a8003 0x600d803f0002)) (q (w 0x13c03380790011 0xbc01f83610036 0xe420b80018002 0x4bc0154039807e) (w 0xd8400d80390052 0x60038001007e 0x1e024807d0049 0x15c019811506f9))) (q (q (w 0x20a00dc1130456 0xa6029817506ee 0x17a015c10902e9 0x158404f4033824a) (w 0xe600980990002 0x4c04c80530d61 0xb400580fd0212 0xe600080070072)) (q (w 0x26400082c9013d 0x424319403d8026 0xf4002800b01fa 0x4c04c802d0002) (w 0xca01cc0070072 0xc401d403d8026 0x1e0038039001a 0x252018c07d00e9)))) (q (q (q (w 0x8c0f9847d0dc2 0xc60248031000e 0xc4003804b0ca1 0x5541ba8082800f) (w 0x82c23440318026 0x6c04f801f0073 0x2dc00980990002 0x1c05b83a3000e)) (q (w 0x4c014401b8026 0x1c312809f00f2 0x1e01e80010036 0x124003863700d9) (w 0x264009814e800f 0x400384b70222 0x85c212813e8037 0x24404780930012))) (q (q (w 0x22c02080fd02aa 0xdc13e805b0086 0x7e0178111005a 0x76c004808f02a9) (w 0x6c25e802f003e 0x1e00080070222 0xde41c0814b0061 0x2600980990002)) (q (w 0xc200dc2e70bb9 0x87400d840f00a6 0x940cc80410012 0x199c07e809f0016) (w 0x400380130132 0x4c092805f005a 0x26431380008013 0x189a004c0090026))))))) (q (q (q (q (w 0xe2005c0130132 0x2dc005801380c6 0x3f2004c0010012 0x400486050032) (w 0x25a005c009013a 0x3e003800f0842 0x2dc009400b8016 0x44c0a7400b8016)) (q (w 0x4c024800a8027 0x2004c0010012 0x3f401e800b8056 0x14742074019805a) (w 0x1ba41c6863b015a 0x15401180870cce 0x40a98027002e 0x5c02a80968037))) (q (q (w 0x54c013800700e2 0x6400980090032 0x48c11640138002 0x7404f807b00ca) (w 0x408480070dd2 0x11a005c0090016 0x199c374800b002a 0x4003802d01fa)) (q (w 0xd4035400b8026 0x3c00584168027 0xe641aa86668017 0x6c009812501fa) (w 0xec0a8400f8002 0x4002811300a2 0x14031800e800b 0x2c0558479075e)))) (q (q (w 0x4004851f000e 0x147c1fa8076800b 0x1407c806f03e6 0x2e0008009000e) (w 0x82007c7230109 0x189400680110066 0x1428f800b001e 0x30c0048001000e)) (q (w 0x2c03d800f0006 0x24003800500ba 0x3a4008819c8003 0x3403080010156) (w 0x1c0048071000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h15 h24 h31 h32 h43 h45 h55 h56 h59 h61 h79 h95 h107 h109 h119 h123 h125 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R (R (R Z3897 u8 8) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u87 := (R (R (R Z3963 u15 15) u23 23) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3451 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2456165 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1532,Z3110,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z489,(R (R (R Z1982 u47 47) u55 55) u167 167),Z4045,Z489⟩,⟨Z937,Z2265,Z937,Z937⟩,⟨(R Z1286 u81 81),(R (R Z2646 u119 119) u123 123),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u72 Z184 72),(R u43 Z1763 43),(R u127 Z3296 127),(R u72 Z184 72)⟩,⟨Z572,(R u56 Z2025 56),Z572,Z572⟩,⟨(R u82 Z1012 82),(R u62 Z2341 62),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z2745,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u72 Z275 72),(R u98 Z1829 98),Z3613,(R u72 Z275 72)⟩,⟨Z652,(R u34 Z2131 34),Z652,Z652⟩,⟨(R u82 Z1109 82),Z2466,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u32 Z1406 32),Z2912,(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R u34 Z1906 34),(R (R Z3919 u15 15) u79 79),(R (R u72 Z400 72) u88 88)⟩,⟨Z723,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z723,Z723⟩,⟨Z1248,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1248,Z1248⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),(R u62 Z2971 62),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 (R u24 Z1617 24) 32),(R Z3118 u123 123),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z512,Z1997,Z4105,Z512⟩,⟨(R u87 Z950 87),Z2269,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u82 Z1316 82),(R (R Z2671 u20 20) u50 50),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1782,Z3325,(R u1 Z205 1)⟩,⟨Z611,Z2042,Z611,Z611⟩,⟨(R u87 Z1051 87),Z2370,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1370,(R Z2751 u125 125),Z1370,Z1370⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1839 98),Z3642,(R Z298 u66 66)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z2148 98),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨(R Z1126 u88 88),Z2482,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1424,(R (R (R Z2938 u59 59) u61 61) u185 185),Z1424,Z1424⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R u34 Z1922 34),(R (R Z3940 u15 15) u79 79),(R (R u72 Z405 72) u88 88)⟩,⟨(R u32 Z796 32),(R u43 Z2224 43),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨Z1262,(R (R (R Z2615 u55 55) u59 59) u179 179),Z1262,Z1262⟩,⟨Z1490,Z2994,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R Z3122 u123 123),(R u65 Z125 65)⟩,⟨(R u43 Z532 43),(R Z2007 u119 119),Z4139,(R u43 Z532 43)⟩,⟨(R u87 Z961 87),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u82 Z1325 82),(R (R Z2696 u114 114) u120 120),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1798 u97 97) u107 107),Z3475,(R u65 Z226 65)⟩,⟨Z615,(R u72 Z2055 72),Z615,Z615⟩,⟨Z1058,Z2435,Z1058,Z1058⟩,⟨(R (R Z1390 u95 95) u123 123),(R u62 (R u56 Z2767 56) 62),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R u45 Z1854 45),Z3773,(R u87 (R u72 Z332 72) 87)⟩,⟨(R Z694 u142 142),(R u98 Z2157 98),(R Z694 u142 142),(R Z694 u142 142)⟩,⟨(R (R (R u87 Z1178 87) u88 88) u119 119),Z2486,(R (R (R u87 Z1178 87) u88 88) u119 119),(R (R (R u87 Z1178 87) u88 88) u119 119)⟩,⟨Z1436,(R (R Z2959 u123 123) u125 125),Z1436,Z1436⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1938 98),(R (R Z3965 u15 15) u79 79),(R u65 Z441 65)⟩,⟨(R u72 Z818 72),(R u43 Z2229 43),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1268,Z2623,Z1268,Z1268⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3016 u114 114) u126 126),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1739 98),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R u65 Z129 65)⟩,⟨(R (R Z561 u79 79) u107 107),Z2011,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,⟨(R u82 Z998 82),(R u62 (R u45 Z2332 45) 62),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1332 82),(R (R (R Z2722 u55 55) u61 61) u181 181),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1813 34),Z3496,(R u65 Z233 65)⟩,⟨(R u45 Z628 45),Z2100,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u87 Z1065 87),(R (R (R Z2459 u47 47) u64 64) u176 176),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R u32 Z1395 32),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u72 Z383 72),Z1881,Z3849,(R u72 Z383 72)⟩,⟨Z719,Z2166,Z719,Z719⟩,⟨Z1235,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1235,Z1235⟩,⟨(R Z1446 u96 96),(R (R Z2964 u123 123) u125 125),(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1948 98),(R (R Z3976 u15 15) u79 79),(R u65 Z449 65)⟩,⟨(R u82 Z907 82),(R u43 Z2233 43),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1277,(R (R Z2641 u119 119) u123 123),Z1277,Z1277⟩,⟨(R u62 Z1507 62),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1534,Z3111,(R u65 Z24 65)⟩,⟨Z497,(R (R (R Z1983 u47 47) u55 55) u167 167),Z4048,Z497⟩,⟨(R (R (R Z940 u17 17) u20 20) u23 23),Z2266,(R (R (R Z940 u17 17) u20 20) u23 23),(R (R (R Z940 u17 17) u20 20) u23 23)⟩,⟨(R u18 Z1302 18),Z2647,(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨(R u72 Z185 72),(R u43 Z1764 43),(R (R (R Z3316 u96 96) u120 120) u126 126),(R u72 Z185 72)⟩,⟨Z575,(R u56 Z2028 56),Z575,Z575⟩,⟨(R Z1021 u88 88),(R u62 Z2343 62),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2747 u119 119) u125 125),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u72 Z276 72),(R u98 Z1836 98),Z3632,(R u72 Z276 72)⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z2132 34),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1119 82),Z2468,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u32 Z1407 32),Z2922,(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R u34 Z1910 34),Z3924,(R (R u72 Z402 72) u88 88)⟩,⟨Z777,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z777,Z777⟩,⟨Z1251,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1251,Z1251⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),(R u62 Z2977 62),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1618 32),(R Z3119 u123 123),(R u1 Z102 1)⟩,⟨(R u43 Z516 43),Z1999,Z4112,(R u43 Z516 43)⟩,⟨Z951,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z951,Z951⟩,⟨(R u82 Z1319 82),Z2681,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1791,Z3327,(R u1 Z211 1)⟩,⟨Z612,(R u72 Z2044 72),Z612,Z612⟩,⟨(R u87 Z1052 87),(R (R Z2380 u109 109) u126 126),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1375,(R (R Z2752 u119 119) u125 125),Z1375,Z1375⟩⟩,⟨⟨Z300,(R u98 Z1841 98),Z3644,Z300⟩,⟨Z671,(R u98 Z2151 98),Z671,Z671⟩,⟨(R u87 Z1167 87),Z2483,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1428,Z2947,Z1428,Z1428⟩⟩,⟨⟨Z406,(R u98 Z1932 98),Z3945,Z406⟩,⟨(R (R Z799 u8 8) u15 15),(R u43 Z2226 43),(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,⟨Z1264,(R (R (R Z2616 u55 55) u59 59) u179 179),Z1264,Z1264⟩,⟨(R (R Z1495 u95 95) u125 125),Z2995,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u62 Z3194 62),(R u65 Z126 65)⟩,⟨Z541,(R Z2008 u119 119),Z4153,Z541⟩,⟨(R u87 Z962 87),Z2329,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R u82 Z1328 82),(R (R Z2699 u114 114) u120 120),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1799,Z3488,(R u65 Z227 65)⟩,⟨Z616,Z2064,Z616,Z616⟩,⟨Z1059,Z2448,Z1059,Z1059⟩,⟨(R (R Z1392 u95 95) u123 123),Z2789,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R u45 Z1860 45),Z3774,(R u87 (R u72 Z336 72) 87)⟩,⟨(R Z695 u142 142),(R u98 Z2160 98),(R Z695 u142 142),(R Z695 u142 142)⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2487,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩,⟨Z1440,(R (R Z2960 u123 123) u125 125),Z1440,Z1440⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1942 98),(R (R Z3969 u15 15) u79 79),(R u65 Z443 65)⟩,⟨(R u72 Z821 72),(R u43 Z2230 43),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1271,Z2624,Z1271,Z1271⟩,⟨Z1500,(R (R Z3017 u114 114) u126 126),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R u65 Z130 65)⟩,⟨(R (R Z563 u79 79) u107 107),(R u56 Z2014 56),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,⟨(R u82 Z1000 82),(R u62 (R u45 Z2335 45) 62),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1334 82),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1826 98),Z3498,(R u65 Z237 65)⟩,⟨(R u45 Z637 45),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1069,(R (R (R Z2460 u47 47) u64 64) u176 176),Z1069,Z1069⟩,⟨(R u32 Z1400 32),(R u56 (R u24 Z2872 24) 56),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨(R u72 Z384 72),Z1894,Z3854,(R u72 Z384 72)⟩,⟨Z720,(R u43 Z2172 43),Z720,Z720⟩,⟨Z1236,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1236,Z1236⟩,⟨Z1447,Z2965,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1950 98),(R (R Z3978 u15 15) u79 79),(R u65 Z450 65)⟩,⟨(R u82 Z910 82),Z2242,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1280,(R (R Z2642 u119 119) u123 123),Z1280,Z1280⟩,⟨(R u62 Z1510 62),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1548 u96 96) u126 126),Z3112,(R u65 Z25 65)⟩,⟨Z498,(R (R (R Z1984 u47 47) u55 55) u167 167),Z4056,Z498⟩,⟨(R u87 Z948 87),Z2267,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u18 Z1303 18),(R u56 Z2652 56),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u72 Z186 72),(R Z1769 u33 33),Z3317,(R u72 Z186 72)⟩,⟨Z584,Z2039,Z584,Z584⟩,⟨Z1023,(R u62 Z2345 62),Z1023,Z1023⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2748 u119 119) u125 125),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u72 Z287 72),(R u98 Z1837 98),Z3639,(R u72 Z287 72)⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z2134 34),(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1120 82),Z2470,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u32 Z1413 32),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R u34 Z1916 34),Z3928,(R (R u72 Z403 72) u88 88)⟩,⟨(R u32 Z789 32),(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨Z1254,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1254,Z1254⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),(R u62 Z2978 62),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 (R u24 Z1620 24) 32),(R Z3120 u123 123),(R u1 Z103 1)⟩,⟨(R u43 Z521 43),Z2002,Z4135,(R u43 Z521 43)⟩,⟨Z952,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z952,Z952⟩,⟨(R u82 Z1322 82),Z2682,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1794 u97 97) u107 107),Z3328,(R u1 Z213 1)⟩,⟨Z613,(R u72 Z2046 72),Z613,Z613⟩,⟨(R u87 Z1053 87),(R u127 Z2416 127),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1381,Z2753,Z1381,Z1381⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z1850,Z3756,(R u87 (R u72 Z329 72) 87)⟩,⟨Z674,(R u98 Z2152 98),Z674,Z674⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z2484,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z1429,Z2948,Z1429,Z1429⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1936 98),Z3952,(R u65 Z437 65)⟩,⟨(R u72 Z814 72),(R u43 Z2227 43),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1265,(R (R (R Z2619 u55 55) u59 59) u179 179),Z1265,Z1265⟩,⟨(R (R Z1496 u95 95) u125 125),Z3001,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1735 98),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R u65 Z127 65)⟩,⟨Z546,(R Z2009 u119 119),Z546,Z546⟩,⟨Z963,(R u45 Z2330 45),Z963,Z963⟩,⟨(R u82 Z1329 82),Z2700,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1800 34),Z3491,(R u65 Z231 65)⟩,⟨Z617,(R u45 (R u43 Z2065 43) 45),Z617,Z617⟩,⟨(R u87 Z1063 87),(R (R (R Z2456 u47 47) u64 64) u176 176),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R Z2800 u114 114) u120 120) u126 126),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u87 Z342 87),(R u45 Z1866 45),Z3800,(R u87 Z342 87)⟩,⟨Z717,(R u98 Z2161 98),Z717,Z717⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2488,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩,⟨(R Z1441 u96 96),(R (R Z2961 u123 123) u125 125),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1943 98),(R (R Z3972 u15 15) u79 79),(R u65 Z446 65)⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),(R u43 Z2231 43),(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50)⟩,⟨Z1273,Z2630,Z1273,Z1273⟩,⟨(R u32 Z1501 32),Z3071,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨Z139,Z1746,(R u127 Z3251 127),Z139⟩,⟨(R (R Z564 u79 79) u107 107),(R u56 Z2017 56),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R u82 Z1010 82),(R u62 (R u45 Z2337 45) 62),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1337,(R (R (R Z2726 u55 55) u61 61) u181 181),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1827 98),Z3521,(R u65 Z238 65)⟩,⟨(R u45 Z638 45),(R (R (R Z2116 u97 97) u107 107) u109 109),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R Z1074 u81 81),Z2462,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u32 Z1401 32),(R u56 (R u24 Z2875 24) 56),(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z1900 u97 97) u109 109),Z3866,(R u72 Z386 72)⟩,⟨Z721,(R u43 Z2174 43),Z721,Z721⟩,⟨Z1239,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1239,Z1239⟩,⟨Z1455,(R u62 Z2966 62),Z1455,Z1455⟩⟩,⟨⟨(R u65 Z452 65),Z1958,(R (R Z3979 u15 15) u79 79),(R u65 Z452 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2261,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1282 u81 81),(R Z2643 u119 119),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1552 u96 96) u126 126),Z3115,(R u65 Z28 65)⟩,⟨(R Z509 u66 66),Z1988,Z4060,(R Z509 u66 66)⟩,⟨(R u87 Z949 87),Z2268,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u18 Z1306 18),(R u56 Z2664 56),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1778,Z3319,(R Z191 u66 66)⟩,⟨Z606,(R u72 Z2041 72),Z606,Z606⟩,⟨(R (R (R Z1046 u17 17) u22 22) u23 23),Z2368,(R (R (R Z1046 u17 17) u22 22) u23 23),(R (R (R Z1046 u17 17) u22 22) u23 23)⟩,⟨Z1369,(R (R Z2750 u119 119) u125 125),Z1369,Z1369⟩⟩,⟨⟨(R u72 Z288 72),(R u98 Z1838 98),Z3641,(R u72 Z288 72)⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z2145 98),(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z1121 82),Z2475,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1423,(R (R (R Z2935 u59 59) u61 61) u185 185),Z1423,Z1423⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R u34 Z1918 34),Z3931,(R (R u72 Z404 72) u88 88)⟩,⟨(R u32 Z793 32),Z2223,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R Z1259 u17 17),Z2594,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z1478,(R Z2989 u50 50),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 (R u24 Z1623 24) 32),(R Z3121 u123 123),(R u65 Z115 65)⟩,⟨(R u43 Z522 43),(R Z2005 u119 119),Z4136,(R u43 Z522 43)⟩,⟨(R u87 Z960 87),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u82 Z1323 82),Z2693,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1796 u97 97) u107 107),Z3473,(R u65 Z225 65)⟩,⟨Z614,(R u72 Z2052 72),Z614,Z614⟩,⟨Z1057,(R (R (R Z2430 u79 79) u107 107) u109 109),Z1057,Z1057⟩,⟨(R (R Z1389 u95 95) u123 123),(R u62 (R u56 Z2755 56) 62),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u72 Z330 72),Z1852,Z3765,(R u72 Z330 72)⟩,⟨Z675,(R u98 Z2154 98),Z675,Z675⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2485,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩,⟨Z1430,Z2958,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1937 98),(R (R Z3964 u15 15) u79 79),(R u65 Z440 65)⟩,⟨Z816,(R u43 Z2228 43),Z816,Z816⟩,⟨Z1267,(R (R (R Z2620 u55 55) u59 59) u179 179),Z1267,Z1267⟩,⟨(R (R Z1497 u95 95) u125 125),Z3007,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1736 98),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R u65 Z128 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R Z2010 u119 119),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨(R Z967 u81 81),(R u45 Z2331 45),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u82 Z1331 82),(R (R (R Z2721 u55 55) u61 61) u181 181),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1810 34),Z3495,(R u65 Z232 65)⟩,⟨Z618,(R u45 (R u43 Z2076 43) 45),Z618,Z618⟩,⟨(R u87 Z1064 87),(R (R (R Z2458 u47 47) u64 64) u176 176),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1394,(R (R (R Z2801 u114 114) u120 120) u126 126),Z1394,Z1394⟩⟩,⟨⟨(R u87 Z345 87),(R u45 Z1867 45),Z3848,(R u87 Z345 87)⟩,⟨Z718,(R u98 Z2163 98),Z718,Z718⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2499,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R Z1442 u96 96),(R Z2962 u123 123),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1944 98),(R (R Z3975 u15 15) u79 79),(R u65 Z447 65)⟩,⟨(R u82 Z906 82),(R u43 Z2232 43),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1274,Z2636,Z1274,Z1274⟩,⟨(R u62 (R u32 Z1504 32) 62),Z3086,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R u43 Z1751 43),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R u72 Z172 72)⟩,⟨Z565,(R u56 Z2019 56),Z565,Z565⟩,⟨(R u82 Z1011 82),(R u62 (R u45 Z2339 45) 62),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1341,Z2736,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1828 98),Z3553,(R u65 Z239 65)⟩,⟨Z650,Z2117,Z650,Z650⟩,⟨(R u82 Z1107 82),Z2463,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1404,(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z1404,Z1404⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z1903 u97 97) u109 109),Z3868,(R u72 Z392 72)⟩,⟨Z722,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z722,Z722⟩,⟨Z1247,Z2525,Z1247,Z1247⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),Z2969,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩,⟨⟨Z486,(R (R (R Z1979 u47 47) u55 55) u167 167),Z4041,Z486⟩,⟨Z917,Z2262,Z917,Z917⟩,⟨(R Z1285 u81 81),(R (R Z2645 u119 119) u123 123),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
