import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2419808 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12886237248) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167055019) (lf 114912858300559) (lf 139104664395965)) (node (node (lf 9961593089371192508422) (lf 12885835840) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 9002857885867424759956) (lf 5973385241) (lf 3309867)) (node (lf 101715094462613) (lf 106115557187765) (lf 12987084340327049003040) (lf 3539297)) (node (lf 2214846481) (lf 5436416009) (lf 130307900154029) (lf 128652524994576))) (node (node (node (lf 4765048839) (lf 16912769148) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 5436416017) (lf 8658034753)) (node (node (lf 720655664502898824) (lf 131955220676686) (lf 720655664502898824) (lf 720655664502898824)) (lf 66524279136281) (lf 12765570287955625000986) (lf 3440955)) (node (lf 32437673615379) (lf 7084401006900703232156) (lf 57731273482311) (lf 3309933)) (node (lf 319523) (lf 58829979639883) (lf 132506990739664) (lf 10201382936))) (node (node (node (lf 900812294115631238) (lf 12885426230) (lf 900812294115631238) (lf 900812294115631238)) (lf 32439284441139) (lf 14698586323) (lf 3547567)) (node (node (lf 12013707411) (lf 16107044965) (lf 12013707411) (lf 12013707411)) (lf 1414163272303001642) (lf 8389369947) (lf 3260741)) (node (lf 981886983818403978) (lf 106115490054304) (lf 108807751488355205353373736) (lf 3252619)) (node (lf 1876141) (lf 981897982156300426) (lf 66528306159669) (lf 10469810204))) (node (node (node (lf 11476885643) (lf 12483076154) (lf 11476885643) (lf 11476885643)) (lf 7852171315) (lf 14832804051) (lf 3440927)) (node (node (lf 117108525703317) (lf 138554169589866) (lf 117108525703317) (lf 117108525703317)) (lf 68723839311931) (lf 139103053652125) (lf 3277139)) (node (lf 18144022454295) (lf 56630151028807) (lf 68727060930667) (lf 3441023)) (node (lf 7046897705) (lf 13758980237) (lf 66528305946681) (lf 14630469662)))) (node (node (node (node (lf 1204363) (lf 1876003) (lf 1204363) (lf 1204363)) (lf 8633913990596238000266) (lf 936862535504150670) (lf 139104597278908)) (node (node (lf 113809185431687) (lf 14630469699) (lf 113809185431687) (lf 113809185431687)) (lf 30239992635415) (lf 8120901657) (lf 3277107)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 63229100089443) (lf 3424615)) (node (lf 2214830097) (lf 14564270279) (lf 8855504637150434525356) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 1425475) (lf 11208351879) (lf 11208351879)) (lf 96218677297294) (lf 114912858316945) (lf 3162371)) (node (node (lf 936836693155233928) (lf 14630559834) (lf 936836693155233928) (lf 936836693155233928)) (lf 66524816023577) (lf 121510733439131) (lf 3178813)) (node (lf 50031738740763) (lf 1581121) (lf 1612345848116068390) (lf 3441009)) (node (lf 1368227) (lf 99739700883462732043010058) (lf 132506990739664) (lf 10201530392))) (node (node (node (lf 2885804043) (lf 827446) (lf 2885804043) (lf 2885804043)) (lf 32439284424723) (lf 119860996235410) (lf 3244303)) (node (node (lf 12013756563) (lf 983141) (lf 12013756563) (lf 12013756563)) (lf 103916399648939) (lf 8389369933) (lf 3211591)) (node (lf 85837127663781805736280076) (lf 581699) (lf 59930565173291) (lf 3506553)) (node (lf 56628540153895) (lf 1679437) (lf 66528305913909) (lf 131951865233436))) (node (node (node (lf 86321394720907) (lf 131953878499386) (lf 86321394720907) (lf 86321394720907)) (lf 7852236853) (lf 14564368533) (lf 3195173)) (node (node (lf 17044108140563) (lf 983154) (lf 17044108140563) (lf 17044108140563)) (lf 68723570860077) (lf 778319) (lf 3359067)) (node (lf 10551960966121102983182) (lf 12027736542807803314182) (lf 68726792478765) (lf 83572547584016)) (node (lf 15637881001) (lf 15906611405) (lf 13872528070710125199416) (lf 15704342558)))) (node (node (node (node (lf 1105927) (lf 15704809578) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 1712209) (lf 1056863)) (node (node (lf 783705509597364358) (lf 16107044931) (lf 783705509597364358) (lf 783705509597364358)) (lf 1396146124410372118) (lf 14564270233) (lf 3359031)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 827491) (lf 3342697)) (node (lf 4362346513) (lf 15638077641) (lf 62129722695761) (lf 11678187544))) (node (node (node (lf 1122313) (lf 1876142) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 132505178579089) (lf 3260675)) (node (node (lf 1812111379) (lf 131956025983066) (lf 1812111379) (lf 1812111379)) (lf 106115288604825) (lf 990912328639266970) (lf 3375425)) (node (lf 102814874558603) (lf 35737953509409) (lf 62129454243913) (lf 3391859)) (node (lf 434221) (lf 129206509478091) (lf 63228563054643) (lf 10940022812))) (node (node (node (lf 5033517067) (lf 16107044918) (lf 5033517067) (lf 5033517067)) (lf 92484965266054652776169490) (lf 7852433491) (lf 3211543)) (node (node (lf 46732801122323) (lf 15704342630) (lf 46732801122323) (lf 46732801122323)) (lf 103366643826858) (lf 68725718491165) (lf 3195211)) (node (lf 121506572181645) (lf 630857) (lf 1630362445917274154) (lf 3375485)) (node (lf 96218610196615) (lf 5167996941) (lf 139104664330421) (lf 286750))) (node (node (node (lf 918828891648401546) (lf 12885450816) (lf 918828891648401546) (lf 918828891648401546)) (lf 12148170901) (lf 9003002018649834406036) (lf 3326245)) (node (lf 30238650327047) (lf 35738221912093) (lf 6375989279) (lf 3293533)) (node (lf 18144022470681) (lf 13893165191) (lf 110016382146554406048989228) (lf 11678122000)) (node (lf 58827831861259) (lf 44535523139599) (lf 68727329366109) (lf 16912449566)))) (node (node (node (node (lf 2617368583) (lf 1335410) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 5436465169) (lf 1056893)) (node (node (lf 82209907429028706310520840) (lf 13825253454) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 35737953558569) (lf 51133398278171) (lf 3522871)) (node (lf 17044376608779) (lf 139101174472877) (lf 1876195) (lf 3457387)) (node (lf 106113677861009) (lf 1663051) (lf 13577380161132188991568) (lf 113259898847256))) (node (node (node (lf 110511187370119) (lf 1425522) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446953) (lf 1728595) (lf 3416479)) (node (node (lf 5570224147) (lf 835685) (lf 5570224147) (lf 5570224147)) (lf 33539064487979) (lf 120410617757850) (lf 3547567)) (node (lf 120409073868939) (lf 11806492703664302850080) (lf 66528037642313) (lf 3178869)) (node (lf 1417385) (lf 129207314800843) (lf 1666395090623021106) (lf 105563585773596))) (node (node (node (lf 13624254603) (lf 105565599039546) (lf 13624254603) (lf 13624254603)) (lf 98968060313746) (lf 7852499029) (lf 3244315)) (node (node (lf 117108257235091) (lf 16912449638) (lf 117108257235091) (lf 117108257235091)) (lf 1548349) (lf 139103053766861) (lf 3490127)) (node (lf 8117414157133615939732) (lf 1745101) (lf 129758144512170) (lf 3539325)) (node (lf 3825541159) (lf 7315628109) (lf 1135041811574325428) (lf 12482723870))) (node (node (node (lf 17043571204103) (lf 15369502784) (lf 17043571204103) (lf 17043571204103)) (lf 16443187381) (lf 1728663) (lf 3326247)) (node (lf 83573018345606) (lf 68723570745373) (lf 6241853521) (lf 3408225)) (node (lf 18144022437905) (lf 5973286983) (lf 132507057873101) (lf 113259361976336)) (node (lf 96218878664843) (lf 12322848423588720623630) (lf 14020102025498824900700) (lf 1335350))))) (node (node (node (node (node (lf 1138823) (lf 13825064995) (lf 1138823) (lf 1138823)) (lf 129204361715851) (lf 114912858267791) (lf 139104127525053)) (node (node (lf 96216999387275) (lf 12885884992) (lf 96216999387275) (lf 96216999387275)) (lf 31339772796967) (lf 66526426865689) (lf 3326251)) (node (lf 101715094462601) (lf 106115557187757) (lf 12987084340327048937504) (lf 3309923)) (node (lf 4362346527) (lf 7047159881) (lf 139104396091597) (lf 131951059927056))) (node (node (node (lf 9597689991) (lf 1425462) (lf 9597689991) (lf 9597689991)) (lf 96218744414351) (lf 7583965201) (lf 1056881)) (node (node (lf 7674566190327676371080) (lf 13825359950) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 66524816023605) (lf 12765570287955624935450) (lf 3473723)) (node (lf 50029859659795) (lf 9298023808194401697964) (lf 57731273482279) (lf 3342701)) (node (lf 352291) (lf 50033081278475) (lf 16175169768) (lf 128653061865496))) (node (node (node (lf 1138699) (lf 548918) (lf 1138699) (lf 1138699)) (lf 63225610018867) (lf 14295916691) (lf 3383707)) (node (node (lf 14161191059) (lf 16108003440) (lf 14161191059) (lf 14161191059)) (lf 1414163272303001626) (lf 6241869853) (lf 3293509)) (node (lf 981886983751221386) (lf 12953551008) (lf 132506789159081) (lf 3375481)) (node (lf 1876149) (lf 1053955576194228362) (lf 68727329415253) (lf 15369207836))) (node (node (node (lf 13624369291) (lf 15369453626) (lf 13624369291) (lf 13624369291)) (lf 4094107701) (lf 16443416787) (lf 3490079)) (node (node (lf 954862087250813074) (lf 16107061360) (lf 954862087250813074) (lf 954862087250813074)) (lf 33539064504349) (lf 1135028616763703500) (lf 3293523)) (node (lf 18144022454287) (lf 43435608825863) (lf 62129722712141) (lf 3473791)) (node (lf 12416524455) (lf 14832771277) (lf 70926621024313) (lf 827422)))) (node (node (node (node (lf 1335435) (lf 835619) (lf 1335435) (lf 1335435)) (lf 3288703019) (lf 114363102478478) (lf 139104060407996)) (node (node (lf 113811198713999) (lf 1876035) (lf 113811198713999) (lf 113811198713999)) (lf 1396146674501828646) (lf 66526426767385) (lf 3309875)) (node (lf 7969714099905612644488) (lf 139100906021045) (lf 106993846205060452603936802) (lf 3457383)) (node (lf 4362346525) (lf 15638012103) (lf 9298226494919463764140) (lf 85772107743256))) (node (node (node (lf 13355835527) (lf 13825851470) (lf 13355835527) (lf 13355835527)) (lf 11745443982) (lf 132505178595529) (lf 3187075)) (node (node (lf 936836693155217544) (lf 15369715802) (lf 936836693155217544) (lf 936836693155217544)) (lf 66524279021593) (lf 121510733373595) (lf 3277117)) (node (lf 85232590957988797898440714) (lf 35738222010417) (lf 1612345298024710182) (lf 3457393)) (node (lf 1400995) (lf 99740291179273090748661770) (lf 64329148555347) (lf 138548666662936))) (node (node (node (lf 5033287691) (lf 1876022) (lf 5033287691) (lf 5033287691)) (lf 63225878470707) (lf 1744981) (lf 3375377)) (node (node (lf 14161240211) (lf 1876088) (lf 14161240211) (lf 14161240211)) (lf 103916399583387) (lf 6241755165) (lf 3293511)) (node (lf 121506840682651) (lf 614467) (lf 59930564976683) (lf 3539321)) (node (lf 56628540137479) (lf 5436448843) (lf 112434528969722038816768052) (lf 10469916700))) (node (node (node (lf 95118293049483) (lf 12483182650) (lf 95118293049483) (lf 95118293049483)) (lf 93091568025198314593337364) (lf 16443482325) (lf 3227941)) (node (node (lf 17044108140551) (lf 16912449650) (lf 17044108140551) (lf 17044108140551)) (lf 68723570860061) (lf 778271) (lf 3391835)) (node (lf 10551960966121102950414) (lf 13893181639) (lf 59930564993069) (lf 85771570872336)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 13872528070710125068344) (lf 16107044894)))) (node (node (node (node (lf 1006706695) (lf 16107044899) (lf 1006706695) (lf 1006706695)) (lf 3288702989) (lf 5436465229) (lf 25636634718)) (node (node (lf 927820697673220230) (lf 933955) (lf 927820697673220230) (lf 927820697673220230)) (lf 1515577) (lf 119311240331416) (lf 3408183)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 860261) (lf 3359083)) (node (lf 88521223381137) (lf 15638143177) (lf 62129722695729) (lf 10200989720))) (node (node (node (lf 9740205152083657170950) (lf 1425510) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 62126769446957) (lf 132505178546321) (lf 3293443)) (node (node (lf 3422724115) (lf 14630666330) (lf 3422724115) (lf 3422724115)) (lf 105565532881064) (lf 120960977617050) (lf 3408193)) (node (lf 120407060603019) (lf 11806492703664571351088) (lf 62129454243881) (lf 3424627)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 1666395641519816786) (lf 11678220316))) (node (node (node (lf 9597722763) (lf 933942) (lf 9597722763) (lf 9597722763)) (lf 92487031319405306755432466) (lf 6241853525) (lf 3375385)) (node (node (lf 10182981059645553156114) (lf 16107044966) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 103366643826842) (lf 105181121517887267174711324) (lf 3244363)) (node (lf 121508719730837) (lf 11953940565911115726914) (lf 1630361895557480490) (lf 3391869)) (node (lf 92370185240710) (lf 6241787981) (lf 138554908639412) (lf 1335326))) (node (node (node (lf 918828892453707914) (lf 113262583201856) (lf 918828892453707914) (lf 918828892453707914)) (lf 16443154611) (lf 1777875) (lf 3162407)) (node (lf 10256632912558071889926) (lf 68723839311917) (lf 6376104025) (lf 3342685)) (node (lf 18144022470673) (lf 113263121064070) (lf 110016824868412175078228012) (lf 9664118800)) (node (lf 10994520700901422022666) (lf 43435743043599) (lf 68727329366077) (lf 1425443)))) (node (node (node (node (lf 4764852231) (lf 983075) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 7583965261) (lf 8658067521)) (node (node (lf 114908697059469) (lf 15369617486) (lf 114908697059469) (lf 114908697059469)) (lf 35737953558553) (lf 51133398212635) (lf 3211577)) (node (lf 32437673631771) (lf 139101174472861) (lf 1908965) (lf 3539307)) (node (lf 88521156264080) (lf 50033081294923) (lf 13577380161132188991536) (lf 119856968712216))) (node (node (node (lf 92919001391241) (lf 1425528) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 63228026200147) (lf 3449251)) (node (node (lf 3422773267) (lf 1876070) (lf 3422773267) (lf 3422773267)) (lf 33539064487963) (lf 1810525) (lf 3178821)) (node (lf 837755303000948874) (lf 106115557171361) (lf 66528037642281) (lf 3277173)) (node (lf 1482921) (lf 120410416439435) (lf 2007157) (lf 10469531676))) (node (node (node (lf 10403045515) (lf 12482797626) (lf 10403045515) (lf 10403045515)) (lf 1482805) (lf 6241820693) (lf 3490077)) (node (node (lf 99516339626131) (lf 131957099724906) (lf 99516339626131) (lf 99516339626131)) (lf 35738222026805) (lf 121510733389981) (lf 3244369)) (node (lf 8117414157133615939724) (lf 1876181) (lf 129758144315562) (lf 3359103)) (node (lf 7046766631) (lf 14027432139) (lf 70926621122617) (lf 12885426206))) (node (node (node (lf 43432789811215) (lf 12885737536) (lf 43432789811215) (lf 43432789811215)) (lf 12685058197) (lf 118761350283414) (lf 3162411)) (node (lf 1253401) (lf 95507501207548606221221916) (lf 6241853473) (lf 3440993)) (node (lf 35736342749209) (lf 7047028807) (lf 132507057873069) (lf 119856431841296)) (node (lf 129204361732267) (lf 12322848423588720590862) (lf 14020102025498824900668) (lf 12482723875))))) (node (node (node (node (node (lf 1204359) (lf 14630469667) (lf 1204359) (lf 1204359)) (lf 6862972516324592599178) (lf 113813078204559) (lf 139104597410012)) (node (node (lf 113809185431691) (lf 138551351017536) (lf 113809185431691) (lf 113809185431691)) (lf 31339772796951) (lf 8120901705) (lf 3211569)) (node (lf 119309428007063) (lf 106115557187741) (lf 12987084340326780502048) (lf 3342691)) (node (lf 35736342732825) (lf 7047028745) (lf 139104396091565) (lf 9664610320))) (node (node (node (lf 11208302727) (lf 12483674170) (lf 11208302727) (lf 11208302727)) (lf 96218677297294) (lf 101553901283135817486237712) (lf 8657969217)) (node (node (lf 936828446616682632) (lf 13825409102) (lf 936828446616682632) (lf 936828446616682632)) (lf 66524279119897) (lf 12765570287405265141786) (lf 3506491)) (node (lf 32437673615371) (lf 9298010295745849426076) (lf 1612345848116297798) (lf 3285391)) (node (lf 417827) (lf 58829174300683) (lf 16175169744) (lf 131951596797976))) (node (node (node (lf 1006739467) (lf 13825065014) (lf 1006739467) (lf 1006739467)) (lf 32439150206995) (lf 120410819158163) (lf 3326217)) (node (node (lf 10403111059) (lf 933989) (lf 10403111059) (lf 10403111059)) (lf 1414163272302936090) (lf 8389369941) (lf 3342661)) (node (lf 1286173) (lf 12953518240) (lf 128108407095464) (lf 3424633)) (node (lf 1026919682631073954) (lf 1053962173263995018) (lf 68727597867093) (lf 10469818396))) (node (node (node (lf 13624500363) (lf 12483084346) (lf 13624500363) (lf 13624500363)) (lf 3825639445) (lf 14832836821) (lf 3522847)) (node (node (lf 954862087519248530) (lf 16107110512) (lf 954862087519248530) (lf 954862087519248530)) (lf 68723570860085) (lf 995415378645057692) (lf 3342675)) (node (lf 17044242358287) (lf 56630151012359) (lf 62129722712109) (lf 3506559)) (node (lf 11342766217) (lf 15906513101) (lf 66527500640313) (lf 1875998)))) (node (node (node (node (lf 1335443) (lf 1335398) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 114363102445710) (lf 1139544861982818492)) (node (node (lf 113811198697611) (lf 835651) (lf 113811198697611) (lf 113811198697611)) (lf 1396146674501828630) (lf 12691900403601361141784) (lf 3326259)) (node (lf 7969822190145161576596) (lf 103916399599773) (lf 15302680738) (lf 3211625)) (node (lf 2214797329) (lf 13490512009) (lf 9298240007367613317292) (lf 10200793112))) (node (node (node (lf 11208417415) (lf 14631157850) (lf 11208417415) (lf 11208417415)) (lf 11745411214) (lf 114912858284177) (lf 3195139)) (node (node (lf 1204243) (lf 14630568026) (lf 1204243) (lf 1204243)) (lf 94298575369917379513745432) (lf 120410684874907) (lf 3326269)) (node (lf 102814874558611) (lf 35738222010401) (lf 1908841) (lf 3482023)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 64329148555315) (lf 10469228572))) (node (node (node (lf 2885902347) (lf 835638) (lf 2885902347) (lf 2885902347)) (lf 63225610002451) (lf 5973385299) (lf 3178773)) (node (node (lf 14161436819) (lf 16912449637) (lf 14161436819) (lf 14161436819)) (lf 102816351084699) (lf 8389369885) (lf 3342663)) (node (lf 86322065875085) (lf 680003) (lf 1630362445917470794) (lf 3187075)) (node (lf 10846928731713944436742) (lf 6241755211) (lf 112434676543674628493180980) (lf 10469965852))) (node (node (node (lf 95118293082253) (lf 12483231802) (lf 95118293082253) (lf 95118293082253)) (lf 12416622771) (lf 14832803989) (lf 3260709)) (node (node (lf 30238650343447) (lf 16912449656) (lf 30238650343447) (lf 30238650343447)) (lf 35738221977629) (lf 6376087631) (lf 3490139)) (node (lf 10551960965571011592206) (lf 113812943986823) (lf 68727060930637) (lf 9663922192)) (node (lf 1400875) (lf 1695823) (lf 13872528070709319761976) (lf 933918)))) (node (node (node (node (lf 2617319431) (lf 16107462768) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 5436465225) (lf 8658067577)) (node (node (lf 927837190347636870) (lf 983107) (lf 927837190347636870) (lf 927837190347636870)) (lf 35737953558581) (lf 1794139) (lf 3424567)) (node (lf 1269787) (lf 139101174472885) (lf 893029) (lf 3391851)) (node (lf 106113677893785) (lf 14564270217) (lf 62129722499121) (lf 102264782405656))) (node (node (node (lf 84122371432583) (lf 15704899690) (lf 84122371432583) (lf 84122371432583)) (lf 62125695672337) (lf 941365585509941392) (lf 3326211)) (node (node (lf 1812127763) (lf 14630715482) (lf 1812127763) (lf 1812127763)) (lf 101716906541208) (lf 120960977551514) (lf 3440961)) (node (lf 120409073885339) (lf 11806492703664571351072) (lf 66527500755017) (lf 3473779)) (node (lf 1417379) (lf 120410282221707) (lf 1666395641519816754) (lf 10469425180))) (node (node (node (lf 10403029131) (lf 983094) (lf 10403029131) (lf 10403029131)) (lf 102816485367955) (lf 7852466261) (lf 3490073)) (node (node (lf 86321931657363) (lf 933990) (lf 86321931657363) (lf 86321931657363)) (lf 103366643761306) (lf 139103053766869) (lf 3342667)) (node (lf 6936696433977169445004) (lf 1679561) (lf 130307900137643) (lf 3416479)) (node (lf 1384489) (lf 7315529805) (lf 134705476960436) (lf 1425438))) (node (node (node (lf 1171471) (lf 119859653066816) (lf 1171471) (lf 1171471)) (lf 12685090997) (lf 1777863) (lf 3211559)) (node (lf 10268893331) (lf 68723839311901) (lf 6376104017) (lf 3318163)) (node (lf 35736342749213) (lf 1646665) (lf 110016824881924623227781164) (lf 102264245534736)) (node (lf 10994736873683535806474) (lf 12322848423588720623686) (lf 68727329235005) (lf 1425571)))) (node (node (node (node (lf 2617434119) (lf 1335416) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 5436448785) (lf 8658034801)) (node (node (lf 114909770817679) (lf 13825261646) (lf 114909770817679) (lf 114909770817679)) (lf 66524816023607) (lf 50033349713947) (lf 3359035)) (node (lf 50029859676187) (lf 139100905971869) (lf 1941733) (lf 3178861)) (node (lf 105563922071704) (lf 58829174317131) (lf 13577380161132188794928) (lf 10201374744))) (node (node (node (lf 110511187435657) (lf 16912859260) (lf 110511187435657) (lf 110511187435657)) (lf 11216124826914660876304) (lf 63228026183699) (lf 3482023)) (node (node (lf 5570453523) (lf 15704342629) (lf 5570453523) (lf 5570453523)) (lf 33539064422427) (lf 6241869909) (lf 3195205)) (node (lf 981870491076804746) (lf 106115490054304) (lf 108807456308923179341512744) (lf 3309941)) (node (lf 1876137) (lf 129206509461643) (lf 68727597867123) (lf 113260167282716))) (node (node (node (lf 11476787339) (lf 113262180548666) (lf 11476787339) (lf 11476787339)) (lf 3825639475) (lf 7852433429) (lf 3359007)) (node (node (lf 117108525670547) (lf 15704408170) (lf 117108525670547) (lf 117108525670547)) (lf 35738222026797) (lf 139103053766813) (lf 3260753)) (node (lf 8117414155484147122316) (lf 125358554317000) (lf 129207784521898) (lf 3383707)) (node (lf 3825606697) (lf 14832738507) (lf 66528306077785) (lf 548894))) (node (node (node (lf 43432789794827) (lf 128655746220096) (lf 43432789794827) (lf 43432789794827)) (lf 16443220149) (lf 1777753) (lf 3244331)) (node (lf 84628054252200188107210772) (lf 95509714816837451367415836) (lf 6241787937) (lf 3490145)) (node (lf 2214846489) (lf 5973352521) (lf 139104127639757) (lf 15369109520)) (node (lf 102815948431499) (lf 12322848423038629232654) (lf 14020102025498824769596) (lf 12483584058))))) (node (node (node (node (node (lf 1335431) (lf 14631067738) (lf 1335431) (lf 1335431)) (lf 8633859947400709554314) (lf 114363102478534) (lf 139104597409980)) (node (node (lf 96216999387271) (lf 13825065027) (lf 96216999387271) (lf 96216999387271)) (lf 31339772698647) (lf 5973286937) (lf 3162419)) (node (lf 119307280490633) (lf 139101174472891) (lf 12987084339227268874272) (lf 3408231)) (node (lf 2214830105) (lf 14027399367) (lf 9298240007368016167116) (lf 9664659472))) (node (node (node (lf 10134610055) (lf 12886327360) (lf 10134610055) (lf 10134610055)) (lf 11745444006) (lf 132505178595533) (lf 1056833)) (node (node (lf 936836693155233932) (lf 138552290541646) (lf 936836693155233932) (lf 936836693155233932)) (lf 66524816023593) (lf 121510733439179) (lf 3522875)) (node (lf 50029859659787) (lf 9298023808193998979228) (lf 1612345848116297766) (lf 3375473)) (node (lf 811043) (lf 58829979607051) (lf 16175136976) (lf 10201481240))) (node (node (node (lf 1812062219) (lf 14630469686) (lf 1812062219) (lf 1812062219)) (lf 63225878454323) (lf 14698569875) (lf 3211535)) (node (node (lf 12013723795) (lf 1876082) (lf 12013723795) (lf 12013723795)) (lf 1414162721943142426) (lf 6241820701) (lf 3162439)) (node (lf 85837127663781805736280084) (lf 106115490054304) (lf 1925227) (lf 3449251)) (node (lf 1368103) (lf 1053962173398212746) (lf 68727597867061) (lf 128653330300956))) (node (node (node (lf 7453250302387237781643) (lf 128655343566906) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852204085) (lf 16443449557) (lf 3178789)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 33539064438813) (lf 778331) (lf 3211609)) (node (lf 10551960966121102983190) (lf 12027628456416746422278) (lf 68726792478797) (lf 3539327)) (node (lf 15637749927) (lf 14027432077) (lf 13872528070710125199448) (lf 835614)))) (node (node (node (node (lf 89070240874630) (lf 15704342563) (lf 89070240874630) (lf 89070240874630)) (lf 7315234859) (lf 113813011087502) (lf 1139544861982818492)) (node (node (lf 113811198697607) (lf 15704342595) (lf 113811198697607) (lf 113811198697607)) (lf 1396146674501730326) (lf 14564368537) (lf 3391797)) (node (lf 7969822186296669536392) (lf 139100906021037) (lf 1876069) (lf 3309929)) (node (lf 4362346521) (lf 14564335817) (lf 1974385) (lf 10200834072))) (node (node (node (lf 13356032135) (lf 1425509) (lf 13356032135) (lf 13356032135)) (lf 96218677297294) (lf 132505178595473) (lf 3227907)) (node (node (lf 1543675923) (lf 128657491050586) (lf 1543675923) (lf 1543675923)) (lf 106115288703129) (lf 120960977617098) (lf 3350935)) (node (lf 120407060603027) (lf 35738221944865) (lf 66528037642343) (lf 3359091)) (node (lf 1859747) (lf 120410416455883) (lf 64329148424243) (lf 10469269532))) (node (node (node (lf 5033385995) (lf 15704342582) (lf 5033385995) (lf 5033385995)) (lf 63225878437907) (lf 6241820755) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 16913309820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846779546229620890) (lf 68725718556701) (lf 3162443)) (node (lf 121508719763613) (lf 811075) (lf 1630362445917470762) (lf 3219847)) (node (lf 10847144904496058220550) (lf 7315497035) (lf 112434676557187076642734132) (lf 138548935098396))) (node (node (node (lf 112710479126669) (lf 138550948364346) (lf 112710479126669) (lf 112710479126669)) (lf 12685058227) (lf 16443416725) (lf 3309861)) (node (lf 30238650327059) (lf 68723839311925) (lf 6376087583) (lf 3244381)) (node (lf 1318945) (lf 13490512007) (lf 68727060930605) (lf 10939924496)) (node (lf 58827831877675) (lf 44535523139655) (lf 2072701) (lf 983070)))) (node (node (node (node (lf 1543626759) (lf 933923) (lf 1543626759) (lf 1543626759)) (lf 7315365933) (lf 7583965263) (lf 8658067569)) (node (node (lf 44533509398543) (lf 119860592590926) (lf 44533509398543) (lf 44533509398543)) (lf 66524279136309) (lf 51133398278219) (lf 3506487)) (node (lf 17044376608787) (lf 106115557073053) (lf 958565) (lf 3441003)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 62129454063665) (lf 105563317338136))) (node (node (node (lf 92919001325703) (lf 16107552880) (lf 92919001325703) (lf 92919001325703)) (lf 35737416572945) (lf 1080978823225868432) (lf 3350935)) (node (node (lf 3422740499) (lf 138553095848026) (lf 3422740499) (lf 3422740499)) (lf 1531963) (lf 990912328639266970) (lf 3522881)) (node (lf 120409073868947) (lf 11806492703664571285536) (lf 66527500754985) (lf 3539315)) (node (lf 1482915) (lf 129206375243915) (lf 1666395641519685682) (lf 102265050841116))) (node (node (node (lf 11476770955) (lf 16912449590) (lf 11476770955) (lf 11476770955)) (lf 102266662445218) (lf 5973385237) (lf 3522841)) (node (node (lf 99516071190675) (lf 983142) (lf 99516071190675) (lf 99516071190675)) (lf 102816283967642) (lf 121510733455517) (lf 3457359)) (node (lf 8117288054694580748428) (lf 1745097) (lf 129758144512202) (lf 3441021)) (node (lf 3288670247) (lf 5436448781) (lf 1135041811574325428) (lf 442398))) (node (node (node (lf 17043571204107) (lf 12885729344) (lf 17043571204107) (lf 17043571204107)) (lf 12416622741) (lf 1728711) (lf 3309863)) (node (lf 10268893319) (lf 68723570810909) (lf 6376103969) (lf 3375457)) (node (lf 2214846493) (lf 5436416071) (lf 139104396091627) (lf 105562780467216)) (node (lf 102816082665643) (lf 100948774286038799349235726) (lf 68726792364093) (lf 442403)))) (node (node (node (node (lf 4764917767) (lf 16912449571) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 7583965257) (lf 1056889)) (node (node (lf 114908697043081) (lf 128656685744206) (lf 114908697043081) (lf 114908697043081)) (lf 66524279136297) (lf 12765570287955625001034) (lf 3391803)) (node (lf 50031738724379) (lf 139100905906333) (lf 2007269) (lf 3244397)) (node (lf 105563922071696) (lf 58829979623499) (lf 13577380161131920359472) (lf 15369175064))) (node (node (node (lf 110512261177481) (lf 12482723894) (lf 110512261177481) (lf 110512261177481)) (lf 1466419) (lf 12470404363979179180050) (lf 3514795)) (node (node (lf 10403094675) (lf 15705350250) (lf 10403094675) (lf 10403094675)) (lf 32439015923739) (lf 6241869901) (lf 3227973)) (node (lf 981886983818403986) (lf 12953551032) (lf 108807751456828358694338600) (lf 3342709)) (node (lf 1482925) (lf 129207314768011) (lf 66528306159701) (lf 119857237147676))) (node (node (node (lf 13624270987) (lf 119859250413626) (lf 13624270987) (lf 13624270987)) (lf 4094074931) (lf 14564368595) (lf 3408159)) (node (node (lf 99516339658901) (lf 15704457322) (lf 99516339658901) (lf 99516339658901)) (lf 35738222026781) (lf 139103053717661) (lf 3162451)) (node (lf 8117414157133615890572) (lf 1630279) (lf 1941613) (lf 3408255)) (node (lf 7046832169) (lf 15906480331) (lf 66528306077753) (lf 13825064990))) (node (node (node (lf 43432789794823) (lf 131954281152576) (lf 43432789794823) (lf 43432789794823)) (lf 16443154581) (lf 8120901717) (lf 3260715)) (node (lf 84628054252200188107210760) (lf 95509714830349899516968988) (lf 12987084340327049003088) (lf 3514795)) (node (lf 35736342749201) (lf 7047094345) (lf 139104127639725) (lf 9664512016)) (node (lf 102816082649227) (lf 114912858300615) (lf 14020102025498287898684) (lf 12885426211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23be3b8823b104d 0x105c478c4e907e9 0x6840d3852691e7 0x23de1c7835c91eb) (w 0x23e620783870815 0x1e8247dc75d0cb9 0x1d7435848fd8912 0x239424487a491ff)) (q (w 0x240e09481669203 0x1fbc43684e70306 0x10a42054905916a 0x1ade32086b6920f) (w 0xb4a47ec8fd11ad 0x1d1c3a24909822a 0xd7235ac6b51217 0x1d1c37d490d8922))) (q (q (w 0x2446282890f8e8a 0x244e0c184eb0a09 0x1db4297823b0b3d 0x1bec39489130fce) (w 0x245629785e68e53 0x245e456812910c9 0x2466321875b0c25 0x1bda48dc75d0e85)) (q (w 0x1d743ad491d8eba 0x248630986f7123f 0x1d7434e49238a0a 0x234c211877e924b) (w 0x1fac211876c924f 0x1b0c37a866e9253 0x24b61a9892b8366 0x14ac497c63d0e15)))) (q (q (q (w 0x247e48f87429263 0x24d648a89338c26 0x12ba48dc91b0d21 0xf6c47b49378772) (w 0x24ee3ae87269273 0x24f6214842d06b9 0x199249fc90f0bd5 0x1d0438f49418c82)) (q (w 0x15ce1a985730d7e 0xb524a1c201045d 0x1d94309494583da 0x184c32087668ecb) (w 0x1f62332c665128f 0x14124a4c7d50402 0x5a24a5c423031a 0x253e0c1894d8252))) (q (q (w 0x254627384eb0fc1 0x14144a9c5e50b3d 0x1ac437b87270672 0x1a1e3a6868692ab) (w 0x15124abc29d0515 0xb8419949598716 0x171c17285fa92b7 0x109c1ae495d8c2a)) (q (w 0x156a4afc38706e6 0x24224b0c22b00be 0x3b40b5490985b2 0x86c303496382fa) (w 0x249435849658432 0x25a62bb85a092cf 0x21ba4b5c5770aad 0x7124b6c885060a))))) (q (q (q (q (w 0xc4442c496f855e 0x1be24b6c96d0636 0xb4a37cc7530eaa 0x190c3a849718622) (w 0x1f6c18d87f092e7 0x1bf637f86fc92eb 0x1b6236bc72d0dad 0x18ec34a46d98dfe)) (q (w 0x1d4c3aa86b28d2b 0x4bc099800e8d67 0x1ba63ae86e892ef 0x18fc35249798dee) (w 0x25f63aa869e92f7 0x25ec376497f8cbe 0x201e403800e92f7 0x3a4c0c821001d))) (q (q (w 0x1ff400748019002 0x1d863b086128ffb 0xd0a4a3c9470d31 0xac44b749838632) (w 0x13641d784b492df 0x2436247890c930b 0x4fe0a08009027d 0x506358875d0d21)) (q (w 0x198c147863f0d2d 0x147428f8604930f 0x197649d865c9313 0x3a49dc6950cc1) (w 0x1cb43b147f98ff2 0x7e60fc822a9317 0x1d4a4c6c4d906b9 0x18fc331498f8eaa)))) (q (q (q (w 0x233c410896e8c7f 0xd4a331c303060e 0x6b416849918d76 0x147c30349938356) (w 0x264c4b789958a3a 0x233c41081c492df 0xabc158896f1043 0x6cc31b86709327)) (q (w 0xd4c132892a8c6f 0x19c6181833e84cb 0x89a495c30705a5 0x25f434949978402) (w 0x266e14882c31333 0x1baa49fc93f0a0d 0xdac20646eb8eaa 0x267e30f87ee933b))) (q (q (w 0x2686313861f1105 0x3924d1c61f10a9 0x54e13d846d02a6 0x1034203805f0121) (w 0x26961dd84ae8123 0x184c19b88ff0eb5 0x1f2c16f886a934f 0x26ae29785289353)) (q (w 0x1f9a3fac7f5001d 0x14243f449ad89d6 0x13ac4d8c7ed135f 0x1fc426685069367) (w 0x13ac3f249b58f5a 0x26e627587d2936f 0x8aa4ddc61f11ad 0x169a4dec08d03fe)))))) (q (q (q (q (q (w 0xe442a2495f92be 0x1f124dfc5a50b46 0x270643287e70236 0x23924e1c66502d5) (w 0x169a4e2c6230c3e 0x1caa4e3c38f0726 0x87c2ad463d8c7a 0x1d7438949c98432)) (q (w 0x6e40df82b49397 0x27363a38732856b 0x103420783db0789 0x15c02e80a0939f) (w 0x274e181834293a3 0x168a3aec75d0e5d 0xf942c549d58abe 0x6f40f485a70b46))) (q (q (w 0x27661b8840c93af 0x23fe19a88ff0e25 0x12cc25c83dd0785 0x12e423b840e93b7) (w 0x13a44a887df13bb 0x1acc19a49df89d6 0x243423d46b38bfa 0x3d425c83af080a)) (q (w 0x23c3ea49e1888e 0x1584297859893c7 0x190c3f5872713cb 0x16cc1ae872f0856) (w 0x11ec20884390882 0x18441b880f7081a 0x279e48687ed0b7a 0x13ac27489e30fbd)))) (q (q (q (w 0x1f6409a82d693d3 0x16d40f6823f0496 0x190c389872f0aa6 0x1e3424485eb0e86) (w 0x103c1cc83af13ce 0x13a43ef861106e2 0x13ac3f685bd0fae 0x272e4e5875093d7)) (q (w 0x1fac2b085f90a9a 0xd741b5840d0856 0x111c25984bb09ae 0xe641dd83af001e) (w 0x18444f5897713be 0x1f7c4dc89b712a2 0x1fb42de89ad09d2 0xb5c3ec49eb89d6))) (q (q (w 0x16d40f6823f0496 0x190c389872f0aa6 0x1e3424485eb0e86 0xe641dd800f13c2) (w 0x1f5c27487df0c22 0x1faa389c4eb0fda 0x10441ae842b13ca 0x2424f2c61107c6)) (q (w 0x190c39389e508ee 0x3c3978085011a 0x10e422384410b66 0x25dc38984b9096a) (w 0x1fb42de84e90fbe 0x1d74393409189d6 0x10e422089e50b66 0x16f425c84b5080e))))) (q (q (q (q (w 0x278c048475d8fda 0x26e44db895113d6 0x13ac4d684e90fbe 0x1d7423b84b88123) (w 0x17f44b9872e8ebb 0x184412582eb0b6a 0x16c4f1800e92e7 0x25cc3ec81371372)) (q (w 0x1fc43eb87ed0f5a 0xdc420749e392a2 0x278c09c800f13cb 0x26dc4a8875d026e) (w 0x25cc3ec89ad1372 0x1f5c3f685bd0f5a 0x61c49f475d8fe2 0x10343c684110912))) (q (q (w 0x1f7c308837113ce 0x13ac3f685bd09d2 0x16843f5493f899a 0x4dc38949e38abe) (w 0x7a41cb4713800a 0x27ae28e858a93cf 0x27b6136827505a5 0x199c4f7c74d0c51)) (q (w 0x17aa4f8c1b30002 0x13ac3ec49f38b7e 0x27de24485ea93eb 0x1fba4fcc4010b4d) (w 0x1c4c4fa49fb8b7a 0x1eb426689730eba 0x23404885bd001e 0x1f543f787ed011e)))) (q (q (q (w 0x13ac3ef87f10fd2 0x26e44db895109d2 0x1d763aa87308e27 0x1f5c4d689b30e25) (w 0x2784007471389d6 0x2344db89b90f1a 0x13344b987d893eb 0x25dc00787ad026e)) (q (w 0x2344a889b913ea 0x13ac27487df011e 0x27d627587d492e7 0x1c4e38982a112e6) (w 0x1c4a4b9c3950081 0x26b427587f10a12 0x1c4c27587ee8e27 0x237c14e887c8e27))) (q (q (w 0x27ee4fd87f093fb 0x1fb427587e90e26 0x1c4e27587d709d6 0x18a631586290001) (w 0x1ea2315c5bd0b6d 0xcfa4ffc29b053a 0x28060dc81bb064a 0x280e411829d104d)) (q (w 0x7b42fe89cb0aa5 0x184416982d705b2 0x154c16c89449397 0x18ec3a887170bfa) (w 0x16d439787330c86 0x12ec1cc89cb047e 0x1cbe30884b30972 0x141a4a2c3af081d))))))) (q (q (q (q (q (q (w 0x18ec26681870df6 0x17ac04887450f5a 0x1044486878d0542 0x11d4207840d075e) (w 0x26dc4a8861108fa 0x16f43eb84e90fbe 0x24627587ed0fde 0x1eb416c84cd0bf9)) (q (w 0x1f64397813505a2 0x13ac308823f0496 0x71c11787d48df7 0x39c1af847a8e8b) (w 0x1a4c38382910a56 0x16d439886390e8a 0x1fbc2de87d70df6 0x1f6237dc4eb0fda))) (q (q (w 0x17f43d6813705d6 0x18425d8977001e 0x103c4ef84af06e2 0x1bec0f685530732) (w 0x254430887170eae 0x13a43ef89ad1372 0x13ac3f687ef0b7a 0xa843c646fb8122)) (q (w 0x11ec1d780f7127e 0x3c3d68371081e 0x1cbc09b81350272 0x1ccc2da824b0fb2) (w 0x26dc4a886fb0c76 0x13a43ef89ad1372 0x1fb43f785bd0fae 0x1faa048c09109d6)))) (q (q (q (w 0x1c5c215854d0ac2 0xe641d7863b06ba 0x16cc207840d0e66 0x24421c84770882) (w 0x1fa43f787ed0b7a 0x13a427587df0fe2 0x25444db89ad1366 0x23c10240918e26)) (q (w 0x12d44da813512ee 0x12ec27b84f509e6 0x184437b87510bf2 0x1fb43f887ef0b7a) (w 0x1742ab821b0abe 0x1f7c4a883b90aba 0x26e4275850d09d2 0xd72279c091136e))) (q (q (w 0x101c2c684f58856 0x12d423b844107d2 0x92c16344f78972 0x190c34e89490c77) (w 0x7b43f687d709e6 0x157410d84f7022a 0xee44dc850d0aae 0x13ac27487df0122)) (q (w 0x1a9a279c951136e 0x1d6431d86418c82 0x12ec09b85f90fb2 0x11dc1b884af001e) (w 0x4542798061081e 0x157c10d81ed09ee 0x1fb42ab855d0b7a 0xee428687d70fde))))) (q (q (q (q (w 0x26dc4dc87df0fe2 0x13a4048861112a2 0x16f42fe409189d6 0x18ee15089f689e7) (w 0x1a760d785190a19 0x17e2353c9250ea1 0x18c2ae46fb899a 0xee4207470780c2)) (q (w 0x155c10d84f68e27 0x13de34e83b90aba 0x168c2d283910869 0x17402f855c8e5f) (w 0x1cce14e83388e63 0x1f7a3a2c5770ab1 0xee43abc4e909d6 0x16ec302493f92a2))) (q (q (w 0x272e0f6822e936b 0x8aa4efc02f0459 0xb6430449f78402 0x18ec1618a058b76) (w 0x190c31c87430d3e 0x1a7e30886910d26 0x18124ccc9990515 0x13ac3c64a078aee)) (q (w 0x282e14e87da9413 0x16e2506c4eb0fde 0x6bc2864a0f8496 0x102c1b584368a1b) (w 0x17742d94437881e 0x263626a898c9423 0x111c25c4a13895e 0x13541ae4a15826e)))) (q (q (q (w 0x11dc1b5857d095e 0x1d5c286840f0aae 0x254449f8091136e 0x111c4f4800e942f) (w 0x1744dc89510972 0x26dc2868a170aba 0x27a450b4a19927e 0x28764dc800e9437)) (q (w 0xdac203838f08f5 0x12bc26a8a1f86ba 0x286c50e8447018a 0x155c02e857d1432) (w 0x26dc3ab850d0aba 0x24449f8951142e 0x6fc2ea8964927f 0x4dc26a8209142f))) (q (q (w 0x175250cc4b9095e 0x6fc4b28a1b88ce 0x4dc062820908f6 0x16243034965888e) (w 0x11ec06789c70592 0x28340c588fe9443 0x1f5c3d687db0aa6 0x26cc30884eb0fd2)) (q (w 0xb64183893f135a 0x23fe4a8809109ba 0x30412a85d51441 0x82447f82d3018e) (w 0x12cc26a835d142e 0xe641d7840512ca 0x24fc04881ed1432 0x111c3ab89b9136e)))))) (q (q (q (q (q (w 0x242c3944a1992a2 0x283429784230bda 0x1fbc3f5876d0fb6 0x26b430884eb0fae) (w 0xe4c2d089f50116 0x180c1ae847b08fa 0xb5426a80c7060e 0x24409b84b305ae)) (q (w 0x287450c8447136e 0x10142008951075e 0x25dc25947298eae 0x3d423d497789ba) (w 0x14b41cb4a0d921a 0x1d0c07f85ed0062 0xa3434886430ca6 0xa8424481890496))) (q (q (w 0x1fb43d6876d0fb2 0xd7427587d70fde 0x39c06284b309aa 0x2824048861108f6) (w 0x26dc4a88447141a 0x153421189e28063 0x18e437b87150a0e 0x184434886930c86)) (q (w 0x71c113450789d6 0xe4c28386118516 0x12cc25d84d506ba 0x1eb40c4847d0732) (w 0x1fb43eb824b12ee 0x1a7c308450789d6 0x92c28381150956 0x1fb43b687d90542)))) (q (q (q (w 0x13ac3f487d70fde 0x24fc4d689b3136e 0x25441d780911372 0x28243ab808b0802) (w 0x13ac3ea808b0062 0x10042028729141a 0x28643ab89b7075e 0x26e450e844712ee)) (q (w 0x287a018c09112a2 0x12bc06284d509b2 0x287422380310972 0x1d5c4db89510122) (w 0x157c4da403193d2 0x285c10345078b66 0xc404689f4840f 0x10ac2c440318eae))) (q (q (w 0x18462ea835d0c0a 0x12ec31cc5bb0c11 0x1a4609b84b28c87 0xdc41ae8a1d09aa) (w 0x102c20683af06d6 0x1d5c4db89510122 0x26344d246938062 0xeec207847706d6)) (q (w 0x12bc1b5898c8d3f 0x1cb438c4729881e 0x182c13e86048e33 0x10ac308858912ef) (w 0x285c115461186ba 0x129c308c40d0c22 0x26961d784770882 0x18461ae836b0c21))))) (q (q (q (q (w 0x8aa4d6c21b0455 0x26b430589b38432 0x26d6016822c935b 0xb4304846708f5) (w 0x25941048a1d0596 0x26e41ff822b045a 0x18444d284b30d3e 0x26dc3ab8951075e)) (q (w 0xc44fa89ad127e 0x824115402d8122 0x26e44d6802d0d26 0xc44fa89a50d3e) (w 0x24fc4a889b70eae 0x9cc2ea402d8122 0x23fc16986070c23 0x7b450b85890412))) (q (q (w 0xdac206842b0456 0xb426a84ab06ba 0x26e449f8399075e 0x26dc3ab80310d3e) (w 0xb64fa809112a2 0xb420784770e51 0x25444db87570062 0x92c161402d8122)) (q (w 0x2463aa87148063 0x182a26ac42b0819 0xb02349c2d90abe 0x157c2d0469f8c82) (w 0x1d5e235860a8e2b 0x1aec36fc74d0dbd 0x1b3e3a686ce91ff 0x24fe1a983a90d76)))) (q (q (q (w 0x18224a8c5bd114d 0x15842ff4965860e 0x26b61508882934b 0xd72384c7470e11) (w 0xdac203474788ca 0x26e62af85a4936f 0x278e43d850910f9 0x1542283c5070a99)) (q (w 0x9d41a149e98e32 0x27bc35d49f5868a 0x27c235dc3530002 0x1762124c2410492) (w 0x5522ecc60104fa 0x182a035c06b062e 0x119c302460185b2 0x6f401f835c88cf))) (q (q (w 0x27be2118504807f 0x20f2504c3b9080d 0xf742594a178c12 0x247c2f543dd8972) (w 0x28662de891f8c26 0x1d7a50ec9210a01 0x184c24f8a1f8dd6 0xe6c1d186ba9443)) (q (w 0x12bc03183c28747 0x24ec0b54a238966 0xbd419a4a25851a 0xfa42c54a278c36) (w 0x154c15f85b88b17 0x28ae2b0854c9453 0x169a516c1950681 0x4742514a2f8a5a)))))))) (q (q (q (q (q (q (q (w 0x9f41684a318742 0x46c0b34a3384e6 0x122448885ec946b 0x90c49649118a5e) (w 0x28e626084a2946f 0x28ee031805b0815 0x25e625089790a01 0x166251ec57d0aad)) (q (w 0xa3251fc531083e 0xd144134947928e 0x1d8e3b186129483 0x19940b3472d8e5a) (w 0x291620b85989487 0x19a523c17d0fa9 0x1054282406780d2 0x1d7e3af86129493))) (q (q (w 0x240a3a9c7530eaa 0x133450e46658cca 0x293618887b29497 0x293e26084c3107a) (w 0x17e250bc4c1142e 0x130450e4a518ea6 0x285e25d8a1694a7 0xd4a52ac3051459)) (q (w 0xc6c51646c58d8a 0x184c4c5870a94af 0x1c2e41b852f0a4a 0x1d6e3ad891d09fd) (w 0xb1c48ec6410ecd 0xc1c412498b8c26 0x1ecc0bb87d494b3 0x1a6635c869894b7)))) (q (q (q (w 0x2976205802b080d 0xd1252fc2930bd1 0x7a41a24a618526 0x60c3ea4a638b4e) (w 0x1cae396872a94cb 0x6043ea472d8b32 0x209a534c77114cf 0x14bc2924a6b8686)) (q (w 0x1afe35f835294db 0x128a537c3990ab5 0x1b0c1a94a718252 0x29ce10a85728d87) (w 0x150253ac90f0bcd 0x76e292852b03b6 0x16923adc75b0c25 0x24842814a778822))) (q (q (w 0x474526882494f3 0x23fc1a94a4d8252 0x1bb637f86ec91ff 0x20da48ec91d0c25) (w 0x1c2c4194a7b926a 0x29ee53d88328e17 0xf0253ec0e108e1 0x29fe2ac855700ca)) (q (w 0x20f248ec91d0585 0x6e44df4a818c0a 0x2a1616c833e9507 0x287e3098a1f0941) (w 0x168a543c30505a5 0x14b42f34a898a5a 0x1a9e35385fc9517 0x1752546c07b02d1))))) (q (q (q (q (w 0x147c2eb45d58a3e 0x9660d682588baf 0x822102c1ab0409 0x6a40e942098356) (w 0x256628d895883a7 0x95a2e9c51f0ba5 0x14742c44257835a 0x163628e858c8b13)) (q (w 0x15122c3c51d0b0d 0x147c50d45458a36 0x184628f86109437 0x7d22ecc46b0bb1) (w 0x187448a41f58346 0x14f6289853c922b 0x244a2e6c5170b99 0xd241b449138c4e))) (q (q (w 0xeb61a583ac86d3 0xea21d5c34b0755 0x144c29f43a98696 0x150628985408a7f) (w 0x172a2e7c5170b9d 0x69412945cb8a2e 0x9460d2825084a7 0x15d20e6c1a10399)) (q (w 0x14542b845758a2a 0x10fe1a6843e8ae3 0x73a0f9c1a303e5 0xd241b341cf8342) (w 0x142e0d3850a86cf 0x18ea4b1c4eb12c5 0x13bc481463b8c3e 0x28e62738a389207)))) (q (q (q (w 0x264a4a5c6231295 0x188c4f746638cc6 0x253e275894e9327 0x294a1d1c34b0745) (w 0x139c4bc49ef89ce 0x81e0d5820692f3 0x2552488c61f1221 0x18cc00049558c42)) (q (w 0x18d631a80008c67 0x2316c62d0001 0x18c4000462f8c5e 0x18c633381b28003) (w 0x6ca333c6690365 0x19b40d946698cd6 0x6ce33781b28cd7 0xd4a135c68f04d5))) (q (q (w 0x1b041a9466d8d7a 0x184e3b3861286a7 0x1952135c75504d5 0x1bfc32d46558dfe) (w 0x195e35c86568cb7 0x19ca337c74d0d8d 0x1d3433d46738e9a 0x1a3e3a786d08cf7)) (q (w 0x199a316c74f0c59 0x1d3c33646678e9e 0x18be3a0862e8cdb 0x1afa334c7410cd1) (w 0x1c9433f46b98e82 0x1af639286dc8cff 0x19aa000c7250001 0x1c941a9466b8e4a)))))) (q (q (q (q (q (w 0x1afe37a86ca86a7 0x1bc2360c6f50dc5 0x1bd431946c78dea 0x1b0e37a86c28c67) (w 0x19e2322c6af0c89 0x1abc34146798d5e 0x1a36357868c8d07 0x18d2356c6af0d59)) (q (w 0x6a400746358d5e 0x6de0db800e8353 0x3a0d7c1af001d 0x6b400741ab8356) (w 0x6d60da800e835b 0x3a357c7d3001d 0x206400746cb901a 0x1b7640a800e8da3))) (q (q (w 0x3a371c7b1001d 0x204400746f1903a 0x3e3b7800e8deb 0x712003c0070389) (w 0x340e2400b8016 0x14441a7850a801b 0x142e0f38958838b 0x176237fc4630c21)) (q (w 0x186c4ad45d98a3e 0x1d06183896e8e4b 0x169a3a6c61913dd 0x1d3e4f581b90a8a) (w 0x166c2fd832b0bd1 0x246431e898f0e86 0x6b23aac7630ebe 0xcd23b3c00b000e)))) (q (q (q (w 0x1bac3af476f85be 0x1f4e1d08a208f63 0x1692406c37d1259 0x14dc49648118b06) (w 0x246435848158a6a 0x1cae395859c9033 0x1f5240ec6330d15 0x17c1e2495982d2)) (q (w 0x1d8a4adc40d080e 0x20d441b8a2b0e32 0x182410f858892df 0x294e179863693df) (w 0x18da547c3170685 0x206419c4a9183be 0x2a5635883369527 0x2c00680070fe9))) (q (q (w 0x2a660f7892c952f 0x1caa542c2931509 0x10e4259472b8ac2 0xd0a54ec1151537) (w 0x10f41d14a9f85b2 0x13b425084a31543 0x2a963a985fc9547 0x56240cc8190669)) (q (w 0x47430487b308de 0x1f52553c115149a 0xc443044aa982ce 0x2ab610d858c9557) (w 0x6a2557c5570aba 0x15dc53f4ab18052 0x15c436187209567 0x92c4114ab5842e))))) (q (q (q (q (w 0x1fd255bc135104a 0x12b62568a3b14ba 0x28ee50680f70fe9 0x2ae62b7856d1259) (w 0x181255dc5610b31 0x45425a49ef93de 0xee45574abd8732 0x2afe1658204955f)) (q (w 0x2a02560c2e1134d 0x182a540c5bb0b7a 0x9f42ea4ac384fa 0x45411f82d2958b) (w 0x2b2629685a0958f 0x2b2e3028ac50c15 0x2b362a6820f0ae9 0x20c454b4acf8aa6))) (q (q (w 0x2b461f185a4952f 0x293e25d8a4f0c15 0x23cc1b4c01b06d1 0xb12569c41707f2) (w 0x6cc41282d90416 0x16ec2e08a170c12 0x2b5625d87f3105e 0x71456a84970b65)) (q (w 0x1c0c56983a10936 0x14e433686c30d92 0x16642ce852f0a76 0x12f425f8829105e) (w 0x27343098641082e 0x1c9c3b286d90ec2 0xc6c5014ad59232 0x2b5e540860b123e)))) (q (q (q (w 0x12ec41d8ad50abe 0x20ea56cc4c30f66 0x130c3d984bb15ae 0x1d6e20b875a95af) (w 0x247c2f381e10a79 0x1d8448585090b56 0x1ae4386871f159e 0xe843e9843b0cda)) (q (w 0x169229ec75f0122 0x14f441a85ab8aee 0x13fc20884150826 0x20a441787650dfa) (w 0x20ec3ad8837107a 0xe84284854c8e1b 0x2b6e2af8577106a 0x20dc56b8add9066))) (q (q (w 0x20ac3af809115b2 0x20b441588390e1a 0xcd4413470d907a 0x182c16c831b1406) (w 0x130c3d984bb1076 0xfd4284836895af 0x20d41d0854d07f2 0x157c56a88370aee)) (q (w 0x1adc04886d915ae 0x20ec309875f0eca 0x13ec27c866d0d92 0x1214414882f097e) (w 0x1b3256ac83b08fe 0x13456cc01b0c6a 0x23cc1fc8ad3087a 0xe843e985510946))))))) (q (q (q (q (q (q (w 0x1b643af80910dd6 0x2b6256fc4170eca 0xfe4569843d008e 0x105c24f84a311e6) (w 0xfec00f816c893f 0x12741d187d500fe 0x1c0c0e285b3087a 0x2b7c24f839b0d86)) (q (w 0x20bc2cc85dd0a5e 0x11fc24287f31052 0x1d844e686131282 0x1d9436c875f0dd6) (w 0x5b620b89190e4e 0xe6e26f84e106b9 0x1ecc413831b0c16 0x1f5441881770306))) (q (q (w 0x140c0b6855f0747 0x127e3b286fd082e 0x28c455384df0f65 0x20d41d084a30faa) (w 0x20c42c1857706ba 0x2b6653b8502954f 0x127c41b8aa70746 0x1bf43af86eb1056)) (q (w 0xac454b43a38eca 0xc6424fc315068a 0x2a9e53288270686 0xe8a56fc4170a06) (w 0x20ec416882b15aa 0x140c0b187d48747 0x1b6437e84a307f2 0xe843af87650dd6)))) (q (q (q (w 0x23cc290859882c7 0x1b64393854d15a6 0x1d7c3b289190122 0x1c341d1883895c3) (w 0x18dc39143a3907a 0x2b8e50788248e1b 0x1d9437e8a7709fd 0x119e232846695cb)) (q (w 0x28a42524ae79596 0xfd4364836895d3 0x121427c866d07f2 0x1054209853c95d7) (w 0x63c19a453d89fe 0x167c0ee85e895db 0x14bc0e24aef8a76 0x97c13185b50bd2))) (q (q (w 0x1b0c3818aef0366 0x17e42fe856f0ada 0x263c31e848508fe 0x1d8c3ad89cd1216) (w 0x105c2de87610ebe 0x2bce2b085f895e3 0x263c26085bd15e2 0x125c5754af58ebe)) (q (w 0x170415185b3123e 0x1b0c38181b3038a 0x14bc29d85390466 0x1b6420b85990b3a) (w 0x18f43b089cd0eca 0x2bde25e84bf0ec6 0x2bd424a83ed0745 0x20bc41487f31076))))) (q (q (q (q (w 0x209c477895495f3 0x1ecc3c881950326 0x140c28284c30912 0xabc2ea48ef82de) (w 0x209c18d8a2d0c0e 0x2b2c27287d50306 0xd5441e849515f7 0x20ec244879106ae)) (q (w 0x20a43f98af50abe 0x24644778af9105e 0x105c3b286fd0a06 0x5b641d875b02da) (w 0x1fcc57a8ad51079 0x5b441d882f1052 0x2bf618d834295ab 0x2b2c2af8af7104e))) (q (q (w 0x1bf44778af906ae 0x12ec20b89190eca 0x20f40b684c30f66 0x20a43f9883b15ea) (w 0x75c0d94af5905e 0x2454293859f0b82 0x2b4c2b2852f0a12 0x242c384841715c2)) (q (w 0xe843b1863d0ec2 0x1b0c3648ad515ea 0x5b425f84bd0cda 0x1bf44778af906ea) (w 0x105c3b289190db2 0x20ec3f98829105e 0xd541ab8afa82db 0x1e4441e83a30aee)))) (q (q (q (w 0x297a48ac83b0912 0x209c2d183470a5a 0x29945354a5f8306 0xb6452f87d494d7) (w 0x16f42fc85fd0abe 0x263c3b0890b122a 0x2b6248ac83b0ebe 0x85c2b84a5f8aee)) (q (w 0x16f4569c5f90bfa 0x1ae438f8a5f107a 0x20bc48a85030826 0x263c41b83ed1052) (w 0x20ec23f84850ebe 0x5c5514915906a 0x1f5408e8a4302d2 0x10643b881930f66))) (q (q (w 0x1fcc417816f0a06 0x15c638f857094bf 0x2444198509159d 0x26e42fc4aa38ebe) (w 0x263c41b8aa30b7a 0x1c7c41d83a10ebe 0x58c20884130d72 0x12243c88a5f122a)) (q (w 0x20a4417848508fe 0x1bb431f816d092a 0x58e41d87650dfa 0x245641e857715c9) (w 0x179c2fc852d0e29 0x1d8448589150b7a 0x13fc208875f131e 0x6ca48ac7650dfa)))))) (q (q (q (q (q (w 0x17f413181e10ad2 0x286436185e70bf2 0x1f4c29e843b0b7a 0x10542098915106a) (w 0x242c4c7816309fe 0x1d943b0875f0dfa 0x20ec3f98829105e 0x1eca0b1c16d106e)) (q (w 0x63c0c3882715fa 0xe84575453d82de 0x20bc2bb8adb106a 0x20f425e84bf1052) (w 0x2b5c41e49158982 0x24448a84fb0982 0x184c3af86d90d6e 0x20dc0b1883b0eca))) (q (q (w 0x2b7441e491582da 0x299418d882694bf 0x2a8e41e816f14d6 0x64c1d183571595) (w 0x2a8c28284190ee2 0x14121d1c83d07da 0xe8c3c8853d14ee 0x1bf441e849514be)) (q (w 0x12ec3af80910eca 0x58c26084c30f66 0x20e448a816d106e 0xac41578a9682c7) (w 0xe2c1c385a082db 0x16941c885a28717 0xfe41b483f48723 0xe8e517852486d3)))) (q (q (q (w 0x179a48ac31b068d 0x20ec30285bb1512 0x209c24f834294bf 0x14f43c8816f0316) (w 0x14f61ef83c2893f 0x2902544c1970685 0x209a520c16f0316 0x24562ce8331122a)) (q (w 0x1bbc2694aa387b2 0x1ecc55186ef8d72 0x2f421f4aa39482 0x155a56ac5b50b66) (w 0x2a56bc5790766 0x85419b4ad98626 0xa8c0d982f30bf6 0x2b760cb834495b7))) (q (q (w 0x13f43b88adb104e 0x1ecc3f9882f0832 0xeb256dc293099a 0x2b861fd83f50096) (w 0x2b6c56a85210a12 0x1b0c4c886d30dbe 0x179c29b85350d72 0x20a44178a190b7a)) (q (w 0x242c4e686130d6e 0x1b643af898f0ec2 0x20cc26284c90eca 0x2b6e0b188391076) (w 0x127c28283f112b1 0xe7425a86ef022a 0x16cc2a685bf0732 0xd741ba88330a12))))) (q (q (q (q (w 0x20d451184390882 0x157c2bb85850b06 0x20a4417883114be 0x250425d883b07da) (w 0x1d8448589cd0c26 0x1d9437e875f0122 0x58c4168adb107a 0xa4c29c8aa295cb)) (q (w 0x20a4417891f0bce 0x1d8c31e87611216 0x1bf4282816f107a 0x5b43c84aa38eca) (w 0x62c0c38a41104e 0x14bc35f83689483 0xf3441382330366 0x29043d986ef0636))) (q (q (w 0x16642ce853b0a72 0x2a04304855f043e 0x20bc55185bb0b82 0x1b6425d87f31052) (w 0x141441e87630c7a 0xda63b286fd082e 0x1ecc149855f1229 0x112c26389f31596)) (q (w 0x105c282816f06d2 0x12ec41d8ae5106e 0x1d9437e87611216 0x2b6c41e87630c7a) (w 0xd121b4c83902c6 0xa4c50186bf832a 0x142457085210bd2 0x1ae436984f91066)))) (q (q (q (w 0x121423f8829105e 0x16f426484890f22 0x1b6456a84cd0f66 0x1d843b289cd1216) (w 0x13242de89910dbe 0x11fc2428829105e 0x29060738aa8922b 0x16642cf83d914e5)) (q (w 0x2afc2594a738a5e 0x15642318219077e 0x281c565860b0aae 0x151c53988370aee) (w 0x12ec41d8829105e 0x2962551c69d107a 0xcd40d9882703de 0x157c16c81c90a9e))) (q (q (w 0x178454086090a4e 0x2b542dd85c10bba 0x20bc36189910dbe 0x296628487f31052) (w 0x2a061ec83cd0a99 0x1adc41d8a591045 0x1d844e687090c26 0x2a0441a875f0122)) (q (w 0x20cc55188350a12 0x1d7c3b180910c7a 0x20b425d8915107a 0x13ec23f848502c6) (w 0x20e441d836909f2 0xb641a3882686d3 0x245631b8710868f 0x17f4149832d068d))))))))) (q (q (q (q (q (q (q (q (w 0x5bc3af898f123e 0xd1c2de8838868f 0x160c5114347943a 0x137452d4a5994be) (w 0x14242d9843914b2 0x179c2968969106a 0x1d8448589cd1076 0x2adc25a4a5b9066)) (q (w 0x127c2dc83990f66 0x157c2c284390a9a 0x296641a8a5f14b2 0x161441383190c0d) (w 0x13743d9849f0316 0x16ac41a850914b2 0x27344198a5b0b76 0x1d7c04887611216))) (q (q (w 0x10441a3883d1072 0x1d9450e86fd09fe 0x20ec1f6875b106e 0xd1e0b1882d06d2) (w 0x127e361872115a5 0x140c52cc16f14d5 0x151c24f841314b7 0x11fc2428829105e)) (q (w 0x16f42fe82d90b1e 0x2aa647f8ad494bf 0x297c41a85090ace 0x27344c786fd0bf2) (w 0x20cc3b0875f0eca 0x20a441788390b7a 0x58c1b4847f090a 0x263252fc83b068e)))) (q (q (q (w 0x8641024ab78722 0x2afe259860b0596 0x26341c58a3b08f5 0x2b2a51dc831157e) (w 0xefc51d8441094e 0x1a742ab85590766 0x15ac2a644a78aee 0x7ca51dc631073a)) (q (w 0x15342a9856b0092 0xd4c209839d07f2 0x2b5412586e10cfe 0xe76414882f0b6a) (w 0x18a233fca3b1321 0x251c3fa824d0086 0x20a407380f501ee 0x12a45654a3b8fe6))) (q (q (w 0x81c2a682d70abe 0x18a44128043074a 0x16e411f824d0496 0x28ec23d84390882) (w 0xd7c1b281c90cfe 0x17842e085250a4e 0x1424411839d0bba 0x273404886d91066)) (q (w 0x1d843af87650e12 0x20c441c84a7106a 0x11f43f98829105e 0x12243c8847f090a) (w 0x58c416883b068e 0x20f20b1ca5f107a 0x151c578820795be 0x1e443f98829105e))))) (q (q (q (q (w 0x5bc41d83470912 0xda43b286fd0a06 0x20e40b18837082e 0x19fe2de8af2873b) (w 0x20e41ce8835040e 0x20ec1a384890f22 0x140c0b7875f131e 0x105c1b487650dfa)) (q (w 0xb520b1c163106e 0x4d41694207860e 0xda61378258868f 0x25a21cec2d705aa) (w 0xb521c9c38f0726 0x1ac419c4a3b8262 0x3dc07a87f494bf 0x2b4e2f085fc957f))) (q (q (w 0x2ae415382390665 0x17fc2fe85c70b8a 0x2b7e2b6859895b7 0x2b2a570c3990969) (w 0x281419a4ae58b06 0x135c1ae4aeb923e 0xfa45564af189b6 0x7d2556c5570aba)) (q (w 0x141a33ec6690cfa 0x12cc25a84390732 0x15e62bc85568a0f 0x15742c080610409) (w 0xf8c47b45818aae 0x272430548f788ca 0xb8419a49c98afe 0x2bde18d860a95eb)))) (q (q (q (w 0x96251ec3b31479 0x2be616882d50192 0x19ee318867b03e5 0x2bee3b089cd0b65) (w 0x2bfe2bf831f0c15 0x155c53f83db0b49 0x10f431a4b018aee 0x1b144128ae903e2)) (q (w 0x20bc25f84bd149e 0x157c2a987f31052 0x10ec5504b038a9a 0x130c57f87b29543) (w 0x10442d34aff8976 0x2c1e1f1835c960b 0x1c5255dc4171575 0x1d4427f85f90822))) (q (q (w 0x29da38ac4c10dee 0x1b40504a778abe 0x2c2e2c286069613 0x24da49fc051127d) (w 0x1d44ac4b0d88be 0x2c3e10d820492b3 0x8f611e86670d09 0x1a1604480850fe9)) (q (w 0x2c464c886cf0755 0x16cc2dc82610b9d 0x15fe2bf86069627 0x2c562358463126d) (w 0x12d258bc11512b1 0x2a2c38a4b1995e2 0x1c563b089191216 0xef42ae805d0815)))))) (q (q (q (q (q (w 0x2c362328b0c9517 0x15e258dc6ff0c19 0x2c5c25a45798762 0x28543fa4b1d8772) (w 0x86c5458a5d040a 0x2a2e1dc85570aba 0x12d4256c0cb0959 0x33a58fc3b9126e)) (q (w 0x243c2804b2181b2 0x843648366921f 0x106c2df85270cda 0x1c2c53d852f083e) (w 0x58c414882f106e 0x2c8e3b087091066 0x2c96364841b0cd9 0x15942cd820b0a9d))) (q (q (w 0x149c36181d90366 0x106c2df85c10bda 0x20dc53d852f083e 0x14243f98829105e) (w 0x1c2448c87430e4e 0x20cc3af80910ec2 0x2ca633686c8964f 0x2c962818b2506cd)) (q (w 0x209a595c315152d 0x5bc53285ed14c2 0x14bc48c8a1d0e86 0x1c52596c833106e) (w 0xc6459547158b7a 0x20b438a883d1657 0x10445358a631516 0x5bc53284ff104e)))) (q (q (q (w 0x20ac48c8a1d0dee 0x20c42868b2d02c6 0x2ae238ac8391076 0x17e42f48263053e) (w 0xd12535c5bd0bfa 0x23bc1a24b2f8332 0x280c59787710846 0x2a5a477c6f70526)) (q (w 0xac41578b2b0afe 0x8e431b457f965e 0x209c19c8a038466 0x106c3b886c50afe) (w 0x20a441785030846 0x5bc553457f8fe6 0x16ec2e0857e952f 0x2a2c41688ef0bd2))) (q (q (w 0x20f454b85030822 0x1bdc3a1875114d6 0x20a441789190d62 0x14340b1882b0fe6) (w 0x11fc24288231062 0x20dc29784890f22 0xf5452d457f9066 0x17f42fc849f05b2)) (q (w 0x20a441786f70ea2 0x151c2de89190b1e 0x169224fc83b107a 0x10e451048ef87fe) (w 0xef455f88ef08f6 0x129c2ab882d0732 0x121423e849f0aee 0x15fc244879108fe))))) (q (q (q (q (w 0x143441c883b0e2a 0x127e0b1882b1062 0x2cac16c84f31079 0x10444138a6314b2) (w 0x287427f816f14ca 0x24643a886f7165a 0x8454b8b24894f 0x14bc33f8527107a)) (q (w 0x20a441788370e16 0x1d4437b850902c6 0x12143b087091232 0x129c244879108fe) (w 0x724293450d9066 0x159c51b457f8a6e 0x16f42fc85b50ad2 0x149c14185e88e2b))) (q (q (w 0x28de18382d09443 0x209a52dcb050a05 0x296c5328a59060e 0x92c4128a210a5a) (w 0x14343a186f70b6a 0x1c242bf8715107a 0x2734253848508fe 0x142448c87510ec2)) (q (w 0x20a43f988231066 0x2643b84715905e 0x101c207842f00ea 0xe641e583d10416) (w 0x15ac019854d0a9e 0x1b3433686670c8a 0xd7c01083670d92 0x17042ee85250a4e)))) (q (q (q (w 0x1224286857f0e2a 0x244253848508fe 0x1d843af864b0e12 0x127c41a85091232) (w 0x20a441788231066 0x20ec0b1882b0fe6 0x2c5450340339072 0x5b45974099931a)) (q (w 0x1b0c39e85ca82db 0x127e183834287a3 0x1a143fa83bd0815 0x10b4206836d094f) (w 0xec4483450d8d0a 0x1434342835d0ad7 0x841b3450d9062 0x109c27a46458a4e))) (q (q (w 0x192e21589b689eb 0x15dc1c9846706b9 0x16941ef874e8727 0x1c561cc840e88cf) (w 0x24fa3a7c9330bd9 0x24431e854f147e 0x14243af876312de 0x15840b18829105e)) (q (w 0xe8a3fac835106e 0x20ca1d1c40d06be 0x160455749078fea 0xee425a81350d3a) (w 0x131425d8581920e 0x20b426687b30992 0x20ac019883d0982 0xd72483c83902c6))))))) (q (q (q (q (q (q (w 0x24dc213842b0882 0x20b425d8831163e 0x58c41580330982 0x2b541bf88fe9267) (w 0x141441d85bd0bce 0x1d7c37b87430eba 0x20bc41985091232 0x130426484c51052)) (q (w 0x23fe41a883d0066 0x20ec2de84851551 0x20cc284875f0eba 0x1314414882f11fe) (w 0x20f401984c10992 0x20e44838933106a 0x7c42a948ff907a 0x24ce4b18822920f))) (q (q (w 0x129e253868513b1 0x293406a819302b1 0x1f5449981690f22 0x11d4238493380ea) (w 0x37441d8a7b0b76 0xec41b5835d0886 0x129c499840b081a 0x1ecc47f84bb1062)) (q (w 0x58c41580330986 0x141420887650c7e 0x246437b89930ee2 0x8429240dd906e) (w 0x153458185910a4e 0x14245938b13092e 0x1d9437688330bde 0x1c243af875d0122)))) (q (q (q (w 0x107c361873d0ec2 0x12f4414882f106e 0x20ea1d8c033097e 0x129416385b11646) (w 0x102c31a83990092 0x5a44818075002e 0x4b408a88250faa 0x20d425380dd015a)) (q (w 0x107c3b886c50762 0x25f428289930822 0x1d7c37b863f0dda 0x20bc41b89190eca) (w 0x12fc47f87f31052 0xcc26187b3097a 0x81206ec1631056 0x293c2ab8559077a))) (q (q (w 0x18d21d8c57715fe 0x1494391843d0042 0x15d457481f10a4e 0x168410788250a5a) (w 0x160c2a68553149e 0x20a4203895b0732 0x20b425f85ef0fe6 0xef641a85090b1e)) (q (w 0xe6424d89590815 0x14b42d0855f0a9a 0x10441de835f0a4a 0x2443ae87090a0a) (w 0x1d8437b863f0dda 0x142448c87650ebe 0x1a7406e83b1106a 0x23fc41688391066))))) (q (q (q (q (w 0x3760b1882b0066 0x20ec27c848514e5 0xec441b89190e4e 0x20bc2a388330d3a) (w 0x20b425e85ef1052 0xec60b1882b0066 0x20cc284870b1075 0x149c297883a894f)) (q (w 0x264433783670042 0x20bc41b84a706f2 0xcc25e84bf1052 0x1d84384850902c6) (w 0x1e458144a79066 0x29043ea849b02d6 0x2b8c411470b81ce 0x11ec21c8463142e))) (q (q (w 0xd7441d84850e16 0x10bc213842b0ee2 0x11f44168831077a 0x2b3a1dec8350a12) (w 0x76c2ee85b3092e 0xe0c361870f0e42 0x163c1de835f0a4a 0x2443ae8709094e)) (q (w 0x1d7c3b0863f0dda 0x20d441985090eca 0x20a441780dd0762 0x23fc2f781631056) (w 0x20b441c84bd097e 0x1d0c2f340dd8066 0xec653a850483b7 0x20da1dec35915c9)))) (q (q (q (w 0x149429685910b42 0x1044206855f06be 0x1c242828b170a9a 0x1d8437b863f0122) (w 0x142448c87650ebe 0x12cc49b8399106a 0x20ac01984bb095e 0x20e441980dd02c6)) (q (w 0x141c20884ac894f 0x1bdc048875d0a0a 0x20d428489190ebe 0x103c4a08b16895b) (w 0x12d428284770e02 0x12ec58f83b90822 0x3740b1882b0066 0x12ec25384ad094e))) (q (q (w 0x20ac06e88ff0066 0x129e41c883302c6 0x10dc551865d1639 0x2c541ae850d06ea) (w 0x15dc10282cb0c12 0x15742ab87070196 0xee451e89c9096a 0x17bc25d8831126e)) (q (w 0x23fc06e81631056 0x114c27c869d1066 0xd7221bc033094e 0x191429244ad87ca) (w 0x19bc36f8ad50bba 0x20bc41d84851322 0x1d743848a811052 0x14243af87610122)))))) (q (q (q (q (q (w 0x58c24a8437106a 0x114c41c883301ba 0x162206ec033094e 0x165c19c443786b2) (w 0x242c35885050bda 0x1d943b089190dfa 0x15340978ae0894f 0x16941d1855f0d0a)) (q (w 0x1d843af87090122 0x20d441987f50a12 0x132426284bb163e 0x1ecc53387711072) (w 0x20f4260882d099a 0x58c41580dd0066 0xe8c21785808747 0x58c4158a670ee2))) (q (q (w 0x132426280dd0976 0x13343d984c1105a 0xce41c8033107a 0x167a0b1c98302d9) (w 0x58c413416d8a5e 0x1e440b787d50306 0x29a406e8033148e 0x25ec162403381ba)) (q (w 0x58e30f883a81bb 0xca1d1c0ed1449 0x1904162403382c6 0x141e08f84a082c7) (w 0x130c42b83110f69 0x115c132450d8982 0x51c0ee821307ae 0xaa442a42138292)))) (q (q (q (w 0x115e10082d684cb 0x17fa2c0c4890e99 0x14ec55c464585d6 0x49431a465d8a72) (w 0xbbc19a46df8242 0x49c319470b8546 0xf542ba470f8246 0xb5413782d68ee3)) (q (w 0x246416f8a948f23 0x3400587f88f67 0x4d416a47d59096 0x10261ef84088fe7) (w 0x8b23eac0070fa9 0x6043eb47f5810e 0x12d406584ae904b 0x20ae1048226904f))) (q (q (w 0x15742ac83df0781 0x1f5642587d4905b 0xd12417c1830fad 0x5dc3eb48318562) (w 0xc4c15783409067 0x20de0968158906b 0x189c3b2483b8622 0x23fe2448854907b)) (q (w 0x1f52499c08b0459 0x20da49bc3170626 0x2fc0af40db81b6 0x79c0e9483782b6) (w 0x22404287f8927f 0xb5406482d092b3 0xabc15887d492df 0x474277816892f7))))) (q (q (q (q (w 0x272623185d4936f 0x1eb24ecc1c7045d 0x22420641898312 0x26342594a1786e2) (w 0x28962af854e9443 0xc9a520c27304b1 0x31c0d64a4784de 0x12d42308b06949b)) (q (w 0x15a42fd4a4f8972 0x296e0ff839c94b3 0x298e0d581a9045d 0x299620580650455) (w 0xb0a533c0d50219 0x2c3c2ab49999332 0xe1c5274a698aba 0x1572527c40f0816))) (q (q (w 0x14242d94a6b8772 0xd24594836694eb 0x2a2e3ae85b694f7 0x27c254ac24b0515) (w 0x135254bc34f0a22 0x1044517436d86da 0x90417282c089ab 0x2a9e28485b49547)) (q (w 0x2aa62ac83df0ab9 0x1dda557c74d10e9 0x1f2255fc7db0302 0x2b3e43487eb0236) (w 0x1562570c4cd0a01 0x60c55f457b8af6 0xfe2571c16f0156 0x188c5224ae5882e)))) (q (q (q (w 0xb8434f8612948b 0x7cc31986808d3f 0x2c00386d095d3 0x1f940064aff918e) (w 0x1c0d582269607 0x2c00381a90016 0x2c00387fc960b 0x1c3574b0790c6)) (q (w 0x2c0e58187e50016 0x8ac113805b1561 0x7dc4b781f71563 0xc0c587c1f705aa) (w 0x2c1e0068b06962b 0x2ac258bc1ff0355 0x345824b1d92de 0x2c7658e82d4960b))) (q (q (w 0x2c3e3f28b0f1609 0x118625484610891 0x181c254c46b0ba9 0x344004b1f8c16) (w 0x2c8e43c80070016 0x168c2d383e513d5 0x243e48785ea964b 0xb42593c0cd0971)) (q (w 0x78c1134b2984ea 0xc3e1878af89657 0x42a3abc7570ba9 0x16145414b2d8072) (w 0x2ca61368b289663 0x22822e9c7570ba5 0x1f3a3abc4190846 0x1e2a599c4c10986)))))))) (q (q (q (q (q (q (q (w 0x1e6a59ac7cd0912 0x244259bc8b50912 0x1eda488c18d0846 0x15dc2d14b398986) (w 0x2cf61d083f49677 0x2cfe4f6825905a5 0x2ccc3df84cd116d 0x2d06284884c9667)) (q (w 0x28405483e700e5 0x2d161f485889687 0x2ca430486070402 0xc2c1684b2984f2) (w 0x20b6100882c968f 0x2c125a4c2010ab9 0x2d2e18183011656 0x18225a6c5610fd1))) (q (q (w 0x9e45a2c607168a 0x89c1008b24969f 0xc04594834096a3 0x1fd60e887f49653) (w 0x7dc0ff81ab1606 0x21c04181a896a7 0x6a65a9822b044e 0x2d4e04380830d5d)) (q (w 0x2d560e880870449 0x13924dac0271369 0x11ac1cd83e3131a 0x15ee0fd857a89cb) (w 0x77413183d31019 0x17ec2fc85990422 0x12d2406c6170b36 0x2d661df8b578266)))) (q (q (q (w 0x24625adc3590869 0x2d7e3588b5d805a 0x21604280890d5d 0x822044c4170a05) (w 0x6e4595822d00ba 0x14bc2cd4b6183c6 0x2d9601e810a96c7 0xcfa5b3c3110fe5)) (q (w 0x19bc3184b69860e 0x15dc5618a068cdf 0x181c272860a9587 0x1d9436c83f889cb) (w 0x8aa5b5c4ed0742 0x20441ae4b6d80ea 0x2dc60b7834296df 0x128a5b9c26d067d))) (q (q (w 0x10cc1ae4b758742 0x2de609a84b296ef 0x1cb630b85610e59 0x182a5bdc4c10fc1) (w 0xee42054b7d8976 0x2e060b7834496ff 0x2e0e30c861f11d9 0x24c628489310ec5)) (q (w 0x16625c2c4890f19 0xc6419f4b878e4e 0x17602e82269713 0x8960f680750449) (w 0x2e2e18b83131605 0x2582532c08d14c9 0x17411649618406 0x2e360f3822c80bb))))) (q (q (q (q (w 0xf161aa83c511f1 0x2e3e25d84b31665 0x6460c181910ed9 0x2e4642884171089) (w 0x11825c9c5d106b9 0x14742c544618196 0x1a1604586848b17 0x20d20c8c191157d)) (q (w 0x6644184835832a 0x2e5601781d2957f 0x36a538c4ef14e1 0x343b340db8612) (w 0x13ce30a84f28ecf 0x2cc24d2c6171349 0x7ec1154b318382 0x28c62768a30972f))) (q (q (w 0x2532278c4f11519 0xb401944ef89de 0x1c2e30a870a929b 0x2a5a41ec4eb1079) (w 0x188c0444a8d834e 0x2a5e3138aec8113 0x2aea1e8c51707a1 0xd2c5884abb8c46)) (q (w 0x2ba60d18ae895db 0x24d2588c1bf1651 0x185450c49358c3a 0x1d6e311875a9433) (w 0x1aca577c61d15dd 0x145455c46b38c36 0x1976289865c9573 0xec240ac5131029)))) (q (q (q (w 0x18543aa43b18c3e 0x28fe3118a3e8eab 0x222572c4e915c9 0x187433f408989d2) (w 0x2a0e0e08a828cff 0x2dca52dc00914b5 0x13a43ad4b2984de 0x1f4e27687d28eb7)) (q (w 0x1a7a560c61b1581 0x1874539469f8c36 0x2dce10d858894e7 0x2020e8c1d10459) (w 0x1f3a5ccc62f0c92 0x218c5834b9b82ee 0xc002813a960f 0x2e7e2848526973b))) (q (q (w 0x1e225d0c3b9149d 0x1ef25d1c8a70832 0x8225d2c76b0832 0x15540328ba78436) (w 0x89c02e8ba69753 0x2eae1aa89ea974f 0x1d45d6c1c70459 0x146c28e85a2975f)) (q (w 0x2eae5d585449763 0xab25d9c0611561 0x23b2156c6670d36 0x81234dc8d90a5e) (w 0x8162ac855700ca 0x14fa5dac6750399 0xee447c453f922a 0x1564554858c922b)))))) (q (q (q (q (q (w 0x235429788e88b1b 0x234429788de976f 0x298e0068a629773 0x1c005800d0de1) (w 0xe842a94bbb9196 0x33c22f810e977b 0x80458e4bbf81b2 0x2f0e062813c9783)) (q (w 0x66a233c3db08cd 0xc045824bc58296 0x10042ab4bc78606 0x3141694bc98b4a) (w 0xaae155892c818b 0x174e2c285d31615 0x233a585c2f90365 0x233e46588c70b7a))) (q (q (w 0x1bc44c085bd15fd 0x233c003800b001a 0x26064b786f0919f 0x6ba5e5c2010ab1) (w 0x1464003800b001a 0x239c2de88e2979b 0x2f46106867a979f 0x103a355c66b0d55)) (q (w 0x21524efc08f13be 0x18c09e4bd38b7a 0x17a25eac96f05aa 0x2c9c1694bd78a5e) (w 0x45c31a4b27826e 0x3ac31a41178232 0x2f6609a84b481d7 0x1aba5edca030d89)))) (q (q (q (w 0x6fc5a74bdd936a 0x2c7c21b85d4969f 0x12ac5ea4437968a 0x2ed63338bb497ab) (w 0x12e25d5cbab1649 0x1d4c2794bdf8732 0x1be427947538c2a 0x4dc55846f98a02)) (q (w 0x1fbc3a987ec97c3 0x1fc4266802d05b2 0x2f8e18287ad060e 0xb4a5f2c24b0519) (w 0x1c37a4be78616 0x1bd645f800d0016 0x6aa5f4c1f712dd 0x1efa5f5c00d000e))) (q (q (w 0x5a42778bed8236 0x2fc628488ac97df 0x181a5f6c12917d9 0x7b41134bf3860e) (w 0x187c53c4bf5838e 0x187c2448a1c97ef 0x1c25fcc02d0f4e 0x1c60af815900aa)) (q (w 0x8aa5fdc61f1245 0x2ff600180290412 0x2ffe08f81290f59 0x74a600c11d0f6d) (w 0x2c0074c0397fa 0x3400386ca980b 0x2bfa365c8bb0016 0xe642a848bb801a))))) (q (q (q (q (w 0x10bc2d34aff8abe 0x302630b8762980f 0xb04161804d03e9 0x76413381b29817) (w 0x3dc0d54c0d8a2e 0xa745494c0f81ea 0x37606e84a29527 0x2a5a608c4c50d85)) (q (w 0xbbc5294a978552 0x2b7e20d8ade94a7 0x1b12609c21f1639 0x157260ac4c9098a) (w 0x12145244c17877e 0x30462648c109493 0xb4a60cc5390d89 0x740e74c1b84aa))) (q (q (w 0xa7c14b8636983b 0x30860458b7e983f 0x308e3188673039d 0x153a2b9c3d90ae5) (w 0x13042814c258e32 0x30a6046822a984f 0x2ae2615c3b9104d 0x29ea616c47f090a)) (q (w 0x8b2617c47f090a 0xee452e4c31811e 0x30ce092862894bb 0x30222b8c6690ae1) (w 0x184a334c561184a 0x60c40c416382c6 0x14b44ea4c3589d6 0x30de1f7852493ab)))) (q (q (q (w 0x8b261cc1ed0455 0x108c6134c3b80ea 0x3c43144c278c2e 0x5c1be86ba987b) (w 0xf5c022845d015e 0x59c28085030bfa 0x1d440a4814702d2 0x249432d863f0dfa)) (q (w 0x46c26682c30d4a 0x11630c84eb05d6 0x24fa057c41b17b5 0x130c28341478052) (w 0xf5e22885ce8293 0x1822339c6730c61 0x281a5edc26f04e6 0x157c5224c3f8b76))) (q (q (w 0x7a459d8b609883 0x311630e8bd69887 0x1502623c4c314f1 0x1506293852b06f6) (w 0x16944e383e906b9 0x30ce0908c3287d3 0x3bc61e4c498c62 0x16d41eb85b8987b)) (q (w 0x7142e085b487af 0xfa2625c7030366 0x189c61a43e988ca 0x1cc40308a4e986b) (w 0x1b9c24647318aba 0x10c45bb448d8cda 0xd8420a83f48dcf 0xfd636a86c5075a))))))) (q (q (q (q (q (q (w 0x1732415c05d1055 0x17362f485ed08aa 0x15d2386c70d0ae9 0x2442a94a4f879e) (w 0x22125bbc5090ebe 0xa743da4aaf955e 0x207640e8252989b 0x313e47684c11169)) (q (w 0x28ea628c1f71649 0x8641934a3b83fe 0x4aa629c2d305ae 0xca095c62f0cb2) (w 0xce03a81c7045a 0x19660d280bb1039 0xa6440ec2370671 0xbf635582fc98ab))) (q (q (w 0x13042fe46ab84be 0x316623e810e98af 0x4aa62dc2950c61 0xb5a62ec07d00fe) (w 0x291e10082d5148e 0x8ba4a1c1c71285 0x105c3c14c5f811e 0x225a3abc7570ef2)) (q (w 0x140428284c10832 0x2a962608aa48ef3 0x1e4a630c0830455 0x1e5a132c9ff04ca) (w 0x2faa4d6c9ff135a 0x2c09e49ff8016 0x15dc3c04beb801a 0x231c45d47838f06)))) (q (q (q (w 0x1e1c14e87729177 0x31962a185a698c7 0x19603285550a79 0x3921dfc3bf0ab5) (w 0x1dea05fc0bf08de 0x1fc229ec7890982 0xbd4473455596f6 0x16c09e4b7b8f92)) (q (w 0x319e314871c827b 0x2fae4ff8beb05ad 0x31a626584c70d89 0x2062635cc0f021d) (w 0x20663f787d7053a 0x2ad2636c63f136d 0x17f62fc85fd07aa 0x29e437583cb0945))) (q (q (w 0xb5255ac4bf0ebe 0x1b40ad41fd83fa 0x2fae3b38bea98df 0x3012638ca531829) (w 0x1f2a602c007001a 0x1d3442b4c73899a 0x31de094883e98eb 0x55a18fc31f18dd)) (q (w 0x3ca637c4d701c2 0xdfc1e840f38ca2 0x1946125891c87a3 0x2a862518aa10941) (w 0x31e6232846d0215 0x31ee18683091605 0x31f644f85611141 0x2292626cc4d0f99))))) (q (q (q (q (w 0x2eea63fc845053a 0x1b8a640c7d5053a 0x320e0058007001a 0x2c003800d0db9) (w 0x189c0c587b2990b 0x2014444892c8f67 0x224449648899152 0x2c92643c8131182)) (q (w 0x22ba644c5a3043e 0x55a645c8e10982 0x1ee210ec323043a 0x5dc3dc432392da) (w 0x323e26187b8991b 0x2002648c4c31461 0x32443db4c938262 0x5dc3db4c9590ce))) (q (q (w 0x326618c85d2992f 0x21b264dc74116d1 0x3276432886917ae 0x327e0bb81810ed5) (w 0x1fc2650c1990685 0x13bc3f84b9b9736 0x6243b64ca390de 0x5dc51a4189993e)) (q (w 0x329e0ca8342994b 0x63c43f4ca9860a 0x5f43cb4cab8f4a 0x63c3c64cad8306) (w 0x1c403418f8306 0x1e2a403c00d0016 0x1eb2657c17d02ee 0x32be657878d030e)))) (q (q (q (w 0x2292642c8c31909 0x201a3ccc7990912 0x12243b448079156 0x140c3cc84190f0e) (w 0x27fc51b4cb18a02 0x1eac24488ec9967 0x32de26687cc996b 0x141428084c11745)) (q (w 0x32c42608cb49973 0x32de65b88ec9977 0x240265cccbb1971 0x14042818799082e) (w 0x6040c6878c8f33 0x1db40be87689977 0x31f44534cbb9976 0x32660df8c98997b))) (q (q (w 0x248a102c5770409 0x2cdc3bc4cbf882e 0x32c465c853d116e 0x2cde65188b68ef3) (w 0x328e4378129116d 0x124a65cc197151d 0xc5c56c449386b2 0x228c20c878495b3)) (q (w 0x239c50c88e29983 0x14bc3a74cc391ca 0x2ce659c885e998b 0x1d6c48c85f1170d) (w 0x1d6e20b852f126a 0x327c3be88351809 0x47442f477d8302 0xee45344b878f6e)))))) (q (q (q (q (q (w 0x236c5e78aa694d3 0x240c3df4c0591c6 0x15845284c9f946a 0x33260d5855c998f) (w 0x2e92641c7c31905 0x1f225d1cba3099a 0x2fa5d2c76b0846 0x68460640bf84fe)) (q (w 0x2d3e13a8b4e981b 0x52259ec4ed1679 0x13ac652414989ce 0x31606380c489d7) (w 0x292256fc61715bd 0x186437d4a4989d2 0x2d8e30e8b628df7 0x26fa613c4e7184d))) (q (q (w 0x144c29f49bf9762 0x174e0df85d28a7f 0x2f4233dc1a30cf5 0x14542b84bd18346) (w 0x15ce28a85728ae3 0x257a386c5150e19 0x5dc022495f9762 0x9260d28248808b)) (q (w 0xb52552c6191549 0x189456d4bd597aa 0x292630f8a488c4b 0x2dd256dc61918ad) (w 0x18845494b7589da 0x1cae30b872a9527 0x2a921f4cbb107d1 0x13b455044e789ce)))) (q (q (q (w 0xfd627483f489db 0x2d6a274c41907f1 0x30144694aa186ae 0x86c4ff4aa591ca) (w 0x30163b38cb296b7 0x263430483bd1725 0x286434d4b938386 0x5cc4db469b8e9e)) (q (w 0x315e18287f282e7 0x1a6e3a7869b176d 0x330a4dfcbab137d 0x79c415469b8d36) (w 0x329612f88149757 0x32ce293802114f5 0x14f2665c50911c1 0x2ae44064ccd8846))) (q (q (w 0x333e08d82c2901b 0x33465ff8bed0fc1 0x29b2669c1811325 0x6ac2c64cd586be) (w 0x32b40c787da99af 0x33660c187ea995b 0x336e407888f1571 0x33761dc8aad104d)) (q (w 0x5dc3dc812d1925 0x26141ae4c938fb6 0x64c0844cdf86d6 0xc740064ce181aa) (w 0xf41cd831f02b2 0x1f6a18ec0d50076 0xec005431f991a 0x305e1018c16991b))))) (q (q (q (q (w 0x1eb2647cc8f10e9 0xc7e18f818b0306 0x1f7a671c1830d5d 0x12ca672c8730306) (w 0x60c3f34ce789ba 0x338c4004ce990f6 0x4344b981089003 0x324c0968ce292e7)) (q (w 0xb7431b4c93863e 0x33ae26e87cc99c7 0x572676c1830fdd 0x16e202bc05708de) (w 0x28920aec1a5034e 0xa9c40e4a2583da 0x1d1410c85d2903b 0xf7c2d24205840a))) (q (q (w 0x2dba2e9c95b080e 0x2baa4adc359084e 0x2ada48cc9190d62 0x2bae5d88ab78c06) (w 0x2dbe1c4838d021d 0xfe2a1803f072d 0x8f21cbc4f5080d 0x10041e04cef854e)) (q (w 0x1fa45ba87de8783 0xc7c0988c928803 0x33c62848bbc9927 0x60c43c4cf390e6) (w 0x7e40054cf58fca 0x33de21c8a7483f3 0x146e28d851d0b41 0x2f922d0c4470d21)))) (q (q (q (w 0x158466d491b9236 0x6d60da8cd699b7 0x1ace17a85bd0d65 0x18aa0dac1af0369) (w 0x26b4420462b9536 0x187430a88e6935b 0x335e5d385a49537 0x239240cc02d1031)) (q (w 0x128267cc6150c2e 0x21f2250c02d0252 0x60c43a4cfb8306 0x33ec3f44cfd8fc2) (w 0x33fe0c187f099f7 0x1f6a3d8c02d0f61 0x5c63dc879702e2 0x2872680c17b0f15))) (q (q (w 0xd5c2714d03805a 0xb456044e386aa 0x30d44c78ad29583 0x2876016875f143a) (w 0x2b4e14f81c9051d 0x20825a6cb4d0fd5 0x29e2682cabf106a 0x5d46804a79805a)) (q (w 0x225c20b88b09a03 0x34261d08a2a9a0f 0x59a1f4c8f707d1 0x42a4c3c02d130e) (w 0xe42685c0d501ea 0x105c3f54d0d8aee 0x187c5dd4d0f8fbe 0x344e30f88b49a23)))))))))) (w 0xce24c3c0ed130d 0xd1584ca 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(22,95),(24,11585073225236054728730),(25,6308552719),(31,4888595568657767060404891605606545),(34,309515235402071392051897032733),(43,606657118029074885454175879307),(46,11745411211),(50,130305953980587),(51,61057026490673648194666635),(53,58337054090517623562469515),(56,544755279439118145865691332752),(66,932325396946477086),(68,1585329197416046624),(72,3416427),(76,626470506330030856276081762504),(87,18777373889420711876228171802628988962),(95,134700644655253),(98,103366643605651),(109,8117409665079062012051),(110,232760536037143348928926007322),(117,1012654900665982928595003260938),(121,14462490561363849658374),(139,123615100178952994481725446),(149,1825580289944514897476308764278790),(158,981870491076804751),(159,119859250954395),(160,2629943),(163,15637733519),(164,1558295504352665629),(169,121508719665298),(174,203417369329699),(177,4722789854223926640666),(182,111225898316026437949849648),(184,864776900563173409),(185,10551947454772330766350),(196,10470162465),(199,10201079841),(200,12886081569),(212,6899893027717365506078),(213,94018043199622),(214,98416089710726),(215,124804368777350),(217,14905419600110310195234),(218,9298240006262598221958),(219,99515601338502),(226,194620672491619),(230,1324087979945549830),(231,1324114368224616454),(232,96218609991815),(233,11275657350),(237,15200693644017212915800),(249,1342104577746755594),(250,1342130966025822218),(252,8412526041763025109131),(254,846779545893945483),(258,9335137998015013798062),(259,1139516821147566234),(260,1053944578930204810),(265,212523165492200682788326650029407069528578917757329434),(270,41875144472763757057525538908229812372),(274,96218407854095),(286,277328793864097631546246447120),(292,2028404386284037923462673126735878),(296,11289668611578937106450),(297,11289920815357093109778),(299,12483723443),(300,12081062034),(306,10201079865),(309,126034796609696959604080660),(341,164713282643592123120496281013406914592793),(342,2028399433919380983149711151349784),(346,12416557208),(382,2515266397298923014271456770277404),(391,1139513522142945450),(398,5132014178744612506526785484234889),(399,12886179873),(401,7084400972808057208860),(419,986391685037965469),(425,14794739153262386675778),(435,1468216364308684806),(436,12685041810),(438,1085481323139809415),(453,132506990485703),(456,16175169737),(457,9335137998015148269772),(459,8892357580805170086086),(461,1139536064882999453),(462,102815746965650),(465,232749654376493142173167067150),(468,12175256455500821782538),(469,12175328513094859710474),(470,12175328519691929477130),(472,36574286156393677350109216),(478,139104395952333),(479,1062978719373934731),(480,8043721780623295242378),(482,8634058125027780444298),(488,2434178864865653283477311055216692),(491,921139219441970303187357696050),(494,120410617782426),(500,132506453778649),(506,555396320233986056471557229193251877568522),(512,104580717400684026562592794),(516,8744693553474032943246),(539,9335133493863080427692),(543,1522266157712302098),(555,1058448728716075162),(560,14832787611),(563,9298244509316429734088),(582,297135835857880420980431011864),(585,119310770569368),(591,139101174456480),(592,12765561280206010277919),(595,316949224232488240312916312096),(596,16443482292),(598,1067478470241165512),(618,16174096465),(625,138553297944777),(626,9335115476167445512380),(627,68727262109756),(628,12322848423038628798478),(629,1288061931101593622),(630,57491443542417847953778846112267059206),(631,10551947470165694996494),(632,10551893412126692425745),(633,14020088512500852293692),(634,1085492868750647503),(635,9298217484421070184602),(643,104575551798932480008347677),(645,15637995687),(646,851283140152090678),(653,16175112400),(670,1135026962529230864),(671,297137347494716228791800496162),(672,891425031574052344718489354278),(674,15638003880),(682,138553095594014),(693,1058459725644046478),(696,277331515939561726010775109666),(697,307042076882487431396084695084),(698,13429788193594314162220),(700,1085496717980852429),(701,1085496717980590253),(703,13208413748962376736809),(704,563016479981961241),(707,1135039063399416012),(708,1080994218401956012),(709,1135037413930541228),(710,9298240006267967209642),(720,120960977428627),(725,139104396075216),(741,13724918087124272185396),(742,7627107077052457967525339045756980),(743,13724936103172250435636),(745,8892384605701536342214),(746,16443408564),(747,138554908508340),(748,16443482301),(766,4237315833064222388369022851401518292576829506),(768,139104060407869),(776,16443408563),(777,28992077918),(786,4237577169922119083631047376055497164277121058),(788,14351864145614343323654),(789,916142128071627735384957280306),(790,14499438098204019736582),(791,14647012050793696149510),(792,14315123789751604543522),(793,14942159955973048975366),(794,15089733908562725388294),(795,15089887040847405711394),(796,139102986403957),(797,1693419988129865753),(798,3481969),(799,3514655),(800,3547451),(801,139100838338653),(802,114852675792881974466011165),(805,132505044336841),(808,38689869402176441069002778),(810,3514649),(811,3547417),(812,282270278373146871828672757766),(813,3514653),(814,2535600816102142132265419658395682),(817,7121285487298574753916),(818,38689094625413994817773590),(819,14499591230488700059682),(820,4612194984015730294826),(821,14794739135668052885538),(822,14499591248083033849922),(823,12064621012759039246370),(824,106115422945453),(825,10884029392041627942946),(828,3350823),(829,30225285546889652440727562),(830,262473513392650549699564290058),(831,114852565094406983399596124),(833,3350827),(834,113809252556943),(835,3186995),(838,3350835),(839,3219787),(840,990912328639144083),(841,139102985756733),(842,3449143),(844,3547447),(845,76171181649404297657122872),(846,227),(847,4612109392530448465962),(851,11622025295916583059516),(853,2515266397298923009767857142906908),(854,3350845),(855,80273610948638),(857,309521584070553915114117136413),(858,3088705),(859,3547457),(860,14647165200672710262850),(861,2028448957264014187361744988487686),(862,3285329),(863,106115221397657),(864,3318099),(865,14942313105852063088706),(866,15052993570294320398402),(867,3318109),(869,98967590600806),(871,3187019),(872,80273610948722),(875,3481935),(876,3514703),(878,1080944184179867760),(879,123615100291544634567647238),(881,702641815480746012),(883,1085492868750647441),(884,3383643),(885,3416411),(886,3514715),(887,2515266406971510306941989988876316),(888,80273610948728),(890,1053941280395296874),(892,2596457950851484377202407091175456),(893,1711436585663037469),(894,3514721),(895,16443400371),(899,129207784136843),(900,3449191),(901,11806479223652350337056),(902,307042983687456028022492430370),(903,122407096840658888262115334),(905,1058466322848465038),(906,113812742193227),(908,3481963),(914,11806479192865622130736),(916,76472970792326687863947406),(917,4612194984015461744688),(918,4612194984016132948048),(919,1085497266394464400),(920,71032804635591001771688075),(921,96718788480624496352821280),(928,9334921798841869369497),(930,1139543212648317098),(931,1026942225639637192),(934,68725584363552),(935,4722911475605470642232),(937,4612231017210527318076),(938,309521584107542002496432750657),(939,131955220938833),(941,316950433453541336762647511119),(942,3416435),(943,27918336094),(944,28186771550),(945,28455207006),(946,28723642462),(947,1026919683100868776),(951,96718788228419618752167965),(952,13429788193594314203180),(956,7140032168159245733069956756258848),(958,58337017233056073467043871),(961,9335119933581074186256),(968,102816485294234),(972,871582330806827767166214570016),(984,2842752),(985,423374103060545565),(1001,4722848418613416312911),(1002,98967590600758),(1017,986391685037899933),(1018,96218610016391),(1020,80273610948662),(1022,837749804301860922),(1024,864771402066083873),(1027,981883686357368922),(1030,2329668603827925542803029412029136331589442111276283396130),(1032,139104395854029),(1034,2454431560583041301546289728946210),(1036,576496490458120222),(1038,96718788480624495413166097),(1040,1135006073687965820),(1042,3624149009),(1043,120960977551507),(1045,1053944579131539622),(1046,71032730812578761746538634),(1047,4362518561),(1048,106114214789273),(1049,3624149021),(1050,106115020071065),(1051,8117414157133615882380),(1053,76472675500278829288685715),(1054,28723126303),(1092,539769061058762446553242501160),(1117,98967590600818),(1127,1135006073687965813),(1143,1085497266461565127),(1144,1504246261309063238),(1145,1504264403250921542),(1146,196819561537571),(1147,125359158403281),(1148,113813011112078),(1149,3383583),(1150,10201383001),(1151,5973131289),(1152,131951596798041),(1153,10551947470165694996502),(1154,10552519497143265271830),(1155,13355924648406880313355),(1156,102816283074587),(1157,3449209),(1158,125358889861273),(1159,316949224343168706955740381216),(1160,36574175471425633317494801),(1161,1585315452715278367),(1162,1058466322848489614),(1163,981886980193509403),(1164,5131994362031248947700329339093024),(1165,13909362977973501091862),(1166,4722789854223926706202),(1167,4722911482202540408888),(1168,23690477662),(1169,576512435256164384),(1170,3383611),(1171,131951059845201),(1172,131951059673118),(1173,1139516821147631770),(1174,2028448957264014187371642338213922),(1175,3481959),(1176,38689869460746878073749542),(1177,113811198886033),(1178,4464634545523806421080),(1179,869298643206905910),(1180,1026940026280878283),(1181,2547999),(1182,1026937277300465809),(1183,15637733510),(1184,3547423),(1185,1058448728514478119),(1186,986402131606552718),(1187,4722789852024635015190),(1188,129204092354590),(1189,12987016786332369494033),(1190,174),(1191,10551947473466041819150),(1192,9298086821201158496334),(1193,911162559004888571988586995760),(1194,1020099166546584232057572294688),(1195,11437526296992653131814),(1196,932325396946477110),(1197,9335137994165448188104),(1198,14020088512500382261301),(1199,1085495067773821062),(1200,129758144094347),(1201,1288059732078305294),(1202,1139544860908855483),(1203,2629947),(1204,1139543212648366288),(1205,1139543212648317130),(1206,851266649557827642),(1207,103366643761299),(1208,1139513522008596634),(1209,455612715245090992391564951686),(1210,851266649557827614),(1211,139104060407989),(1212,38689020838453646253621274),(1213,869296444452053046),(1214,3416379),(1215,2580767),(1216,6936818038312860172408),(1217,139101174341792),(1218,1139531116141191322),(1219,16926990787607296603275289),(1220,16980418780),(1221,4722789853673566847002),(1222,1139536064883155144),(1223,3416445),(1224,14315123807345938333762),(1225,12987016786332369551377),(1226,16980418748),(1227,129205167055014),(1228,18136064262251954405949466),(1229,18136064257745605194104854),(1230,114363102470286),(1231,1056798),(1232,1572993),(1233,1056822),(1234,14020088508102268911676),(1235,4722789856972772868128),(1236,837755300248821821),(1237,13208413754460270542886),(1238,105563317338169),(1239,1053905541636317214),(1240,128649773473822),(1241,103915594293390),(1242,11745288327),(1243,10551947455322220896270),(1244,16174940269),(1245,1056870),(1246,113812004266123),(1247,1135039612953395368),(1248,102265051201563),(1249,4722789838828884639758),(1250,1966209),(1251,16175014089),(1252,16443400372),(1253,96218408665131),(1254,3449203),(1255,8634058125027579117706),(1256,770203506942501000),(1257,106115422855328),(1258,16174129257),(1259,9298244509315087302825),(1260,96218677100583),(1261,8634062630277010899082),(1262,986402131404865678),(1263,113813010899079),(1264,68916852324267943271751823),(1265,1053947873639292992),(1266,113813010628743),(1267,65289669010057027776749704),(1268,1914089222441615402),(1269,1135037413930401964),(1270,102816753819802),(1271,9335151511563212128460),(1272,2028404384168011861222355525255174),(1273,113643749955256794804297784),(1274,12953493664),(1275,129205167054990),(1276,1085495067438309519),(1277,138546317778974),(1278,1053947873034969143),(1279,1026919682631098536),(1280,9298028310144627318940),(1281,123616834470152191827386402),(1282,139102985822269),(1283,1139544862318485724),(1284,1058466322915647686),(1285,864757652734271518),(1286,8412661165696778182803),(1287,13651108582383788974135),(1288,111830102944390724457275474),(1289,9335079442422691348680),(1290,120410080764051),(1291,114363102011527),(1292,4612231017210527285304),(1293,16443449524),(1294,316950433453446740277469642783),(1295,4722789871818260496410),(1296,9335079442422691332250),(1297,8634067138824709456076),(1298,1630433368712503394),(1299,11806479192865420607517),(1300,7505387856700126030729720984199195),(1301,13356005721448725102666),(1302,869298094524833945),(1303,16174940265),(1304,104576031414278396255133725),(1305,134702725243050),(1306,86441664356061815668711446),(1307,1139516821147631786),(1308,1558314196654440474),(1309,846779546028187787),(1310,1139539913509396685),(1311,1657386792527913033),(1312,16443138194),(1313,4722789838828884672534),(1314,1657386792527921231),(1315,623992811276126011666770133146),(1316,1585333594590093344),(1317,4722929484506018873373),(1318,98416425255046),(1319,13429788193594314154028),(1320,4722929496601989464156),(1321,123617277192009961460531234),(1322,869297544769020057),(1323,1139516820946133145),(1324,114852675792886373519163437),(1325,102816082509963),(1326,1058466322915647623),(1327,15200693613226860347424),(1328,12953321529),(1329,564555066033151200969620537478),(1330,114363102257291),(1331,65288783381671362860073107),(1332,71032730817082911062605962),(1333,1058470171944542378),(1334,13208413754460270772294),(1335,129758144053323),(1336,12765561280205473407007),(1337,4103505916690493054526937070523963172245274690),(1338,13651113095330943262802),(1339,16174129233),(1340,70374918848544),(1341,30226244894692669781499910),(1342,73752592536779443454320793),(1343,8707921672962785788108),(1344,1630361895557636173),(1345,16175169709),(1346,12952510521),(1347,869297544366366874),(1348,106115489833105),(1349,1878064824006098994),(1350,29922832695026112912244742),(1351,106114483224733),(1352,123616539322239865447612450),(1353,4464535439940503601184),(1354,11437499272096421175334),(1355,1441218405574606873),(1356,145657470096019569166547312004427082432546),(1357,138554572284025),(1358,120960976576539),(1359,12953321533),(1360,117112015798416),(1361,11585118260682304167978),(1362,13651725653608265285682),(1363,13651113095330943262770),(1364,129207784546474),(1365,1139544860908806301),(1366,9298240006267967611082),(1367,9298140903427403153440),(1368,96218677207186),(1369,76473450479738995181469900),(1370,4722789871267564748826),(1371,9335137994166387826877),(1372,2535581007851665260734022372622370),(1373,13577366650333239771215),(1374,120960976511003),(1375,106114214731921),(1376,562985691509030944),(1377,1139543212648267957),(1378,16443408573),(1379,103366642786331),(1380,132506990542953),(1381,139104060408020),(1382,7383693401798483610300883088785451),(1383,1080966175620202523),(1384,132506990649549),(1385,11437526317883373985814),(1386,111838108835827811588194388),(1387,1085496717980950733),(1388,8412584596254762442891),(1389,1711436585662898236),(1390,106115221397649),(1391,1657393389933232205),(1392,106390195055571873393016861),(1393,7674710302766569627679),(1394,1504264403250921486),(1395,139104060408025),(1396,19949416044135956002979846),(1397,1139543211708735677),(1398,262473514573395310948597170186),(1399,113652604392412726822567977),(1400,1026942225773822109),(1401,114852675792886373922201692),(1402,96718788498638895130804256),(1403,1139540462862344349),(1404,103366643843242),(1405,4722888963654916227154),(1406,139101174235293),(1407,1630433370859986986),(1408,9335137998015014060238),(1409,98967590600734),(1410,1026919682832433320),(1411,837768498281513018),(1412,6383294111765278867592),(1413,1000293334364073782189368819741),(1414,1058466323519676623),(1415,6936818043812901617694),(1416,76473413397078220452782240),(1417,921139219441970303187357958226),(1418,106115422871725),(1419,842269349062525062),(1420,8412701696994047139994),(1421,9335115471769533120691),(1422,103366643802282),(1423,139104060145844),(1424,64383048328715367900954771),(1425,864790096045736000),(1426,1135039612953886892),(1427,986399381686542483),(1428,12953493683),(1429,101716571013289),(1430,65289410570967669760229511),(1431,106115221364881),(1432,16980517037),(1433,138553096110173),(1434,85772108242972),(1435,86447494243346117275418638),(1436,981886983817895994),(1437,139104396075240),(1438,12322906976431257542726),(1439,846779546699251858),(1440,63229100056630),(1441,51989713904173907562283144),(1442,9335151511563211866284),(1443,1139513522210095274),(1444,1058470170803527855),(1445,68915893012529461171970218),(1446,1080992561818869790),(1447,1139542662825058485),(1448,76171219011303095642980518),(1449,788210208870621214),(1450,788223404620783751),(1451,990912328102027403),(1452,1058466873409249419),(1453,1067478468093370536),(1454,3383424),(1455,2629760),(1456,1053944579802652841),(1457,13577348635934797389872),(1458,65289410570967669760229521),(1459,1139531114798727325),(1460,139101174456504),(1461,4722848418062922276878),(1462,11745443855),(1463,7416487435122425118868),(1464,12953550881),(1465,1080994218401956011),(1466,12765628834750780792858),(1467,38689869460746878073782314),(1468,990912328639144093),(1469,9298239962829606625341),(1470,139104060145757),(1471,1058466322915647630),(1472,12953518113),(1473,2064513),(1474,83571004612638),(1475,8043618171433854951451),(1476,139101174431917),(1477,869298643206905886),(1478,128104850071694),(1479,1135022565288525917),(1480,131955220422710),(1481,9335137989217175961781),(1482,13356040359),(1483,129204361732238),(1484,193138594659002634868287946758),(1485,138548935098401),(1486,102265051635847),(1487,13208386729564038815782),(1488,8670996655768945770638),(1489,9298086840444423741521),(1490,1080949682140225564),(1491,1067481767030939814),(1492,130305752514731),(1493,8634125667475574325417),(1494,11745214503),(1495,11744370703),(1496,1974501),(1497,96217670500491),(1498,247604330274300416515931127814),(1499,7651336297),(1500,128650444619881),(1501,98967590600824),(1502,13355924648408021327914),(1503,527418073891008798754985894024),(1504,129205234262191),(1505,981870491076845706),(1506,995384038738034832),(1507,8412584596256037658792),(1508,8892393622247847878799),(1509,1062978719843836079),(1510,124806650757288),(1511,1135039055613829232),(1512,30225396254380090508771338),(1513,68727329415222),(1514,8154375214670621786268),(1515,113643749955257346237980728),(1516,990912328102273181),(1517,139102986346675),(1518,788212957716758558),(1519,120410617364555),(1520,986391134476779675),(1521,106115557187614),(1522,11437499272096421175318),(1523,1139513522210095258),(1524,846779546028318867),(1525,68916815340722098231640220),(1526,981870484633411611),(1527,708167594684214036332414230542),(1528,981847947866824794),(1529,1139544861982597307),(1530,11744403495),(1531,544987238133006368),(1532,684613671464960032),(1533,544987237864570912),(1534,8633913992245572591751),(1535,85768014356507),(1536,6862891406993494630427),(1537,8633913992245572599975),(1538,76472970675220451356410024),(1539,132506722099345),(1540,233104854622302),(1541,94911671576630870917136428),(1542,1819518574713471015),(1543,94018513068170),(1544,14942425704639981224002),(1545,1067455927769473194),(1546,15053106169082238533698),(1547,1058470171944280203),(1548,1010195646232350740450671951938),(1549,846779546430816403),(1550,1324114368224616471),(1551,123617129618052973334986786),(1552,8670956117324985655441),(1553,252569993078367505851036745734),(1554,1914089222441812010),(1555,12987070839973459787793),(1556,113811198918795),(1557,1058466873409659027),(1558,2535600816102142060197929076195362),(1559,36573695793020527335497734),(1560,113811198886023),(1561,117570471193471488694116358),(1562,35738154893343),(1563,108202698242201285848326219),(1564,11745214507),(1565,11745411087),(1566,117570471175457090184601610),(1567,1139543212648267893),(1568,1657454962584387663),(1569,9335137971074227364009),(1570,13872496542763753201720),(1571,4722789871267766075421),(1572,16616688732437931716369072554770653190),(1573,549957784193497929607120731413282958934050),(1574,85766269509660),(1575,138553095815261),(1576,76171219020335034714677419),(1577,76169411027718040785748122),(1578,96718788228417418722279441),(1579,986394433816969373),(1580,6789090952341407989849),(1581,960671696029278924051612762146),(1582,14955417426364607916704153666395979791),(1583,932341341542989959),(1584,96218677125259),(1585,79169199742992),(1586,132505111437481),(1587,13466420430076284846086),(1588,15052993575241854238749),(1589,65288783431208759402250376),(1590,15827716260403152658446),(1591,66196547657538609962229900),(1592,2535548816574497813508442351271970),(1593,85770296508509),(1594,1134957139782451232),(1595,837719562094108699),(1596,8154420235271450837128),(1597,851283145185796126),(1598,8855491110951476633678),(1599,113254932684857),(1600,810742502201499705),(1601,810742502202245148),(1602,1080962878159519856),(1603,594245071879327059109264850984),(1604,1135039612953886909),(1605,1135035763588415581),(1606,68915413320603656676008073),(1607,981890282352779328),(1608,12765628834200219279389),(1609,864793943195303969),(1610,856725236208822013031818412063),(1611,837755296490463263),(1612,139104395731117),(1613,1139516821147582617),(1614,113647882318670430227349560),(1615,708167594684214036332414230550),(1616,106115489800337),(1617,9298140900131283918875),(1618,20106703344296274342267210407799521314),(1619,106115489833113),(1620,106115422724249),(1621,1080969473886650401),(1622,12886147105),(1623,10470228001),(1624,871572052945076654060579029024),(1625,59485062437019639940388342522091995207),(1626,138548666663001),(1627,138548935065693),(1628,106114483200145),(1629,10201727009),(1630,9298240005716868702286),(1631,4722875441310490812448),(1632,113259362271313),(1633,9298239938639143043128),(1634,38690090848697360352739384),(1635,38690238436166247341867100),(1636,8670987639219748421766),(1637,9298212923639857995875),(1638,9298140877040802046033),(1639,11584825526706189361181),(1640,119857236893723),(1641,12987016786332369543185),(1642,13208765039629923311714),(1643,8892384600202501546150),(1644,131948912058401),(1645,579393721486876025016562384936),(1646,76171182131347190535807123),(1647,76472970792327787375550618),(1648,55616380669045303061651592),(1649,1012665177679282912195445588002),(1650,113262583201825),(1651,1139531116342124698),(1652,12885737505),(1653,1139532216457429020),(1654,8053596193),(1655,20106845313730116569565395107298164752),(1656,109412029908202684592807978),(1657,7342742365850772844723108072390698),(1658,15369502753),(1659,13651540937845836177511),(1660,16107184253),(1661,128655746220065),(1662,119859653066785),(1663,138546787131425),(1664,702645109115854879),(1665,70374918914080),(1666,76169447853639547732762748),(1667,1080983771161509969),(1668,109412398870107956041179215),(1669,7969714102104837218440),(1670,139104396075209),(1671,131955220422686),(1672,98967590600833),(1673,14630789210),(1674,11806600824690579996704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2419808,get4 s2419808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2419808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32aa68bc9c70735 0x6143d64cab882e 0x5c60b88d010f1a 0x2ac2680c1830fb1) (w 0x3466098812d0356 0x229c44f8c7d0a9d 0x29561588a5498fb 0x346e19a82d91639)) (q (w 0xbf268ec17f09e1 0x11fc6434d1f84d2 0xb449087989a43 0x24860168a1e8f33) (w 0x59a487c02d121d 0xb40b54167805a 0x1416016850482d7 0x5a2280c02d0a01))) (q (q (w 0xb44a54169805a 0x128e01684a29297 0x13fa281c02d0a05 0xb425244ff805a) (w 0x25560168954894b 0xfea1fcc02d07f1 0xb41fb43fb805a 0xff601683fc87ef)) (q (w 0x264a4e1c02d1385 0xb450c4993805a 0x287e0168a349433 0x247a4a3c02d128d) (w 0xb43aa491f805a 0x184e01686128eab 0x1d7a3b0c02d0ec1 0xb43b2475f805a)))) (q (q (q (w 0x1d8e01687628ecb 0x290a4c5c02d1315 0xb44914a35805a 0x1a7e016869e9247) (w 0x1cb2283c02d0a0d 0xb4498472d805a 0x290e0168afa9263 0x24421d8c02d0761)) (q (w 0xb449a4911805a 0x29460168a50926b 0x1d4a57dc02d17dd 0xb448e4753805a) (w 0x37601680dc923b 0x2fea549c02d1525 0xb45fb4bef805a 0x2fee0168c0897ef))) (q (q (w 0x1caa334c02d0cd1 0xb44d3472b805a 0x30260168c46934f 0xca5bbc02d16ed) (w 0xb455a4033805a 0x58e0168162956b 0x1eca623c02d1961 0xb41d147b3805a)) (q (w 0x194601686508747 0x331234dc02d0d35 0xb46614cb1805a 0x33160168cc69987) (w 0x13a23adc02d0eb5 0xb464f44e9805a 0x2b860168ae0993f 0x1d3a3bcc02d0ef1))))) (q (q (q (q (w 0xb4525474f805a 0x1be601686f89497 0x129a65fc02d197d 0xb433244a7805a) (w 0x331e0168cd28ccb 0x1d92016c02d1231 0x8b44a6491998da 0x334e115894c98db)) (q (w 0x47c06e4d2380ea 0x8a6114894c9a4b 0x349e115802903a5 0x51e11381470455) (w 0x30060b389031801 0x1b12694c07b02d5 0x140a240c481090e 0x5a2243c413097e))) (q (q (w 0x3a431a4d2b8236 0x116c05886ba9a5b 0x3f4058816688b7 0x60c3f640b181d2) (w 0xac415788ba9a5f 0x44a699c3451a63 0x101c4514d3591ee 0x1f2c5478d329a6f)) (q (w 0x22040b787ed02ee 0x23dc0554d2f9a5e 0x5f43f64d398216 0x184a697cd2f0f4e) (w 0x1d443124d3b9282 0xb843098b5d0d6e 0x263c3af46258c36 0x2ece0048bb29a7b)))) (q (q (q (w 0x1bc0ab81070155 0x107c20d86c29a7f 0xf061ed83c09a83 0x28226a1c4890a01) (w 0x23a21c7c38f0712 0x84431b4d458c3e 0x317c04681ac9a8f 0x317e2de8884835b)) (q (w 0xc8e094811d0645 0x18226a4c2271299 0x142446f4d4b84ea 0x319e63385749a9b) (w 0x298e005800714c5 0x1744a64d4f972e 0x349e69382269aa3 0x319a6a9c24b10d1))) (q (q (w 0xb12633c1f103de 0x26b26aac217041e 0x4540b449ad84ca 0x297e5ae8a5e9aaf) (w 0x11c24bfc97f0589 0x6de13d81b7088a 0x111664f8c0110bd 0x1392238cb5f0669)) (q (w 0x27343b04b5f8aee 0x80468d4c018b6a 0x356611d8336993f 0x356e2cf8b5d0e4d) (w 0x357611380290125 0x254a63fcc7f10e5 0x254e3b18a5f0c7a 0x1d7a6afcd3d0bf5)))))) (q (q (q (q (q (w 0x69c2a94a8b9516 0xc145444d618346 0x359621785a49ac7 0x80458e8b4b0689) (w 0x268464f894c9697 0xee425c4d678652 0x21c01a80a89ad3 0x35b64188bc69ad7)) (q (w 0x14024f4c9e90ec5 0x9c0854d6f8982 0x1bc21880aa9ae3 0x35ce06a81568863) (w 0x357a6bac7190ec5 0x2f026afc5610c2e 0x33412c4d77843e 0x35ee21185029af3))) (q (q (w 0x24c26bec4170a09 0x130c2514d7f86be 0x360e2d884a49b03 0x181a6c2c3a1177a) (w 0x1d12185c30b1466 0x304c5924a338402 0xa0c2a04c138b46 0x361e36c87648507)) (q (w 0x45a4f4c3a113d1 0x36260b4816b01e2 0x304a6c5c4c114f1 0xabc19f4c1398a2) (w 0x34f669e85fe98a3 0x1aea2e9c4750ba5 0x29c405c844d0096 0x5c3768ab50a0e)))) (q (q (q (w 0x28d43b2863f02d2 0x29e4681837d0236 0x36361e583a88a0f 0x27c26c7ca6d10f5) (w 0xb14024801703de 0x1d9431f8a3502d2 0x29e26c8c75f12fa 0x36026c9c619099a)) (q (w 0xb8469e411f823e 0x36562de8a509b03 0x365e20e84211321 0x1b726ccc1750edd) (w 0x10da6cdc12d0262 0x26843af4b4f969e 0x35d66ba85529b3b 0x367e436829d10b1))) (q (q (w 0x368644181750f99 0x368e458812910d1 0x162a6d2c4571299 0x262a6d3c21f0c06) (w 0xa843c34da98496 0x50457a4dab8ed2 0x1534447414197ca 0x172a6d6c34b069e)) (q (w 0xb846c085fb08b2 0x5a22e5cb5d0ea2 0xa5414c82dd1892 0x297c4d3894101e2) (w 0xca44d086131386 0xb0c16d86309893 0x316a6d7c165187a 0x36bc51a89471866))))) (q (q (q (q (w 0x268430986410492 0x1f403f82498652 0xce462482dd0532 0x26845ae86b1066e) (w 0xae419a4c498652 0x26840eb81dd0516 0x26427a4c5b8652 0x14c03940998856)) (q (w 0x1cc61dc873080a7 0x23a20fac68103e9 0xe40874daf8912 0x2d960c98b648073) (w 0x22c041869d1059 0x32409e4db193ee 0xa6c0bd83a28193 0x4341ca8746827b))) (q (q (w 0x17c1e043958212 0x1d1e09681548783 0x30026d9c1990155 0x2aec3f84c018a12) (w 0x2aee3f487df0fd6 0x156a6dacaa7115d 0x187c487455b876e 0x1d469d8d2a921f)) (q (w 0x13be69d84ee9b6f 0x25326dcc16f13e9 0x52c5ea4dbb83ee 0xc1c51b820717b6) (w 0x2f56045840c8297 0x21f443d8c011101 0xb2c5f04c019342 0xc3e0df830e9b7b)))) (q (q (q (w 0x25125b9cb730b12 0x28824a2c08f06e2 0x6726dfc3570882 0x370605380a5006a) (w 0x2d6a6e1c08f1299 0x339c18f4b5b8a3a 0xd1e18883469b8b 0x2b826e3c0fb1959)) (q (w 0x13641de4ae18c32 0x2bd630d8af49b93 0x35ba6bdc6231af5 0x188c6be4d6f8c32) (w 0x2076310881c9afb 0x1726bbcd771795 0x2ec41f4405d83c6 0xd6e1ad8dbe87d3))) (q (q (w 0x19f2272c99509c9 0x186c0a0467d8346 0x161e5b985868283 0x292a30bc6171989) (w 0x185437c4a4b8c32 0xfe1ab803e8df3 0x34fa0dbc27d036d 0x188c3ad427d8326)) (q (w 0x129e31384a68eb7 0x28725b9c1a318cd 0x2a6c34d46278c4e 0xb6310802c8d37) (w 0xcde19489a1066d 0x3652310c61d1961 0x186c6c046158c2a 0x188e3118cbe8c37))))))) (q (q (q (q (q (q (w 0x1a01fc433007d 0x742219c2b1055e 0x282c3eb4a1d811e 0x2a6e07782529417) (w 0x12b647c84ad0815 0xd0a47cc2e914b1 0x265460249b39366 0x2e8c6814a59860e)) (q (w 0x350c3f74ba39246 0x16043f74c05933e 0x1d9e5ed87668b03 0x1e343f085810fe1) (w 0x1e6c07688468b03 0x32c61a18cac98cf 0x50c09f805502bd 0x50e10e8158827f))) (q (q (w 0xd0a10ec195151d 0x32b46578cbf860a 0x27143cc4cc582de 0x34fe150891e8f33) (w 0x1f7c44b812910b9 0x2fb44bf8afa9a87 0x7ee0fd8d2692ff 0x2bee57d8b8702d1)) (q (w 0x24a1e3c05f078d 0x29e26c0c0050012 0x3b451a4d958aaa 0x15543d884009b7f) (w 0x7dc69344018fc2 0x60420c8a788f63 0x373626086169b97 0x220a6e7c0ed02cd)))) (q (q (q (w 0x282c3f74ced99da 0x367e6cf883e9417 0x214443f829d11c9 0x141e26185069ba3) (w 0x1fac3b682a11221 0x1f9c3eb87ef0f1a 0x374e4da894c9223 0x3756452862311c9)) (q (w 0x198e0dc8663067d 0x2bd26ebc16f151d 0x3d46704dd9853a 0x376e4868d0a99c3) (w 0x5626eec0f5019d 0x6b4117413f827e 0x166c20b8cbc835b 0x98c585422f8b3e))) (q (q (w 0x155c5ad855c9617 0x122c15282aa96b7 0x92c47542a58906 0xaae16282c705c2) (w 0x13fa241c1c70451 0x21ca245c5011956 0x21a2655c87f082e 0x20c40c84ddf882e)) (q (w 0x105460a4de182de 0x19f26f1c5010a0a 0xb0c160804d0416 0x84e1be82128cfb) (w 0x5c265dcde11975 0x5bc65883070622 0xb24595810882e3 0x2432658c0c70182))))) (q (q (q (q (w 0x20ec0858de189c2 0xc443f280d5018a 0x5c401d831f0352 0x6e40b88c9b02de) (w 0x280c60c874e82e3 0x269419984c909f6 0x171c2e2898f0d62 0x1fa46af8d9d16ba)) (q (w 0x26843f187d10fba 0x89a199c7eb0fb6 0x1fbc5a883331292 0x6e414981e303d2) (w 0xec67087f1056e 0xcce0b78831063e 0x17160b882d90352 0x16943f58d0f0e55))) (q (q (w 0x1f6c3f88333065e 0x22c3f4816f1062 0x26c04380830d5e 0x3540ac81550b16) (w 0x21c0418c930d5e 0x5bc418831f0372 0x34d40ac409b9782 0x8b409680d503c6)) (q (w 0xec05487e50352 0x5c418f85c50136 0x2c0a04dc16f1062 0x20c41a183010606) (w 0x6a62af8d3c82e3 0x26e66281bb0135 0x5bc6628171063d 0x1cac27e89a48603)))) (q (q (q (w 0x39c1468331065a 0xd44c786950212 0x1f5c357875f0ec2 0x5bc11f825504da) (w 0xcb606f87db1342 0x2442a789b10fcd 0xb440f687e90ebe 0x26843f58b4d065a)) (q (w 0x1fa43f8816f02e2 0x26c63d8a3b1782 0x1002196ccc50602 0x4d468c8d6b085e) (w 0xcc60b889a1022a 0x1bc12a8bdd0729 0x55416989ed02b2 0x5bc06f832d0662))) (q (q (w 0x28ec5e08cc50fca 0x2c3c04d830118f6 0xcb6180809b18f6 0x247a198c0d50e8d) (w 0x44c2dd847d1416 0xd43f789a10502 0x9cc13c8be71a32 0x6fc5a2817101be)) (q (w 0x303c5b241719782 0x37c3f2839b07d2 0x1abc3738d6a8503 0xa04555883b0ba2) (w 0x1f9406f8171163a 0x2c220b8cc7b1476 0x2fa43578087006a 0xcb451d81711606)))))) (q (q (q (q (q (w 0x331404d830118f6 0x1ccc46f409b82de 0x220a0b8c87d109e 0x268443f887b02da) (w 0xa062ea860682db 0x42a180c3a107f1 0xb4213bc11104ee 0x2e1a064c2d50192)) (q (w 0x14c054432d97da 0x1ef416f887280a7 0x2f9454280308667 0x198434a865f12fa) (w 0x13f663b88468803 0x15322c5cb8d1299 0x21f41d087630e32 0x14922e2c9a110ea))) (q (q (w 0xa843da45c79966 0x1d1e13c8d4a8e67 0x1532399c7330f15 0x149a3eec3cb07aa) (w 0x294241dc1e103b2 0x142443249498c32 0x2d0442749b190ce 0x28ee6e4839293db)) (q (w 0xe3e586838f06b9 0x250e03a894310b1 0x1a644b18903051e 0x26b44d086131282) (w 0x1e5c42080ed1b8e 0x64023812a94a3 0x59c058828f17ca 0x250432b869912c6)))) (q (q (q (w 0x16f457085eb0e96 0x14142088969110a 0x12243ff88711342 0x250a058c0ed1b8e) (w 0x1a644b1828f17ca 0x1a122f5c0ed1282 0xee45bf8777104e 0x2c443f8cab1296)) (q (w 0x17b420884bb0a5a 0x1c043a585050a02 0x268452888750bd6 0x26b442088830912) (w 0x116a058c7971b8e 0x2c44a645eb8702 0x1a1635382c48163 0x2ef402683650d75))) (q (q (w 0x1f741bb843d0876 0x1f4c2848b7507fa 0x1c6436b83a10602 0xc063b286ed0ec6) (w 0x63620c818d1245 0x1f121bbc73f0b9d 0x1d9a2e7c8d905ea 0x187c46f46a79312)) (q (w 0x1d2e045894c8d77 0x25323b3c3ef0aa1 0x307c5eb4871937a 0xa9c2f2880c9287) (w 0x164430a45e58546 0x13fe5ae86f709fe 0x17ec5298b2f0f71 0x1ebc3e08ba50b22))))) (q (q (q (q (w 0x20360f082930b1e 0x17ec2ce82631a8d 0x197412e8c4a9297 0x20344a585610ade) (w 0x78429c8c151822 0x1ebc3e089350bce 0x1ccc26285bd0f76 0x2d743a887430e4e)) (q (w 0x97630e8761139a 0x15bc399cc1f0f69 0x13e460a8aef1296 0x1d0c3a8825d090a) (w 0x1ebc3e08b5d0e4e 0x9762de861d0f76 0x1f043db82e90e65 0x2f5c3e247338f5e))) (q (q (w 0x187412e8b5d0e86 0x312a12ec7cd0b7a 0x2f5c29d865d04be 0x15bc2de861d0bd2) (w 0x1ccc15b82fa901b 0x1ab440685e504c6 0x15bc2b686c50d86 0x18543938751139a)) (q (w 0x1f045ae87610ea6 0x185c30e87bb0f5e 0x12145ae87430b7a 0x9743e6861d08fe) (w 0x2d7427f81da85f7 0x16f430e825d05f6 0x35dc2c641db8f9a 0xc5c006425d8402)))) (q (q (q (w 0x2ef440742fb8626 0x32227fc1a3034e 0xc0c11582b5032a 0x2c940fb89d30ce2) (w 0x2f1c6288b048adb 0x35b41a1461d9762 0xc0c064822a8d5b 0x2ec4356819503ee)) (q (w 0x1d4c3e540c9892a 0x2f8c69d89b70f9a 0x2e3419f807505b2 0x2e0c064861d03d2) (w 0x1ab40b781951666 0x17bc24a856d1762 0x7a415a89be8193 0xc1419f861d8192))) (q (q (w 0x66c2f784950ada 0x7a458240c98192 0x2ec41a289f513a6 0x125430e856c8d5b) (w 0x6a42d2461d8bde 0x2f1c5c68b83013a 0x2ccc30e833f05b2 0x15b435680c91ac6)) (q (w 0x3265d884950bde 0x172a0d4c6191b15 0x280c2d6856d8e7e 0x1584551854f0d3e) (w 0x184c3208bfb0e32 0x15b22e5c2e11abe 0x584146456d9406 0xa541208af5123a)))))))) (q (q (q (q (q (q (q (w 0xb8430986990d6e 0x280c20f86c48c3b 0x1cce30e861b07a6 0x172c2d683d10b35) (w 0x18f4551854f0d3e 0x184c3208bfb0e32 0xf4c1708d5f08b2 0x2a621e8c5610c36)) (q (w 0xa641e983d106fe 0x18f4392872b0b36 0x116430986b717f6 0x158430d82e11abe) (w 0x1b1429888d687a3 0x357c22c88c9112a 0x21b42b0861b05c2 0x2a04284853e8b97))) (q (q (w 0x2fec38c85cb06a2 0x15842b68a030c36 0x8cc436858f19f2 0x14fe46482391036) (w 0x14fc39687330fdd 0x232444a881b07a2 0x357c22c858f19f2 0x237c2b0861b05c2)) (q (w 0x18743f743d190da 0x21b42c78cf907a2 0x59c03c8c3287a3 0x69c2a7407982d6) (w 0x30b41d8453f8346 0x9721d8c5930b2a 0x4d4543456d8d3a 0x186e3988a688b97)))) (q (q (q (w 0x129230ec4dd17b1 0x1bb40918a350172 0xaec146463d8eca 0x184c34c80ed146a) (w 0x8ac0f681628d3f 0x1fb408d82eb1072 0x21ac4758d450f96 0x35140b787ed1b6e)) (q (w 0x364a392c86b0f96 0x4cc3684731882e 0x2e243924733825e 0x20e446388bb178e) (w 0x2adc503433b8676 0x12242fa85008f77 0x34c447487a70c76 0xb84440833f10a6))) (q (q (w 0x242c37b82c505b2 0x197c33088fb12fa 0x5a43f6465f9a8a 0xb840b1466180ea) (w 0x864693480d9102 0xd0c4fa83250372 0x1fb2192c8390e4a 0x214c10e87a71b7e)) (q (w 0x1fb44c387a68e4b 0x214c19f8ca70526 0x1fb46e787a69297 0x22ec0f18345032a) (w 0x8b40e3894b0626 0xc94392865f0cc2 0x20e42f78d45056e 0xc966a2880d10a6))))) (q (q (q (q (w 0x169232fcd0d16bd 0x15a1c8c39109ca 0x137c10486091766 0x231c33084ad0456) (w 0x15e2c285771072 0x22cc26e87330969 0x157c02b88a313d2 0x16145d38bfd11ba)) (q (w 0x1d9431f88390aee 0x15dc46e85510732 0xadc4d483910abe 0xc94475816305b2) (w 0x1fb202bc7630e32 0x326469887a70d3e 0x220419f88530526 0x23ac0b182d900ae))) (q (q (w 0x2eaa02bcd45064a 0x348c0b443258372 0x1a7e25d802c895b 0x2da2392cdaf0f4d) (w 0x34b42404733969e 0x1b142dd8942901b 0x157c2b285630c0a 0x2edc242859910a6)) (q (w 0x2314449881711d2 0x2d7439387611216 0x248c53c84530976 0x237446a8d2f1a8a) (w 0x357c13384709287 0x1cb24a5ca0314a6 0x23744a188eb176e 0x6cc172886a8e5b)))) (q (q (q (w 0x17ec16c82111782 0x231440b81df0b26 0x197447449439072 0x214c4358c0b0482) (w 0x16742fb856f0ada 0x1c9c41c8893102e 0x163c3af897d16ba 0x23a22cec8eb0a8e)) (q (w 0x1d442ce89430bba 0x1cb4491845316ba 0x29e44498c110d02 0x23ac4628d451a5e) (w 0x21ac1208c0a8b3b 0x151c41c856d10a6 0x23a2120c75f12fa 0x17c4120863715de))) (q (q (w 0x16642cf85f7042a 0x304460a86810b3a 0x242c4628893102e 0x29e45ae87270ec2) (w 0x1cb42c78d451a5e 0x1214474424191d6 0x34bc49182410b3b 0x29cc46a42419a8a)) (q (w 0x1c9c462889311d2 0x16742f7854716ba 0x29e4229872d0482 0x9066978d451246) (w 0x20e464f8af510d5 0x34ca2cec29d1a5e 0x167444085f7832a 0x1e9c34e88530af6)))))) (q (q (q (q (q (w 0x364c3e588e90912 0x248c5ae86b11072 0x9044718d451a5e 0x11bc63587448d03) (w 0x2584565869d03d2 0x281c392854503d6 0x23ac59d85771a1a 0x248c23e88390d02)) (q (w 0x35146978a790976 0xcea0f5c24111c6 0xcfc0ca8325062a 0xcee41c8d3316d2) (w 0xa7419a8a050bd1 0x34bc296833b1102 0xf3465289568677 0x11be2a785510a46))) (q (q (w 0x71c43582b912ad 0x11bc0f68227163a 0x84430485bb0bd2 0xa74549833505b2) (w 0x34bc41c8893102e 0x1ac43b086951216 0x12ec3b1871916ba 0x30f4024805688df)) (q (w 0x287c08d8d891322 0x21ac3e58c690996 0x34cc5b487ed032a 0x168c2af846f1102) (w 0x231444988170676 0x2d7435887611216 0x114c25d87650c7e 0x238c0f588dd14f2)))) (q (q (q (w 0x12243d384850482 0x15e6978d451246 0x220423786930669 0x2cc402b82931a62) (w 0x2d7435888d510a6 0x237453c84530976 0x1e9c12088e303d6 0x351449188e90912)) (q (w 0xa7423840579a5e 0x65441841eb94a6 0x2bd454d828a8483 0x7ac14e8ad30392) (w 0x34bc46288170e16 0x2d7435887610d2a 0x220410e85f68677 0x1fb446a88530676))) (q (q (w 0x1e9c6088c150d16 0x1f2c4748489090a 0x224c02b88eb1b26 0x34bc53c8923118a) (w 0x2a4c42940579a8a 0x235219dcd2f11d2 0x71c1af846f9356 0x1e140458933081a)) (q (w 0x20e420b84231146 0x88c69345458822 0x7b43b388a28447 0x14a4111822b081a) (w 0x20e40f3850b11aa 0x16942af87630e32 0x151447185a70a5a 0x35143b0870911d2))))) (q (q (q (q (w 0x34da111c0570822 0xe64208835f07de 0x14a629488d487df 0x89c0f6855107de) (w 0x1d8c38c88390446 0x16ac46e85a50abe 0x151447185a70a5a 0x35143b0870911d2)) (q (w 0x24b2111c0570822 0x8441be847f04d2 0x242c19a874f0bd2 0x17de5ae86b10ec2) (w 0xf2c2fb829d10a5 0x75c11381ed0aa2 0x23742968223038e 0x16942d585a70abe))) (q (q (w 0x205c474854511c6 0x34bc41c88c51126 0x1d8c38c87610e12 0xcec02b84111a8a) (w 0x228c5ea87848447 0x104441c84170846 0x2bd41d0812a8a8b 0xa7407888dd144e)) (q (w 0x34bc44988170b3a 0x5a44e18853009e 0x1b443f683fd015a 0x22c04180871146) (w 0x2d743588d2f1072 0x1d9431f87630dae 0x23a411188eb1a8a 0x11fc681468180ea)))) (q (q (q (w 0x10740d98c110d86 0x1c2c40e82310842 0x14a2349cb5d0d62 0xcd4108823d03be) (w 0x8b40e38853053a 0x163c3b087090d02 0x2d74358870b1072 0x23ac47486930f0a)) (q (w 0x351402b833b0446 0x205c44988c51a5e 0x5a40248ae88d03 0x3bc2f98ac70aa2) (w 0x17a44ab828f01e2 0x8f40ef81d70fda 0xcd443582d90422 0x167414e88dd15ea))) (q (q (w 0x242c4628893102e 0x1d8c38c87610d2a 0x34bc38587650c7e 0xfbc4298b5d0d62) (w 0x163c47486930d02 0x34bc4628893102e 0x23ac19d80571a8a 0x71c29442238446)) (q (w 0x1e141af808b045a 0x108c2cb85451146 0xcec11188e3082e 0x35143b087091072) (w 0x12243a7422380ae 0xcfc62882930f4e 0x35142c288bb062a 0x169c29685a511d2))))))) (q (q (q (q (q (q (w 0x15c20882231102 0x65c6398bf88677 0x88c4408d2f0332 0x87c45d43ef91d2) (w 0x23ac1f789f50686 0x238c2d28cc10676 0x88c44088a3082e 0x1e9a10fc0570822)) (q (w 0x2cbc3f6833b92c6 0x87c5c681e900ea 0x330420b88e30b4e 0x1d9431f88391146) (w 0x220442984111a8a 0x238a10fc0570446 0xd7c28585a708de 0x22c116840d038e))) (q (q (w 0x35143b087091072 0x87c02b88e90822 0x8b4285840c87df 0x4744f088b288df) (w 0x86c69981950f96 0x1694463893f044e 0x1b446978661022a 0x169c237808f011a)) (q (w 0x11bc03a833b1072 0x108c47185a70fda 0x214c10f83ef0f0a 0x15c20882231102) (w 0x351441c87650c7e 0x87e32f85aa80af 0x169a111c3b913bd 0x24fc4fc433b88de)))) (q (q (q (w 0x265c4fb8b490052 0x11c415d89468053 0xfbe19489a1146a 0xca44d085df08e1) (w 0x14a61cc8a2888df 0x357a2a2c2eb0ea5 0xa5c40a459d8b7a 0x17ce6c38b3c852f)) (q (w 0x1e5c4d089ad08e1 0x19862848d088cbf 0x190454a8bf50581 0x2642340c24b0d32) (w 0x2a2a368c4bd097e 0x1c961258da9153a 0x1e5a396c16f15f9 0x251a3b3c18f16e2))) (q (q (w 0x1e16125865102c2 0xb643c6829300ae 0xd143c983050f2a 0x1cb43d586190ece) (w 0x32bc0c7879702de 0x1dcc03d8844831f 0x1d9e5f787ee8c33 0x1e5e3f781810f0d)) (q (w 0x21b23d3c169133d 0x10040b3461f8c3e 0xc6418a8d108803 0x91c16147cb9342) (w 0xe444e247ed85c6 0x25346018ba6902f 0x26d4017847a9073 0x1e9a429c94d03a6))))) (q (q (q (q (w 0x2504429822d00ea 0xfa4284854f0e36 0x259402b811508c2 0x349c0f688391256) (w 0x344459482791376 0x1aec1a1816f067e 0x25344d08bb1043e 0x271440b85850abe)) (q (w 0x257c2018aa08b0b 0x140628d7908f6 0xfa45e28b3f1256 0xd0c2d3809d067e) (w 0x34640cd40c59342 0x2a8411f8c311256 0x18242dd85d50b6a 0x153c38b89cd018a))) (q (q (w 0x15c04e89bb0a12 0x78c2d381ed045a 0x310c33181e91656 0x205c2af85850376) (w 0x2ec41a1821f0d76 0x26844a689c5067e 0x2adc4e240c58bde 0x6f468841e9818a)) (q (w 0x31418a831903d2 0x2e3459d41e99342 0xc5418c8d11138a 0x16164a689a1018a) (w 0x2f340f385a31389 0xc5418c82270ab2 0x3144d0894d0c06 0x267c03a897e83cf)))) (q (q (q (w 0xb640f485850c3e 0x7b40b783070636 0x79e06289a103ce 0xd146888c431389) (w 0xc5418c894d03ce 0x79e4d080c5060e 0xef434e8bc90869 0x27468685770b56)) (q (w 0x27142d58c43068a 0x262458283070b0a 0xc544a6831903ce 0x27c20f3c9a1018a) (w 0x7c40f780b904ce 0x16e42da8513003e 0x14ac2a7853f1b5a 0x24bc38c89cd173e))) (q (q (w 0x26644cd86a30d42 0x157c0ea82d90062 0x1aec284824b038e 0xc942d18ba71376) (w 0x79c4d08307138a 0x7a606287cb129a 0x178c3f7811b0f99 0x31418d892f173e)) (q (w 0x18dc1bb43199342 0x114428b85db04ce 0x16e42da81a303de 0xc6435187350582) (w 0x142406282d90bde 0x10e425b8d1284cf 0x15342dc8399093a 0x99c340871b0e6e)))))) (q (q (q (q (q (w 0x92c28481e9022a 0x157c0ea86bb05b2 0x2e9c4dd81c71b4e 0xc1c4e283250b46) (w 0x1f2c4a681e71342 0x187c4d18057018a 0x3164d080c5060e 0x79e1a186ad1911)) (q (w 0x2462062c0c51705 0x7a606288b51876 0x99e0b783431b41 0xd7c49881c703d1) (w 0x99c48c8075139e 0x80416588df00ae 0x4b43e687ef11ae 0x26f43788137116a))) (q (q (w 0x2db40b441e9818a 0x1fbc08a87650c7e 0x5dc3e64267818a 0x4b43f782670633) (w 0x1d40b587ee84cf 0x313c18887cc864b 0xf7445a8d031232 0x43c0b7847d121a)) (q (w 0x232c07687a91962 0xdde06280c1019a 0x5bc0bc81090f51 0xa4434b863f064a) (w 0x8fc52680c106ee 0x1d4595896f05ae 0x71c04587870fde 0x23c378826703ca)))) (q (q (q (w 0x89c42a8c290456 0x2dac45a41799a4e 0xda20f2c0c511be 0x2604133c2d5000a) (w 0x17c45b68300864b 0x16d440d88c9112a 0x153411f8761139a 0x1d8c38c85090742)) (q (w 0x28c43f74301818a 0xc4430287cd0976 0x15342af830111da 0x1bb419288a50742) (w 0x16ec3b187190eca 0x15c46b85090b6a 0x8fc0bc8761139a 0x276c45a4301818a))) (q (q (w 0x1bc406688df0602 0x23b2180c17904ce 0x168425d86030bfe 0xc044168bcb0abe) (w 0x1a740bc8b5d0ea2 0xc9416c82670de2 0x99e16b8a5b018a 0xc061008be11b61)) (q (w 0x2ac2192c20104cd 0x80419281791b02 0x276a180c3250602 0xc0409b8009088e) (w 0x21c04186f086d3 0x13a455e84f086ef 0x1d9425d86d70c7e 0x1d420c8a790ec6))))) (q (q (q (q (w 0x1e5c3c388a50fde 0xda6062836906ee 0x229403a841903c9 0x169a21ac3690602) (w 0x12de0b78ced0d5a 0x104425b841711c9 0xda4452807503ca 0x113468144b78602)) (q (w 0x18a436889910fa6 0xff40b4801f024e 0x105420986d70c7e 0x7943b187651386) (w 0x206c464889500ea 0xda445a83a10fde 0x2b4452830111be 0x12dc21a878706ee))) (q (q (w 0x35fc1cb401f818a 0x15842dc88e50512 0x377447684390886 0x232c12a80d717ce) (w 0x3143b089cd0a12 0x1f3418c8d8881af 0x33c29880d50d8a 0x16a421c845111ca)) (q (w 0xa2429685b90b6a 0xd7c201852b0a4a 0x206c464889500ea 0x39c046808f0de2) (w 0x35620f2c0ed0f52 0xb4c44182d902fe 0x3142b088ed1256 0x109c2218a0c8633)))) (q (q (q (w 0x101c18c88e5072e 0x22c3c388cb03ca 0x215407687a903d2 0x1ac43b089cd0e12) (w 0xe643b2863f16ba 0x1c642a783cf0abe 0x15c2848d750ec6 0x23404786f111ae)) (q (w 0x7b418088df0fde 0x796062801f02f2 0x5a452a817f1105 0x22d40b9849d0f9a) (w 0x8fc06685b90972 0x153c06b89ff03ca 0x273438c863f0732 0x1d843b187651aea))) (q (q (w 0x235c07685090f52 0x232c03a81e910aa 0x7dc0f687ef11be 0x1bc4045878702f2) (w 0x15c00f808d011e 0x270a06bc0c50602 0x35c06287ef0f2e 0x7e03a801f0116)) (q (w 0x221443e859d10fd 0x5ce14f8ab881af 0x356a0bfc0c50ec9 0x8542b841e5818a) (w 0x7de3588d6683d3 0x21fa180cbb911b5 0x29b443243199b1e 0xa5433e436990d2))))))))) (q (q (q (q (q (q (q (q (w 0x19a1bbc1dd0496 0x190c68140678106 0x20e06284891a7e 0xce21cbcb850fdd) (w 0x3142824339818a 0x100e062850087fb 0x179a213c0c50bd9 0x3142f44435818a)) (q (w 0x14060628598896f 0x166a282c0c50bf1 0x3142fd4531818a 0x140e06285028b0b) (w 0x167a19ac0c50669 0x3144e14599818a 0x167e06289f28b37 0x251a2eac0c51a05))) (q (q (w 0x3144bc45db818a 0x179e0628b5c8bc7 0x184a2f4c0c5123d 0x3143b045ed818a) (w 0x17e6062875e8be3 0x1f4a2fdc0c50ec5 0x3144c545ff818a 0x187e0628a348c27)) (q (w 0x24c2321c0c51245 0x3145214663818a 0x1a860628a788cfb 0x269a351c0c51239) (w 0x3142e646ad818a 0x1aee0628c088b9b 0x206238bc0c516ed 0x3142fe471b818a)))) (q (q (q (w 0x1cd60628ab48bfb 0x31520b1c0c502c5 0x3146234737818a 0x1d860628c9c8ebf) (w 0x1de2328c0c50ca1 0x3143a74763818a 0x191606286448e9f 0x3452332c0c50cc9)) (q (w 0x31468d4765818a 0x1e5e06289208ef3 0x297a243c0c5090d 0x3146cc47a7818a) (w 0x1f4e0628da88f97 0x1dba40bc0c51b21 0x3144a9476f818a 0x20e606289189033))) (q (q (w 0x27a2429c0c51ae9 0x314283486b818a 0x22060628ba28a0f 0x23e2449c0c51515) (w 0x31424548a3818a 0x11c606284708917 0x13ba459c0c515e5 0x3146f144ef818a)) (q (w 0x23160628d949177 0x5c2117c0c5045d 0x3146e54171818a 0x1a160628684918f) (w 0x18f20c6c0c50319 0x3144a5463d818a 0x7ae06281ea91ab 0x1a4a2fbc0c50bed))))) (q (q (q (q (w 0x3142f94693818a 0x1c9606287248be7 0x1dda062c0c50f09 0x33cc43a478598c6) (w 0x6e44eb48dd90f6 0x23a62f3875091c7 0x12da359c29d0d65 0x142461248eb8b7a)) (q (w 0x227444f88f98bf6 0x21ac5f8854e9233 0x1612435c5fb0e32 0x198c432491d85c2) (w 0x14bc5cf491f90ce 0x2be20f80ae9243 0x3002491c4bb0ba9 0x2172496c8410496))) (q (q (w 0x2112498c8690c46 0x176a49fc8510c46 0x118423d49438496 0x12ec41985d488c3) (w 0x248a4a3c7b508fa 0x127c420494b88fa 0x127e4a5816f0316 0xab44a9c1871495)) (q (w 0xbe43a1843503c2 0x1d4c2f3826305ea 0x127c42b8bd31432 0x12ec3fb884910aa) (w 0x2da217cc7b508fa 0x9e64b28a1b04f2 0x134426786c31615 0x784459859d0a72)))) (q (q (q (w 0x21443388b24893f 0x1fdc424884f093e 0x14b414988571086 0xb642af8584893f) (w 0x127c2b6833f0b46 0x1d0c3a884350a5a 0x2f4c50c85e70526 0x1ed423e827910ae)) (q (w 0x292a13cc85505f2 0x1fe224fc7b508fa 0x211c53289450b42 0x190c26188450822) (w 0x214423e85d50c46 0xbe4425890d077a 0x1f5c0ba849f10ae 0x133e13c88410f6a))) (q (q (w 0x215c26782650059 0x9e44208175093e 0xbe43da847d10aa 0x214a016c94d0fae) (w 0xd54249417583da 0x363440a8c3684cb 0x15340f881ef0b82 0x21344f688f915aa)) (q (w 0x17c44e687090fee 0xd4c37085fb0e32 0x210c42489910d9e 0x11f432182798a8e) (w 0x282449f42f986ea 0xe2417c884f0726 0x11f432184111096 0xe4c49f42f9908e)))))) (q (q (q (q (q (w 0xe2623e884b161a 0xe2442789ed0a99 0xd742208a130732 0x2b9c2af826505f2) (w 0x130c26584c7108e 0x175438c88570976 0x212c42a85fb12a6 0x3ec016883f08fa)) (q (w 0x15120c3c7b5030e 0x20cc20142f9899a 0x190c20f82788713 0x157c2be884f1066) (w 0x211c6e4885115ce 0x251c1c484c3098e 0x179c37b82f910ae 0x1e4c48683c910aa))) (q (q (w 0x212c016883f030e 0xb4a016c7b508fa 0x30c071818784e2 0x117c016813502b2) (w 0x21544d68a188187 0xc1442b827988fa 0xb45bc80c30622 0x11f43c9817d1246)) (q (w 0x10d456488508187 0xc4442b8bd30b3a 0x213c0ad874305b2 0xecc1ef83e10bce) (w 0x136c58c885507b6 0x11f4425890d0922 0x30e061802d026a 0xb40c18cbf1081)))) (q (q (q (w 0x256408380a28713 0x1dcc037883702be 0x21446be8cc7108a 0x104425d850d077a) (w 0x1d345f785d510ae 0x21540bf86fd0712 0xb423e884b121a 0x1822083c8470fae)) (q (w 0x57c23480e304fe 0x38e0168311106e 0x536188814d030d 0x18a403e8a171089) (w 0x45430f816901d2 0x1fe4008814d02b2 0xc4442187f701b6 0x17b44a080e300d2))) (q (q (w 0x11f442a8bef0822 0x46016879302fa 0x10d4008837f0da1 0x1d0c30485bb1436) (w 0x212442a8bef0bce 0x30c423847d1086 0xb4188879302fa 0x5f423e85d50976)) (q (w 0x6fc03840118f26 0x252c3048a1b04fe 0xb4188801104ca 0x5f463a879302fa) (w 0x30c42381070f26 0xab2008c7d708fa 0x10d40f082e905ca 0x21245e98a190ea6))))) (q (q (q (q (w 0x1c642a847d0fee 0x1e4c0388de110ad 0x17543a1817d0306 0x11f442584bb0bce) (w 0x4441f87d7005a 0xa4c31c85e880e3 0x30e23e831b0682 0x30c42b8a611431)) (q (w 0x2154016847d1082 0x214449a884c81b7 0x38e42a85df08fa 0x2bc3628ce3066d) (w 0x20444864107883e 0x16f442b810710a2 0x26b415182a70b7e 0x1fdc4248427086a))) (q (q (w 0x215441f884b1086 0x104419487430d62 0x11f448985d507a6 0x1f5c0c185e70dee) (w 0xb7454887a6820f 0x170423785df0d8a 0x169c071414d8b7e 0x14b41bf814d0bd2)) (q (w 0x175420883d3020e 0x1bdc06d81831226 0x1fdc42488550bce 0x20fc3eb847d1086) (w 0x25ea038c0710022 0x20cc3da40db9972 0x41e0be87d681c7 0x1ac20c3c8250ee5)))) (q (q (q (w 0xd1442041bf8bce 0x21020f0c16f105e 0x38c0f0882f01b6 0x38e13a82b281b7) (w 0x1e4a06dc0db030d 0x17ea06dc0db020e 0x10244f541078dae 0x10bc6038d650a16)) (q (w 0xf5a0c3c08b045a 0x18dc39d87110506 0x78614a82990cd6 0x2534141c1b90f61) (w 0xece25d86a08713 0xa7425b86b50669 0xa3460e828a8793 0x211c27787d687b7))) (q (q (w 0xf46ed4409907e 0x5bc0c88cf50736 0x3222fc4e1195a 0x11a61ca82af0562) (w 0x117e0b78afd08bd 0x11be3f281770f85 0x1b9c1ae803d1b65 0x3d406c84688927)) (q (w 0x36600480730926 0x32ba24fc58315a1 0x62424f846f01b2 0x117c18f8b3102de) (w 0x10cc01a811281b3 0xabc158800a88bf 0x44c18a8c8c899f 0x117c35784cf067a))))))) (q (q (q (q (q (q (w 0x14a19ec46508da 0x1b9c1ae8493007a 0x11bc06c8caf067a 0x2cc40b78189093e) (w 0x133c1a24053863e 0x117e0bb86e2867b 0x124c63c80271685 0xcf4039845f006a)) (q (w 0x127c5988053195e 0x5bc18f818908de 0x604007405381b2 0xcf63968052801f) (w 0x2004013849116c9 0x2b8c054815100d2 0xf402980d902de 0x6443738191195a))) (q (q (w 0x14c26f84e106ba 0x345c0294027867a 0x2d4c6b8809488bf 0x2a40a88069010a) (w 0x1b9c01e845f0156 0x3640b78191195a 0x137c270802706ba 0x2652013c33d00a6)) (q (w 0x14c0138cf50636 0x14e4188b02804f 0x21545e98a2f0869 0x2162f8890b08fa) (w 0x11f406d84110c85 0x21141c985d2812b 0x1dcc211841910a2 0xb442580c3032e)))) (q (q (q (w 0x175425d80950c86 0x211c3a6885710aa 0x347a054c0db08fa 0x77c108837f029a) (w 0x1d9454b874f0bd2 0x21044868793135a 0x12fc35888550152 0x17542f386430e9a)) (q (w 0x1fdc424847d108e 0x51442580db1086 0xdfc37740a9805a 0x9e44d6859f0e9e) (w 0xb40a288431092 0x190c1e985f11216 0x215406d847d0baa 0x1164227867c8187))) (q (q (w 0xe3c4f680850dde 0x10642108851108a 0x30c0cb87730846 0x210c424890d00e2) (w 0x125401681451096 0x190c1e980950152 0x21606d847d0baa 0x994016819300e1)) (q (w 0x9940424071810a 0x31c43498336812b 0x21544ad881d10ae 0x108c210884510a2) (w 0x179c32186b10832 0x1fdc424847d0baa 0xd5442580db1086 0x21040c98773010a))))) (q (q (q (q (w 0x440168095032a 0x4bc09987f88023 0x64c13e8d6b012b 0x175425d84190ee6) (w 0x11f406d86430822 0x16c4429884e8153 0x211416384a50ad6 0x1f4024804b0ee6)) (q (w 0x1bac4be812900ee 0x36c27780750bf2 0xebc23a84068187 0x208c01680a9108a) (w 0x190c208808504ca 0x1862016c47d01b6 0x190c20880710816 0x20fc3eb84ef00ea))) (q (q (w 0x11f401688470022 0x18f431440a981b6 0x2a43b983991b2e 0x30c25e801700e2) (w 0xb442384ef0cca 0x4441f85d50c86 0x1fdc424847d0fae 0x4604280db1086)) (q (w 0x95a016cb8d14c5 0x36c49f407184de 0x2a625d875e810b 0x422061c9cd0be1) (w 0xa7419a4037806e 0x53647489a481b3 0xa4c14e834110f1 0x64e09487e482a3)))) (q (q (q (w 0xb64328811b0fc9 0x147c303831b0f86 0x218c02b884b0a3a 0x7b40c980dc84cb) (w 0x70c5ad85590732 0x181c16c81bd0a32 0x262425d851d0a3e 0x2e6206ec8ab10c6)) (q (w 0x5c05c83a7012e 0x240c2508a71129e 0x33d458186ad0d42 0xb64445880907da) (w 0x17b44a081bd1646 0x37445f85f90dd6 0x137425d88631156 0x7040e182650642))) (q (q (w 0x262428e851f0c0e 0xe8453887e4812f 0x17e437580971136 0x218c45580dd117e) (w 0x99419084dd0976 0x147c30381c10386 0x11c204bc9890a3a 0x1f0c0c582d91902)) (q (w 0x147428f86070622 0x6f404b8a591646 0x23e204bc1c10386 0x98c0b940dd8ac2) (w 0x11fc62284f31292 0x24d4485898f09f2 0x202446785f10bf2 0x6f404b88211116)))))) (q (q (q (q (q (w 0x107c46581c30382 0x15c208851b1186 0x70c0e081bd0d96 0x54425b41739096) (w 0x23c44318521060a 0xe640f6889b0e4a 0x22fc5ad85590772 0x1b840ca8ad50a12)) (q (w 0x121424483530f3e 0x242c4e686d70f86 0x190c25d84c50992 0x2fdc2f885fb1b26) (w 0x14742878519119e 0x22ac42588cb1116 0x1b2c04b88210352 0x70c0de81c102e6))) (q (q (w 0x14dc25b415180ae 0x212c640818b83d6 0x132448584850d8a 0x2fdc2f88643098a) (w 0x202428786cb119e 0x232c04b88211116 0x70c0de81511646 0xa5a0a8c1730382)) (q (w 0x1c940628435041e 0x131426484fb1156 0x2b6c2c288630976 0xd0c16c830509e6) (w 0x5bc410888b1012 0x33d42fc898f0d96 0x232c42585f11216 0x70c04b8057119e)))) (q (q (q (w 0x1f940a881bd0382 0x1a8204bc15108de 0x18c0ab40c5815e 0x3c357405980b2) (w 0x1f640be8794801f 0x155430b87f080c7 0x5bc02c831e82a3 0x3e408286be80b3)) (q (w 0x40c35f41058006 0x2b62081c00301f2 0x1ac2674173812e 0x3e40ca81030226) (w 0x1ae04b81050006 0x3e403581011459 0x90407c406b8006 0xe03581730006))) (q (q (w 0xc02d806119a5 0x25c10e8b048007 0x1ae04b835c80b7 0x243207cc0971271) (w 0x25c27b4101812e 0x41604b898c8207 0x27820b9c0970e51 0x25c5064193812e)) (q (w 0x3604b800c837b 0x1a005c0970015 0x25c1c94007812e 0x70e04b88f68383) (w 0xe6a132c09715e1 0x25c5094279812e 0xa5e04b8a2084fb 0x2c1219ec09709e9))))) (q (q (q (q (w 0x25c5e34341812e 0xe3e04b8bea86bb 0x2c621c9c09713fd 0x25c66f439b812e) (w 0x7e604b81f88833 0x1b9a210c0971a9d 0x25c69c444f812e 0x117e04b8a6288b3)) (q (w 0xe52232c0971695 0x25c49e4395812e 0x26604b809888db 0x2e82219c0970865) (w 0x25c17d446f812e 0x11d604b861a85f7 0x28ea249c0970f75 0x25c10f449f812e))) (q (q (w 0xc7604b831c843f 0x11a2250c0971bb5 0x25c0164469812e 0xd145b08340805b) (w 0x26cc104409793ea 0xc1c0f344cf8456 0x238c4df41e78686 0x3f42f580fe89a3)) (q (w 0x20d402944df87a6 0x13860ca8053843a 0x16a27aca8f012d 0x16a27bc8351062) (w 0x87a285c241106a 0xf22287c0d905b2 0x14b416c8279187e 0x15dc2d1821f1a1a)))) (q (q (q (w 0xd341a78a0e8793 0x41e08388f0869b 0x15c061c0c30699 0x8040a385a6869b) (w 0x216a1a6c34d10b6 0x41c44340c38186 0x1a741a583490052 0x15c1a680c30822)) (q (w 0x27542a640299052 0x17ec38487190a4a 0xd3c1a583490be2 0xa64468029111e) (w 0x2252061c7090be1 0xd242f8870914da 0x22340148891069e 0x41e16f8cce8053))) (q (q (w 0x5a2014c0291085 0x3aa1a4c07d024e 0x306a074c02901d2 0x278c42940eb8612) (w 0x113c2d2434b8a8e 0xd7c21c847a869b 0x25321a7c5250b72 0x104c281425d84ba)) (q (w 0x103c23b81728a33 0x209c09d41738772 0x110413e413b896a 0x2f6c12c447780d6) (w 0x14762218b208a37 0x7ea28fcc050f19 0x16f46e641fb8372 0x21d4442887d0a43)))))))) (q (q (q (q (q (q (q (w 0x60c3f445399106 0x16f430b81bf02e2 0xcbc17783b08a8b 0x151411c84e71292) (w 0x14e430b88af101e 0x22222a2c0290b7a 0xbbc3aa84850a76 0x158414e8a1905e6)) (q (w 0x130464588470b3a 0x16f42a284c50992 0x33b419c45458a72 0x3122b5c2390532) (w 0x1caa062c029065e 0x15ac0d980c51a82 0xbbc2f685c30d6e 0x237c0a6861705e6))) (q (q (w 0x232440d8c4f10aa 0x53601485390a8a 0x23b442b8cff1525 0x31425f86c285df) (w 0xb6c242847f0366 0x207c67f8335094e 0x17b435b829d119a 0xcbe01482330472)) (q (w 0x8e417e84c30189 0x311446c45458466 0x129c23f854504d2 0xa74466881f066a) (w 0x17b435b85f11216 0x14e447688b7065e 0x53442b82ef19fe 0x6143b7414d8a72)))) (q (q (q (w 0x3c441d828c830b 0x15341078ae90cf6 0x14242d7849d10a6 0x1c2434a85f90122) (w 0xa409181270be2 0x14941bc843485df 0x30f4368432f8a6a 0x175431f84150692)) (q (w 0x14d6014817f0c86 0x13e436883790be5 0x7b430944f98052 0x25bc28481748ad7) (w 0x24ec0b3417580ae 0x5dc3f5456d851a 0x2db469545838f92 0x2a5414f88e48b87))) (q (q (w 0x12431486310392 0x160c30f8d2b01e2 0x18fc34a82e705c6 0x5fc2f886a30fa6) (w 0x230440980ad0496 0x4dc43487eb022a 0x2144469812f0f92 0x243a056c0570052)) (q (w 0x330a171c8e51202 0x40424545d39ba2 0x3b43f5448b88fa 0x11ec1b98b6f0f4a) (w 0x12ec6e8828d0916 0x1419483dd0966 0x122e42880ad1142 0x1a54245833f10fd))))) (q (q (q (q (w 0x9b42f385f10dee 0x30411f807104ae 0x3340028009149a 0x1c43038aa484db) (w 0x12e41cc854d0abe 0x17e428487190eba 0x15c11f88d30bf6 0x2b41368d6911b6)) (q (w 0x5d44694071819a 0x1c420bac8db0732 0x18fc49785411b12 0x14240bf85fb0ea6) (w 0x160c03a81c711a6 0xc1411582270f92 0x7540ba82d90592 0x253458a87eb190a))) (q (q (w 0x204c2c38bf311ce 0x214434884bb07ba 0x236c03882550972 0x15c06680ad1ad2) (w 0x53c0cf426d8052 0x22c09e87a5072a 0x2be41158b2b00ea 0x32143f5887f10a2)) (q (w 0xb8c1b581bc829f 0x15c35987c904ca 0x1a4425d80ad07ba 0x23944738bcf053a) (w 0x8fc0a782c90c0e 0x95442886910182 0x33641ee8d690b0e 0x140048a4d015a)))) (q (q (q (w 0x334038826d10fe 0x3064a680710506 0x336414e85e703ed 0x239400489db10a2) (w 0x1945f9414f815a 0x53c43f825d040e 0x3044ed84b90d3a 0x1c405680cd0012)) (q (w 0x67e4be85f8829f 0xa4400c81830b35 0x18c461985f10d2a 0x23044098299052a) (w 0xa4434887f0fd6 0x236c0f7824b1286 0xb0c16088691ad2 0x15c12580e7033e))) (q (q (w 0x339c473887f05c2 0x67e43480ad088e 0x506076817b0281 0x1c6038827304ad) (w 0x3543d2829b0281 0x15c43f819f019e 0x239c03887eb10d2 0x506056844719ce)) (q (w 0x3b4434894300ad 0x1c406780d50f4a 0x5ee3f580ad088e 0x5ec0cfc2a111c9) (w 0x2b406780d50f4a 0x1e92038c071088e 0x20c417d40cf833e 0xa4c0678195145a)))))) (q (q (q (q (q (w 0x1c407389430282 0x170a038c86900ae 0x5fc309863f03da 0x2b3c3e488690496) (w 0x15c3f580710b06 0x172a038c851129a 0x3ac43f85d7029e 0x160c66c8ce709ae)) (q (w 0x1c42238691015a 0x3042ec8174819f 0x111c25c86911ad2 0x2392075c071015a) (w 0x1a4416c84bb0ea6 0x24ac4738057088e 0x1c405680eb05a6 0x21fc067847081d7))) (q (q (w 0xb4c16c8dd101d6 0x33e0758071015a 0x33c06082550951 0x1c622380710d22) (w 0x3062d0846b0c21 0x244a6845713b5 0x2b622380ad00e2 0x2b605680c1029d)) (q (w 0xb02060c50911b5 0xa4c56e40cf85b2 0x368c125856c81d7 0x2b345de414190d2) (w 0x1dc212414f8742 0x1ae461e86db0692 0x5d601484bd0da2 0x20bdc0290c5d)))) (q (q (q (w 0xa431940018052 0x7de0148634833f 0x1bba12bc02914e5 0xa435c426d8052) (w 0xa0e014835284e7 0x264214dc0290d85 0xa436242e38052 0xd4e014866c85f7)) (q (w 0x18b21b5c0290c51 0xa432e43dd8052 0x11ae014870e88af 0x2ba2245c0290dbd) (w 0xa440a44a98052 0x45e01481168a83 0x30522c1c0291821 0xa402245c38052))) (q (q (w 0xfd601483f4808b 0x30ca2ebc0291879 0xa42b945d98052 0x17a60148c688ae7) (w 0x17f2095c0290255 0xa432c45eb8052 0x181e0148c5c8bfb 0x1892240c0290901)) (q (w 0xa45b946118052 0x116e014845a8c37 0x922312c029102d 0xa46c442498052) (w 0x18b60148c488c53 0x141a246c0290919 0xa45cc45078052 0xa9601482a48c5f))))) (q (q (q (q (w 0x84a057c029015d 0xa445d42138052 0x179601485e48c67 0x1e21d8c0290761) (w 0xa42fb40798052 0x18d601486928bef 0x1b4231cc02918e1 0xa440646598052)) (q (w 0xa601484de8cbb 0x150226fcb171299 0x336443f466b85e6 0x19c604686dc8cdb) (w 0xa349c90908e1 0x90402d40038012 0x141e0bb850680b7 0x74a359c11b02c5))) (q (q (w 0x194442041b98372 0x18411541d390b2 0x2341dd89dd011a 0x1eb46c987f080c3) (w 0x186030894c811b 0x6bc0308c2b1991 0x34120d7c82700c2 0x1e243d588851bae)) (q (w 0x6040be81831736 0xdac17143bb8fe2 0xa342cf824d0d6b 0x21e043894c8b3f) (w 0x153435cc20f0951 0x2e7a35fc3a1177a 0x8044a640c38186 0x1b0e0ff894c8403)))) (q (q (q (w 0x18c2362c7f51299 0x1ab43d382f3054e 0x1b3e2f386b10e16 0x9aa1d2c3a5120d) (w 0xa8c2e480d1048a 0xf741a9866705b6 0x1faa068c1cd0cea 0x21a416d86310bae)) (q (w 0x187a0e6c8131182 0x782122c6a3050a 0x142416e892f139a 0x1ab42fd85f10f4e) (w 0x230446d8a931582 0x316c124426b9026 0x13bc358869903e2 0x9ac2f385ed0fa6))) (q (q (w 0x236c40988c111a6 0x9ac16e847084d7 0x368c0a080f11162 0x12fc22d414190d2) (w 0x100c1fe83810026 0x195437e80ff01fa 0xa342b680470d2e 0x9ae076817d0746)) (q (w 0xff400981270051 0x3fc0b389630806 0x5f432a863f0dfa 0x16bc2f1401381da) (w 0xa0c1298127097e 0x1934327868706d6 0x54059845d01a6 0x5f407f80fd070a))))))) (q (q (q (q (w 0x167c2fe401584c2 0x49c00c84bf06fe 0x59c4b1840307fa 0x194c32b88fb0e02) (w 0x109c1478261002a 0x4c3a486970c76 0x12240be80ed04d6 0x561b586308027)) (q (w 0xa652e83b9035d 0x2162059c6811299 0x60c44240d39a02 0x6e411640fd8fe2) (w 0x157c47c40ff8412 0x82610183be8373 0x362129cd5310a1 0x329a130c03112ce))) (q (q (w 0x175c32c426b8636 0x18fc37e83491492 0xa0e260881f119a 0x12c21d84850d69) (w 0x52420185030796 0x1bb437e816914e2 0xa2a142c4c30c7e 0xcfc1138293038e)) (q (w 0xc416382d903da 0xa2e12586970d4a 0x30d4356865b0425 0x47441e85d50d42) (w 0xbec1d381f68427 0x1cd42518017087a 0x47441c861f0f2e 0x5a208ec17f0dda)))) (w 0x18fc01982870d26 0x8943e9437f82fe 0x44b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,106113409409163),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413281),(8,14563565622),(9,20106601902529836385319151595296096281),(10,247603725516224686323537100806),(15,102816082419832),(19,139104395960353),(20,1058466873409667279),(22,1049437680969285774),(24,11585073225236054728730),(25,319503),(27,55616823422429918951276679),(28,65289410679054060817121415),(31,72845750544066088493457553),(34,37782621477511771707400221),(41,869282699550072862),(43,114),(44,8117481728719608438817),(45,869293695874343065),(46,101716571005067),(48,14698537099),(49,102264782405665),(50,130305953980587),(51,61057211016662830317445259),(53,14228750536),(56,1080984320984899696),(60,963203790936997240536834424849),(65,9334899244551123501081),(66,131955220480054),(67,9731956871),(68,1585329197416046624),(70,1134992873373302814),(72,3416427),(74,986374640459890742),(75,8633945523490479505568),(76,9335137998014544224463),(77,842269347316768798),(84,12987503236669072605216),(86,1080984319642722416),(87,279804675123404139547209375778),(88,8670834489342546149407),(89,15975398314778928021559),(95,134700644655253),(96,8855491060922825105507),(97,517972787999858726),(98,2292159901028889030869387816869922),(100,72846414577305448010981467),(103,1414234190802993194),(104,312047499297970129331924029042210458677167662586478598),(105,105565598990369),(107,623994323982949520452337795132),(108,11806461178467179749408),(109,442401),(110,4612203994514123972650),(113,105565801357480),(116,15089589791725851959306),(117,106113409359929),(121,14462490561363849658374),(124,119311240405195),(126,138551351017505),(127,70729023424475179238113414),(128,14564294809),(129,1135036313412165786),(130,139103053766856),(131,11584848044704326213661),(139,15089589791726120427526),(142,156547669236544085281509733718415139659805),(143,1558295503815794717),(149,222846737750257574251306500102),(157,8117553791813754781834),(158,2398324455051618361358),(159,544759510679549847462585991314),(160,326709956585003475765550050731639445913631),(161,5111711971772808855189187672096916),(163,15637799082),(164,1558295504352665629),(165,76472048338016765945921697),(166,9298212975322071982193),(167,7383693401798483610300884095459404),(168,9298140861647639371806),(169,121508719665298),(174,203417369329699),(177,32989308600346),(179,1288047087694594070),(180,1288047087694594062),(181,1288047087694561294),(182,13577884607719284408368),(184,11806970155047147929632),(185,1139539913039536270),(186,214020839384263952527466664823296563112776036237107215),(188,932347938948333688),(189,1787947744971800582),(191,428),(194,11806208973589243469849),(195,76171219020321290013999249),(196,10470162465),(197,4561014198551003416827678312114330227200770080),(198,48383813427217),(199,10200817688),(200,12886081569),(201,8080606234080313499791),(207,1823976541990764550),(212,68725584298016),(213,94018043199622),(214,7637758287067730985106),(215,8670960626971927199878),(217,14905419600110310195234),(218,9298240006262598221958),(219,544759813944144032382082695302),(220,1067416340786896938),(222,945868085222645907),(223,321),(224,1139543212648243404),(225,14832836817),(226,194620672491619),(230,39880612679051971493057484462653366282),(231,1324114368224616454),(232,96218609991815),(233,7084387457061372788762),(237,702630269064978460),(240,276899572657911084732245871725231149004965029429477410),(242,62129386946608),(243,8892384591956231446688),(244,277331515939561726011110653986),(245,8295815049477050233384640035700768),(249,1342104577746755594),(250,1819512526527094794),(251,1841990940500246534),(252,810744151469572235),(253,15772016813),(254,846779545893945483),(256,15772115115),(258,9335137998015013798062),(259,1139516821147566234),(260,1062978719373975691),(265,2028468768837856295562374021373981),(270,106114483200153),(271,139104396075196),(273,1058466322848276615),(274,52896629445118894396358671),(276,11409866894),(279,911200040096166714914433204272),(286,277328793864097631546246447120),(288,106114214764697),(290,18136064266755552825303066),(292,1115125743146102711470055765401584230054576134),(296,11289668611578937106450),(297,1080966172868739123),(299,500916249596007452945182747866694723174472),(300,12081062034),(302,1135039063265132731),(304,299616248522722925113529073690),(306,121510733349021),(307,842269348995481720),(309,139101174210713),(310,307039356319764441765379637276),(313,1787984033285242952),(315,7969808679346279465096),(316,139103053611165),(318,1139531116342493384),(320,1139540462325432500),(321,71284962740795834295444790993175699479),(322,39187862002565851576460728263712332121499156758534),(325,129362183930170934248792090),(331,1139531116342476954),(333,1824012830304206920),(338,299611715936415142285970522137),(341,94909974291527954891882522),(342,2028399433919380983149711151349784),(346,12416557208),(369,1747451636638908488),(375,1304750141783338864900972575304476807391338523),(380,563016481592795165),(381,1837523629186318408),(382,2515266397298923014271456770277404),(384,131957099675753),(389,1139540460647653546),(391,139100771688618),(396,108207716157422347206836288),(398,626446022704158281875865084041),(399,12886179873),(401,58035412769258448464633883),(402,1058448728514576504),(406,981886983817388059),(407,113652235457531251960594505),(408,56826413324833400894414988),(409,7600923335263932358715),(410,1441187618913452064),(411,1441187618913386528),(412,1441187618644951072),(413,1085481873298546830),(414,132505379938511),(416,98967791960232),(419,1139531114798792861),(420,10551947481160811274251),(421,7084067697090454093866),(422,132506990575761),(423,7505377983706775189520537713655858),(425,1769969634775760968),(429,139102919499930),(430,869298644482121896),(435,1468216364308684806),(436,108207716130400749442613306),(437,1751918947952836614),(438,1085481323139809415),(443,52174531574135881825911143057186021425),(447,463043374290029522814918451223),(452,1532077),(453,132506990485703),(455,8043622688235273388188),(456,139104396083388),(457,98967590625448),(458,66800678634040638034854036),(459,10201276446),(461,986399382491603098),(462,102815746965650),(466,13355924648407215857675),(468,12175256455500821782538),(469,12175328513094859710474),(470,12175328519691929477130),(472,20771641892937597656480042175093293088),(473,14831714336),(477,16912449569),(478,139104395952333),(480,119860794843279),(482,8634058125027780444298),(483,1053962173398212751),(484,626470506329711046816535339040),(488,70729023199267158376325175),(491,921139219441970303187357696050),(493,93702598165047054264844328),(494,1769933346462318598),(500,16175046873),(503,19647221536770239666315286),(506,67797402372312751034125638329254379530),(507,12322785372643846045710),(508,1504246261309063182),(509,1504246261309030414),(512,477879613958434222971333853206),(516,981886976972292110),(524,9335038906177552965786),(528,1058444880223993998),(536,8892253969423082332296),(537,869296444452053127),(538,1693419988130267224),(539,9335133493863080427692),(543,1522266157712302098),(546,86446239720617418101612566),(551,132505379938449),(555,309521583996843522005055995938),(556,547217860042301974545221910664),(559,810744151738220686),(560,995414278193504406),(562,1058452027854938272),(563,9298244509316429734088),(564,4482917660280064795871778228568211),(565,14942272545964605792262),(566,116562259992721),(567,1058466322848104590),(568,35738154893344),(570,8670987648569691291822),(571,1139531115939840200),(576,1837523629521862681),(577,11409670183),(579,1585317101915709472),(581,15089702383366206349318),(582,36271464338120168576712728),(585,9335151512113035043005),(591,1139543212648259801),(592,7526992244335807979656),(593,1558296054712582170),(594,1558295504352788506),(595,4464621020978478514208),(596,2140020494574620327942),(598,1288122954064060442),(603,1693419988130267192),(615,70729281728434007304159370),(616,1135039612953501868),(618,16174096465),(623,102815814008966),(624,106113409425438),(625,138553297944777),(626,1139540462124204220),(627,68727262109756),(628,1504245711217238030),(629,1288061931101593622),(630,57491443542417847953778846112267059206),(631,409860003831472142),(632,10551893412126692425745),(633,14020088512500852293692),(634,8633945523490479407261),(635,869290946088640665),(636,117269752556261899925921871),(638,981886976972283931),(639,1630431714076123171),(640,1657386792527921232),(641,193520221159456),(642,1711436585663037532),(643,3689758674745876013085),(645,106114617417881),(646,851283140152090678),(647,792358098593123057195991621664),(652,1585317651671523360),(653,139102986330258),(654,7859114700806605160595),(655,1585350637892403230),(656,4612231017211802509403),(660,7505387883296789250697935456788507),(664,1657386792527921200),(666,2028466292051599846406918072688663),(668,76170960693838413678125120),(670,1135026962529230864),(671,199018853261347),(672,299613227610234533879222730786),(674,168798831366692230656696116553901769367586),(682,138553095594014),(685,1062978718434410635),(693,94012204007450),(696,277331515939561726010775109666),(697,37480722275694266527842348),(698,13429788193594314162220),(700,1085496717980852429),(701,1085496717980590253),(703,13208413748962376736809),(704,1135026963065602078),(705,1824026575273435208),(706,1711436585663037500),(707,1080994218401956027),(708,1080994218401956012),(709,15637749902),(710,9298240006267967209642),(716,1657386792259289136),(717,17594266599438),(718,4612231017211802509372),(720,120960977428627),(725,139104396075216),(737,1837537374155546696),(738,70730204092622452745166912),(739,7261360160768999016160686343028808),(741,986394433817034909),(742,931043344219167655751412285492),(743,1134992874849968189),(745,1135039060378517592),(746,6174736416),(747,14351814606019314769930),(748,14351832620417824284678),(749,30790016974870),(754,34714767393886764328940354632340517085829843591202),(755,413),(756,1837523629790265373),(757,63140865388219903370051416335550390344),(758,432),(760,420),(761,481935193277063238),(763,164713947582120949846141235124074658938912),(764,416),(765,424),(767,481935743771099215),(768,139104060407869),(771,1825612476385536330874805383479311),(776,2535600816101810032318700593831970),(777,32438948806682),(778,563016481593196636),(779,563013732679901276),(780,927820691699654671),(781,2515296122368783587787465577086982),(782,1139531115805499549),(783,17594266632214),(784,544997684231733304),(785,62128313196576),(786,145657469609199642671983077534381105168402),(787,37783396389389903293841439),(788,1012721392360838498943123038222),(789,916142128071627735384957280306),(790,2028436574538595664740951072702495),(791,23575307942155871548686342),(792,14315123789751604543522),(793,123323420671525002253295648),(794,2535600812172100020686518409756689),(795,15089887040847405711394),(796,309515236398254127075517857826),(797,1693419988129865753),(798,409868250168680467),(799,3514655),(800,3547451),(801,5906235424),(802,14020088505352482938909),(805,132505044336841),(808,517946946456313882),(812,1747451637243011144),(814,2028461336663004930983957629059078),(815,864774695365640216),(816,896306371617738378730550288463),(817,517972787932479526),(818,409860003831472150),(820,563012083009732650),(821,20771641865699893555423531057457561634),(822,131954281152545),(823,12064621012759039246370),(824,72543186917134474973069424),(825,10884029392041627942946),(828,3350823),(829,30225285546889652440727562),(830,63779392733266),(831,114852565094406983399596124),(832,130872676851656352961331255),(833,3350827),(834,37783211921946417352228890),(835,3186995),(838,3350835),(839,3219787),(840,990912328639144083),(842,3449143),(844,3547447),(845,1135039055613591608),(846,227),(847,76469022621574281231269920),(848,6174670880),(849,32989308665882),(851,1139531664017686696),(853,2515266397298923009767857142906908),(854,35738154827808),(855,80273610948638),(857,270248416054075421),(859,3547457),(860,4021651440487777779718),(861,50033148035101),(862,3285329),(863,7342497225312352008643820904333318),(864,3318099),(865,12550758539),(866,11342585991),(867,3318109),(869,98967590600806),(871,960679253881880512021227913248),(875,3481935),(876,3514703),(878,1080944184179867760),(884,3383643),(886,3514715),(888,80273610948728),(890,1053941280395296874),(892,37783396492987540009615392),(893,1711436585663037469),(894,3514721),(895,16443400371),(899,129207784136843),(900,3449191),(901,11806479223652350337056),(902,307042983687456028022492430370),(905,1058466322848465038),(906,113812742193227),(907,517972787932512298),(908,3481963),(909,35738154696734),(914,66499000275189672045895722),(919,1085497266394464400),(920,563012081130143773),(921,76473413581729104179716268),(922,50032946708506),(923,11806208971389213605905),(928,9334921798841869369497),(930,1139543212648317098),(931,139102986379445),(933,13892722831),(934,68725584363552),(935,66527433523256),(937,563016481593065532),(939,131955220938833),(941,4612231016111619637327),(942,3416435),(943,12987435652987310800928),(944,13873032509602518220856),(945,106394770266998495654314016),(946,1441235448004739104),(947,48383880593438),(952,13429788193594314203180),(956,96720965439677298989531168),(958,58337017233056073467043871),(961,9335119933581074186256),(962,105562780409872),(968,102816485294234),(972,1080977170467880992),(979,35737886392352),(985,35738087718941),(997,11806208973589243486237),(1001,517946396431958042),(1002,98967590600758),(1006,1630361895557537869),(1014,11585073224685896048666),(1017,986391685037899933),(1022,837749804301860922),(1024,864771402066083873),(1027,981883686357368922),(1036,36574175408367542557081632),(1038,11806461178465904492561),(1045,1053944579131539622),(1046,71032730812578761746538634),(1048,106114214789273),(1050,106115020071065),(1052,409845160357371918),(1053,1612345298024603689),(1065,58830449360938),(1077,8043298389475321307178),(1080,13893066891),(1088,9298086840444423700512),(1097,63779392602162),(1105,14020088509751536082989),(1122,1135026958233763870),(1123,50582836731921),(1130,67959316865511071794822338479277752352),(1134,896334482500707629042877595690),(1140,381),(1141,13872514559911175979064),(1143,1085497266461565127),(1144,1504246261309063238),(1145,1504264403250921542),(1146,196819561537571),(1148,517973337956999210),(1150,10201383001),(1151,5973131289),(1152,131951596798041),(1154,10552519497143265271830),(1159,4464634533977927385120),(1160,131951597060126),(1162,1058466322848489614),(1163,981886980193509403),(1164,8634004031248475471914),(1165,13909362977973501091862),(1166,14020088509751603241019),(1167,8633913959253377761318),(1168,108203325485551235583762470),(1170,3383611),(1171,131951059845201),(1172,131951059673118),(1174,8633940981403917746235),(1175,3481959),(1176,8855364999164310536224),(1177,113811198886033),(1178,544999334170386520),(1179,869298643206905910),(1184,3547423),(1186,986402131606364295),(1190,174),(1192,9298086821201158496334),(1194,124523824041323385426673696),(1195,11437526296992653131814),(1198,14020088512500382261301),(1205,1139543212648317130),(1206,851266649557827642),(1207,103366643761299),(1208,1139513522008596634),(1209,455612715245090992391564951686),(1210,851266649557827614),(1211,139104060407989),(1213,869296444452053046),(1214,3416379),(1217,139101174341792),(1218,1139531116141191322),(1225,1585329197147226129),(1230,114363102470286),(1234,14020088508102268911676),(1237,13208413754460270542886),(1238,12886147129),(1239,1053905541636317214),(1240,1053944575104409658),(1243,10551947455322220896270),(1244,16174940269),(1247,1135039612953395368),(1248,102265051201563),(1251,16175014089),(1252,16443400372),(1253,96218408665131),(1254,3449203),(1255,8634058125027579117706),(1256,770203506942501000),(1257,106115422855328),(1258,16174129257),(1260,96218677100583),(1261,8634062630277010899082),(1262,986402131404865678),(1265,1053947873639292992),(1266,113813010628743),(1267,65289669010057027776749704),(1270,128650578780214),(1271,9335151511563212128460),(1274,12953493664),(1275,129205167054990),(1276,1085495067438309519),(1277,138546317778974),(1278,1053947873034969143),(1280,9298028310144627318940),(1281,123616834470152191827386402),(1283,1139544862318485724),(1284,1058466322915647686),(1285,12885368862),(1288,111830102944390724457275474),(1290,120410080764051),(1292,563016481593032760),(1294,113811198910599),(1295,10551803340134145040406),(1297,8634067138824709456076),(1298,1630433368712503394),(1300,7505387856700126030729720984199195),(1301,13356005721448725102666),(1305,9335137998015013806255),(1307,1139516821147631786),(1308,1558314196654440474),(1310,1139539913509396685),(1311,1657386792527913033),(1312,16443138194),(1314,1657386792527921231),(1315,623992811276126011666770133146),(1316,1585333594590093344),(1317,68725382578205),(1318,98416425255046),(1319,13429788193594314154028),(1321,123617277192009961460531234),(1323,1139516820946133145),(1325,102816082509963),(1326,1058466322915647623),(1331,65288783381671362860073107),(1333,1058470171944542378),(1334,13208413754460270772294),(1335,129758144053323),(1336,12765561280205473407007),(1338,13651113095330943262802),(1339,16174129233),(1341,30226244894692669781499910),(1342,73752592536779443454320793),(1343,8707921672962785788108),(1344,1630361895557636173),(1345,16175169709),(1346,12952510521),(1347,869297544366366874),(1348,106115489833105),(1350,29922832695026112912244742),(1351,106114483224733),(1353,544971292731113504),(1354,11437499272096421175334),(1359,12953321533),(1362,13651725653608265285682),(1363,13651113095330943262770),(1364,129207784546474),(1366,9298240006267967611082),(1367,9298140903427403153440),(1369,76473450479738995181469900),(1373,111230473644551600941629470),(1375,106114214731921),(1376,562985691509030944),(1377,1139543212648267957),(1378,16443408573),(1381,139104060408020),(1383,1080966175620202523),(1386,111838108835827811588194388),(1387,1085496717980950733),(1389,1711436585662898236),(1390,106115221397649),(1391,1657393389933232205),(1392,1585335794216992797),(1394,1504264403250921486),(1397,1139543211708735677),(1398,262473514573395310948597170186),(1402,11806479192865622130720),(1403,1139540462862344349),(1404,103366643843242),(1405,86446239720617418101612558),(1406,139101174235293),(1407,1630433370859986986),(1408,9335137998015014060238),(1409,98967590600734),(1411,837768498281513018),(1416,76473413397078220452782240),(1417,921139219441970303187357958226),(1421,9335115471769533120691),(1422,103366643802282),(1423,139104060145844),(1426,1135039612953886892),(1427,986399381686542483),(1428,12953493683),(1430,65289410570967669760229511),(1432,16980517037),(1433,138553096110173),(1434,85772108242972),(1435,86447494243346117275418638),(1436,981886983817895994),(1437,139104396075240),(1439,846779546699251858),(1441,51989713904173907562283144),(1442,9335151511563211866284),(1443,1139513522210095274),(1444,1058470170803527855),(1447,9335133493863080468652),(1450,788223404620783751),(1451,990912328102027403),(1452,1058466873409249419),(1456,1053944579802652841),(1457,13577348635934797389872),(1458,65289410557456870878118033),(1459,1139531114798727325),(1460,139101174456504),(1464,12953550881),(1466,12765628834750780792858),(1469,9298239962829606625341),(1470,139104060145757),(1471,1058466322915647630),(1472,12953518113),(1477,869298643206905886),(1478,128104850071694),(1479,1135022565288525917),(1480,131955220422710),(1481,9335137989217175961781),(1482,13356040359),(1483,129204361732238),(1485,138548935098401),(1486,102265051635847),(1487,13208386729564038815782),(1490,1080949682140225564),(1492,130305752514731),(1494,11745214503),(1495,11744370703),(1498,247604330274300416515931127814),(1501,98967590600824),(1503,527418073891008798754985894024),(1504,129205234262191),(1505,981870491076845706),(1508,8892393622247847878799),(1509,1062978719843836079),(1511,1135039055613829232),(1512,30225396254380090508771338),(1513,68727329415222),(1514,936862535235526801),(1516,990912328102273181),(1517,139102986346675),(1519,120410617364555),(1520,986391134476779675),(1521,106115557187614),(1522,11437499272096421175318),(1523,1139513522210095258),(1527,66526359715872),(1531,66526628151328),(1535,85768014356507),(1536,1053947873706115122),(1542,1819518574713471015),(1543,94018513068170),(1545,9298244509318241542319),(1547,1058470171944280203),(1551,123617129618052973334986786),(1552,8670956117324985655441),(1553,252569993078367505851036745734),(1555,12987070839973459787793),(1559,36573695793020527335497734),(1560,113811198886023),(1562,35738154893343),(1564,11745214507),(1565,11745411087),(1568,1657454962584387663),(1569,9335137971074227364009),(1570,13872496542763753201720),(1574,85766269509660),(1575,138553095815261),(1576,106115490029721),(1577,76169411027718040785748122),(1579,986394433816969373),(1580,6789090952341407989849),(1581,6491138615640113003696900110884896),(1583,9298023770806375309376),(1584,96218677125259),(1585,79169199742992),(1586,132505111437481),(1587,981868287690530839),(1590,1360014),(1591,66196547657538609962229900),(1598,896344759624742151614636867626),(1599,113262583201849),(1601,810742502202245148),(1603,594245071879327059109264850984),(1607,981890282352779328),(1608,12765628834200219279389),(1610,856725236208822013031818412063),(1611,837755296490463263),(1612,139104395731117),(1616,106115489800337),(1617,9298140900131283918875),(1619,106115489833113),(1620,106115422724249),(1621,1080977173152145472),(1622,12886147105),(1623,10470228001),(1626,138548666663001),(1627,138548935065693),(1628,106114483200145),(1629,11342577697),(1630,9298240005716868702286),(1635,1585329197147217937),(1637,9298212923639857995875),(1638,9298140877040802046033),(1640,119857236893723),(1641,1392782),(1642,13208765039629923311714),(1643,8892384600202501546150),(1645,579393721486876025016562384936),(1646,76171182131347190535807123),(1650,113262583201825),(1651,1139531116342124698),(1652,12885737505),(1653,1139532216457429020),(1654,12885884961),(1655,20106845313730116569565395107298164752),(1656,109412029908202684592807978),(1659,13651540937845836177511),(1661,128655746220065),(1662,119859653066785),(1667,1080983771161509969),(1669,7969714102104837218440),(1670,139104396075209),(1671,131955220422686),(1676,842269348123074694),(1678,10551893430268634284049),(1680,4868077920219114775741760677445672),(1682,27808651491857247890653213),(1683,11745444008),(1684,10551893412126692392977),(1685,10551803340134145040398),(1697,981897980947316763),(1700,1392806),(1702,1053908291220725859),(1704,1360011),(1706,1414190210337841178),(1707,1288114707726852110),(1710,7600846781771278311562),(1712,199018785882147),(1713,106115422724241),(1714,132506990534801),(1716,1058466323049865370),(1719,1585335794418778144),(1721,66496823744058005826723980),(1724,14161445043),(1725,1585329197415661585),(1728,113259563843727),(1729,104576326593708772664172570),(1730,7343088965789655503642497999257626),(1737,68724845707293),(1741,8855279414832968810608),(1742,3408064),(1743,105565598990393),(1745,8855419042361449373723),(1746,129205167079578),(1749,684626312023171088),(1754,916146359274931756155043266610),(1756,12953493537),(1757,12550774955),(1758,986392234793754779),(1760,62871226872326287545958535),(1761,13892706439),(1762,9335038905077034336289),(1764,139104395944141),(1768,131954281152569),(1769,1237127),(1770,1080977168320364576),(1772,96718677800160054364004384),(1774,7748434236364347834515),(1775,1080966170586767418)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2419808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c1fc83cd0d41 0x13b21c0c17f0db2 0x21621c2c16900fe 0xe121d1c8750252) (w 0x5d630f816902ea 0x6c1bc836b0cb1 0x48c24d88f107f2 0xf7407943858692)) (q (w 0xf2e2608614877f 0x175c29a847f05c5 0xf360bf863f0692 0x104c20a841702e9) (w 0x5d60bf86ed0c7e 0xb6c16e81d70479 0xff606c8a9312ae 0x9de07b803504ed))) (q (q (w 0x1fba201cc970fb1 0x2dc2213c7a902fa 0x5f41948a1912ea 0x15c06d82a1195e) (w 0x5f60be8427072e 0x1e1c6d584890e9d 0x111c0978d68884f 0x5f60be818e88b7)) (q (w 0x1f220c7c3dd0d91 0x5f20edc7cf03b6 0x253222ec16f1062 0x32840be405b80b6) (w 0x126c189805a8937 0x5dc581405b82fa 0xbdc3a943139906 0x13cc059875885ef)))) (q (q (q (w 0x2e6c20184cd00ae 0xc4c3f7898313a6 0x36c0b782930562 0x1eb45b882d902fa) (w 0xc4a059cb8100b6 0xa42189c05b08ba 0x58434c8227038e 0x92c35185ed129a)) (q (w 0x2cc16c80db0806 0xc4c02d82190606 0x185202dc05716e2 0x36e402d40b3899a) (w 0x10cc01b800680b7 0x32ec4b9403781ee 0xc007416182de 0x16c0c4817d01ea))) (q (q (w 0xac43be8b8a8007 0x5f2181c189062e 0x586001805b02c2 0x154007821d0019) (w 0xac4181815902be 0x6240be816f02c2 0xda02acdb900b6 0x5bc02a8037843a)) (q (w 0x36e402d818902fa 0x124407b8b2c80ab 0xc0e18183428627 0x136c1898003072a) (w 0x6240be816f04ca 0x11a2189c05500b6 0x55414084490442 0xe3418d846108f6))))) (q (q (q (q (w 0xd541ab849109c6 0x10415881608443 0x6240be816f0442 0xc4c02a8db900b6) (w 0xc0c08440418006 0x5f402d80030082 0x6246dc803702de 0xe02d817d02de)) (q (w 0x3e003800b001d 0x3a01bc3b50735 0x3545c082b1043a 0x36e40c4817d0006) (w 0x21c051400380b6 0xdbc4f3400f80de 0x1bc036806b000e 0x5bc01a80aa8083))) (q (q (w 0xc65680030322 0x16e0018cac80ab 0x44408580e10081 0x3dc0c8803504ee) (w 0xc0b7805500b6 0x3a020c003063e 0x40418f8191006a 0x32b4020800302de)) (q (w 0xc0c8400f8006 0x10401a8cac8083 0x1b1415940358006 0x5bc07b811104ee) (w 0xc0c88cad006a 0x12bc2ab814c806b 0x70c02b869d0c0a 0x19b408083e501f2)))) (q (q (q (w 0x32b401a848f089e 0x11cc001800f0322 0xd42478ac5006a 0x33a202ac003195a) (w 0x11f430583bb0eb6 0x113c33683e519da 0x644247846d19ca 0x3c08081c300aa)) (q (w 0x3e0018cad006a 0x33ec0ad82d90b39 0x5bc0348b590266 0x12c201ac191063e) (w 0x200202ac447025e 0xc7c007805516ae 0x274403340558006 0x3c400816f129a))) (q (q (w 0x644656803d063e 0x4cc02a82650006 0xc18f800f1002 0x9940808b6480cf) (w 0x136c03380f501aa 0x64418f8cad00aa 0x37141dd40558006 0xc18f8447025e)) (q (w 0x1ac01e80a080cf 0x17c1da80e10143 0x200426e806900b2 0x3c0b7806701fa) (w 0xc0c8831f195a 0x31bc050405980aa 0x5bc034805f076a 0xc0c8831f195a)))))) (q (q (q (q (q (w 0x99401e84a080bf 0x9bc0a1406789b6 0x111c6ee806702b2 0x5bc02f880101aa) (w 0x64418f8cad001e 0x200202fc5ef0006 0x16402f8133025e 0x3c001831f00aa)) (q (w 0x166236840a80ab 0x38a02fc37308f5 0x19e086810b0076 0x1122050c3d111d9) (w 0xd641f183e71ae6 0x342c065831c8147 0x28c065844881c7 0xe1c00783728147))) (q (q (w 0x2b2c14e869a81ef 0x70c676847d01b6 0xf942478191089e 0x3e60018cad0202) (w 0x33b44ab81c71aa1 0x15c12585ed0d32 0x3c400800301b6 0x1aa084c00301a6)) (q (w 0x11ec01e84430146 0x3e408480f51a16 0x32b402a816f01ee 0xf60018191063e) (w 0xf8c0ab80cb00bd 0x342c5b2809f00d6 0x35407a800f02de 0xb640e9805680bf)))) (q (q (q (w 0x4040e183e702be 0x32b40b780d500be 0x1f6c02a83a3063e 0x17e001803d0322) (w 0x1f4c0f68c611299 0x17c40080db00ae 0xe8c0698191001e 0xc01e87db00aa)) (q (w 0x1c1c5ba8cfa80bf 0x1a409f81550976 0x64418f816f0012 0xc672805519fa) (w 0x200422181bc8147 0x74c37682d90146 0x3c1b9869d02fe 0xd5c3ed80550746))) (q (q (w 0xc7c65680e106b2 0xf402f80570006 0x14e45378a38807b 0x128202fccfd01fa) (w 0x9e409f815f013e 0xb642af81ed00be 0x36c0e985010fa6 0x1c9c3768ced0a5e)) (q (w 0x21fc02b85e702fe 0x1540b787db0746 0x10b421780d30822 0x33a418f846d01c2) (w 0xf465681910852 0x11e4033405f8006 0x3f413c860f14fa 0x3114308855f0b76))))) (q (q (q (q (w 0x1d0c27d84850a02 0x14bc2f3874f0e4e 0x6440b78ced1416 0x1f8c18f8cad01c2) (w 0x33a433681830fa2 0x11b4080805f0006 0x34c214842f085a 0x10440018cad0322)) (q (w 0x2ea4115403d807a 0x10202fc08b0b4a 0x19b44d581c71266 0x102c206835f00be) (w 0x1042f887090116 0xc6748ced007a 0x303c5334041929a 0x29fc2ac83b71002))) (q (q (w 0xa4c1e5855f0aae 0x16c007816f188a 0x1d0c67e831f0d3a 0x10467480550bce) (w 0x17e0018ced0b7a 0xf402f85a50cd9 0x33b407e83cb0abe 0x17e001805519fa)) (q (w 0x33c42da82b909cd 0x1d740488cfb0a12 0xc67685bd1b3a 0x14b42d4866c80cf) (w 0x17c23e8435126a 0x19c2af85bd007a 0x1d0c07e8ced0796 0x1046728ce90bce)))) (q (q (q (w 0xc069805519fa 0x19e31b82fa80bf 0x15fc2da85c10b7e 0x29b41b080db0496) (w 0x23d428485630aca 0x14542f887090a5e 0xdcc071847a813f 0xedc1aa8801181e)) (q (w 0x5bc2ab8a7f0ab2 0xc0c8831f001e 0xe8404f854c8147 0x3104051409f8a12) (w 0x1a74297809f19f6 0x179c3938ced19fa 0x33a46ce875d0122 0xc069805f19ca))) (q (q (w 0x19b402a804100b6 0x26e42a6409f8006 0x2acc67d85090742 0x33f434e8027077a) (w 0x33946748d9d0122 0xfac1e380a6804f 0x14241d0854d0abe 0x339467e816f19f6)) (q (w 0x28e18f819100de 0x9e4051857d1595 0x27c24784910202 0x3674048805f004e) (w 0x154001831f19d2 0x15c02d8041007a 0xf601d80aa804f 0x2532020c55f0795))))))) (q (q (q (q (q (q (w 0xc240aa405593ee 0x4c40fe405b81be 0x1b418683311002 0x32b4013800f02de) (w 0x17e0018191063e 0x33f2036c2d5004d 0x33ec01b855b0082 0x33b4218866d0b3a)) (q (w 0x15c0b784910202 0x17c005803b0262 0x3f416c8191195a 0xc18f80270622) (w 0x157c4748584806f 0x16f42ce8cfb0ab6 0x10c4336805719da 0x17c0058cad0076))) (q (q (w 0xc0b7831f0322 0x2532020c00301fa 0xec0b7811300ba 0xf202ec191195a) (w 0x174070806b070e 0xb6418880370082 0x64402f800b00da 0x32b418f813100b6)) (q (w 0xf6001816f004e 0xd43a984c119f9 0x33b4001866d00ae 0x54c035803d007e) (w 0xdc020805d01c2 0x1b416c831101fa 0x16c00580090322 0xc656831f0262)))) (q (q (q (w 0x1b0c02f816f004e 0xec22c4009804e 0x35402d8157001a 0x24400812d01ea) (w 0x32b4013800f02de 0x17c0018191063e 0x3412a851c8013 0x3545b2803b00d6)) (q (w 0x404250812d01ea 0x24034806f1002 0x32b418f819100be 0x9c007800302de) (w 0x2652d894c8007 0x1912005c09b1299 0x2532007c4cd14ee 0x67c0fa40278192))) (q (q (w 0x194402482e7006b 0x46c07880ef0fa6 0x12da01bc4eb1a56 0x336c22b803d853e) (w 0x1334242847f0bd6 0x16f45258d930df6 0x1d0c00188bd101e 0x133417b85e70ea2)) (q (w 0xac454786f4807f 0x65441a8345032a 0x213c470803f0f8e 0x1d0419f403f91be) (w 0xc1c58f8af90436 0xdc433830718a2 0xc407826b0f8e 0x17b44a087e9109e))))) (q (q (q (q (w 0xf3201bc057007e 0x179c37b8665090e 0x1e8c24488de807f 0x1fc2454041806e) (w 0x1d45d6829080b7 0x17b42cd869900bb 0x190c26a874e80bf 0x234431088db00d3)) (q (w 0x1e8c46f82a10006 0xde020884f006e 0x16ec2de860911c1 0x148c0e240418976) (w 0x12fc17e8ad5152a 0x1b0414d87050bd2 0x2342036c1b30c6e 0x90c4ab85b50a46))) (q (q (w 0x12dc0ef863900da 0x1d0c45e880f0082 0x1a642fc875d0bce 0x21f423f84850bda) (w 0x10610882d9006e 0x14b42cb85a711b5 0x2342036c411096e 0x1a644ab85ad0a4e)) (q (w 0x21f42f887090bda 0x8f2037c5dd006e 0x1bc0eb85f7083a 0x1b42ee85c1018a) (w 0x11c410880410d42 0xdc23f887d02e2 0x1d0c35888bd101e 0x48c30f40418bce)))) (q (q (q (w 0x6400d866280db 0x134027885280df 0x26e34f85d4809b 0x1f6a04fc3251299) (w 0x28cc4a640a38162 0x87c18a87d48157 0x1de44a640b19932 0x34e02681688193)) (q (w 0x19da06acb491299 0xdda06dc1cf033e 0x3865f280df8656 0x1fbc50584a70fd5) (w 0x4e413340e38fb6 0x190a07ac6f103fe 0x275406140f7883e 0x3e60f681c711f2))) (q (q (w 0x1ac456080df15e9 0x3f62fc897d0bce 0x1c6a084c2190681 0x8ec3c2410b85c2) (w 0xf6a086c337066a 0x42c3f841118ce6 0x1ed428388468217 0x44e42487f7107e)) (q (w 0x48e35083f10945 0xf32096c2a90309 0x2184436883f1492 0x4be0bf86fd090e) (w 0x237c29a85d709f1 0x18fc1a488c910aa 0x53c45e413182fe 0xff2099c71d0a22)))))) (q (q (q (q (q (w 0xa0c42b41398496 0x187c0918c4f0982 0x4fe0bf863f02d2 0xb8c1d0863d06d5) (w 0x18fc1a48849109e 0x175c099414382fe 0x12f45248143007e 0x1bf424381230262)) (q (w 0x1fc30f834909fe 0x48e0bf863f02d2 0x215447682e10061 0x7c412441319106) (w 0x2a5407882dd03ae 0x13bc1308a930fa6 0x227c4228c7f0cca 0x200c42e8d43114a))) (q (q (w 0x17b434c88731132 0x21146ec88a68267 0x50e439885d114a 0x21b46cf8a1910dd) (w 0x54e2eb8630829b 0xb7416d80490472 0x184c31684ef0cca 0x2154472824b0d46)) (q (w 0x55609488c91036 0xfe01f84850a69 0x55e11d842312a9 0x5664368d9f094d) (w 0x19c201fc03f0cc9 0x1324281415b811e 0x118c14b415f8826 0x87c686806b0926)))) (q (q (q (w 0x2a4c42b41619b92 0x175c03c41719582 0x10541b183f680f3 0x1c0c0cf858300fe) (w 0x10e41cc85b9038a 0x151c25d84b3096a 0x215407e88ec82fb 0x4420c2c8c90307)) (q (w 0x44616e82db0472 0x8e403e807f0491 0x70e316859b0466 0x71604c81050051) (w 0x2fda0e7c5771595 0x21744368869082e 0x1f34125810683eb 0x4e20fec86d10aa))) (q (q (w 0x4e642b881f119a 0x7fe2f482ed1405 0x86628985151489 0x18ca088c11101b1) (w 0x57c52482fb08fe 0x287c03e85d68437 0x88613682e31a56 0x46c16f82450f95)) (q (w 0x5aa11dc5e70d62 0x16c30f424581e2 0x3bc0fb405b8b36 0x282130c05b01e2) (w 0x2172050cdd1053a 0x2462135c85f192a 0x13f4091426f90d6 0x24441f8847108a))))) (q (q (q (q (w 0x2c040bf8d9d0dda 0x9de2c785ef0d3a 0x58a140c2df0d65 0x118c16c8ce7022a) (w 0x13740e78a070c16 0x7b441f82810f6a 0x9dc34e85770e8a 0x82c2788cee839f)) (q (w 0x46c3e587ed0502 0x179c35887b50f66 0x17b4320817f0c7e 0x1fdc42a8849108a) (w 0xa9c15f86248507 0xb642af8c3511f2 0x91c2dd86090c0a 0x10e42dc85b3049e))) (q (q (w 0x27b414184dd1446 0x212442a87f7109e 0x17c44e6883f109a 0x163c13b8dc9039e) (w 0x2e740db8320839f 0x87c397844f0956 0x127c2bb85ab02c2 0x9de03d84e8836f)) (q (w 0x73c43681bf0a1d 0x2cc451e81b68507 0x155c58082050412 0x1c920dbc69d0aee) (w 0x6dc26e8a070b76 0x1d1458081ed0506 0xfa0dbc1cf0d3a 0xccc0d187bf0f82)))) (q (q (q (w 0x7f401887d30476 0x5fc376832d04d6 0x1aaa018c5ed0c82 0x33c42bf85db0416) (w 0x26c40978a9301b2 0x21b44338d9f10ca 0x217c43087fb10ba 0x17c438485e70d62)) (q (w 0xc40a28d9d0122 0x1bb409481228063 0xe04110403f82fe 0x29242df807b118e) (w 0x22d44568db507fa 0x1ac401f88051152 0x5fc31f85e70dee 0x92c2f889cd0d2a))) (q (q (w 0x48e0998896807f 0x36740488031007e 0xa6c2f48518807f 0x4be17681b30c6e) (w 0xbf42e0825f0b69 0x84423f812f0267 0x364524809b0afe 0x367c43289b11526)) (q (w 0x21843fd885d10da 0x179c37b86b10bde 0x8262f889cd0e12 0x72c1d280ef0029) (w 0xfbc16d82dd0392 0x313406c89570a12 0x1f143e387af0f82 0x1a542f386b103fa)))))))) (q (q (q (q (q (q (q (w 0x92c2f686410be2 0x142446b42218476 0xb6423880d913fa 0x16e42db85bb0c12) (w 0x179c3588a230872 0x1ef2135c5f1139a 0x8ec13584dd0442 0xfc6e482090496)) (q (w 0x73c0db8d9d0122 0x128a0dbc58f0bde 0x73e42f832d1672 0x143c35886e90792) (w 0xee41cc886d107e 0x8260db869d12d6 0x88626182df1a49 0x16941e0802d1675))) (q (q (w 0x25ac2bd85771586 0x343413c402d8d3a 0x1a744b583b9005a 0x81442382210f6a) (w 0xee41cc874503da 0x1f32016c69d12d6 0x1ac428788b50442 0x9ae19682c7124a)) (q (w 0x39c21c88ef08f5 0x18fc3768167094a 0x7b409482c70d4a 0x15dc0e083990e8a) (w 0x92c34e896b0af2 0x59c1e488b482cf 0x824016824b04d6 0x25ac0f683990772)))) (q (q (q (w 0xb60db869d0e8a 0x218459c811d0f6d 0x4ca0b3c85f0ff6 0x11fc2428167028a) (w 0x15fc06c821100d2 0x17bc41f8d9f1526 0x219443387fb10c2 0x21b42f686b71362)) (q (w 0xb42f889cd0e12 0x59e32584768267 0x157c2a681c18732 0x20fc06c82d90722) (w 0x1adc04881331b92 0x219c4d885ed1b3a 0x4ce01681b710da 0x214c2a6863d0c35))) (q (q (w 0x82633284ef002e 0x149432e83830919 0xcf41af86430896 0xe9c205840f0822) (w 0x1c2404882090732 0x367439a8075002e 0x13bc33285090be2 0x22d446b88df0252)) (q (w 0x9ae2c788c91036 0x2fbc29284971421 0x103c208835f17ee 0x24410483990816) (w 0x367439a8709139a 0x27b420480750be2 0x213442384fd109e 0x6dc2c785ef04d6))))) (q (q (q (q (w 0x2532104c133005a 0x9e63e980751396 0xd3a141c12909de 0x22b46da85090bba) (w 0x71c23e80410506 0x2734073895700d2 0x17c41f786950e12 0x17bc135829d0496)) (q (w 0x4cc104802d036e 0x46c67584b48413 0x1804238426b822a 0x21540fe81e109ba) (w 0x214c2a681ef0abe 0x273432080910382 0x17c42f68d9d0e12 0x206c46b88df0a12))) (q (q (w 0x37242c785ef1192 0x11ec21c8a288553 0x5ac073801113da 0xcf420c840d00ea) (w 0x5fc31f811506b6 0xefa159c5f1139a 0x41e083812d049e 0xd6c3ea81d10129)) (q (w 0x1ed426e8acb12ee 0x157c4a68a83020e 0x27b4429854d03e2 0x187c0b4801700ea) (w 0x18fc2f386b10566 0x35842f6864102fe 0x41e6e481c1109e 0x15342a881f11519)))) (q (q (q (w 0x3bc2af81670732 0x740eb83910082 0xb6c16e809b07de 0x36414e895705b2) (w 0x244083824b1526 0x17c46ce86b10d2a 0x8241548dc90bce 0xb60db802d0266)) (q (w 0x1512083c4390a51 0x3643b0847f0b82 0x20fc6cf81591526 0x217c2f386b10e86) (w 0x21843fd886d10d2 0x4ce01685ef025b 0x292423f841704ad 0x212404288510112))) (q (q (w 0x17bc42a884d108a 0x179c39386f7005a 0x22d40aa88a4836f 0x176410c863082ab) (w 0x5a20e0cd431b46 0x740eb81c1044a 0xb6c16e81c70342 0xa7406c895707de)) (q (w 0x92c4a681551526 0x1c9c358802d036e 0x1a540bf863f0bce 0xb7401a41b78be2) (w 0x1f4c32880ef0092 0x4a4277801710aa 0x18fc40d88b5120a 0xcbc2e341c182fe)))))) (q (q (q (q (q (w 0x184c25e85b10b5e 0x12c0248a71094a 0x5fc37685e70e86 0xeaa104c5f10e12) (w 0x20431e86470d1e 0x5c10482258c5e 0x13bc332873502ae 0x211c27e88510a5e)) (q (w 0x179c42688490fee 0x176445486308553 0x9e40b442b38252 0x68400e81d70566) (w 0xfbc16d82dd038e 0x2a4c14e80d912ae 0x1ac40e082a90496 0x1a540bf863f0bce))) (q (q (w 0xb40db83ed0be2 0x5a200ec1330a8e 0x18c42eb85d900fa 0x8e4078847105b6) (w 0x18b40e180df0466 0x206c46488a510aa 0x5fc31f88e510da 0x215206fc5ed0c82)) (q (w 0x157413581ed0fa6 0x1a7443680df0772 0x121412b40df8a8e 0x188c099c72708fe) (w 0x105c43085e703ea 0x17bc0e0c86910ba 0xb400e80df0a8e 0x1044610426b90ca)))) (q (q (q (w 0x1c9c0ab85010eea 0xee42ab855f0bce 0x2194297826b08ea 0x7406f869d10d2) (w 0x4940e6426b805a 0xff416e81c909e2 0x94c06c83ef152a 0x230446988511ba2)) (q (w 0x179c35888a11026 0x17c434a817f0c7e 0x3c416d8c228393 0x3644ab82330472) (w 0x21341258a930386 0x1ac444e88b91016 0x70e2f886950bce 0x224524847f04ad))) (q (q (w 0x94e10c84170c46 0x121406280af04ad 0x36425382db08fe 0x22644228c7f1526) (w 0x70c29788f504a6 0x37c2a385ef0392 0x1bdc358802d003a 0x17c438485e70e4e)) (q (w 0x279436e40af84d6 0xee4030807102b6 0x22c08a846e818b 0x56e426877f0fa6) (w 0xa404584dd1749 0x14bc280841116fe 0xa04062815702b6 0x155c2ae855f03da))))) (q (q (q (q (w 0x1c9c05784750772 0x37c34e826b0bce 0x21b200ec02d003a 0xc441f40af82aa) (w 0x2142018c01d0bde 0x7401685ef007e 0x3442eb805a807f 0x2a041b282e305f6)) (q (w 0x8cc11c83a50a4a 0x11fc29785090342 0x2240e189211032 0xfc10c84170c46) (w 0x2bc5248031036e 0x179c39386f70246 0x367404885f10e12 0x922018c02d003a))) (q (q (w 0x7bc0f8862f0e6e 0x13bc07880ef0fa6 0x237c48288550252 0x1ac4464881b116a) (w 0xfe0bf863f0bce 0x16e6e8814110a1 0x10c1cc863d0c5d 0x1d41f689cf081e)) (q (w 0x29b4037804386be 0x1fdc42389ed0812 0x17c4384884f109a 0x4b401f805b02ae) (w 0x179c01883ed0bde 0x18ba057c02d003a 0xacc3e9816903e2 0x68407880ef0082)))) (q (q (q (w 0x8cc11c84a705b6 0xa7406c8957051a 0x55c057824b1526 0xfb4096803f00b6) (w 0x179c35885ef0062 0x17c434a817f0c7e 0x9b2018c02d003a 0x15fc23f8233025e)) (q (w 0x29245408a9301b2 0x21740fa883f1262 0x219c43488651362 0x1ac443087fb10da) (w 0x17c438485e70dee 0x134c13086f2807f 0x114c11d83a51502 0x375442a85090112))) (q (q (w 0x235c46f88e5114a 0x16e2f386f71036 0x15fc1d282dd0399 0x214428483ef08e2) (w 0x228446988db1ba2 0x367404885f10e12 0x8e401080d0815f 0x29b41d28a810466)) (q (w 0x292420b808903ca 0x211442489ed1242 0x2442f386f7109e 0x17c4384852f11ea) (w 0x104284834e81a3 0x37e25380e708fa 0x344125829d051a 0x16c05781c30a5e))))))) (q (q (q (q (q (q (w 0x1c2434a85ef007e 0x367404885f1139a 0xc424a802d003a 0x9a43378366807f) (w 0x1d8424280210466 0x24842bf8a9301b2 0x20fc6cf815906d2 0x219c43488651362)) (q (w 0x1ac443087fb10da 0x17c438485e70e86 0x12bc1d789ee80b7 0x16d42dc85bb0872) (w 0x7f4284824b09ba 0x273446b88df10aa 0x2be2f686410be2 0x92c549829d0221))) (q (q (w 0x234c45c880b109a 0x17c434a85e70d62 0x2a540478bac81a3 0x374442886dd129a) (w 0x1842f8869500e2 0x12145408a7a80e3 0x11b43218bf70896 0x2532047c3ed0822)) (q (w 0x84047811197aa 0x27b44908a6d06be 0x24442788490ee6 0x3442f381571b3a) (w 0xfba047c5f10e12 0x23c125829d01be 0x2bc06880710a5e 0x1c2401f83ed00b6)))) (q (q (q (w 0xb400e85f1139a 0xcc0b4401d8062 0x1bb4094813e805b 0x367c0c5403182fe) (w 0x21742de821b107e 0x1fec436886f10ca 0x179c3a186f710c2 0x7a42c24033803a)) (q (w 0x18c42ec84f0807f 0xb740e581d7047a 0x92c06c895705b6 0x236442b88cd103e) (w 0x1fdc15381e880b7 0xb8457a870b0b0a 0x16c2de8dd902be 0xcc0a1818502e2))) (q (q (w 0x1d4437b86b10b1e 0x1a540bf863f0bce 0xce2a3801d0be2 0x21b202dc0fd10a9) (w 0x1c62a388c90306 0x1d3423f84850bd5 0x179c3a884c10352 0x185429b8638811f)) (q (w 0x157c24280d9096e 0x155c0a6883f1b3e 0x16f4047885f0772 0x21843fd886f10ca) (w 0x1d0c35885470d3a 0x316c0a940af8bce 0xaac16d82dd0092 0x19940b8885701b2))))) (q (q (q (q (w 0x328c466881f166e 0x18fc2f386b1116e 0x19042f8869502fe 0x20142b840df8bda) (w 0x139c15384c9042a 0x2bd438586270b0a 0x37c2de82e11582 0x3f62f387510d62)) (q (w 0xb6c07885d90c61 0x384155881d0462 0x207c42b813901b2 0x16f448e40e1919a) (w 0x5c42af81ed01c2 0x3f41dc85570aba 0x151c34e8071015e 0x1a542f387510d62))) (q (q (w 0x742f686410be2 0x1ff2019c0330b1e 0x1c6030845b0446 0x11fc24285e5096d) (w 0x24d439387430ea2 0x219429785bd0bce 0x1fec436886910de 0x88c0da40af90c2)) (q (w 0x37c66e847500c2 0x1bdc3938253114e 0x236447688e70bce 0x37e05785470d3a) (w 0x179202dc8c900b5 0x24d442487f7090a 0x1d442628dd1053a 0x189c23880d10e4e)))) (q (q (q (w 0x16c2de82e10bce 0x151c00e80af01be 0x18d421240338066 0x1b3c30a86a10ace) (w 0x1a1c35e85830436 0x16e344868b0d1a 0x11fc2a087dd0d41 0x53425b82f30c72)) (q (w 0x94414e80d90afe 0xcbc2da80bd00b6 0x1c244e680910e16 0x163c35b86fd0e86) (w 0x19f42f385f11b3a 0x2bc2f685bd02fe 0x219c43788651362 0x16e43087fb10da))) (q (q (w 0x18dc14186e5087d 0xb740e380ef08a2 0x176c2dc85b505b6 0xa7406c8a950afe) (w 0x1c244e688570496 0x14242f886b70d32 0x233440f88e10bda 0xcc02d88d911da)) (q (w 0x15a42a740af803a 0x1e411e40bd83de 0x4c414a81250c62 0x2440ee80bd10aa) (w 0x2b04238863f0c82 0x5fc28485ed1b3a 0x232440d88d711be 0x16c05782e10b1e)))))) (q (q (q (q (q (w 0xfa03cc01d0066 0x1d4426482a3054e 0x179c560862708e2 0x19a01fc80f05c2) (w 0x213442487f7065e 0xa8c15388a313da 0x1c2426484c5053a 0x11c401f87430ea2)) (q (w 0xb842f385f10c4e 0x163c05780790b7a 0xfe00e803300b6 0x39c21c847d08f5) (w 0xa742ed85b9094e 0x29b41af88570496 0x23b447088e70a12 0x17c44e6870911b2))) (q (q (w 0x158451f85c280f3 0x237c47289a511aa 0x1c9c464881b11ae 0xec2057c5e70ea2) (w 0xcba05ec8db101e 0x16744698c870a12 0x13242628215017a 0x16f438586270b0a)) (q (w 0x2b0457a81dd015e 0x1d44384807905c2 0x179c2f886b10e86 0xcc00e805b007e) (w 0x153c5278852803b 0x1c8c39f83d70572 0x273416d82dd0c6e 0x75c06140338be2)))) (q (q (q (w 0x11c43d3803303be 0x158c28040338a12 0x5841d1403f8fba 0x87c16c8163022a) (w 0x216434e874503da 0x54c156405b803a 0x14415e820d0c3e 0x1c2441d854d11f2)) (q (w 0x2fda03cc2630be2 0x85c38687dd07b2 0x98c4d680fb00f2 0x220c42c88770ffe) (w 0x1c2441d8d9d0122 0x1e600e887b0be2 0x21642ea85e11259 0x45425a83a2815f))) (q (q (w 0x34625d81d3017b 0x2442a68399015e 0x37e43e89e31b3a 0x35541a583990179) (w 0x3002070c859041e 0x38438685c1048e 0x37c05784bb1502 0x278c43e883b00f2)) (q (w 0x220c42c87ff00b6 0x1c242c7888510f6 0x2442f686410be2 0x210203cc01d1b3a) (w 0x2e40cf81b30afe 0x30042dc80170b82 0x83415c861f02d2 0x153447c8051057a))))) (q (q (q (q (w 0x21ec42c88770ffe 0x2734384817f0c7e 0x278c6ce80910be2 0xa6c39040af90fa) (w 0x1f741be877108fe 0x2df406fc6a10baa 0xb64057855f042e 0x244442858f10ee)) (q (w 0x2be43e89e31b3a 0xb8c42085d717c9 0x17543ee837d08fe 0x1a5443b87ff0d42) (w 0x153402888590be2 0x21ec47c8d9d0122 0x2442a6839901a2 0x34643e89e31b3a))) (q (q (w 0xe8c08d84dd0f71 0x38642c8d5501c2 0x46c269844b1595 0x12ec44288590252) (w 0x5c127861a81f7 0x187c0b186a302d2 0x15d439086c701f6 0x157c07080df1502)) (q (w 0x216443b80af01a2 0x5fc31f858f1106 0x367404885ed0c82 0x16c43e89e300f2) (w 0x30a02dc01d110a 0x13bc43a407993b2 0x2be2068a0900ea 0x2fbc28083d9185d)))) (q (q (q (w 0x84057841117ee 0x21dc18c852706be 0x21ec441887f0a5e 0x17c438485e70e4e) (w 0x22c23a40c390e6 0x34608a83a308de 0x184a070c4bd04e5 0x7b443a83a31b06)) (q (w 0x155c2ac83990772 0x3ee0bf86ed10b2 0xd7c068802d1355 0x104421180af0eee) (w 0x30c07d855f0a02 0x216434e825310e6 0x21ec441887f0a5e 0x18fc2f387270dee))) (q (q (w 0x16c2f8870902fe 0x2f2016c01d0a8e 0x1ee426e8ce7020e 0x216408a83a30236) (w 0x367404885f1139a 0x149c0e38c6c815f 0x1c2443d887f0a5e 0x2bc0b480750be2)) (q (w 0x18fc44289e310fa 0x220c02d802d02fe 0x12ec3a9402d803a 0x16d421c82bb0966) (w 0x17c44e685bd0cfa 0xaec315405b822a 0x16f430a85850976 0x98442040af822a))))))))) (q (q (q (q (q (q (q (w 0x157c07d88730436 0x1a74092805b015e 0x220c42c88770ffe 0x179c3a886f7005a) (w 0x16e00e85f1139a 0x21642da824b1081 0x2be2f889cd0b7a 0x170c05ecc1f1081)) (q (w 0x150425b8435090a 0x257426484c505d2 0x21dc3ff86150b0a 0x1d443a185bd10b2) (w 0x93c0fb40c38bce 0x21cc309821b00fa 0x157c2ac80fb03da 0x5a400b80af0186))) (q (q (w 0x23c43a805b0c3e 0x216443b87ff0d3a 0x220c01685bd10f6 0x5fc31f85e70dee) (w 0x16e2c78547003a 0x12142b780bd05f5 0x1ffc0618adf08fe 0x3114297872710ee)) (q (w 0x21fc49a85e70e86 0x220c01685bd10f6 0x16f4496805b003a 0x7442c8883005a) (w 0xb60f68684803b 0x16e20b83850111 0x1aa00ec01d00ad 0x1732047c46d133a)))) (q (q (q (w 0x181a057c6370e7e 0x2ee2ed859b0176 0x179c311813317ed 0x76001801c817b) (w 0x30e1a883d304ad 0x228440988c102e9 0xce2068cd071b46 0x1fc0b540fb8472)) (q (w 0x3f6092848b01d2 0x3ea083cddf10b9 0x1fc12240fb8532 0x18f41a4836a8247) (w 0xe8431f84f906ca 0x5fc32185f30d42 0x219442e810710ce 0x12c2096c8610ff6))) (q (q (w 0x2ab425a41318976 0x2ee05d861e8267 0x69c4078669103d 0x68406d41398346) (w 0x2a2430c40db83b2 0x44c01884ef0636 0xc641f8845108e 0x4fe3d7850b0f1d)) (q (w 0x1e743c780450f15 0x36c14840458f56 0x36e1258be50242 0x18ea0a0c9371511) (w 0x22dc2de82a11236 0x50e63388b50f36 0x13da0a6c50b0659 0x16ec449415582de))))) (q (q (q (q (w 0x18c0aa894c82b3 0x2afc58341558806 0x1dd465c815b906a 0x18e20180630302) (w 0x12d20b5c4dd15ed 0x5c626e816b15fe 0x16e44d284390261 0x28ac15f82bd0732)) (q (w 0x45442689ed01ba 0x1d44428803700ae 0x2442f889cd0bce 0x372098c8570bf2) (w 0x21344a680371872 0x5d602b807510a2 0x18fc42b813102d2 0x224c02b413182fe))) (q (q (w 0x182421c82bf0b76 0x137418d8ce702e2 0x24408a811b0f6a 0x19742ea41718bf2) (w 0x12c30583bf0976 0x157c1e780b705b2 0x23e430981630aa6 0x17e404887f71092)) (q (w 0x5fc31f8169002e 0x14cc00a41818c3e 0x16d41a780b904d2 0x273438482c30b72) (w 0x39c2f686410be2 0x18942998078802b 0x5405b82470572 0x6040f681f103de)))) (q (q (q (w 0x212442689ed0022 0x5a400b80750fee 0x15c30f817f0c7e 0x253401b813102e2) (w 0x5d442b407990a2 0x1e4a098c0790812 0x331c03b865d194e 0x4c418d8a890ee6)) (q (w 0x199439a86f7002e 0x21242f381130812 0x13f442388510fee 0x65427a407980f2) (w 0x10fa089c9c10f42 0x4c62dc85b508a2 0x122c37281130a12 0x17c44e680f101da))) (q (q (w 0x4e412581210252 0x15940f788f88227 0x36c28485b5181a 0x2f941488019033e) (w 0x1a5409c81130b36 0x48409285f1139a 0x27341258aa50496 0x253401b80570be2)) (q (w 0x14ec01e401980f2 0xb9431888d70b7a 0x142446988b911b2 0xdac00086e10262) (w 0x1f4c10681a303e2 0x125402b86510496 0x17c44e685e70e86 0x15c2de88d6807b)))))) (q (q (q (q (q (w 0x236446984c10c2e 0x313c2ea40db915a 0x54318847d0afe 0x16d42eb851704d2) (w 0x1f4c284820d03e2 0x273438486510496 0x5630f80f10be2 0x170c0448d7b0101)) (q (w 0x2060bd81f70c92 0xdc09c801500ad 0x104420580d0802b 0x28e40d4839900ae) (w 0x36c00a88e71162 0x3bc0788075007a 0xdc00c861f02d2 0x1e40bf86ed0c7e))) (q (q (w 0xcfc10e82b4802b 0x5ac25a83df0b12 0x270400cc31b09ba 0x16442e3403d822a) (w 0x1534350808907aa 0x12cc1ba83990976 0x145c22882970972 0x14242dc85b50872)) (q (w 0x1c242f386f70496 0x17e404885f1139a 0x2b3a068c11500ae 0x45401e80d10032) (w 0xa4c62288b48033 0x12ec304833f0b76 0xc6c544877b1af6 0x6448b8da3065a)))) (q (q (q (w 0x179c3a186f70252 0x65441886ca8033 0x14c201ec835043a 0xa7c29d8a9503ae) (w 0xf43e287ed0c62 0x152446987a111ae 0x1b8409885110a12 0x68c0f8836b0002)) (q (w 0x194412587d3041a 0x179c393849500ae 0x19042f889cd0d2a 0xf43e240d18bda) (w 0x202c45687a10a0e 0xa14098403d9172 0x1ce437083d705fe 0x428b82690d52))) (q (q (w 0x68c0f885b50bae 0x92c3e98509041a 0x5fc2f889cd0ca2 0x15c30f80f101de) (w 0x3c407680d1007a 0x17bc00c861f01de 0xdc1948079002a 0x661e783a8802b)) (q (w 0x22200ac0030029 0x4cc1dc889d02fa 0x49408a869d0496 0x234c40588b90242) (w 0x5fc36c85e70dee 0xf646c85f1139a 0x339c304843902b1 0x92c01e831b09ba))))) (q (q (q (q (w 0x21344e0811500ae 0x32d201ec015122e 0x12ec32187250bea 0x329c54487990eae) (w 0x92c0f682c105b2 0x46c0ed85ed0c82 0x4cc1dc81fb0b1a 0x1e600a869d022a)) (q (w 0x50c16082d9194d 0x540fd858d03da 0x92c2f686410d3a 0x1e60948079065a) (w 0x1fc47983790101 0xee4422808515ca 0x13f442b81330732 0x1e442487f710a2))) (q (q (w 0x179c0bf86f70db2 0x49408a80150d3a 0x11fc2e340798242 0x166c00d89aa80ff) (w 0x17c438480f10396 0x1e603c80568037 0x339c41a89c90c11 0x1f343d4831b09ba)) (q (w 0x106c06186a08103 0x188422a82e3010b 0x26ac2888287188a 0x1b3437283670262) (w 0x94c47a85d70916 0x3c407680810a5e 0x494094811b022a 0x1c9c37b85ef0242)))) (q (q (q (w 0x273438485e70e86 0x166a040c24b0be2 0x1a542a3808100ba 0x9da02ec24b0be2) (w 0x2a2425a87830732 0xc6c26e816b1142 0xdd402e8acf018a 0xf42a3835b00d6)) (q (w 0x28f408a817f0db2 0xf600a869d00f2 0x108c422861907f1 0x12d43b983990772) (w 0x1ed418d84dd1512 0x46c08a803d10a2 0x5403c817f0db2 0x201c1588c66807b))) (q (q (w 0x12ec149874717ca 0x2a243bd8d7b067e 0x211c6d1832d0636 0x1bdc09481fb007a) (w 0x1e42f886950bce 0xd201ec057002a 0x3bc0d18049041a 0xd600b86510fa6)) (q (w 0xa94242835301e5 0x10d46228adf08fe 0x212442a8bd30a5e 0x58c05b82e90fee) (w 0x163442b81ed0c26 0x1d0c393869d03f6 0x214442680170bce 0x5fc31f8169006a))))))) (q (q (q (q (q (q (w 0x542a3803d0c3e 0x2154129884480bb 0x1742f7854702e6 0x1d401a884d10a2) (w 0x1bdc393863f02d2 0x151c2f3817f0c3e 0x17602b803d002a 0x12f424282350ae5)) (q (w 0x35ec66385990a02 0x8241128423184e 0x2154018852f07da 0x5c2f387270dee) (w 0x1cd43fb8849109a 0x18fc0b48035108e 0x21442a3861f02fe 0x187c31f8169006a))) (q (q (w 0xf400a854702fe 0x3da00ac05700ba 0x544a6403d890a 0x142c3d040158006) (w 0x1b9409885091382 0x3c4076813f0916 0x484094811b0496 0x92c2f889cd00be)) (q (w 0x8aa03cc03700bb 0x18fc0b480750ad6 0x92c03c80818516 0x63407e848080f3) (w 0x212442286190702 0x5fc31f87730fee 0x23e400c88528187 0x1b543728131057e)))) (q (q (q (w 0x4a42f889cd01d2 0x214a00cc121024a 0x3fc0f6802f0e2a 0x166c03a822b045a) (w 0x30c1f680610032 0x13f43da850b0f26 0x27b43fb884d0236 0xf3c1bd8a7a8033)) (q (w 0x214c3318b9f0896 0x7b40e3833d11f2 0x1864115822d0676 0x5a42788075002e) (w 0x18fc38480190c3e 0x27b43b9817f0be2 0xdc03c884d1092 0x5346334019802a))) (q (q (w 0x6600c805680f3 0x176125805d0101 0x20656e8b610281 0x8aa062c9d511f1) (w 0x34ac03a822d01f2 0x5fc31f80810f6a 0xcea02ec05d109a 0x15a040c42f0116)) (q (w 0xdc00a801900ba 0x2a425a4019929a 0x89c0498ba90866 0xa4c54a81c7045a) (w 0x7b46ae822a80bb 0x17419f82d90582 0x305c0b081030e5e 0x5403c824b15ae))))) (q (q (q (q (w 0x4a408a801903f6 0x17c434a85e70dee 0x17634e85ed0c82 0x2a241a181990089) (w 0x349c56e8a00808b 0xb0434081ed0526 0x92c320804505b2 0x1140b08b00808b)) (q (w 0x17c076805d0102 0x5400c869d0496 0x11602b85ed022a 0x2b5c1dc81670205) (w 0x18fc01a816880bb 0x642a384010516 0x1a201ac057008a 0x17442a80c301d6))) (q (q (w 0x142c3c988ff022a 0x13f434e811b0f6a 0x11601a80150032 0x7dc10f821b10ad) (w 0x184c16280b705b2 0x5c03e822b03da 0x18fc320816900ea 0x179c0bf85ed0dee)) (q (w 0x1a12034c7f71092 0x215c25d8bd305d6 0x25ac0d781ed0f6a 0xee41118a6b012a) (w 0x1a430f407980ba 0x1a642a8079108a 0x1e637c8a85121d 0x2804175802d1a4d)))) (q (q (q (w 0x1e4c285897b0f6a 0x13045e9807911fe 0x2e32016c85510ae 0x15dc0588b3b1792) (w 0x1a44238031005a 0xd400c81fb002a 0x253402b869d008a 0x2d840848d26802b)) (q (w 0x5bc5c0834313ea 0xc00a4019929a 0xfec1bc85e8802b 0x41c49880890256) (w 0x1bdc430885d025a 0x21a40bf86d90bce 0x3bc07881f702ca 0x219c4d8804d107e))) (q (q (w 0xdec1b3402d8ff6 0x219c432891f173e 0x6c425488528063 0x16e409882ef093a) (w 0xfb401882890b6a 0xf7437086c9005a 0x218407880ef0002 0x1c2441f88650ff6)) (q (w 0x26c402685f1139a 0x93435c400190ce 0xe642dc88530a9a 0x12ec25984b50872) (w 0x2174096808910be 0x27342f386f7107e 0x21a42fc80910be2 0x219c2cd806f1362)))))) (q (q (q (q (q (w 0x17a2016c01510ca 0x247c5cf8d7b06f6 0x71c31781f70256 0x125402f822d049a) (w 0x179c37b87fb10c2 0x26c402685f10e12 0x219c2cd806f00ea 0x2c4a018c3ed10ca)) (q (w 0x126425e8659090a 0xdac6638d7b184e 0x11ac036873d0c5e 0xb41f6803110be) (w 0x134000859b00de 0x21943fd88611362 0x179c37b8867107e 0x5443485f1139a))) (q (q (w 0x21b2000c057022a 0x2eb443388651242 0x1d443485f10e12 0x5fc31f800102d2) (w 0xd9a000c057002a 0xb607880ef031e 0x600180011299 0x10445988d9310dd)) (q (w 0x7da018ccd71056 0x23e42a685e900a2 0x168c208855f0d42 0x2e7c1bd852d0b4e) (w 0x1edc01881c7123e 0x3bc3ca894d0a16 0x1fec43080f101da 0x1c24433883f10ca)))) (q (q (q (w 0x42fc80910be2 0xc600a80571362 0x71c0f680c5173d 0x1d44a6822d0456) (w 0x219402b80310b36 0x542f8870910ce 0x26aa000c0190002 0x17c4384803d005a)) (q (w 0x217c03887b68033 0x640938119005b 0x21943fd83ed10da 0x253400a883f10d2) (w 0x7dc1fa40318002 0xe0402d8453009e 0x2174498808915ca 0x1fec43081650062))) (q (q (w 0x21a4000854710ca 0x1b6431f85e70dee 0x20fc07780f102fe 0x56c0e74031802a) (w 0x1dc02587130eea 0x21b44d5801906be 0x21a443287fb07da 0x1e542f887090dda)) (q (w 0x25340fd883f01da 0xc40b480750002 0x6600a817f0c7e 0x7dc436821b0381) (w 0x6442e807d006b 0x1fec430803102d2 0x1bdc000854710ca 0x3c40bf863f0bce))))) (q (q (q (q (w 0x6600a883f01de 0xc62f387270109 0x1fec08b81270059 0x11661d8168805b) (w 0xb8c17d85d7005a 0x188422a85bd0062 0x21844368761007a 0x15c2a388650ff6)) (q (w 0x18fc2f3874310d2 0x44a680f102fe 0x20fc00c8287038e 0x13c572402d802a) (w 0xeb2027c07d02d2 0x59402d8ae50702 0x1b6402785e70dee 0x1b4c022817f0c7e))) (q (q (w 0x2174498804f02f6 0x253400c81c7005a 0x1fec43080f101de 0x21a40008547107e) (w 0x540bf86d90c7e 0x18bc00d886c8033 0x1fec52b886f184e 0xa3c14986f710ca)) (q (w 0x111442f806d175e 0x454237817f0c7e 0x11c1f6800100ea 0x21a42f3859b0c3e) (w 0x5441f85f10d2a 0xa84436402d8032 0xa3c01680458f2a 0x17c434a883f175e)))) (q (q (q (w 0x253400c80150b36 0x17c1268034805b 0xb442e8123129a 0x6430f859b008e) (w 0x20fc43287fb10c2 0x1bdc02b80010a8e 0x540bf863f0bce 0x17200cc01500c6)) (q (w 0xb60b48afb022a 0x12ec59c83b90275 0xcec10184110d42 0x142c01680750456) (w 0x18fc00080190d3a 0x20fc076879502fe 0x21ba016c94d002a 0x4540b0886d0436))) (q (w 0x21840b48afb0c52 0x108201ac7b70ff6 0x1dd40cc8abf13ea 0x142c01a807500f6) (w 0x179c37b80190002 0x3b43ca817f0c7e 0x54016885d107e 0x2d929a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128655813984287),(1,33),(3,98967590600839),(4,12550619275),(5,102814068252702),(6,98967590600851),(7,14020610932254368555037),(8,14563565622),(9,20106601902529836385319151595296096281),(10,106115354812447),(12,131954348867615),(13,36574175471404191230189575),(14,12886425631),(15,102816082419832),(19,8892384591956231037019),(20,1058466873409667279),(22,869296984811626519),(24,2515318406498379772378628196245536),(25,33067857354168633469377841093755266830647962124320),(27,15705055338),(28,65289410679054060817121415),(30,66528037380128),(31,111234531356220838533414989),(32,579392512634829878631049125920),(33,318540521099567655261988799154552022622214),(34,837753097467404343),(38,58830448975883),(39,100955857984381888701390859),(41,869282699550072862),(42,15772115086),(43,114),(44,954876934013198478),(48,14698537099),(50,130305953980587),(51,247613398103517349159771635746),(53,14228750536),(63,59485407240459688865571053884112732232),(64,132505044115601),(65,9334899244551123501081),(67,9731956871),(68,1585329197416046624),(70,1134992873373302814),(71,954876934147416206),(72,3416427),(75,8633945523490479505568),(76,9335137998014544224463),(77,9334597485234819104800),(79,129205166882936),(80,623994323982949556183110197303),(81,1058451475749822528),(85,1139543212648317115),(86,1080984319642722416),(87,511805285337479959051515517612377982173218),(89,563016481593196573),(93,14955417406556963600005026047397691414),(94,2515318406498379772378627927826464),(95,134700644655253),(96,8855491060922825105507),(100,11806758473767282212896),(103,1414234190802993194),(105,86442144147048117584379915),(106,129207784521915),(107,623994323982949520452337795132),(108,11806461178467179749408),(109,1135039062123307110),(110,4612203994514123972650),(111,492749472789902454848825125194093360939040),(112,14647165205621519253576),(113,1080969469591027742),(122,8080516173632168312952),(125,11806425149669825126432),(128,14564294809),(130,139103053766856),(133,1134942844184952862),(134,96721149767475111555203104),(136,114363102445713),(142,156547669236544085281509733718415139659805),(143,1558295503815794717),(145,10551893424771143294983),(151,3925067281846654492678989865647004976379330589),(158,2398324455051618361358),(163,15637799082),(164,1558295504352665629),(165,76472048338016765945921697),(167,7383693401798483610300884095459404),(168,9298140861647639371806),(169,2028377149487147582856308617043978),(170,106115354804257),(171,15200662114418351669265),(174,203417369329699),(175,1585335793613381664),(176,1139543212648259738),(180,1288047087694594062),(182,13577884607719284408368),(188,932347938948333688),(191,428),(195,76171219020321290013999249),(196,10470162465),(198,48383813427217),(200,12886081569),(201,8080606234080313499791),(212,68725584298016),(213,94018043199622),(214,7637758287067730985106),(217,14905419600110310195234),(220,1067416340786896938),(222,945868085222645907),(223,321),(226,9335137998014544208072),(232,96218609991815),(237,1135039057962623004),(240,276899572657911084732245871725231149004965029429477410),(243,8892384591956231446688),(245,8295815049477050233384640035700768),(249,1342104577746755594),(251,1841990940500246534),(252,810744151469572235),(255,2292159901330677763915275879858205),(256,15772115115),(258,9335137998015013798062),(259,1139516821147566234),(265,2028468768837856295562374021373981),(268,202317723639887),(269,123323420671536547930693664),(271,139104396075196),(272,3357640723525651480605),(276,11409866894),(279,911200040096166714914433204272),(288,106114214764697),(297,7464798281412636652810498506088480),(300,12081062034),(302,1135039063265132731),(306,121510733349021),(307,842269348995481720),(310,307039356319764441765379637276),(311,70730204155676696490369066),(318,1139531116342493384),(333,1824012830304206920),(380,563016481592795165),(381,1837523629186318408),(382,2515266397298923014271456770277404),(384,131957099675753),(389,1139540460647653546),(391,139100771688618),(396,108207716157422347206836288),(399,12886179873),(401,58035412769258448464633883),(407,113652235457531251960594505),(410,1441187618913452064),(411,1441187618913386528),(412,1441187618644951072),(413,1085481873298546830),(416,98967791960232),(419,1139531114798792861),(420,10551947481160811274251),(421,7084067697090454093866),(422,132506990575761),(423,7505377983706775189520537713655858),(429,139102919499930),(430,869298644482121896),(435,1468216364308684806),(438,1085481323139809415),(447,463043374290029522814918451223),(452,1532077),(453,132506990485703),(455,8043622688235273388188),(456,139104396083388),(457,98967590625448),(459,10201276446),(461,986399382491603098),(462,102815746965650),(473,14831714336),(480,119860794843279),(482,8634058125027780444298),(484,626470506329711046816535339040),(485,563016481593196635),(493,93702598165047054264844328),(500,16175046873),(524,9335038906177552965786),(531,5608458773932340879376),(537,869296444452053127),(539,9335133493863080427692),(546,86446239720617418101612566),(551,132505379938449),(559,810744151738220686),(560,995414278193504406),(562,1058452027854938272),(563,9298244509316429734088),(566,116562259992721),(567,1058466322848104590),(568,35738154893344),(577,11409670183),(579,1585317101915709472),(593,1558296054712582170),(595,4464621020978478514208),(596,2140020494574620327942),(598,1288122954064060442),(603,1693419988130267192),(615,70729281728434007304159370),(616,1135039612953501868),(623,102815814008966),(624,106113409425438),(626,1139540462124204220),(627,68727262109756),(632,10551893412126692425745),(633,14020088512500852293692),(640,1657386792527921232),(642,1711436585663037532),(646,851283140152090678),(653,139102986330258),(655,1585350637892403230),(656,4612231017211802509403),(670,1135026962529230864),(671,199018853261347),(682,138553095594014),(703,13208413748962376736809),(704,1135026963065602078),(707,1080994218401956027),(709,15637749902),(717,17594266599438),(718,4612231017211802509372),(720,120960977428627),(737,1837537374155546696),(738,70730204092622452745166912),(739,7261360160768999016160686343028808),(741,986394433817034909),(743,1134992874849968189),(745,1135039060378517592),(746,6174736416),(755,413),(756,1837523629790265373),(758,432),(760,420),(763,164713947582120949846141235124074658938912),(764,416),(765,424),(767,481935743771099215),(778,563016481593196636),(782,1139531115805499549),(783,17594266632214),(784,544997684231733304),(785,62128313196576),(788,1012721392360838498943123038222),(791,23575307942155871548686342),(794,2535600812172100020686518409756689),(795,15089887040847405711394),(796,309515236398254127075517857826),(797,1693419988129865753),(798,409868250168680467),(799,3514655),(800,3547451),(801,5906235424),(805,132505044336841),(808,517946946456313882),(815,864774695365640216),(816,896306371617738378730550288463),(817,517972787932479526),(821,20771641865699893555423531057457561634),(822,131954281152545),(828,3350823),(829,30225285546889652440727562),(830,63779392733266),(831,114852565094406983399596124),(833,3350827),(840,990912328639144083),(842,3449143),(844,3547447),(845,1135039055613591608),(846,227),(848,6174670880),(851,1139531664017686696),(854,35738154827808),(855,80273610948638),(859,3547457),(861,50033148035101),(863,7342497225312352008643820904333318),(865,12550758539),(866,11342585991),(875,3481935),(876,3514703),(886,3514715),(893,1711436585663037469),(894,3514721),(895,16443400371),(899,129207784136843),(900,3449191),(901,11806479223652350337056),(902,307042983687456028022492430370),(907,517972787932512298),(908,3481963),(909,35738154696734),(920,563012081130143773),(921,76473413581729104179716268),(922,50032946708506),(923,11806208971389213605905),(928,9334921798841869369497),(931,139102986379445),(933,13892722831),(934,68725584363552),(943,12987435652987310800928),(945,106394770266998495654314016),(946,1441235448004739104),(947,48383880593438),(968,102816485294234),(972,1080977170467880992),(1001,517946396431958042),(1006,1630361895557537869),(1017,986391685037899933),(1038,11806461178465904492561),(1045,1053944579131539622),(1046,71032730812578761746538634),(1052,409845160357371918),(1065,58830449360938),(1077,8043298389475321307178),(1080,13893066891),(1088,9298086840444423700512),(1097,63779392602162),(1122,1135026958233763870),(1134,896334482500707629042877595690),(1141,13872514559911175979064),(1146,196819561537571),(1148,517973337956999210),(1150,10201383001),(1152,131951596798041),(1160,131951597060126),(1162,1058466322848489614),(1164,8634004031248475471914),(1168,108203325485551235583762470),(1171,131951059845201),(1172,131951059673118),(1175,3481959),(1177,113811198886033),(1184,3547423),(1186,986402131606364295),(1190,174),(1192,9298086821201158496334),(1194,124523824041323385426673696),(1195,11437526296992653131814),(1205,1139543212648317130),(1206,851266649557827642),(1207,103366643761299),(1208,1139513522008596634),(1218,1139531116141191322),(1225,1585329197147226129),(1238,12886147129),(1239,1053905541636317214),(1243,10551947455322220896270),(1247,1135039612953395368),(1251,16175014089),(1254,3449203),(1255,8634058125027579117706),(1261,8634062630277010899082),(1262,986402131404865678),(1265,1053947873639292992),(1270,128650578780214),(1274,12953493664),(1276,1085495067438309519),(1277,138546317778974),(1278,1053947873034969143),(1281,123616834470152191827386402),(1284,1058466322915647686),(1285,12885368862),(1290,120410080764051),(1294,113811198910599),(1298,1630433368712503394),(1301,13356005721448725102666),(1307,1139516821147631786),(1312,16443138194),(1314,1657386792527921231),(1315,623992811276126011666770133146),(1316,1585333594590093344),(1318,98416425255046),(1321,123617277192009961460531234),(1326,1058466322915647623),(1334,13208413754460270772294),(1338,13651113095330943262802),(1341,30226244894692669781499910),(1344,1630361895557636173),(1347,869297544366366874),(1353,544971292731113504),(1354,11437499272096421175334),(1359,12953321533),(1362,13651725653608265285682),(1363,13651113095330943262770),(1364,129207784546474),(1366,9298240006267967611082),(1367,9298140903427403153440),(1373,111230473644551600941629470),(1375,106114214731921),(1381,139104060408020),(1389,1711436585662898236),(1390,106115221397649),(1392,1585335794216992797),(1397,1139543211708735677),(1398,262473514573395310948597170186),(1402,11806479192865622130720),(1404,103366643843242),(1406,139101174235293),(1408,9335137998015014060238),(1416,76473413397078220452782240),(1421,9335115471769533120691),(1422,103366643802282),(1423,139104060145844),(1426,1135039612953886892),(1427,986399381686542483),(1428,12953493683),(1432,16980517037),(1433,138553096110173),(1434,85772108242972),(1439,846779546699251858),(1441,51989713904173907562283144),(1442,9335151511563211866284),(1443,1139513522210095274),(1447,9335133493863080468652),(1450,788223404620783751),(1456,1053944579802652841),(1457,13577348635934797389872),(1459,1139531114798727325),(1460,139101174456504),(1469,9298239962829606625341),(1479,1135022565288525917),(1480,131955220422710),(1481,9335137989217175961781),(1482,13356040359),(1483,129204361732238),(1487,13208386729564038815782),(1498,247604330274300416515931127814),(1501,98967590600824),(1503,527418073891008798754985894024),(1504,129205234262191),(1505,981870491076845706),(1509,1062978719843836079),(1511,1135039055613829232),(1512,30225396254380090508771338),(1513,68727329415222),(1516,990912328102273181),(1517,139102986346675),(1519,120410617364555),(1520,986391134476779675),(1521,106115557187614),(1522,11437499272096421175318),(1523,1139513522210095258),(1531,66526628151328),(1535,85768014356507),(1536,1053947873706115122),(1543,94018513068170),(1545,9298244509318241542319),(1547,1058470171944280203),(1555,12987070839973459787793),(1560,113811198886023),(1562,35738154893343),(1569,9335137971074227364009),(1570,13872496542763753201720),(1574,85766269509660),(1575,138553095815261),(1577,76169411027718040785748122),(1579,986394433816969373),(1580,6789090952341407989849),(1583,9298023770806375309376),(1585,79169199742992),(1586,132505111437481),(1590,1360014),(1598,896344759624742151614636867626),(1599,113262583201849),(1603,594245071879327059109264850984),(1607,981890282352779328),(1608,12765628834200219279389),(1620,106115422724249),(1621,1080977173152145472),(1626,138548666663001),(1627,138548935065693),(1630,9298240005716868702286),(1637,9298212923639857995875),(1638,9298140877040802046033),(1640,119857236893723),(1641,1392782),(1642,13208765039629923311714),(1651,1139531116342124698),(1654,12885884961),(1656,109412029908202684592807978),(1659,13651540937845836177511),(1671,131955220422686),(1676,842269348123074694),(1678,10551893430268634284049),(1680,4868077920219114775741760677445672),(1684,10551893412126692392977),(1700,1392806),(1702,1053908291220725859),(1707,1288114707726852110),(1713,106115422724241),(1714,132506990534801),(1716,1058466323049865370),(1719,1585335794418778144),(1724,14161445043),(1725,1585329197415661585),(1728,113259563843727),(1730,7343088965789655503642497999257626),(1737,68724845707293),(1741,8855279414832968810608),(1746,129205167079578),(1757,12550774955),(1758,986392234793754779),(1760,62871226872326287545958535),(1761,13892706439),(1764,139104395944141),(1768,131954281152569),(1769,1237127),(1774,7748434236364347834515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2419808 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x111420881a912d9 0xca4237833b10be 0x187c08a817f0c7e 0x71c1478293067e) (w 0x42cd8075045a 0x5441f85f10d2a 0x112000c019005a 0x217469487750332)) (q (w 0xa3c14983450002 0x18fc41f822d038e 0x1d42f8869502fe 0x253400a802d0b36) (w 0x133a000c01502aa 0x78c22f40158116 0x8b45cb834513ea 0x7e200cc94d0116))) (q (q (w 0x541a18b6104ea 0x644a683450116 0x297422386ae802b 0x12d425d86a10822) (w 0xee400080611ad2 0x7b434e855c8033 0xb61dc87d90fa6 0x400c811500ae)) (q (w 0x10442d289288033 0x12ec2a686a10abe 0x10e425c84b30732 0x2442f889cd0b72) (w 0x26bc3f340358bf2 0x43ec824b006a 0x13843c64035822a 0x27ec17c863b0f5a)))) (q (q (q (w 0xda022c7f10fde 0x5400c8057006a 0x6654f8650802b 0x43ec801500ae) (w 0x1f6457e8044802b 0x1d0c00c8cd10002 0x15c00087d90bce 0x309c3f84015802a)) (q (w 0x663f0876d0fd6 0x7142bb838b1411 0x310c1a040358132 0x11e102834513ea) (w 0x5600080150fad 0x1f8c2f780bd0fdd 0x179c3a1804480b7 0x16c00087d9008b))) (q (q (w 0x1f7c3f387eb1a1e 0x5402dc5470002 0x11e598804680bb 0x18ec3d680530f19) (w 0x1d0c3f789fb05f2 0x1f64029c7f10bce 0x17434e80470002 0x17668788c4808f)) (q (w 0xbec2e085650c6d 0x2a042da8453148a 0x224297803d0afe 0x1fbc12589af0c46) (w 0x1f643ef87e70fd6 0x5fc37e87e30fa2 0x273438485e70e4e 0x17e2fc80910be2))))) (q (q (q (q (w 0x22744528951154d 0xdc000805e80c3 0x253200ac047002a 0x1f640298b31012e) (w 0x15c00a80470002 0x11e0d48846802b 0x5600a80010fad 0x425a81150059)) (q (w 0x1d2c3b6402d8772 0x12ec0828d7b122a 0x40bf86fd005a 0xb434e8aac80a7) (w 0x43f580530772 0x1e3404187ee805b 0xe5a029c1950636 0x130c49485d50332))) (q (q (w 0x402987ad0d76 0x14421d8aec80a7 0x5243e98735083e 0x1eb45ff86bb023e) (w 0x1460bf86ed0fc6 0x1440cb80530031 0xfb400a817f0dfa 0x1f843f587d90a8e)) (q (w 0x171a00cc02d0002 0x132c3f389af0a5e 0x1eb46bd899308a6 0xfb40cc81950eda) (w 0x1c240bf86fd0fc6 0x43f5803d0be2 0xa8431087e6805b 0x1fbc016878d072e)))) (q (q (q (w 0x5400c80010fd6 0xda016c05b0033 0x400c802d00be 0x33c10f401980ae) (w 0x92c34e855903da 0x17b432080570aee 0xb600c80010fb2 0x3e3d6800f0119)) (q (w 0x179c3a887f1032e 0x104401487de80a3 0x147c3b3818d0976 0x5fc37e83970b02) (w 0xb4028876d0f1a 0x400a80190fb2 0xa40ca800e8053 0xb42f387510fe2))) (q (q (w 0x400a80190fb2 0x2e7c2ef8a94801f 0x25342da882b038e 0x1f9c3ec89af0496) (w 0x273438485ed0d32 0x459887ef0be2 0x64007803700ae 0x1f640228056801f)) (q (w 0x214a007c001001e 0x27342dc843917be 0x6343de40158be2 0x663c5876b166a) (w 0x6465a84cd0ebd 0x39c1a740299102 0x1a644d7824b17ca 0x17c44e687090bda)))))) (q (q (q (q (q (w 0x116499894c805b 0x2532028cb111299 0x2d544a64053963a 0x17e416894c80b7) (w 0x2532031c35d1299 0x2f844a6406983a2 0x1be60b894c80db 0x2532038cd191299)) (q (w 0x11944a64079828e 0x2165e5894c80fb 0x2532045cbc11299 0x36f44a6408d9826) (w 0x2564a2894c8127 0x253204bca1d1299 0x291c4a64099835a 0x2c6618894c8153))) (q (q (w 0x253205ec2671299 0x5e44a6401f803e 0x31619d894c8187 0x2532067c1871299) (w 0x20ac4a640d183ce 0x3a607a894c81cf 0x3a040c0811299 0x600087d70006)) (q (w 0xa6c11982690365 0x3ec25b80d90062 0xc23f84850672 0x179c31086b10e86) (w 0x43ed87e30fa2 0x282c2f787eb0a5e 0x400e87ef0fce 0xf243d6400f8a8e)))) (q (q (q (w 0x35943f081910442 0xc62bb87db006a 0x2c043e9811502c1 0x15641cc81ed0062) (w 0x1fbc3ec869d12d6 0x3c2bb8001003a 0xc238400f80ae 0x282c00787f105c2)) (q (w 0x400e87d90fb6 0x8cc16d80ae801f 0x2a4c23887430472 0x16d2018c29d0bce) (w 0xb201ac5170a22 0x38c3f5847d0a5e 0x1fbc3f387d91416 0xb60078001003a))) (q (q (w 0x2be20883990815 0x2342016c0030059 0x236c46f889f04a6 0x38e2f387270dee) (w 0x1fba060c0c111a5 0x3ae2f386b101b2 0x21cc43a866110f9 0x3b643d888510fe)) (q (w 0x3ce000801d0fb1 0x1f443f1852f0061 0x3cc3ed87e70fde 0x400e802d0bde) (w 0xb400e87ea805b 0x743ed402d8002 0xc01640318002 0x28457a87f0805b))))) (q (q (q (q (w 0x3cc2f386b10fb6 0x400e800f005a 0x71c073402d8006 0xca050c00f12ae) (w 0x206c46b850903c2 0x3ac16e80a111be 0x7459885ef0b1e 0x17b434c80310002)) (q (w 0xd42fc80910e12 0x3cc12585f1139a 0x15c001802d001e 0x220c62f8c00801f) (w 0x250403b80d2805b 0x7408540338bda 0x743ec800f0002 0x1f5c00180310002))) (q (q (w 0x28aa000c001003a 0x21fc43e888513c6 0x762b48c86801f 0x2018c04710ad) (w 0x355c3574047856e 0x168203bc001073a 0xc03b896f0c06 0x1bc042805500ea)) (q (w 0x1be00082010d3a 0x1403bc06d0739 0x1a74100825d00de 0x1be2f689410002) (w 0x41dc869d01a9 0xc1c6dd8732810b 0x29045a240918002 0xc3c51b896f0143)))) (q (q (q (w 0x34e00083070122 0x101c208807f0c85 0x14bc1cc835f007e 0x278c1a58319007a) (w 0x220c43b887f10f6 0x24bc2f3872710fa 0x1fe1f685fb0e32 0xd1c26e8bdb086d)) (q (w 0x1e0206ac0010622 0x4441cc89270e2e 0x1a846bd8411080e 0x161c20c8acb0976) (w 0x179c37b898506b6 0x12ac56540e78002 0x370c04a840f0b0e 0x10dc0d585d106e2))) (q (q (w 0x36ec1658137168a 0x1c3204ac0010d86 0xbc442983cf05da 0x3042bf88f901b2) (w 0x234c47287c911b6 0x179c35888511026 0x39c075c5fb125e 0x36ec2f780d5012a)) (q (w 0x1bc06981ed00fe 0x161c30740958002 0x137467389850dfe 0x409a8311068e) (w 0xfcc31485e881cf 0xc6452480f38112 0x278c1a588730f72 0x1ffc43b887f0fb6))))))) (q (q (q (q (q (q (w 0x179c37b88831082 0x17ec49785ed1282 0x22463f847081eb 0x2b2c16984bb05b2) (w 0x23e400a855f047e 0x42f386f70a12 0x3e60ff808881ef 0x227454980d91492)) (q (w 0x213446b88b90f8a 0xd6c21c815d01ee 0x179c37b86b113b6 0xe207bc5f1139a) (w 0x13643cc8c0f0202 0x10e4565827d0976 0x214c2d9855f0732 0x17c44e6850911f2))) (q (q (w 0x8cc0a940fd83da 0x2a4c07d861f009e 0x235c40588b9113a 0x96c07e884d0fce) (w 0x6ac2dd85d1017e 0x4dc5a78b45086e 0x1ac407b81150596 0x1b5c2f689410bce)) (q (w 0x7b406a80eb0bf6 0x35407a80010bde 0x2fe2f780e303da 0x137467380651635) (w 0x4d4188861d068e 0x3e454940658002 0x34c04a80be81ab 0x43618dbb00de)))) (q (q (q (w 0xc7c0738064812b 0x25603780d3012a 0x120c36680750c51 0x6c01e892106ce) (w 0x21ec4f187b90632 0x21043ff887f0fb6 0x24bc2f6894110fa 0x120a05fc31f0bf6)) (q (w 0x213c3b989210e96 0x374414e8157109a 0x179c35880bf0192 0x34c18f85fb125e) (w 0x39e00080c307da 0x17a410a868303e5 0x14bc044816d0a02 0x3d43dc804f007a))) (q (q (w 0x1f6c43d88731956 0x1bdc441887710fe 0x17b44a085e70e4e 0x11c18f85fb0dae) (w 0x8e41518bb481eb 0xb64356847101b2 0x14542b2830b15f2 0x42f386b10abe)) (q (w 0x226463f85f681ef 0x14045b18a450472 0x23d401f802101ee 0x1c9c297892114da) (w 0x17ec38c892f0bce 0x2d1c5dd403f8a12 0x1e1c25d805b0a36 0x4dc68e808901d2))))) (q (q (q (q (w 0x2f445287ef022a 0x36202dc001061e 0x22e43e2889d01aa 0xf401f884d1016) (w 0x179c37b86b100b6 0x45b385ed1282 0xbc423f812e807f 0x3642bf8a490136)) (q (w 0x23943e48dd10182 0x204c46088a111a6 0x1bdc358803f10a2 0x3d42fd892f0bce) (w 0x2d9c18f85ef01c6 0x1fdc501403f8002 0xa7415189550bd2 0xfa02dc5e7007a))) (q (q (w 0x34c04a8b6701ce 0x2f6201fc00100de 0x18542a884bb0732 0x142446b88d90ac2) (w 0x172c11f8aa5002a 0x27342fd8719026a 0x6aa04ac0010be2 0xd7c2078a151b86)) (q (w 0x14244298a6d0732 0x1b0c0f685fb125e 0x158405940d58002 0x23b2059c0d511b2) (w 0x2cc074c8d701ba 0xcbc69040b383da 0x15fc12185670ad2 0x2a9447c8bcf15c2)))) (q (q (q (w 0x234c47288e70182 0x2540ed80b310a2 0x179c3a186f7006e 0x17c44e685fb125e) (w 0x27f447540b383da 0x213c46f88e10602 0x19fa07bc5e70e86 0x3ec06c803d0c72)) (q (w 0x213440588b911b2 0x1d4435880e901aa 0x321a06ac1ed0bce 0x1c2c2bf82f30ace) (w 0x36423f848511f2 0x234c47288e70182 0x3dc06a88510ba6 0x179c35880b300fe))) (q (q (w 0x2ce0f685fb125e 0x2ca005c1770015 0x207c07940b38006 0x29b428a88570fe2) (w 0x23e406e8c7d10a6 0x25042f386f70a12 0x17ec38c892f0bda 0x1cc444e40d5807a)) (q (w 0x3e606a80f391b2 0x364c42983f10c51 0x1fac47380c10436 0x214440988c11142) (w 0x25042f386f701f2 0x3a447240f98bda 0x2e005818881d3 0x2540ed80e901f2)))))) (q (q (q (q (q (w 0x405981ed006e 0x2ec1448014812b 0x236414e85091242 0x215c3f888a7110a) (w 0x11c2fd892f092a 0x22e407d8638802b 0x19fc2ce884d10f6 0x1ac401e801501ba)) (q (w 0x19f200ac5e70ea2 0x57400a80c1179e 0x76c09a89db0872 0x3a42f889cd01f2) (w 0x254001800101ee 0x40f686c30166 0x2560e38d48802b 0x1fcc0ed40b39242))) (q (q (w 0x16f42ce86fb05b2 0x30c05988d90ac2 0x2b403b40bb8002 0x24bc2f387510176) (w 0x203bc0010bf6 0x13425440bb98ae 0x1d40b4859b016a 0x71c010820b0452)) (q (w 0x24845368abb045e 0x179c39385090a5e 0x17ec49785ed1282 0x8607c80f3008e) (w 0x72005c00b0001 0x15fc12186fb08fe 0x2f3c0af8a4915c2 0x234c47380c1154a)))) (q (q (q (w 0x1bdc01088511142 0x17ec49785e70ea2 0x22200ec5f1139a 0x7445288e5196e) (w 0x1dc05d81db0016 0x542f386f7006e 0x215a005c06f007e 0x862ce80d701b2)) (q (w 0x2fc0e389210b9d 0xb444b781350132 0x1ac401082d905aa 0x3dc2fd892f0bce) (w 0x1bc00a80c307da 0x401f800b0006 0x21fc6e880c8809b 0x179c3588003009a))) (q (q (w 0xfc005806f002a 0x13c33d404d8002 0x215c3f880d501f6 0x18417882f50b9e) (w 0x96c0ed80f5006a 0xb4457c8135047e 0x1ac401082d905aa 0x1b5c2f689410bce)) (q (w 0x542f889cd0bf6 0xc000804701ee 0x4d439881da80ef 0x2f467688a511da) (w 0x1de000801500ee 0x3641ce813516f5 0x2b443f88e50cda 0x2c026807710a2))))) (q (q (q (q (w 0x179c358803f002a 0x276a005c00100de 0x1e4416b80091af2 0x95400040158002) (w 0x1361848000807f 0x2037c2010001 0x4d40004077826e 0x2b616680008133)) (q (w 0x205ac3050001 0xb5400040bb85a2 0x3561698000817f 0x206bc3110001) (w 0xb3c00040f385ae 0x3fe02381f281fb 0x2080cdbb0001 0xc1c00041038d86))) (q (q (w 0x41e1648000820b 0x2084c2cb0001 0x1434000410b8e82 0x44e34880008223) (w 0x208bc96f0001 0x81c00040098012 0x46e02384a88233 0x208fcb690001)) (q (w 0x14c000405180a2 0x48659f800080a7 0x19ea02fc05f0001 0x11c5e84125808e) (w 0x18e0318000824f 0x2094cb270001 0x2f9c000412b97c6 0x1b60368000825b)))) (q (q (q (w 0x2098c04705f9 0x324000407180e2 0x4ce62980008193 0x209ac38f0001) (w 0x3694000413795f2 0x4ee6b180008273 0x209fca870001 0x366c000407d80fa)) (q (w 0x2ae05580008283 0x2045c08b0001 0x154000408d811a 0x50e2d0800080ab) (w 0x2049c0930001 0x52c0004147873a 0x52e18780008293 0x20a6cca90001))) (q (q (w 0x21c40004027804e 0x55612e800082a7 0x2054c0a90001 0x2f4000409f813e) (w 0x5663c88000817b 0x200fc01f0001 0x137c00040c38186 0x57e1c4800082b7)) (q (w 0x1afa068c0d10001 0x25c40004161808e 0x4e023801282c7 0x16e2000c37f0001) (w 0x3bc05b80b913da 0x2e0058056808f 0x2c940cd81930b15 0x41409f8063019e)))))))) (q (q (q (q (q (q (q (w 0x18e06a815f01a2 0x319205bcaeb0285 0x340a182650856 0x2e60ad815f009a) (w 0x197c23884891105 0x2e3c6ee85d5135a 0x2e4099827b088e 0x3540ad80b705b2)) (q (w 0x1bc005815b00c6 0x12cc20883b280c7 0x1ac1b88441081a 0x370c1b689dd075e) (w 0x18e0058063016f 0x37241e18aeb0969 0x1aa05cc10300de 0x2342a1839b08ce))) (q (q (w 0x276c220804d0726 0x35405c810300de 0x1bc4df404d82be 0x10cc0118c5880d7) (w 0x1a46e988810052 0x6ec362832701ca 0x6ac05c804d00d6 0x179c37b84470882)) (q (w 0x57c06a806313b6 0x8e03781030016 0xdb40038b93137d 0x2c0af8dc3012e) (w 0x271c2308746800f 0xa61b7833f1ba6 0x13c42af834d0eed 0x21f43ed88730a9e)))) (q (q (q (w 0x13603781ed13c6 0x1ec631844f1b81 0xcd40b48c7f00ea 0x25042f386b10e36) (w 0x109c3b440638bda 0x131c097873703be 0x2d0c10880190ebe 0x14444f6819d0eca)) (q (w 0x9fc0ae85b3021e 0x18243a384390b76 0x118423d80251232 0x374c4e38c6d0abe) (w 0x1bdc35881ed0722 0xdd42f889cd0bce 0x1c64026806306de 0xa42f689410bf6))) (q (q (w 0x37240398b9306ae 0x1bc084800702be 0x26408180770356 0x1fa200cc00b022a) (w 0x5a42dd87e714ea 0x11ec03a86090872 0x374c4e3801908c2 0x17b44a08b9306de)) (q (w 0x1dc0d585f1139a 0x1bc08a81090206 0x23e43f440198016 0x157c03a81690fce) (w 0x641c98b1f00d2 0x17b44a081ed02be 0x42408180770356 0x1fa200cc06f022a))))) (q (q (q (q (w 0x11ec3f389fb19ee 0x1d4015847d02d2 0x1b140348dd31102 0x17c44e685ed1282) (w 0x2c0af8019137e 0x40c03b81ab000e 0x1bc08a81090132 0x312003c0570046)) (q (w 0xfa423d840507fe 0x334094811313b6 0x40c005815b149a 0x1bc0038107015a) (w 0x1c05680b70033 0x21c05340238016 0x1a840ce875f0822 0x11e403984bb0072))) (q (q (w 0x1a9c6e48b9308e6 0x6ec083812100ca 0x276c12c82711652 0x1bdc0568103000a) (w 0x235a012c06f0bce 0x332c46c40299a9a 0x16e401280290b7a 0x10e42f88893139a)) (q (w 0x57c00c802313b6 0x8fc081806f0016 0x1e02b8007015a 0x6605d809301e5) (w 0x27426b807d0151 0x33408985a7089e 0x1b402a81471b02 0x1a7405580790032)))) (q (q (q (w 0x214003800b02be 0x12e403c89f88033 0x5407980cd19a6 0x1c005806d028e) (w 0x1e92003c0030032 0x24444d6813d094e 0x6f423e80110146 0x35e4063819108f6)) (q (w 0x1d43a5823f080a 0x15740ac81470232 0x2aa404f80550272 0x292005c69d00de) (w 0x164047846d07c2 0x1d2c607803b177e 0xcd40868293135a 0x4b416c80eb026a))) (q (q (w 0x242f780d502c6 0x4040f685ed0d6e 0x5601f84368023 0x1fc0808011020e) (w 0x1c00581ed01a6 0xbc4e7401182b6 0x4200ccdc30162 0x2c00480190006)) (q (w 0x540ad4011800e 0x35c07340158202 0x2e0058011017e 0x105c044805b1169) (w 0x313463f8c910432 0x35c38d833501d6 0x1bdc2f686b705b2 0x5fc37685e70e4e)))))) (q (q (q (q (q (w 0x1c642f780e311ba 0x5406a40118bf6 0x17c06981ed0022 0x1c00580090d3a) (w 0x5400280a0802b 0x7b400880d50202 0x2434e805f01a6 0x1600180070016)) (q (w 0x31fc151804f0249 0xcdc19a820b1ba2 0x38c00880f50e36 0x8fc0ea831f006a) (w 0x52c00682d901ae 0x56405f80f3028e 0x27340698005017a 0x17c435b89410db2))) (q (q (w 0x2c02f85ed02fe 0x1a7400385ef0012 0x121423f811c800b 0x175440f88b7119a) (w 0x2d459981db09e6 0x179c3a882d90256 0x23f406e8cb48013 0xa4c56e8ccc8017)) (q (w 0x2c34d86430baa 0x1e22006c0e90482 0x19fc6bd800b157e 0xe4c0068b330baa) (w 0x1bdc00c815b007e 0x40c08085e70ea2 0x2a940f6803701d2 0x17c44e680d5047e)))) (q (q (q (w 0x3a4004869d02aa 0x5540f68007006e 0x36442840098d3a 0x255c426400d8042) (w 0x19fc3c440119242 0x71c02280158a7a 0x8fc55281570022 0x3a400682d901aa)) (q (w 0x1adc00480f700fe 0x179c3a885ed0d32 0x17c44e685fb125e 0x140aa81ed000e) (w 0xac41c940098d3a 0x2c4804021855e 0x3a4149869b0042 0x40401b833f03da))) (q (q (w 0x2362005c69d02aa 0x19aa010c8ad0a42 0x90c25b847f0fba 0x174c06088e70352) (w 0x21445e78dd1154a 0x1d0c40988d31162 0x27342fd87190bce 0x1adc07b800d0be2)) (q (w 0xc00440238bda 0x9b467888d88013 0x21ac23f83d90ac2 0x1843118089007a) (w 0x179c37b8aa5006a 0x17c44e685fb0e32 0x4ec3b1402581d2 0x3e4015c1db029a))))) (q (q (q (q (w 0x1a740aa85e70dee 0x55401b800301d2 0x3ec098402f8d3a 0x6942b0856510ae) (w 0x34011802504be 0x3b42f686b701f2 0x145407485fb0e32 0xc01ac0f704de)) (q (w 0x5540f68009005e 0x26003869d000a 0x3f2010c0b30041 0x239c56d823f05b2) (w 0x844588bcf154a 0x2f434e8155006e 0x1d2c2418010805f 0x55c07e8015047e))) (q (q (w 0x1adc006802305b2 0x179c3a885ed0d32 0x3dc05e85fb125e 0xf2a00ac69d02aa) (w 0x21d400788850a96 0x2f438c801500fe 0x17c44e6802f01ee 0x179c3a885fb125e)) (q (w 0x3e001869d02aa 0x179c37b801d0055 0x2f434e8155002b 0x1a740aa80370006) (w 0x254008401d801e 0x8c16c80fd047e 0x17b434c86b7001a 0x1c6407680bd125e)))) (q (q (q (w 0x1a740aa80f70bf6 0x24007801d0006 0x18ba002c007000a 0x128c30f804b01de) (w 0x6c1918d7b136e 0x1f6c43d8c8f0f72 0x250442088750ffe 0x1bb42f386f70bda)) (q (w 0x444109400982fe 0x1fdc42488470f6a 0x35c00480d90e36 0x17b435b85ef05b2) (w 0x1f3426182128013 0x206c46482d901ae 0x160028056801b 0x323c06c8111108d))) (q (q (w 0xb6406b80090112 0x179c37b85ed0d6e 0x214406c887e8013 0xb642f680090d6e) (w 0x3e5c880308013 0x2e5462280450efd 0x10dc5a281bb0b76 0x56c5e180cb08f6)) (q (w 0x129c23e801900e2 0x4240808153053a 0x1bc2f381570e86 0x29b400b80428023) (w 0x211c4f681690c3e 0x25043fb87d7109a 0x442fd892f0bda 0x1bc2f3811502ae))))))) (q (q (q (q (q (q (w 0x3ac00c81408023 0x1bc0f681530022 0xd7c33140118bde 0x237c30f89cf0002) (w 0x1fbc00f88d710aa 0x1c069807f0022 0x2b40f68153022a 0x273a000c06f000a)) (q (w 0x36c03a850919aa 0x24bc2f6894102d2 0x27ec0a840118bf6 0x5c0a98010802f) (w 0x1fc07480230023 0x1c000800b01ee 0x1408481ed022a 0x6001805700de))) (q (q (w 0x41409b814900a1 0x30c004808a8017 0x1a740aa855d0016 0x3c42268a7a8017) (w 0x16cc144852b0e9a 0x239c30f8735065e 0x21445e78aa50182 0x230446987eb1162)) (q (w 0x45401b80d30042 0x179c3a180c307da 0x17c44e685fb125e 0x1c00280010016) (w 0x30c0048052802f 0x44011887e8033 0x2c00b801901ee 0x30c0028115000e)))) (q (q (q (w 0x600180570002 0xa246c289211161 0x3e465e802501b6 0x3a4007826f0c3e) (w 0x454048803700ba 0x24bc0bf86ed000a 0x400385fb0e32 0x2112005c06f03da)) (q (w 0x46426884719e2 0x2fdc2dd84bb0c19 0x1d0c2c98595096e 0x228200bc55f0bce) (w 0x6646988b119e2 0x5e549829d002d 0x235c4528cf11169 0x23740088019002e))) (q (q (w 0xd42f780e304de 0x7b403781090016 0x1c2fd8719000a 0x1c1c02f400b8002) (w 0x22946278088802f 0xdc069801511ca 0x5c00585e70dee 0x1c00280010d3a)) (q (w 0x45c05080ba802b 0x582004c14b0012 0x187c078804f008e 0x21544528029116a) (w 0x38c00488e50fde 0x17b44a081150bde 0x17ec38c817f0db2 0x5c00585f1139a))))) (q (q (q (q (w 0x1c00280010d3a 0x83419b4009802a 0x124023811b0416 0x3b430f816901e2) (w 0x2402e800f006a 0x1c644e68017002a 0x17ec2f886b71282 0x454003869d0bda)) (q (w 0xc02b8001000a 0x1631e81608003 0x1e402a83c10b4d 0x4037869d0aba) (w 0x4c3d04009800e 0x235c40588b9115a 0x23e40a2884d0fce 0x42c2af81ed0336))) (q (q (w 0x47c1c880530526 0x3440828057006e 0x4004815f000e 0x7b40dc83908017) (w 0x1adc61a80c905b2 0x22bc43a85ed053a 0x323a007c8b5115a 0x10442728bf701ae)) (q (w 0xe642af864b0b4a 0x21ec43e834b11f2 0x18dc12183da8027 0xe7c11b82fb0cf2) (w 0x14fc2a888b90efe 0x11fc1c8855f11f2 0xb6410884850082 0x30d404d86990e32)))) (q (q (q (w 0xa742f685fb1526 0x7b400780810026 0x157c272840a8027 0x3442988f90732) (w 0x220c01488df078a 0x7b4009801f11ae 0x12b2006c00f02a6 0x250402985ef0646)) (q (w 0x6fc06440138bda 0x340618013053a 0x4445fb400d801e 0x192c2d2841109ca) (w 0x153c2a9855f0732 0x1ab2009c5fb0e32 0xa8c09281270462 0x207400981ed0192))) (q (q (w 0x1dcc01985ed0d6e 0x215442389ed1082 0x2040068849109e 0x3245128390801b) (w 0x1c6c35b871905b2 0x1f6c4d785ed0bf6 0x343f387e91416 0x24040800b000e)) (q (w 0x1f3a006c0570002 0x207c45b88cd023a 0x1754279848508fe 0xb6405a801f1666) (w 0x1344592833f0b16 0x179c3a889bf006e 0xcbc2e18bf68027 0x16f440e863514a6)))))) (q (q (q (q (q (w 0x1dec54980d90a12 0x22b445788b710ea 0x1adc45a88051152 0x24bc2f387430bda) (w 0x159c03340158bf6 0x90c242847f0ad2 0x221455788f90afe 0x21ec43e89e3005a)) (q (w 0x17ec49788770ffe 0x20e440f8130802f 0x1d428b85bd04d2 0x14b42c581d5096e) (w 0x3641088b25137e 0x49200cc29d1526 0x90c1e580330ad2 0x22143bb80170afe))) (q (q (w 0x21ec43e89e3005a 0x542fd892f10ee 0x1d0c2f686b70032 0x57c04080150bce) (w 0x6a40578852802f 0x23b401488df03da 0x5400b801f0186 0x560af80810026)) (q (w 0xbec00bc1eb0fb5 0x9c2bf832f08fe 0x26bc6b785050ace 0x1f842aa87f113f6) (w 0x1f8c3f387ef0fd2 0x1d0c3a8892f0fa2 0x179c2fd80150dee 0x1c004800d0002)))) (q (q (q (w 0x1c2c40e8636802b 0x121423f82fb0d6e 0x10742f688410ad2 0x4c1e5874d0352) (w 0x215442388570ee6 0x1fdc42487d7109e 0x40af8081002a 0x15c0038009001a)) (q (w 0x5bc0688190801b 0x240008081001a 0x20c0cc879a801b 0x21d406881050016) (w 0x240038847116a 0x7b4137400b8002 0xdc1c880530abe 0x83c08d4015820a))) (q (q (w 0x33c41a481230c7a 0x21f44f183a10b8a 0x2c420887310f6 0x17ec38c85ed1282) (w 0x2e004800d000e 0x26a007c00f108d 0x157c13788df0082 0x32416c81ed0722)) (q (w 0x6e2f686b7186a 0xd2409180290009 0x31fc14e89fd0742 0x1c642f689410036) (w 0x14a002c00f0bf6 0x32440f687b501ae 0x1442788450022 0x400a800b001e))))) (q (q (q (q (w 0x17ec38c817f0dda 0x16004800d000e 0x83c38f80e101bd 0xe84243854d029e) (w 0x1f7c4d78cf11492 0x1f9c3f787e90fc2 0x1bdc38c80050fc6 0x163c00385e70bf6)) (q (w 0x17bc004800d0002 0x9340fb400580ae 0xb410d81230692 0x21cc43b88750ffe) (w 0x250444288831082 0x2e2f386f70bda 0x142410d857f14a5 0x22b445788b701b2))) (q (q (w 0x225c45a88051152 0x1bdc2f686b7108e 0x3e2fd892f0bce 0x17b435b815f0031) (w 0x58200ac5e70e86 0x17fc0918349087a 0x313c45288df0052 0x1c642f68941002a)) (q (w 0x3fa00ac00f0bf6 0x86c273820d0d06 0x215c5e980110692 0x21244278855108a) (w 0x4c005800f002a 0x1bdc2f6894102be 0x2e2fd87190bce 0x9c10d857f002d)))) (q (q (w 0x1f843f887df135e 0x1f443f187e70fde 0x1bdc000800b0fae 0x142fd892f0bce) (w 0x15c004800d000e 0x6 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h31 h48 h55 h59 h61 h79 h88 h95 h97 h107 h112 h119 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2419808 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3988,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1064,Z1988,Z3222⟩,⟨⟨(R Z323 u23 23),(R Z4076 u121 121),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1337,(R u48 Z2236 48),Z3524⟩,⟨Z594,Z1527,(R u48 Z2458 48),Z3764⟩,⟨(R u48 Z786 48),(R u34 Z1812 34),Z2789,Z3913⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4016,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),(R u48 Z2029 48),(R u63 Z3271 63)⟩,⟨⟨(R Z400 u88 88),Z4110,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1404,(R Z2299 u61 61),Z3593⟩,⟨Z630,Z1547,Z2597,Z3816⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,(R (R Z2906 u119 119) u128 128),(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4035 u91 91),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1236,(R u107 Z2091 107),Z3339⟩,⟨⟨(R u65 Z440 65),Z4145,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1469 u31 31) u61 61),(R u48 Z2332 48),Z3637⟩,⟨(R Z668 u79 79),(R (R Z1655 u95 95) u128 128),Z2673,Z3854⟩,⟨(R u82 Z912 82),(R Z1900 u97 97),Z2969,Z3953⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4057,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1297 18),(R u98 Z2148 98),Z3463⟩,⟨⟨Z498,Z4161,Z498,Z498⟩,Z1504,Z2375,Z3703⟩,⟨Z725,Z1752,Z2755,Z3883⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),Z3087,(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4002,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1074,(R Z2007 u119 119),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z333,Z4083,Z333,Z333⟩,Z1355,(R u48 Z2242 48),Z3559⟩,⟨Z612,Z1532,Z2499,Z3787⟩,⟨(R u48 Z792 48),(R u98 Z1827 98),Z2802,Z3917⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4020 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1178 u88 88) u119 119),Z2041,Z3317⟩,⟨⟨(R Z404 u88 88),Z4125,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1413,Z2309,Z3598⟩,⟨Z634,Z1606,(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨(R u82 (R u65 Z859 65) 82),Z1874,(R (R Z2911 u88 88) u128 128),(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4042 u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1247,(R (R Z2115 u97 97) u121 121),Z3385⟩,⟨⟨(R u65 Z449 65),(R Z4149 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1478,(R u48 Z2343 48),Z3644⟩,⟨Z695,(R u34 (R u1 Z1663 1) 34),Z2707,Z3863⟩,⟨Z926,Z1905,Z2981,Z3957⟩⟩,⟨⟨⟨Z275,Z4061,Z275,Z275⟩,(R u18 Z1306 18),(R u98 Z2158 98),Z3489⟩,⟨⟨Z513,(R (R Z4165 u121 121) u124 124),Z513,Z513⟩,Z1509,(R u63 (R u48 Z2390 48) 63),Z3733⟩,⟨(R Z748 u31 31),(R Z1770 u43 43),Z2762,Z3895⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),(R Z3093 u59 59),(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4008,Z88,Z88⟩,(R u18 Z1087 18),Z2011,(R u63 Z3235 63)⟩,⟨⟨(R Z347 u79 79),Z4095,(R Z347 u79 79),(R Z347 u79 79)⟩,(R (R Z1367 u31 31) u59 59),(R u107 Z2258 107),Z3572⟩,⟨Z616,Z1536,(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨(R u48 Z797 48),(R u98 Z1837 98),Z2871,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z141,(R Z4027 u23 23),Z141,Z141⟩,Z1196,Z2053,Z3323⟩,⟨⟨(R u1 Z411 1),Z4129,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1437,(R Z2324 u111 111),Z3614⟩,⟨Z652,Z1623,Z2653,Z3835⟩,⟨(R u18 Z894 18),Z1881,Z2932,Z3942⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4046 u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1256,(R u34 Z2125 34),Z3424⟩,⟨⟨Z469,(R Z4153 u115 115),Z469,Z469⟩,(R (R Z1495 u95 95) u125 125),Z2349,Z3663⟩,⟨Z715,(R u34 Z1719 34),(R (R Z2724 u55 55) u61 61),Z3873⟩,⟨Z949,(R u34 Z1912 34),Z3010,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4065,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1322 82),Z2166,Z3496⟩,⟨Z529,Z1514,(R u63 Z2402 63),Z3747⟩,⟨Z778,(R u107 Z1790 107),Z2776,(R Z3900 u23 23)⟩,⟨Z1043,Z1962,Z3194,(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4012 u121 121),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),(R u48 Z2020 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z376,Z4106,Z376,Z376⟩,Z1399,Z2283,Z3579⟩,⟨Z620,Z1541,(R u98 (R u82 Z2577 82) 98),Z3806⟩,⟨Z820,Z1852,(R Z2880 u55 55),Z3928⟩⟩,⟨⟨⟨Z176,(R (R Z4031 u23 23) u121 121),Z176,Z176⟩,Z1200,Z2064,Z3331⟩,⟨⟨(R u1 Z421 1),(R Z4141 u115 115),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1452,(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨Z664,(R Z1631 u31 31),Z2664,Z3842⟩,⟨(R u82 Z906 82),Z1892,(R (R Z2938 u59 59) u61 61),Z3946⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4050,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1285 u91 91) u121 121),(R u34 Z2134 34),Z3445⟩,⟨⟨Z489,(R Z4157 u115 115),Z489,Z489⟩,Z1500,Z2363,Z3686⟩,⟨Z720,(R u98 Z1739 98),(R (R Z2748 u119 119) u125 125),Z3879⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),(R Z3017 u124 124),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z305,Z4072,Z305,Z305⟩,(R u82 Z1329 82),(R u123 (R u107 Z2212 107) 123),Z3506⟩,⟨(R (R Z559 u79 79) u91 91),Z1520,(R u48 Z2446 48),Z3759⟩,⟨Z782,(R u34 Z1801 34),Z2782,Z3906⟩,⟨Z1052,(R Z1982 u55 55),(R Z3198 u61 61),(R Z3984 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3993,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1065,Z1991,Z3223⟩,⟨⟨Z329,(R Z4077 u124 124),Z329,Z329⟩,Z1343,Z2239,Z3525⟩,⟨Z599,Z1528,(R u48 Z2459 48),Z3773⟩,⟨(R u48 Z787 48),(R u34 Z1813 34),Z2793,Z3914⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4017 u23 23) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,(R u48 Z2031 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z401,(R Z4111 u121 121),Z401,Z401⟩,Z1407,(R Z2300 u61 61),Z3594⟩,⟨Z631,Z1548,Z2598,Z3817⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,(R (R (R Z2907 u88 88) u119 119) u128 128),Z3935⟩⟩,⟨⟨⟨Z194,(R Z4036 u91 91),Z194,Z194⟩,Z1239,(R u107 Z2094 107),Z3341⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1470 u31 31) u61 61),(R u48 Z2333 48),Z3639⟩,⟨(R Z670 u79 79),(R (R (R Z1656 u88 88) u95 95) u128 128),Z2692,Z3858⟩,⟨(R u82 Z914 82),(R Z1901 u97 97),Z2971,Z3954⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4058,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1299 18),(R u98 Z2151 98),Z3465⟩,⟨⟨(R Z509 u66 66),(R Z4162 u121 121),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1506,(R Z2376 u112 112),Z3704⟩,⟨Z726,Z1753,Z2756,Z3884⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z3089,(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4005 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z336,Z4088,Z336,Z336⟩,(R (R Z1363 u31 31) u59 59),Z2243,Z3560⟩,⟨Z613,Z1533,Z2511,Z3789⟩,⟨(R u48 Z793 48),(R u98 Z1828 98),Z2804,Z3918⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4022 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2043,Z3318⟩,⟨⟨(R Z405 u88 88),Z4126,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1414,Z2311,Z3602⟩,⟨Z643,Z1617,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨(R u82 (R u65 Z862 65) 82),Z1875,Z2920,Z3939⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4043 u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1248,Z2117,Z3392⟩,⟨⟨(R u65 Z450 65),(R Z4150 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1481,(R u48 Z2344 48),Z3649⟩,⟨Z701,(R u34 (R u1 Z1666 1) 34),Z2710,Z3864⟩,⟨Z937,(R u34 Z1906 34),Z2989,(R Z3958 u121 121)⟩⟩,⟨⟨⟨Z281,(R Z4062 u121 121),Z281,Z281⟩,Z1311,(R u98 Z2160 98),Z3491⟩,⟨⟨Z517,(R Z4166 u121 121),Z517,Z517⟩,Z1510,(R u63 (R u48 Z2392 48) 63),Z3735⟩,⟨(R Z749 u31 31),(R u107 Z1777 107),Z2763,Z3896⟩,⟨(R u82 Z1012 82),Z1955,(R Z3094 u59 59),(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4009,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1088 18),(R u48 Z2013 48),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z348 u79 79),(R Z4097 u121 121),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1394,(R (R Z2275 u112 112) u124 124),Z3574⟩,⟨Z617,Z1538,(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨Z814,(R u98 Z1839 98),Z2872,(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z4028 u23 23) u115 115),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1197,Z2056,Z3325⟩,⟨⟨(R u1 Z414 1),(R Z4130 u121 121),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1442 u91 91) u124 124),(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨Z653,(R Z1628 u31 31),Z2654,Z3837⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,(R (R Z2933 u59 59) u61 61),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4047 u91 91) u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1260,(R u34 Z2128 34),Z3432⟩,⟨⟨(R Z484 u2 2),(R Z4154 u115 115),(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1496 u95 95) u125 125),Z2354,Z3665⟩,⟨Z716,(R u34 (R Z1729 u2 2) 34),(R (R Z2726 u55 55) u61 61),Z3874⟩,⟨(R (R Z967 u91 91) u115 115),(R u34 Z1916 34),(R (R Z3013 u121 121) u124 124),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4067,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1323 82),(R u123 (R u107 Z2199 107) 123),Z3498⟩,⟨(R Z536 u43 43),Z1515,(R u48 Z2436 48),Z3749⟩,⟨Z779,(R (R Z1795 u97 97) u115 115),Z2778,(R Z3901 u91 91)⟩,⟨(R Z1044 u23 23),Z1971,Z3195,(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4013 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),(R u48 Z2025 48),(R u63 Z3268 63)⟩,⟨⟨Z383,Z4107,Z383,Z383⟩,Z1400,Z2285,Z3582⟩,⟨Z621,Z1542,(R u98 (R u82 Z2583 82) 98),Z3809⟩,⟨(R (R Z825 u79 79) u112 112),Z1854,(R Z2881 u55 55),Z3930⟩⟩,⟨⟨⟨Z184,(R (R Z4032 u23 23) u124 124),Z184,Z184⟩,Z1202,Z2070,Z3333⟩,⟨⟨(R u1 Z423 1),(R Z4142 u115 115),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1453,Z2329,Z3632⟩,⟨(R Z665 u79 79),Z1644,Z2665,Z3847⟩,⟨(R u82 Z907 82),Z1893,Z2965,Z3947⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4051,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1288,(R u34 Z2135 34),Z3456⟩,⟨⟨Z491,Z4158,Z491,Z491⟩,Z1501,Z2364,Z3691⟩,⟨Z721,(R u98 Z1742 98),(R (R Z2750 u119 119) u125 125),Z3880⟩,⟨(R u18 Z974 18),(R u98 Z1932 98),Z3084,(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z309,(R Z4073 u115 115),Z309,Z309⟩,(R u82 Z1331 82),(R (R u107 Z2218 107) u111 111),Z3517⟩,⟨Z565,Z1521,(R u48 Z2448 48),Z3760⟩,⟨Z783,(R u34 Z1802 34),Z2783,Z3908⟩,⟨Z1053,(R Z1983 u55 55),(R Z3199 u61 61),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1070,Z1997,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z330,Z4078,Z330,Z330⟩,Z1344,(R u48 Z2240 48),Z3546⟩,⟨Z601,Z1529,(R u48 Z2460 48),Z3774⟩,⟨Z789,(R u34 Z1815 34),Z2794,(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4018 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1176 u88 88) u95 95),Z2034,(R u63 Z3273 63)⟩,⟨⟨(R Z402 u88 88),(R Z4112 u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,Z1410,(R Z2302 u61 61),Z3595⟩,⟨Z632,Z1551,(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,(R (R (R Z2909 u88 88) u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4038 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1241,Z2097,Z3359⟩,⟨⟨(R u65 Z443 65),(R Z4147 u121 121),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1471 u31 31) u61 61),(R u48 Z2341 48),Z3641⟩,⟨Z671,(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z2697 u115 115) u124 124),Z3860⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1903 u97 97),Z2977,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4059 u115 115),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1302 18),(R u98 Z2154 98),Z3467⟩,⟨⟨(R Z510 u66 66),(R Z4163 u124 124),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1507,(R Z2377 u112 112),Z3706⟩,⟨Z735,Z1765,Z2757,Z3885⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),Z3091,(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4006 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),(R Z3228 u125 125)⟩,⟨⟨Z342,(R Z4091 u115 115),Z342,Z342⟩,(R (R Z1364 u31 31) u59 59),(R Z2247 u43 43),Z3561⟩,⟨Z614,Z1534,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3794⟩,⟨(R u48 Z795 48),(R u98 Z1829 98),Z2805,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4024 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2044,Z3319⟩,⟨⟨Z406,(R Z4127 u115 115),Z406,Z406⟩,Z1415,Z2320,Z3604⟩,⟨Z650,Z1618,Z2647,Z3830⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,Z2921,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4044 u91 91) u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1251,(R u34 Z2119 34),Z3412⟩,⟨⟨(R u65 Z452 65),Z4151,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1490,(R u48 Z2345 48),Z3651⟩,⟨Z702,(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3866⟩,⟨(R Z938 u23 23),(R u34 Z1910 34),Z2990,(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z287,(R Z4063 u124 124),Z287,Z287⟩,(R u82 Z1316 82),(R u98 Z2161 98),Z3493⟩,⟨⟨Z518,(R Z4167 u124 124),Z518,Z518⟩,Z1512,(R u63 Z2396 63),Z3739⟩,⟨(R Z750 u31 31),Z1779,Z2767,(R Z3897 u79 79)⟩,⟨Z1023,Z1958,(R Z3096 u59 59),(R (R Z3978 u79 79) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4010,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1089 18),(R u48 Z2016 48),(R u63 Z3265 63)⟩,⟨⟨(R Z352 u79 79),(R Z4099 u124 124),(R Z352 u79 79),(R Z352 u79 79)⟩,Z1395,Z2276,Z3575⟩,⟨Z618,Z1539,(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨Z815,(R u98 Z1840 98),Z2875,Z3924⟩⟩,⟨⟨⟨Z172,(R Z4029 u23 23),Z172,Z172⟩,Z1198,(R Z2059 u112 112),Z3327⟩,⟨⟨(R u1 Z417 1),(R Z4131 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1444 u91 91) u124 124),(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨Z654,(R Z1629 u31 31),Z2655,Z3839⟩,⟨(R u82 Z902 82),Z1887,(R (R Z2934 u59 59) u61 61),(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4048 u91 91) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1267,(R u34 Z2131 34),Z3437⟩,⟨⟨Z486,(R (R Z4155 u115 115) u121 121),Z486,Z486⟩,(R (R Z1497 u95 95) u125 125),Z2361,Z3670⟩,⟨Z718,(R u98 Z1735 98),Z2736,Z3875⟩,⟨Z970,(R u34 Z1917 34),(R (R Z3015 u121 121) u124 124),(R (R Z3963 u23 23) u79 79)⟩⟩,⟨⟨⟨Z300,Z4069,Z300,Z300⟩,(R u82 Z1325 82),(R u123 (R u107 Z2204 107) 123),Z3500⟩,⟨(R u107 Z542 107),Z1516,(R u48 Z2437 48),Z3756⟩,⟨Z780,Z1799,Z2779,Z3902⟩,⟨(R Z1046 u23 23),(R Z1979 u55 55),Z3196,(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4014 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),(R u48 Z2026 48),(R u63 Z3269 63)⟩,⟨⟨Z388,(R Z4108 u115 115),Z388,Z388⟩,Z1401,Z2294,Z3589⟩,⟨Z622,Z1545,(R u98 (R u82 Z2586 82) 98),Z3810⟩,⟨(R (R Z826 u79 79) u112 112),Z1855,(R Z2883 u55 55),Z3932⟩⟩,⟨⟨⟨Z185,(R Z4033 u23 23),Z185,Z185⟩,(R Z1205 u23 23),Z2083,Z3335⟩,⟨⟨(R u1 Z426 1),Z4143,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1455,(R u48 Z2330 48),Z3633⟩,⟨(R Z666 u79 79),(R (R Z1653 u88 88) u95 95),Z2670,Z3848⟩,⟨(R u82 Z909 82),Z1894,Z2966,Z3949⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4053,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1290 18),(R u34 Z2137 34),Z3460⟩,⟨⟨Z492,(R Z4159 u121 121),Z492,Z492⟩,Z1502,Z2365,Z3692⟩,⟨Z722,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2752 u119 119) u125 125),Z3881⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),Z3085,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z315,Z4074,Z315,Z315⟩,(R u82 Z1332 82),Z2223,Z3521⟩,⟨Z588,Z1525,(R u48 Z2450 48),Z3762⟩,⟨(R u48 Z784 48),(R u34 Z1810 34),Z2787,Z3911⟩,⟨Z1057,(R Z1984 u55 55),(R Z3200 u61 61),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1072,(R (R Z2005 u111 111) u119 119),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z332,Z4079,Z332,Z332⟩,Z1349,(R u48 Z2241 48),Z3553⟩,⟨Z606,Z1530,(R u48 Z2461 48),Z3786⟩,⟨(R u48 Z790 48),(R u98 Z1826 98),Z2800,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4019 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2040,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R Z403 u88 88),Z4113,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1412,Z2307,Z3596⟩,⟨Z633,Z1552,(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨(R u18 (R u1 Z840 1) 18),Z1872,(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z3937 u121 121)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4040 u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1242,(R u107 Z2103 107),Z3384⟩,⟨⟨(R u65 Z446 65),(R Z4148 u121 121),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1473 u31 31) u61 61),(R u48 Z2342 48),Z3642⟩,⟨Z694,(R (R Z1658 u88 88) u128 128),Z2700,Z3861⟩,⟨Z917,(R Z1904 u97 97),Z2978,Z3956⟩⟩,⟨⟨⟨Z244,Z4060,Z244,Z244⟩,(R u18 Z1303 18),(R u98 Z2157 98),Z3488⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,Z1508,(R u63 (R u48 Z2385 48) 63),Z3726⟩,⟨(R Z747 u31 31),(R Z1768 u43 43),Z2761,Z3886⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),(R Z3092 u59 59),(R (R Z3975 u79 79) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4007,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1083 18),(R (R Z2010 u111 111) u119 119),(R Z3229 u128 128)⟩,⟨⟨Z345,Z4093,Z345,Z345⟩,(R (R Z1366 u31 31) u59 59),(R u107 Z2253 107),Z3564⟩,⟨Z615,Z1535,Z2541,Z3799⟩,⟨(R u48 Z796 48),(R u98 Z1836 98),Z2859,Z3920⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4026 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1181 u95 95) u119 119),Z2047,Z3321⟩,⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1432,(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨Z651,Z1620,Z2652,Z3833⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,Z2922,Z3941⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4045 u91 91),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1254,(R u34 Z2122 34),Z3417⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,(R Z1494 u95 95),Z2348,Z3661⟩,⟨Z713,(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3868⟩,⟨(R Z940 u23 23),(R u34 Z1911 34),Z2991,Z3960⟩⟩,⟨⟨⟨Z288,Z4064,Z288,Z288⟩,(R u82 Z1319 82),(R u98 Z2163 98),Z3495⟩,⟨Z524,Z1513,(R u63 Z2398 63),Z3745⟩,⟨Z777,(R u107 Z1781 107),Z2768,Z3899⟩,⟨Z1032,Z1959,Z3177,(R (R Z3979 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4011 u121 121),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1094 18),(R u48 Z2019 48),(R u63 Z3266 63)⟩,⟨⟨Z363,Z4104,Z363,Z363⟩,Z1398,Z2281,Z3578⟩,⟨Z619,Z1540,(R u34 (R u18 Z2561 18) 34),Z3805⟩,⟨Z817,Z1850,Z2878,Z3925⟩⟩,⟨⟨⟨Z175,(R Z4030 u23 23),Z175,Z175⟩,Z1199,(R Z2063 u112 112),Z3328⟩,⟨⟨(R u1 Z420 1),Z4132,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1447,(R Z2327 u125 125),Z3619⟩,⟨Z663,(R Z1630 u31 31),Z2656,Z3841⟩,⟨(R u82 Z903 82),Z1888,(R (R Z2935 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4049 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1283 u91 91) u121 121),(R u34 Z2132 34),Z3439⟩,⟨⟨Z488,(R (R Z4156 u115 115) u124 124),Z488,Z488⟩,(R (R Z1499 u95 95) u125 125),Z2362,Z3684⟩,⟨Z719,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3876⟩,⟨(R u18 Z971 18),(R u34 Z1918 34),(R Z3016 u121 121),(R (R Z3964 u79 79) u91 91)⟩⟩,⟨⟨⟨Z302,Z4071,Z302,Z302⟩,(R u82 Z1328 82),(R u123 (R u107 Z2210 107) 123),Z3505⟩,⟨(R u107 Z547 107),Z1519,(R u48 Z2439 48),Z3758⟩,⟨(R u48 Z781 48),(R u34 Z1800 34),Z2781,Z3903⟩,⟨Z1051,Z1980,Z3197,(R Z3983 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4015,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),(R u48 Z2028 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z392,Z4109,Z392,Z392⟩,Z1403,(R Z2297 u61 61),Z3591⟩,⟨Z628,Z1546,(R u98 (R u82 Z2587 82) 98),Z3813⟩,⟨(R (R Z827 u79 79) u112 112),Z1860,(R Z2884 u55 55),Z3933⟩⟩,⟨⟨⟨Z186,(R Z4034 u91 91),Z186,Z186⟩,Z1235,(R Z2086 u43 43),Z3337⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1464,(R u48 Z2331 48),Z3635⟩,⟨(R Z667 u79 79),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2671,Z3849⟩,⟨(R u82 Z910 82),Z1898,Z2968,Z3951⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4055,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1293 18),(R u98 Z2145 98),Z3462⟩,⟨⟨Z497,(R Z4160 u124 124),Z497,Z497⟩,Z1503,Z2374,Z3697⟩,⟨Z723,Z1746,Z2753,Z3882⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z3086,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z318,Z4075,Z318,Z318⟩,(R u82 Z1334 82),(R u48 Z2235 48),Z3522⟩,⟨Z590,Z1526,(R u48 Z2456 48),Z3763⟩,⟨Z785,(R u34 Z1811 34),Z2788,(R Z3912 u115 115)⟩,⟨Z1063,Z1985,(R Z3201 u61 61),Z3987⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
