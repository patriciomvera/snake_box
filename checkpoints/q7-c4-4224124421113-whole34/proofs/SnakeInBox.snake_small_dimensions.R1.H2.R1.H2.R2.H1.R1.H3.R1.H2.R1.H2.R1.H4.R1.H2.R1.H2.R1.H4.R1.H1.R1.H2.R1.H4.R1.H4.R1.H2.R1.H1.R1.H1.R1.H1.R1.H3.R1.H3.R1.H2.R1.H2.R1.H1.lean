import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11678277678) (lf 90119) (lf 90119)) (lf 129205167038635) (lf 13960339658) (lf 9298262528114529304756)) (node (node (lf 97316510998665) (lf 13825065027) (lf 97316510998665) (lf 97316510998665)) (lf 63225878454323) (lf 12617996332616565440534) (lf 3309861)) (node (lf 1261025489527685128) (lf 4094124061) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 88521156264080) (lf 8486430125394151096454) (lf 68726792478765) (lf 95667175669776))) (node (node (node (lf 581639) (lf 15436374118) (lf 581639) (lf 581639)) (lf 7315365933) (lf 114912858284177) (lf 68727329235005)) (node (node (lf 12013707411) (lf 16241942642) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 12765570287955625000986) (lf 3424567)) (node (lf 50029859659787) (lf 139100906021037) (lf 57731273252903) (lf 3342697)) (node (lf 1876141) (lf 1663051) (lf 9298226494919463764140) (lf 10939990040))) (node (node (node (lf 221195) (lf 11677769774) (lf 221195) (lf 221195)) (lf 3154468903) (lf 102158438020455122562727954) (lf 3162371)) (node (node (lf 30238650343447) (lf 131955757547606) (lf 30238650343447) (lf 30238650343447)) (lf 9002857885867424759956) (lf 8389369941) (lf 3547567)) (node (lf 1302559) (lf 811075) (lf 62129454243881) (lf 3359091)) (node (lf 100617059360903) (lf 129206509461643) (lf 132506990543024) (lf 95667980976156))) (node (node (node (lf 918828892453707914) (lf 128655075131446) (lf 918828892453707914) (lf 918828892453707914)) (lf 91882494582086001678942224) (lf 14564368595) (lf 3211535)) (node (node (lf 100615985504407) (lf 16241279077) (lf 100615985504407) (lf 100615985504407)) (lf 1531963) (lf 778319) (lf 3162451)) (node (lf 2214846481) (lf 1630279) (lf 1630362445917470762) (lf 3375485)) (node (lf 15637815465) (lf 13758980237) (lf 16309313715) (lf 95668115193886)))) (node (node (node (node (lf 1335431) (lf 12483584058) (lf 1335431) (lf 1335431)) (lf 129205167022219) (lf 5436465229) (lf 1990839)) (node (node (lf 936836693155217544) (lf 14630469699) (lf 936836693155217544) (lf 936836693155217544)) (lf 63225610002451) (lf 14430134423) (lf 3309863)) (node (lf 7969714099905612644488) (lf 33539064438813) (lf 8634112179769926238370) (lf 3514795)) (node (lf 417827) (lf 7047028807) (lf 110016824868412175078228012) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 16107462768) (lf 13355786375) (lf 13355786375)) (lf 15906218155) (lf 1080978823360118984) (lf 1711436585126035516)) (node (node (lf 14161436819) (lf 13825253454) (lf 14161436819) (lf 14161436819)) (lf 7852171315) (lf 120960977617098) (lf 3359035)) (node (lf 85231410240267290920763402) (lf 851282596235411612) (lf 1612345298024710182) (lf 3457387)) (node (lf 30239724216359) (lf 50033081278475) (lf 62129722499121) (lf 13087473688))) (node (node (node (lf 5033385995) (lf 131953073193006) (lf 5033385995) (lf 5033385995)) (lf 96768768688294) (lf 120410819158163) (lf 3260675)) (node (node (lf 47830836371475) (lf 15369715802) (lf 47830836371475) (lf 47830836371475)) (lf 170427993702422) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 2080595991) (lf 1859779) (lf 7584161833) (lf 3309941)) (node (lf 8486322024707362447522) (lf 8634058123378647646346) (lf 64329148555347) (lf 113260167282716))) (node (node (node (lf 5301985297) (lf 12482797626) (lf 5301985297) (lf 5301985297)) (lf 132503030849705) (lf 14832836821) (lf 3277079)) (node (node (lf 118209782161559) (lf 128658296356966) (lf 118209782161559) (lf 118209782161559)) (lf 1414163272303001626) (lf 6376087583) (lf 3359063)) (node (lf 2214830105) (lf 47834057990151) (lf 130307900334251) (lf 3506557)) (node (lf 1400875) (lf 15906611405) (lf 8389566579) (lf 13087522846)))) (node (node (node (node (lf 1597579) (lf 13825761358) (lf 1597579) (lf 1597579)) (lf 8633913991695749628042) (lf 7583965263) (lf 133056343752886)) (node (node (lf 7674638256168252833928) (lf 1876163) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619602099) (lf 119311441666201) (lf 3457327)) (node (lf 32437673631771) (lf 8389107765) (lf 860261) (lf 3309923)) (node (lf 1466531) (lf 15638012103) (lf 132507057873069) (lf 15369109520))) (node (node (node (lf 891803995751907463) (lf 16912769148) (lf 891803995751907463) (lf 891803995751907463)) (lf 12684992653) (lf 63227757764691) (lf 139104127525053)) (node (node (lf 117108257235091) (lf 131955220676686) (lf 117108257235091) (lf 117108257235091)) (lf 12685058227) (lf 1810525) (lf 3277117)) (node (lf 85837127663781805736280076) (lf 21475328048) (lf 128108608413863) (lf 3309933)) (node (lf 56628540203047) (lf 120410416455883) (lf 1657386792527724592) (lf 15369175064))) (node (node (node (lf 13624500363) (lf 12214362166) (lf 13624500363) (lf 13624500363)) (lf 1450033) (lf 133605361344659) (lf 3350935)) (node (node (lf 47832447049751) (lf 133055537627226) (lf 47832447049751) (lf 47832447049751)) (lf 12282388647) (lf 121510733389981) (lf 3293511)) (node (lf 1310879) (lf 1646787) (lf 132506789159081) (lf 3408249)) (node (lf 7046832169) (lf 6241755211) (lf 1666395641519685682) (lf 15369207836))) (node (node (node (lf 3154370567) (lf 119859250413626) (lf 3154370567) (lf 3154370567)) (lf 797232803100295312) (lf 14832803989) (lf 3391773)) (node (node (lf 100615985488007) (lf 131957099724906) (lf 100615985488007) (lf 100615985488007)) (lf 103366643826858) (lf 6241787937) (lf 3539287)) (node (lf 2214797329) (lf 118211393167559) (lf 129758144512170) (lf 3408255)) (node (lf 58827831894059) (lf 44535523139655) (lf 8389566549) (lf 10604027934)))) (node (node (node (node (lf 1105927) (lf 14631067738) (lf 1105927) (lf 1105927)) (lf 3020251149) (lf 7583965201) (lf 3080296)) (node (node (lf 5570224147) (lf 15705071722) (lf 5570224147) (lf 5570224147)) (lf 102816619585683) (lf 51133398278219) (lf 3277107)) (node (lf 50031738724379) (lf 95509714816837451367415836) (lf 1908965) (lf 3424615)) (node (lf 1417385) (lf 14027399305) (lf 139104396091565) (lf 133050571571216))) (node (node (node (lf 110511187435657) (lf 13087653934) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 50033618214931) (lf 139104060407996)) (node (node (lf 954862087519248530) (lf 14362124374) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622741) (lf 6241869853) (lf 3440961)) (node (lf 990879889489035404) (lf 175925887369248) (lf 1044962122311188646) (lf 3441009)) (node (lf 100617059377319) (lf 120410282221707) (lf 132506789224625) (lf 138548666662936))) (node (node (node (lf 112709673787531) (lf 119858981978166) (lf 112709673787531) (lf 112709673787531)) (lf 7583703087) (lf 1744981) (lf 3514795)) (node (node (lf 87421443301523) (lf 15704342629) (lf 87421443301523) (lf 87421443301523)) (lf 101717107974297) (lf 995415378645057692) (lf 3359055)) (node (lf 2214846493) (lf 1745097) (lf 1080992018976014504) (lf 3506553)) (node (lf 11342766217) (lf 7315628109) (lf 16443662515) (lf 133051376877596))) (node (node (node (lf 9961593097067841011718) (lf 128655343566906) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 1080961228892078224) (lf 47834326425623) (lf 3522847)) (node (node (lf 7896026202252887867526) (lf 138554572243056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12550815914) (lf 193520355377184) (lf 3490139)) (node (lf 88521357631633) (lf 118210990497927) (lf 68727060930667) (lf 3539327)) (node (lf 90068884478223274941366282) (lf 12322848423588720623686) (lf 139104664576181) (lf 131951999451166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214255651) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816082649227) (lf 13960339654) (lf 1135041811574325428)) (node (node (lf 114910844559501) (lf 13826023502) (lf 114910844559501) (lf 114910844559501)) (lf 63225475784723) (lf 14564384967) (lf 3326245)) (node (lf 84122774184073) (lf 8389107771) (lf 106994141352965631956762658) (lf 3408225)) (node (lf 1335331) (lf 8486466154191170060422) (lf 68727060930637) (lf 100065222246416))) (node (node (node (lf 2617434119) (lf 15704342563) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 132505178595473) (lf 1711436585663037532)) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (lf 8929043885775664726162) (lf 12765570287955624935450) (lf 3473719)) (node (lf 50031738740763) (lf 139100906021021) (lf 1612345848116297798) (lf 3359083)) (node (lf 1876149) (lf 50033081294923) (lf 9298240007367613317292) (lf 95667712540696))) (node (node (node (lf 352267) (lf 15369355310) (lf 352267) (lf 352267)) (lf 1360113478899417126) (lf 120410953392339) (lf 3187075)) (node (node (lf 47830836387863) (lf 133055269191766) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 6241820701) (lf 3178821)) (node (lf 18144022454295) (lf 1630403) (lf 7047274569) (lf 3391859)) (node (lf 127005875364007) (lf 129207314768011) (lf 132506722107568) (lf 100066027552796))) (node (node (node (lf 5301739527) (lf 131953610063926) (lf 5301739527) (lf 5301739527)) (lf 97318524526737) (lf 14832804051) (lf 3244303)) (node (node (lf 118208171548823) (lf 16242221170) (lf 118208171548823) (lf 118208171548823)) (lf 33539064487979) (lf 778271) (lf 3277139)) (node (lf 2214846481) (lf 47834058006599) (lf 1630362445917274154) (lf 3391869)) (node (lf 15637881001) (lf 14832771277) (lf 16309182643) (lf 100066161770526)))) (node (node (node (node (lf 1597575) (lf 1597475) (lf 1597575) (lf 1597575)) (lf 6862972516324592599178) (lf 62127843434573) (lf 1892567)) (node (node (lf 936845489248239752) (lf 14631329882) (lf 936845489248239752) (lf 936845489248239752)) (lf 63225878437907) (lf 14430036119) (lf 3309867)) (node (lf 7969822190145161576596) (lf 68723570860077) (lf 8929260084949279064226) (lf 3539297)) (node (lf 811043) (lf 7047094345) (lf 110016824881924623227781164) (lf 113259361976336))) (node (node (node (lf 11208417415) (lf 16241279011) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 941365585509941392) (lf 139104664527069)) (node (node (lf 945853788350218387) (lf 15369617486) (lf 945853788350218387) (lf 945853788350218387)) (lf 7852236853) (lf 14765744338) (lf 3391803)) (node (lf 85232590957988797898440714) (lf 1135011022429913260) (lf 15638257891) (lf 3506539)) (node (lf 56628003282983) (lf 58829979607051) (lf 62129454063665) (lf 113259898847256))) (node (node (node (lf 5033517067) (lf 133052584837166) (lf 5033517067) (lf 5033517067)) (lf 11812593834) (lf 133604958691475) (lf 3285391)) (node (node (lf 47832446984211) (lf 126458467762266) (lf 47832446984211) (lf 47832446984211)) (lf 170427993604118) (lf 139103053766869) (lf 3342661)) (node (lf 10551960966121102983190) (lf 630857) (lf 108807456308923179341512744) (lf 3342709)) (node (lf 8486285992611741450374) (lf 8634058124478159274122) (lf 64329148424243) (lf 117658213859356))) (node (node (node (lf 3154370571) (lf 13087752250) (lf 3154370571) (lf 3154370571)) (lf 132503030849681) (lf 16443449557) (lf 3293463)) (node (node (lf 100615985488019) (lf 131956831289446) (lf 100615985488019) (lf 100615985488019)) (lf 1414163272302936090) (lf 6376054863) (lf 3408215)) (node (lf 2214830097) (lf 56630687883271) (lf 130307900137643) (lf 3539325)) (node (lf 58827026571307) (lf 15906480269) (lf 7852679253) (lf 113260301500446)))) (node (node (node (node (lf 1335443) (lf 14362001443) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 5436465169) (lf 25233883240)) (node (node (lf 1204243) (lf 15435874371) (lf 1204243) (lf 1204243)) (lf 102816485367955) (lf 119311374647496) (lf 3522863)) (node (lf 50029859676187) (lf 4094009373) (lf 893029) (lf 3342691)) (node (lf 1859747) (lf 13490512009) (lf 139104127639757) (lf 126453501706256))) (node (node (node (lf 84122371432583) (lf 100067235512366) (lf 84122371432583) (lf 84122371432583)) (lf 15906349229) (lf 63228026200147) (lf 139104597410012)) (node (node (lf 117110136283283) (lf 133054732320846) (lf 117110136283283) (lf 117110136283283)) (lf 12148170901) (lf 6241869909) (lf 3350935)) (node (lf 121508719763613) (lf 21475328032) (lf 15504007367) (lf 3342701)) (node (lf 56628003266567) (lf 129206509478091) (lf 1657386792259289136) (lf 126454038577176))) (node (node (node (lf 111062084059275) (lf 13087719478) (lf 111062084059275) (lf 111062084059275)) (lf 3288719405) (lf 8929206034056162730178) (lf 3416479)) (node (node (lf 47832446984199) (lf 138553095848026) (lf 47832446984199) (lf 47832446984199)) (lf 12282388631) (lf 139103053766813) (lf 3342663)) (node (lf 10738720918) (lf 1679555) (lf 1080992019110461640) (lf 3424633)) (node (lf 7046766601) (lf 7315497035) (lf 1666395090623021106) (lf 126454307012636))) (node (node (node (lf 5301854215) (lf 12483076154) (lf 5301854215) (lf 5301854215)) (lf 1080961229026328744) (lf 16443416725) (lf 3359007)) (node (node (lf 118208171532423) (lf 133056611369066) (lf 118208171532423) (lf 118208171532423)) (lf 12617998514) (lf 193520355475536) (lf 3359067)) (node (lf 270361) (lf 127007486189767) (lf 129758144315562) (lf 3441023)) (node (lf 58827026554891) (lf 5436465227) (lf 8389566517) (lf 15369224222)))) (node (node (node (node (lf 4764803079) (lf 1876003) (lf 4764803079) (lf 4764803079)) (lf 7315234859) (lf 132505178595533) (lf 2072701)) (node (node (lf 3422773267) (lf 16107044931) (lf 3422773267) (lf 3422773267)) (lf 133603213631667) (lf 51133398278171) (lf 3309875)) (node (lf 32437673615379) (lf 103916399665309) (lf 1941733) (lf 3457383)) (node (lf 1482921) (lf 15638143177) (lf 9298240007368016167116) (lf 138548129792016))) (node (node (node (lf 110512261177481) (lf 113261375242286) (lf 110512261177481) (lf 110512261177481)) (lf 26941189349415) (lf 63227757748243) (lf 1139544861982818492)) (node (node (lf 1237015) (lf 15369683030) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 68725718605909) (lf 3473729)) (node (lf 990895282853224596) (lf 581699) (lf 1908841) (lf 3457393)) (node (lf 96218610196615) (lf 129206375243915) (lf 132506990739664) (lf 86871887822876))) (node (node (node (lf 95118293082253) (lf 12214640694) (lf 95118293082253) (lf 95118293082253)) (lf 7583703085) (lf 6241820755) (lf 3547567)) (node (node (lf 100615582834835) (lf 15705350250) (lf 100615582834835) (lf 100615582834835)) (lf 101717107875993) (lf 1135028616360984732) (lf 3440975)) (node (lf 2214846493) (lf 1745101) (lf 1925227) (lf 3539321)) (node (lf 15637749927) (lf 14027432139) (lf 134706483716307) (lf 138548935098396))) (node (node (node (lf 9961593105863934033926) (lf 131953878499386) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 1466419) (lf 1540282755446358086) (lf 3178789)) (node (node (lf 7896026205551422750854) (lf 138554706460786) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1548349) (lf 193520221159456) (lf 3244381)) (node (lf 88521357598865) (lf 127008023109831) (lf 62129722712141) (lf 85771570872336)) (node (lf 90068884532266470469812234) (lf 114912858300615) (lf 139104664330421) (lf 133051511095326))))) (node (node (node (node (node (lf 1138823) (lf 12215148598) (lf 1138823) (lf 1138823)) (lf 129205167055019) (lf 13893189830) (lf 1990887)) (node (node (lf 114910844690577) (lf 14362001475) (lf 114910844690577) (lf 114910844690577)) (lf 32439284424723) (lf 14430134471) (lf 3162407)) (node (lf 119307817394327) (lf 33539064504349) (lf 106994141370980030466244642) (lf 3440993)) (node (lf 319523) (lf 1646665) (lf 68727060930605) (lf 102264245534736))) (node (node (node (lf 4764917767) (lf 15704809578) (lf 4764917767) (lf 4764917767)) (lf 12684992683) (lf 132505178579089) (lf 1711436585663037500)) (node (node (lf 12013723795) (lf 117661569302606) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 12765570287405265141786) (lf 3506487)) (node (lf 50031738707987) (lf 139100905971869) (lf 1612345848116297766) (lf 3391851)) (node (lf 1026919682631073954) (lf 58829174317131) (lf 1974385) (lf 100065759117336))) (node (node (node (lf 614411) (lf 126455514972206) (lf 614411) (lf 614411)) (lf 97318524510375) (lf 118211795902611) (lf 3195139)) (node (node (lf 47832447000599) (lf 138552827412566) (lf 47832447000599) (lf 47832447000599)) (lf 30239992635415) (lf 8389369933) (lf 3195205)) (node (lf 2214846491) (lf 1663171) (lf 7047274537) (lf 3424627)) (node (lf 127005338427527) (lf 8043708269824413548682) (lf 1085497268139327664) (lf 102265050841116))) (node (node (node (lf 3154370577) (lf 133053121708086) (lf 3154370577) (lf 3154370577)) (lf 132503030849709) (lf 16443416787) (lf 3162391)) (node (node (lf 100615582834823) (lf 16912449637) (lf 100615582834823) (lf 100615582834823)) (lf 33539064487963) (lf 6376087639) (lf 3293523)) (node (lf 270367) (lf 56630151028807) (lf 1630361895557480490) (lf 3416479)) (node (lf 15637749897) (lf 15906513101) (lf 1099011914909499570) (lf 102265185058846)))) (node (node (node (node (lf 1204363) (lf 1597603) (lf 1204363) (lf 1204363)) (lf 8633859947400709554314) (lf 5436465225) (lf 1892535)) (node (node (lf 936845490254913676) (lf 1876035) (lf 936845490254913676) (lf 936845490254913676)) (lf 92484965266054652776169490) (lf 972895731106496662) (lf 3326251)) (node (lf 7969822190145161576584) (lf 68723570860061) (lf 8929278099347788546210) (lf 3162467)) (node (lf 1368227) (lf 14027399367) (lf 139104396091627) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 16241680498) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 1728595) (lf 139104664527037)) (node (node (lf 15944596496403) (lf 126457662455886) (lf 15944596496403) (lf 15944596496403)) (lf 7852171285) (lf 14765744330) (lf 3506491)) (node (lf 1286173) (lf 1135011022027194524) (lf 15638257863) (lf 3178861)) (node (lf 56628540153895) (lf 99739700883462732043010058) (lf 1657386792527921232) (lf 117657945423896))) (node (node (node (lf 11476770955) (lf 138550143057966) (lf 11476770955) (lf 11476770955)) (lf 11812593830) (lf 133605361377491) (lf 3293443)) (node (node (lf 30238650327047) (lf 128657491050586) (lf 30238650327047) (lf 30238650327047)) (lf 1396146124410372118) (lf 121510733455517) (lf 3162439)) (node (lf 10738720918) (lf 696393) (lf 132506789404873) (lf 3252619)) (node (lf 8486322021408760414342) (lf 1679437) (lf 1666395641519816786) (lf 119857237147676))) (node (node (node (lf 5301854219) (lf 113262180548666) (lf 5301854219) (lf 5301854219)) (lf 132503030833297) (lf 14564368533) (lf 3375385)) (node (node (lf 118208171532435) (lf 133056342933606) (lf 118208171532435) (lf 118208171532435)) (lf 1414162721943142426) (lf 6376054815) (lf 3424599)) (node (lf 270365) (lf 98531217785703672605851654) (lf 129207851638955) (lf 3359103)) (node (lf 58827831877675) (lf 8707854109071898132620) (lf 7852679221) (lf 117658348077086)))) (node (node (node (node (lf 1597587) (lf 14362632278) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 7583965261) (lf 25233883240)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 133603213615283) (lf 119311374549144) (lf 3211569)) (node (lf 32437539397651) (lf 8389107757) (lf 958565) (lf 3359079)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 139104127639725) (lf 128652524994576))) (node (node (node (lf 92919001325703) (lf 102266258800686) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 63227623530515) (lf 139104597409980)) (node (node (lf 99516339658901) (lf 138552290541646) (lf 99516339658901) (lf 99516339658901)) (lf 16443154611) (lf 6241869901) (lf 3375425)) (node (lf 121508719730837) (lf 175925887369248) (lf 15504007335) (lf 3285391)) (node (lf 56628540137479) (lf 113813212455051) (lf 132507057856689) (lf 131951596797976))) (node (node (node (lf 42333143965709) (lf 113261912113206) (lf 42333143965709) (lf 42333143965709)) (lf 3288719401) (lf 8929188018558074372242) (lf 3449251)) (node (node (lf 84022336846697872777953286) (lf 15435874405) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282290327) (lf 139103053717661) (lf 3162443)) (node (lf 1302678) (lf 1745091) (lf 8855486620552901755048) (lf 3449251)) (node (lf 11879653543) (lf 6241787981) (lf 16443662563) (lf 128653330300956))) (node (node (node (lf 5301985287) (lf 15369453626) (lf 5301985287) (lf 5301985287)) (lf 1080961229026328720) (lf 9003002018649834406036) (lf 3440927)) (node (node (lf 118209782210711) (lf 138554169589866) (lf 118209782210711) (lf 118209782210711)) (lf 12617998506) (lf 193520355475488) (lf 3391835)) (node (lf 270353) (lf 113812943986823) (lf 129207784521898) (lf 3473791)) (node (lf 58827831861259) (lf 5436465223) (lf 112434676543674628493180980) (lf 126454441230366)))) (node (node (node (node (lf 188423) (lf 1335397) (lf 188423) (lf 188423)) (lf 4094042157) (lf 114912858316945) (lf 68727329366109)) (node (node (lf 5570256915) (lf 16107724912) (lf 5570256915) (lf 5570256915)) (lf 133602945163411) (lf 51133398212635) (lf 3359031)) (node (lf 50029859659795) (lf 139100906021045) (lf 2007269) (lf 3506535)) (node (lf 1876137) (lf 15638012041) (lf 9298240007368016167084) (lf 86871619387416))) (node (node (node (lf 1138699) (lf 117659421818926) (lf 1138699) (lf 1138699)) (lf 3288719403) (lf 102157552558725185994768402) (lf 1139544861982818492)) (node (node (lf 17044108140563) (lf 126458199326806) (lf 17044108140563) (lf 17044108140563)) (lf 12685058197) (lf 68725718605901) (lf 3506497)) (node (lf 990895282853224588) (lf 614467) (lf 7584161895) (lf 3482023)) (node (lf 127005338443943) (lf 129207314800843) (lf 132506990739632) (lf 10469269532))) (node (node (node (lf 112710479126669) (lf 15369420854) (lf 112710479126669) (lf 112710479126669)) (lf 7583703081) (lf 7852433491) (lf 3383707)) (node (node (lf 118207768879251) (lf 16107044965) (lf 118207768879251) (lf 118207768879251)) (lf 101717040857256) (lf 778331) (lf 3457359)) (node (lf 2214846489) (lf 1876181) (lf 59930565173323) (lf 3187075)) (node (lf 12416589993) (lf 14832738507) (lf 134706483585203) (lf 10603487262))) (node (node (node (lf 1187857) (lf 133053390143546) (lf 1187857) (lf 1187857)) (lf 32439284441139) (lf 1540282755446358038) (lf 3195173)) (node (lf 1253401) (lf 4094124085) (lf 1859683) (lf 3342685)) (node (lf 88521223381137) (lf 118211393151111) (lf 62129722712109) (lf 86871082516496)) (node (lf 102816082665643) (lf 114363102478534) (lf 1135041812513980596) (lf 138549069316126))))) (node (node (node (node (node (lf 1204359) (lf 12482723875) (lf 1204359) (lf 1204359)) (lf 129204361715851) (lf 1712209) (lf 1990871)) (node (node (lf 792721505079361672) (lf 14362894422) (lf 792721505079361672) (lf 792721505079361672)) (lf 63225878470707) (lf 118211661586583) (lf 3211559)) (node (lf 6789122479188201341064) (lf 68723570860085) (lf 133606435250403) (lf 3490145)) (node (lf 352291) (lf 5436416071) (lf 110016382146554406048989228) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 16107044899) (lf 11208302727) (lf 11208302727)) (lf 11611234445) (lf 132505178546321) (lf 1711436585662906428)) (node (node (lf 14161207443) (lf 119860592590926) (lf 14161207443) (lf 14161207443)) (lf 4094074931) (lf 121510733439179) (lf 3522871)) (node (lf 50031738707979) (lf 139100905906333) (lf 1612345848116068390) (lf 3441003)) (node (lf 1368103) (lf 58829979639883) (lf 62129722695729) (lf 102264782405656))) (node (node (node (lf 2885902347) (lf 128654538260526) (lf 2885902347) (lf 2885902347)) (lf 96768768688294) (lf 133605361361107) (lf 3227907)) (node (node (lf 30238650327059) (lf 14630559834) (lf 30238650327059) (lf 30238650327059)) (lf 170427993702438) (lf 8389369885) (lf 3227973)) (node (lf 2214846487) (lf 1728707) (lf 7584161865) (lf 3277173)) (node (lf 6715398561535624495238) (lf 8634004080183119200394) (lf 1990771) (lf 13087506460))) (node (node (node (lf 5301854225) (lf 138550679928886) (lf 5301854225) (lf 5301854225)) (lf 97318524493969) (lf 14295916693) (lf 3211543)) (node (node (lf 118207768879239) (lf 16913309820) (lf 118207768879239) (lf 118207768879239)) (lf 1414163272303001642) (lf 6376087631) (lf 3342675)) (node (lf 2214830105) (lf 56630687948871) (lf 130307900334283) (lf 3441021)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 2007157) (lf 10603749406)))) (node (node (node (node (lf 1335435) (lf 13825064995) (lf 1335435) (lf 1335435)) (lf 8633913990596238000266) (lf 62127843434569) (lf 1761463)) (node (node (lf 936845490254913672) (lf 1597541) (lf 936845490254913672) (lf 936845490254913672)) (lf 92487031319405306755432466) (lf 119311441764505) (lf 3359023)) (node (lf 7969822190145161560200) (lf 4094074909) (lf 827491) (lf 3228003)) (node (lf 1400995) (lf 14564270279) (lf 132507057873101) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 50033618231379) (lf 139104664395965)) (node (node (lf 86321931657363) (lf 128656685744206) (lf 86321931657363) (lf 86321931657363)) (lf 12416622771) (lf 14698561738) (lf 3522875)) (node (lf 33537319477275) (lf 4094042145) (lf 15638257831) (lf 3244397)) (node (lf 30239724199943) (lf 99740291179273090748661770) (lf 1657386792527921200) (lf 10201374744))) (node (node (node (lf 13624254603) (lf 102266795671606) (lf 13624254603) (lf 13624254603)) (lf 11745444006) (lf 120410953375891) (lf 3326211)) (node (node (lf 47830836371463) (lf 131956025983066) (lf 47830836371463) (lf 47830836371463)) (lf 100617327796375) (lf 139103053766861) (lf 3211591)) (node (lf 10738720918) (lf 11953940565911115726914) (lf 132506789404841) (lf 3375481)) (node (lf 3288670247) (lf 5436448843) (lf 1666395641519816754) (lf 10469810204))) (node (node (node (lf 5301985291) (lf 117660227125306) (lf 5301985291) (lf 5301985291)) (lf 132503030800529) (lf 16443482325) (lf 3244315)) (node (node (lf 118209782145171) (lf 138553901154406) (lf 118209782145171) (lf 118209782145171)) (lf 103916399648939) (lf 6375989279) (lf 3490135)) (node (lf 2214797329) (lf 98531217821732469624815622) (lf 129758144512202) (lf 3383707)) (node (lf 32438747488267) (lf 1695823) (lf 68727329415221) (lf 119857371365406)))) (node (node (node (node (lf 873787397950750854) (lf 14630469667) (lf 873787397950750854) (lf 873787397950750854)) (lf 4094009387) (lf 7583965257) (lf 3080308)) (node (node (lf 3422740499) (lf 15704342595) (lf 3422740499) (lf 3422740499)) (lf 133602810945683) (lf 1794139) (lf 3162419)) (node (lf 32437539397643) (lf 8389107741) (lf 1876195) (lf 3408231)) (node (lf 1417379) (lf 15638077641) (lf 139104396091597) (lf 131951059927056))) (node (node (node (lf 92919001391241) (lf 11677491246) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488486540) (lf 63228026216531) (lf 139104597278908)) (node (node (lf 117108525703317) (lf 119861129461846) (lf 117108525703317) (lf 117108525703317)) (lf 12685090997) (lf 8389369947) (lf 3408193)) (node (lf 846764701413179532) (lf 21475229728) (lf 15503777959) (lf 3375473)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 132507057660081) (lf 133051108442136))) (node (node (node (lf 86321394720907) (lf 117659958689846) (lf 86321394720907) (lf 86321394720907)) (lf 3288719377) (lf 8929206032956583854226) (lf 3482023)) (node (node (lf 84023517438318590189256710) (lf 15436914790) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 828762948696850582) (lf 139103053652125) (lf 3342667)) (node (lf 1318945) (lf 1679561) (lf 1049465172316979368) (lf 3473785)) (node (lf 12416524455) (lf 7315529805) (lf 16443662547) (lf 131951865233436))) (node (node (node (lf 5301985311) (lf 126456320278586) (lf 5301985311) (lf 5301985311)) (lf 1080961229026295952) (lf 1761367) (lf 3490079)) (node (node (lf 7895918115861830975622) (lf 133057014022256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366643826858) (lf 1585318752055590944) (lf 3440987)) (node (lf 88521357631641) (lf 127008023060679) (lf 1941613) (lf 3506559)) (node (lf 90067113590792198824411146) (lf 5302214727) (lf 139104664576213) (lf 128653464518686)))) (node (node (node (node (lf 319495) (lf 15435874339) (lf 319495) (lf 319495)) (lf 7315267629) (lf 132505178595529) (lf 68727329366077)) (node (node (lf 5570453523) (lf 16241279043) (lf 5570453523) (lf 5570453523)) (lf 133603213598867) (lf 12765570287955625001034) (lf 3408183)) (node (lf 32437673615371) (lf 103916399599773) (lf 1892455) (lf 3211625)) (node (lf 1482925) (lf 8560262142083443769480) (lf 8855504637150434525356) (lf 10200834072))) (node (node (node (lf 2885787659) (lf 119858445107246) (lf 2885787659) (lf 2885787659)) (lf 3288719399) (lf 102158438002440724053245970) (lf 3129438)) (node (node (lf 17044108140551) (lf 128657222615126) (lf 17044108140551) (lf 17044108140551)) (lf 16443220149) (lf 68725718605853) (lf 3522881)) (node (lf 8117414157133615890572) (lf 680003) (lf 62129454243913) (lf 3506545)) (node (lf 100616656707719) (lf 120410416439435) (lf 1085497268139327664) (lf 10940022812))) (node (node (node (lf 918828891648401546) (lf 126456051843126) (lf 918828891648401546) (lf 918828891648401546)) (lf 7583703057) (lf 7852499029) (lf 3162383)) (node (node (lf 87421443301511) (lf 16108003440) (lf 87421443301511) (lf 87421443301511)) (lf 101716906541208) (lf 778327) (lf 3490127)) (node (lf 2214846489) (lf 1026937276964864194) (lf 1630362445917470794) (lf 3219847)) (node (lf 11879653513) (lf 15906480331) (lf 16309313747) (lf 10940039198))) (node (node (node (lf 5436219409) (lf 138550948364346) (lf 5436219409) (lf 5436219409)) (lf 63225610018867) (lf 1540282755446259734) (lf 3260709)) (node (lf 1261025489527685140) (lf 4094124077) (lf 63229100089443) (lf 3318163)) (node (lf 88521290514584) (lf 127007486173319) (lf 68726792478797) (lf 10939924496)) (node (lf 102815948431499) (lf 114363102478534) (lf 1103514964915290292) (lf 11677319203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f612f82590f01 0x23fe20884e107f1 0x240619d83410a45 0x240e0c2818b0a49) (w 0x1002482c39506bd 0xe342004907880e 0x23f42d94909880a 0x243603287929217)) (q (w 0x19ca487c76f0e29 0x1dbc35a46738ede 0x244e091814a9223 0x1afa48ac41d0801) (w 0x245e19b86bf8cb6 0x1ae448cc7550ea5 0xcdc48ec6151237 0x24863aa8738923f))) (q (q (w 0xd7a491c3970805 0x1d5438249258922 0x24a627c89278ea6 0x138c27c492b8c2e) (w 0x14f4309492d82ca 0x24c63398700925f 0x24ce32e876d0c7d 0x1db249ac76f0e9d)) (q (w 0x18fc38089378ede 0x1d3a49dc4f91273 0x1dbc354493d921e 0x23ac20c87928d53) (w 0x1b2437f8680927f 0x1c6a4a0c34f032a 0x251629489438cae 0x1d3a4a3c90d0fe9)))) (q (q (q (w 0x24bc31f8937926e 0x252e3a786149293 0x1a72347c9110d1d 0xef42544935926a) (w 0xd141a4856e929b 0x25461b08404929f 0x24124a9c37d0809 0x1dbc39b495587b6)) (q (w 0x16cc4acc76d12af 0x10841af495b8c7e 0xe64018495d883a 0x257e32d86788733) (w 0x1624363874d0e5d 0x8141274589869e 0x258e0d8824292c3 0x100a4b2c1e905e9))) (q (q (w 0x96419b4967880e 0x233c25c87d692d3 0x25b63bb863e92d7 0x25be31f865b0ef1) (w 0x34448949718cf2 0x1f5a4b9c4df02ca 0xd8420149758602 0x1f924bcc47b12ef)) (q (w 0x54a4bdc7e1040a 0x137c45b497d81be 0x14f4485497f89ba 0x137427187ee9217) (w 0x260e0ab84f89303 0x5a4c2c70109f1 0x1a5a4c3c191053e 0x3d40aa46978eba))))) (q (q (q (q (w 0xe4429885569313 0x263618183309317 0x1c562d689570e29 0x18d24abc2650495) (w 0x1ad24c7c2250452 0x16342dd49918d52 0x26562c6856e9327 0x265e3b187650e05)) (q (w 0x54a4ccc32305e5 0x205400b499b81c6 0xb6c083499d910e 0x26863848706933f) (w 0x1cf436e49a38d7a 0x1b7e38486de934b 0x1ada350c6550d41 0x1bca4d3c7630eca))) (q (q (w 0x26a638086f38ede 0x1aaa356c6590d59 0x1ab437c49ab8eca 0x222c40c80168d5b) (w 0x20c44518016935b 0x21ac4048016935f 0x26ce3b9863e9363 0x12b24b7c96f0d4d)) (q (w 0x24924dac4cf0762 0x268c19a4925891e 0x1a4632b8690936f 0x23224dcc48b0809) (w 0x137446949bb89ba 0x26fe3b7869c937b 0x1ad24e0c91b0c2d 0x147431949c3937e)))) (q (q (q (w 0x1d5437649c58a36 0x27263b786e8938f 0x1a8433a49cb8e9e 0x214c40280168ceb) (w 0x273e39e8774939b 0xd7a349c65b0d25 0x272438049d1899e 0x27563b2876293a7)) (q (w 0x1a6232cc6590ced 0x192e33f828f0c96 0x19de45d88150349 0x18d24ebc6c3069d) (w 0x6924ecc51b0a3a 0x1a0a4edc8e71062 0x12aa328c1950ca2 0x3640a74683814e))) (q (q (w 0x277e26f886e93bb 0x1a7a4f0c2050491 0x1dbc36c49e39356 0x1bd24f3c70113cb) (w 0xdc420149e98eca 0x11c409a80b893d7 0xd0c1c140b9857a 0x11c61df84a8826b)) (q (w 0x232a4f6c1c3049d 0x1f6a4f7c8ed086e 0x1db24f8c3030602 0x27ce31f83351222) (w 0x27d643b83010fa5 0x27de3ec830110f9 0x5a4fcc53d0a4d 0x5a4fdc8011072)))))) (q (q (q (q (q (w 0x1fb24fec8831022 0x1fd24ffc4df09c6 0x13fc3fb4a0189c6 0x138c502c7fb1407) (w 0x282627187f2940f 0x92a505c4e30fbd 0x6340e54a0d8406 0x16f41cb85568397)) (q (w 0x1c243bb4a0f8b82 0xe541cd85c28eef 0x284e32b873a9423 0x285620f854d073d) (w 0x1d3c50bc76f0e45 0x286e1bf84029433 0x16ea50ec257066d 0x9441264a1f87f6))) (q (q (w 0x288e3aa87449443 0x1d02026c04d010d 0x1682512c6b50ede 0x78c2e185bd07ca) (w 0x5dc0a74a27833a 0x24443914a2981c6 0x67c16e49118666 0x12142024a2b8332)) (q (w 0x13844c087eb095e 0x7741384a2d89c6 0x189c4d38332945f 0x28c62638317134f) (w 0x28ce42c81b11195 0x1f92518c16d1461 0x7a413d828705f2 0x1c8c3a085650b9e)))) (q (q (q (w 0xe8430b874f0cba 0x13843f5837d080a 0x1fec2f4860f0fc6 0x1d8251ac4e30c0e) (w 0x188c2af8a17942e 0x100c20f87f90af2 0x12c4266835f06e2 0xec400b844f0956)) (q (w 0x28d451683a1077e 0x1fac5058a091302 0x1fec2f487e909c2 0x28d627189ff0c0e) (w 0x28de3a187650d3d 0x28e61a28347095d 0x5a51dc1e3073d 0xefc51ec0f301da))) (q (q (w 0x168251fc4af02aa 0x181c47645a18a36 0x18144614a418c16 0xbca520ca41117a) (w 0x28fa521c2af056e 0x92a51fc1550912 0xe844a84a4583fa 0x291e35a833292a3)) (q (w 0x832524c15702a1 0x292e17982f9044a 0x19ec526c75d0c81 0x7cc527c1950006) (w 0x17ac30b4a5183d6 0x29563b2874294a7 0x295e2e78a370591 0xb3252cc5e91189))))) (q (q (q (q (w 0x1ff252dc5cf146e 0x18244614a5d8bd2 0x181c4324a5f90ae 0xa52fca5f0c1e) (w 0x2902320c6430c82 0x4d2321c1b1050e 0x10043068a61871a 0x341df80f9080a)) (q (w 0x3ac00b4a63800a 0x1a741644a6581e2 0x298c0aa4a678cba 0x29a6016840294c7) (w 0x1742341c68302a9 0x278c1664a6b8bd2 0x24d430c49e385ce 0x298420049358596))) (q (q (w 0x88c1074a61880a 0x287e50f853894db 0x29960708a6314c9 0x29be1278a6d0499) (w 0x298c0d38a6d049d 0xb8440a80fd0596 0xf8c23184da94e3 0xefc20084af095a)) (q (w 0x5dc06f80d9133a 0x20f2539c15102aa 0xb2c53882c90c86 0xcd435a865d0d3a) (w 0x6c441e464384a2 0xa1c1268a719482 0x1a7416582c9034e 0x190c19986b50cba)))) (q (q (q (w 0x5e43c646438606 0xcdc18b82570f96 0x1a7432e86b50666 0x20f4525827b0592) (w 0xbec1994a75902a 0x197417986b514ef 0xb2c07c869d014a 0x29e605d81a70056)) (q (w 0x6042bc826b1181 0xbec25881330c52 0x9a418d81a494f7 0x15e404288c10302) (w 0xe8401685630806 0x29ec34184ad133a 0x1d8c164827b05e6 0x1974329869d0e46))) (q (q (w 0x94419b86b50d6e 0x93c12681e90446 0x190c4378a7514f2 0x215c53987ad14c6) (w 0x5540a880bb14ca 0x205446288a51492 0x28e426f88bf1176 0x190e270897f13fe)) (q (w 0x1ade0c6818f049d 0x1adc51f472394de 0x722531ca390c86 0xa1c52d41c9831a) (w 0x6c427f85e91012 0x2084416880105f2 0x6444188825100a 0x55451f80bb031e))))))) (q (q (q (q (q (q (w 0x181c305860f14c6 0x1f22418ca390c86 0x28c62f484e11462 0x215252dc4e11165) (w 0x138445a4a6389c2 0x181c5188a5a94df 0x13fc1438a569463 0x138445788ad10da)) (q (w 0x13441e3805105ea 0x122425584af0266 0x28c40aa81510176 0x17a43078a630c16) (w 0x12ba518c60714b6 0x28c45374a7380a2 0x20c63218a391062 0x28c626e84e1114d))) (q (q (w 0x26b413d805105f1 0x3cc0768a57080a 0x21640aa80bb0916 0x29be30388d10c1e) (w 0x295c53ac0bb02a9 0x17a45378871050e 0x216446588d109fe 0x182c30784dd119a)) (q (w 0x20c44de8a310c0e 0x285c2b248318c86 0xbe417d81e90c4e 0xbec4b24a1785e6) (w 0x1d8439386270aca 0x1d043a2865d0caa 0xe8450b827b0b9e 0x1d0625584af0962)))) (q (q (q (w 0x131c0b4870509f5 0x28d43a987bb0caa 0x101c492879d0c2e 0x120c20284030762) (w 0x13843f58a091302 0x138c3fd85e90fd2 0x1d043f241698c0e 0x1d062718483850e)) (q (w 0x69c0d8824f0fc1 0x2ec1b0848c92cb 0x1a7c38b82cd0a52 0x173c3a1865312ca) (w 0x17a430787e30e82 0x1c5e30384e30ff6 0x7a42b283a11459 0x28044c087270e2e))) (q (q (w 0x173a0b4c1690c16 0x5a432a87450906 0x17a430787e31302 0x5a630384e30ff6) (w 0x120e2af85790ff1 0x19541af8727083e 0x100c3a283a10762 0x121422185cd080a)) (q (w 0x1fec2f48169085a 0x1fac3fe87f70fd2 0x280450384e109c6 0x181c41889811412) (w 0xd7a0b4c6430c16 0xff42d18643883e 0x12b4242844307d2 0x196c3574655895e))))) (q (q (q (q (w 0x195611486548cb7 0xef4285856f0aea 0x1fac3f4860b0c0e 0x27fc4c08a091416) (w 0x1abe27184e102d2 0x1f2a38bc5e90c4d 0xb22393c7c9147e 0x1abc0aa87418176)) (q (w 0x1aac329869f050e 0x122453980168d57 0x55407980ed0e87 0x1d160c786af1472) (w 0x1d163a283031379 0xb9c3a283031189 0x7a426f82870d56 0xff4299850a8d57))) (q (q (w 0x136c1f483e30ade 0x2a40a782f30266 0x12b42318455014e 0x229443783bd095e) (w 0x5a44bf88bb110e 0x136e35784df09c2 0x136c3a2c0ed02a9 0x1abc0c785c70d56)) (q (w 0x25960aa86ae9063 0x20c44b280f30e85 0x63c2e386ab09b6 0xb2a3a1c6af1472) (w 0x197434e883194ea 0x20fc0d886170e9e 0x232c43885e9040a 0x136c3058743137a)))) (q (q (q (w 0x1abc26e81690d56 0x216226dc5c7031e 0x15ba355c97f0c1e 0x195628583bd0caa) (w 0x183c305885d10aa 0x3ac0aa4743831e 0x12b4231845512cb 0x229442b83bd095e)) (q (w 0x136c3558a390e86 0x138426e81690b8e 0x100226dc6af09be 0xfa42d1835f083e) (w 0x111c2ef856f0452 0xef451c84af095a 0x22ec45288c302d2 0x1d0e26f84db09c2))) (q (q (w 0x181c45988e30ca9 0x13840b48a390e86 0x136c520851f031e 0x181c468465589be) (w 0x136c32a874392fe 0x142c2ba44db89ba 0x22cc471882d077a 0x26f60d885288cab)) (q (w 0xef42ba85df095d 0x28e432a8607114a 0x5a4520851f0e86 0x136c26f84e109ba) (w 0x142c29984048cab 0x205445283bd0aea 0x137c27081691176 0x28e432a85c709b6)))))) (q (q (q (q (q (w 0x64c28b850a942f 0x28d651e8154945b 0x13841de88119022 0x182c51685750786) (w 0x5a426d86550b8e 0x285e3578a39142e 0x28d251ec3030c49 0x182c28585750782)) (q (w 0x26ec518888b1032 0x19542e38a1712fe 0x5a426e86af09b6 0x136e1e0840482d3) (w 0x10aa32ac3bd0809 0x1abe2de85c1072e 0xef44ddc4df1149 0x204250bc4e112fe))) (q (q (w 0xef41e1834509c2 0x16342b84811942e 0x1aee32b86ba94af 0xf0426e88191469) (w 0x285c1a288111462 0x138427187ea9023 0x285e4c083bd1033 0x92a51ac5e70c65)) (q (w 0x1aec39d4a6f840a 0x1cee17d86368d77 0x285a539c58d0c65 0x29c0aa48119022) (w 0x29ee27187e2942f 0x174a53ec6310add 0x18342854a7f850e 0xd242854a818c12)))) (q (q (q (w 0x122c0aa450b8326 0x28c44c084051507 0x15d2542c81112fe 0x181c51f8a2d031e) (w 0x2a1e25783470c16 0x164c1af84cb0959 0xe341a1856f0a36 0x2742544c4050802)) (q (w 0x2a2e25489d18996 0x2a0429986110bbe 0xd0c54481930a2e 0x2a1c2028401071a) (w 0x14ce542881102d2 0x2a1e40884af1509 0x220a544c48902a9 0x2a245434a8d89c2))) (q (q (w 0x26ee27089ba950f 0x12ba299c533150e 0x132c1af4a87889e 0xd0c24283710952) (w 0x15bc2c98819080a 0x282430586070a16 0x20440b4853313fe 0x137c4ce450b950a)) (q (w 0x1fa2299c48b005a 0x2046505801709c6 0x263a542c3950919 0x2442544c19f0bfe) (w 0x1fdc3dd856502da 0x182c5008a0709c6 0xbec4ff86070a16 0x24464c0816909a6))))) (q (q (q (q (w 0x28d2547c4d30955 0x2a462e68a358aee 0xa8a549ca890419 0x292c54982f5063a) (w 0x113c2218405077e 0x2a56303860f090a 0xd7c1b88a850805 0xa8c1a284cb014a)) (q (w 0x26d417c84af0956 0x167a542c6070c1e 0x17fc1af8633083e 0x2a6627187e0952f) (w 0xc74190820d1509 0x28245058819152a 0x5a428589ff1302 0x12c42f38636950b))) (q (q (w 0x1c043a784fb0c2e 0x2a7626584aa9537 0x12ac17a84cb1525 0x206454a8607150a) (w 0x27fc4c08a091416 0x12ba542c1690a16 0x5a454a8a85077e 0x28244c089ff0a16)) (q (w 0x11c2542c8191416 0x1014242837113a2 0x2742238c011077e 0x1014254834306e2) (w 0x149429e88f0952b 0x195c392871b0abe 0xb2c34f86a30ca6 0x67c2ff86350aee)))) (q (q (q (w 0x28045038a0902d2 0x29ec303850b0c16 0x1fda503c9ff0c1e 0x1d3c30b4a9f89c6) (w 0xb2c34e865d1543 0x281c2cf86350bce 0x29ec0d8850b02d2 0x182c5008a990c1e)) (q (w 0xdc4201841f0742 0xd14504835f13fe 0x281e40c89810762 0x1f9414381f113c5) (w 0x281c17d84e30ff6 0x100c4aa848d0176 0x181c265835f06e2 0x29ec0d8850b153e))) (q (q (w 0x182c5008a990c1e 0x2a541d88345150a 0x26040b489ff1412 0x1cf439449e39032) (w 0x26044f184aa8e53 0x6640cd8a9693c7 0x129c1af83990392 0x101420188110762)) (q (w 0x1224242844f0886 0x183c28589e3068e 0x206423886070c16 0x5a44ff89811412) (w 0x18e415f86328393 0x107c54b859f0733 0x8bc319481186be 0x67c54485ff0496)))))))) (q (q (q (q (q (q (q (w 0x110c25384031022 0xec41a28607090a 0x8a4117824a9023 0x894115824a93c7) (w 0x260440884aa9403 0x142c4ff8a091032 0x92a503c1690392 0xac0e64a7b83aa)) (q (w 0x2a16125824f03aa 0xbcc31a82b50bfd 0x2a242cf820f1222 0x107c2468a8503d2) (w 0xd7c1b8840312aa 0xec44088a070996 0x282c28583450742 0x11c4303860b0c1e))) (q (q (w 0x27fc4c08a091032 0x2a520e4c1c902d2 0x20640e48405090a 0x5a44ff89811412) (w 0xba2238ca830393 0x1adc4fd4485850e 0x13743554811802e 0x7244028a63147e)) (q (w 0x12c451a46ab8c1e 0x1c9427d86170abe 0x197432987010e9e 0x101c165869d0d3e) (w 0x20fc20184ff0362 0x28c446687431196 0x11c4305850b02d2 0x294227dc4dd02ae)))) (q (q (q (w 0xab405681d30036 0x185c30c85650a52 0x1c9438d80ff0202 0x194c32b866d0e9e) (w 0x1a7434f86a30cba 0x20ec27f81b10596 0x220445488ad0f56 0x1c9c52d88af101e)) (q (w 0x138427d8a3f151e 0x181c23b850b02d2 0x2ec0a881570742 0x2a1435580e30912) (w 0x3cc076801700a2 0x183c30581c902aa 0x2b63b287248037 0x7c416585650d3e))) (q (q (w 0x13fc4fd88090362 0x208441686b705f2 0x3c0c78191104a 0x3b407986ab0036) (w 0x142c1d081550176 0x6e303860b0392 0x3fe0aa8489095d 0x6c2028a310392)) (q (w 0x1014546401b88e2 0x6e238801b068a 0x5a445d89d10959 0x10041c6834312fe) (w 0x137c00d89bb080a 0x179415882a08203 0x11520e9c6090c6e 0x107c20142a188ca))))) (q (q (q (q (w 0x101c5338a9a855b 0x9ec05285330806 0x55c1df816905e6 0x299442b80bb02a2) (w 0x4041a2881502aa 0x137c4dd897f0392 0x10844e844718036 0x37c20184ab0302)) (q (w 0xa8c00b85330bc6 0x54445d83bf014a 0x137c40a815514ca 0x25fc0e48101068a) (w 0xc8c18e801b1376 0x5a27dc16908e2 0x932299c0df01b2 0x60453c85e384ce))) (q (q (w 0x19dc27d8a4b0a66 0x11c4190831d0646 0x5540ab8a6510ae 0x724285816902a2) (w 0x26ec08083bf068a 0x6c26f881512fe 0xa1c3918a7088e3 0x13ee16582c9034e)) (q (w 0x12ac31b85d70541 0xc043e584d30d06 0x197435a833305f6 0x142c0b484fb0d3a) (w 0x215c05d847113be 0x26ec1df881514ca 0x137c080834512fe 0x7240a881570036)))) (q (q (q (w 0x40627f85648037 0x6e0e4801b02a9 0x16ea0b4c65b05cd 0x15dc2dd41c98a9a) (w 0x13ee237863888e3 0x142e361875d0dc1 0xeb4361875d0da9 0x17a445a43ad869e)) (q (w 0x194e1de84ae8a67 0x292a32bc53b0a71 0x1e5a32ec2f9031e 0x964336c84904ae) (w 0x23f4336469d8472 0x1a8e01581548cdb 0x1c62355c5790b61 0x11a41af46d58eaa))) (q (q (w 0x17040f085568dc3 0x118c1af47258b76 0x9dc0cc82748e4f 0x9de548855e84eb) (w 0x100a3a1c7290ac5 0xd0c20247ab871e 0x1ea43d08016900b 0x20161a288048f43)) (q (w 0xd3c0018a4d0d85 0x9f41428a4e9013 0x18bc15f8602902b 0x206614d82f88c07) (w 0x20f2235c46b0c65 0x22f2440c83b09d6 0x139441f48fd8362 0x145c2844911907a)))))) (q (q (q (q (q (w 0x67401d835e8a13 0x25564db84f48077 0x1cfa4c0c41909f1 0xedc256473f8e12) (w 0xef41fe49b7899e 0x277e03287829377 0x6524ffc6371099 0x24c427a464b8c96)) (q (w 0xf7425549318296 0x24dc30b4a07895e 0x28262f489378c7e 0x1dc2505c93909e9) (w 0x18fc24f8a3193d2 0xe8c1d48808946b 0x292e1198632947f 0x17fa526c3170665))) (q (q (w 0xcca52dc2b50bba 0x15b417c49c19382 0x15e42af4a63895e 0x10e4217880894cb) (w 0x29c629d85c294cf 0xcdc30c8a7984a2 0xad415f82f09513 0x2a46088814a951b)) (q (w 0x24a629e89290c31 0x93a54ac4b70945 0xe842004a7b94f6 0x2a662f48616952f) (w 0x26a625089a909e9 0xebc32786b30dad 0x5ec0a94a9b8006 0x1cfe39f8706953f)))) (q (q (q (w 0x2a8e29f84170b59 0xb22552c17902a1 0x279c1fc496f92de 0x25c40a549e789f2) (w 0x2aa617d82f4954f 0x2132555c6750591 0x16b2556c8490b1a 0x103427c4aaf8822)) (q (w 0x13e420888489563 0x1dbc42687010b1a 0x18fc505876d096e 0x53605d814c9567) (w 0x148a55ac1d50395 0x1bba55bc7110a0a 0x11fc3bbc63f0eee 0x25c64b889129573))) (q (q (w 0x1f0255dc7710c7d 0x12dc25c884d0646 0x27fe25b89ff157b 0x2afe3b187651575) (w 0x27fa560c4b71415 0x1d943b849ff8962 0x1b2c1a74ac38ec6 0x12dc2088aac8d97)) (q (w 0x2ae2556c4f509f2 0x273c38d4ab981a2 0x212429e85230c7e 0x148c49e86188e37) (w 0x211442489cf8a7a 0x1c5638a8522958b 0x20e430383830809 0x14f42088714958f))))) (q (q (q (q (w 0x2b2e38486ee9593 0x2b0e31f8ac30c51 0x54c37680bb08fd 0x2acc3b981570eaa) (w 0x2ae43f084e70c7e 0x139c30488331567 0x2ace1b38ab2959b 0xd9c5664acf89ce)) (q (w 0x196c3bc4acd907a 0x2b4e31f82ed15a3 0x2b1c41d86071599 0x2b1e2578845107e) (w 0x1d8c3b287510c2d 0x15dc25b87518c46 0x20fc2fb884d0bce 0x1f840918a948ec7))) (q (q (w 0x55c3b2814f0dea 0x12dc31f8a0b0ee2 0x1c2c35f8a4c8deb 0x55c0bb84f50f82) (w 0x1bd441a4771829e 0x200400b8987014a 0x4140a846f59072 0xd9c55c87e102aa)) (q (w 0x211437a83c11076 0x20f430488330742 0x1d3c30c41058c0e 0x2b5629e8acd9266) (w 0x21342c68ad79092 0x181c4228495020a 0xf04559883a820b 0x182441983a10dea)))) (q (q (q (w 0x20fc4228607107a 0x1d8c2f286071222 0x53c3f044958ace 0x1f040ab815b1567) (w 0x11d425884d51416 0x200400b80a1014a 0x29243f044759072 0xd9c2088ab913ce)) (q (w 0xe8423a83c11076 0x181c41e86091066 0x21342c688490bca 0x20fc4228105092a) (w 0x1d8c2f286071222 0x1a9a082cac70ace 0x3144b744758d82 0x20d41868ac2892b))) (q (q (w 0x11bc3e085e5130e 0x12ac41c84b1099a 0x2a7442646a79102 0x4141de83c30d4e) (w 0x15dc56385670c0e 0x1a9e0b98a0a820b 0x101c54ec93909e5 0xd8438a4ac38802)) (q (w 0x14f42008407080a 0x20ec1b38ac88e2b 0x20ea38ac8490e2a 0x12ac3b14ac78802) (w 0x1cfc279476388de 0x1044563473f8b5a 0x82c4ff873f080e 0x14f427e85750452))))))) (q (q (q (q (q (q (w 0x15dc40088490e2a 0x1dc238ac005108a 0x2b3c41d477181be 0x182441988451586) (w 0x1c542c6884d096e 0x181c41e87631222 0x2b1238ac83f020a 0x1bfc1b087110a0a)) (q (w 0x10541a786c90806 0x1ffc41b8407082e 0x2b1e424855b1082 0x12dc4ff81d31099) (w 0x1cfa0e9c8010962 0x15dc4248ac70a7a 0x2aa43144ac7908a 0x1da638387090ed2))) (q (q (w 0x1f84564c97d0f45 0x13d40ab816502e6 0x1da630389110ed2 0x25f433c89730fc1) (w 0x1de40ab87a30d82 0x20d431f8a0b092a 0x2b1c2c6884d0ed2 0xf142f2827b03a6)) (q (w 0x20e438a85670ad6 0x11641ad85770b8e 0x18244198007000a 0x20fc0828763107a) (w 0x12bc082c6071222 0x19e60bd815083a7 0x1b741fc84130f02 0x1f843d187750e7a)))) (q (q (q (w 0x20cc55c84950c7e 0x9ec1b386c1907a 0xef42f2883b1102 0x4140e983a10ace) (w 0x1824303883d0ec6 0xb32082c605108a 0x10442d841d388ea 0x12dc208873e8acf)) (q (w 0x100441f883b0a7a 0x211430384a91222 0xf941f483df0aee 0x164c426858f1092) (w 0x210c41c810506be 0x4ec3e041058c0a 0x4be0ab82fb025e 0x1bdc55686290942))) (q (q (w 0x1dbc3aa87010ec2 0xd9c23d86e90dda 0x3440a547159076 0x1d8e4ac863e8e7f) (w 0xd3c386875d0d85 0x148c20785f10a0a 0x1d3c38e85ad125e 0x1bbc3b787090e6e)) (q (w 0xd9c29e847b0dd2 0x1b0e29e8522881f 0x102c37689210b59 0x14f41b3840f08f6) (w 0x1c144e3847c8817 0x1f844cd87a2881f 0x1bbe0ab816502e6 0x1002363c6c7069d))))) (q (q (q (q (w 0x220420547698782 0xf94200884d1076 0x1ffc41b83df0b26 0x21142bb855b1082) (w 0x2112205c849107a 0x111c488888195ae 0x20e4421840b06be 0x1814082842d0b8e)) (q (w 0x136c00b440b8c0e 0x101c54b43838706 0x1c0437b84f3093e 0x1ba4376876f0eaa) (w 0x1e8c3b887e089b7 0x136c23e80c501a2 0x20cc41c88010706 0x12dc38a84b7107a))) (q (q (w 0x244441e88450aee 0x111c2338463107e 0x163c426835f0896 0x1824303840b0b1a) (w 0x210c082842d0c0a 0x48c17641059072 0x102e0ad8a0a8707 0x193429f86ff156d)) (q (w 0x10e400e800314ce 0x23fc23d847f0752 0x1dbc38e86d90dd2 0x13cc38387010e12) (w 0xea6208836709be 0x13ca225c1230945 0xd3a26dc47f13a6 0x87c2c4453f8d92)))) (q (q (q (w 0x1c563ba863e8d93 0x8c21c842f147d 0x14a41fc847b0a86 0x1c7436c86e90a46) (w 0x1c1c38087090ede 0x1b661b384f309b6 0x1104285c50b069d 0x1be638486f88dd3)) (q (w 0xb2238ecad10c7d 0x1c6c422477181a2 0x1c044b384f28e37 0x18fc1b0876d0ede) (w 0x282a400c4b70e36 0xf12488c4b702ca 0x24862b8856f00a2 0x189a4acc0e102a5))) (q (q (w 0x1d9c27a8a95025e 0x4be25b87050dee 0xcca37bc71d05d1 0x25ce30c871d9236) (w 0x2642a184090dd1 0x11fc23d852307f2 0x1cf437687190dba 0xd9c3b987750eaa)) (q (w 0x1ba6319884c8dbb 0x1b64376c4b1096e 0x1b6642087ff106e 0x1f0238cc0d11065) (w 0x18cc25884d50816 0x13da205c911109a 0x28c4250473d9272 0x13f436c47738c7e)))))) (q (q (q (q (q (w 0x20ec49084110eeb 0x102a488c4971072 0x1254564440b820a 0x1441d0827b0dea) (w 0x13f42b8856f0bca 0x20cc560880102ae 0xd6c42489110c12 0x4144228607107a)) (q (w 0x25ca205c40b0fc2 0x135417d87c102da 0x102c42686350c66 0x211408288490a7a) (w 0x20ec3ba89208817 0x16f237ac4971072 0x186412887758a76 0x2a72488c175066e))) (q (q (w 0x4143928407096e 0x24424b9c40b1086 0x1c1c38486bd0eb2 0x213431984b109e6) (w 0x1bd4211878112e6 0x210c2058725080e 0xd6c41e8845020a 0xd9c38d440b8c0e)) (q (w 0x2114303883d0deb 0xe8413d86c08e0f 0x13f4360c56f0bca 0x181c41e83670e0e) (w 0x2b0a383c609108a 0x20ec4a683bd0962 0x102c41f81050e0e 0x12a425884f28e0f)))) (q (q (q (w 0x1b743b783a10e02 0x20dc27e863f0eda 0x20fc22c85c71082 0x18243608607107a) (w 0x2114303883d06ce 0x1b04329883a8d83 0x20fc3838725080e 0x102e08288430816)) (q (w 0x13f431988011099 0xecc200856f07c6 0x20dc37683a91076 0x20f42ad88410ffe) (w 0xea64228849079a 0xf8c20086f51075 0xedc2b784a909fa 0x20f442283a9107e))) (q (q (w 0x13f436c883e8753 0xf8c41d856f0952 0x1c94203841b07b6 0x210c205835f0752) (w 0x211408285c71072 0xfe21d4c607107a 0xd9c47f43cd86ce 0x11bc097884c8817)) (q (w 0xd7c41f85f708e6 0x102c41d83b3077a 0x24bc3a987550db6 0xe842f388391086) (w 0x20e425583c48d83 0x1d543a986168db3 0x1b641de883f025e 0x17dc239846f109a))))) (q (q (q (q (w 0x212439283db06be 0x15bc02883a10d82 0xea42f385d50ae2 0x211408288391086) (w 0x4be303801b107a 0xea617782250415 0x20d2097c605025d 0x1ddc23d447385d6)) (q (w 0x1b061a48a2c8bab 0x71a284c1930a11 0x14742ff41c7831a 0x180628e86008bff) (w 0xa8a286c1930a19 0xd1c22b42a38322 0x82e0c7820a88af 0x832107c18f041d))) (q (q (w 0xd141e2420d831e 0x114e1a38452878b 0x73222ac34708a9 0x14644c541cd831a) (w 0xe061a183808db3 0x8422fec51d0bf9 0xd141e44211831e 0x167e28d859e8793)) (q (w 0xf2a1e3c345078d 0x14642a943cb868a 0x155628c85548aa7 0x168a2acc5190ab1) (w 0x146c2cd45a38a36 0x167628d859c8b37 0xa822abc5190aad 0x63c53642a1868e)))) (q (q (q (w 0x1b760c98a808db7 0x180a376c51d14b5 0x6441d4460388de 0x7e60c381f88753) (w 0x17d22a5c5110a95 0xcec1b745f58a2a 0xebe19e83ae86df 0xa3a0fdc18703f5)) (q (w 0x624146428f8312 0x162e289858a851b 0x11022c3c5130b0d 0xcfc21e4441867e) (w 0x10fe19f843e887b 0x6da0fbc18703ed 0xcec1b641b7830a 0x140e0c5850286db))) (q (q (w 0x1412280c18b0a01 0xdcc50a45058316 0x1c1e27489128deb 0x2a6a35bc6b71509) (w 0x25fc4c14709867a 0x1d560c38a508ea7 0x279a3b6c33d147d 0x1374560476f89c2)) (q (w 0x244619f8a669003 0x26a226dc4df09b5 0x63c549491389ba 0x1936326800292e7) (w 0xa327c64f0005 0x191c00146458c8a 0xe32480028c8f 0x652324c67b0329))))))))) (q (q (q (q (q (q (q (q (w 0x19fc0ca467b8cfa 0x65634081948cfb 0x18fa1a7c6c5069d 0x1d94338463f8ef2) (w 0x19fe3ae870c8ce3 0x197a340c75d0d99 0x1d74332465f8eba 0x1a163ae86848ccb)) (q (w 0x19ea322c75f0c89 0x1d7c1a7467b8ebe 0x1b163a6870e869f 0x1b1a323c74d0c8d) (w 0x1cd400146c78e9a 0x19f639a867c8007 0x1b42335c6ff0cd5 0x1bfc37246cd8dfe))) (q (q (w 0x193637f864c8da3 0x1a3229fc6ff0a7d 0x1acc327468d8d66 0x6360c680168c9f) (w 0x5a0c9c193002d 0x63c00b41838306 0x6460c88016831f 0x5a0cbc197002d)) (q (w 0x1f7c00b46b3903a 0x1bfe41080168dcb 0x5a386c82d002d 0x1efc00b470f9052) (w 0x1d3641280168e6b 0x69200bc77f002d 0x3c0d240098012 0x4e00981a4801f)))) (q (q (q (w 0x140a0d2c80d0349 0xd0428045038682 0x14161a085048a03 0x1402281c50f0a05) (w 0x143c28245018a1e 0x1d761a485088a0b 0x1b62286c5170a19 0xd2436e46d983b6)) (q (w 0x1bb623286ec8dbb 0x64a301c51d0c05 0x202c0c141938692 0x1ace44786b28307) (w 0x1b920d2c8910349 0x225437f46e58fd2 0x1c36450870c8dff 0x1cd2387c89d0e1d))) (q (q (w 0x22643a647358f8e 0x5e3c480168e9b 0x2ae239fc4ed0e7d 0x524240475f89da) (w 0x26cc4f489c7094a 0xe9c1e647659576 0x6642ab85c2879b 0x6423bcc5a1045e)) (q (w 0xcca3bfc00f0012 0x27a455d47bf8602 0x1f7e1d38a348f8f 0x202e2a185451281) (w 0x1ad2406c00d0cb9 0x1d8c2d8481d9266 0x2086326869a8ec7 0x1682412c5970e49))))) (q (q (q (q (w 0x20a62dd85c3045e 0x212453287290e29 0x8cc2cf482d908e 0x324327488f8c6e) (w 0xc543284891819e 0x25fe07981529143 0xcd24c5c81d066d 0x246c30c499b8d6a)) (q (w 0x244fd491b866e 0x2324d4c00f0026 0x15e43b149d384a2 0x279e21684aa8ec7) (w 0xcca50acabf0c4d 0x15743114a2d903a 0x15764ea849f0b9a 0x28c600281350805))) (q (q (w 0x18da51ac5770add 0xc8c31b4a3f88ca 0x296e11485a294a3 0x20ca533c0410949) (w 0x14fc3984a6d8c1a 0x182c42247318b0e 0x19ec38f854a9503 0x2a1607881528e3f)) (q (w 0x13fc4978a1914c9 0x160c4a04a198bd2 0x53423f45838b0a 0x223e44786328b0b) (w 0x16ca549c30313e5 0x1ba235dc3370d76 0x18e2374c5e70bd2 0xafc2ff4a95857e)))) (q (q (q (w 0x2ab613d82f29537 0x2a6e3198a9b0c71 0x15ba55bc0431221 0x86c2c54ab987ba) (w 0x26a2560c5650abe 0x5b44aa49a99086 0x10fe285843e9587 0x142e2588abd0c71)) (q (w 0x1d7c4e385850fc1 0x211441e83671366 0x182430286071066 0x193a2c2c83b1096) (w 0x158c2528047012a 0x299c3274abd874e 0x2af43654a678eda 0x127c1b18369096a))) (q (q (w 0x27a4056847b08fa 0xe9c4d98abb138e 0x16341af884708b2 0x210c41c85770b2e) (w 0x2b1e3ff88371082 0x12c4564c6e9126d 0x20ec21b8ac7159f 0x127c1f884f2958f)) (q (w 0x271c4f489a108f6 0x2b464d98abb12da 0x23fc1b7c02106dd 0xbec10a82ea95af) (w 0x27fc31b8195106a 0x1ffc42085e70bda 0x12642e649ff8962 0xe9c24e850113fe)))))) (q (q (q (q (q (w 0x14fc367871115ae 0x14f42a48547069e 0x20dc42085ad0b62 0x196c20884b3096a) (w 0x1b7c4d98a230c7e 0x27fe499873712da 0x11dc4ff85771591 0x104454e49ff8962)) (q (w 0x2b262e48936953b 0x10cc363872f1582 0x2aec05683a70fbe 0x20cc0658a669583) (w 0xda442286cb0c1a 0x11ec23e836706c6 0x21044ff883d086e 0x12cc25a87ff106e))) (q (q (w 0x2aec4f489b3138e 0xe9c27f855e93ff 0x299e2bb858d108e 0x20f43058acf108a) (w 0x2b44ff8849158e 0x18624ffc83b1576 0x211c2c685bb0a76 0x101c20684091582)) (q (w 0x25b448c89a109e6 0x213441b88411366 0x16144ff8a9d1092 0x1616426883f1076) (w 0x27fe26a84d706bd 0x13f42e94ac78c72 0x2b5e1158638959f 0x1cca56cc6071095)))) (q (q (q (w 0xc9431a4adb8ca2 0x184c0b685e70f82 0x9bc136853b1352 0x104c3c085c10b76) (w 0x268448c84f3080e 0x21344b689b31416 0x11ae234846a95bb 0x2b7e137826d1351)) (q (w 0x2b02533ca671501 0x2b06279840d0812 0x188a570c1730665 0x12dc54e4ae38af2) (w 0x6542f6893695cb 0x15242a3825b0a7e 0x284c20885ad0b62 0x2b9e25984b50e2a))) (q (q (w 0x2b9424b83ef0b09 0x2a6c2bb8ae695d3 0x260c57483590b8e 0x12c4208896d1342) (w 0x1ffc572884d153a 0x2b724c1c841106e 0x11c256ec84d0b1a 0x17a430986230a76)) (q (w 0x27544d9891915ba 0x268427984071576 0x2824560447192da 0x25b44d08471108e) (w 0x260c42488371082 0x299e533884c88e3 0x1614560c3591535 0x2b96426815715bb))))) (q (q (q (q (w 0x104c3c0817d15b9 0x21341f78ae509f2 0x13e42038a8895bb 0x2b743d1817315cb) (w 0x26842e3849714ce 0x2af442347a392da 0x1ffc41b85770b1a 0x16140ab8ae494cf)) (q (w 0xd8c3658a671582 0x10dc23e847b06d2 0x246405687a3107a 0x2b2c37c89a10d7e) (w 0x25b431f89b31576 0x125c1f788371082 0x12cc25a84b10b8e 0x12dc42684b90f82))) (q (q (w 0x11c64c1884908e2 0x16161c8838d0b75 0x1e8e2e083970b79 0x2b621b7c36f07f1) (w 0x104251498388e2 0x14a4011876d0c82 0x275c388850508fe 0x268427984090a7e)) (q (w 0x25b44e386d513d2 0x10bc21c89b31576 0x21143b6c36715a2 0x156c08283850c0a) (w 0x212c3ff88371082 0x299e4c1883d08e2 0x2af61b4801d08fd 0x11c20684091222)))) (q (q (q (w 0x2684251856309e6 0x25b44e389e9015a 0x211c1d389b31576 0x1ffc420857714ce) (w 0x299e4c1883d15a2 0x24843b685071089 0x156c0978357070a 0x1ffc41b88411072)) (q (w 0x10b4425849707de 0x104320476d95a2 0x103420489d7157a 0x27a44d084a309e6) (w 0x26cc55d896d138e 0x299c3b68847074e 0x20f45688439085e 0x1ffc41b88411306))) (q (q (w 0x126447f443988e2 0x1814422476d88f6 0x1db41b388ff9096 0x26cc4b689c70dbe) (w 0x2486302884a8edb 0x211a533c47111fd 0x2b062bb858d0ac6 0x18e428582fb08e5)) (q (w 0x103448880431582 0x126424d8abd07f2 0x271c05686df08f6 0x26cc55d896d0cb6) (w 0x212453383670c7e 0x21044c1883d0eda 0x213425a84b10ffe 0x10e62388439096e))))))) (q (q (q (q (q (q (w 0x10b425884ab107d 0xd9c4d989c708f6 0xf541e883f888e3 0x16f456f842a88e7) (w 0x2a6c1ac835b0b76 0x179c15f86130a76 0x193a215c6390c66 0xfe61fc8045003a)) (q (w 0x11c641e843908e1 0x246431f86bf1511 0x11023b6c4071366 0x260e23d847f0132) (w 0x299e4268a0911fd 0x29b23b6c4f10ed9 0x10ec1fc4ad18196 0x1b1c1b1847b08fe))) (q (q (w 0x294c26486fb0dfa 0x1ffc41b884111fe 0x1b7c4d98919138e 0x268427c816d0c36) (w 0x51c55946fd92da 0x2b2423e80bb1567 0x1bf41e8855f11fe 0x26cc4e3858d108e)) (q (w 0x55c2bb8abb015a 0x1bf64b689a109f2 0x26422083f90dcd 0x299a1fcc47b08fe) (w 0x20f421c876d0dfa 0xf7c1e346fd88e2 0x2ec0ab8ab28edb 0x11fa559c47d14cf)))) (q (q (q (w 0x28244264ac994ce 0xfbc47f85c70856 0x26cc48c84710962 0xb2453644718dfa) (w 0x24dc533847d0b96 0x26cc4e3863f08ea 0x10444b689a109f2 0x20f423888491242)) (q (w 0x1b1c37d84c88dfb 0x1bee37e88448993 0x1c6c23d85c907f1 0x1bec28f8367125e) (w 0x20f421c87ff106e 0x26cc48c89c70822 0x11c4424896d0dbe 0x1bec22d8ab28df7))) (q (q (w 0x25b44e389a109f2 0x11c442484111366 0xedc2b74471907a 0x282442546fb8b1e) (w 0x13e237ec4710c0e 0xe94264816d07e6 0x13fc2e6855f0bd6 0xd7c1c2860b108a)) (q (w 0x211c255842d0886 0x10ac2bb858d0b2e 0x20dc42088431072 0x288c23884b107de) (w 0x2aec05689b31232 0x1bf4426896d1342 0xe962e38439107e 0x65429e86cd06dd))))) (q (q (q (q (w 0x5b426483d104b6 0x16b42d885490a8e 0x24dc2f686e90aee 0x12c43ff88371082) (w 0x13e438a8a130dbe 0x294c4b689a10822 0x11c423b83a51092 0x10e437e89b31232)) (q (w 0x1b2212dc47115b2 0x14f42d685b307b2 0xf641e8855e86df 0x7d41918834874b) (w 0x1b2c2f3864f0c6e 0x1ffc41b88410c2e 0x21142b18ad114a6 0x11f41b3836907e2))) (q (q (w 0x12ac3e0842d08f6 0x15dc2c6884702da 0x102454c884d0856 0x2b44d084f3081a) (w 0x25b450589c71232 0x20fc1f789b31576 0x2a74424883d0872 0x1f021e8c5c704b6)) (q (w 0x2a6442684d302da 0xf444d98a0b1232 0xf4612d8439107e 0x282c47f83671591) (w 0x20f41e889b3138e 0x1bbc50543d184b6 0x13d212dc3d104b6 0x268c27a43d1932e)))) (q (q (q (w 0x17a4571442b8666 0x11c61e184ac8873 0x16b617c83210419 0x1b2631b85dd05e5) (w 0x2b0a207c40f09e9 0x101c2dd46cd8602 0xbd415882a28dd3 0x186237ec2f90ddf)) (q (w 0x13cc382871b9232 0xe6c4c947058a7a 0x1c6c39c4835872a 0x14f438284b306de) (w 0x1c1610482f486df 0x11ea38dc0af0155 0x2a4406473986ce 0x23fe1e384ac901b))) (q (q (w 0x248626884cd06bd 0x15bc2ba83e914b5 0x10b41d0827694b7 0x241213bc4ab095a) (w 0xcca482c46907c6 0xc0c19a4a678606 0x2ace1d084ac94db 0x2b0e4d98a230b99)) (q (w 0x14ec2934ac989fe 0xafe15f860095a3 0x18e2300c15702a5 0x4322cac595064e) (w 0xc9c4d44ad9806e 0x55c04449a9864a 0x12e42ca87c095bb 0x10dc39c45958962)))))) (q (q (q (q (q (w 0xf7c25447398eee 0xf8c1af44a987d2 0x2b8e02d808695bf 0x12b2572c5990c69) (w 0xef42004a5b94b6 0x12e02583ac95cf 0x1c24369834b06d9 0x9402480950c9e)) (q (w 0x11f423d849f0942 0xeb6114820a8697 0x1b4e130867b0d29 0x2ba623784651299) (w 0x12b2575c3bd14b5 0x5d43c04aed9242 0x11ec012836c8f03 0x10dc1a54aef88fa))) (q (q (w 0x2bc6376863a8697 0x2aa579c3bd0959 0x249c27a40b18162 0x15dc54b855e924f) (w 0x2bd629e8618952f 0x149257bc35909b1 0x241a57cc545035a 0x172c1644afb877a)) (q (w 0x2bfe296840295fb 0x55c0b281510fc1 0xdb249cc93909ea 0xf743704b018042) (w 0x17561b085d48dc3 0x16ea1d9c3b31229 0x106c3214b0387be 0x20d4235835e8c87)))) (q (q (q (w 0xd6c249446b8b1a 0x107c4f54b0586ae 0x1de61ef877893d7 0x1c92581cb031051) (w 0x108c20147798ef2 0x15bc1ee8726960f 0x4142eb85df0c66 0x4164218839025e)) (q (w 0xd2a1eec4470955 0x13d438089c90de6 0x177e34c828c8697 0x284c2b08aa30095) (w 0x2aec38a882d015a 0x96c41b884109fe 0x12e42388490af2 0x26cc4e38b0108fd))) (q (q (w 0x1b2c4eb86811122 0x1a6626284c1082e 0xec4291853b1051 0x1c9e201840106c2) (w 0x13e4414c36112cd 0x1d644e489a108fe 0x96c41d86170e9e 0x22462588af2905b)) (q (w 0x20ec49c84b7107e 0x12c5404aa384b6 0x12dc26284c11546 0x2a06426884b1272) (w 0x1a041b689e708f5 0x105c34c89d70002 0x1ffc41b884109f2 0x20fc26284c10962))))) (q (q (q (q (w 0x1c0412d8939096e 0x12c4b68acb1266 0x2124540883d15e6 0x1304258825b1076) (w 0x24e425b883f098a 0x24e2000c84d1096 0x12e12d883b1122 0x1b5427c84070e4d)) (q (w 0x13fc49989b30e02 0x12dc41f860b108a 0x20f4423884d1272 0x12aa1b6c25b1076) (w 0x1c6441646998892 0x2a8c1b685e90c1a 0x64258001109a 0x157c30e89e70b99))) (q (q (w 0x13e420384010742 0x2aec38080ad14aa 0x442284ff1266 0x24e425b883f0962) (w 0x2a8c423825b1076 0xd7a000c84b109a 0x20e4540844313d6 0x12b41d884ab1086)) (q (w 0x20fc12d883b0962 0xdb649c884d096e 0x2a844e48a7508f9 0x10b41b6883d0bd2) (w 0x1f8441f84b10956 0x24e425b884b0002 0x13e2000c607109a 0x1144255436d92ce)))) (q (q (q (w 0x101c4f389788c3b 0x25b43808acb09f2 0x20ec000883d1266 0x213425b883f04b6) (w 0xdb2000c9390962 0x96c41d89330e02 0x20f412d883b06f6 0x15c41e0820a86db)) (q (w 0x16342ca850b0ade 0x14ec54b85ba8a17 0x101c20183610a46 0x1c0405686d509f2) (w 0x13fc4998abb1366 0x1b04440850b108e 0x20fc425836d108a 0x96c41d89390002))) (q (q (w 0x13e4414847a86db 0x24cc4b687011596 0xdb421b825b1076 0x2a6a1b6c83f1096) (w 0x24ea2cac35b0b2e 0x12c44f34719880e 0x20a61b689390e4f 0x175412d84031075)) (q (w 0x1c64414860b107a 0x2b452a82768bab 0x20a642384ff1576 0x12c4414804b06d9) (w 0x21141b680011272 0x264a025c84b0baa 0x26a40978551083e 0x163453986390bb6)))))))) (q (q (q (q (q (q (q (w 0x12e43e084b10a16 0x14144bb8ac4825f 0xdbc4eb84070cfe 0x18140828845070a) (w 0x21042ad812f1092 0x186c12d883b106e 0x12d4000804b0b8e 0x41649c883f0966)) (q (w 0xf22097c82506bd 0x10040978a3106b6 0x2adc560436d8c0e 0x11ec23f849901a6) (w 0xe1420183610b0a 0x101c57a884906da 0x268448c80ad09f2 0x25b44d98abb1596))) (q (q (w 0x181c4198845107a 0x20e408286090c0a 0x20ec3ff88411086 0x12d4025800104b6) (w 0x167a082c939107e 0x16ac19b436d86b6 0x246435a84f90c32 0x25b44d989331342)) (q (w 0x27ec1ba840286df 0x11441af84ad077e 0x210c41c84ab088e 0x1c6412d883b136a) (w 0x402589390962 0x10dc23e4001820a 0x41621b847a8097 0x1f040b28aa50fc1)))) (q (q (q (w 0x43c0800102da 0x96e2f489c08003 0xbaa24cc0eb029d 0xbec4f9450b8d5a) (w 0x17562fc86348b57 0x11522edc65b05d5 0x3cc0aa46ad8152 0x1f0610182f48f03)) (q (w 0x26323f0c20505f1 0x15242c147ff903a 0x82417c45838a8e 0x12e40bc87c2904b) (w 0x1dc42a48298f06 0x1a540338260905b 0x108c20042618cf6 0x46c08f864e8d2b))) (q (q (w 0x20ee18883329073 0x20fe12982550c91 0x210608e81210c99 0x1b32421c3d70b15) (w 0xbf419948458972 0x94c12a8194908f 0xbd415882f8909b 0x24cc180899a9103)) (q (w 0x4c00789cc9123 0x12e4489493990ba 0x24e600489389227 0x92a4b3c06710a9) (w 0x81417a497984d6 0x26a62dc824c9337 0x26a24f3c0d902a9 0x73412749a98a5e))))) (q (q (q (q (w 0xac431b49eb94f6 0x2a061e4840093f7 0x184254bc26b0499 0xf22284c5090bca) (w 0x2a8e201840507b6 0x15d42b883df0789 0xc8c36484aa956f 0x217449c46c989a6)) (q (w 0x1f0c55287e29273 0xbca560c16d02ca 0xc8c09d429f853e 0x96429e891a958b) (w 0x2bd629b81cc9237 0x24f630c893d0a4d 0x2c06016848b01f1 0x17a584c1db0399))) (q (q (w 0x17e09c813b0462 0x93a585c37306bd 0x5ac3dd4b0d834e 0x2c3e4e884aa82d7) (w 0x1582588c41f07f9 0xad41514b138aee 0x6641328a0e962b 0x93c16782f8962f)) (q (w 0x2c6e05281909633 0x12bc256846315bd 0x2c7610b8a4e95bf 0x1c8a58fc2030df9) (w 0x6341274b218382 0x9bc0474b23831e 0x15d41d6856e964b 0x2c9e1c98108875b)))) (q (q (q (w 0x1014200838d15bd 0x6cc0d58a4e9653 0x6ce52a85d08357 0xb1a595c6930485) (w 0x1a3c1214b2d850e 0xd042878a4e8d1f 0xc3618687d6949f 0x185215fc62f057d)) (q (w 0x134c256462f8bd2 0x16b62d682f2965f 0x12bc22a84630959 0x1400680f89663) (w 0xab61ba82ac9667 0x2cd61af8447161d 0xd642658a3f161d 0x101c5384a3f9472))) (q (q (w 0x9f418382e6966f 0xe461c88134860f 0x173a59cc537049d 0xf7c2ba4b3b89fe) (w 0x1a43cb4b3d8ae2 0x1dc3be4b3f9162 0x1943c54b4180d2 0x11f25a0cb410fd6)) (q (w 0x4443eb4b4381a2 0x15c25a2c87b0ff2 0x5a431f4b478b22 0x1a2a5a4c30302d3) (w 0x1c320fbc1f70c9a 0x2d2e471800f0012 0x21d400780091361 0x3c3724b4d8026)))))) (q (q (q (q (q (w 0x1fcc00987f30012 0x18d423785fe969f 0xf942d04b518c72 0x185a5a9c5bd0b86) (w 0x280417a4927924e 0x2d5e05484ae96ab 0xbd25acc2b705e1 0x13ec2ff4b5b8642)) (q (w 0x2c5e2cc8b1689f7 0x2d625aac1fd16a9 0x13ec2fe4b59855e 0x104c20c88b089f7) (w 0x12dc25c87da8bfb 0x5c420c892896bb 0x2d7e25c87c49253 0x140a5b0c58d0b79))) (q (q (w 0x1dfa5b1c6510e26 0x2d9646d879504c6 0x2d9e2578a07078d 0x28e43c08745031d) (w 0x1a43c14b698406 0x2db658d815496d7 0x2d743e684c711a5 0x2dbe2f488f296bb)) (q (w 0x167a5b8c4ff10bd 0x6ec1264b7387d2 0x2dde0e2824e96eb 0x2ada5bccb75169d) (w 0x8142ba4ab7840a 0x1426302850896f7 0x18da5bec5790fed 0xaec5b9c63516e6)))) (q (q (q (w 0x2e060e2824c96ff 0x7f41018b79031d 0x9325bcc24b0fd2 0x9945a74b838056) (w 0x274426c4b8584d2 0x136623789ff07c6 0x16ba5c3c41109ed 0x2e2e12c8b898a7a)) (q (w 0x2e36136826f169d 0xbd25c7c0390211 0x2a545394b918646 0x136431c4a958b1a) (w 0x6c35344d98c6a 0x2e562c686349727 0x128a5cbc3a70fdd 0x109c1af4b99874e))) (q (q (w 0x245e12889169737 0x15825cec3250c6d 0x12dc3f74b9f83e2 0x2e8e3a585f49743) (w 0x2e964ff83270c79 0x1c525d3c1731315 0x15624a2c4ff128a 0x183c4ce4ba9872e)) (q (w 0x2eb60f482469757 0x1fea5d7c2070495 0x76c1264bb18c0a 0xf244844bb383c2) (w 0x80c58d4bb586ae 0x1b5a5dbc2f305ea 0x5d43be468d8d1a 0x13c03046d782ca))))) (q (q (q (q (w 0x2eee05a810e9773 0xd7a4b3c9670f05 0xe740874bbd8bf6 0x14321cdc5570736) (w 0x145c36e439d8692 0xafe23782be8a1b 0x1b8236ec02f15e9 0x13a422546e1868a)) (q (w 0x1dfe009877e8897 0x12a276c4ed1685 0x37c54f404b89ca 0x2c5e0d08b1695eb) (w 0x1eaa1e6c4e70799 0x138c4b647ab872a 0x2efe0bc81529687 0x10fa527c18b149d))) (q (q (w 0x139c39c443f867e 0x2b7e51c8ade8e73 0x28fa0fbc18703ed 0x6845d24a3f86ba) (w 0x2af62758abc974b 0xf722c1c5110b05 0x6140d544cb8996 0x202e288880a8357)) (q (w 0x1d925b2c89916c9 0x13741a544ef89de 0x15c402883c48697 0x6943bf43c58ade) (w 0x41627281048ecb 0x2112272c4e1170d 0x3458f477f89ba 0x2a762708a9c908b)))) (q (q (q (w 0x10aa3efc4e70fbd 0x8a42cf442b82e6 0x191c331807a963f 0x2d3643a8b4c8cc7) (w 0x2ca25c3c4ff0a49 0x14c45844bc1877a 0x104c3cd4531805e 0x104c3e44bc3916a)) (q (w 0x8a410747c98ef6 0x149a5e2c56b00a2 0xd5c2d0490f921e 0x2f26107824a978f) (w 0x9325e5c3670a4d 0x14ec4874bcd834e 0x146428d85bc921f 0x2f1e5e38556979f))) (q (q (w 0x2f465518bb50269 0x23ba5e9c05114c1 0x183c3f64bd58a7a 0x2f6602d808c97af) (w 0x15c42b780510415 0x3ac0788b228417 0x24261de890897b7 0x168e2b88b3d0b45)) (q (w 0x23a25eec53d11d9 0x4c5914bdf8a7a 0xf045304be1801e 0x296446143c1800a) (w 0x2f8e1d3856494b3 0x1824abc1fd12ad 0x166431c43eb87d6 0x2f9e21b85cc97cb))))))) (q (q (q (q (q (q (w 0x2fa62cc84fb15c9 0x64a5f5c2050ae1 0x145c004800f0026 0x2fbe148876497db) (w 0x23da5f8c0130319 0x1ac25f9c8f90bd2 0x2d5c17946b18cfa 0x191433380d496af)) (q (w 0x2fd60e0824c8ccf 0x17fa5bfc19f16fd 0xdb65b98b5106da 0x2fde1b6822f16a1) (w 0x2fe62d1822f0ae1 0x2d4a5fdc1b90499 0xe842574bc7978e 0x2ffe028840097fb))) (q (q (w 0x1c5a600c29106d9 0x265c38b4abf957e 0x1ddc025499789ea 0xfe2601c7ef0eef) (w 0x160c30943f986ce 0x301614382c88b07 0x18da603c31d05e5 0x7f417a4a4b9496)) (q (w 0x4c004818e9813 0x3c00489fc9817 0x2152606c8ab0026 0x27f2607c8ad0362) (w 0x4443e64c1180d2 0x304e27f88ca8223 0x44260ac42506bd 0x69c5d641118246)))) (q (q (q (w 0x1e6403488b2982f 0x34406087ac9833 0x213c0f888609837 0x307e00d8a0a983b) (w 0x1cd639a84b91359 0x1eea5e4c0051791 0x215a610c1190246 0x306e60d87a50186)) (q (w 0x1bfa611c00f002d 0x235c00780130012 0x2d2e0098b4a984b 0x158a613c0650fed) (w 0x1e52614c5770742 0x2cac31f4c27984e 0x1e6403287fa9657 0x30b621185c29857))) (q (q (w 0x2c72617c0d10595 0x29ea58ec2430086 0x7044b04c31840a 0x30d606f81549867) (w 0x25461bc2850599 0x2fe65fc824a9873 0x30ee06e80e7031d 0x9ca61ec98d11e9)) (q (w 0x30fe046808903be 0x31063d9815d0fe9 0x232285c50b0945 0x1fb2621c235045e) (w 0x14fa622c78d00ca 0xc444504c478982 0x312602181fa9143 0x90a625c9770a4d))))) (q (q (q (q (w 0x13043654c499892 0xf0c2ba4c4d898a 0x311e2628c46989f 0x2d8e2f485f316c5) (w 0x6da628c29305e5 0xc7433b4c538046 0xf642c44c558642 0x16265ba899c87b3)) (q (w 0x28b262bc7290ac1 0x31660b284e30606 0x2d2262dc11f0c81 0x31643f64b498036) (w 0x176e2ed863e98bb 0x317e13482650ced 0x318627181651459 0x92a631c1e91691))) (q (q (w 0x31744374c6584a2 0x319e00d893298bb 0x31ae1998c698d6a 0xbc5514c6d8606) (w 0x93c4f5800518df 0x2924636886e98e3 0x6f41264c5d98ba 0x31d600d893a98e7)) (q (w 0x2d8263bc0cd0c81 0x9444c54c798a9e 0x28b617d8a2c98f7 0x274263ec6051179) (w 0x6c63d4c7f8f46 0x320600d8a2c98f7 0x320e00d85e7126d 0x18dc642c4b1183d)))) (q (q (q (w 0x2314643cc811906 0x6c4f94c8998ba 0x1a1634286489917 0x2aea4c5c01b1315) (w 0x5946444c8d8036 0x6c31f4c8f8fda 0x324e35f83329923 0x323c64aca4918d5)) (q (w 0x32660bb8150992f 0x31744628c830c6d 0x32762f38a729937 0x326a64fc12715a5) (w 0x1c2a64bcc9705f6 0x6c0b684f71926 0x1f2c25885c1080e 0x106433c878c9927))) (q (q (w 0x1eb435e89a109ee 0x1eb264dc42b0666 0x12c46478c991726 0x6c3664b93992e) (w 0x2e4c3e58c970962 0x2c22366c25110de 0x9342e18bc90a5e 0x324c203858d0b32)) (q (w 0x230435e89a109ee 0x6c0b68c9b0666 0x12c46478c5d118a 0x2e4c3e58301192e) (w 0x1922366c6cd10de 0x1dc45243098612 0x1fb462c88c49727 0x7406b4c5990de)))))) (q (q (q (q (q (w 0xa1441f866518bb 0x6c416382cb04fa 0x181450488c28ccb 0x199445e801b118a) (w 0x11d418186bf15c2 0x22e440981410c7e 0x316400d88c50ffe 0x21bc42b86cd107a)) (q (w 0x2b461b08ad08fff 0x11d41428c390ded 0xfa41af4c398c7e 0xb1a62cc5c11422) (w 0x5241664c8f8352 0x316e08d8c5a9927 0xc2c0d781a90c92 0x2b4c17383071926))) (q (q (w 0xc2e31f865b08ea 0x5a263bc0c718ed 0x1994198416983e2 0x18fc35f847515c2) (w 0x1e8c4db8b349927 0x94412c88c10b1a 0x2cd644388bb0662 0x204c45c8c611925)) (q (w 0x20f443788570036 0x19ac62e4c938d9a 0x954129827d032a 0x2b8419882c70596) (w 0x318461c86bf08ea 0x21bc40988b90c7e 0x6c366883d10ae 0x2cd42b288be9873)))) (q (q (q (w 0x12433f88b70a06 0x9f440a883f024e 0x94c11d82e705d6 0x26ac05686bf0662) (w 0x22142e38abb0c7e 0x1ffc43788131172 0x215c0d481af0036 0xcc259ac6cd107a)) (q (w 0x26ac35f82e70476 0x230c1438abb0c7e 0x215c4378c39166a 0x2cd600d86cd107a) (w 0x2cd261cc1650fd9 0x117c2fa4b359926 0x1d2c33286170d4e 0x95440a865100d6))) (q (q (w 0x2cb41718243003a 0x11d448c82c70596 0x6c431f89b30d26 0x31f4332c2fd05fe) (w 0x1ffc30d801b166a 0x21bc42b86cd107a 0x317644288b91026 0x10f432681ef193d)) (q (w 0x173c2e985eb0132 0x7be3688abb14aa 0x31d44b488430ac5 0x35c32681730092) (w 0x7c45698c5b012a 0x19fc39981ef0a02 0x65432486510cd6 0x11d45968c8f035e))))) (q (q (w 0x18fc4b780ad0d7e 0x317446182871576 0x204c45c88850cca 0x186c366883d10ae) (w 0xbf417f801b0ffe 0x173a06bc86f166a 0x1c440ca85010bda 0x1c4035864c83df)) (q (w 0x19ae2fb86368ccb 0x1fb233fc58d0b81 0x11a462c46cd9836 0x2294034878c8e23) (w 0x1ffe2128b9a8e67 0x421c1f105cd 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,95),(29,7822338328240803946633),(37,1540294300586926102),(38,6494024117452704669832),(47,66498447071048940081250442),(86,3416427),(88,7859258829188820549779),(92,121508719665298),(107,117660227911766),(127,120410953302175),(128,13355960682153647882282),(130,1540294300586926150),(136,981870484633411611),(151,626470506145563411690359947458),(154,1035945575462789254),(166,10738720791),(180,3948026603128125538351),(181,711654505246343185),(193,80273610948643),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,873793445264703622),(210,107214464712872),(213,2089335797133173826439968242941962),(217,1878064824006098994),(219,10847144907794660253702),(227,819750800968704134),(228,1085497268072218825),(229,1035923583082487942),(230,1035927981128999046),(233,1950088878576943126),(247,67133518563449852033142546417290903586),(251,163425616307353245215308726278),(252,10994736874783114616842),(253,10994736881380184383498),(261,8707921672960638042284),(262,1053937981860438154),(263,1053944578930204810),(264,1053944579064422538),(301,68727194746912),(304,18611220377559431438428876180721778719),(314,131953275027600),(315,916185046192899940984959098978),(326,11289668611578937106450),(327,11289920815357093109778),(335,133603280773267),(336,1103514963975757970),(337,1089971177462849682),(342,132505044328583),(351,134706416558269),(387,11585118260682304167978),(388,960671695881713977011655163933),(389,170157800717126471842226497721177003540511),(390,8855139785649448001595),(421,19109802627393729415825154918708428832),(423,14499591248083033849922),(438,76473487395749536770457772),(439,7584071712),(448,1035941177416278150),(449,11584965138294637936671),(456,1049465171377447046),(460,139104060407989),(461,70428415323580756971954324),(462,16242262243),(466,1630361895557636173),(468,851278747542053002),(470,8670987639222433071242),(471,12175328513094859710474),(473,129206509478033),(480,1058472370632253579),(482,8707921672962785788108),(483,1053955576194228362),(484,1053962173263995018),(485,1053962173398212746),(486,100949254004974105169363023),(488,209463274078240),(492,2515288693821595332952751874785324),(494,133605428519125),(501,1067447680156934282),(508,3813882065134531191873953630735951853125124130),(517,12322934004626561294410),(519,3468402264857372786710),(533,51683221012505),(540,14020088509202183315548),(542,12470404365078758055954),(543,282280555275775397087943393298),(544,12470512453668838203410),(549,12765561280205473407007),(553,1089990970954121427),(554,1089988771796639890),(555,1089990970819895442),(565,76473450479740094625972418),(568,129207382007947),(569,12322848430735546228806),(570,3547447),(577,896341129821526332853537292318),(578,11585073225236054728730),(586,423386197420032025),(588,100616052662419),(596,130306826453197),(612,2515266406971510306941989988876316),(613,139104530161877),(620,76473265980763713637466300),(621,414378999843176470),(626,1585329197416046624),(630,1540278906819895327),(631,27506272499040244306853919),(637,1103514965451964596),(640,194620672491619),(641,194621209362531),(642,194621209395299),(644,604188190048847275151204991154),(645,232760536037143348928926007322),(646,1859767),(664,128106460790951),(665,1135020363647705166),(671,14942313105852063088706),(677,13282160193960348811304),(681,131957033582792),(682,1080992019110232232),(683,128108541313192),(684,131957033337000),(686,567652471836953652352421959925243681923154),(691,1657386792527716400),(705,7626495531045867648396338991104034),(706,132506990485703),(707,13429734148749316948012),(708,64684025391519459930357846),(709,13429788193594314162220),(714,1139543762806735053),(717,1135039063399416012),(718,1135039063399415980),(719,1080994218401956012),(720,1135037413930401964),(721,9298240006267967209642),(725,103910157451296),(726,9335106446426121814154),(746,1139544312226742453),(749,423371354281426970),(751,14757656497436332810258),(753,96218610188433),(762,13724936101522781667380),(766,131955220422673),(767,134706416484532),(768,10671538209),(769,16443482301),(782,133605428519059),(791,206716575572072),(799,3539038),(800,14351864145614343323654),(801,8892357580805304344770),(802,14499438098204019736582),(803,14647012050793696149510),(804,14315123789751604543522),(805,2312442300355490579888528234397714),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,129207314825423),(810,129207314800838),(811,1040455772025438313),(812,3514655),(813,3547451),(814,1053945129088696458),(815,3186959),(817,193138595101796551330933850118),(818,14942159963120948469778),(819,1338772741642229448518014897045510),(821,1139544311153205436),(822,131953073455153),(824,3416349),(825,3383583),(826,2547999),(827,963869287847886934),(828,10671562897),(829,14499591230488700059682),(830,14794739135668052885538),(831,1139543212648169648),(832,3187015),(833,120960977199251),(834,10884029392041627942946),(838,2711851),(839,1445681871819456550),(840,3481903),(841,3547439),(842,132505044336785),(843,3186995),(844,120960977641619),(846,131951059410991),(848,3449143),(849,11208482951),(851,6308986905),(852,3383611),(853,13577366650333239574576),(854,1089988771796639923),(855,8892393606303452627088),(856,11695686131284848214050),(857,80273610948709),(859,1035927981598785687),(861,508963937866612768),(863,3547457),(864,16242229475),(865,1612350795918622790),(866,3252579),(867,14647165200672710262850),(868,1139544311085883549),(869,15052993570294320398402),(870,7896026205551489368087),(872,3318099),(873,2271877479334687806636249575604240),(874,3449191),(875,10604380193),(876,15637995687),(877,1053944579265749130),(878,109413622153383),(879,3514703),(880,1026942225639629000),(882,711649014735487006),(884,132506990739537),(886,16443400371),(887,8929066404873313271954),(889,3383643),(890,8892371093803075444872),(891,423371354281492506),(892,3514715),(893,1085496717980950733),(894,1089973926376063122),(895,1035908187906162790),(898,129205234262155),(899,10551947470165694996502),(900,262466865186225991416331452422),(902,1089951383434608754),(903,1080944184179867760),(904,72846193342493847952310448),(906,3473502),(907,1711436585595797564),(908,14026522656),(909,7748434238013615292563),(910,25300533280),(911,2271889873848535090615370251567138),(913,1053944579131490442),(914,8892393619499203035336),(915,14697603155),(916,3481963),(920,2271899778577775247328590166507564),(921,963883579619328047),(922,8043483057952845250653),(924,517970588104056911),(925,139104597278781),(926,51683221176352),(927,10551929453568162258970),(928,170434436194354),(929,1914089222441615402),(930,14429708435),(934,1053922586415644778),(936,68727262249052),(937,1585386929964458064),(938,2170465435547780508135207559380998),(942,15705358563),(943,47833453879327),(945,4612194984015461744688),(946,1026919683100868776),(948,129206576603275),(950,1067481768373346442),(951,360331405865566240),(952,1396163716932059167),(953,423388948615282714),(954,132506990280809),(955,517965640301731862),(956,623994626214575619725585899720),(959,50031738880029),(960,14429708423),(976,684627416971264024),(977,132506990485680),(981,14564319433),(991,175925820129309),(992,103366643802251),(995,2842718),(996,927827294809628700),(1007,481935743771099215),(1008,129205167079599),(1023,8892357580805304238225),(1024,8389353504),(1026,1695939),(1028,2028448957264014187361744988487686),(1029,259998541189180248672323338274),(1030,1053958323832209555),(1032,873778601320824878),(1034,16616688732438838669006218255830958086),(1036,133603213631658),(1038,2629726),(1040,11326598117525976858630),(1042,129205167079563),(1044,55012065360180836074700816),(1046,927841582420713503),(1048,170434973065254),(1050,1139543212648243401),(1052,123615100291544634567647238),(1053,175930249486368),(1055,14315123789751940145186),(1056,122407096840658888262115334),(1057,11585037196439035723823),(1058,1089973926376104075),(1059,175925820301344),(1062,14905419600110645796898),(1088,12550840490),(1095,9335151511563212128460),(1096,423370803787333661),(1104,15089999657227509891106),(1150,8486466091509342396455),(1151,8634067138824441004170),(1152,196819561537603),(1153,196819561537571),(1154,1026942225639678146),(1155,13893189713),(1156,129207314800841),(1157,13577587343757813801040),(1158,1035907085977903135),(1159,1860114746121437222),(1160,2028466291749516060052333485178886),(1161,409872648215175194),(1162,113813212446865),(1163,29059588128),(1164,3449209),(1165,62129319567392),(1166,21542895720),(1167,63778654126112),(1168,8412710713539151020189),(1169,128106997817542),(1170,8412692696941886718105),(1171,63777983397920),(1172,508963389050134545),(1173,63777983299616),(1174,23622975519),(1175,206715971575911),(1176,3468402234617380421654),(1177,3383390),(1178,57178295943190),(1179,950366),(1180,819754099772031030),(1181,6308888608),(1182,57181517430822),(1183,1080990364070625361),(1184,2028448957264014187371642338213922),(1185,3481959),(1186,4243233078744483151910),(1187,1035914785378320431),(1188,63779258556510),(1189,27649802344),(1190,1058466873409683663),(1191,15839617219),(1192,13892149319),(1193,118211393175687),(1194,423388946534629408),(1195,132503701938349),(1196,100616052662425),(1197,508963938806399024),(1198,8412670175645416308881),(1199,3547423),(1200,129205167055014),(1201,11142297321521979711530),(1202,12282224787),(1203,927841588460568607),(1204,175929444130848),(1205,1080983767806247005),(1206,3506270),(1207,51680737902614),(1208,3468397745861227175958),(1209,626470808524592267935048097930),(1210,1080949679992578107),(1211,13960339527),(1212,132502896590993),(1213,8670739917045080899614),(1214,87971601784967),(1215,118208238706823),(1216,1585329197549879313),(1217,846853145309238580850876645446),(1218,226505704210464),(1219,8965991420966902775942),(1220,14429905055),(1221,393248),(1222,175930249535536),(1223,139104596893867),(1224,2629947),(1225,1139543212648366288),(1226,1139543212648317130),(1227,4612203984067756523552),(1228,139100771729565),(1229,129205234262191),(1230,963850593868234838),(1231,55314591967526261657600136),(1232,3514721),(1233,2892097),(1234,3481935),(1235,563013731270230048),(1236,1085495618804785327),(1237,3416379),(1238,981864992377716826),(1239,1134987379708313724),(1240,837749804301860922),(1241,3440734),(1242,139102919450829),(1243,139103993290957),(1244,118211393175703),(1245,1058466322915647686),(1246,13208332681418425950255),(1247,3383607),(1248,7785119776),(1249,2629943),(1250,16980418780),(1251,3449175),(1252,3383639),(1253,3088727),(1254,819735405792378934),(1255,62129319985222),(1256,9335079443522806939842),(1257,936836693155217457),(1258,3416445),(1259,14315123807345938333762),(1260,16980418748),(1261,1135006073687965820),(1262,87971601784979),(1263,819734300642893855),(1264,1058448728581857446),(1265,15906234541),(1266,3383631),(1267,10671562899),(1268,3416411),(1269,1035927981598785670),(1270,127005875364010),(1271,8929260079443331440723),(1272,138548934582331),(1273,51681073430560),(1274,1035930179346415677),(1275,1089973374874959933),(1276,1612350795918393382),(1277,1139544860908757171),(1278,927821796849270862),(1279,9335079443521531822237),(1280,12685009069),(1281,8633787858466026315806),(1282,8929278060856559296542),(1283,14698561741),(1284,8389550174),(1285,6308986912),(1286,102816149790859),(1287,8892393619499202773160),(1288,132505715417264),(1289,3481969),(1290,563013731404709948),(1291,14161272979),(1292,4612203994514123972682),(1293,127007553347719),(1294,175925014822929),(1295,596758434119240261596547211430),(1296,11745411121),(1297,3449203),(1298,3039553),(1299,76171219020309195453202601),(1300,118208171581593),(1301,12416630957),(1302,12684345376),(1303,833263249520951440),(1304,8486466158589753491595),(1305,8486484158686758821927),(1306,129207784521837),(1307,3039543),(1308,1794243),(1309,65289669010057027776749704),(1310,1711436585663037499),(1311,139102919499964),(1312,7651246166),(1313,12550873269),(1314,102816149790893),(1315,27649343520),(1316,1302561),(1317,139104597278893),(1318,175930249314333),(1319,29922832695026112912244742),(1320,1139544860908806301),(1321,25233875029),(1322,3416435),(1323,1139543212648317098),(1324,1135040161366581334),(1325,9298240006267967594698),(1326,1134993975368638494),(1327,7651115062),(1328,1035945575932575878),(1329,8670992152169519997106),(1330,13356005721448725102666),(1331,175930249535520),(1332,114363102060679),(1333,1666400589322010674),(1334,1441220604195110944),(1335,129205167063215),(1336,132505111232617),(1337,1139544862318485724),(1338,1302551),(1339,21476384800),(1340,132505110650929),(1341,11745444009),(1342,9335110971469111836861),(1343,13651108582383788974135),(1344,8634058125577939419274),(1345,14430036127),(1346,100616052662407),(1347,120410953302163),(1348,1693529397926690848),(1349,76472970792326687528386754),(1350,134702725243050),(1351,139102919475357),(1352,86441664356061815668711446),(1353,563001634427633696),(1354,1139543212648267957),(1355,132502896558225),(1356,25233956979),(1357,1139543762471190740),(1358,7584055375),(1359,87421443293329),(1360,3375220),(1361,1053962173465280650),(1362,10671595665),(1363,423355959239458838),(1364,12550750269),(1365,157783609982998),(1366,12617998387),(1367,1657386792527921231),(1368,1585318751183118368),(1369,14765744203),(1370,1035925232752582790),(1371,71032730812578761746538634),(1372,1062978719844114637),(1373,3407966),(1374,188022327468039),(1375,563013181648896060),(1376,100065289355297),(1377,522480785271013458),(1378,9335043396030130528404),(1379,76473265980758765432438941),(1380,4280162597888548651090),(1381,3514711),(1382,852062),(1383,1666456664415027250),(1384,1612416773058781222),(1385,423370803921633306),(1386,7584145502),(1387,1139540462862213293),(1388,65288783422205408773849233),(1389,13466573562360965169186),(1390,936828446482432033),(1391,1026941125591122120),(1392,21475328025),(1393,6494033124652764766344),(1394,1139544862318100653),(1395,129207314809039),(1396,1103511116020621519),(1397,9298240006267967594703),(1398,8412701696994047443101),(1399,846849518089057877544720253000),(1400,9335115471769533120691),(1401,129207382008015),(1402,87421443252359),(1403,995415378108162204),(1404,1612345298024587305),(1405,129207314800721),(1406,11437508310083813433366),(1407,128108608487631),(1408,896316391606640786),(1409,9298244509318241714379),(1410,14564376781),(1411,132505044304017),(1412,1049465169229701254),(1413,69823878752919380542677186),(1414,11745443879),(1415,9335079442422691332290),(1416,1085481323207401670),(1417,1630433364417462314),(1418,1103514961828012178),(1419,1139543212312354989),(1420,842273747377668247),(1421,873796744135131270),(1422,3367548648892260790728930442054176270729756678),(1423,1080994218401956011),(1424,8633913996643820191879),(1425,873794544776331398),(1426,8892267485169968095368),(1427,65289410746611903719719060),(1428,1026941125456904386),(1429,423364756406353958),(1430,1396179110363324454),(1431,139102919409821),(1432,1089991520709853330),(1433,963870386017198219),(1435,132502963167313),(1436,127006949105834),(1437,13651113095330943262770),(1438,129207784546474),(1439,1080977169931173935),(1440,113260302041135),(1441,3506207),(1442,8855274911783164182555),(1443,1085496717980573866),(1444,68723436568618),(1445,8929251051358054056050),(1446,837768498281513018),(1447,810742502202261534),(1448,1139543762470928564),(1449,9298244509318241452204),(1450,12550791341),(1451,986399381686542483),(1452,102816753819818),(1453,139100771688618),(1454,138553096110173),(1455,837755298839748666),(1456,1139543212648366256),(1457,309520374665155002056405483554),(1458,4746529559774594979481672800354320),(1459,1053962723422486666),(1460,8080642281020750913695),(1461,819734302320672815),(1462,873796744672002182),(1463,1089999761073676394),(1464,8486321992267675230262),(1465,9335151511563211866284),(1466,96768768680071),(1467,127005338452103),(1468,56523923687580201645129758),(1469,1058470170803527855),(1470,8633787863964255625246),(1471,9335133493863080468661),(1472,127005405601927),(1473,96768768532615),(1474,8892141388779454971934),(1475,13208386729564038815782),(1476,1657386792527913008),(1477,1657386792527913007),(1478,8892141388778314014750),(1479,65289410570967669760229521),(1480,139100771664029),(1481,963883575726694431),(1482,1139544862318485692),(1483,8043492043707663343646),(1484,104576031423286146071388186),(1486,1139544860908757149),(1487,13355929156955920621615),(1488,981871588574732318),(1489,15053101674829869383732),(1490,76473561164692741804105885),(1491,6308626457),(1492,131957033410728),(1493,824239005419749462),(1494,96768768655403),(1495,129204428857483),(1496,127004197142558),(1497,15637799081),(1498,1053962173465305226),(1499,7158183480145334165638),(1500,918845935957803149),(1501,65288783476248604570755208),(1502,76473598022154291630325941),(1503,87421711728785),(1504,1058471271456170178),(1505,1135020365459718225),(1506,130305752514731),(1507,623994626325274099663716581544),(1508,8633913992795529773191),(1509,13208337187767973437478),(1510,11812593703),(1511,16175112368),(1512,70730646931632093517660294),(1513,8486466158037581258886),(1514,1135033558256984169),(1515,100615917846558),(1516,7674638263316085186705),(1517,7158160955549053804682),(1518,1089997561312190569),(1519,1053968764226060393),(1520,68915929865478614002499718),(1521,13355924648408021327914),(1522,1139543211641372845),(1523,13651113095330339184727),(1524,9335142504910625865901),(1525,1062978719843836079),(1526,124806650757288),(1527,8412557571359201657000),(1528,564559297457987292910505246854),(1529,1135040163111411824),(1530,100617126535303),(1531,76473487395749536770457777),(1532,9298240006267967234218),(1533,100617126535337),(1534,14698561611),(1535,114363102224523),(1536,5132048865247069841195498869252268),(1537,65892286858090222272626710),(1538,1396179110363324438),(1539,139100771754162),(1540,103366643802285),(1541,68915929865476964667949194),(1542,927840490828922958),(1543,8486430115490425069607),(1544,7600716159789226647569),(1545,8486484121854260568154),(1546,72846193301957052722593937),(1547,96768767647783),(1548,1089984369185931311),(1549,963870386016215063),(1550,8633913996085943459883),(1551,753696),(1552,711654509138894875),(1553,564555065922452710034360025104),(1554,1035926881885814886),(1555,1053929183887835183),(1556,1630433370859986986),(1557,1089957980906864687),(1558,1085495067438088337),(1559,1396163716931960863),(1560,129205167055017),(1561,1058448729051619463),(1562,10671562887),(1563,11437247068317056942099),(1564,117658348077089),(1565,7932973744041330139274),(1566,11807051242930184871984),(1567,72543223806133317556904076),(1568,1035914785915191329),(1569,1067467472507240593),(1570,963857191340261423),(1571,14942425704639981224002),(1572,747805852612901954708832616486),(1573,13208805619304965660710),(1574,15053106169082238533698),(1575,1058470171944239243),(1576,103366643851411),(1577,10847144907794660253719),(1578,9335016375533689962582),(1579,1914089222441812010),(1581,117570471193471488694116358),(1583,8892294512816187367510),(1584,491551),(1585,94016633266226),(1586,11745443889),(1587,413),(1588,321),(1589,491552),(1590,8389091360),(1591,8634058125025498710151),(1592,70730646931628243549544618),(1593,127005405601961),(1594,655392),(1595,117570471175457090184601610),(1596,9335137998015349260457),(1597,1450016),(1599,626470506366924345523415040176),(1600,1548320),(1601,245),(1602,1810464),(1603,2072608),(1604,117660227125280),(1605,4026925088),(1606,416),(1607,1396146124410445865),(1608,432),(1610,1302588),(1612,10671595673),(1614,1139543212648267893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21be137826d0ced 0x18d259ac42315cd 0x2a2215dc2bb056e 0x24cc3a786b50e32) (w 0x174a5cdc01b0e33 0x1e8c26c4c5989fe 0x20744b44c5d8b82 0x72621381c8903b)) (q (w 0x162a63ec2591315 0x14f44ad4adb95b6 0x2b1e0e48ac692b7 0x13fc55d80ad0ac9) (w 0x1fb44ac87ac9927 0x32240ab816502e6 0xb645dd47ad81ae 0x325e21b8a6a9913))) (q (q (w 0xa3a64dc80110b1 0xc7c49c48219042 0x7f45a94c9f8636 0x29161318a449943) (w 0xcb22d5c5ab05e5 0xcb617982f9044a 0x4ae323866f0255 0x22a651c64d1099)) (q (w 0xcfc2404ca5880e 0x26c4104ca78676 0x2aac39f48218312 0x1ac418c4aab81a2) (w 0x1ac625b86268633 0x4aa654c3671379 0x1e5a095c06d00e6 0x1f2427c4cab80ca)))) (q (q (q (w 0x131c5e184f8995b 0x1e5a656c4f5195a 0x17f62fe878b0822 0x22ca3c5c1131261) (w 0x9444f9493180ee 0x24cc35a8a1c995f 0x32ce20988a69963 0x32d627a84f9096e)) (q (w 0x1f8a50ac4b71429 0x1dc458482d905a 0x326e64d8866996f 0x11dc60d80c50f39) (w 0x2fee1338bfa9973 0x302a65dc25913e5 0x1e62605c1a5001e 0x165c31c4cbd80ca))) (q (q (w 0x282a65fc9ff06be 0x9bc3b24cc18972 0x12e43c54cc384da 0x2b2c24d847c8f17) (w 0x126e4b68a0b154e 0x24ea5a5c8e31695 0xc845f24cc58822 0x332603b87f8998f)) (q (w 0x1db6028856b0ed9 0x15ca2b3c2590acd 0x12dc3c74ccb8786 0x2e843fe4ccd8f36) (w 0x1f5c18b88f89743 0x33464d18968999f 0x2f92669c0650f1d 0x8f42ed4be5864e))))) (q (q (q (q (w 0x335e288861299ab 0x34442c4cd98a2a 0x4744044cdb916e 0x337e4e18c2e99bb) (w 0x2225ecc26d17b1 0x337c19b4ce180ba 0xf3c2514cdf82ca 0x12d455d873d13d2)) (q (w 0x338e0ff82f4879f 0x333a672c05b0279 0x301a667c33312d2 0x3132673c00f17de) (w 0x4c6114ce99142 0x48c4274c238012 0x33961938ce499d7 0x1334676c0b70271))) (q (q (w 0x33be05a8106899b 0x1992678c1650935 0x226c6514cf38136 0x2b62651c25911ba) (w 0x15446164ad985b6 0x15c0444cf584de 0x8042c8823699ef 0x19bc094459180b6)) (q (w 0x1dea094c09d0c8e 0x1b92323c16d02ea 0x1034279466f81b6 0x2f2e0d88bca99f3) (w 0x2d3a67dc3670a51 0x22c267ec31f0636 0x19da67fc8af0af2 0xc945a64d018636)))) (q (q (q (w 0x5b44484d03864e 0x341626986389123 0x3c00480130e1d 0xa1c21b85d29a0f) (w 0x205c44489409a13 0x226c4a04889918e 0x1b2a4a0c82711ba 0x8cc5a94d0b8966)) (q (w 0x8c409c4d0d8b7a 0x49c326432b8656 0x10244884d0f824a 0x244667c87df09e6) (w 0x1b2a404c4311011 0x51c0a4864f079e 0x199a0a3c06b00e2 0x199e23f847b0132))) (q (q (w 0xe0a67cc5430c31 0x7cc488438383e2 0xe9c25b8abd0aca 0x26cc4e389330e02) (w 0x1292488cabb015a 0x302a55ec1210756 0x344e0f08d118446 0x1fd268ac1b1170d)) (q (w 0x58c3bd4d1780ee 0x33244584d1982b6 0x21ec0f888f09993 0x34640b5877c9a37) (w 0x2a460ad8a9082d7 0x34663cd80670ff9 0x1ed2655ccab0ff1 0x5cc3ce4d1d82e6)))))) (q (q (q (q (q (w 0x33c44674d1f82ca 0x30c24d4cf19182 0x341e46f8d068937 0x308a690c36711d5) (w 0x12dc5e147918f22 0x22b2611c4f909ea 0x16341054d2380ee 0xbcc51f86ac9a4b)) (q (w 0x234a356c4d30956 0x13d46118ccd196a 0x21fc09188d2947f 0x23e450488f69847) (w 0x21fc0f888f4996b 0x6940048bf09a4f 0x2d7c4384bf1801e 0x34a61ef83fe96bf))) (q (q (w 0x72a695c54f16a5 0xef41d64d2d805e 0x23c45f98b3a9a5f 0x15e45b74d3191ee) (w 0x34ce0d58b2a96df 0x233a13bc4ff04ed 0x296a69ac7d71982 0x100c2fe43b7876e)) (q (w 0xf946214a5b880e 0x1c3a1f2c59d0b36 0xfaa2cec6ff15aa 0xb0c65c4235846a) (w 0x310e1918d0287d7 0x2a4215bc2b716fd 0x13a455e44e389c6 0x2a4605282f289d3)))) (q (q (q (w 0x1642270c4e11561 0x2f3c507459184da 0x2ac60cf8be8941f 0x2d8a398c5130e61) (w 0x144c1ec4abd8316 0x2b6e2898ada87b3 0x2052576ca3915d9 0x13743c548158312)) (q (w 0x1ab619186ac8f17 0x330226fc4df1959 0xc7c2c84b6389ba 0x139e2738b988b23) (w 0x1c4255ec5151579 0x137450a4711979e 0x1e2e0ad878a89bb 0xfe21dbc6fb076d))) (q (q (w 0x56c5b143f989d6 0x3c4075818e82b7 0x1bee69888ea89d7 0x1154231835b11fd) (w 0x2fcc30b48ff96ce 0x2dfe1148c0a942b 0x1bfa489c1191225 0x16545de4b9989fe)) (q (w 0x2fa60d189d10c6e 0x1572656c2230419 0x202a2aec9e914aa 0x15fc2c084310502) (w 0x13fc5cf8ac30b9e 0x288c38a87290bd2 0x28245ea42819366 0x15e45c44431959a))))) (q (q (q (q (w 0x2e7e65388848aff 0x2f722efc0030bbd 0x283a218cacd0862 0x10c465a4bc7978e) (w 0x329e27f88f48863 0x32e643680670f09 0x1fba660c5ed1015 0x302a681cc210222)) (q (w 0x63c2d14d3183fa 0x72e0ec81ca8b47 0x90a69bc2fb1975 0x334427c424384b2) (w 0x2f760258bdc99a3 0x2fe269cca491a3d 0x17a44974bf9840a 0x34ee0b987a6925f))) (q (q (w 0x1262218c6090861 0x25643fc4d3d82f2 0x183c3d64d3f82ca 0x12dc1e886b09a83) (w 0xbd41908ce687a3 0x2c8e4028b228d63 0x27446a1c42107fd 0xefc25784ad090e)) (q (w 0x29f653e84ac890f 0x1ac635881ff19cd 0x64438281ff06d9 0xbcc14c82910536) (w 0x3342673c32305ea 0x22b2668c91b127e 0x246c4a34d45877e 0x121e0088486928f)))) (q (q (q (w 0xbec5c585770c75 0x27cc39b85e70962 0x96449989491416 0x207640e80008c77) (w 0x300c3f64b8b9a72 0x7fc6004c038ff6 0x7fe17a82f30412 0x469b84310c12)) (q (w 0x34de48d80009803 0x34dc37f82990b55 0x63a2d5c00104b2 0x34de17a82f30532) (w 0x339a2d5cc010b55 0x10c44ac87bb0fd2 0x5940b681571716 0x38433745ab8b56))) (q (q (w 0xbec35a8ae08cdf 0x2cc402882f51266 0x182447b8777119e 0x4023bbc00d1182) (w 0x2a9c47b80ad093a 0x7a414d8abb0d4e 0x1c1417a82f311e2 0x233c3c587d70646)) (q (w 0x4042438cb68203 0x3d43fc80650f2e 0x23ac00080bb0eee 0x150c365429b91be) (w 0x2b3432784b50966 0x40405e80bf0d4e 0x237444d8827119e 0x12c43534101807a))))))) (q (q (q (q (q (q (w 0x318224ec051095a 0x127417a86a785f6 0xa6c0aa87f90202 0x16ac47584310f6a) (w 0xa6e1df8cb68203 0x1fe4678849d9662 0x2ec07480e10c12 0x7fa3bbc00d0002)) (q (w 0x12720ffcd350646 0x1fe40ff860f001a 0x4043bb860902aa 0x4062d584310002) (w 0x179c256856b0c65 0x10ac4e084b112d6 0x10ae347833483ff 0x22c41b38ca50edd))) (q (q (w 0x1a7453e83a1077a 0x34d44db80610856 0x14340d38ab50396 0x1ed416d80db05ae) (w 0xc840f48c0b03fe 0x301c46082fb0646 0x183c69b85ad05f2 0x40438780150532)) (q (w 0x23ac46f84310002 0x34fc68e41018b56 0x16ac08081cb82ae 0x18ec4fa8cba8203) (w 0x42188cd1154a 0x25c446541ff8202 0x246c16dc8770fea 0x1fd42438d228857)))) (q (q (q (w 0x10ac4a3891b11ae 0x421881ff01ee 0x3de05d800d0202 0x103a0ffc63b05b5) (w 0x12bc256842d0962 0x18ec66288ac881f 0x1eb40ff840f077e 0x2ec07b80e101d2)) (q (w 0x38608080010862 0x13d432784171a15 0x30fa05ec0bd09f2 0x3de0be805719ca) (w 0x2f20ffc63b0001 0x1af44d0892d082a 0x1fd446580bf12d2 0x207c44988d50f66))) (q (q (w 0xf4000842b03fe 0x12c420380f6817b 0x194505893b0f26 0x27fc67240bf8002) (w 0x3de0448c3f0072 0x9643bf80bf0fa5 0x21dc3fa88cb0002 0x55400080bd0c76)) (q (w 0x2f6218810101c2 0x12c426989f512a9 0x12b41df8d22817f 0x7fc3fa8259017e) (w 0x10c40708155017a 0xd7a05ec1010002 0x108420e89ff19da 0x2fe02b801101ee))))) (q (q (q (q (w 0x1fac208895b0fe9 0x1b5c3dd87f3017e 0x5b40b281511a3e 0x2f40ab800104b2) (w 0x5f408340bd8862 0xc9400940bf815e 0xe44ff8ce50276 0x53a070c0af006e)) (q (w 0x3de3d086e50cde 0x3dc24c8ad50fe9 0x20740ab816502e6 0x28743cb40bd817a) (w 0x282c4b58aa503ff 0x1eb2215c9330d6a 0x5544c480bb08fa 0x10ac25884ab085a))) (q (q (w 0x25b456580011416 0xbfc6518d328857 0xe0c17582a7012e 0x226c41388f11a36) (w 0x48c31f865b11ba 0x101c496448790f6 0x22c403884870ed2 0x4467807712e2)) (q (w 0x24cc380803d10f6 0xc0466a8890893b 0x12b42698b450fae 0x10ac3fc849d0536) (w 0x404218887b0002 0x7fa14dc0bd11d6 0x1ad469a81ff9a7a 0x33e40a3442b9266)))) (q (q (q (w 0x156c384844b0966 0x1c403583cf090e 0x1fe403b89710246 0x226c41388cf0856) (w 0x1d3c049887b11ba 0x51e4b686f91266 0x2b8434e817b0f69 0x7fc3eb83011122)) (q (w 0x7fe49986b50932 0x26ec4788d1b1925 0x11ec03b83611162 0x113c22887ad11ee) (w 0x12b425583a1085a 0x24ec50584070962 0x7fc3fc896d1596 0xa6c387887b028e))) (q (q (w 0x2f447581010002 0x1e5c55287f88203 0x5b40ba81650fae 0x2f605e8101028f) (w 0xb3c080ccaf048d 0x80c5db82f905f6 0x100c45641ff8022 0x101c23f836115aa)) (q (w 0x25b449d8cc51596 0x262405d81ff0f5a 0x28320ffc0bd02aa 0xbd417d89f304a2) (w 0x197c4eb429b8406 0x260403d84170966 0x1c04662893b1416 0x7416d407b9266)))))) (q (q (q (q (q (w 0x2b5444988cb00f6 0x1d3c49d8cd9082a 0xb3e01e807b9266 0x12c456a8d450959) (w 0x8e41678cc51416 0x81c627429b8536 0x2f40ff829a859f 0x545168d3683ff)) (q (w 0x27d214dcad50dfe 0x2b4c175827b0e36 0x1ecc62d864f0086 0x1b2c3fa80c3019e) (w 0x10b422d815513ae 0xd8423f847b0176 0x105420b88ad0806 0x3314565865b080e))) (q (q (w 0x25b431f893b1416 0x2354449881f0f5a 0x24da061c09310ee 0x10c21f8ad30b96) (w 0x232c09384b3094a 0x282c43b88d500f6 0x105c20a896d0df2 0x113c587407b9276)) (q (w 0x100c1d0837100f6 0x101c45681550802 0x235c11c893b198a 0x3bc23b8093002a) (w 0xa6c56a86ff0186 0x1ee0ff80bd0862 0x30e102829905f1 0x3be0b681650f75)))) (q (q (q (w 0x1faa093c1651805 0x5943fa41ff82ca 0x55c0a88ad50537 0x5940b980f685b7) (w 0xdc61918d3681ef 0x1b9203dc2db00f5 0x100c45842db82ca 0xd841b384070857)) (q (w 0x2ec460847f1276 0x25b40aa89891596 0x40221fc07b11d6 0xbd435882fb0372) (w 0xbfc40541018406 0x1ad45708847159a 0x1fc19b44879266 0x341a24ec9330d6a))) (q (q (w 0x339404680b504ce 0x1e5c02b817d0272 0x101c24387b5093a 0x282c49d84b10966) (w 0xf3c69a889b104e 0x40443d88cf0246 0x25c32043cf91be 0x130c37b89d7003a)) (q (w 0x1f5c5a2830109c6 0x1fe446e889b104e 0x130e43d896d0cb2 0x4b4264845f126d) (w 0xefc45884e10986 0x24ec25883d5095a 0xf446e889b1416 0xf3c24b89330e02))))) (q (q (q (q (w 0x23ac46f861b0202 0x1a9c69b41018ff2 0x1ec38780150ff2 0x5f4353813a879f) (w 0x12743da8797015e 0x233c4b584b3090e 0xf54258889b104e 0x10aa243ca0b1276)) (q (w 0x230423d836106ce 0x121c255842d089e 0x282c49d84b1080e 0x21ec387896d1596) (w 0x2f42188101079e 0x1ec21f87f911d6 0x1c6403dc07b0396 0x6240c585d2817b))) (q (q (w 0x72e2bb85628203 0x66c5a881e91625 0x13fc358832305ea 0x31621e7c32313b2) (w 0xd140c8442b886e 0x30c10282f90aea 0x295c1128ab08187 0x106c09744319a4a)) (q (w 0x6e4124441b86b6 0x894692443f84d2 0x34598422594ae 0x1f0469b448780a2) (w 0x34dc24382f4893b 0x18c463f44879472 0xcca264cbcf0987 0x104c3c244e385c6)))) (q (q (q (w 0x172e15a89fa8b57 0xe7a318c6430805 0x1e3a01dc5510076 0x245c385463b9966) (w 0x2ec52481268c7f 0x1fdc48887ea8cb3 0x1ff43fa8a050fba 0x49e09381430fde)) (q (w 0x2e843fb84e70fd5 0x27a409381650fde 0x24cc3a78cd91576 0xe451841279872) (w 0x15c09384230112 0x53c68f86d701de 0x49e00081570cb2 0x26bc2f484371591))) (q (q (w 0x1d343868bab0dfe 0x2f403d8127135a 0x1fec1e787f6824f 0x53c07781650fea) (w 0x55c55d80ad0cb2 0x2f40ab812701ee 0x2241c98134824f 0x1faa0a1c4230806)) (q (w 0x1fbc3fa87fb0e72 0x15c0a183cf82ca 0x53c0ab86d701de 0x2f40ab807b0cb2) (w 0x55c07b81270f5a 0x203405540f7817a 0x297456141278532 0x4d41c78b268287)))))))) (q (q (q (q (q (q (q (w 0x2bc1e784230806 0x1b5c0778c3901b6 0x1ec07b84991a3e 0x302a07bc0bd02ae) (w 0x114c1ae846115b2 0x34dc17c80ab0636 0x36c00a85910532 0xc0c26e435d815e)) (q (w 0x1fec3fe87e514ba 0xd7421881650fde 0x30e41e783c105b6 0x1b040ab807b01ee) (w 0x292407786d71a3e 0x3de304860f017a 0xc8c2588abf0ff9 0x115424384ab05f6))) (q (q (w 0x13340b2860f0ff6 0x347c36b82db00ae 0xd7652480ef02ae 0x1fac21183bf07f9) (w 0x199a229c36106ce 0xf4229847f003a 0x35040b287dd0fce 0xb6c1ae89b3138e)) (q (w 0x3f436b807b0586 0x3dc524829b1a3e 0x284456c403d817a 0x1fcc67e8b8d06be) (w 0xedc18d844902ca 0x49c1b88d370156 0x1b0436b81570532 0x2bc06d800d002a)))) (q (q (q (w 0x49e52480ef1a3e 0x15dc39882130415 0x18943fb84c1098a 0xc0c2a18281157e) (w 0x169452e87fd0c26 0x1d843a787dd0fce 0xa063f280011266 0x134c21882770fed)) (q (w 0xa046a042778ff6 0x2aec51180ad04ee 0x49c0b287fb1366 0x3bc03d86c1007a) (w 0x2f407b8a490536 0x13fc5f1403d8c12 0x28145f187ea81ef 0x18240b287ef0fee))) (q (q (w 0x2342118abb015a 0x25e402b8baf03d2 0x9ac14d80ef02ae 0x28140a141278dae) (w 0x2ac21681650ff6 0xa6c061829906e2 0xb6c05780db002a 0x50e36080ef1a3e)) (q (w 0x41413bc42312ed 0x183c36b87ad079e 0x1fec3f789b3138e 0x2924093814302ca) (w 0x182403d80bd007a 0xa060b287f2824f 0x133404680391829 0x444bc8057009a))))) (q (q (q (q (w 0x18240a1435d84d6 0x1b5c077828106ba 0xf40938a491a3e 0x50e03d80bd02ae) (w 0x1fec5478a5d126d 0x49c52480ef02ca 0x2c1c3f54371817a 0x1eb423d836106ce)) (q (w 0x271c1b8842d089e 0xd7416d81651366 0x3bc14d828102ae 0x1ec01e8d1f0dae) (w 0x2f40938a490286 0x114414e80aa8287 0xb6c06d80af0286 0xf40ab807b06ba))) (q (q (w 0xa0407786d71a3e 0xf605e81271492 0x55205ec43b1011 0x77413c40db81e2) (w 0x93c0ee8d30824f 0xd141fe4143849a 0x1464581429d8686 0xede20083718ef2)) (q (w 0x16ea1e7c20504e1 0x1b321fec5190a36 0x304400b43eb87d6 0x114e0d882c68877) (w 0x23aa243c27f058d 0x1ed2229c86308a6 0x168a24cc79702de 0x2940aa4197832e)))) (q (q (q (w 0x65e0c98196814b 0x158a229c4531091 0x88c1e745918af2 0x17042b885bb03c2) (w 0x83c0cc86dc879f 0x16341e245a38e46 0x1fac3ef87f68cb3 0x48c250465f8fde)) (q (w 0x5d43ca44a18036 0x19be0b287ee8ccf 0x2a4a347c1650fed 0x6c3e346a78036) (w 0x1b360d682ca8d63 0x1fe21fbc3f70d85 0x6c39e46dd96fa 0x229c20888ce8def))) (q (q (w 0x1c661808a468e13 0x1c6e05780dd0211 0x2bda39ec58d0f45 0x10443fc476986ae) (w 0x964198476f8fd6 0x1de62088d1c8eef 0x1dfe14a81fd0ec9 0x4a23c5c1991a55)) (q (w 0x127c273804100c6 0x104c27b87010de6 0xbca031c01b074e 0x2d32094c2f50efe) (w 0x197224fc26d04de 0x19c03146f3930e 0x1dfe0048be080c7 0x15823d0cbb30ab1)))))) (q (q (q (q (q (w 0x1f1e45a88af19fe 0x218a3e9c203031d 0x26ca404c8eb0362 0x319419b481d8036) (w 0x21260b687d6908f 0x2d02362c6c50e5d 0x319c380489184de 0x1dce00d87729223)) (q (w 0x1c9248bcb970fed 0x24ce4ec858d09b2 0x52a493c01b124d 0x6c23d414b8036) (w 0x13e600d84f888f7 0x128a27ac01b09e9 0x6c27b44a38036 0x13ce00d84f289ef))) (q (q (w 0x120223fc01b08fd 0x6c23e44818036 0x129600d84a488fb 0x282249dc01b1309) (w 0x6c4b749478036 0x125600d849492ab 0x25b249bc01b126d 0x6c38a49598036)) (q (w 0x25b600d8ad28e2b 0x2a9a4b7c01b1305 0x6c23949778036 0x600d800088e7) (w 0x25124c0c01b15dd 0x6c56149458036 0x24ae00d892a9307 0x2e9a494c01b1251)))) (q (q (q (w 0x6c4a449858036 0x26ce00d8abe9293 0x5a2285c01b0a15 0x6c3b141698036) (w 0xc2e00d830a8ec7 0x2caa4dbc01b1925 0x6c2ed49bb8036 0x126e00d849a8bb7)) (q (w 0x2b524e0c01b1975 0x6c65a49f38036 0x167600d859c93f7 0x2b32504c01b147d) (w 0x6c5cf4a0b8036 0x157600d855c945b 0xf24cbc01b132d 0x6c658403d8036))) (q (q (w 0xf4600d83d09463 0x331203dc01b00f5 0x6c1b74a3f8036 0x256e00d895a86df) (w 0x103a4b8c01b12e1 0x50c000401b8036 0x291e565847e881f 0xfae60d83eb0fc5)) (q (w 0x253ec24d0001 0x4642854a9380ee 0x220c03b87e8954f 0x2aee0fe8676956b) (w 0x2afe19b89a309f1 0x2b0e20484b509ed 0x4fa564c20713d9 0x2a943cc4acd93fe))))) (q (q (q (q (w 0x5b40ba87fb0fb2 0x26842794ad382ca 0x3643864ad592b2 0x2414087470d81be) (w 0x24140484aef8272 0x20c09f4af78212 0x4fe63387608107 0x7c44b64b038c52)) (q (w 0xe0630583809627 0x2d9a1ffc38f07fd 0x290c16f4b27814e 0x1dce21b877285bf) (w 0x1292595cacb0209 0x2ffc5404b7d886e 0x8340028bd29503 0x2e5e143887a9717))) (q (q (w 0x25cfcbff00a5 0x14342844ba7849e 0x86c17545098bca 0x253c44c421b8442) (w 0x4400a80168a1b 0x6c427f8864802f 0x13da291c5270a46 0x253c26c4bab9346)) (q (w 0xf6c1e2494f8b1a 0x319c38c4baf8ade 0x2f4e13d87708e33 0x2f862d98c670e6d) (w 0x7e2600c0d112ed 0x12021d7c3af0d1a 0x4fc312468d9596 0x6ce0d98c8c827f)))) (q (q (q (w 0x12ec25284e919b9 0xda41b189e9097a 0xe9c2778c8d0fbe 0x1454287898286d3) (w 0x61c0c585648977 0x12ec19d8368897b 0x2b425e843709de 0x17021b4c3a7191a)) (q (w 0x14d412744bb8846 0xcc04744bd8ae2 0x300e628899c89df 0x30460b28aa50fd9) (w 0x2b723a1c7430e29 0x30443e54add8066 0x29243f64c1182da 0x58e608878d02c6))) (q (q (w 0xd601a80e5133d 0x24cfc4b709e9 0xc7c6804c1196ea 0x30e62a785c2982b) (w 0x109602e84250121 0x30fe17d84b10275 0xdba627c0af0271 0x29dc09d4c5982c6)) (q (w 0x58c45d8887120a 0x75c03b840e98c3 0x1c2c35f8c61021e 0x108c49680b7114a) (w 0x21bc04784070ffe 0x22ec4438c591182 0x35c01b819b02fa 0x25745c941d78fda))))))) (q (q (q (q (q (q (w 0x75e64c81d6881f 0x30540b18c850275 0x4a415180b501ae 0x30540be88bb05e6) (w 0x21be00380d703ae 0x1f0417a8c031575 0x35c0eb8c1510de 0x2bc671899c90df)) (q (w 0x75c60a805b026e 0x23a496c17d01ae 0x12c448284f50c7e 0x4dc02b8c028c7f) (w 0x30540be8677016a 0x24b649680d703ae 0x4dc02d8a430ced 0x35c0eb8c1502fa))) (q (q (w 0x2aec31f8bba9577 0x4ec09b805b0cee 0x30540b188bb110e 0xcc0be80d703ae) (w 0x103c044463f925a 0x2dc05a867700b6 0x1fb445d88870c7e 0x21bc41e81d71932)) (q (w 0x75e496803302fa 0x4fa207c7290e29 0x12dc272463f8af2 0x21be0b1898a89cb) (w 0x100420183b11615 0x12c437b492d92ba 0x2c2e04b864a9577 0x211a5c9c2a70c95)))) (q (q (q (w 0x104427c4c03840a 0x318625c84a2982b 0x319605d8bbf07d5 0x31fe33b8c5f18e5) (w 0x2a3618e8a8d0c69 0x282a649c20514ad 0x58c59bcc75166e 0x28ac5218c7e9947)) (q (w 0x28ae06b8c591182 0xa4c2fd80b30581 0x190c2cc8c7f063a 0x14bc4ce85c30b7a) (w 0x283445d8887038a 0x31644608a2b049a 0x2ce437825101ae 0x282c160c1d10e3d))) (q (q (w 0x204c45c82a509c2 0xccc10e87010a3e 0x19dc0b18c670d6a 0x1ad442381fd18e6) (w 0x58c05988a518ce 0x21bc12880d718b2 0x15842bb8c5c8167 0xccc42382fb03d2)) (q (w 0x319c38a86b50e52 0x94405988bd09fe 0x22ec0b1888710de 0x230464988bf1186) (w 0x92a059c0d718b2 0x16dc537471f8b6a 0x31ea437c2050ae2 0x28ae1258a0d82c6))))) (q (q (q (q (w 0x14ec4a5cc671295 0x35c10281fd16a6 0x28341258c591182 0x1b7c4ac4c5d8166) (w 0x23142f48c5c98ff 0x28aa059c8c30166 0x35c059839d040a 0x29cc25884f68167)) (q (w 0x24644d086170bce 0x101c19a86b90d7a 0x31e417d899304a2 0x2d6c33b82f50a9e) (w 0x35c3608163151a 0x3164460839d0b1a 0x1ffc138873c9457 0x14ec48f4a8d89b2))) (q (q (w 0x247e2e085bb04a2 0x22ec0b18887151a 0x18d431c846f0bce 0x2a3662c88c10b1a) (w 0xe740cd858d16a1 0x29cc57488b698bb 0x190c27b84b10972 0x1f2c35e88a51342)) (q (w 0xbec191833500d2 0x264c3c6840718ba 0x58c443854f04de 0x944360839d1176) (w 0x19dc18e8a8c80d3 0x1a463c4a8d81ae 0x2304059883d151a 0x28ac10086c118b2)))) (q (q (q (w 0x3202034c39d01ae 0x58c4954a2b82c6 0x3176203806914b2 0x317448f856905e9) (w 0x28ac1ce816314b2 0x35c62c88c100d2 0x15a62038c7480d3 0x3176203816318e9)) (q (w 0x264c10081e11519 0x230406b8a570cfe 0x1a6059806918b2 0x2a3629d8a591295) (w 0x2a34649ca0d0b85 0x1a462c88c1151b 0x17242af406998ba 0x22dc25883a70fbe))) (q (q (w 0xc742fd8be90c6e 0x153433b835f1296 0x166468a88bd1872 0x170429d85770b2e) (w 0x221c06b8a0d0b86 0x316446088bb10ae 0x250c45f8c5d1186 0x229403487150e52)) (q (w 0x230454680b3107a 0x2302034cc5d18b2 0x153662e8c591926 0x179c52c8c550c69) (w 0x328a2e4c163123e 0x317406b85c90b6a 0x3164460854d0a9e 0x252e36a881c8b93)))))) (q (q (q (q (q (w 0x1a438a89431895 0x215c0d8854d0a76 0x20f462e85c9117a 0x66c09440698166) (w 0x15361d387428167 0x317c12582030b11 0x22ec14f80b30cee 0x316446080d700d2)) (q (w 0x1ffc39940b39456 0x221c316891f0c86 0x16262f388bb02c6 0x1ffc3c68bab1439) (w 0x18e448f84b1080e 0x172645d8163110e 0x1e3412887ff0b85 0x31a4316ca1d066e))) (q (q (w 0x17242cb835f0aa2 0x221c2f385f70b12 0x316446088bb02c6 0x1626059883d00d2) (w 0x22ec0b188870c59 0x221c1af855118d2 0x18d431b83e91176 0x30e447e43e9907a)) (q (w 0x11d42038251058e 0x9ec64886f71316 0x221c1f484630a12 0x163431b84b102c6) (w 0x1a4640883d0c6a 0x58c42b8c591182 0x2ce05986770b12 0x1a40598295180d)))) (q (q (q (w 0x172441e40b381ae 0x2b944ab85e70bee 0x230405983210b32 0x2ce06b806918b2) (w 0x23140b18c691499 0x8143028bc687d3 0xfa605983e888c7 0x1f2c0eb8a310f19)) (q (w 0x25520ebc16307d2 0xcdc426897719e6 0x17cc41043e99076 0xb2c30a8041003e) (w 0x26fc48c814b0592 0xfa435a86b90ce6 0x221440988b91836 0x171c170885702c6))) (q (q (w 0x35c05988c500d2 0xbcc06b43e98a76 0x2efc3e545519456 0x319c3c686b5149a) (w 0x9ec4aa80bb1462 0x58c1f487ed0aa2 0x75c05988c510ae 0x255c231824a87d3)) (q (w 0x2cc03483e90002 0xfa606b8c591182 0x31943e544639766 0x75c52682cb0f1a) (w 0x215c0d881631462 0x324423a8c670d6a 0x20f40ebc0b3118a 0x23042a788bd08c6))))) (q (q (q (q (w 0x26ea1f4c3e918b2 0x31ec1f444638362 0x75c52043e982c6 0x92a034c0690b8e) (w 0xfa453781d79942 0x283462c88c10166 0x1a606b8069107a 0xf32059c3a70949)) (q (w 0x1d3c54440d798fe 0x55c60f43cd8d6a 0x2c6a1f4c4b102a2 0xae4b087e10056) (w 0x3cc07688451399 0x181435b454f8c0e 0x12aa2a8c203108a 0x14245e885898c06))) (q (q (w 0x268427a45c98c0a 0xe842b284b10e56 0x2f4453084ff0956 0x7a40a8815710be) (w 0x29c2e4886505f2 0x153c5db8b1b139a 0x5542a8802b10c2 0x94419c460390a6)) (q (w 0x14dc378824d0d7e 0x12ac42c8aa30096 0x1724432860307d2 0x273458d82fb014e) (w 0x2edc0ab80690056 0x54405d854f0aa2 0x9e219cc85302aa 0x14e22e4c5b91766)))) (q (q (q (w 0x13e2301c605073a 0x13fc2b2872b1342 0x217c203815710ca 0x60464f81288c5b) (w 0x218a0c0c85d04d2 0x217c31681811252 0xac43085c90c06 0xe843d2815510a6)) (q (w 0x5440428783080a 0x1af44d087528303 0x9442038157066e 0x7a40c087230caa) (w 0x2e0c534824f0446 0x1a8c07980df005a 0x3ce002815502a2 0x14e42dc8bb31751))) (q (q (w 0x17262b484028303 0x27aa316c4c70ded 0x1442d146779672 0x1a8e20184010cee) (w 0x5dc3e184b909b5 0x122c580885900d2 0x5540a88adf0176 0x19dc1fd85a3001a)) (q (w 0x101c42e8361071a 0x136e07983390d46 0x27341e483e90d05 0x10141ed805107d3) (w 0x3cc19c86a309b6 0x10dc48987c28b47 0x2ccc0ab885902ee 0xfa40a88155077e))))))))) (q (q (q (q (q (q (q (q (w 0x1814305886500d2 0x10141ed85a313d6 0xce442786a309b6 0x21413c43db81e6) (w 0x16dc4f18a7b02a2 0x93c4f585350ae2 0xf6c33b824b0806 0x55c63a43e981e6)) (q (w 0x168e203815109b7 0xe4208cc11918c1 0x218c43389930a5a 0x2a943c18419133e) (w 0x27a438081190f86 0x11fc26d86eb1392 0x213c05d80ed00d2 0x55c42c8361139a))) (q (q (w 0x81c19c815502a2 0xe84573840301e6 0xf6c1f485a30802 0x3ce0f489ea81db) (w 0x256208cc55102a9 0xf6e1b38339948e 0x12c1f4c9c71039 0x13d420988288a5b)) (q (w 0x21540ab891109f2 0x104c26d455181da 0x1f0a26dc0ed10aa 0x2c9c47f45a38e32) (w 0xae0aa88450056 0x5e401585a3109d 0x154442c84db0f06 0x171c076885302ae)))) (q (q (q (w 0x28fc431402b88ee 0x15462098c7489b7 0xac0a846838f06 0x1a8e1808ae08057) (w 0x139a35bc1570e31 0x5e434144e78d62 0x5440ab80ed10aa 0x213c2a781548d07)) (q (w 0x54434187c30d6e 0x2152015c02b00d2 0x217c52f80ed07b6 0x153e01588650c0a) (w 0x170c1e681a7121d 0x218c0ab826b049a 0x104c20881530f06 0x181442f8367080e))) (q (q (w 0x297c076885510ca 0xae2a780bb0056 0x2ec015860118e9 0x204566402b8a9e) (w 0xc0c58140818072 0x153e2f4875081db 0x1004201838f0dc1 0x1a0e27f88ea871f)) (q (w 0x12760e0889d0939 0x1ac618e83211a0d 0x260a35bc1b9093a 0x1c3c27f80ab085a) (w 0xbe43f0820311e2 0x182447b8bf311d6 0x237c5f78d07057a 0x70c35b81c10372))))) (q (q (q (q (w 0xb4417c42bd9402 0xaf615e849c8d6f 0xbbc127449d849e 0x1b8651186fa8d7b) (w 0x924177881d06da 0x2072375c27b13c2 0x2584370cbf70dc2 0x9ec0cc86eb0d7a)) (q (w 0x8bc2b886e08d7b 0x341c0fe82490456 0x182430686c10d7a 0x1af6148827b057a) (w 0xccc50a83231091 0xbec63386b50e9e 0xadc1b646e18c12 0x8140fe86e113f6))) (q (q (w 0x182435e82d7093a 0xaf658c82b7857a 0x93412881651915 0x13ac17d87f905aa) (w 0xadc44e82bd0406 0xadc16982f2857b 0x103c2b242b7857a 0x11fc66d87ee857b)) (q (w 0x48c43d42d3820a 0x82437742d5919e 0x1b24356440f904a 0x175c2c482f2893b) (w 0x74c64845898bb2 0x175e52a8c8c83a7 0x99400045d98b9e 0x1af62f485ce8d5b)))) (q (q (q (w 0x26ea364c5e91479 0x166450746e184b2 0xa1c4b646eb8332 0x30144e18a668ddf) (w 0x73c27182c68de3 0x27445748a7289c7 0x2e3a38cc41f0c86 0x7844c9472b82fa)) (q (w 0xc8c68247338cfe 0x20e04280828e87 0x1d92042c9050e21 0x10fc124826584ca) (w 0x1c9c23e42498522 0x10fe40e89c7183e 0x2ee2355c2590d55 0x89c10643e187c2))) (q (q (w 0x2cec46647118116 0x17462e8843711a2 0x1b5a2b9c3bb0ae5 0x17623a9c157010e) (w 0x17663fd87f5140a 0x11fa3bdc3170ef5 0x2b241e047cb818a 0x3d640280f517b6)) (q (w 0x11ea409cd2d0805 0x9a46394825885a 0x2c7c5ad859e9053 0x22c019817e8b3f) (w 0x2a440aa417f811a 0x215e28d8b7e907b 0x2d1a42eca8f01dd 0x133c2ca42018402)))))) (q (q (q (q (q (w 0x23f60068b26899f 0x1c92042cbcf0109 0x276426c472587fa 0x1dfe0d2877e89b3) (w 0x166a160c5110581 0x57c24d459b8b3e 0xee1ac803a82bf 0x2f2169c47705a5)) (q (w 0xd6421440bd867e 0x103e006840e8853 0x2f021aec17d06b9 0xd4c20d44778022) (w 0xee213803a86a7 0xd7a20dc35b0851 0x8cc2d0442786ea 0x10a62c485e48467))) (q (q (w 0x126e28483490bc9 0x13d2284c2530581 0x7c41045899346 0x30bc3b8830f0082) (w 0x257c23a83330e7e 0x325c3f7459f8d7e 0x29542e889ee9043 0x172c3b245d18366)) (q (w 0x170468985ba921f 0x163e59e858f175e 0x2ca195c32b0275 0x4f407740b38246) (w 0x163c32c491382ae 0x247e06e80be8b1f 0x22d2494c9250e35 0x37405549a3896e)))) (q (q (q (w 0x1f1418b887e9387 0x17e45ce49d993e2 0x268e4d188a693c3 0x9924f1c80b0581) (w 0xd9c23d426584d2 0x15bc42b857493df 0x5c60b88c7490af 0xbb4181828711f5)) (q (w 0x2f142de49f185d6 0x602506ca6f0496 0x16dc25e856d048a 0x100c4d48405141a) (w 0x12f669088b08303 0x15b642f80d10fe9 0x16de27a877909e5 0x13d427c840d1899))) (q (q (w 0x98c1338b4e8ef3 0x23a507ca6f141b 0x2a445628109120a 0x1fa419187f3015e) (w 0x28340778b79120b 0x28560ab8d1f006e 0x28ae3fa89f30ff1 0x9345d981bd03ae)) (q (w 0x75e5068a15141e 0x75a507cabd0ac1 0x25ec17a41d78336 0x41a4bdc2e10472) (w 0x207401986a10e82 0xa4c15787e30dca 0x2d40ab827b0522 0x75c67e87c105e6))))) (q (q (q (q (w 0xf923a0cd1f01de 0x7f402d823712ae 0x55c3a08a0d169e 0x3bc0eb8cfd12f6) (w 0xf960578136846f 0x41c3a0c0bb12a9 0x290c13d82910fc6 0x1fcc04080b5180e)) (q (w 0x20605a8cfd0fd2 0x67c5b982b5180d 0x30ec07d410794de 0x1cac64484ef120a) (w 0x27fc04287ff0072 0x2d43f487f309aa 0x204083824b158a 0x20667e87c1016a))) (q (q (w 0x8dc0408c09169d 0x347c0eb80ef19fa 0x14c4201408182ae 0x75e3058068820f) (w 0xd9c11bc4ff0d85 0x43415c8108856b 0x6841fe82788573 0x30843e247c1833a)) (q (w 0x44608888710226 0x21622edc1f10bb5 0x9a463c490599d6 0x1fe40ac87d692f7) (w 0x283612c85b082b3 0x233445b82b51195 0x8b40448274919b 0x1f2425c863a845b)))) (q (q (q (w 0x30da31dcc1f18ea 0x2bf423e4a158196 0x19aa51ec9c9137e 0x1ad44c6466b89aa) (w 0x13fc43b4a4198ce 0x2dc44304a4790f2 0x297e0f8896294b3 0x29be33f873304e1)) (q (w 0x1962544c9870fc1 0x3452546c58d1572 0x5843fc4a918a7a 0x12dc56a4ab98f2e) (w 0x5c62098170957b 0x2b160ab8a851a3d 0x2afa0a1ca430285 0xb5c53484070dae))) (q (q (w 0x70412682510522 0x2afe3048b309487 0x158c4db857911dd 0x2dbc41d85829593) (w 0x1fdc47a8b8902c2 0x225c41188e90f2a 0x2fdc1af84591592 0xb5c01882ef06ea)) (q (w 0x183412881e90016 0x26dc620898a8b07 0x29a420385b317be 0x1d3c394858301ca) (w 0x319c38a86bf0e6e 0x9a40ef82b71922 0x7f40f48a430efe 0x18341268251049e))))))) (q (q (q (q (q (q (w 0x77e0e086091866 0x77c2c1cad31315 0x50c55f83a10762 0x704126825101b6) (w 0xe8455f41438c12 0x238c46b88db136e 0x18340e0824f03d2 0x50e0a186091866)) (q (w 0x77e06d86d71315 0x8ec2bb87750a49 0x2cc41d089b70abe 0x95c3cc879309fe) (w 0x250c0ef82510d3a 0x430687150e52 0x36c61386090286 0x2cc20a1c1430002))) (q (q (w 0x18240a18525877a 0x149630485248287 0x1076211841d111d 0x182420e82a10955) (w 0x2c210852513a2 0x1bdc25889c48543 0x36c15087f302ca 0x12c455942a1880e)) (q (w 0x13fc0b286f714ca 0x236c3f988df11ce 0x1c5439488e311ae 0x2dc2308108883b) (w 0x3bc07280330956 0x25742b48157158a 0x183400580db083a 0x118630484070846)))) (q (q (q (w 0x12c449080ef0ded 0x1084150841d08c2 0x36c00584070846 0xa8630485250c1a) (w 0xe843948cc30905 0x2cc404787150522 0x1fdc50287fd0cba 0x59414d80330102)) (q (w 0x36c0ab82811a3e 0xa8430485250c1a 0x32b4388441d8286 0xa463d808e88c3) (w 0x2aa44e044838806 0x2d2a230c00108c2 0x99c0f48b651592 0x1184127824d148a))) (q (q (w 0x1f413d82910df6 0x323452a87150e52 0x99c16f44618c1a 0x118432e82d7049a) (w 0x100c0178029005a 0xb7e304848302fa 0xe8416f82ad06e1 0x1824292860d1662)) (q (w 0xb7e20e81430542 0xdc630682ad076d 0x2230c9c5121d 0x944667848397ea) (w 0xdc4648898b0d7e 0x1494150841d05be 0xbd216fc007000a 0x5fc0308227844e))))) (q (q (q (q (w 0x262c635825105f6 0x1415080db01de 0x18600382df136a 0x1845c88b1f0e85) (w 0xb7c4da80070a4a 0x3bc63d817e80c3 0xab4392849d046a 0x183415080db00c2)) (q (w 0x50c16f8007000a 0xdd44914061800e 0x2d620bfc5550287 0x8041e780090ad6) (w 0xdd420f8b110792 0x1842ab800506ae 0x78c28c86090d82 0x18340f1817f0c1a))) (q (q (w 0x50e0a1855282ff 0x231c4708be71171 0x177a11ac5150a1e 0x173423e82a9012e) (w 0x10dc21584ff09d2 0x1e343cc878f0f2a 0x2434480890300ca 0x28743be42a18586)) (q (w 0x1be456586d70542 0x250c64886bf12b2 0x36c6468a550e2a 0x2ed42ab8bb30002) (w 0x14ec30482e10032 0xa8603080050c1a 0x1e643c78c970f35 0xdc641087fc85bf)))) (q (q (q (w 0x295416f80651856 0x101c27c43cf991a 0x107e36b85c8883b 0x155c0ed81e50061) (w 0x50c20f80f1055a 0xea449941db8c1a 0x796005800514ae 0x7941d4c3cf1889)) (q (w 0xb416b827b01b6 0x40ed8375005e 0x1840a182a11866 0x5fc304860d0d82) (w 0x55c54286d68287 0x76e34e81de82ff 0x93c12681fd024d 0x49e0ed80010382))) (q (q (w 0x23ca0edc5d11919 0x77e47688fb0afe 0x76c2f4810511a5 0x22fa0edc9591596) (w 0x77c0ed88bd046e 0xb5c13d82ef17ee 0xb40cd87371286 0x9e4633871506c2)) (q (w 0x9340fe8aa304a2 0x7041278c33056e 0x18340308609000a 0x36c3f641db824e) (w 0x76c000878d00ca 0x7964838a0c83bf 0x8de3c9842b0f29 0x1fd43f7842b0fed)))))) (q (q (q (q (q (w 0x334c032823684f3 0x40ef80db04f2 0x18340ed8c8d14aa 0x36c61541df80c2) (w 0x18240ed800103be 0xbc40f489ba83bf 0x2a8a11bc2d7034e 0xb5a150c005005a)) (q (w 0x77c13d82a118de 0x77e0938061000a 0x2a142bb8a0d1571 0x322c0f481570ae2) (w 0x204c17d89bb080e 0xb5c11b81a7037e 0x19b400086090d82 0x322a11bcc670e6e))) (q (q (w 0xa8633682fb02fe 0x215c202802903cd 0xb7c032837083cf 0x30ac0f3856b16a2) (w 0xbd46468a55188a 0x9d400081270286 0xa84168829104f6 0x183436081db03be)) (q (w 0x79e06d80610c12 0x1e3a13ac90b0fe9 0x2f8413a806517ba 0x100c2038c451956) (w 0x8dc05d80f1005a 0x2b2c39b81df03ce 0x4336895918ce 0x1834030812703b6)))) (q (q (q (w 0x5fc63a40f18c12 0xb42018127880e 0x36c30483a883b7 0x75439982d704f6) (w 0xf7c51782710792 0x10042e185bb045e 0x1400081db024e 0x49e078814300c2)) (q (w 0xab43068569076d 0x3c40938c3302fe 0x1f041a98a808287 0xab430681430ad2) (w 0x1840e0824d049e 0x3c40938c3302fe 0x49e336898a81e3 0x50e2038ac518e9))) (q (q (w 0x209c10e845f1981 0x262c30b88f71136 0x1afc30c891b15c2 0xf54633874f1922) (w 0x1ed20edcc75183e 0x76e56281db06de 0x2b140ed836f11d5 0xf320edc6090002)) (q (w 0x17b444441df98ce 0xe2c1ea821d04aa 0x262c49b8a0b08be 0x234460f8c7518d6) (w 0x76c56281de83cf 0x24cc1e441438286 0x23ec3ec83530646 0x2b4c27a899f0972))))) (q (q (q (q (w 0x2b2c4d0810511c6 0x108c201836112b2 0x108c20082ad0016 0x76e002806101e2) (w 0x2bd40ed866f03cd 0x153a0edc06101e2 0x163446281df896e 0x1c942bb83df0792)) (q (w 0x10040ed88c3116e 0x40308005055a 0x3c421181430c12 0x2c14236842683b7) (w 0x75401a8ad90062 0x23c1168273033a 0x756005803301ca 0x76c0ea815718f5))) (q (q (w 0x10020f3c14301e2 0x8c4113422d87c2 0x5f40f3808b045a 0x3c401981db03aa) (w 0x256c14d408b8286 0x5943fc41d584b2 0x31d40eac1d503cf 0x76c57a808b080e)) (q (w 0x183400080f10286 0x944562898a8117 0x50e04581c1049a 0x34445f782d905ad) (w 0x238c08288c883b7 0xc41b081db1176 0x50c07280330c12 0x93452289591596)))) (q (q (q (w 0x22c0e0824f17f6 0x33ba030c0f100c2 0x11a4041408b85b2 0x2244ae80b70212) (w 0x20e571805b0456 0xc405b83750925 0x240df803515b2 0x3bc140808b0106)) (q (w 0x5fc019860f150a 0xc6072800b02ae 0x1aea01ac0051641 0xc4562408384b2) (w 0xed402c8b9e8063 0x22e1f8856280b3 0x9c0ec803d0399 0x1b2c2f88936804f))) (q (q (w 0x319c35a83311142 0x319c39b85af0a8e 0x62c5f1882281cb 0x182c3d640f1830e) (w 0x5fe23b8d2e8287 0x6fe0b98c7d1095 0x87422f838b13c5 0x262c49b8a0b0556)) (q (w 0x13d427c83d518d6 0x5cc44f882b1222 0x1b2a0dfc7b7037e 0x307c63a84b3081a) (w 0x7364ac89a11586 0x15a20ecc2551315 0x2b4c63e41db95a6 0x26425242279096)))))))) (q (q (q (q (q (q (q (w 0x256437c811d12ee 0x8b65698c74823b 0x1104371806b0005 0x8be425889f1056) (w 0x170411e81cb11e5 0x8bc25b88fb0cfe 0x11ec06480cf08b6 0x1ca4565884b08fe)) (q (w 0xd8420083a10e2a 0x268427a82510806 0xf220e5cad312b2 0x5f42cb808d00ae) (w 0x23ec3ec867f0b82 0x100424b84b70972 0x148a0bec1bf0846 0x2b9c479860f14e2))) (q (q (w 0xdec476817d11a2 0x212c27a81cb1186 0x1b544ac89a115a6 0x108c2018361103a) (w 0x160c128822711ee 0x11fa0bec84b1262 0x2b5c53741cb86ce 0x32f2113c58d0cfe)) (q (w 0x6fa0bec84b02fa 0x8be0be87fb0cf2 0x1e62118c70d02a9 0x1fec0df82570cf2) (w 0x2b4c645884b02fa 0xbd45ff8230846f 0x76c0be87fb037e 0x27da0edc23705f6)))) (q (q (q (w 0x1fec0df81db1932 0x30620bec23702fa 0x5f60be884b045e 0x12aa0dfc56914d1) (w 0x1541d741db990a 0xbac2518219007e 0x19c44d589e90262 0x156208862c807f)) (q (w 0x253a098c4c314e5 0x13642e042198e7a 0x144551422f8f46 0x27e44764231880a) (w 0x29840288bb4846f 0x22846354135826a 0x9ce306803c84af 0x69c1b08537046d))) (q (q (w 0x1044459824d0806 0x22ca11bc40702fa 0x92c20181e90116 0x14bc36c88ed0a4e) (w 0x15dc38a872902fa 0x23dc2e1853b0b82 0x101c40e86d5046e 0x23cc0be824d045a)) (q (w 0x1b5411b88f70cfe 0x9441168407103a 0x9440be8bcd0b06 0x70c01e408b8b06) (w 0xbec55641c38382 0xb1c533833310fa 0x9340d381c310ca 0x5f4128881d0d42))))) (q (q (q (q (w 0x22c47d8c670d6a 0x932045cad30b06 0x41c126417d8386 0x86433f41078b86) (w 0x31ac17289548433 0x10d42e9422d92ee 0x1cbc32086c70506 0x169c2c58adb0e5a)) (q (w 0x114010821f03a2 0x250c5c389bb0712 0xf4c6468a550e2a 0x18fa11bc4ff057a) (w 0x181c04542758bd2 0x2cb460b82e68507 0xa4614384750cb6 0x275a150c6050115))) (q (q (w 0xf6a168c4b3096a 0x25fa16cc1530176 0x8ec17342df82ae 0x3b2175c287165a) (w 0x7c418542f18aee 0xd241a28b7a8617 0x1ed4062886286a7 0xdee53a82cc86e3)) (q (w 0xb9a1d4c5c70c21 0x11d464843af902a 0x78e0f1810e876b 0x1f921dbc5471415) (w 0x23c21e6c7fd131a 0x17a44c143cf97be 0x22a1f0c43707bf 0x182404543f1889a)))) (q (q (q (w 0xa5614a808a883f 0x22a14bc2970115 0x179404544278bf2 0x10d6283808a8857) (w 0x22a220c5c70bfd 0x171c1ce444d930e 0x11a62f0808a873b 0x115a151c5c70545)) (q (w 0x17dc04544578b8e 0x111e223808a88db 0x22a22ac5c708a9 0x1774045445188a2) (w 0x11fe2e3897288ef 0x2a6a249c5c70d81 0x171c2ca449d8b8e 0x12d6265808a8967))) (q (q (w 0xafa261c5c71089 0x171c27d42bf8b8e 0xa7e14f808a8997 0x2fca26cc5c71561) (w 0x171c5a844e98b8e 0xdb62e3836c89f7 0x27ea283c61d0115 0x171c37d45198b8e)) (q (w 0x10c62e384308a47 0x22a267c5c7099d 0x4a404543dd87ba 0x1496379808a8253) (w 0x23fa293c8190115 0x126c04545378b8e 0x153e2e38b148937 0x1bf2207c5c7081d)))))) (q (q (q (q (q (w 0x171c2ec45538b8e 0x10a6214808a8aab 0x22a2abc5c71661 0x171c4f8457f93c2) (w 0x162e335808a8b07 0x22a11ac5c70469 0x175404545959512 0x171e4ba887a8117)) (q (w 0x289a2e8cc7b0499 0x1f4c17a41998332 0x12fc273429f853e 0xa0c5cc82bc897f) (w 0xe9c2a981e90c16 0x1e0459189fd0586 0x26b45b4855289cf 0xa0c161878109ce))) (q (q (w 0xd4c2a9859489cf 0x1e04273874d040a 0x2732273c7450586 0x139c3a285958c1e) (w 0x262408c44e78f02 0x98c007411989ce 0x81c4f544e784ce 0xed416545d5800a)) (q (w 0x177614389548bb3 0x67c10785cb05e5 0x18dc2cb8bbc8bc3 0x315a2cbc1a30c72) (w 0x22bc2f2c71509fe 0x304c2b045f7915a 0x153638a87290a9a 0x17e643c894510ed)))) (q (q (q (w 0x213a2ffc53d170d 0x181643c88771a2a 0x181e43d8a3f10d9 0x2c4a304c5dd10c5) (w 0x320c24d4611850e 0x18de60180008c3b 0x2f231fc2fb1915 0x1145be40bd80da)) (q (w 0xe1c16886410242 0x3240678c75183e 0x4864ac86f90a5a 0x277a2f1c1bd0bc5) (w 0x5d43c1466b8846 0x31a4198466d9582 0x20cc01587e28ce3 0x14c469485a08cff))) (q (q (w 0x9342118c2d0976 0x9b4323898a8a63 0x16643d184d304a2 0x2b522d0c1a113a2) (w 0xa8439286c1880e 0x166425885a106a2 0x1b1e15086ea8b43 0x168431c86d98456)) (q (w 0x5b463545a18b32 0xbac19846e38f8a 0x196c23a86bf0002 0xbec11582908663) (w 0xcc42d08c9109b2 0x168426c82fb1922 0xc9c19082fb0dc6 0x1da2115c5a109b2))))) (q (q (q (q (w 0x166426c849d064e 0x12c456a432786b2 0x9b42e084071496 0x179c2cc8ba50c8e) (w 0xc9e1158327126e 0xc860cf832109f5 0x5a4198ca010001 0x13642cc850d05f6)) (q (w 0xc84193886b050e 0x320c31a43218b32 0xc8619086d90b32 0x1a2193c16d0f89) (w 0x31ec363450d8506 0x2cb43f245998642 0x320426c45a1985e 0x1c7430a43218642))) (q (q (w 0xc8619085988c8f 0x16661648c53058d 0x1b1e005801105b5 0x2fc0b180bb0a59) (w 0xe415d808b123e 0x59432f408b864a 0x1b6600a8928817f 0x10b421b82970935)) (q (w 0x22c2c6862b017e 0x58c269866f0962 0xa044ff80390db2 0x347c0ab86d7002a) (w 0x1bd4530408b89ae 0x1c2c683c907fe 0x13543ff84d3001a 0x27fc26b80390db2)))) (q (q (q (w 0xaec00940bf802a 0x12ec2dd826d0736 0x55c67a80bf0392 0x1b5c14087ff13fe) (w 0x347c05784d5002a 0x16c048408b8116 0x2c9400940bf84da 0x1ffc01c808b017e)) (q (w 0x1b5c1408d1f13fe 0x3bc26a801502ae 0xddc0d8829a8117 0xb423a80fb0596) (w 0x2ec2da839f1922 0x17d430b40bf8576 0x10dc217853f0e92 0x7fc32f874f0812))) (q (q (w 0xa943d58c6715aa 0x1f9c3f8861b171a 0x20d436b83850fde 0x284468f849102c6) (w 0x135c1af84d30962 0x59407784d50fd2 0x2eec05f866c81f7 0x2e340008c890572)) (q (w 0xe407d808f04d6 0x55c36b8d1f0ffe 0x5943f4835f0116 0xa0407784d509ae) (w 0x2fe19782ea8117 0x3ee3d881670fa1 0x26020b3c45b13dd 0x2841514297886e))))))) (q (q (q (q (q (w 0x286179813b0566 0x2152159c4370fbd 0x234a15dc66d09b6 0x3141bbc52d128e) (w 0xe6e4a387b8870b 0x255469c8c7d06e1 0xf261fa8c74873f 0x20743508aad058d)) (q (w 0x69c0c681a5063a 0x279c07d8c6a87eb 0xbec18e8c4317e2 0x130c17083f5107a) (w 0x183401581bd038a 0x27f415989ac81f7 0x178414984b10e9a 0x1742159c31d05e6))) (q (q (w 0x2ea207dca4901f6 0xdfc29c85b903c2 0x3ec00041e19436 0x246451e861681f7) (w 0x2ec19986b50d72 0x5440aa82fb02ae 0x7821fac02b107a 0xfd45918b81038a)) (q (w 0x78630684c3073a 0x19dc29a818117f1 0x1834102896116ee 0x606306806903c2) (w 0x32520f0c68d12b1 0x1b142c343f585f6 0x2ddc0c643ff8a02 0xd4c4b08705107a)))) (q (q (q (w 0x17644e6418d840a 0x55405d883d034e 0x1c0426f442f838a 0x55c0bb817b18ce) (w 0x10bc0aa81511666 0x14ec505442f80d2 0x1a419c83610a72 0x55405d818d073a)) (q (w 0x3ec0c083f5085e 0x606000860d01f7 0x48c0c6c1510fe5 0xe840f4850b07eb) (w 0x145c0d188570ae2 0x147431a82fb033a 0x21d44e284b10a36 0x1fc331442f9192))) (q (q (w 0x112c00e80990756 0x322c37b87070942 0xfbc0a88281169e 0x67417d888d1036) (w 0x32344f48c9112be 0x4cc464842f11b6 0xca426984b110ea 0x147431a81a10346)) (q (w 0x1fe11c89c50a36 0x22ac1d3844b0319 0x236c64689e900fe 0x21d409988c9085e) (w 0x68c19484d30962 0x146c28e86350342 0xfd42ed407f938a 0x10bc46d807f0002))))) (q (q (q (q (w 0xca409984d31192 0xbec0d081a310ea 0x271428d851d0c6a 0x4ce2c4833280ff) (w 0x1f440b68c851389 0x146c28e86350646 0x15e42f2407f80fe 0x6744f98c24831b)) (q (w 0xff446f81a30342 0x151430a4329880e 0x251c4ed43ab84ae 0x6740d081a300fe) (w 0x1fc150832880ff 0x2a943c8407f98ea 0xa040b681750fa2 0x1fc0d0819d0346))) (q (q (w 0x67601a803c80ff 0x1fb40d0c3e908f9 0x11f44e586188347 0xca663e887a8503) (w 0x782027c04f0271 0x17c0b543f5885a 0x333427b405f82ae 0x55c02780ee82d7)) (q (w 0x40e0818cf6809f 0x326a1fecc7d0ff1 0xe161cd83850cda 0x24921afc07f06bd) (w 0x1fc23f439b80fe 0x112e03f89d0885f 0x3a009c07f0025 0x1fc004400f80fe)))) (q (q (w 0x116e03f846a8013 0x27fa235c07f1241 0x1fc594447f80fe 0x128603f87648937) (w 0x2c3a26ac07f1515 0x1fc32144d780fe 0x142e03f8bee89b7 0x302a28bc07f158d)) (q (w 0x1fc576451b80fe 0x4be03f812e8a3b 0x4a21aec07f06b9 0x1fc3ff412980fe) (w 0x14fe03f8af68a6b 0x2bba2c3c07f0efd 0x1fc1c7458980fe 0x174603f8d10871f))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,107212048482320),(13,986399374907277334),(19,15436406921),(21,100067303481398),(24,113811735502881),(26,1053944579668435079),(29,596752388456989396940082192529),(30,15436537990),(31,4649849668905177246855952763819621033412083729),(37,1540294300586926102),(38,6494024117452704669832),(39,8117481710027910766625),(42,563012081130143773),(44,936862535705043083),(47,66498447062036792755699745),(48,963884132261617799),(49,17780290650635751623875466738102665233),(52,14362787926),(61,131956831871110),(63,229),(64,6899870500373311791134),(65,508963937866604576),(66,1085489020795371696),(69,1139543211708235809),(80,66497856896849516015362163),(82,12013789331),(86,3416427),(88,7859258829188820549779),(89,104576031409769848825667615),(92,121508719665298),(94,19109680895795185801375669406971191302),(95,777520040665255825968759955489),(97,71032730672954528108724358),(107,3948067152569081397327),(109,12282224775),(112,5132014189020592667226374608658569),(114,2535581007550024119655122025644066),(118,68726725247035),(119,10604478497),(120,1630431714076123171),(121,1035927981598490667),(122,8670902060383414247575),(123,109412029908202684592807978),(125,4685766513304347480740719527616558),(127,120410953302175),(128,203417369329699),(129,515031419168469552435939123339),(130,1540294300586926150),(131,8892267506062165672111),(136,8043618172539943247899),(140,118210050777247),(142,409868250168680467),(144,2332724719934071624302412618268703),(147,131953073455136),(148,846779546028277874),(149,1825612478804273427332050008104978),(151,76473450457213299792085186),(152,5132053817309495511269981197672624),(153,6174507040),(154,579425459663930110100767072390),(159,68727262249020),(161,15503671382),(163,16107044897),(165,1288047087694594070),(166,10738720791),(172,1080950782457413665),(173,6107160605),(175,50033617788953),(177,14362001441),(179,12618036868312082325583),(180,481918149437308975),(181,106394770266964405961097232),(184,5301805073),(190,12282364079),(191,71032804635591001771557038),(192,69823362131476081516896302),(193,80273610948643),(198,4612203994514123972650),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,76171182131329593450250374),(204,9298244509315087335593),(206,1053968769125638319),(208,5839142934),(209,963857187179053078),(210,107214464712872),(213,2089335797133173826439968242941962),(217,63779392602162),(219,10847144907794660253702),(223,113809588019232),(225,12282355879),(227,819750800968704134),(228,1085497268072161425),(229,1540287703248658454),(230,15052993574142812373024),(233,30239925518358),(234,8855473070161667678241),(235,15503638614),(236,3154452512),(237,14698561568),(239,68727195140187),(240,47834259308566),(241,70427898747188300177637512),(242,13577735994431354273839),(243,131951999451169),(247,67133518563449852033142546417290903586),(251,163425616307353245215308726278),(252,10994736874783114616842),(253,10994736881380184383498),(255,113260301500449),(256,1085496717980688557),(261,8707921672960638042284),(262,1053937981860438154),(263,1053944578930204810),(264,1053944579064422538),(268,9335137998015148032176),(269,1414190210337841178),(274,76473450479738993235148974),(275,76473450479735695975235728),(277,1139543211574140983),(278,265742616732360726),(279,9335137998562622144688),(280,1053962173465280683),(281,1135037413930401981),(282,1666451723256750181),(283,1382802750310584181911351040286974821047517218),(289,1360149213027319846),(292,596756014607177867081553363110),(299,15089999657226100555808),(301,68727194746912),(304,18611220377559431438428876180721778719),(306,8892357563211104788655),(313,1499270),(314,563013182924087356),(315,132505043869767),(316,7505070978810781734718419558088734),(320,57180443787286),(321,1761394),(326,11289668611578937106450),(327,11289920815357093109778),(328,130872714015390714659561527),(330,102816485367922),(331,846849518568709254457546358856),(333,126454441230369),(334,13960339651),(335,7158183480145334026354),(336,1892466),(337,819754100241612915),(342,132505044328583),(345,344404639664941815230427826701230201004119),(346,108203104115611853010952271),(347,1080966727188471920),(348,7969808679346279465096),(349,131955221250102),(350,58830449360938),(351,134705007009907),(352,277330306866150144393750085666),(359,1058470171944280203),(360,14315123812294747291714),(361,103371201177208933120139334),(362,8855419042361449373723),(364,720663358466613327),(365,711649014735487009),(367,118208171401249),(373,777520040665260331767813251119),(376,130300517253179),(387,11585118260682304167978),(388,960671695881713977011655163933),(389,20771357899574858552920570202153041951),(390,8855139785649448001595),(396,2515266397298923014271456770277404),(400,139104395567159),(403,102265050841121),(404,1080966169043001376),(405,76170444040882567685316756),(406,1135009922515615900),(408,12684992558),(412,5839044630),(421,19109802627393729415825154918708428832),(423,14499591248083033849922),(425,129205704024239),(430,72845861093901949281116299),(431,116561924391106),(436,37783175096029308653264927),(438,76473413581726354863652979),(439,925728),(440,8855256894083166822423),(443,1135026960583024662),(445,1396203299350659110),(448,968387183005720710),(449,94904624852840169098043423),(450,9298140897934140399703),(455,121510599196879),(456,1049465171377447046),(460,139104060407989),(461,977399330331181209),(462,15705333875),(463,72542264476315556566679599),(466,1630361895557636173),(468,126458199982195),(469,1012748595774693332625628872736),(470,8670987639222433071242),(471,427411269541433626037819477481425268195334),(473,129206509478033),(474,311),(475,925769),(480,1058472370632253579),(482,8707921672962785788108),(483,1053955576194228362),(484,5302181920),(485,1053962173398212746),(486,11807051216545395376158),(487,1080992568865276009),(488,563013731203121184),(492,307042076882487431396084695084),(493,56630687948822),(494,120960977641586),(495,68727195058258),(496,563013181917323351),(498,6936696433977102327948),(500,343),(501,963870386419859479),(504,120410953375858),(506,116004315774998),(507,13208377720165357969483),(508,465561775529117575924014466722377843097634),(510,1080950775141892126),(511,33853944816855327812714540),(517,12322934004626561294410),(519,1058448728984215667),(525,131955691233486),(526,23624032288),(527,1499250),(530,72845344589573134576918664),(531,139104664068210),(532,8338914725096383201394),(533,1099002567986659442),(535,76473192121710581361229939),(536,76473450479738993033724019),(538,129208120270962),(540,14020088509202183315548),(541,7600716163088030679087),(542,12470404365078758055954),(543,120402361974806),(544,134704402956403),(547,120410819158130),(549,1139532216458084546),(550,7158178972145177116786),(552,120410684416114),(553,93700606493217123155705906),(554,963886882650996851),(555,981901281160478835),(557,9335137998014409965762),(560,1139531664017686696),(561,463901001410535466),(564,15235178610),(565,995415927595483293),(566,139104664330354),(568,129207382007947),(569,1504253408134668358),(570,3547447),(571,134704335839346),(573,188022327492678),(574,188022327492630),(575,1139532215182966941),(576,1540278906820018198),(577,100617126207534),(578,11585073225236054728730),(579,1396179110094872614),(585,15436898419),(586,47832447205401),(588,1080947483117223969),(589,120410416431298),(590,1139540462862499955),(591,8892168412026620747834),(592,98968060395688),(593,1558296054712582170),(594,1558295504352788506),(596,130306826453197),(601,1139543211641512051),(602,139102919499890),(605,1085497266461343889),(606,8855473096552094556231),(607,4612167953620597448730),(609,842273197621600371),(612,76473450416684750496833712),(613,1103511663695790195),(614,8080633258976881090700),(615,1139543211574403187),(618,9335038905077705801922),(619,1139531116342476994),(620,1139543209493766259),(621,1085484072456282306),(622,68727262109756),(623,106394770212927811797835808),(624,193519348686880),(625,792375319070627035314632597536),(626,12987070839973460172832),(627,8412526042863006523531),(628,1135039055345377392),(629,7158160953350030549130),(630,1540278906819895327),(631,7674638256168789745799),(633,23623073872),(634,23623073824),(635,193520221159456),(636,23622975520),(637,1139540460714754163),(640,194620672491619),(641,194621209362531),(642,194621209395299),(643,120960977100914),(644,277330306866150144393750110242),(645,842273747646120104),(646,12214747222),(651,626470506366937841476809498769),(652,138554572169328),(653,98967590625448),(654,120410080870557),(657,916151800253308249208303517746),(658,70729318626425203118358642),(659,102816619511922),(662,63228026216470),(664,5111763977948954719381432126767249),(665,1135020363647705166),(666,1085484072456175761),(667,70730241085243671257890931),(671,36723858606824665919647665611294736520),(677,13282160193960348811304),(678,69521277926230652866912298),(679,1103481976277581939),(680,5301862417),(681,842273197286113395),(682,70730646661362233630933022),(683,986405979695497331),(684,131957033337000),(686,1032479775976032704315389599826),(691,1657386792527716399),(692,1712160),(694,8486322015906839584791),(697,1062978718434410635),(703,1139531664151781490),(705,94909974516707936260407322),(706,132506990485703),(707,98967791960232),(708,4239503983514933213677429541929096),(709,1139527816330846322),(711,626470506330030860124707995828),(712,13356005721448724906026),(714,968354193495605302),(715,76473450412170705508991157),(716,93702598165046504173453352),(717,1080994218401956027),(718,1080990364205138054),(719,8782565635006702168346768122830877),(720,93698613920561149874987046),(721,819740898048262176),(725,837748700964577338),(726,9335106446426121814154),(731,1585399020431048783),(739,1080966175620202557),(740,13893156896),(741,139102986346675),(744,98967926169768),(746,1058472368484507787),(747,371),(748,3691298838),(749,481918149437284378),(750,63225878470678),(751,1338782651207984607975840436797446),(753,127005338443921),(754,517973337956999210),(762,13724936101522781667380),(763,70730646877534465519370282),(764,70730646787462470421659686),(766,131955220938833),(767,13208386732862775025702),(768,10671538209),(769,1053969871657287846),(770,7261682063565781206096727329161263),(771,1080977172749303840),(772,8855256873742201479190),(776,4243233054552609906714),(782,1053959974643187826),(790,68724845707293),(791,206716575572072),(792,8892357580805170053314),(795,1441281085924556832),(797,981897978934591520),(799,12683968544),(800,14351864145614343323654),(802,14499438098204019736582),(803,63778654224416),(804,14315123789751604543522),(805,2312442300355490579888528234397714),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,129207314825423),(810,129207314800838),(811,1040455772025438313),(812,76473450479738995181469900),(813,3547451),(814,1053945129088696458),(817,193138595101796551330933850118),(818,14942159963120948469778),(819,128652524994593),(821,72845492303149400416706591),(822,12214255649),(823,119857371365409),(824,491568),(825,3383583),(826,2547999),(828,10671562897),(829,14499591230488700059682),(830,14794739135668052885538),(831,100059182383134),(832,3187015),(833,8855473046524315656291),(834,10884029392041627942946),(839,128653464518689),(840,3481903),(841,3547439),(842,132505044336785),(843,3186995),(844,120960977641619),(846,131951059410991),(848,3449143),(849,175925820104729),(851,68723436552224),(852,3383611),(853,13577366650333239574575),(854,132503030833198),(855,8892393606303452627088),(856,9335133469124001595504),(857,80273610948709),(859,102816619511975),(861,508963937866612768),(862,1666400589322141746),(863,3547457),(864,1712220),(865,1612350795918622790),(867,107212988104737),(868,1711436585595928635),(869,15052993570294320398402),(870,1396172513025007638),(872,3318099),(873,2271877479334687806636249575604240),(874,3449191),(875,10604380193),(876,564565645203929936007949082760),(877,1053944579265749130),(878,8855491084563197567006),(879,3514703),(880,62125561430054),(882,711649014735487006),(884,132506990739537),(886,16443400371),(887,517946396431958042),(888,4612203964823819780118),(891,6174670880),(892,3514715),(895,1035908187906162790),(900,1080983771161509969),(903,1080944184179867760),(906,424),(907,1711436585595797564),(908,626470506330030856275813327042),(909,65289927079803932852248712),(911,1085497817961980074),(913,1053944579131490442),(914,1085497268005109960),(915,14697603155),(916,3481963),(917,65289410557456870878118033),(920,277331515939597768003812868140),(922,8043483057952845250653),(924,517970588104056911),(925,139104597278781),(926,1139543212648112304),(927,10551929453568162258970),(928,10133889074),(930,14429708435),(934,1053922586415644778),(936,68727262249052),(937,792720405232156705),(938,2170465435547780508135207559380998),(942,15705358563),(943,47833453879327),(945,563012083009585200),(948,121510666248348),(950,130305953980587),(951,1080977170870444062),(952,1396163716932059167),(953,517964540790104090),(955,175929444237359),(956,123323420671525001649209376),(957,702640715096104976),(960,14429708423),(965,9298244509318174343337),(976,131957033337007),(982,14362820694),(991,175925820129309),(995,896344759624742151614636867626),(996,927827294809628700),(997,1540278906014588953),(1001,7158178969948368552070),(1007,481935743771099215),(1008,129205167079599),(1024,8389353504),(1026,1695939),(1028,8855473083357954695207),(1029,259998541189180248672323338274),(1030,1053958323832209555),(1032,873778601320824878),(1034,2028404386284037923462673126735878),(1038,420),(1042,188030649032774),(1044,132506654728361),(1046,927841589400092719),(1048,170434973065254),(1052,123615100291544634567647238),(1053,175930249486368),(1054,103366643671187),(1055,14315123789751940145186),(1056,122407096840658888262115334),(1057,11585037196439035723823),(1059,175933605888032),(1060,131951865233441),(1062,14905419600110645796898),(1070,1139531116342132769),(1079,8892389113699277168815),(1088,12550840490),(1095,9335151511563212128460),(1096,8892258482369363951663),(1104,15089999657227509891106),(1126,7261682063566961941832633420562511),(1150,1053962723153600659),(1153,196819561537571),(1154,8043618185727237677083),(1155,13893189713),(1156,129207314800841),(1161,990895282718867489),(1162,113813212446865),(1163,8634058098081557733406),(1164,3449209),(1165,62129319567392),(1166,21542895720),(1167,64986551913254707258335368),(1171,7785381920),(1173,7785283616),(1174,69823878784447326914625681),(1175,1693422187086487655),(1177,76473450479741192996667580),(1178,57178295943190),(1179,116),(1180,819754099772031030),(1181,27649507360),(1182,57181517430822),(1183,1080990364070625361),(1184,594245071879327059109264850984),(1185,3481959),(1186,517972787932479526),(1187,1024115),(1188,7785554023),(1189,359),(1190,1058466873409683663),(1192,13892149319),(1193,118211393175687),(1194,3691397142),(1195,132503701938349),(1196,428),(1198,8412670175645416308881),(1199,3547423),(1201,11142297321521979711530),(1202,12282224787),(1203,927841588460568607),(1204,175929444130848),(1205,1080983767806247005),(1206,32438948806682),(1207,103375628089504463476916294),(1208,409860003831472150),(1211,17594266632214),(1212,132502896590993),(1213,9335137998015349252265),(1214,87971601784967),(1216,103375185313601849316196424),(1217,63779392733266),(1218,393241),(1221,393248),(1222,175930249535536),(1223,139104596893867),(1224,2629947),(1225,1139543212648366288),(1226,1139543212648317130),(1227,563013181514416160),(1228,139100771729565),(1229,129205234262191),(1230,963850593868234838),(1231,193522435842080),(1232,3514721),(1233,1135026966689980494),(1234,3481935),(1235,563013731270230048),(1236,1085495618804785327),(1237,3416379),(1238,981864992377716826),(1239,1134987379708313724),(1240,837749804301860922),(1241,68727195009084),(1242,139102919450829),(1243,517972787932512298),(1244,118211393175703),(1245,26391433527334),(1246,13208332681418425950255),(1247,3383607),(1249,7933045805483658739859),(1251,3449175),(1252,3383639),(1254,819735405792378934),(1255,62129319985222),(1257,936836693155217457),(1258,3416445),(1260,138550948626493),(1262,87971601784979),(1263,819734300642893855),(1266,3383631),(1267,10671562899),(1268,3416411),(1270,127005875364010),(1271,1540287703248683087),(1273,925799),(1274,1035930179346415677),(1276,1612350795918393382),(1278,927821796849270862),(1281,8633787858466026315806),(1283,14698561741),(1284,12987642854858214735904),(1285,104),(1286,1657386792527724591),(1287,7342541796896791240926692544692264),(1289,3481969),(1290,11437373171306787553299),(1291,14161272979),(1292,4612203994514123972682),(1293,127007553347719),(1294,175925014822929),(1295,596758434119240261596547211430),(1296,11745411121),(1297,3449203),(1298,3039553),(1300,118208171581593),(1301,131956831666206),(1302,188030850195478),(1304,3154378769),(1305,8486484158686758821927),(1306,129207784521837),(1307,3039543),(1308,1794243),(1309,65289669010057027776749704),(1311,7583948832),(1312,8389091376),(1315,8634112156672665083962),(1316,1302561),(1318,175930249314333),(1319,29922832695026112912244742),(1320,1139544860908806301),(1321,25233875029),(1322,3416435),(1323,1139543212648317098),(1324,8634112154473641828406),(1325,131954684067921),(1326,1134993975368638494),(1327,91277847448039477437923375),(1329,8670992152169519997106),(1331,175930249535520),(1333,1666400589322010674),(1334,1441220604195110944),(1337,1139544862318485724),(1338,1302551),(1339,21476384800),(1340,132505110650929),(1341,11745444009),(1342,11812519982),(1343,13651108582383788974135),(1345,14430036127),(1347,120410953302163),(1350,76473450479738995382894798),(1351,139102919475357),(1352,108203104115611853010690095),(1353,11677589535),(1354,1139543212648267957),(1355,132502896558225),(1356,25233956979),(1358,7584055375),(1359,87421443293329),(1360,3375220),(1361,1053962173465280650),(1362,10671595665),(1363,27808651491857247890653213),(1365,3209981194294905790490),(1367,1657386792527921231),(1370,113262785183791),(1371,71032730812578761746538634),(1373,14831714336),(1374,8389353552),(1377,1585317101915709472),(1381,3514711),(1383,1666456664415027250),(1384,1612416773058781222),(1386,753744),(1388,65288746528717261354746001),(1389,307042983687456028022492430370),(1390,7674534665130150518817),(1395,129207314809039),(1397,9298240006267967594703),(1400,9335115471769533120691),(1401,129207382008015),(1402,87421443252359),(1404,1612345298024587305),(1405,129207314800721),(1406,11437508310083813433366),(1407,128108608487631),(1411,132505044304017),(1412,1049465169229701254),(1413,2312442300355490579888528234397719),(1414,11745443879),(1419,1139543212312354989),(1421,873796744135131270),(1422,3367548648892260790728930442054176270729756678),(1423,1080994218401956011),(1425,932341339932147846),(1429,1932107468168159302),(1430,1396179110363324454),(1431,139102919409821),(1433,963870386017198219),(1434,1085496717511090321),(1435,16174678048),(1437,13651113095330943262770),(1439,1080977169931173935),(1440,113260302041135),(1441,3506207),(1442,8855274911783164182555),(1444,68723436568618),(1446,837768498281513018),(1447,810742502202261534),(1449,9298244509318241452204),(1450,12550791341),(1451,986399381686542483),(1454,138553096110173),(1455,981886983817895994),(1456,1139543212648366256),(1457,6107168797),(1459,1053962723422486666),(1461,819734302320672815),(1462,873796744672002182),(1465,9335151511563211866284),(1466,96768768680071),(1472,127005405601927),(1473,96768768532615),(1474,8892141388779454971934),(1475,13208386729564038815782),(1477,70730646913613844503167147),(1478,8892141388778314014750),(1480,139100771664029),(1481,2312442301262406305528384630046738),(1482,1139544862318485692),(1483,8855274888140710928435),(1485,1974304),(1488,1135026963468754974),(1489,15053101674829869383732),(1491,11409866798),(1492,131957033410728),(1493,176477790928928),(1494,96768768655403),(1496,127004197142558),(1497,15637799081),(1498,1053962173465305226),(1503,87421711728785),(1504,1058471271456170178),(1505,1135020365459718225),(1506,130305752514731),(1507,76171219020333934464827560),(1508,8633913992795529773191),(1509,108202698242195238399959087),(1512,70730646931632093517660294),(1513,1396214296614461471),(1514,1135033558256984169),(1515,100615917846558),(1516,8892267487368991449233),(1522,1139543211641249949),(1525,1062978719843836079),(1526,124806650757288),(1532,9298240006267967332527),(1533,100617059377297),(1534,14698561611),(1535,114363102224523),(1536,391843406298734618),(1538,1396179110363324438),(1539,139100771754162),(1542,927840490828922958),(1543,8486430115490425069607),(1544,96768365748270),(1546,193521630437408),(1550,8633913996085943459883),(1551,753696),(1553,9298140900131283918875),(1556,1630433370859986986),(1558,1085495067438088337),(1559,1396163716931960863),(1560,129205167055017),(1562,10671562887),(1565,7932973744041330139274),(1566,11807051242930184871984),(1567,720662261974933565),(1571,14942425704639981224002),(1572,747805852612901954708832616486),(1574,15053106169082238533698),(1575,8117288054694513631372),(1576,103366643851411),(1581,117570471193471488694116358),(1585,94016633266226),(1587,413),(1588,321),(1589,491552),(1590,8389091360),(1591,8634058125025498710151),(1592,70730646931628243549544618),(1594,655392),(1595,117570471175457090184601610),(1596,9335137998015349260457),(1598,7583686688),(1600,1548320),(1602,1810464),(1603,2072608),(1605,4026925088),(1606,416),(1607,1396146124410445865),(1608,432),(1612,10671595673),(1613,1135026965079048224),(1614,1139543212648267893),(1619,9298212923639857995875),(1620,108202661326189092844003375),(1622,1053939631262097546),(1628,927843787483856927),(1631,626470506071704371203474423965),(1635,1139543211641364653),(1636,1080977170870698031),(1637,1062978719373934731),(1638,1135026962529230864),(1643,25233883237),(1647,391843407372533791),(1648,7674768860558251925640),(1649,103366643785867),(1650,9335043388333549133969),(1652,309515236398254127625273671714),(1658,1085481323140030609),(1659,7674566196924947456136),(1661,13208332681419566997542),(1665,981871590654828571),(1667,1080962878159519856),(1668,111829881506892948957519927),(1670,9298244509318241558704),(1671,122407096840672632358789126),(1674,108203104088588605979025455),(1675,1035914782559559727),(1676,1134993977180651599),(1677,8855491099955487432747),(1678,131951596797985),(1679,10604445729),(1682,76473450479738993033724076),(1683,9298212957725321977899),(1692,1245217),(1693,102264782405665),(1697,932356187030601873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c622f0c07f12b9 0x1fc124461580fe 0x18ae03f8cbe8493 0x24b2132c07f04c9) (w 0x1fc5e0464380fe 0x163e03f858e8cbf 0x5fa318c07f0c61 0x1fc098417f80fe)) (q (w 0x86603f82188263 0x382273c07f09cd 0x1fc36c40e180fe 0x1904182830880ff) (w 0xa1c08b811502d2 0x4560d481af0c22 0x2f1a08bc0c50595 0x2f4c17941998332))) (q (q (w 0xa843fa430585f6 0x1f2c0258a0b0a42 0xb0c3ce83eb022e 0x25645658c9108ea) (w 0x344516404b8fda 0x11ec4424309910a 0xcec4ac8acb0c16 0xbec10c4521867e)) (q (w 0x19de19b833304a2 0xbec23f8c9d0c8d 0x16f410c873d0a76 0xd0453f46478b1a) (w 0x1854573468d867e 0x1a362eb868c8c2b 0xcec19f83e908f5 0xfa6141833f910a)))) (q (q (q (w 0x5d44c546b98d1a 0x94413587870d8b 0x8145f5871f0b86 0xfa424986b910d2) (w 0x21bc43446b98a42 0x14841f484930d1a 0x252c29443e98d72 0xfa4346c8370362)) (q (w 0x148444983410676 0x7a4586852887d3 0xcec40e82bd0daa 0xfa444b8341067a) (w 0x224c34685211126 0xcf61a0833b0a42 0x13521f4c43502fd 0x14861f883bd1212))) (q (q (w 0x226c1a0833b139d 0x174a19dc893067a 0x29d43f3433d8bae 0x25645658309145a) (w 0x2142184c33b0c16 0xc2619f83090c1e 0xcee35f8a21066d 0x30e0e082cf0185)) (q (w 0x1702167c31b18a1 0xadc43d433f8a6a 0x185c2f682c08683 0x345c60745d78c32) (w 0x2d5444085868d1b 0x235cc2051862 0x111405846d99992 0x1b8e23a8c2e8163))))) (q (q (q (q (w 0x1e22375c0150d8d 0xe7c43146f382ea 0x1b143cb439f98fa 0x94c15386508d8b) (w 0x7344aa8c6b03b2 0x5ce1848173130a 0x21ea0b7c16f1439 0x22c237ac8f914ce)) (q (w 0x1bc32046fb98fa 0x20fc03ac30900ea 0xb1c4c58097054e 0x209c43188090596) (w 0x1a8437d8c7d11ba 0x20c237ecc6b103a 0x218c40e86a11012 0x1c1433283fc8e0b))) (q (q (w 0xb2c04b82a7109a 0x31ac4c586a108a6 0x237411c8809103a 0x114e1848863104e) (w 0xb1c63b82a70c91 0x95411f806b0596 0x31ac4c586a104a6 0x218c41388dd103a)) (q (w 0x76432847058612 0x1b8a0ecc309039a 0x1b8e648898b047e 0x2a52383c5430c25) (w 0x5dc26f470d951a 0x62c67d881e8e23 0x31dc1684719830a 0x31d460f840d00da)))) (q (q (q (w 0x1c342c7471d8612 0xb2433a814a8b1f 0x19d625884f48297 0x236cc7e10db1) (w 0x171c635470d967e 0x1972396c1590e3f 0x2a3c47c472f856e 0x4cc2e383030e67)) (q (w 0x12ac25887f902ca 0x171a3a1c87b08a2 0x1afc37a8133151e 0x76a2e3c4f50e16) (w 0x1144547884908a2 0x55c4ee8d1c83b7 0x76c47c830318d6 0x10a20edc74310f6))) (q (q (w 0x54003844d14c6 0x1bd6006845103b6 0x1bd421482a10eb9 0x76c00a8007089a) (w 0x152a0edc00d08a2 0xf2419c44298e42 0x12c40b285c68673 0x2c6c0aa87f90956)) (q (w 0x2a4003800d002a 0x114653d8d068793 0x13a425584b1124d 0x1144177863503b6) (w 0x281c329859b0526 0x3458d815503ce 0x5405483c9000e 0x1dc2228c3c916aa)))))) (q (q (q (q (q (w 0x1fe22e3c81d0d42 0x79a31ac5c702aa 0x114a37ac157029e 0x1bd431a88c10c16) (w 0x2c6c13d84510002 0x218c003800d002a 0x3322228c3c90532 0xbd2052c001014a)) (q (w 0xf2437a84539902 0x54003800d1636 0x53c0bd85b68c6b 0x25644d0870d1992) (w 0x2c6c31a82050002 0x12ac2588007002a 0x342288b671162 0x13b20a7c3c90152))) (q (q (w 0x126a276c8c1085a 0x18d600a84a7894e 0x1bd600682990e5d 0x1c3630680070079) (w 0x135c235830d11f1 0xdcc3608402861b 0x5425584b1061a 0x18f447c430d90f6)) (q (w 0xe842b185770c3e 0x18d40d984ad0bce 0xbec394830d085a 0x23c468d81690e2a) (w 0x40ed887b050e 0x2bcc31a8652861b 0x14e4475430d861a 0x100c27f81a7072e)))) (q (q (q (w 0x1a841b085d3059a 0x323440e81e114aa 0x113c460842d01a2 0x23c405381550ff2) (w 0x76c00a865f073a 0x23ac27f833c872f 0x10b41cb88630c1a 0xd7c0ed865f11e2)) (q (w 0xe5e22480150762 0x94433181611915 0xb8c4a2824b0042 0x26dc0d381e903ea) (w 0x18341a088eb0e46 0x209c049800d0dea 0x5543fc823907de 0x5432f88f1014e))) (q (q (w 0xc241cb83a103b6 0x1c0402f84f88127 0x13b420189c9080e 0x26dc475864306e6) (w 0xa1c43d82f903d2 0xd7c1cb809310c6 0x113c00683a10762 0x1fe405480a30892)) (q (w 0x23c425380a702aa 0x12b40ed80150cbe 0x203202fc015094e 0x24e02f80150cbe) (w 0xa1c18686830ba5 0x323452a870d10c6 0x21ec02f842d11e2 0x5432f81db0126))))) (q (q (q (q (w 0x2d14185873280bf 0x21ec46e88270ff2 0x2d2447c40938612 0xdea051c05f151e) (w 0x24c05187d7022a 0x1c3443182870c22 0x468d881d0d42 0x23c40ed88dd104e)) (q (w 0xc2443d805f0ca6 0x1c8c0d381d28127 0x194c00681550176 0x21ec143809300be) (w 0x177443d40a383b6 0x1bc2053c1db0176 0x2bc3da80c102ba 0x21ec0ed80a70156))) (q (q (w 0x23e41e480a30ff2 0x25b2053c05f151e 0x19d425540ab81e6 0x230439f86730e02) (w 0xa1c16180ab0c16 0x29c0ac8b4510f6 0x17c00380a30ff2 0x218a049c09303b6)) (q (w 0x31aa049c0930e1a 0x24c17982fb028e 0xa4c23784408147 0x12ac0ed80a308a2) (w 0x29402fc05f0126 0x24c4cd8b668127 0xbcc006805f0152 0x28e02f8cc88127)))) (q (q (q (w 0x1c0425885b71161 0x12ac0aa80d918ce 0x2d9a051c05f0146 0x3405180010fc2) (w 0x17c36c40a380be 0x67c18f832c814b 0x1f5c0ac8a4c814f 0x23e40538d070636)) (q (w 0x319c35a80930d62 0x42f18796814f 0x1fe44588cc900ce 0x34424084bd014e) (w 0x1fe405286f510c6 0x28c22788c1085a 0x285c02f89591596 0xafc25540a38146))) (q (q (w 0x24c05180a9029e 0x28e1e4809383b6 0xce2052c4ff11e1 0x34402f88b102ca) (w 0x1ea02fc7f91182 0x1c02f88630c1a 0x1822053c60f00bf 0x218c3fc87b50182)) (q (w 0x270c057872c8157 0x24c43d80a70156 0x17c22780a303b6 0x3012051c96500bf) (w 0x2074350887b14ea 0x28c43181db0126 0x10b456740a380be 0x2ae5108000814f))))))) (q (q (q (q (q (q (w 0x1e5c24c816f066e 0xb2c3eb81a7154a 0x2ec4f387b50d46 0x324423a8c670d6a) (w 0x3060aa80eb10c6 0x307c47c899912d5 0xa64075cd1d1002 0x30443d80a3119e)) (q (w 0x113407540f393ce 0x230407983710a5a 0x3400a80070e8a 0x21ec4f380a3119e) (w 0x6c408b40c18182 0x3ce184875481d7 0x1932001c3090005 0xc2432741158612))) (q (q (w 0x51e18486ca822f 0x19020a7c309069d 0xc2432241598612 0x586184884082bb) (w 0x20e20b7c3090695 0xc240fb41d38612 0x6ae18481aa83b7 0x1cc20fac3091015)) (q (w 0xc2462341f78612 0xafe1848b1c8497 0x3132185c30907f1 0xc24332430d8612) (w 0xce61848c76865b 0x316a1a0c3091029 0xc241ec434b8612 0x4ae184812a869f)))) (q (q (q (w 0x18a1b8c3091a1d 0xc242cf40638612 0xf261848778872f 0x3920e6c3090399) (w 0xc242ef40e58612 0x8de184823687b3 0xeba1fcc30919d1 0xc2416843af8612)) (q (w 0x486184812085a3 0x218c00088090bb1 0x59451487f88613 0x442224c8491a3a) (w 0x46407d41118282 0xefc008849a81f7 0x114626389a6877f 0x23e2237c2890599))) (q (q (w 0xfc42554481947e 0x12660b287fc87e3 0x2e1a253c7230001 0x2bf430b44bd9296) (w 0x13b64be870e898f 0xba6173804705d1 0x19222cfcaab0285 0x3645df45b782b2)) (q (w 0x17663d0853881b3 0xb6a2efc1650fc9 0x23427785e380ae 0x1b5c0778d1f02ae) (w 0x1f744a3830a89df 0x25643af86df1596 0x2d82304c367157a 0x7fa0f1c45b03c6))))) (q (q (q (q (w 0x101c211866d0c12 0x126422c808f17f6 0x10941aa80b703c6 0x347c36b803701de) (w 0x20a414d826902ae 0x178c04341e382c6 0x123c03f810901ce 0xdc21280b703c6)) (q (w 0x1b5c13480ef1a3e 0x14d427741e382ae 0x23a22cc6d70d8e 0x78c22c80150a6a) (w 0x9a436b8d1f006e 0x5543f441e382ae 0xed416680bb01a2 0x11660c78287034e))) (q (q (w 0x1c8c12685b50add 0xd0c1a885d90a72 0x63c0c98459068a 0xb0c4d889cd0542) (w 0x8461d6821088b3 0x64c10884590285 0x214a108c18f068a 0x8460c782110c1a)) (q (w 0x26540e385590a71 0x301c10841c7840a 0x267455182b2875b 0xeb414a8a390c16) (w 0xd440c9819b038e 0x18340c783450686 0x34414041c78422 0x3ec29c86e50a76)))) (q (q (q (w 0xd0c0c98239037a 0x6960d2899d139a 0x1cdc0d386570b5d 0x1c3c12c8c671376) (w 0x10bc2b789950aee 0x10dc4c781a50002 0x182c150899d0882 0xd541a1819303d2)) (q (w 0x63c4d68211068a 0x63c51c81c70c1a 0x6f651c818e834b 0x15743118a351131) (w 0x12dc646834513aa 0x182c4ce84370bd2 0xa844d789ad0326 0x6960d2818f037a))) (q (q (w 0x22720dec2370bc9 0x26ec29d85a70b7a 0x32b42f284bd0452 0x63c0f4874d041a) (w 0x69437f89cd0362 0x34e40ec41c78002 0x1d4431485ef043a 0x1d843598183096e)) (q (w 0x12bc4d6867918ce 0x20144fe8ab50876 0xd1c4ca89af1376 0x15bc2bb80010362) (w 0x20ecc3450326 0x1c3c00081b10dc2 0x7a44e681c703b2 0x71e0c781a50dfe)))))) (q (q (q (q (q (w 0xd9c21b8a7503c1 0x12bc2ca89ad133a 0xb0c40289fd156a 0x63c1a28347038e) (w 0x71e0d286ff0002 0x14ec20385c51139 0xe9c5e580d70816 0x786141899c83b3)) (q (w 0xd1c25789ad03b2 0x1c5436f8943068a 0x834656822912b2 0x107c4e680010e9a) (w 0x69437f81c7031e 0xfbc55a800083b3 0x8de34887148423 0x64c4ca82430e1d))) (q (q (w 0x9ec1bd4281868a 0x20742f386a10856 0xa044d784b70ea2 0x84425789ad046e) (w 0x7a40ec856f0aee 0x107c4e681b1068e 0x71c0c9818f068a 0x64e00081a50dfe)) (q (w 0x64c0e3c8051105 0x71c0c74193831e 0x73608b81cc838f 0x26c4091896d0516) (w 0x1ca407b8899040a 0x1acc0c181e90e2a 0x1bfc0e38193031e 0x7820ecc9ad034a)))) (q (q (q (w 0xf6c4ce41e181a2 0x69437f81490506 0x107c4294211838e 0x63c108897703c2) (w 0x71c039806d03b2 0x104c54f878880e7 0x1ea40e58c750176 0x2b2c1b3818f0f96)) (q (w 0x69437f81c712b2 0x72c01e88528397 0x63c0d28283133a 0x72e0c780730fd2) (w 0x76630787391339 0x29d416681b50399 0x1bbc1438041024a 0x8144d881d9139a))) (q (q (w 0x1ca435080f71132 0x1fa40e58715103a 0x1acc0c181e900e6 0x26b40d286ff038e) (w 0x2924039c18f0326 0x494363818e824b 0x1ce0c78a3900e6 0x218a092c2071995)) (q (w 0x540394183972e 0x12144c883328327 0xc9423f8596834b 0xbfc0e786d28397) (w 0xccc4c582c705fa 0x76613186d6839b 0x78607380330571 0x1772103c3b51659))))) (q (q (q (q (w 0xee428e42118176 0x98e0ba8792846f 0xd7c00483791475 0x26005805d00b6) (w 0x347c16f8add0dad 0xb7c68f428185be 0x42405b80088517 0x1b5c01981e1021a)) (q (w 0x55c140828b01ce 0x2616f80ef05be 0x3bc36b803319c1 0xb7c00581570736) (w 0x2616f8d1f0012 0x347a140c2df0dad 0xce16f82810066 0x7745ba81d50001))) (q (q (w 0x784203860f05ba 0x2dc29a860b021a 0xcc0ab80e70212 0xb7c36b80ef1a3e) (w 0xa6a019c0090016 0x79c4f980e78c16 0x1b5c24785350213 0xcc004800b03c3)) (q (w 0x9d2004c2df1a3e 0x11c4347813d05f6 0x1b5c077815700ae 0x15c63180528067) (w 0x177c14386d701de 0x19b2029c00905b6 0x14e14180530c1e 0x2bc235839b0e55)))) (q (q (q (w 0x1344029801501ba 0x1b5c0778d1f095a 0x113c42e849880a7 0x14c59784988503) (w 0x1224086405381de 0x3c01c808703ba 0x2dc672839b06be 0x13c1dc84ab016a)) (q (w 0x126416d84d300ae 0x347c00481570502 0x14c1a286d701de 0x9443b181e6809f) (w 0x22404384070a6a 0x1334347835f0072 0x55c02b83c30772 0xd1436b80ef1a3e))) (q (q (w 0x11ac01c807e810f 0xac4195428189a2 0x113c4e182810276 0x55c04382db015e) (w 0x1b5c0778d1f0012 0x14c027861b068a 0x38c69c404f9492 0x25e400040538c02)) (q (w 0xf9c6278456810f 0x1c6a140c35b07c6 0x241c040e181c2 0x78468f428b871a) (w 0x2a5c00041e180a6 0xb1c0d381b10563 0x324423a860b0536 0x183c3368283050e)))))))) (q (q (q (q (q (q (q (w 0x84424642b38dae 0x13c141841b08ae 0x784159860f0cda 0x14c2ef828b0dd6) (w 0x91e12380008423 0xa0c222828106bd 0x37438d848d0072 0x55c14581e10422)) (q (w 0x1b5c0778d1f009e 0x79a0f0c0530dd6 0x422108c29b13e6 0x78402986d70846) (w 0x1c945e289788213 0x111415789c283c3 0xecc05a835f0216 0x30ec36d85d105b6))) (q (q (w 0x934127826717fe 0x1b5c077800902ae 0x27e40d3810900a6 0x100c1b081e103ce) (w 0x1b5c40e86d50802 0x42e029829b0212 0x19b40d88b2d0505 0x11d408580010c1e)) (q (w 0x14c14d85df1922 0x33dc03f82da8217 0x3bc08583570072 0x42436b800902ae) (w 0xe6084829d00a6 0xecc34789d314bd 0x3244349860f0cda 0xa6c2ef81570002)))) (q (q (q (w 0x1244247835f00ba 0x3bc08486d70dd6 0x79a085c0530072 0xc9414184991432) (w 0x9ac0ec813d0026 0xe3c34783a1006e 0xecc48a8089011a 0x55c02c82db0216)) (q (w 0xd7c02e829b0012 0x1b5c3758491091e 0x14c01c80ef0212 0x347a01cc0531a3e) (w 0xb8c26e405980a6 0x1a3c27f80f70b9e 0x17a46468a55015a 0x9ac136820a8217))) (q (q (w 0x252429d81e70b8a 0x1b5c24981090c26 0x1b2408585770bd2 0x319c3a784990ec2) (w 0x19bc01c81ff0536 0x42e02985df009e 0x17b42f58651028d 0x19b41438af90b9e)) (q (w 0x15f436183650c1e 0x14f448184ff0af6 0x766289881d0daa 0xf141dd80e105b5) (w 0x3bc00481570ade 0x157a070c6eb0dae 0x76627f83a703b2 0x1a3c0708577155d))))) (q (q (q (q (w 0x19bc249853d03b2 0x29540568c670e6e 0x42c0ff829b191a 0x14c01c80590bbe) (w 0x38602981e7009e 0x15dc24e83590e49 0x1a3c27f83a70abe 0x124c04584b30cb2)) (q (w 0xa6c64680ad0cde 0x139c04641d983fe 0x4f41f683250796 0x157c0f885770002) (w 0x1a3c27f83a701ee 0x7fc33785df02ae 0x23607786d700ba 0x11fc04685930939))) (q (q (w 0x38424784910736 0x3234056810b03b2 0x13c07786eb0536 0x16401c810900a6) (w 0x9ac00040398506 0x2440ee810c809f 0x182c01c4059806e 0x2d418d81368073)) (q (w 0xf9467182da811b 0x240ab805b063e 0x1b5c0778d1f0072 0x24617a803880b7) (w 0x77a05ac26f0849 0x8dc2b9866f0aee 0x2d422482750d1e 0x1bac0ab84910736)))) (q (q (q (w 0x16c00780370506 0x126417d86d71a3e 0x38607780390646 0x1a3c2b98577027d) (w 0x112414185e904ea 0x3c68f8037016a 0x55c07786d700b6 0x3a60748ad8816b)) (q (w 0x1d4a05ac0b50931 0xdc0ab810f03ba 0x162084c6d71a3e 0x2dc1af838d0206) (w 0xc8c07080b50212 0x16c007809105f6 0x347c077808d0dae 0x16637581570072))) (q (q (w 0xcc4d984b70cdd 0x16401d84490506 0x42405b80b906be 0xc8c24c80e1016a) (w 0x1bac36b809105f6 0x3bc046800f001a 0x16c0ab80391a3e 0x26ec0d880e68067)) (q (w 0x55c1ca80e90cda 0x126201dc6d71a3e 0xf8c48983230ec6 0x112405b803b06be) (w 0x9bc0ee84070b12 0x4347808904a2 0x7a41018209009a 0x23400780370066)))))) (q (q (q (q (q (w 0x3bc68f803902ae 0x3e02d86eb0dae 0xdc48f81dd0a7d 0x2bc04681390026) (w 0x55c00782db01ba 0x3bc68f80390012 0x3e02d86eb0dae 0xd7c00982930161)) (q (w 0x374057872b006e 0x17416d839b00fe 0x1bac02d800f00ae 0x55c68f80ef0dae) (w 0x2602980390012 0x199c0b68aa50fa9 0x1c744b8400f8d1e 0x7c01089448027))) (q (q (w 0x11c02482bc8067 0xe60fe8000806f 0x96a01dcb550001 0x211c00040478606) (w 0x13635c80008093 0x1a844e384c708f9 0x48459540539232 0x1a0416840579686)) (q (w 0x2b2c0828387052e 0x1664ac8c1f18ea 0x1fd43f587390fdd 0x2f44f7405b8fda) (w 0x271c4d28473081a 0x1c5460f8c75019e 0x1761b383db103a 0x15d203fca95169d)))) (q (q (q (w 0x22600a834500e6 0x28fc47588dd00b9 0x23640e86d50e32 0x2464cf882f00ad) (w 0x23aa058c36f0ff1 0x31d205ac8ad147e 0x2ec54f40b7882e 0x2f641f898a8173)) (q (w 0x33e430836910b1 0x323452a823500b1 0x11b426d40dd80d2 0x39e4f9885e81c3) (w 0x3a621383251729 0x1662081cc6d0fc9 0x45c38941058d0a 0x56c42c41098a0a))) (q (q (w 0xfcc251410b8f86 0x1f3c0e6410d8dee 0x2d7c25c82870f7a 0x324423a86bf021a) (w 0x1f3418081a4821b 0x1834085810d10e2 0x1dc64689e900ce 0x4440a080ef0b4a)) (q (w 0x66c138410b8542 0x8645ca85170996 0x2fb2086c58d09b2 0x50a087cbe50732) (w 0x25ec08784b10ee6 0x732087c58d0b1e 0x86c1ff411180ce 0x43c24c86c907c2))))) (q (q (q (q (w 0x2cc252868f0746 0x19bc2ef84370246 0x147c5cd800902c6 0x26ac08583ef0b4a) (w 0x50464689d513d2 0x692059c2a11526 0x182c06e410b8606 0x183405980dd8a3e)) (q (w 0x43e53388b48167 0x251c43f412190da 0x2ce05982a0826f 0x94429d891d14d9) (w 0x4e62f485c10b76 0x24645368a790c25 0x18943b587670d7e 0x17a418181390aee))) (q (q (w 0x4f6196884c8273 0x13e409fc38b0bad 0xcdc17f88170c32 0x268435a874f0666) (w 0x1eb43b886a5137e 0xa1c2d2851f0c16 0x2cc438860d10b2 0x14c2059c1650542)) (q (w 0x56e211826b17b2 0x4a0e6c3390c91 0x2cc431882711ba 0xdbc4584013947e) (w 0x1834303801303b3 0xdbc46740138166 0x4e059801303bb 0x3720efc4191275)))) (q (q (q (w 0x774306801307de 0x1a6a009c1650166 0x4c15040b3822a 0x3761b7887a8027) (w 0x77620484c509ed 0x135a0f0c6510791 0x1cf41af813108ca 0x19da098c4cf0432)) (q (w 0x12c426987c91756 0x163417d83010c72 0x6940a482c883fb 0x1ad44df8967050e) (w 0x32e430681fd066a 0x133c2c686af04a2 0x45434541fd8026 0x16620fcc1f90413))) (q (q (w 0x7be34481ef146e 0x346408581490de1 0x32e40fe814112ce 0x31b445a410b8c1a) (w 0x7f465c810b0417 0x127c63c8b4c8217 0x8ac0e4844b152a 0x213c09b886b0b1a)) (q (w 0x7f6085860d0026 0xd7c53984650955 0x133c2c681c90896 0x11c43341c99472) (w 0x26fc3b881428437 0x50e14383370d6a 0xbf436981cf040d 0x20bc03e85a505fe))))))) (q (q (q (q (q (q (w 0x4540f7420791ca 0xb9c01181cf042a 0x26fc35482c7180a 0x46c10383330d6a) (w 0xa1c2ad851f023e 0x7e2011c8e5105e 0x1a7c4d5858300da 0x33436981cf165a)) (q (w 0x52c17f82fd018e 0x23940a18023034a 0x1f42d2855b105e 0x1dc10d8047050e) (w 0x183408581fd0392 0x11c45a40238026 0x42c0fe81c90046 0x42e06e80238026))) (q (q (w 0x74c38985010679 0x11c4216870f0032 0x5045a28a8f09a6 0x167c05188270ab6) (w 0x147c009818310c6 0x42c011860d147e 0x23e2051c02303b2 0x42c0118a3f008e)) (q (w 0x42c051820b0146 0xbf412e81048047 0x8c15040a385fe 0x42e06880528047) (w 0x8c08dcc8515e5 0x350a009c1650026 0x144c557402386e6 0x28c199411f8a22)))) (q (q (q (w 0x130410f81f68147 0x52e306866c8287 0x42c6438a9910cd 0x1eb4633874f103a) (w 0xa840b2860d0c16 0x6961608a0a8217 0x209a0e4c2830f59 0x20e9c1850486)) (q (w 0x15342fb41d9833a 0x7e6634867683df 0x7f625c8301154d 0x81e1d085690801) (w 0xe0c3778bad0001 0x324432d82870246 0xd2c46386488417 0x2343d6421b8246))) (q (q (w 0x218c0c18110811b 0x2374046860f0dfa 0x319c35a88b1104e 0x236085881d0d42) (w 0x14da088c9f31159 0x31f405141838c1e 0x207c42f82871316 0x319c35a88eb11aa)) (q (w 0x1722051c81d0d42 0x8ae52c86c306c2 0x5f6000826b02f9 0x21b42f483ab0791) (w 0x21cc403887f10ee 0x321c633874f0e02 0x15443cd42378216 0x93654981c3152e))))) (q (q (q (q (w 0x1a9c31381430c49 0x9342f481dd0606 0x1c042d2855b09c2 0x1ad40878c670ec2) (w 0x6c4130410f98ce 0xb1c17e82ff039e 0x239441782870666 0x262c53388ef10ce)) (q (w 0x169411b810f0242 0x20743508c670d6a 0x21c2087c10b190e 0x48643f88010236) (w 0xbfc02184e30399 0x219c199858305fa 0x2443d6860f1316 0x308c472882f12e2))) (q (q (w 0x319c38086b511a6 0x324432d881d0d42 0x319c35a8a670123 0x43c64381210236) (w 0x21dc2f48948821f 0x24208dc87b10fe 0x23e451f88b515d6 0x233a048c11b0926)) (q (w 0xc0c1e888cb1292 0x31d2090c10b0bd2 0x1a9c3b086250b52 0x124c575808d18ce) (w 0x24409085e90606 0x321c087810b0236 0x1dc34a88b4811b 0x19415e879b0742)))) (q (q (q (w 0x13fc0ce80011a4e 0x10f2048c8ef11ea 0x1174328820b0dce 0xbf417f81a7018e) (w 0x25543b885d30b9e 0xccc5968af904a2 0x244433898b050e 0x1afc23a86d51446)) (q (w 0x23d464884ff103a 0x4dc47788e5105e 0x31b40858c87011a 0x23e2046cc87026e) (w 0x319c35a8a6706de 0x2366438137011a 0x2460f6821f0ac1 0xb52087c0450229))) (q (q (w 0x42c43b8b9b13e6 0x86c0d682c68237 0x87417e82e5019a 0x205c4c58333045a) (w 0x1a8463386b50246 0x107c48240cd903a 0x46c09188cb019a 0x1eb2066c08d0216)) (q (w 0xfc40a4842d08fa 0x1c0427a84b10956 0x2344ac8acb18ce 0x23420f40cd819a) (w 0x48606881c88237 0x48e20c825f0d75 0x13e415684070e49 0x2341414143807a)))))) (q (q (q (q (q (w 0xd601a8000833b 0x25dc643812110cd 0x336066808d0236 0x262a090cafb09f1) (w 0x1ad441d832d109a 0x144c31241c998ce 0x26c09541dd8a2a 0x1b345c9412b92aa)) (q (w 0x255435083150136 0x3440f6c81d18d6 0x234066819d0f5a 0x42c43b880710e6) (w 0x1eb2046c11b109e 0x213c046819d1802 0x2360668c6d0236 0x12ea066c46d14e5))) (q (q (w 0x107c336411b84d6 0x2360b2808c833b 0x862105c25d066d 0x89452b8d250446) (w 0x4ae09589768437 0x10b444784a90c65 0x88e2e785d30bce 0x89627c899f0e11)) (q (w 0x3ba00dc3bd0035 0x1dc607422d89a6 0x9361d089b6846f 0x1352084c18b0211) (w 0x10042f08421088e 0x108c083418b877a 0x96e0c681bc849f 0x1c4144827f01e5)))) (q (q (q (w 0x97640e86a1059a 0x9fc12d836b01e5 0xb342fc85410512 0x201c43981b10c0a) (w 0x1a8443c884f10ee 0xb2a12dc81d0daa 0x98623a825f8362 0xd2400580110111)) (q (w 0x1e40ae86608113 0x254135c01d00f3 0x267c43f40958082 0x2ec21f426d90e2) (w 0x9fe3b78c7484e3 0x13d44d182250901 0x22b42998b3a844b 0x10b45fe82bc8503))) (q (q (w 0xa2e40e8a230ba6 0x1e9c3c2817110d9 0x426069810882e3 0x20dcc1b90001) (w 0x7040004205840a 0x7160e280008383 0x20ddc1bb0001 0x8e4106426984d2)) (q (w 0x80e1018000841b 0x2133c2670001 0x29ec0004245848a 0xabe4d48000853b) (w 0x16b2159c4c30001 0x2c5c00042b98472 0xb565c280008593 0x216dcab70001))))) (q (q (q (q (w 0x27b400042dd9706 0xb8e5d9800085bf 0x10c2172cbc90001 0x8e40bf43018472) (w 0x86e11c821a82ff 0x218fc35d0001 0x8e432e41298252 0xcae11c8524864b)) (q (w 0x2e2a19acb810001 0x161c000433d8472 0xd2e3f080008693 0x2015c02b0001) (w 0x20a400042b7856e 0x926124800086a3 0x207ac0f50001 0x99400040818102))) (q (q (w 0x89e11c822684cb 0x2093c239024d 0x2fe4000435598e2 0xd4e1a9800086af) (w 0x2148c2910001 0x70c0004107820e 0xd663e980008387 0x21adc9570001)) (q (w 0x1754000429f853e 0xd96591800086bb 0x208cc1190001 0xcec00040fb81f6) (w 0x30e06180008677 0x2184c2390611 0x78c0004125824a 0xda611c83e883c7)))) (q (q (q (w 0x432127c24f0001 0x56c000410d8472 0x608d800082b7 0x46e00580110325) (w 0xe420b1c00902c5 0x422014c08f0052 0x185a084cca900de 0x25320c9c2910eb6)) (q (w 0x11aa053c17f014e 0x8e05383bd0046 0x28aa053c04504d5 0x58c51f417f811a) (w 0x58c0b3830a8473 0x27244d08c1509e6 0x18643a7875913ca 0xdc40ca41678a7a))) (q (q (w 0xa940da81ad05fe 0xb5459682e705da 0x1ad432389bf0d52 0x1b5c0fe86770f76) (w 0x1f7430a80010fde 0xa1c2c687e90fe2 0x4c402786d68003 0x163c63386b50cee)) (q (w 0x15c41d081e90002 0x1f942498301132a 0x163404687f50fd2 0x2e3419f400182fe) (w 0x1fa407786d701d2 0x19dc04580cd0b1a 0x5fc0008c670d6a 0x2340814001811a))))))))) (q (q (q (q (q (q (q (q (w 0x33459a86d6819b 0x150c1eb81f6819b 0x282c076821f0be2 0xc0c33884dd157a) (w 0x156c06687ef1742 0x1fe43f287fd0fea 0xbc42df40cd811a 0x1174304840709e2)) (q (w 0x18644f7853b126e 0x1d3c565816304a2 0x319c4ac8c6b0ce2 0x27cc3fc80cd0fd6) (w 0x1fd400087fd0606 0x29f2000c08d0fca 0x94416381a70362 0x32444c580a308ea))) (q (q (w 0x13e2066c2870586 0x54c017817914b6 0xcdc12882dd14fa 0x372017c6b50e02) (w 0x27cc43d40cd819a 0x2ec30040e990ee 0x54e14389550207 0x6b600080cd01d2)) (q (w 0x2cb44c581a70155 0x7e20dacc9108ea 0x6b416183a90012 0x5e4013808e835b) (w 0x9445af840714fa 0x268419b84f509f2 0x18643ad87590d7e 0x6b409187850316)))) (q (q (q (w 0x443b853d100a 0x16ca013c0011492 0xd845098403080e 0x96430c893d0eae) (w 0x21ec29e80270362 0xbc1b2402790ee 0x319c1b780c10e3e 0xd844e48824811f)) (q (w 0x242432a870109aa 0x23a090c3bd0242 0x292400082c306ba 0x5e40a6408f8002) (w 0x31f4093871f0612 0x48e04780010586 0x1b3c2fa845d1301 0xbf433e867b0e8e))) (q (q (w 0x15243bb881f05fe 0x5e628889f30a8e 0x1ad40bc80c109d9 0x319c50589371596) (w 0x58c0ab83ef12b2 0x241e0861b1a72 0x6b4000808f0246 0xbc38f4027804e)) (q (w 0xdbc060870f18ce 0xbe00082c306ba 0x34e44be89dd0b39 0xb0c1ae802f02ae) (w 0xb0c37e402f8002 0xd3a047c02f004e 0xbfc2b38a9d08be 0x3062a3877702f2))))) (q (q (q (q (w 0x22c41848a150211 0x1b5406088eb1012 0x2b2c35a873708ea 0x324440e8a0b126e) (w 0xb0c074895918ce 0xbc04781630c36 0x9e2ad81ad004e 0x34e44be89dd1021)) (q (w 0x12c4360402f82ae 0x179c29d8a731326 0x9c047c9371416 0x23e451f88b4804f) (w 0x48c0748c6b0606 0x3060008a49004e 0x11d453e81a71061 0x44c58c9104a2))) (q (q (w 0x1c4c28289bc8213 0x100c3288b2d06c2 0x95423a86d505fa 0x2074635842304a6) (w 0x6c43cd898b1922 0x20bc47288ef1462 0x2b9c136412390fe 0x1e1463384230e02)) (q (w 0x4240918c6d1462 0x48e06080270ab6 0xf2412b85451415 0x21fc4368c670e02) (w 0x5e6403887310ee 0x27641818aa50f35 0x5e40848a3118d6 0x42609180270002)))) (q (q (q (w 0xbc08d80870de5 0x534165402f86ba 0x46e0d88c9108ea 0x19c2091c15711de) (w 0x192c0a6c31504a6 0x17cc16382cb012e 0x251c49b84750a8a 0x21dc0d88c911416)) (q (w 0x25ba0bcc80710e6 0xe241c586d1157a 0x46c40f82c1109a 0x14442f885f304a6) (w 0x251c49b86711596 0x62e18189591416 0x1694013812302f2 0x424017816302ae))) (q (q (w 0x616180010182 0x173a013c1a7174d 0x822017c5150a1e 0x61c10b81fb012e) (w 0xb1c1658043003a 0x1ddc0d88963165a 0x2a943c240c184b2 0x93a084c32702ea)) (q (w 0x32a44364179809e 0x6d406e41ad90ee 0x73c0c2810483ef 0x262c59682ff05fa) (w 0xbc648847518d6 0x416143881d1446 0x57433d82ff05d1 0x17b42d081b70d0e)))))) (q (q (q (q (q (w 0x11d406980cb0a92 0x255450589371356 0x5761438c8d1922 0x1fe40fb81630a3e) (w 0x4c3f887dd0fca 0x6160fb8a490002 0x6de02381f90ff9 0x23c0e7c9470ff9)) (q (w 0xc84045807e83f7 0x2974181819280ff 0x78c027807f0ffa 0x4c3f281b70dae) (w 0x16aa03fc1850002 0x21c4573886d154a 0x249c49584b7080e 0x276422887c48327))) (q (q (w 0x7e443f85e90326 0x428f8105030a 0x1fe03f8a4900fe 0x90408a80410ddd) (w 0xbf45968c8f032a 0x11d406980cb05fe 0x32444aa81630ce2 0x1fc463e8259050e)) (q (w 0x4563fc87e50fba 0x23e20c2c32900fd 0x1fc63e8047190e 0x1dcc4384047830a) (w 0x21b427880950046 0x8841628567141a 0x34c0658319057e 0x288c02982ab0a92)))) (q (q (q (w 0x24dc50587370d26 0x324440e86710f0a 0x251c0ba816d18ce 0x21cc43d832704b2) (w 0x1fc0008013100e 0x4540a9804702c6 0x11c000801300fe 0x196c175898c8047)) (q (w 0x11e18186bf08ea 0x31d204ac1f9026d 0x94c4178619027e 0x147c4c5867714ce) (w 0x1d3c35a85a500fe 0x8c000809518ce 0x256047813680ff 0x45606981af0599))) (q (q (w 0x4c04a815303f5 0x4e03f80230002 0x32440a980470ff9 0x4e04480128047) (w 0x692023c17b1665 0x31ac413825305fa 0x282a03fcc7d1316 0x1fe03f8c750716)) (q (w 0xa82044c27102a9 0x177a000c0010026 0x23405840138212 0x288c27f86bc812b) (w 0x88a084c287103a 0x19bc0848499045a 0x4c27f82871a12 0x2540b1868f0536))))) (q (q (q (q (w 0x426000881d1446 0xefc25381a706f5 0xa1c0008c9108ea 0xb42458134827f) (w 0x4fc1aa823102aa 0x22ba016c0010586 0x250209ac8f1147e 0x2be42f684e10122)) (q (w 0xe941b7898b1162 0x1b54633870109ea 0x174c22e8c8d015a 0xb0c05184ff0b9e) (w 0x4d4143881d1446 0x3a40848001005a 0x23aa016c1091492 0x3dc4074091814a))) (q (q (w 0x2cb2051c187102e 0xaa44c140a58362 0x90c23c80f30ba6 0x26f42a080d30196) (w 0x21e443d825b0362 0x21cc43b8a470c0a 0x1b5464886930586 0xb4000881d1446)) (q (w 0x1774081856c81d3 0x3340b180e9014a 0xb464884750586 0x29628f8104805b) (w 0x42c3ee815d0ff1 0xbc0b1802d0a3e 0x288c0fb8013050e 0x3360fb8a49103a)))) (q (q (q (w 0x332074c18703a5 0x147c03f41058652 0xb608280cd005a 0x4ec23380af08a9) (w 0x29a03fc4d3151e 0x3cc2be85630ace 0x17b406980cb0632 0x1ddc30b80530a92)) (q (w 0x1cdc35a881d0c32 0x32340568c670e9e 0x5d4000887910e6 0x58c2ef814102da) (w 0x3a4016887b0c36 0x29e0668c910d26 0xbfc06581a90b6d 0x1042ee824305fa))) (q (q (w 0x3c0f8861102d2 0x2074511802f0d26 0x324423a8287022a 0x1fe2017c1630002) (w 0x18442ee81450206 0x3a4053802f11e2 0x40668c910d26 0x29e09b802f805a)) (q (w 0x463386b51879 0x1ff2082c0a7005e 0x29042ee81450206 0xbc01681050c22) (w 0x29c05f80cd014e 0x324423a865b005a 0x4c06e402d819a 0xc641098b72805f))))))) (q (q (q (q (q (q (w 0x392053c2fb0c36 0x117c0fa40bf882a 0x13e430c893707aa 0xccc10e82fd09ea) (w 0xdbc41388eb1316 0x1d3c38086b5005e 0x27cc3fa402f98ce 0x336017808d1492)) (q (w 0x23406681510ff1 0xa84017c02f02ae 0x32c03a402d805a 0x10b41b1847a819b) (w 0x9ec13e861d0582 0x2419782531086 0x324432d8a0b02c6 0x1924066895481bb))) (q (q (w 0x32643ed40cd8682 0x6bc16540e58932 0xa4201410381a6 0xb2014cc2d0846) (w 0x4e00981059736 0x58c04584ab04f1 0x13fc2e9842d020a 0x207451187f70fea)) (q (w 0xa1c0468001005a 0xac436b41098026 0x11d416381a7014a 0x424143802d1922) (w 0x6d400940a58026 0x170a052c0a51492 0x29f41728b09083a 0x319c4c5870104a2)))) (q (q (q (w 0x29415083210002 0xa6a084c2c3005a 0xf7433780d70542 0x14ec2e184070a6a) (w 0x13c0bc81ff1416 0x58c3f486d70116 0x4240ab8151001e 0xb404680010586)) (q (w 0x1cec0b440a5814a 0x245a084c7f7050e 0x158c0ff83a1095a 0x18cc5c68577185a) (w 0x14ec2f381090afe 0x1b5c0458619126e 0x1f940f88c8701de 0x319c3a78c8d015a))) (q (q (w 0x23401680a50fee 0x9dc3c241098002 0x291c0ba89bd035a 0x58c016815310ee) (w 0x94c4dd410b8002 0x25c069864b01e6 0x151416382cb0552 0x21dc30c81b1126e)) (q (w 0x319c3a7880710e6 0x98a08acc9108ea 0x19c412880290236 0x1bfa014c00902ae) (w 0x3641c9837519ee 0x1ecc21184030c56 0x297c4c28263112a 0xa417d832f0b16))))) (q (q (q (q (w 0x454648869302ae 0x42440e86d50216 0x321c0078163005a 0x22b206cc0a50002) (w 0x19c40ab811b01ba 0x37600781690312 0x7c03781a90199 0x26ec40f88d5115a)) (q (w 0xcbc17f82fd14be 0x3244349816301ba 0x27d200fc00f03e2 0xa406c832f14be) (w 0x1b540858115003e 0x324440e8acb0d26 0x42401685a512b2 0x4643800f02c6))) (q (q (w 0x2e4029401f814a 0x34ec0ba87850542 0x7c40e81630212 0x54c1504029990e) (w 0x321c084801f0052 0x7ac1298962803f 0xc4412a8b0a8053 0xccc4c582c70596)) (q (w 0x324423a8c670d6a 0x160427880ec80a7 0x17cc2f886d30c12 0x26340ff81d1126e) (w 0x1fc40ad807d0c32 0x1b5c24c829b0fba 0x1ad42d282c301de 0x58c0ab8c670e9e)))) (q (q (q (w 0x7c0168a49001e 0x4c04681050002 0x740208158814b 0x176c142883f0596) (w 0x29045a483070362 0xa6c3ee87f10606 0x324432d84750932 0x7c091404183e2)) (q (w 0x4c05280410316 0x7c01685a5011a 0x4007816302ae 0x84c5a94041820a) (w 0x74430b85f30da6 0x16940ba86190a76 0xf341288c670e9e 0x2343ee87f10ffa))) (q (q (w 0x7c0168c670d6a 0x41452481050002 0x282c0e889ba814b 0xe244b740b98352) (w 0x94c42682c10da2 0x3664508428819b 0x1424328834d1745 0x5a4338827d04a6)) (q (w 0x152c1a685f481bb 0xbf432887210e96 0x185c05c80dd05fe 0x1d3c41788e50c32) (w 0xeba06ec1f118ce 0x1c4c28180370206 0x176c0ee81890ca2 0x2d24183825304aa)))))) (q (q (q (q (q (w 0x8c06e8a410606 0x147c2d2801303e2 0x319c3b0808d0082 0xb4648865b08ea) (w 0x3c0528163003e 0x552000c1050002 0x4015801381ea 0x7643f1401f82fe)) (q (w 0x217a011c08d0002 0x1b5400088630456 0x1ea016c01f103a 0x7e00f802d006a) (w 0x234000841f0fc5 0x107c015402d803e 0x7e00f8001005a 0x1f8a016c0010055))) (q (q (w 0xd604680010c1a 0x18340164037803e 0x7e00f80370083 0x19b401bc03100f5) (w 0x52a052c01f0002 0x7e00f80a50002 0x296000808d0cfd 0x1c0c3dd8d03007d)) (q (w 0x72c3f782fb0962 0x4844998a950286 0x1fa42ad83ef0b1a 0x1df424182d5055a) (w 0xfe0e1803d0562 0x1ff4400865f0fdd 0x7c30787ad007e 0x2343f487e5014a)))) (q (q (q (w 0x76405280130046 0x4e052860d014a 0x19b400fc0310079 0x183400080130047) (w 0x4e00080130cda 0x43368c7d10c5 0x2341fe40318026 0xfc06d807a807f)) (q (w 0xc400f80310026 0xc63df87c2803f 0x40118b9b003d 0x8e1818996803f) (w 0x4a01fc60d003d 0xfc000886318fa 0x219c258802281bb 0x214c427861515e6))) (q (q (w 0x289419940238002 0x13f42f382fb0b9a 0x1f0c10d8a73021a 0x10dc25c88670962) (w 0x8c42c880102de 0x4c1f7860b0f5a 0x214c401855b0a3e 0x326a011c001003e)) (q (w 0x8c21a83690436 0x374000801f0026 0x1272011c01f0c1a 0x273434c84ad1852) (w 0x4e442c8867077e 0x2b420380591436 0x31d43d688630962 0x182c63e8c1f191a))))) (q (q (q (q (w 0x216c427851f07de 0xa840098001003e 0x460e8861003e 0x52c01f80230026) (w 0xaea009c01f0002 0x44200fc0130002 0x28fc00f80130c1a 0x17f4552871e803f)) (q (w 0x7c009809518ea 0x19b4306802e803f 0x213200fc001003e 0x20ec18187170496) (w 0x2e6c00f40238d4e 0x7c0be86d6805f 0xbc000808d0fc6 0x19a40378002807f))) (q (q (w 0x2b2c4f7809901aa 0x58c000895907b6 0x43f1803d0032 0xbc00987eb0fba) (w 0x3f404687f5007e 0xe01a802f1a3e 0x7c0278b37003d 0x4942758154805f)) (q (w 0x4c2c6858f14ae 0xf201ac01f0006 0x1eb201fc17712fa 0x166016860f0112) (w 0x319c00987011411 0xb4249803500b2 0x1e5201ac003005e 0x2e9a02cc8af0aa2)))) (q (q (q (w 0xf400281c1041e 0xc016801f0592 0x4e45e14035806a 0xfc0b88c75080e) (w 0x319c380801f09be 0xb430787ad0026 0xb6001802f006a 0xe8442c8b2f0061)) (q (w 0x218460e856501ee 0x8c433830114b2 0x1c043b0872909c2 0x217c63387150d6a) (w 0x213c401885b10aa 0x4c249801f0002 0xbe06d803c803f 0x7e001802d003e))) (q (q (w 0xb600f80410005 0x13840118c8710cd 0x1d8435a89591342 0xb4009885518ce) (w 0x4427880310b6 0x2daa00fc01f0c1a 0x29240014023954a 0x8c42a401f803e)) (q (w 0x29400180010026 0x107c000884f0b46 0x7c000819d003e 0x214c00582728007) (w 0xb84000c0030002 0x319c35a86368007 0xd5c5c880ef0002 0x4e00082050926)))))))) (q (q (q (q (q (q (w 0x8145c880ef0c6d 0x7e0008c670d6a 0xd5a011c34b0001 0x4c011801f08d2) (w 0x13400040138002 0xb62a78b72803f 0x266426985cb06d9 0x2b6a018c0010646)) (q (w 0xc4c15e83d3061e 0x24457c85e50666 0x209c47587d711e2 0x250c63386b510c6) (w 0x166c31e40358e2a 0x134c54789b50dda 0xfe00083231332 0x7a4018836f0069))) (q (q (w 0x1db457840318c36 0x2cbc4cc84d3151e 0xc201ac0010646 0xc600080390026) (w 0xc4077803f0069 0x1ad402440318026 0x2e4401ac0ef18ce 0x1b0a018c0010062)) (q (w 0x250c27f82bd12a2 0x18ba01fc1e90e2a 0x319c3a788f5079e 0x2dc1fc84388083) (w 0x2354477820b0666 0x1d8435a803f103e 0xfe020851918ce 0xfc024c0090751)))) (q (q (q (w 0x1f1c1fb82bc807f 0x1c54394894309fe 0x23bc02a88ac809b 0xfcc15e404d809a) (w 0x22c447c80910c5a 0xb14145404d809a 0x23bc27f85ff0256 0x125c43387fd116a)) (q (w 0x15600187151286 0x9d446a820b07f1 0x2dc02a818d0872 0x15663387610d6a) (w 0x15404884e91305 0x1345b3842d0202 0x156020881d1446 0x7fc14d82b503cd))) (q (q (w 0xfc020805502c6 0x1c544a181e90406 0x2400984530002 0xc600080310752) (w 0xfe0ff82b50535 0x24c475824d0aad 0x6343fe40558002 0x236149800080df)) (q (w 0x2048c2950001 0xc6c0004093863a 0x2961028000812b 0x205bc44d0001) (w 0xbdc00040d585ea 0x3b6179800081bb 0x207ac3230001 0xc14740fd85f2))))) (q (q (q (q (w 0x40e001828c8203 0x201cc0390001 0xa6400041058406 0x42e17780008213) (w 0x2086c2b30001 0xc0ed41118572 0x46e16d8000822b 0x201dc03b0001)) (q (w 0x142c00041219722 0x4965ab80008247 0x2095c0031891 0xc18c4137980e) (w 0x4a609480008273 0x2031c00300c5 0xcac000413b864a 0x5062938000827f))) (q (q (w 0x20a1c2b70001 0x103c00041458d6e 0x54e4cc80008297 0x20adc003072d) (w 0x20f4000415d8492 0x5be2a9800082d3 0x20b8c0030c95 0x20400041758402)) (q (w 0x5ee52880008103 0x20bfc00307b1 0x331c000418586ae 0x1860308000830f) (w 0x20c5c8810001 0xd64000419386a6 0x2860508000832b 0x20cec35b0001)))) (q (q (q (w 0x46400041a5853e 0x3ee07d80008233 0x20c0c1810001 0x30c00041ad860a) (w 0x616780008187 0x2e4a0d7c00303d9 0xc05341b58006 0xe0018052814f)) (q (w 0x322a029c29d0691 0x174a0dbc215042e 0x31c04b809914b2 0x4560db81148387) (w 0xee0c5803b00a5 0x2a3c58f84770c79 0x3d40a984d3136a 0x72e068843e836f))) (q (q (w 0x39e141806901ce 0xa0c3eb815b00d1 0x32440db80e710c6 0x39e00980310162) (w 0x344433859110c1 0x56e38a8729087e 0x23e439f80d1035d 0x218c41388dd11d6)) (q (w 0x56a0d7cc9112be 0x1a405881af040e 0x7a401880130506 0x72c05840e781ce) (w 0x30420d7c0690576 0xa0c0d741b784ce 0xc601d803101ce 0x1fac3fa876f02cd)))))) (q (q (q (q (q (w 0xc2073c7f90fba 0x183c03040318422 0x60a0b3c07b00c3 0x107c03d8007020a) (w 0x4e018801302ce 0x2e9a030c0610079 0xc4009807b0382 0xc60558c8a8027)) (q (w 0x2aea055cc8101d9 0x110c20184ab080e 0xec41af83a906fa 0x12b20b3c2ad0936) (w 0x146c1e382690992 0x4140528093099e 0x219c2f485cc8307 0xfec08341af94b2))) (q (q (w 0x9941d48085091a 0x23409284ab16ce 0x4c0ca8b1b0152 0x294055810b020a) (w 0x41e0098167010b 0xa8c0cd867508c1 0x59e6338701000e 0x59c2f48ca711dd)) (q (w 0x20740d98a230ba6 0x2140838b67085a 0x4140528013033a 0x3042042c0ab04f6) (w 0x2dc048812904ca 0x414055810b010a 0x62c02940858026 0x32142304053833a)))) (q (q (q (w 0x21402980128123 0x29404386d680a7 0xd9c1fa40858026 0x3440bc81ff16ce) (w 0x1b5c14d831f0102 0x19b40428d1f01de 0x14e009805302c6 0x5040ae84930185)) (q (w 0x14a042c0a50046 0x49429b40b780c2 0x133c0828183078e 0x41e0a282468187) (w 0x214164860f0186 0x6640dc82d68187 0x14dc08488fd178e 0x21401c81050c1e))) (q (q (w 0x3b2083c1070186 0x1ab413481230c7e 0x41e20f810704a2 0x30c21683df0931) (w 0xc7c02784ff16ce 0x347c07786d70536 0x2dc20f8107001e 0x4e0298013010a)) (q (w 0x42c029c08d06d9 0x65400f80390156 0x2de6378a7c810b 0x2dc042800917a1) (w 0x216009801f021a 0x2de01c80530329 0xdf4061c2d300d1 0x322c17d80ed016e))))) (q (w 0xd8412889591596 0x4c00f80851546 0x11fc0504085821a 0x2140ab80ef01ea) (w 0x4c00f810d176a 0x10b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12147990675),(1,2535583481010590713603295122047008),(4,1761313),(7,15704342561),(9,1035948323838869550),(11,107212048482320),(13,8670956116767175606294),(15,1925166),(17,15772041262),(19,11408883751),(20,11142315362309238022189),(21,100066228879406),(22,5132043911671826842771677682745459),(23,15436538015),(24,91263492014112),(25,63229100089351),(26,93469092839470),(27,1080990368299147297),(28,11611234350),(29,1392686),(30,15436537990),(31,7261672152790878685956351009153057),(32,9298240005718479364202),(35,64684246689392452439253131),(36,126456051949601),(37,7895918115857803698206),(38,41875550224955185618134010721649033245),(39,132503030603822),(41,626470204061502298493289652339),(42,594280740172248110963601793066),(43,34760307072610727811612703),(44,1053955572166901792),(45,69521278372140895469199390),(46,284757342565233211270530072607),(47,1080984317696565360),(48,15436734647),(49,264946977058585739778976874513),(52,14362787926),(55,623969536612966538943433883678),(57,94018043199622),(58,1751943688910815250),(60,23575307996200166655868934),(61,131956831871110),(63,626463856463079548295373332595),(64,711648458804830238),(65,508963937866604576),(66,42041703714517828022081078885398503470),(67,132502560841774),(68,120407194263584),(69,1139543211708235809),(70,12148170899),(71,16980517099),(72,1139509123559522336),(73,16980091061),(74,12685058205),(80,8117414169228445196403),(81,109415830383344830013825059),(82,15771983918),(83,42041784868923200195219892078146502684),(85,1458208),(86,3416427),(88,131951998795806),(89,1382623778508455942),(90,1080990368231374880),(91,42041703724417419106075933854766358574),(92,30239724224553),(94,14315123789751805820960),(95,309519165960696306416409182242),(96,6491138687271034112440052677533743),(97,103371201321337318221439046),(102,31240868792888314689201334272044289525390376296482),(103,4746623644122356301449358861582367),(106,1540266),(107,3948067152569081397327),(108,2535578530763325079249585648762914),(109,12282224775),(110,12617924778),(112,76473598080703836034973810),(114,1134991227058659356),(115,72544035606980049184178206),(116,166042362306595),(117,11437445244293988343833),(118,1540274),(119,10604478497),(120,1630431714076123171),(121,264949393471234821048244518918),(122,16980091037),(123,109412029908202684592807978),(125,8523215511754665517102),(126,1458346),(127,120410953302175),(128,1378164161628233746),(129,1378131176279400466),(130,11476754478),(133,12685041835),(134,100064887201838),(135,1823999083052941318),(136,1139539360531693615),(138,1697294127158649765894),(139,1841990940500246534),(140,14429708334),(141,8670987648019867975726),(142,409868250168680467),(143,202317723639887),(144,16979935389),(145,100617327837352),(146,120410080772243),(147,131951059394592),(148,103365368234030),(149,91284894117780385517895718),(151,76473450457213299792085186),(152,76473450479735145279914099),(153,6174507040),(154,1080992567254663200),(155,16980025522),(156,307039355139001662269479469084),(157,128654806958127),(158,30225064172451617707384850),(159,8633950000699075870767),(161,131953677172782),(163,1837523629186318408),(165,129204831215731),(166,8388993069),(167,1769969634775760968),(169,16980000925),(172,1751918947952836614),(173,41875428493344851988494166599586283551),(175,50033617788953),(176,14942272545964605792262),(177,704545),(180,12617769107),(181,106394770266964405961097232),(183,100066967830643),(184,282280554021248159845097685010),(185,247615513834305575259969101846),(186,132506923581613),(188,1085481321864765486),(189,139104597278877),(190,132503433257006),(191,16322417255883433553510406),(192,8523359626942741372974),(194,1135039063265132590),(195,139104395952301),(198,4612203994514123972650),(199,873792345753075846),(200,873796743799586950),(201,15772180526),(202,873792345753042990),(203,76171182131329593450250374),(206,16174653486),(208,5839142934),(209,963857187179053078),(210,873801690796408878),(213,255045873156951779398740230154),(214,1396163717334753311),(215,916151800031929279537000103990),(217,63779392602162),(218,282280554353289553171869614098),(219,92918464438318),(221,92919940833326),(222,20605366676720917908702815054700265506),(223,113809588019232),(225,916146359717950851494646571027),(226,127004801294382),(227,770195809891303502),(228,37782621423459779951714322),(229,986336150841196575),(230,2028377149487147582856308617043978),(231,138549069242398),(234,8855473070161667678241),(235,15503638614),(239,226506978885649),(240,7139717695721269644438905274253344),(242,13577735994431354273839),(243,131951999451169),(247,579425459663894030720105799722),(252,139104396075040),(253,1085496713416695838),(255,113260301500449),(261,175929444081696),(262,1053936882281431087),(264,131956831666209),(268,1139543212648005808),(274,12987642866953648455712),(275,76473450479735695974989871),(279,9335137998562622144688),(280,1053962173465280683),(281,1135037413930401981),(282,1666451723256750181),(283,8486430115488344629279),(284,7584006223),(289,1360149213027319846),(290,97318256042030),(302,19109822904840388723010964683852341270),(303,1396172513025056790),(304,1950115267191627798),(307,97318121644078),(308,132503030800430),(313,1499270),(314,563013182924087356),(319,1080977170870042654),(320,916151799884247203722090364978),(321,1761394),(331,846849518568709254457546358856),(333,126454441230369),(336,1892466),(337,819754100241612915),(342,132505044328583),(343,1085495618804785198),(344,132502292406318),(346,108203104115611853010952271),(350,58830449360938),(360,1747451637243011144),(361,103371201177208933120139334),(364,720663358466613327),(367,127005875322926),(369,15637749806),(388,8855473083357954695190),(390,1837537374155546696),(400,139104395567159),(406,1823983689890258962),(408,12684992558),(410,127005405274158),(412,14351814606019314769930),(413,238055407861792),(414,70730646913613844368941103),(424,132506654679086),(438,76473413581726354863652979),(443,1135026960583024662),(450,9298140897934140399703),(462,15705333875),(463,72542264476315556231110688),(468,126458199982195),(474,311),(475,925769),(479,14698537099),(501,963870386419859479),(510,1080950775141892126),(527,1499250),(540,14020088509202183315548),(543,120402361974806),(561,463901001410535466),(567,11437499269896189689875),(570,3547447),(573,188022327492678),(579,1396179110094872614),(585,15436898419),(586,47832447205401),(588,138549069316129),(589,120410416431298),(592,98968060395688),(593,1558296054712582170),(602,139102919499890),(606,517972787999858726),(607,4612167953620597448730),(620,1139543209493766259),(623,106394770212927811797835808),(624,193519348686880),(626,12987070839973460172832),(634,23623073824),(636,23622975520),(637,1139540460714754163),(643,120960977100914),(644,277330306866150144393750110242),(646,12214747222),(652,138554572169328),(653,98967590625448),(656,76473229046746468576673906),(657,916151800253308249208303517746),(662,63228026216470),(665,1135020363647705166),(667,70730241085243671257890931),(680,5301862417),(682,70730646661362233630933022),(683,986405979695497331),(692,1712160),(694,8486322015906839584791),(703,1139531664151781490),(706,132506990485703),(709,1139527816330846322),(711,9335137998015014060238),(731,247603725516224686323537100806),(739,47832447205407),(747,930965670292449966571552866338),(754,517973337956999210),(767,13208386732862775025702),(769,1053969871657287846),(778,9335137998014544208066),(792,1085484072321990850),(797,981897978934591520),(815,129207314800834),(821,72845492303149400416706591),(822,12214255649),(823,119857371365409),(824,491568),(828,10671562897),(838,69520835506141546326384679),(839,128653464518689),(840,3481903),(841,3547439),(843,3186995),(846,131951059410991),(848,3449143),(853,13577366650333239574575),(861,508963937866612768),(863,3547457),(866,131951059927088),(875,10604380193),(878,8855491084563197567006),(881,391843407305375775),(884,132506990739537),(891,6174670880),(892,3514715),(893,1080977165501456416),(894,8855473096556791848992),(898,8855256872088571740191),(899,206715971493961),(903,1080944184179867760),(904,7140032164530808098789581640097824),(906,424),(915,14697603155),(916,3481963),(922,8043483057952845250653),(927,10551929453568162258970),(928,10133889074),(930,14429708435),(943,47833453879327),(948,121510666248348),(951,1080977170870444062),(955,175929444237359),(957,702640715096104976),(960,14429708423),(965,9298244509318174343337),(1007,481935743771099215),(1024,8389353504),(1028,8855473083357954695207),(1038,420),(1046,927841589400092719),(1053,175930249486368),(1055,14315123789751940145186),(1062,14905419600110645796898),(1096,8892258482369363951663),(1126,7261682063566961941832633420562511),(1155,13893189713),(1165,62129319567392),(1175,1693422187086487655),(1177,76473450479741192996667580),(1178,57178295943190),(1179,116),(1180,819754099772031030),(1182,57181517430822),(1183,1080990364070625361),(1185,3481959),(1186,517972787932479526),(1187,1024115),(1193,118211393175687),(1194,3691397142),(1196,428),(1199,3547423),(1201,11142297321521979711530),(1204,175929444130848),(1211,17594266632214),(1217,63779392733266),(1221,393248),(1232,3514721),(1238,981864992377716826),(1239,1134987379708313724),(1241,68727195009084),(1244,118211393175703),(1246,13208332681418425950255),(1251,3449175),(1254,819735405792378934),(1263,819734300642893855),(1267,10671562899),(1273,925799),(1278,927821796849270862),(1281,8633787858466026315806),(1285,104),(1287,7342541796896791240926692544692264),(1293,127007553347719),(1294,175925014822929),(1295,596758434119240261596547211430),(1297,3449203),(1304,3154378769),(1305,8486484158686758821927),(1311,7583948832),(1316,1302561),(1318,175930249314333),(1319,29922832695026112912244742),(1321,25233875029),(1323,1139543212648317098),(1324,8634112154473641828406),(1326,1134993975368638494),(1333,1666400589322010674),(1337,1139544862318485724),(1339,21476384800),(1342,11812519982),(1345,14430036127),(1347,120410953302163),(1352,108203104115611853010690095),(1360,3375220),(1361,1053962173465280650),(1362,10671595665),(1370,113262785183791),(1374,8389353552),(1377,1585317101915709472),(1381,3514711),(1384,1612416773058781222),(1386,753744),(1397,9298240006267967594703),(1402,87421443252359),(1404,1612345298024587305),(1407,128108608487631),(1411,132505044304017),(1421,873796744135131270),(1440,113260302041135),(1449,9298244509318241452204),(1454,138553096110173),(1457,6107168797),(1462,873796744672002182),(1478,8892141388778314014750),(1482,1139544862318485692),(1488,1135026963468754974),(1491,11409866798),(1492,131957033410728),(1496,127004197142558),(1507,76171219020333934464827560),(1514,1135033558256984169),(1515,100615917846558),(1535,114363102224523),(1542,927840490828922958),(1543,8486430115490425069607),(1551,753696),(1558,1085495067438088337),(1559,1396163716931960863),(1562,10671562887),(1567,720662261974933565),(1587,413),(1589,491552),(1594,655392),(1598,7583686688),(1600,1548320),(1603,2072608),(1605,4026925088),(1606,416),(1607,1396146124410445865),(1608,432),(1612,10671595673),(1613,1135026965079048224),(1636,1080977170870698031),(1638,1135026962529230864),(1643,25233883237),(1647,391843407372533791),(1658,1085481323140030609),(1670,9298244509318241558704),(1674,108203104088588605979025455),(1679,10604445729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x21406a80f50069 0x320405b80ec806b 0xd408684930236 0x1c01640858026) (w 0x32040768039010a 0xd408684930236 0x3dc33740858026 0x21400781ff0536)) (q (w 0x46c38a872903d2 0x4c0868493006a 0x3d40778c80806b 0xd601a80d5010b) (w 0x2de2ff82c710bd 0x41e66684390f35 0xdf4250808d0329 0x41c53e8aa304ce))) (q (q (w 0x148c0ef80b7034e 0xccc17d80ed04f6 0x11d435f80410752 0x250c63387611922) (w 0x4c40e8a230e2a 0xd40c281050072 0x63443341078926 0xd84551410990be)) (q (w 0x2b2c083816305a6 0x614082801312b2 0xa02083c493006a 0x20745118523147e) (w 0x15f41058138821b 0x43415381890af2 0x1afc02683330a32 0x1040f785131922)))) (q (q (q (w 0x6140f481070422 0x1360098493006a 0x37413d8027016d 0x1afc199851905f6) (w 0x1c544a18c9108ea 0x9e24981850082 0x79c24c892f0535 0x9e633874f004e)) (q (w 0x9a05bc2fb01a9 0x3242013c035009a 0x69409481bb0676 0x9e10880271902) (w 0x8c201ac11f1151 0x3dc42a404d86c2 0x202083c85f10b2 0x7fc36b83670ebe))) (q (q (w 0x20633681630536 0x4363e18b6310b1 0x9445a982e3178d 0x321c013819d1316) (w 0x9ec076401f803e 0x5e436b801e823f 0x20400f4027804e 0x1401e401f804e)) (q (w 0x4c24980610236 0x9e00f841f003e 0x2332040c061003d 0x1c544a188a70c1e) (w 0x15c452411b8286 0x1b408e811480af 0x183c02b83a701ee 0xd438a87290146))))) (q (q (q (q (w 0x6463387370286 0xd608d80b500f6 0x1fd43f582b517ad 0x1c544a18135006a) (w 0xfc00740358286 0x250c0a1803502c6 0x15443c740358e2a 0x203c02b403f914e)) (q (w 0xb4421987de80af 0x47408b8159028e 0x3c4561806d09c2 0x16401f8057074e) (w 0x1ca46338701046a 0x16c40e8a230e2a 0xf40be80190c1e 0x4c01a817d0dae))) (q (q (w 0x107c0408027003e 0x2240344013803e 0x1d0413d80aa8033 0x4c015801302aa) (w 0x4a00fc0131492 0xdb2009c01f005e 0x1bc3fb401f8216 0x42443140278fea)) (q (w 0x9c3fc402b90c2 0xbe0838860804f 0xd63fe8a4d0f75 0x15401381ad04e9) (w 0x146a01ec1630012 0xfe01c8195036e 0x155202bc2fb023d 0x2b2c061405994ba)))) (q (q (q (w 0xfa026c04d12b2 0xc407786d7012a 0x65407682fb038a 0x30fc21c40318026) (w 0x54c07281e704ea 0x347c07780af025a 0x2ac0ab8023001e 0xa8463387610062)) (q (w 0x180a011c0fd0026 0xdfc50d819b1752 0x4c0ca82a3038a 0x29400f4031814a) (w 0xe40118031011a 0x17c1d0815a803f 0x7a4026803f824a 0x29430580690162))) (q (q (w 0x8c0858031003e 0xe4016401f8026 0xe402980a50216 0x14da016c0a50216) (w 0x1a40588225007e 0xb44ac89a10c16 0x4140f48013003e 0x7e05280230216)) (q (w 0x10e2016c02d0045 0x12640f380a10962 0x1d840ab800f01de 0x29400f802d18ce) (w 0x4c15080230216 0xabc201400f8076 0x7e0e2837f0a72 0x294686852f14f9)))))) (q (q (q (q (q (w 0x287c2dc8afe8047 0x91424d83b10466 0xe7401180a50026 0x8e009800f014a) (w 0x146c0008b5d0265 0x8c17d803906a2 0x4dc00f819501da 0xe7400983510a36)) (q (w 0x23401c800f014a 0xd4428d801f032a 0xe7401c800f0026 0x9a43c5401f814a) (w 0x4c30585368047 0x2152016c0a5020a 0x12fa018c867019e 0x215442c87c30226))) (q (q (w 0xfe3f1886110ce 0x3c00983510121 0xc2026c0ab0072 0x18c3be40318b8e) (w 0x1fdc3f78ba10fd6 0x9ec09680310fba 0x182c03481c50562 0x146c046802d032a)) (q (w 0xe4009800f0046 0x29400f804d0156 0x1afc06880348063 0xc401f8c9112aa) (w 0x234016860b00d2 0x9ec02680230a36 0x3c009801f0156 0x146a00fc0a50072)))) (q (q (q (w 0xcd41a881950002 0x7c07786d7009e 0xec00780130072 0x4c30680130542) (w 0xe407d82a08003 0x352007c0010026 0x3c08c81810662 0x4c15080130002)) (q (w 0x60401c82de801f 0x4c00780010232 0x3452000c0130542 0x219c47788f517aa) (w 0x4e37e8000801f 0x15dc2b581e50df9 0x4633873709f6 0x41fe8705010a))) (q (q (w 0x9644b1829a803f 0x438a869103d2 0x30ba011c01f0cda 0x8c016c7f91012) (w 0x1a8400f81630cda 0xdb200fc001103a 0x7c04284fb0452 0x90c4b1868c803f)) (q (w 0x1a443368cc904b2 0x124c57587150026 0x31f438240138002 0x14b2018c3fd0047) (w 0x90c4b18a330ada 0x58c38a869104b2 0xb401cc0010cda 0x1a8401881630cda))))) (q (q (q (q (w 0x7a40008013103a 0xc601180268027 0xac02a803d001d 0x1a8438a89430082) (w 0x40188009103a 0x3c01c8308801f 0x9c018816301a2 0x7a400080130056)) (q (w 0x2dc635400f803e 0x3043fa400f801e 0x1ad434886a102ca 0x46338715103a) (w 0x2a443fa40138cda 0x1a84016801302ca 0x19b438a881d1286 0x4007801382c6))) (q (q (w 0x7e13d80dc801f 0x3bc68f80f500fd 0x13ea013c00902ae 0xae007858d1902) (w 0x4016c23f1315 0xb1c144832c8063 0xe641188d9109a 0xe840de8405101d)) (q (w 0x12f415e83610a22 0x1dc01c84ff128a 0x121c38a869112c6 0x262a01cc81d0d42) (w 0x4f201cc039047a 0x2354163898b0512 0xc42438039103e 0x440e86a10c36)))) (q (q (q (w 0x15dc53b84fa8063 0xee63386b50bca 0xd8403b8b0710a9 0x1e0c01d82410a52) (w 0x217c52c886100ca 0x438a89430062 0x7e0f4801e8063 0x6c401d82c705f6)) (q (w 0x1fd43f187f718d6 0xac40e86a10062 0xb1a015c001001e 0x1a840d8833300ae) (w 0x463386b5103a 0x20fc19c82ca8063 0x22a440784871316 0x1ac03b881d0d42))) (q (q (w 0xc44a388ee8077 0xe8408e40318056 0x197c21188590802 0x1943c1882d0392) (w 0x200c42d87e310ce 0xac00780010062 0x7ac0e6825c801f 0x251457c81bd03e6)) (q (w 0x20bc47288f509fe 0x6c424387151286 0x722018c81d0d42 0x319c3a781c319ae) (w 0x6242f4881d1446 0x1a8401882cb058e 0x2a82018c1b1103a 0x319c01888ef0bd2))))))) (q (q (q (q (q (q (w 0x1142db40318002 0x179415e80330b02 0xcc01080f28067 0x26f42e784870512) (w 0x1ff450181b115f2 0x1fc43fa8a5d0fee 0x1c544a180310fba 0x440e8a230d42)) (q (w 0xa9c18689b28043 0x1c4035817f022e 0x17a42e78707013e 0x1f8c0d7886714b2) (w 0x84401885b10be 0x319c40e874f1446 0x3e0158001001e 0x100c203842302d5))) (q (q (w 0x124007402b8cbe 0x3cc4a381bc801f 0x121c57c82cb0196 0x1c544a187f10fba) (w 0x25141b5881d0d42 0x8c00040318362 0x8c4b487f88047 0xce0008c670d6a)) (q (w 0x1ac196833908dd 0x20fc40e86a1047e 0xa94000898b109a 0x1fd446a881f001e) (w 0x30b4568802a807b 0x106063846e807f 0x14a41b0802b0075 0x9541298041149e)))) (q (q (q (w 0x1c403580651316 0x6c4019800f054a 0x1c544a189591342 0x401e881d0d42) (w 0xb1c04a811e8057 0x6c4007802b006a 0x20743508c670d6a 0x118a015c001007a)) (q (w 0x295c10c81e904a2 0x401e802b0126 0xae019800f0926 0x5840d5868b0255) (w 0x12dc1d084a3023a 0x197c21188590802 0x1c4035882d062a 0xa940328c8b0f06))) (q (q (w 0x1f8c42d88030ab6 0x1c5434889590df2 0xfa01ac8670002 0x1943c1882d047e) (w 0xcc007803504a2 0x250c4ac89a10fc6 0x4015885f0e2a 0x20b42c28630806b)) (q (w 0x16345ca85fb1266 0x401580350126 0x84015c033001e 0x37413d82c68043) (w 0x2074350846303d2 0x3ca01ac0930362 0xb2c0de8289004a 0x1fc43fb8945058e))))) (q (q (q (q (w 0xd412a80390fba 0xf40d880210c36 0x2074350800f054a 0x2512007c0010056) (w 0xe841b085650482 0x277c21184010806 0x217c38a8729105a 0x3c4308a590fc6)) (q (w 0x3e00080330056 0x6c440e86a1185d 0x860b180010536 0x960fd800f0cda) (w 0x1fd43fb8a030061 0x58c00080250042 0x3a010c00f0cda 0x3e00080210026))) (q (q (w 0x75a009c1bd1289 0x86648895f0e7e 0x324423a802d0595 0x3c01081490002) (w 0xa2408785628043 0xb1c2bb801d109a 0x8f411782cb090e 0x262c17d8251047e)) (q (w 0x11d43f887dd18d6 0x1fdc64680ad1922 0x200ec0010042 0x741fe402587fa) (w 0x11ea00ec0010042 0xd8427a82d30e4e 0x1f8c4ef84230806 0x25645658c670e02)))) (q (q (q (w 0x3c416860b00d2 0x2015c001003a 0x74015886318fa 0x8c01281f9003b) (w 0x200ec01d03f2 0x840e74023905a 0x251c4334021803a 0x200ec01d0042)) (q (w 0x183400e402180ee 0xae307801c804b 0x22c4460805d11d5 0x1a4c0748c7d11ba) (w 0x9401580011922 0x26c535402b84fe 0x288c4bb81c9013a 0x2640d9402d903a))) (q (q (w 0xb601681c9012e 0x3034018c123026d 0x22d42c781311122 0xac00e81750042) (w 0xd600080250926 0x262c11e823f0025 0x22a440788af0027 0x401a8021115a)) (q (w 0x14cc0164021804a 0x186c03b88a9101e 0x2e32010c0010042 0x4c45a0826f0062) (w 0x4010801d0b1e 0xac012849302ea 0x94c12a81e08057 0x20ec4c587f10fba)))))) (q (q (q (q (q (w 0x268435f802b0ffa 0x43f589591922 0x1f74009402b8042 0x401587f70fe2) (w 0x4e01080250fea 0x27c08186970179 0x17a441d80591306 0x280c35f80130c36)) (q (w 0x943fa802b1922 0x401087dd0fe2 0x722009c01d0586 0x9403040218192) (w 0x9c009c01d0026 0x960b28012803b 0x9e012801d039d 0x2b54065807505a1))) (q (q (w 0x1fbc21b81a3076e 0x58c004866d004e 0x1fe43f887dd0026 0x943b787eb0002) (w 0x10540a740098c1a 0xa5c11086cf0b62 0xaac00e866f0272 0x294c2a485470ffa)) (q (w 0x18643bb89470c2e 0x9640b687f10fba 0x324435f89591596 0x4633874f0e6e) (w 0x94009816307de 0x943fc851f0012 0x4c3b781d48013 0x760048001004a)))) (q (q (q (w 0x7401b8009001d 0x5ea004c0130012 0x1ff42f3800f8116 0x319c3a789470c2e) (w 0x94009800901de 0x4e0c7816e8013 0x54200ec2fb02d1 0x832012c155008e)) (q (w 0x4ec0b782a3033e 0x45b6813a804f 0x27f4272870e8057 0x372016c9ad135e) (w 0x1bea018c1c70322 0x94c2eb4035947e 0x147c01a84e11316 0x25644d086fd0df6))) (q (q (w 0x1a4c0748c670e9e 0x4a01ac0011922 0xde00483bf0e8a 0x2ec3058c7d0611) (w 0xe6004800102aa 0x49a00ec01d18d5 0x5a4018403b804a 0xe463582fb0076)) (q (w 0xd41f780090002 0x31ac02b839e8063 0x5543c080df00d2 0xc600480010062) (w 0xc400480db04e6 0x55c0a880088063 0x3fc2ab40318062 0x240b7801300a2))))) (q (q (q (q (w 0x232c0b987b2806b 0xb2a01cc8d5103e 0x97c01c403b981e 0x324423a802f0076) (w 0x4a017cc8d015a 0x38c01740398296 0x5bc0f481550176 0xd401c80090002)) (q (w 0x5dc31d402f8c16 0x940aa815101f2 0xbc01a80090026 0xbec05480ec8027) (w 0x1afc25883330956 0x960098c91183e 0x1a4012808f0709 0x4c4f380310e8a))) (q (q (w 0x4c006802b0012 0x1e0400440138012 0x6600980090032 0x163429586e918e9) (w 0x1a2012c0310b1e 0x1c440a8402b870a 0xae034802b15ea 0xac2c780250925)) (q (w 0x644ac89a10f02 0x9c00980310012 0x4c00380050002 0x2406d82730027) (w 0x7401c40138026 0x6fc0aa40198012 0x6600980090032 0x26e200eca83160d)))) (q (q (q (w 0x354106815500a2 0x9619982fb09b2 0x307a00ec01d0011 0x7401b8a31199a) (w 0x2464886bf004a 0x4c00c80310002 0x458d8110803b 0x5bc2b48bfe804b)) (q (w 0x640098025001a 0x4ea006c00902aa 0xddc00083bf1636 0x1a400680130032) (w 0x240aa801d0176 0x140038026801b 0x160008019001a 0x2400280db04e6))) (q (q (w 0x2a1a002c0091492 0x1dec3cd4007877a 0x107a004ca3118d6 0x14141400d800a) (w 0x6600282a08027 0xa00ec2611921 0x6c4012c98b04a6 0x6c400140278ffa)) (q (w 0x1e7c3dc87b3062a 0x19c2001cc6b0f5e 0x12c3f7402b81b2 0x1b8c000402f8fc6) (w 0xfac21f80688063 0xd60098005083e 0xc43d2815f10b1 0x4c0348035005e)))))))) (q (q (q (q (q (q (w 0xbe68f8005083e 0x43f887dd0049 0x6c4012c7e3000a 0x3aa018c7f50ffa) (w 0x27c0da4035876a 0x125446a881f0342 0x140008035018a 0x95400980690006)) (q (w 0x107c635898b04a6 0x640008c87000a 0xc5c55287c28007 0x219c5188c6b0f06) (w 0x107c0008c870006 0xbc524802f000a 0x1dc13088ac8007 0x65a017c0011922))) (q (q (w 0xefc1de800712a6 0x7600e8000800f 0x201ac23719bd 0x96401a40379992) (w 0xdc07380690002 0x6424b80050026 0x1a01ac001105a 0x6a003c0050a42)) (q (w 0x1c00dc06901a2 0x1fd448d87f8800f 0x14f44838082806f 0xdc003886310be) (w 0x640008035077a 0x1a4068802e800f 0x9a017c0190026 0x1f743f887f503f2)))) (q (q (q (w 0x1c0008005005e 0x9e000882d0032 0x401880130035 0x1c01386150032) (w 0x1f8c33584008037 0x1c01383bd0036 0x1e002841f0002 0xca00dc6e300d1)) (q (w 0x9e0fc8005083e 0x74465880111dd 0x1a464d801d81a2 0x9c00380190026) (w 0x1f8c5d88030800f 0x140008027000e 0x22c31c4007801a 0x59400340278b1a))) (q (q (w 0x258c0218078805f 0x34c06583670d26 0x186449a893d0eb6 0x1fd412c81b10a7a) (w 0x79c01787dd1762 0x3bc00080f5004e 0x19b436b807d000a 0x5c2013c00702c6)) (q (w 0xb1c1658097029a 0x24dc35085450be6 0x1fd40d8881d1416 0xbc3ee87f11762) (w 0x433680270932 0x1e0068007000a 0x1a2010c021087d 0x8c013c0130396))))) (q (q (q (q (w 0x4bc15689cc8047 0x218c2588507096a 0x31d44f98c1f080e 0x9c42f8023077e) (w 0x219a011c019000a 0x72c401885b0042 0x14011828300d2 0x4c00d40218002)) (q (w 0x33d449c401b8002 0x61c2bf858b025e 0x3d443184b1080e 0x27cc27a8c75105a) (w 0x319c3c18701021a 0x1400d885f00ca 0x6e01080190002 0x6c002801d0a19))) (q (q (w 0x6c64d80190042 0x187c507401b8042 0x8ec12980ad1542 0x323463381a90362) (w 0x1ff4012898b18d6 0x1c3fb87e30002 0x36006801b190e 0xaac053401b82ca)) (q (w 0x4b40f387770a92 0x1ad43f887dd01de 0x282c49b85e718ce 0x3400d80070002) (w 0x3bc49b85e7001e 0x152405f400f801a 0x79c36e82590d56 0x1cdc50587f10fba)))) (q (q (q (w 0x2e200ec68f18ce 0xe2c06c8c8f003e 0x19c417d862115aa 0x140008497019a) (w 0x20744e386a11416 0x7e49b85f30be2 0x4040f980d30165 0x323c05c82cb012e)) (q (w 0x1a8400280010352 0x14240154021903a 0x7c3378abd0716 0x742d28a0b0fe2) (w 0x126449b85f30042 0x19b400d87dd001e 0x58c003868f0002 0x25c0b8401d801a))) (q (q (w 0x6c401482c70596 0x1a442f98021003a 0x207438a89370d42 0x1f743f8800f0932) (w 0x58c002866d0036 0x1c000800d0d1e 0x4fa003c005083e 0x1400083bf186a)) (q (w 0x3264001400d8006 0x1c33c8002801f 0x1afc50e87928007 0x13e435d870b0a7a) (w 0x6c48d893e8037 0xc34e86c50d3a 0x1c52480190002 0x1a400784de8037)))))) (q (q (q (q (w 0x321c63387010026 0x89a009c003000e 0x140008a7301c2 0x1da46408932803b) (w 0x3c0018615003a 0x1c00d80130032 0xc8419e80d4803b 0x40028283021a)) (q (w 0x324435f833305f6 0x1c007801d001a 0x3600d80130032 0x4006800f0011) (w 0x1c5248003000e 0x2c000c005083e 0x161a380008007 0x2003c3430001))) (q (q (w 0x5400040098022 0x361a280008017 0x24001800b00e5 0x4655a8000801f) (w 0x11d45d381a7185d 0x182c42988871922 0x43f480110c1a 0x48439a4013801e)) (q (w 0x1c3c20886f7005a 0x12bc4ac89a11106 0x2c0018009001e 0x56000800d000a) (w 0x12ba009c0131492 0x8e200cc005001a 0x104400c888b01ae 0x4c44a870f1106)))) (q (q (w 0x400881931132 0x4600580030012 0x540ab82d902c5 0x4400988951106) (w 0x21c00b40118002 0x220c3f48067156a 0xc000800f0022 0x1cd409088a28023)) (q (w 0x12bc44584f51002 0x400789591342 0x1400580030012 0x10140088a49001a) (w 0xd000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h7 h28 h31 h32 h44 h48 h55 h59 h60 h61 h77 h95 h96 h112 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3982,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1058,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3016⟩,⟨⟨Z391,Z4079,Z391,Z391⟩,Z1242,(R Z2196 u59 59),Z3495⟩,⟨(R (R Z590 u28 28) u44 44),(R u32 Z1503 32),Z2511,Z3758⟩,⟨(R (R Z829 u96 96) u112 112),Z1795,Z2762,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1094 18),Z2044,Z3196⟩,⟨⟨(R u65 Z440 65),Z4098,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,(R Z2299 u61 61),Z3575⟩,⟨Z633,Z1535,Z2604,Z3800⟩,⟨(R u82 Z912 82),Z1852,Z2804,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4026,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1141 7),Z2089,Z3317⟩,⟨⟨Z518,Z4120,Z518,Z518⟩,Z1337,(R u48 Z2341 48),Z3620⟩,⟨Z724,(R u34 (R u1 Z1669 1) 34),Z2654,Z3833⟩,⟨Z960,Z1894,(R (R Z2909 u119 119) u128 128),Z3943⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4045,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1205,(R u98 Z2145 98),Z3384⟩,⟨⟨Z544,Z4147,Z544,Z544⟩,Z1447,(R u63 (R u48 Z2390 48) 63),Z3697⟩,⟨(R u32 Z785 32),Z1746,(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R u123 Z2953 123),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1069,(R u48 Z2013 48),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R Z401 u71 71),Z4083,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1251,(R u123 Z2212 123),Z3505⟩,⟨Z613,Z1508,Z2537,Z3763⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2778,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4010,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1109 82),(R Z2058 u112 112),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4106,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨Z639,(R Z1547 u96 96),(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨Z922,Z1867,Z2875,Z3927⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4030,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1177 u95 95) u119 119),Z2097,Z3323⟩,⟨⟨Z525,Z4126,Z525,Z525⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2354,Z3639⟩,⟨(R u7 Z735 7),(R u98 (R u65 Z1695 65) 98),(R u60 Z2665 60),Z3848⟩,⟨Z965,Z1903,Z2920,Z3949⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4051,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1215,(R u98 Z2154 98),Z3427⟩,⟨⟨Z548,Z4153,Z548,Z548⟩,(R (R Z1470 u31 31) u61 61),(R u63 Z2398 63),Z3716⟩,⟨(R u48 Z790 48),Z1764,Z2733,Z3878⟩,⟨Z1023,(R u98 Z1948 98),(R u60 Z2966 60),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3994,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1075,(R u48 Z2019 48),(R (R u123 Z3068 123) u124 124)⟩,⟨⟨Z405,Z4090,Z405,Z405⟩,Z1262,Z2258,Z3540⟩,⟨Z621,(R u32 Z1513 32),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2783,Z3911⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4016,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1119 82),Z2067,Z3223⟩,⟨⟨Z489,Z4110,Z489,Z489⟩,(R u82 Z1319 82),Z2329,Z3602⟩,⟨Z695,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2630,Z3816⟩,⟨Z935,Z1880,(R (R Z2883 u55 55) u64 64),Z3933⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,Z2109,Z3328⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,(R u123 Z1382 123),Z2364,Z3649⟩,⟨(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111),(R u98 Z1730 98),Z2692,Z3859⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4055,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1229 u96 96),(R u98 Z2161 98),Z3452⟩,⟨⟨Z555,Z4158,Z555,Z555⟩,(R (R Z1495 u95 95) u125 125),(R u48 Z2450 48),Z3724⟩,⟨(R u48 Z795 48),Z1777,(R (R Z2748 u119 119) u125 125),Z3882⟩,⟨Z1038,Z1959,(R u60 Z2977 60),Z3973⟩⟩⟩,⟨⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R u18 Z1082 18),(R u48 Z2031 48),(R (R u60 (R (R (R Z3096 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4094,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1273,Z2281,Z3559⟩,⟨Z628,Z1525,(R u98 (R u82 Z2583 82) 98),Z3787⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),Z2794,Z3915⟩⟩,⟨⟨⟨Z185,Z4021,Z185,Z185⟩,Z1129,Z2077,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4116,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1328 82),(R u48 Z2333 48),Z3616⟩,⟨(R Z719 u77 77),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2643 u119 119),Z3828⟩,⟨Z948,Z1887,Z2904,Z3939⟩⟩,⟨⟨⟨Z277,Z4040,Z277,Z277⟩,(R u32 Z1191 32),Z2117,Z3337⟩,⟨⟨Z539,Z4143,Z539,Z539⟩,Z1423,(R Z2377 u112 112),Z3680⟩,⟨(R u32 Z780 32),(R u98 Z1736 98),(R Z2699 u124 124),Z3863⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),(R u123 Z2942 123),Z3958⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4060,(R u7 Z322 7),(R u7 Z322 7)⟩,(R Z1234 u96 96),Z2185,Z3467⟩,⟨⟨Z562,Z4164,Z562,Z562⟩,(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3739⟩,⟨Z805,Z1781,Z2755,Z3886⟩,⟨Z1046,(R Z1979 u55 55),Z2998,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3983,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1063,(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z3017 u124 124)⟩,⟨⟨Z395,Z4080,Z395,Z395⟩,Z1245,(R u123 Z2204 123),Z3496⟩,⟨Z593,(R u32 Z1504 32),Z2512,Z3759⟩,⟨Z830,Z1796,Z2767,Z3901⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4007,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),Z2047,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4102,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1285,(R Z2300 u61 61),Z3577⟩,⟨Z634,Z1536,(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨(R u82 Z914 82),Z1854,Z2805,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4027,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1151 u31 31) u55 55),Z2091,Z3318⟩,⟨⟨Z519,Z4121,Z519,Z519⟩,Z1341,(R u48 Z2342 48),Z3632⟩,⟨Z725,(R u98 (R u65 Z1689 65) 98),(R u60 Z2655 60),Z3835⟩,⟨Z961,Z1898,(R (R Z2910 u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4046,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1211,(R u98 Z2148 98),Z3385⟩,⟨⟨Z545,Z4148,Z545,Z545⟩,Z1452,(R u63 (R u48 Z2392 48) 63),Z3703⟩,⟨(R u48 Z786 48),Z1751,(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),(R u123 Z2954 123),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1070,Z2014,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R Z402 u71 71),Z4084,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1254,(R u123 Z2216 123),Z3524⟩,⟨Z614,Z1509,Z2538,Z3764⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),Z2779,Z3906⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4011,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1113 82),(R Z2059 u112 112),Z3220⟩,⟨⟨(R Z455 u77 77),Z4107,(R Z455 u77 77),(R Z455 u77 77)⟩,(R u18 Z1306 18),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3591⟩,⟨Z643,(R Z1548 u96 96),(R u123 Z2622 123),Z3808⟩,⟨Z924,Z1872,Z2878,Z3928⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4031,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2100,Z3324⟩,⟨⟨Z528,Z4127,Z528,Z528⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2361,Z3641⟩,⟨(R Z747 u31 31),(R u34 Z1719 34),Z2670,Z3849⟩,⟨Z966,Z1904,Z2922,Z3950⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4052,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1218,(R u98 Z2157 98),Z3428⟩,⟨⟨Z550,Z4154,Z550,Z550⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2399 63),Z3718⟩,⟨(R u48 Z792 48),Z1766,Z2736,Z3879⟩,⟨Z1027,(R u98 Z1950 98),(R u60 Z2968 60),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u48 Z2020 48),(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z406,Z4091,Z406,Z406⟩,Z1267,(R (R Z2270 u112 112) u124 124),Z3543⟩,⟨Z622,(R u32 Z1514 32),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),Z2787,Z3912⟩⟩,⟨⟨⟨Z172,Z4017,Z172,Z172⟩,(R u82 Z1120 82),Z2070,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z495,Z4111,Z495,Z495⟩,(R u82 Z1322 82),(R u48 Z2330 48),Z3613⟩,⟨Z713,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u123 Z2634 123),Z3817⟩,⟨Z936,Z1881,(R (R Z2884 u55 55) u64 64),Z3934⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),Z4037,(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,(R u32 Z1184 32),Z2111,Z3331⟩,⟨⟨Z532,Z4132,Z532,Z532⟩,(R u123 Z1383 123),Z2365,Z3651⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1731 98),(R Z2694 u124 124),Z3860⟩,⟨(R u18 Z986 18),(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4057,(R u7 Z318 7),(R u7 Z318 7)⟩,(R Z1230 u96 96),(R u98 Z2163 98),Z3460⟩,⟨⟨Z556,Z4159,Z556,Z556⟩,(R (R (R Z1496 u77 77) u95 95) u125 125),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3733⟩,⟨(R u48 (R u32 Z796 32) 48),Z1778,(R (R Z2750 u119 119) u125 125),Z3883⟩,⟨Z1039,(R u7 Z1962 7),(R u60 Z2978 60),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4002,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1083 18),Z2040,Z3177⟩,⟨⟨(R u1 Z423 1),Z4095,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1274,Z2283,Z3560⟩,⟨Z630,Z1532,(R u98 (R u82 Z2586 82) 98),Z3789⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z2800,Z3917⟩⟩,⟨⟨⟨Z186,Z4022,Z186,Z186⟩,Z1130,Z2080,(R Z3228 u125 125)⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,(R u82 Z1329 82),Z2335,Z3617⟩,⟨(R Z720 u77 77),(R u34 (R u1 Z1663 1) 34),Z2647,Z3829⟩,⟨Z949,Z1888,(R (R Z2906 u119 119) u128 128),Z3940⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,(R u32 Z1197 32),(R u34 Z2122 34),Z3339⟩,⟨⟨Z541,Z4144,Z541,Z541⟩,Z1428,(R Z2381 u112 112),Z3683⟩,⟨(R u48 Z781 48),(R u98 Z1739 98),Z2700,Z3864⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),Z2946,Z3960⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4061,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1235,(R (R Z2191 u44 44) u59 59),Z3488⟩,⟨⟨Z564,Z4166,Z564,Z564⟩,Z1500,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3745⟩,⟨Z808,Z1789,Z2756,Z3896⟩,⟨Z1048,Z1985,Z3010,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3984,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1064,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z399,Z4081,Z399,Z399⟩,Z1247,(R u123 Z2210 123),Z3498⟩,⟨Z598,Z1506,Z2513,Z3760⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2768,Z3902⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4008,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1107 82),Z2053,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4103,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,(R Z2302 u61 61),Z3578⟩,⟨Z637,Z1545,(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R u82 (R Z916 u66 66) 82),Z1855,Z2859,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4028,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1156,Z2094,Z3319⟩,⟨⟨Z522,Z4123,Z522,Z522⟩,Z1355,(R u48 Z2343 48),Z3633⟩,⟨(R u7 Z726 7),(R u98 (R u65 Z1692 65) 98),(R u60 Z2656 60),Z3837⟩,⟨Z962,Z1900,(R Z2911 u128 128),Z3945⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4047,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1212,(R u98 Z2151 98),Z3422⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,Z1453,(R u63 Z2394 63),Z3704⟩,⟨(R u48 (R u32 Z787 32) 48),Z1752,(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),(R Z2963 u125 125),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3992,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1072,(R u48 Z2016 48),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R Z403 u71 71),Z4088,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1256,(R Z2218 u111 111),Z3525⟩,⟨Z616,Z1510,Z2539,Z3765⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z2781,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4012,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1114 82),Z2064,Z3221⟩,⟨⟨Z460,Z4108,Z460,Z460⟩,(R u18 Z1308 18),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3595⟩,⟨Z671,(R Z1552 u96 96),(R u123 Z2628 123),Z3810⟩,⟨Z926,Z1874,(R (R Z2880 u55 55) u64 64),Z3929⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4033,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2102,Z3325⟩,⟨⟨Z529,Z4128,Z529,Z529⟩,(R (R Z1367 u31 31) u59 59),Z2362,Z3642⟩,⟨(R (R (R Z771 u71 71) u77 77) u95 95),(R u34 Z1720 34),Z2679,Z3854⟩,⟨Z967,Z1905,(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4053,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1224,(R u98 Z2158 98),Z3432⟩,⟨⟨Z551,Z4155,Z551,Z551⟩,(R (R Z1473 u31 31) u61 61),(R u63 Z2401 63),Z3719⟩,⟨(R u48 (R u32 Z793 32) 48),Z1769,Z2745,Z3880⟩,⟨Z1032,Z1955,(R u60 Z2969 60),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1077 18),(R u48 Z2025 48),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4092,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1268,(R (R Z2274 u112 112) u124 124),Z3546⟩,⟨Z624,(R u32 Z1515 32),(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),Z2788,Z3913⟩⟩,⟨⟨⟨Z175,Z4018,Z175,Z175⟩,(R u82 Z1121 82),Z2074,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z497,Z4113,Z497,Z497⟩,(R u82 Z1323 82),(R u48 Z2331 48),Z3614⟩,⟨Z716,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u123 Z2635 123),Z3823⟩,⟨Z937,Z1882,Z2898,Z3936⟩⟩,⟨⟨⟨Z262,Z4038,Z262,Z262⟩,(R u32 Z1187 32),Z2114,Z3333⟩,⟨⟨Z533,Z4141,Z533,Z533⟩,(R u123 Z1387 123),Z2374,Z3661⟩,⟨(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111),(R u98 Z1732 98),Z2696,Z3861⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),(R u123 Z2940 123),Z3956⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4058,(R u7 Z319 7),(R u7 Z319 7)⟩,(R Z1232 u96 96),Z2166,Z3463⟩,⟨⟨Z557,Z4161,Z557,Z557⟩,(R (R (R Z1497 u77 77) u95 95) u125 125),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3735⟩,⟨(R u48 (R u32 Z797 32) 48),Z1779,(R (R Z2752 u119 119) u125 125),Z3884⟩,⟨Z1043,(R u7 Z1965 7),Z2990,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4003,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1087 18),Z2041,Z3194⟩,⟨⟨(R u1 Z424 1),Z4096,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1277,Z2285,Z3572⟩,⟨Z631,Z1533,(R u98 (R u82 Z2587 82) 98),Z3791⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),Z2801,Z3919⟩⟩,⟨⟨⟨Z194,Z4023,Z194,Z194⟩,(R u7 Z1132 7),Z2086,(R Z3229 u128 128)⟩,⟨⟨Z513,Z4118,Z513,Z513⟩,(R u82 Z1331 82),Z2337,Z3618⟩,⟨(R Z721 u77 77),(R u34 (R u1 Z1666 1) 34),(R u60 Z2652 60),Z3830⟩,⟨Z950,Z1892,(R (R Z2907 u119 119) u128 128),Z3941⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,(R u32 Z1200 32),(R u34 Z2125 34),Z3341⟩,⟨⟨Z542,Z4145,Z542,Z542⟩,(R (R Z1442 u96 96) u124 124),(R u63 (R u48 Z2385 48) 63),Z3684⟩,⟨(R u32 Z783 32),(R u98 Z1742 98),Z2706,Z3866⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),Z2948,Z3961⟩⟩,⟨⟨⟨Z353,Z4062,Z353,Z353⟩,Z1236,(R (R Z2193 u44 44) u59 59),Z3489⟩,⟨Z565,(R u32 Z1501 32),Z2488,Z3749⟩,⟨Z814,Z1790,Z2757,Z3897⟩,⟨Z1051,(R (R Z2005 u111 111) u119 119),(R Z3013 u124 124),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1065,Z2011,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R Z400 u71 71),Z4082,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1248,Z2211,Z3500⟩,⟨Z612,Z1507,Z2525,Z3762⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2776,Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4009,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1108 82),Z2056,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4104,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1293 18),Z2307,Z3579⟩,⟨Z638,Z1546,(R (R Z2619 u55 55) u59 59),Z3805⟩,⟨Z917,Z1866,Z2872,Z3924⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4029,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1176 u71 71) u95 95),Z2096,Z3321⟩,⟨⟨Z524,Z4125,Z524,Z524⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u48 Z2345 48),Z3635⟩,⟨(R u7 Z729 7),(R u98 (R u65 Z1694 65) 98),(R u60 Z2664 60),Z3847⟩,⟨Z964,Z1901,Z2912,Z3948⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4049,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1214,(R u98 Z2152 98),Z3424⟩,⟨⟨Z547,Z4152,Z547,Z547⟩,(R (R Z1469 u31 31) u61 61),(R u63 Z2396 63),Z3706⟩,⟨(R u32 Z789 32),Z1763,Z2732,Z3876⟩,⟨Z1021,(R u98 Z1944 98),Z2965,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3993,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1074,Z2017,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R Z404 u71 71),Z4089,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1260,Z2253,Z3536⟩,⟨Z617,(R u32 Z1512 32),(R u34 (R u18 Z2551 18) 34),Z3769⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2782,Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),Z2065,Z3222⟩,⟨⟨Z486,Z4109,Z486,Z486⟩,(R u82 Z1316 82),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3596⟩,⟨Z674,(R u32 Z1620 32),(R u123 Z2629 123),Z3813⟩,⟨Z934,Z1875,(R (R Z2881 u55 55) u64 64),Z3932⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4034,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2103,Z3327⟩,⟨⟨Z530,Z4129,Z530,Z530⟩,Z1381,Z2363,Z3644⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2680,Z3858⟩,⟨(R u18 Z971 18),(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4054,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1227,(R u98 Z2160 98),Z3445⟩,⟨⟨Z554,Z4157,Z554,Z554⟩,Z1478,(R u63 Z2402 63),Z3722⟩,⟨(R u32 Z794 32),Z1770,(R (R Z2747 u119 119) u125 125),Z3881⟩,⟨Z1037,Z1958,Z2972,Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3997,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1081 18),(R u48 Z2028 48),(R (R u60 (R (R (R Z3094 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4093,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1271,Z2276,Z3553⟩,⟨Z626,(R u32 Z1516 32),(R u98 (R u82 Z2577 82) 98),Z3786⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),Z2793,Z3914⟩⟩,⟨⟨⟨Z184,Z4020,Z184,Z184⟩,Z1126,Z2076,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z498,Z4114,Z498,Z498⟩,(R u82 Z1325 82),(R u48 Z2332 48),Z3615⟩,⟨(R Z718 u77 77),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u123 Z2640 123),Z3826⟩,⟨Z940,Z1886,Z2901,Z3937⟩⟩,⟨⟨⟨Z275,Z4039,Z275,Z275⟩,(R u32 Z1190 32),Z2115,Z3335⟩,⟨⟨Z534,Z4142,Z534,Z534⟩,(R Z1388 u95 95),Z2375,Z3670⟩,⟨Z777,(R u98 Z1735 98),(R Z2697 u124 124),Z3862⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),(R u123 Z2941 123),Z3957⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4059,(R u7 Z320 7),(R u7 Z320 7)⟩,(R Z1233 u96 96),Z2170,Z3465⟩,⟨⟨Z560,Z4162,Z560,Z560⟩,(R (R Z1498 u77 77) u125 125),(R (R u48 Z2459 48) u64 64),Z3737⟩,⟨Z804,Z1780,Z2753,Z3885⟩,⟨Z1044,(R u7 Z1971 7),Z2997,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1089 18),Z2043,Z3195⟩,⟨⟨(R u1 Z426 1),Z4097,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1280,(R Z2297 u61 61),Z3574⟩,⟨Z632,Z1534,Z2594,Z3794⟩,⟨(R u82 Z910 82),Z1850,Z2802,Z3920⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4024,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u7 Z1135 7),Z2088,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z517,Z4119,Z517,Z517⟩,(R u82 Z1332 82),Z2339,Z3619⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),Z2653,Z3831⟩,⟨Z951,Z1893,(R Z2908 u119 119),Z3942⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4044,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1202 32),(R u34 Z2134 34),Z3382⟩,⟨⟨Z543,Z4146,Z543,Z543⟩,(R (R Z1446 u96 96) u124 124),(R u63 (R u48 Z2388 48) 63),Z3686⟩,⟨(R u48 Z784 48),(R u98 (R Z1745 u66 66) 98),(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),(R u123 Z2952 123),Z3962⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4064,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1239,(R (R Z2195 u44 44) u59 59),Z3493⟩,⟨(R (R Z588 u28 28) u44 44),(R u32 Z1502 32),Z2499,Z3756⟩,⟨(R (R Z826 u96 96) u112 112),Z1791,Z2761,Z3899⟩,⟨Z1057,(R (R Z2006 u71 71) u111 111),(R Z3015 u124 124),Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
