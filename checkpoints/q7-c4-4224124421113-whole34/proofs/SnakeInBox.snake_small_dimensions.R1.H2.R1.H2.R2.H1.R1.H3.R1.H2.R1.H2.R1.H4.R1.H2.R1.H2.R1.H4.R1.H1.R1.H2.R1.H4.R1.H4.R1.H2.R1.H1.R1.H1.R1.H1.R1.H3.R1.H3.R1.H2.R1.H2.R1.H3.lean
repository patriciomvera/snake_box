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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704809578) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 132505178595473) (lf 1139544861982818492)) (node (node (lf 44533509398541) (lf 117661569302606) (lf 44533509398541) (lf 44533509398541)) (lf 102816619602099) (lf 6241869901) (lf 3375425)) (node (lf 14698127507) (lf 139100905971869) (lf 15504007367) (lf 3342701)) (node (lf 1482915) (lf 1663051) (lf 132507057856689) (lf 113259898847256))) (node (node (node (lf 4764917767) (lf 126455514972206) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488486540) (lf 102158438020455122562727954) (lf 3547567)) (node (node (lf 1466515) (lf 138552827412566) (lf 1466515) (lf 1466515)) (lf 16443154611) (lf 139103053766813) (lf 3342663)) (node (lf 981886983952547978) (lf 1859779) (lf 132506789159081) (lf 3449251)) (node (lf 100617059377319) (lf 8634004080183119200394) (lf 1666395090623021106) (lf 13087506460))) (node (node (node (lf 1138699) (lf 133053121708086) (lf 1138699) (lf 1138699)) (lf 26941189333009) (lf 14832836821) (lf 3195173)) (node (node (lf 47830836371463) (lf 16913309820) (lf 47830836371463) (lf 47830836371463)) (lf 101717107875993) (lf 193520355475536) (lf 3359067)) (node (lf 2214846493) (lf 56630687948871) (lf 129758144315562) (lf 3473791)) (node (lf 12416524455) (lf 14027432077) (lf 139104664576213) (lf 10603749406))) (node (node (node (lf 5301739527) (lf 14362001475) (lf 5301739527) (lf 5301739527)) (lf 132503030800529) (lf 119311441764505) (lf 3277107)) (node (lf 100615985488007) (lf 4094124085) (lf 893029) (lf 3309923)) (node (lf 88521357598865) (lf 8486466154191170060422) (lf 139104396091565) (lf 9664503824)) (node (lf 58827831861259) (lf 1712209) (lf 3080296) (lf 12482723875)))) (node (node (node (node (lf 1597575) (lf 16241680498) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 941365585509941392) (lf 3195139)) (node (node (lf 792721505079361672) (lf 126457662455886) (lf 792721505079361672) (lf 792721505079361672)) (lf 133603213631667) (lf 51133398229021) (lf 3506497)) (node (lf 12550660243) (lf 21475328048) (lf 1044962122311188646) (lf 3457393)) (node (lf 1482925) (lf 50033081278475) (lf 132506990739632) (lf 15369175064))) (node (node (node (lf 11208417415) (lf 138550143057966) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 133604958691475) (lf 3162391)) (node (node (lf 117110136283283) (lf 128657491050586) (lf 117110136283283) (lf 117110136283283)) (lf 16443220149) (lf 1135028616360984732) (lf 3440975)) (node (lf 12684894365) (lf 1679555) (lf 1080992018976014504) (lf 3187075)) (node (lf 100617059360903) (lf 5436448843) (lf 134706483716307) (lf 10469810204))) (node (node (node (lf 5033517067) (lf 113262180548666) (lf 5033517067) (lf 5033517067)) (lf 3288702993) (lf 9003002018649834406036) (lf 3162407)) (node (node (lf 84023517438318590189256710) (lf 138553901154406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1531963) (lf 193520221159456) (lf 3490139)) (node (lf 2214846481) (lf 98531217785703672605851654) (lf 62129722712141) (lf 85771570872336)) (node (lf 11879653513) (lf 1695823) (lf 1135041812513980596) (lf 119857371365406))) (node (node (node (lf 3154370571) (lf 1597541) (lf 3154370571) (lf 3154370571)) (lf 1080961229026295952) (lf 51133398278219) (lf 3424567)) (node (lf 1253401) (lf 68723570860061) (lf 1941733) (lf 3424615)) (node (lf 1335331) (lf 7047094345) (lf 8855504637150434525356) (lf 131951059927056)) (node (lf 102816082665643) (lf 62127843434569) (lf 68727329235005) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 102266258800686) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 63227757764691) (lf 3285391)) (node (node (lf 936845490254913672) (lf 138552290541646) (lf 936845490254913672) (lf 936845490254913672)) (lf 8929061900174174208146) (lf 8389369933) (lf 3195205)) (node (lf 14698373279) (lf 1597507) (lf 62129454243881) (lf 3391859)) (node (lf 1368103) (lf 120410416455883) (lf 1085497268139327664) (lf 133051108442136))) (node (node (node (lf 22541666230281) (lf 113261912113206) (lf 22541666230281) (lf 22541666230281)) (lf 96768768688294) (lf 8929188018558074372242) (lf 3375389)) (node (node (lf 1237015) (lf 15435874405) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 778271) (lf 3162451)) (node (lf 14832345229) (lf 1876169) (lf 1630362445917470762) (lf 3416479)) (node (lf 8486322024707362447522) (lf 7315529805) (lf 2007157) (lf 131951865233436))) (node (node (node (lf 1663115) (lf 15369453626) (lf 1663115) (lf 1663115)) (lf 7583703057) (lf 1540282755446358038) (lf 3309867)) (node (node (lf 87421443301511) (lf 133057014022256) (lf 87421443301511) (lf 87421443301511)) (lf 172627352576042) (lf 106994141352965631956762658) (lf 3375457)) (node (lf 2214830097) (lf 113812943986823) (lf 110016824868412175078228012) (lf 95667175669776)) (node (lf 8560118009301034123400) (lf 12322848423588720623686) (lf 1990839) (lf 128653464518686))) (node (node (node (lf 5301854215) (lf 15704342595) (lf 5301854215) (lf 5301854215)) (lf 63225610018867) (lf 1558297154224275530) (lf 3359035)) (node (lf 7969822186296669536392) (lf 8389107757) (lf 57731273252903) (lf 3342697)) (node (lf 811043) (lf 13490512009) (lf 62129722695761) (lf 86871619387416)) (node (lf 129205167055019) (lf 7583965257) (lf 1711436585126035516) (lf 14362632278)))) (node (node (node (node (lf 188423) (lf 117659421818926) (lf 188423) (lf 188423)) (lf 11879686285) (lf 50033618214931) (lf 3416479)) (node (node (lf 5570224147) (lf 126458199326806) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 139103053766869) (lf 3342661)) (node (lf 981871590655541386) (lf 811075) (lf 7584161833) (lf 3342709)) (node (lf 30239724199943) (lf 129207314800843) (lf 63228563054643) (lf 10940022812))) (node (node (node (lf 92919001391241) (lf 15369420854) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 7852433491) (lf 3440927)) (node (node (lf 30238650327059) (lf 16108003440) (lf 30238650327059) (lf 30238650327059)) (lf 1396146124410372118) (lf 6376054863) (lf 3359063)) (node (lf 2214846487) (lf 1630279) (lf 130307900334251) (lf 3359103)) (node (lf 3288670247) (lf 15906480331) (lf 68727329415221) (lf 10940039198))) (node (node (node (lf 95118293082253) (lf 133053390143546) (lf 95118293082253) (lf 95118293082253)) (lf 97318524493969) (lf 14430134471) (lf 3457327)) (node (lf 118207768879239) (lf 12685107371) (lf 8929260084949279064226) (lf 3514795)) (node (lf 270361) (lf 127008023109831) (lf 132507057873069) (lf 13087408144)) (node (lf 58827831877675) (lf 114363102478534) (lf 133056343752886) (lf 11677319203))) (node (node (node (lf 9961593105863934033926) (lf 16241279043) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 63225610002451) (lf 14698569931) (lf 3506491)) (node (lf 10671595659) (lf 139100906021045) (lf 1612345298024710182) (lf 3457387)) (node (lf 1859747) (lf 15638143177) (lf 1657386792527921232) (lf 100065759117336)) (node (lf 8633859947400709554314) (lf 132505178595533) (lf 139104597409980) (lf 1876131))))) (node (node (node (node (node (lf 1138823) (lf 16107044899) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 132505178579089) (lf 3129438)) (node (node (lf 97316510998665) (lf 119860592590926) (lf 97316510998665) (lf 97316510998665)) (lf 102816485367955) (lf 8389369947) (lf 3408193)) (node (lf 12550643851) (lf 139100905906333) (lf 15504007335) (lf 3285391)) (node (lf 1417385) (lf 50033081294923) (lf 132507057660081) (lf 117657945423896))) (node (node (node (lf 10134560903) (lf 128654538260526) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 120410953392339) (lf 3383707)) (node (node (lf 1728659) (lf 14630559834) (lf 1728659) (lf 1728659)) (lf 12685090997) (lf 139103053717661) (lf 3162443)) (node (lf 1286173) (lf 696393) (lf 1080992019110461640) (lf 3473785)) (node (lf 96218610196615) (lf 8634058123378647646346) (lf 16443662563) (lf 113260167282716))) (node (node (node (lf 2885787659) (lf 138550679928886) (lf 2885787659) (lf 2885787659)) (lf 62125695688745) (lf 16443449557) (lf 3260709)) (node (node (lf 47832447049751) (lf 128658296356966) (lf 47832447049751) (lf 47832447049751)) (lf 101717040857256) (lf 193520355475488) (lf 3391835)) (node (lf 2214846493) (lf 47834057990151) (lf 129207784521898) (lf 3506559)) (node (lf 11342766217) (lf 15906611405) (lf 139104664576181) (lf 13087522846))) (node (node (node (lf 3154370577) (lf 14362894422) (lf 3154370577) (lf 3154370577)) (lf 797232803100295312) (lf 119311441666201) (lf 3309875)) (node (lf 118208171532423) (lf 4094124077) (lf 958565) (lf 3342691)) (node (lf 88521223381137) (lf 1646665) (lf 139104127393965) (lf 15369109520)) (node (lf 90067113590792198824411146) (lf 5436465229) (lf 2072701) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 16912449571) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 1080978823225868432) (lf 3219847)) (node (node (lf 936836693155217544) (lf 128656685744206) (lf 936836693155217544) (lf 936836693155217544)) (lf 133603213598867) (lf 68725718605853) (lf 3522881)) (node (lf 14698143891) (lf 21475328032) (lf 1908841) (lf 3482023)) (node (lf 1876141) (lf 58829979607051) (lf 1085497268139327664) (lf 126454038577176))) (node (node (node (lf 13355901063) (lf 102266795671606) (lf 13355901063) (lf 13355901063)) (lf 3154468903) (lf 133605361377491) (lf 3211543)) (node (node (lf 99516339658901) (lf 131956025983066) (lf 99516339658901) (lf 99516339658901)) (lf 16443154581) (lf 778331) (lf 3457359)) (node (lf 14832378013) (lf 1745091) (lf 1925227) (lf 3219847)) (node (lf 127005875364007) (lf 6241755211) (lf 16309313747) (lf 15369207836))) (node (node (node (lf 1155211) (lf 117660227125306) (lf 1155211) (lf 1155211)) (lf 7583703085) (lf 1761367) (lf 3211559)) (node (node (lf 87421443301523) (lf 131957099724906) (lf 87421443301523) (lf 87421443301523)) (lf 33539064487979) (lf 1859683) (lf 3244381)) (node (lf 2214846481) (lf 98531217821732469624815622) (lf 62129722712109) (lf 86871082516496)) (node (lf 15637815465) (lf 44535523139655) (lf 1103514964915290292) (lf 10604027934))) (node (node (node (lf 5301854219) (lf 1876163) (lf 5301854219) (lf 5301854219)) (lf 1080961228892078224) (lf 12765570287955625001034) (lf 3473719)) (node (lf 6789122479188201341064) (lf 4094074909) (lf 2007269) (lf 3457383)) (node (lf 319523) (lf 14027399367) (lf 9298226494919463764140) (lf 133050571571216)) (node (lf 129204361732267) (lf 7583965263) (lf 1711436585663037532) (lf 13825064995)))) (node (node (node (node (lf 1597587) (lf 11677491246) (lf 1597587) (lf 1597587)) (lf 11611234445) (lf 63228026200147) (lf 3293443)) (node (node (lf 7674638256168252833928) (lf 119861129461846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 6241755165) (lf 3227973)) (node (lf 14698373267) (lf 581699) (lf 7047274569) (lf 3424627)) (node (lf 30239724216359) (lf 129206509478091) (lf 1990771) (lf 138548666662936))) (node (node (node (lf 84122371432583) (lf 117659958689846) (lf 84122371432583) (lf 84122371432583)) (lf 11812593834) (lf 8929206032956583854226) (lf 3391773)) (node (node (lf 30238650343447) (lf 15436914790) (lf 30238650343447) (lf 30238650343447)) (lf 170427993702438) (lf 6376087639) (lf 3277139)) (node (lf 14832607389) (lf 1745101) (lf 1630362445917274154) (lf 3441021)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 8389566579) (lf 133051376877596))) (node (node (node (lf 13624500363) (lf 126456320278586) (lf 13624500363) (lf 13624500363)) (lf 91882494582086001678942224) (lf 1540282755446259734) (lf 3326251)) (node (node (lf 100615985504407) (lf 138554572243056) (lf 100615985504407) (lf 100615985504407)) (lf 172627285393450) (lf 106994141370980030466244642) (lf 3408225)) (node (lf 2214830097) (lf 127008023060679) (lf 110016824881924623227781164) (lf 100065222246416)) (node (lf 1400875) (lf 114912858300615) (lf 1892567) (lf 131951999451166))) (node (node (node (lf 5301985287) (lf 15705071722) (lf 5301985287) (lf 5301985287)) (lf 63225475784723) (lf 121510733439179) (lf 3391803)) (node (lf 7969822190145161576584) (lf 8389107741) (lf 1612345848116297798) (lf 3359083)) (node (lf 1368227) (lf 14564335817) (lf 62129722695729) (lf 10200834072)) (node (lf 129204361715851) (lf 5436416017) (lf 139104664527069) (lf 14630469667)))) (node (node (node (node (lf 319495) (lf 119858445107246) (lf 319495) (lf 319495)) (lf 15906250925) (lf 63227757748243) (lf 3449251)) (node (node (lf 5570453523) (lf 128657222615126) (lf 5570453523) (lf 5570453523)) (lf 12416622771) (lf 121510733455517) (lf 3162439)) (node (lf 981886983952629906) (lf 1630403) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 56628540203047) (lf 120410416439435) (lf 1666395641519816786) (lf 95667980976156))) (node (node (node (lf 110511187435657) (lf 126456051843126) (lf 110511187435657) (lf 110511187435657)) (lf 3288719405) (lf 7852499029) (lf 3490079)) (node (node (lf 47830836371475) (lf 16241279077) (lf 47830836371475) (lf 47830836371475)) (lf 12282388647) (lf 6376054815) (lf 3408215)) (node (lf 1288081172622204950) (lf 47834058006599) (lf 130307900137643) (lf 3383707)) (node (lf 7046832169) (lf 13758980237) (lf 8389566549) (lf 95668115193886))) (node (node (node (lf 112710479126669) (lf 138550948364346) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 14430134423) (lf 3522863)) (node (lf 118209782161559) (lf 12550824107) (lf 8929278099347788546210) (lf 3539297)) (node (lf 270353) (lf 118211393151111) (lf 139104127639757) (lf 113259361976336)) (node (lf 32438747488267) (lf 13960339658) (lf 25233883240) (lf 11678277678))) (node (node (node (lf 1187857) (lf 16241942642) (lf 1187857) (lf 1187857)) (lf 63225878437907) (lf 120960977617098) (lf 3522875)) (node (lf 12550660253) (lf 103916399599773) (lf 15638257891) (lf 3178861)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 1657386792527921200) (lf 102264782405656)) (node (lf 8633913990596238000266) (lf 114912858316945) (lf 139104597278908) (lf 15435874339))))) (node (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 3020251149) (lf 132505178546321) (lf 3162371)) (node (node (lf 114910844559501) (lf 13825253454) (lf 114910844559501) (lf 114910844559501)) (lf 133603213615283) (lf 6241869853) (lf 3440961)) (node (lf 14698127499) (lf 851282596235411612) (lf 127008828350631) (lf 3375473)) (node (lf 1482921) (lf 58829174317131) (lf 132506789224625) (lf 119856968712216))) (node (node (node (lf 11208302727) (lf 131953073193006) (lf 11208302727) (lf 11208302727)) (lf 26941189349415) (lf 118211795902611) (lf 3211535)) (node (node (lf 15944596496403) (lf 15369715802) (lf 15944596496403) (lf 15944596496403)) (lf 12416622741) (lf 139103053652125) (lf 3342667)) (node (lf 10478020867438799912972) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 3506553)) (node (lf 127005338443943) (lf 8634058124478159274122) (lf 16443662547) (lf 117658213859356))) (node (node (node (lf 352267) (lf 12482797626) (lf 352267) (lf 352267)) (lf 3288719377) (lf 14564368533) (lf 3309861)) (node (node (lf 47832446984199) (lf 131956831289446) (lf 47832446984199) (lf 47832446984199)) (lf 101717040857240) (lf 1585318752055590944) (lf 3440987)) (node (lf 2214846489) (lf 56630687883271) (lf 1941613) (lf 3539327)) (node (lf 15637749927) (lf 15906480269) (lf 134706483601589) (lf 113260301500446))) (node (node (node (lf 5301854225) (lf 14630469699) (lf 5301854225) (lf 5301854225)) (lf 1080961229026328744) (lf 119311374647496) (lf 3359031)) (node (lf 118209782210711) (lf 4094124061) (lf 1876195) (lf 3359079)) (node (lf 88521290514584) (lf 5436416071) (lf 9298240007368016167116) (lf 126453501706256)) (node (lf 90068884478223274941366282) (lf 62127843434573) (lf 68727329366109) (lf 1597475)))) (node (node (node (node (lf 1335435) (lf 16912769148) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 1728595) (lf 3227907)) (node (node (lf 936845489248239752) (lf 131955220676686) (lf 936845489248239752) (lf 936845489248239752)) (lf 6863008549520194945170) (lf 8389369941) (lf 3547567)) (node (lf 12550660235) (lf 175925887369248) (lf 7584161895) (lf 3506545)) (node (lf 1876149) (lf 99739700883462732043010058) (lf 132506990543024) (lf 128653061865496))) (node (node (node (lf 13356032135) (lf 12214362166) (lf 13356032135) (lf 13356032135)) (lf 1360113478899417126) (lf 120410953375891) (lf 3277079)) (node (node (lf 117108525703317) (lf 133055537627226) (lf 117108525703317) (lf 117108525703317)) (lf 9002857885867424759956) (lf 778327) (lf 3490127)) (node (lf 10537312397) (lf 1679561) (lf 59930565173323) (lf 3375485)) (node (lf 127005338427527) (lf 7315497035) (lf 16309313715) (lf 126454307012636))) (node (node (node (lf 13624254603) (lf 119859250413626) (lf 13624254603) (lf 13624254603)) (lf 3288670225) (lf 47834326425623) (lf 3424553)) (node (node (lf 100615582834835) (lf 133056611369066) (lf 100615582834835) (lf 100615582834835)) (lf 1414163272303001642) (lf 63229100089443) (lf 3342685)) (node (lf 270367) (lf 118211393167559) (lf 68726792478765) (lf 9663963152)) (node (lf 15637881001) (lf 5436465227) (lf 1990887) (lf 15369224222))) (node (node (node (lf 5301985291) (lf 15435874371) (lf 5301985291) (lf 5301985291)) (lf 1466419) (lf 1558297154291458130) (lf 3506487)) (node (lf 7969714099905612644488) (lf 8389107765) (lf 1892455) (lf 3506535)) (node (lf 352291) (lf 14564270279) (lf 9298240007367613317292) (lf 138548129792016)) (node (lf 129205167038635) (lf 5436465169) (lf 1711436585663037500) (lf 13825761358)))) (node (node (node (node (lf 873787397950750854) (lf 13087653934) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906218155) (lf 63227623530515) (lf 3326211)) (node (node (lf 1204243) (lf 14362124374) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 8389369885) (lf 3260741)) (node (lf 14698373259) (lf 614467) (lf 7047274537) (lf 3277173)) (node (lf 56628003282983) (lf 129207314784459) (lf 64329148555347) (lf 86871887822876))) (node (node (node (lf 92918464454791) (lf 119858981978166) (lf 92918464454791) (lf 92918464454791)) (lf 11812593830) (lf 1744981) (lf 3359007)) (node (node (lf 47830836387863) (lf 15704342629) (lf 47830836387863) (lf 47830836387863)) (lf 170427993702422) (lf 6376087631) (lf 3293523)) (node (lf 8117414157133615890572) (lf 1876181) (lf 1630361895557480490) (lf 3506557)) (node (lf 8486322021408760414342) (lf 14027432139) (lf 7852679253) (lf 138548935098396))) (node (node (node (lf 42333143965709) (lf 128655343566906) (lf 42333143965709) (lf 42333143965709)) (lf 97318524526737) (lf 12617996332616565440534) (lf 3359023)) (node (node (lf 118208171548823) (lf 138554706460786) (lf 118208171548823) (lf 118208171548823)) (lf 103916399648939) (lf 133606435250403) (lf 3440993)) (node (lf 270365) (lf 118210990497927) (lf 139104396091627) (lf 102264245534736)) (node (lf 32438747504683) (lf 114363102478534) (lf 1892535) (lf 133051511095326))) (node (node (node (lf 5301985311) (lf 16107044931) (lf 5301985311) (lf 5301985311)) (lf 32439284424723) (lf 14832853203) (lf 3440955)) (node (lf 7969822190145161560200) (lf 95509714816837451367415836) (lf 1612345848116297766) (lf 3391851)) (node (lf 1400995) (lf 15638077641) (lf 62129722499121) (lf 10939990040)) (node (lf 129205167022219) (lf 7583965201) (lf 139104664527037) (lf 14631067738)))) (node (node (node (node (lf 581639) (lf 11677769774) (lf 581639) (lf 581639)) (lf 15906349229) (lf 63228026183699) (lf 3482023)) (node (node (lf 1220755) (lf 131955757547606) (lf 1220755) (lf 1220755)) (lf 12685058227) (lf 139103053766861) (lf 3211591)) (node (lf 981886983952629898) (lf 1663171) (lf 132506789404873) (lf 3375481)) (node (lf 56628003266567) (lf 129206509461643) (lf 1666395641519816754) (lf 100066027552796))) (node (node (node (lf 900812294652502150) (lf 128655075131446) (lf 900812294652502150) (lf 900812294652502150)) (lf 26941189365777) (lf 14832804051) (lf 3522847)) (node (node (lf 47832446984211) (lf 16242221170) (lf 47832446984211) (lf 47832446984211)) (lf 828762948696850582) (lf 6375989279) (lf 3424599)) (node (lf 10738720918) (lf 56630151028807) (lf 129758144512202) (lf 3408255)) (node (lf 10920940892388331929608) (lf 14832771277) (lf 8389566517) (lf 100066161770526))) (node (node (node (lf 918828892453707914) (lf 13825065027) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849681) (lf 14430036119) (lf 3211569)) (node (lf 100615985488019) (lf 103366643826858) (lf 827491) (lf 3162467)) (node (lf 88521357631641) (lf 127007486173319) (lf 139104127639725) (lf 117657408552976)) (node (lf 58827831894059) (lf 13960339654) (lf 25233883240) (lf 12214255651))) (node (node (node (lf 3288473613) (lf 16912449603) (lf 3288473613) (lf 3288473613)) (lf 92484965266054652776169490) (lf 1810525) (lf 3277117)) (node (lf 14698143901) (lf 139100906021037) (lf 15638257831) (lf 3244397)) (node (lf 1384611) (lf 15638012041) (lf 1657386792527724592) (lf 10201096216)) (node (lf 8633913991695749628042) (lf 132505178595529) (lf 139104060407996) (lf 15436374118))))) (node (node (node (node (node (lf 1335431) (lf 16241279011) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 1080978823360118984) (lf 3187075)) (node (node (lf 114910844690577) (lf 15369617486) (lf 114910844690577) (lf 114910844690577)) (lf 133602810945683) (lf 51133398294557) (lf 3473729)) (node (lf 14698373277) (lf 4094042145) (lf 15503777959) (lf 3441009)) (node (lf 1876137) (lf 58829979639883) (lf 132506990739664) (lf 10201374744))) (node (node (node (lf 13355786375) (lf 133052584837166) (lf 13355786375) (lf 13355786375)) (lf 3288719403) (lf 133605361361107) (lf 3244303)) (node (node (lf 86321931657363) (lf 126458467762266) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 995415378645057692) (lf 3359055)) (node (lf 10478164998020239958028) (lf 1646787) (lf 1049465172316979368) (lf 3539321)) (node (lf 100616656707719) (lf 1679437) (lf 16443662515) (lf 119857237147676))) (node (node (node (lf 614411) (lf 13087752250) (lf 614411) (lf 614411)) (lf 7583703087) (lf 16443482325) (lf 3326245)) (node (node (lf 84022336846697872777953286) (lf 133056342933606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717040758936) (lf 193520355377184) (lf 3473755)) (node (lf 2214846489) (lf 98530627489893313900199942) (lf 68727060930667) (lf 83572547584016)) (node (lf 12416589993) (lf 8707854109071898132620) (lf 139104664330421) (lf 117658348077086))) (node (node (node (lf 5301985297) (lf 14631329882) (lf 5301985297) (lf 5301985297)) (lf 1080961229026328720) (lf 1794139) (lf 3408183)) (node (lf 7896026205551422750854) (lf 8389107771) (lf 1908965) (lf 3408231)) (node (lf 88521156264080) (lf 7047028807) (lf 9298240007368016167084) (lf 128652524994576)) (node (lf 90068884532266470469812234) (lf 5436465225) (lf 68727329366077) (lf 1335363)))) (node (node (node (node (lf 1597579) (lf 100067235512366) (lf 1597579) (lf 1597579)) (lf 11879686315) (lf 50033618231379) (lf 3260675)) (node (node (lf 936845490254913676) (lf 133054732320846) (lf 936845490254913676) (lf 936845490254913676)) (lf 8929043885775664726162) (lf 6241820701) (lf 3178821)) (node (lf 14698143883) (lf 21475229728) (lf 62129454243913) (lf 3359091)) (node (lf 1026919682631073954) (lf 99740291179273090748661770) (lf 132506722107568) (lf 131951596797976))) (node (node (node (lf 891803995751907463) (lf 13087719478) (lf 891803995751907463) (lf 891803995751907463)) (lf 96768768688294) (lf 8043744303020015894674) (lf 3293463)) (node (node (lf 810733705035423890) (lf 138553095848026) (lf 810733705035423890) (lf 810733705035423890)) (lf 1499191) (lf 778319) (lf 3178833)) (node (lf 14832345237) (lf 1745097) (lf 1630362445917470794) (lf 3391869)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 1099011914909499570) (lf 128653330300956))) (node (node (node (lf 1400971) (lf 12483076154) (lf 1400971) (lf 1400971)) (lf 7583703081) (lf 1540282755446358086) (lf 3162411)) (node (node (lf 118207768879251) (lf 138554169589866) (lf 118207768879251) (lf 118207768879251)) (lf 172627352576050) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 2214830105) (lf 127007486189767) (lf 110016382146554406048989228) (lf 10939924496)) (node (lf 15637749897) (lf 5302214727) (lf 1990871) (lf 126454441230366))) (node (node (node (lf 3154370567) (lf 15436636262) (lf 3154370567) (lf 3154370567)) (lf 32439284441139) (lf 1558297154291458122) (lf 3522871)) (node (lf 7969822190145161576596) (lf 4094009373) (lf 57731273482279) (lf 3211625)) (node (lf 417827) (lf 15638012103) (lf 1974385) (lf 85772107743256)) (node (lf 102816082649227) (lf 7583965261) (lf 1711436585662906428) (lf 14362001443)))) (node (node (node (node (lf 1105927) (lf 113261375242286) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 63228026216531) (lf 3350935)) (node (node (lf 3422740499) (lf 15369683030) (lf 3422740499) (lf 3422740499)) (lf 7852171315) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 837756402579685514) (lf 680003) (lf 7584161865) (lf 3309941)) (node (lf 56628540153895) (lf 129206375243915) (lf 64329148424243) (lf 10469269532))) (node (node (node (lf 92919001325703) (lf 12214640694) (lf 92919001325703) (lf 92919001325703)) (lf 11745444006) (lf 6241820755) (lf 3408159)) (node (node (lf 47832447000599) (lf 16107044965) (lf 47832447000599) (lf 47832447000599)) (lf 170427993604118) (lf 6376087583) (lf 3342675)) (node (lf 1302559) (lf 1026937276964864194) (lf 130307900334283) (lf 3539325)) (node (lf 1384489) (lf 14832738507) (lf 7852679221) (lf 10603487262))) (node (node (node (lf 86321394720907) (lf 131953878499386) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849709) (lf 14564384967) (lf 3408175)) (node (lf 100615582834823) (lf 12685107379) (lf 8634112179769926238370) (lf 3490145)) (node (lf 2214797329) (lf 127007083520135) (lf 132507057873101) (lf 9664225296)) (node (lf 58827026571307) (lf 114363102478534) (lf 1761463) (lf 138549069316126))) (node (node (node (lf 9961593097067841011718) (lf 16107724912) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 63225878470707) (lf 14832853195) (lf 3473723)) (node (lf 10671595667) (lf 103916399665309) (lf 1612345848116068390) (lf 3441003)) (node (lf 1466531) (lf 14027399305) (lf 62129454063665) (lf 95667712540696)) (node (lf 6862972516324592599178) (lf 101553901283135817486237712) (lf 139104597410012) (lf 1335397)))) (node (node (node (node (lf 2617434119) (lf 15369355310) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 102158438002440724053245970) (lf 3514795)) (node (node (lf 1237139) (lf 133055269191766) (lf 1237139) (lf 1237139)) (lf 12148170901) (lf 121510733389981) (lf 3293511)) (node (lf 981886983818330250) (lf 1728707) (lf 132506789404841) (lf 3424633)) (node (lf 88859811084653856798556166) (lf 8043708269824413548682) (lf 1666395641519685682) (lf 102265050841116))) (node (node (node (lf 900812294652559497) (lf 131953610063926) (lf 900812294652559497) (lf 900812294652559497)) (lf 3288719401) (lf 16443416787) (lf 3178789)) (node (node (lf 30238650327047) (lf 16912449637) (lf 30238650327047) (lf 30238650327047)) (lf 101717107974297) (lf 6241787937) (lf 3490135)) (node (lf 1318945) (lf 56630687899719) (lf 129758144512170) (lf 3441023)) (node (lf 11879653543) (lf 15906513101) (lf 112434676543674628493180980) (lf 102265185058846))) (node (node (node (lf 3154255883) (lf 13826023502) (lf 3154255883) (lf 3154255883)) (lf 132503030833297) (lf 972895731106496662) (lf 3162419)) (node (lf 118208171532435) (lf 1548349) (lf 860261) (lf 3228003)) (node (lf 88521357631633) (lf 8486430125394151096454) (lf 139104396091597) (lf 119856431841296)) (node (lf 58827026554891) (lf 13893189830) (lf 3080308) (lf 12215148598))) (node (node (node (lf 5436219409) (lf 16913031292) (lf 5436219409) (lf 5436219409)) (lf 92487031319405306755432466) (lf 6241869909) (lf 3350935)) (node (lf 12550643859) (lf 139100906021021) (lf 128108608413863) (lf 3309933)) (node (lf 1417379) (lf 8560262142083443769480) (lf 1657386792259289136) (lf 13087473688)) (node (lf 1417261) (lf 114912858284177) (lf 1139544861982818492) (lf 15704342563))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235e12882470ea1 0xfac46cc4af07a1 0xc4c18c84f291b7 0x5ac0b884f491bb) (w 0x23861b9833691bf 0xf6a471c3e107b5 0x15fa472c3df06d6 0x18c3b248e791ae)) (q (w 0x23ae39d86e491d3 0x1a0231ac73b0c69 0xfec1ed48ed8e76 0x1a2e310868a91df) (w 0x1c8438f48f1861e 0x177447ac68511e7 0x1c1a47cc30f11ef 0x23ee38f87078e42))) (q (q (w 0xcda47ec37507b9 0x1c8436a48ff88c6 0x177c26389018e3e 0x53425884c69207) (w 0x241e28685da920b 0x180a484c6350da1 0x1c72485c6230e72 0x1c7c2ef490d8e76)) (q (w 0x1cec39c490f8c36 0x244e30186d11223 0x23ac38e4915898e 0x246639d8670922f) (w 0x246e46283f50ec9 0x5ec34b86cf0c89 0x1874375491d864a 0x1c72490c4f9123f)))) (q (q (q (w 0x241c30189119222 0x249638e85dc9247 0x11ea486c90d0cc9 0xc8429e49278732) (w 0xce41ef4929863a 0x24b61ad83de9257 0xed4470492f802a 0x24ce1da83dc9263)) (q (w 0x1ce449ac73b0e09 0xcda49bc6030afe 0x177a49cc3fb07fe 0xddc017493b9202) (w 0x24fe310863c927b 0x1544349871b0df9 0x7c411b4551864a 0x250e0cd822c9283))) (q (q (w 0xc3a4a2c3e107b9 0x12143d84947848e 0x1d0c30149499156 0x180c31087449297) (w 0x4ea4a7c63d129b 0x12b40a689518186 0x255617287b092a7 0x4f24abc33907b9)) (q (w 0x7c43df4959813e 0x34409e495b8f76 0x12ac256889292bb 0x239e28688e692bf) (w 0x258625584b10f91 0x524b1c13f098d 0x229a4b2c1770516 0x197a4b3c89306b2))))) (q (q (q (q (w 0x13fc293465f8e52 0xb9c184496986de 0x15e449a86e492d7 0x25b612b8232926b) (w 0x25be10882150bf1 0x161a4b8c9190d01 0xe643d749738aaa 0x14f24bac7a70f46)) (q (w 0x1cc436949778aaa 0x35409e49798e5e 0x218c3f8801492f7 0x25fe311872c92fb) (w 0x1b5a4c0c2c101d5 0x261634489838db2 0x1ab24c3c70b0d55 0x186c33446ad8db2))) (q (q (w 0x1cbc39886828cd3 0x40408280149313 0x1b0639d86c09317 0x187c33c498d8da2) (w 0x26463988672931f 0x21324c7c98f0d91 0x264e42387e31316 0x265643387f50029)) (q (w 0x264c08380ff0206 0x203443f80149327 0x211c3f18014932f 0x266e07b80f91333) (w 0x19ba4cec73f0c05 0x118447f494d929a 0x267e4c2830c91ff 0x46a32cc61d0cb1)))) (q (q (q (w 0x45a08dc11d0016 0x5208bc00f0026 0x1fe619b811d8ff2 0x42c4d0c10f0029) (w 0xc7418f847a9347 0x269e25588a4934b 0x19924d4c4ab115d 0x23d42ef49ab8e76)) (q (w 0x26be4d58680935b 0x26c627484eb0bed 0x18e44d9c7210d79 0x26de39d86b8936b) (w 0x19a431c49b98e3a 0x20bc3ef80149377 0x26fe3858740937b 0xcda32dc6210cb5))) (q (q (w 0x26dc36849c1893a 0x2716398872e9387 0x198230fc61f0c75 0x1846321827f0c22) (w 0x18ee44b87f1031d 0x17e24e3c68f0649 0x63a4e4c4e909d6 0x191a406c8c1101a)) (q (w 0x212a30bc17b0c2e 0x4244ca4647895a 0x8c24e5c111021a 0x42400a49cd83e2) (w 0x39409e49cf821a 0xb3c4c8866693a3 0x24ee49d84c893a7 0x1b0a4eac73b0d4d)))))) (q (q (q (q (q (w 0x1aee35d86c38e62 0x11ea4ebc31b06c1 0x6ac11b49d98736 0x231c20b88a693b7) (w 0xb9c17287b493bb 0xc34476873893bf 0x278e17989e18c06 0x279642982e50f59)) (q (w 0x279e3d982e510b1 0x524f4c50d09ed 0x524f5c7db102a 0x1f1a4f6c85f0fda) (w 0x1f3a4f7c4ad0962 0x13343e849f18962 0x12c44fac7d513e7 0x27e625887cc93ef))) (q (q (w 0x8ca4fdc4b10f71 0x5cc0d949fd83de 0x16241ba85268367 0x1b643a149ff8b1a) (w 0xcc419a84648e87 0xdcc1bc858e8663 0x280630e8708866b 0x280e1fe851d06fd)) (q (w 0x281627483bf0ad9 0x281e19783330815 0x15e447dc8fb0bc1 0x34406589a09413) (w 0xd741ee4a0b827a 0x283e0ee82d0941b 0x6141624a1185d2 0x91418742c5858e)))) (q (q (q (w 0x284e11c8234858f 0x285616e80a1051d 0xf7250bc7210e25 0x23b43794a1986b6) (w 0x62416148ed8616 0x71c1314a1b8306 0x287e1ad802e943b 0x26262f789890615)) (q (w 0x15e2510c49505e6 0x1f4c38285470a1a 0xcdc38783fd0c46 0xf8420684230b36) (w 0xd6c06c83dd08be 0x23fc2e787d50b66 0x5545104a238f86 0x9dc08387be9443))) (q (q (w 0x1c74311870f0b3a 0x16cc2eb87bd0bbe 0x258425885cf0faa 0x25fc3874a2593de) (w 0x9dc174859d0bde 0xf840a7893a8e1f 0xd6c51183dd0ee2 0x1f542d984af0f8a)) (q (w 0x24ee24a84b10b9e 0xcac4d280fd0951 0x125438744a98652 0x25fe0e6837e8e1f) (w 0x288e07180df0029 0x231a2b5c4e90ad5 0x227a513c5d30b9e 0x289e51388990b9a))))) (q (q (q (q (w 0x28262a3850d1411 0x4f404f80e31341 0x28a60f482329343 0xc2a515c3811255) (w 0x25c41674a2d8d02 0x282c3c14a2f8616 0x28c63f8813f02b2 0x18fc519c7290c09)) (q (w 0x77c51ac17b0002 0x16d42ef4a3783ae 0x28ee39887109473 0x289c51ec5b31141) (w 0x29062d987d6947f 0x290e41985d1113d 0x290c2eb85cf1081 0x181c30280009487))) (q (q (w 0x291e1b589d6948b 0x292607080dd0029 0x17bc525c90f0e65 0x1b9a51fc8a1147e) (w 0xf842644a4d9322 0x15142a3889d0b1a 0x293e368872d0be2 0x293c32b82390459)) (q (w 0x19c433986230c32 0x293e0ee819b05a2 0x2912528c02b07b9 0x5ec092863f014a) (w 0x8f4120807d00be 0x16cc2cf405f845a 0xadc48685e080fb 0xf7c52383da814b)))) (q (q (q (w 0x8f610781fa824b 0x2882120c10f1491 0xabc521890d8b66 0xc40de4a47895a) (w 0x324326875d0a2a 0x18ac30d808702f6 0x1a1415b83dd0c7e 0x64401686070c16)) (q (w 0x1814304830b0472 0x20640008233046e 0x7740ec81e1144e 0x9dc137827503a6) (w 0x199433882cf05a2 0x5c3f78861112a 0x188c51640319066 0xb9c09b813d0062))) (q (q (w 0x8dc11e82348063 0x28fc5278819037b 0x291c41980310052 0x191c3d282e7092a) (w 0x44408580fd002a 0x22843f8889b021e 0x12b451884af1102 0xc64af89ef0952)) (q (w 0x8f6513819b1031 0x18160b98175046d 0x25c416841bd837a 0x18ae173830b0c17) (w 0x18ac42c890d0f3d 0xb9447685348c57 0x23543da885b099a 0x174c31588cf1192))))))) (q (q (q (q (q (q (w 0x74c315c0310b9e 0x8cc04381668c9b 0xf7c1ee83810c9a 0x42c07e801506b6) (w 0x268409f810f0222 0x193625480310c0a 0x1c3a4b8c1730361 0x1e643f184cd0b66)) (q (w 0x20043ef87fd1012 0xfa387c997002a 0xdde4b88a1f06ee 0x28c64108a091049) (w 0x7744298a0910ad 0x24343d74a099462 0x174c3158a09119a 0x18aa504c0310b9e))) (q (q (w 0x233c42d882903ba 0xe041f084011412 0xf7c1ee813f02ce 0x1c3c003835b1342) (w 0x43c088810b01fa 0xc42e785d30bae 0x2302315c64d0952 0x23fc3d588bd121a)) (q (w 0xf7c1c8847908be 0x42c07e870f06b6 0x18ac06a810f0222 0xc42e785d30bae) (w 0x28843d1462b8952 0x223a326c5b3095e 0x12bc418470f895e 0x243625788909183)))) (q (q (q (w 0x3f42e7864d0e1d 0x18ae018862b121a 0x193625584af1105 0x1c4c30d8675059d) (w 0x213413b82e70b3a 0x16cc51087a701f6 0x20d445388ad099a 0x174c2eb84ab1152)) (q (w 0xc431589a90b9e 0x53c36a84c88c57 0x1c7c3ca861b092a 0x23fc3b885df144a) (w 0xf7c1ee839107c2 0x1f144fc896108ae 0x1f542d987c3095e 0x17ba22bc5cf0962))) (q (q (w 0xb743ca82df092a 0x9b413b87bf020e 0x8dc3dd4a098962 0x117a512c1910336) (w 0xae427c80b10672 0x186451286670dce 0x1ef4504859d0e22 0x12c43ea85b30bae)) (q (w 0xba43df46e78b9e 0x542f787950226 0xd6c027847d1316 0x14d41c083df08f6) (w 0x1bdc39986e703a6 0x174c4f889fb12c2 0x16cc3e184af0f8a 0x115c2e784b10faa))))) (q (q (q (q (w 0xf7c1c8893a88af 0x45400a879506b6 0x9dc3df8113020e 0x115c30d87130b3a) (w 0x27c44fd89f912c2 0x1ef425787c50ba6 0x1f542d987c30bae 0x1f4a22bc5cf0962)) (q (w 0x1bdc1fe852f0a8e 0xe041c8861b066e 0x166c1ef83dd0e26 0x115c20684590846) (w 0x1f443e187d50b66 0x12bc25887c50fae 0x25844fc89f113ee 0xc42e985cf0c56))) (q (q (w 0x115e1fe83368063 0x19ea315c27705a5 0x1cdc31586218c42 0x11f408985eb0f7e) (w 0x11641ad847b002a 0x15140e9804f07be 0x1f5429e85430b66 0x173c1cc84d90f7a)) (q (w 0x1f5c3e185d70ba6 0x25844fc89fb0f8a 0x12c4257803113de 0x14f42a285f08cf7) (w 0x1e9426c849505d2 0xd6c1ae88971142 0x17ba373c4ad07be 0x125417486f78b66)))) (q (q (q (w 0x1b9c388c90d0f46 0x12a408580fd002a 0x164c33d84af0062 0x3dc17487a68dcf) (w 0x16cc2a289950bda 0x13641ef853d06b6 0x26a432688670ba6 0xc4373895f134e)) (q (w 0x1b9e2c9867b0956 0x24ee24a82e90bdd 0x26a4504c5b30bbd 0x289633886230e3a) (w 0x28941cc80fd0e21 0x12bc018804f0dce 0x188c39681750cf6 0x1b9e0e9862b0ce2))) (q (q (w 0x12b44af81111095 0xe6449647118cf6 0x42c4248015144b 0xc42548111009e) (w 0x1b9c388867b095e 0x28843d3471182ea 0x288625585b301f6 0x1b9c38889a9109a)) (q (w 0x20d2373c67b0956 0x24ba388c95f0bae 0x24be1cc804f0216 0x28c60ba85d71062) (w 0x228407e8a470f49 0x19ec2548a311066 0x1b9c38884ad095e 0x1322373c0310956)))))) (q (q (q (q (q (w 0x4f4311813f0da2 0xb4401583e10ce2 0x125417483df07b6 0x3f4323897d0f4a) (w 0xe64088804f0216 0x12bc01888a11102 0x28c625681d30cf6 0x28c42e7892f111d)) (q (w 0x19ec25780310952 0x22b2497c6e702ea 0x24bc518c95f0b9e 0x150a373c4ab0dce) (w 0x22f4404839909b2 0x66c27c492f911e 0x8dc3728819147f 0x1cb419c802d0c46))) (q (q (w 0x25f417485f107be 0x43c23e86470f4a 0x11ec088810b01fa 0x150426585ab0a8a) (w 0x228444083990a86 0x28c4254892f0b9e 0xc45138a4309da 0x19ec25684af0956)) (q (w 0x14041ef46e58dce 0x22041cc854309b2 0x12bc01888970fe2 0x1b942c986e7095a) (w 0x1362497c67b0952 0x1cb2513c17909ca 0xba449d82cf1232 0x3f442487a304ee)))) (q (q (q (w 0x230448685b30222 0x174c51385430732 0xc4254892f0bae 0x164c373867b095e) (w 0xb9c16744a98dca 0x9dc39686230ce2 0x24362558a21109a 0x2434497c2e70bd9)) (q (w 0x12ac2d98a21109a 0x24ee24a85ea921b 0x136429f85451219 0x219c3fa87110ba6) (w 0x12a44af89a71352 0x19ec37386e50b26 0x19aa018c0310956 0xe741ef44a98c3a))) (q (q (w 0x13c02885428cf7 0x1b9e0e982d08dcb 0x1022486c39907bd 0x26a62c4858d06ea) (w 0xe64510c4ad1101 0x14fa523c4af12be 0x18743434a498aaa 0x294e2c788aa949f)) (q (w 0x295625784b10f89 0x17da52bc9610732 0x74c11b4a598b62 0x19c415982d30322) (w 0xb411a46718cca 0x29761728a2e94b7 0x297e2fe8447094d 0x287a530c1f10465))))) (q (q (q (q (w 0x63a50fc1bf0392 0xb7450f855d05f2 0x298e0f88a610a7e 0x17e2384ca4f0e11) (w 0x288c09e4a4f94be 0x1fb41cc87f494bf 0x12ac2578a5f14cb 0x295c18e8a4700a2)) (q (w 0x29a616f85fa94cf 0x19cc2ef82cf0b62 0x199c31186190e3a 0x9dc52e4a6b8cca) (w 0x29b642487a314bb 0x2304387811101fa 0x291c2e785d70c9a 0x295c533813f095e))) (q (q (w 0x188c340830e94df 0x7c442682770ce2 0x206c11a82370472 0x4fc25581910336) (w 0x29c647d857e8ce3 0xf841fa850b14a5 0x1b4438e84c90bc2 0x1994535862308fa)) (q (w 0x294e25582770566 0x24f420581d31491 0xf740d8822d010e 0x298c1ad8a1f1036) (w 0x9b413b884d1396 0x188c32a86650566 0x175c11c830f0d02 0xe4c09f85cf144e)))) (q (q (q (w 0x174c4538671134e 0x288c53387111462 0x1442578a65063a 0x12ac0188a4714ae) (w 0x17da0d8ca6f0732 0x10fc50386558aaa 0x23fc22f8433087a 0x3ec1ad816707ba)) (q (w 0x59e2e789cb0212 0x1d7c0b38a531099 0x19c44d38393027e 0x1c4451885d3114e) (w 0x299418e8a2314ce 0x291c52b8051095e 0x29bc1cc84ab0062 0x91c53841678362))) (q (q (w 0xf8420088ab0a1a 0x29841ad881b07ba 0x1e9c52e884d1396 0x229c0d8816702be) (w 0x29bc1cc87111462 0x4fc52384ab0ba6 0x1dc20b3ca5714ce 0x12c43de41b18962)) (q (w 0x150c0ba89a08ce3 0x287e2e785d3144e 0x1362523c2770b41 0x1362529c5d10baa) (w 0x297a52bc1790642 0x213252fc175009e 0x272c531c7a714ba 0xd6c1a6840b02be)))))))) (q (q (q (q (q (q (q (w 0x297c09f83df07b6 0x12ac43387111462 0x15542a1864d12c2 0x173c52b853d0ab6) (w 0x59c4d3895f0ba6 0x296c0fb4a5f8062 0x42c0878111002a 0x15542ad840b010e)) (q (w 0x150c29e81750aba 0xf7c1ed836b0636 0x270624c89c094cb 0x17642d58a6788f6) (w 0x5e42728a530a02 0xf6c1b5831b14ca 0x12743fc4a6587be 0x11ec087810b0932))) (q (q (w 0xdac532845906b6 0xc41ef83db0636 0x268a3fcca5f02ce 0x12bc42f4a6586aa) (w 0x3f42578a6c94df 0x173c460870f0222 0x1fe409f8a5f0bae 0x28862578a2094db)) (q (w 0xcda3fcc7f914da 0x11641a6847b0932 0x156c52a83df0636 0x174c2e78a570a7a) (w 0x1fe452bc9ef13f2 0x1fe652f81670062 0x297c0b38a570061 0xac256897c94af)))) (q (q (q (w 0x287c5104a6d88ba 0x42c53683df14de 0x59c52b813d021e 0x1f0a0b3c7f914be) (w 0x1fe64fd80150962 0x287e0c485cb12dd 0x6244b784430b95 0x44c04f81fb08be)) (q (w 0x17ea52bc42d0b9e 0x285616e8a150542 0x17f450a821503f1 0x29662a28a58942b) (w 0xf7a52fca1f03f1 0x15a2539c45908f2 0x172c19b85f707fa 0x112406c80ae94eb))) (q (q (w 0x12c43dd40af88be 0x14bc0ab88ec8893 0x6c425887d10e96 0x15a420080af11fe) (w 0x27c44fb85f70a8a 0xe4453a83810ba6 0xd6c1ee896107be 0x27e452a85cf0012)) (q (w 0x2be4f7803102ce 0x142c0e882390611 0x187434086eb09ea 0xb14332866b0c46) (w 0x3640148023056e 0x2bc221845f0162 0xf741c8847714ea 0x1fe4004835b07be))))) (q (q (q (q (w 0xbe417e818f0226 0x173c4fb82df05fe 0x11242eb86710336 0x295453985d313e2) (w 0x27bc4b089f913f6 0x17ea011c03102ce 0x13242ef847d0b62 0x1fe2057c6d10e3a)) (q (w 0xf740d8c35b0226 0x74652a896113de 0x25844f781b107bd 0x11dc50a41b194aa) (w 0x173c2eb80230362 0x59c4f7896113f6 0x8e4b081150062 0x11641a689c113b1))) (q (q (w 0x6c6007839b07be 0x11ec18d834d1381 0x12c43e842c587be 0x19ae38586f88993) (w 0x18ac29a88ed8cee 0x1f543df89d983ba 0xc416283810962 0x27dc52a89f912c2)) (q (w 0x19c42e785d313e2 0x59c26489ef0bae 0x29d2011c0230892 0x24f44b88183030a) (w 0x1fe41c88473066e 0x10b421183df07ba 0x8c18f845b08b2 0x173c2e985d702ce)))) (q (q (q (w 0x25844fc8a550362 0x17da011c03113de 0x15a422dc5fd0552 0x132619b83fd14ea) (w 0x172c119821b0bed 0xf742648189143e 0x116421184730993 0x11ce1c8831d0b9e)) (q (w 0x173c19b834d0991 0x85410d8232869b 0x84410b82328993 0x24f626485fd0ce3) (w 0xa40de82d9046d 0x110c22f809f0ff2 0x6c40b385fd0bee 0xc44f789f914aa))) (q (q (w 0x117a4b8c9610046 0xb6401485fb0886 0x8d452b81fb0ff2 0x25c42b485830466) (w 0x11cc0d889fb07a6 0xc744b08391069a 0x59c4f789f914aa 0xd360188023127a)) (q (w 0x6d4239c1bf0465 0x7441ad81bd03f6 0x27ec49e834d07ba 0x8c0d885d30bae) (w 0x27bc4b089f914aa 0x6d2011c03102ce 0x8cc11b81bf0052 0x258423b802283a3)))))) (q (q (q (q (q (w 0xf7c22c82c48047 0x25844fc8a550046 0xb12011c03113de 0xc6c087810b023a) (w 0x1fd21a6c35b08b2 0x29743d347f58956 0x8c4ca80f70ff3 0x28c44268711027e)) (q (w 0x3e43fc49618956 0x1c44518884d12c2 0x273c09e813f0956 0xc6c011845d0fea) (w 0x1c46027823688bb 0x12a437547f5837a 0x1172254c4f90566 0x8c018835b069a))) (q (q (w 0x221c5328336869b 0x126424e84af0fda 0xc41a6864d08f6 0xd3622c831b0046) (w 0x17f42fb82a90b95 0x11dc199845d8772 0xc432683a1110e 0x1fb602885cf02ce)) (q (w 0xe8c19983b708b9 0x173c0b38031134e 0x13e4526862a88bb 0x1f8c266819b03ba) (w 0x1ff440486050fb6 0x272c00a88010fbe 0x12ac25787ed06b6 0x173c2e985d702ce)))) (q (q (q (w 0x14422e810b0672 0xd36011831b069a 0x19dc3fcc277059d 0x1be4119861d1022) (w 0x15a429781fb0b06 0x17dc16f8545043a 0x117c49884430bf6 0x4440b3800701c6)) (q (w 0xe4401889b10046 0x11e425787ed07ba 0xe04028845d08ee 0x18144f54961869a) (w 0x42c4b08971802a 0x2586011805108ba 0x16dc04b8a3700bd 0x199c2ef82b70566))) (q (q (w 0x6dc318871d0cae 0x1d541bb86230c32 0x14bc20086f30dea 0xb7c2a2821d0ad2) (w 0x110c3bd85fb0bee 0x5c22f88ff1262 0x268400a8a23027e 0x1e7c3f0884f108a)) (q (w 0x88c0cd89d90fc6 0x174c2eb816712c2 0x8c07e810b0222 0xf741c880311362) (w 0x11dc23c84af0fda 0xd341c0805108ba 0x66c119882280bf 0x15a415981fb0b06))))) (q (q (q (q (w 0x17ec2fb8a6b043a 0x9dc22f89310886 0x20041bbc8551446 0x8c088816700be) (w 0xf741c880311362 0x11dc23c84af0fda 0x17e1a6805108ba 0x230c42989d912c1)) (q (w 0xe042e9816700be 0x8c028845d0222 0x1be40ee853280bf 0x19dc119861d1042) (w 0x15a416781fb0b06 0x17dc16f8545043a 0x117c49884430bf6 0x1ff44298a2304ee))) (q (q (w 0x4442e98167099a 0xe4401889b10046 0x11e425787ed07ba 0xe04028845d08ee) (w 0x230a02fc05f069a 0x59c02f880106ee 0x26c401181110ba6 0x1fb41ee83910062)) (q (w 0x117423b8479095e 0xb4202fc34d00a2 0x209c0ee853311da 0x15a40fd85830466) (w 0x17dc16f8545043a 0x117c49884430bf6 0x233440488591446 0x8c08885cf02ce)))) (q (q (q (w 0xf741c880311362 0x11dc23c84af0fda 0xd341c0805108ba 0x203c33b8a0e86ef) (w 0x160c37c82330c3a 0x8742b4852f03f6 0x17ec2fb82df0a8a 0x133422f89310886)) (q (w 0x1f7c41d882b1446 0xf741bb805f107a 0x26c425787ed0722 0x1174088847708f2) (w 0x8c0b3803100a2 0xe041a685d30bae 0xdde39886f480bf 0x5ea22ec4af13d9))) (q (q (w 0x18fc2db851503b2 0x181c2ef85e10c56 0x186434d871d0ce6 0x199433383470c46) (w 0xbc0c882b30952 0x127419b836306f6 0x112c23d845f0882 0x221442e87eb002e)) (q (w 0x12bc44484cd110e 0xdee13b83df0ba6 0x186c33a82e5059d 0xdec20685a10e26) (w 0x21243d184cd04ee 0xc4257888b1112 0x175c46085d302ce 0x3f408885cf0e1e))))))) (q (q (q (q (q (q (w 0x43c085845d01c6 0x17c1ef864d0046 0xf7c537405f869a 0x17e1a6805f063a) (w 0x19cc30c86670565 0x109c23d434d85a6 0x16942fb437b8932 0xcdc24e83bf08f6)) (q (w 0x7741a6445d86f6 0x1fd444c88190336 0x191c016835d04ee 0x42c087811112fa) (w 0x227c0b3889b0046 0xc6c1b5889708ba 0x257c51083db07be 0x14c21a6c05f0062))) (q (q (w 0x20640ee82d111da 0xb7c2a287f5099a 0x17ec2fb802d1132 0x10fc4be86470baa) (w 0x10c408781111066 0x270423d810b069a 0x226c44b845d113e 0x257c01181670062)) (q (w 0xf7c1ed836b0636 0xd36256805f1442 0x187433b82e505a1 0xa74146445d8df2) (w 0x12a62e885fb0b5e 0x14ca303c43f0861 0xff41ee445d88ba 0x18762c185688c37)))) (q (q (q (w 0x18ae06880cb0029 0x17c4af81110045 0x9dc0de823c8c9b 0x8f615b82b50322) (w 0x29b41ee83e1015d 0x257c510839b0062 0x1994311805f069a 0x17c011895f0216)) (q (w 0xb7c33982d0815f 0x8f433380af0c32 0x53c0de881903ba 0x3f400a87a50052) (w 0x18ac41987830216 0xc7401180b10482 0x257c510834d0736 0x12b43f881671136))) (q (q (w 0x2be02f864d0c8e 0x14cc16f85450bf9 0x8f637a867305a2 0xf740c7861d08b5) (w 0x24f4119802d0346 0x74c0ee88190fea 0x9063f888971136 0x4fc311c2df0615)) (q (w 0x8f430c8683027a 0x1fc408580150482 0x28841c8831d0736 0x8c057895f08ee) (w 0x12b444d864d0c8e 0xd341c0816700be 0x151422e40af8062 0x1e9412080af0bfa))))) (q (q (q (q (w 0x42c07e8477002a 0x226c3f8864d0c8e 0xe041c8839b095a 0x257c510834d063a) (w 0x8c0b3803100be 0xc631082cc8047 0x14ba02fc51d0b0d 0x15142c340af8a8a)) (q (w 0x8f622385fc82cf 0x90634787290d61 0xe3434787290d45 0x16cc448434d864a) (w 0x1866285850888bb 0x18ae41282450ed1 0x18aa323c223048e 0x151c2f8462b91ae))) (q (q (w 0x195e2a3857c8c9b 0xf7a332c7210dd1 0xb41eb467386b2 0x19de0c4826a8ceb) (w 0x161c2c681cb0a4d 0x1a8e21e83368d07 0x99e134818304cd 0x14ca134c05107b5)) (q (w 0xdb41ee46b18cd6 0x1bd618d83de8de7 0x1be63bf87750029 0x1a3a37ac31d0de9) (w 0x1c3e19280011466 0x1c4e13782751469 0x17da0bec17d0029 0x12e440c47758886)))) (q (q (q (w 0x66c44c47df902e 0x2064259881a8fc7 0x135e27284d68fdb 0x1c323f8c99f0985) (w 0x18c3a9470d8db2 0x23062fd8828910f 0xb42308c61102f5 0x141451348d785d2)) (q (w 0x180c48885de8a0b 0x130a488c5b311db 0x1b0c39e49319226 0x2586301846b12bf) (w 0x13662e785d309b1 0x267e1c183890e1d 0xe824d0c21d0bed 0xc2a1d0c47b00a2))) (q (q (w 0x26b418549a785e6 0x273e2a3852e935b 0xf601383710079 0x276620c840f0e1d) (w 0x8e44f7c50b0b1d 0x27de18785e113e3 0xb724fcc38708dd 0x131a4fdc2a10552)) (q (w 0x120c2374a159212 0x11ce2398236943f 0x130a510c38107b5 0x14f2511c46d131a) (w 0x28ce1c98a318ab6 0x1b5a526c1610279 0xfc42bc470d8e1a 0x253415a4a558a1e)))))) (q (q (q (q (q (w 0x295e4a7813a929b 0x4ea52ec9bb0569 0xfac2bc4a15942a 0x29ae1f384c694cb) (w 0x155426383eb1049 0x120c39d88290da2 0x29b630189310e72 0x13ca537c1430f35)) (q (w 0x1afa539c6e109a6 0x114c3a1c6030e86 0x29de39e860294eb 0x1e6a53cc4951261) (w 0x120c242882905fe 0x230624188c114f7 0x29f6397873114ed 0x120c4984a7f8bd6))) (q (q (w 0x230623e88c09503 0x1cbe39787310e79 0x130a34cc6990649 0x1cf623e849b14de) (w 0x1eec537c0c314e9 0x2a0e265854294eb 0x13cc30189bf0dd5 0x2a0a375c8250a1a)) (q (w 0x245c2f049bf842a 0x2094541c50d09e6 0x24d42794a859042 0x173c1b083de926b) (w 0xfac49a4a87902a 0x1b6435f4a898a1a 0x180c39785f09517 0x1af405884528e5f)))) (q (q (q (w 0x1cfc09f8721027a 0x1eec25a860314da 0x17444078a6d94de 0xd045364a8d896a) (w 0x2a32547c4b514db 0x1d12546c8190682 0x180c1698a918c42 0x205c2e78a8c9527)) (q (w 0x2a1e410881b150e 0x30c39e89090275 0x173c40c85d1101e 0x1eec3cd84490286) (w 0x2a1c4d1847b1316 0x17aa224c8150fb6 0x1514241873d9496 0x206c2e088290b62))) (q (q (w 0x1f6c05080149317 0x1c742f04a4b902a 0x2a362868a879216 0x292c1ce8a6d102d) (w 0x173c40c85d1101e 0x173c3f6881b1042 0x112429b898b0b5e 0x19be346866e94db)) (q (w 0x29d254ac0b71299 0x206440a87db1346 0xe6440b83410fbe 0x173c407881914da) (w 0x112641084490ba2 0x268e19c83e107a9 0x1302536c1591261 0xf6c1f08a759226))))) (q (q (q (q (w 0xf7c19c8934952f 0x24d628683db07c2 0x24d440b83411511 0xf6c40b4935904a) (w 0x1cb449d879a9513 0x1ce43dd873b01fa 0x20a42a2860314de 0x1f7c41088190682)) (q (w 0x262c23d8399102e 0x203c2d885c1088e 0x130249dc5cf0ba2 0x2a22386c5790e1a) (w 0x230438683e107d6 0x132c2a1821503ee 0x1f6c41289350a1a 0x262e00188210a8a))) (q (q (w 0x208454b8a8f102d 0x20a424185d1101e 0x24ec3f6898b0aaa 0x206c22485cf1032) (w 0x230425488289317 0x12a63ed847d0906 0x1eea544c95d0eed 0x1a344ae863d12a6)) (q (w 0x2a543a2813f0eee 0x9b425486031262 0x144c585370b5e 0x24ec40c85d1101e) (w 0x173c3f6881b0892 0x24d44df856c8953 0x24d64108545103e 0x16b42a182db03ed)))) (q (q (q (w 0xba416e88108b5b 0x1cd42f8495385be 0x1cba39ac6d70db2 0x16b42d7853912a6) (w 0x1e6c01189350ab2 0xdec23e849b1052 0xccc2a287db08f6 0x24ec2e788190006)) (q (w 0x282a1bdc4a90892 0xf441f6875102c2 0x1ddc3a0870b0d56 0x29bc54a86030f76) (w 0x206440788150fb6 0x1f7c13683410893 0x14dc1cc85af102e 0x24ec254837b0702))) (q (q (w 0x20842e885cf1032 0x19bc15c437b8b9a 0x14de1f5857c8953 0x143424183eb0e19) (w 0x1fb41ed881b102e 0x151441085cf08f6 0x20941df83c30772 0xcdc2ad88290aae)) (q (w 0x173440f881506f6 0x1c84362846c86f7 0x205c1a0844f0d7a 0x1b74394868e8a73) (w 0xfa42dd84d3064a 0x1bb42bc890709e6 0x1cec36c87050e3a 0x143422786b90d7e))))))))) (q (q (q (q (q (q (q (q (w 0x143427943e98682 0x1af438385788b5b 0xd041f4844f07ca 0x25ec3bb43e58a1a) (w 0x4fc0a681590f76 0x1a3e349832487d3 0xf92349c39d07b5 0xf6c41488170fbe)) (q (w 0x204c1dc855b077e 0x1514295881d0fb2 0xf9641288191042 0x1afe4108a8d1049) (w 0xf9419b84270fda 0x10342c98815103e 0xf962e785cd06f6 0xd861b0867b0029))) (q (q (w 0x130423583e11441 0x1cec39086d10d8a 0x288a33dc6b90d7a 0x1ddc3dd895d027e) (w 0x19ec22880b70186 0x203c40a87db06c2 0x120c29c84831032 0x206c3f688191042)) (q (w 0x20a419b8429084e 0x173c1f285550aae 0xdec20685cd0ba2 0x24c21b0c815103e) (w 0x1b3c539437b8286 0x44ec86130a1e 0x114c1c484190032 0x1a9c35c88db089e)))) (q (q (q (w 0x1b4436c873b0dda 0xd0425684c10dae 0xce41ec438987d6 0x114c4e184c087b3) (w 0x10a634b832487cb 0x130a29cc20b0aa1 0x1d04301467b8286 0x1064207899e8d2f)) (q (w 0xf442278513003e 0x1a9c35c84f309f2 0x1b4436c873b0dda 0xd0426083e50dae) (w 0x1084120832487cb 0x1ae636c86c88483 0xad2364ca910c05 0x1bac41046ed8186))) (q (q (w 0x1b444a284c08dd7 0x180c19c87390e76 0x17da383c4830dd6 0x534498470d8932) (w 0x14c1cf472f8906 0x4f23edc53f0a7a 0x1b1450f47df81a6 0x1b2636482ce8d8b)) (q (w 0x1fb62f088f50615 0x26428983e30481 0x114c22784f307a2 0x1c2c35e86e90d56) (w 0xd0439f87410e42 0x1aae2fb88288483 0xf9435ec47d0906 0xf9640e87d91026))))) (q (q (q (q (w 0x1e6a374c0c3101d 0x17dc23e84a306f6 0x13121bdc72f1052 0x257c236470b9226) (w 0x132c1f2472f8c06 0x205c3ed83eb0e7f 0xdea3a0c467102a 0x2a54544437b86c2)) (q (w 0x16bc029826d1496 0x4fc265853f0a7a 0x17444078a810e0e 0x206419988250e82) (w 0x1eec1b088210b9e 0x5543f6437b86f6 0x17dc25182df0f36 0x14341bd88290bf2))) (q (q (w 0xdee4108361104a 0x205440b873f0fb5 0x142c2c4473f88ce 0xc3c2f082390e83) (w 0x120c53a47ed82b6 0x207c1b0868307c2 0x1c943f6493586f6 0x130436b86d90d12)) (q (w 0x24d441485f708fa 0xf8439f84010ea2 0xd8440f837b0d06 0x173c19988191042) (w 0x1cfe1a086ea86f7 0x1fb641085cf1032 0x16bc1c0826d0891 0x1fb426584498a7a)))) (q (q (q (w 0x20842e788190682 0x11f454b47ed8ba2 0x1fb440b89270732 0x1fb61bd881b06c2) (w 0x1b4423d847d0981 0x1ce4120873b0702 0x207440984cb0c06 0x206440d84350b26)) (q (w 0x206c2e884490b9e 0x20842e788190682 0x44446b88108483 0x19e431e89510f76) (w 0x1b5c36d86d90d1a 0x13043cd81d302a6 0x11f424d85410ea2 0x205c49383990802))) (q (q (w 0xf8438688290482 0xdec40d87ed0d06 0x17444078361103e 0x20a2120c5cf1032) (w 0xef426585f70e0e 0x205c1c983db0a7a 0x1f6440986bd0712 0xe9c40c852b103a)) (q (w 0x205a1bdc821104a 0x132c1de83db0e7e 0x206c1ca853d08f6 0xdee40c882106f6) (w 0x11ec26583e51035 0xed41de88170a7a 0xdec34183e107f2 0x205440f8241066e)))))) (q (q (q (q (q (w 0x206441083610b26 0xd041e842418b9e 0xe261a088da86f7 0x206c2e086c51051) (w 0x205c1c98399066e 0x1c7c39086a90712 0x16c440a881f120e 0x125426043a78702)) (q (w 0x1cec07e86d10f36 0xf4453786a70f76 0x205440b839f0682 0x243c36243e58702) (w 0x20a41f283991036 0xf841da83370b82 0xe041d388250d06 0x168c29f853d00a6))) (q (q (w 0x205440f82410b62 0x1744407882106c2 0x9062e780231032 0xe9e16a821103ed) (w 0x2042120c5cd0481 0xc8451343e585a2 0x141618d85048893 0xa4226bc17909ad)) (q (w 0x5cc0d7429182ee 0x10be18f842e835f 0x136a2d1c4eb0b95 0x5dc14744db82f2) (w 0x10ce18f8432851f 0x7ea0fbc17503ed 0x5d40fc41fb82ea 0xe7e18e839e83f3)))) (q (q (q (w 0x6d2218c31f0861 0x139c4b441b582e6 0xd7e18d835e8b97 0xa322e4c4eb0b91) (w 0x5d40fe428d82ee 0xe8e18e83a283fb 0xe922b4c4e90ad1 0x139c29143a5863a)) (q (w 0x149627385248a47 0x15b2294c4e70a51 0x13a42b2456d89d2 0x159e27485668acb) (w 0x181a293c4e70a4d 0x5e45294607863e 0x13660bc84d88c7b 0x7921d3c177074d))) (q (q (w 0x137c28d41e582da 0x16fe27185be8a37 0xe3a1a5c3130695 0xc541c6438f862a) (w 0x79e0b681e6871b 0x9f213fc16f04fd 0x13842a9427d82de 0x153e270854e8aa7)) (q (w 0x107a210c3170841 0x5b40f1441f862e 0x67e0b5819e83c7 0xd1a1a4c3130691) (w 0x5c426843478626 0x133e0b884ce89a3 0x280a269c17109a5 0x13a430e4679869e))))) (q (q (q (q (w 0x1a362558a1e8c3b 0x28da0e8c60503a1 0xc544cf460582da 0x1aa62558a808d4f) (w 0x285235ec31713b1 0x12ac51146c58962 0x1b660ba8a5e8daf 0x2309c6130001)) (q (w 0x182400046158c2a 0x183630680008c13 0x5ea000c60f0001 0x19040bd460f8c7e) (w 0x1906321817a8c7f 0xc920bdc64502f5 0x1a5419246438d22 0x180e3a28602864b))) (q (q (w 0x1b72319c7310c65 0x1ca434d46458e52 0x18a639486288d23 0x193a324c7290c91) (w 0x1cac304464f8e52 0x18fe395863e8c13 0x1b7a321c72b0c85 0x1c6c30646958e36)) (q (w 0x1a3e38d868e8c1b 0x1902000c7030001 0x1c0c19246418e06 0x18be367862e864b) (w 0x1ad234dc6cf0d3d 0x1b3c309469f8d9e 0x10a636784288c27 0x1852329c67f0ca5)))) (q (q (q (w 0x5cc00a46158cfe 0x6060c0801482e7 0x520bcc1790029 0x5d400a416982d2) (w 0x5de0bb801482eb 0x520bfc17f0029 0x1fdc00a467f8fce 0x1b3e3dc80148d6b)) (q (w 0x5236ec7fd0029 0x201400a46df9012 0x1c1e3cc80148e07 0x52386c8010029) (w 0x1c0c740158e9e 0x36006818e800f 0x63a008c011031d 0xc64268418f8fd2))) (q (q (w 0x133e18c84ce89a3 0x1342269c31909a5 0x137426744d189ba 0x134e26e84d2899f) (w 0x135a08ec86b0239 0x139426d471b8642 0x172e0e285ca89b7 0x136231ec3210c79)) (q (w 0xc840bc44d98642 0x5a63f2816882f3 0x1ad2188c3110cfd 0x21ac0c7467f90d2) (w 0x18761df861c831f 0x1b7235ac7c30d9d 0x21ec36f46cf90de 0x1b7e43b87028dbb))))))) (q (q (q (q (q (q (w 0x1c32381c7a10e0d 0x1d6400a470790e6 0x1c3625d8950802b 0x11c238fc4bb14dd) (w 0xdea390ca770d86 0x149c2c7437b870e 0x1ca62b5821b0306 0x5de006800702ed)) (q (w 0x29da395c2e50615 0xe1c4b047318d86 0x144c28a891c8e73 0x1cfe02781f88e77) (w 0xf6a3a2c90b0d01 0x157c341474f8722 0x163c10d856a8f33 0x19ac34b47b98b0e))) (q (q (w 0x1f964118825139e 0x8762fd821d0ad1 0x1f9e06080bb0c29 0x4f23f4c2f10c2d) (w 0x1d1418747ed81c6 0x1ff6340830c8fef 0x1782400c26912c9 0x27aa402c30f11ea)) (q (w 0x20260068011000e 0x1a9a434c005023d 0x29f42f7441d883a 0x21ee3a2830a90d7) (w 0x11ac2cd852d0bd5 0x275c1ee452d938a 0x23d61d188d78006 0x17ea49ac5450a79)))) (q (q (q (w 0x8542b6493b85fe 0x254e29e854312a3 0x203a4afc0b10279 0x10a437f49618baa) (w 0x174c41049698a9e 0x18fc377851a9317 0x267e070813c8ddf 0xf6a495c92b089d)) (q (w 0x257c229447988f2 0x43c08589ea937f 0x87610e85f69387 0x27824ecc39912a5) (w 0x1c242bf4a0385ce 0x16cc3554709861e 0xaa42fe46ab8b62 0x17f415485a29417))) (q (q (w 0x11435e4a158bee 0x288e1db853c943f 0x14d429782070aa5 0x202640f8808944f) (w 0x17f251bc1550fe1 0x1eea525c47d14f6 0x267438f89b3137e 0x203c41088190682)) (q (w 0x209c2e885cd0b9e 0xe1c23849bf902e 0x297e353847094a7 0x208c53b86c314a5) (w 0x1aac4764a538aaa 0x294c539c47d14df 0x1302529c817082e 0x260c227846b0796))))) (q (q (q (q (w 0x29dc4a589b30d86 0x741a54a7b933a 0xb4253ec8db0697 0x5ec40882df0402) (w 0x16c42db88c10bf6 0x230623e87d9103a 0x133c46084690b35 0x1a743708a7d070e)) (q (w 0x146428b86430852 0x20742bc857d0a1a 0xfac23f84811026 0x267450b86030c42) (w 0x242c382894b0d5a 0x23042a28a6e9183 0x29d2460c47d0896 0x16544764a6f87d6))) (q (q (w 0x1a3c37e8a2714eb 0xddc1c387390826 0x2f452f4a2794ee 0xd0c41085d5101e) (w 0x113c22883410676 0x20744608819082e 0x26744d9847f0fb2 0x14ba460ca770d86)) (q (w 0x15544118387099a 0x174c53988210a8a 0x23044128a531032 0x230640b8a7706ee) (w 0x15542c3850b0bc1 0xf9c1f18a271046 0x23cc4c184c107c2 0x204c40e899d1296)))) (q (q (q (w 0x230453788251052 0x20a440d8817137e 0x128c25283369183 0x294e26585a0937f) (w 0x209a52fc2170bf9 0x185c3804a738b9e 0x1e6c18085f88e03 0x20242ed81550b62)) (q (w 0x161c130825f0a16 0xf841f687510b1a 0x24c44c188f30982 0x29f6414894b133a) (w 0x11ba3bac4410ee9 0x208c1c38a770d86 0x98412f88089503 0xf9c1f18a269513))) (q (q (w 0x5641854a278982 0x2a462a385ea951f 0x27aa54bc48314dd 0xf244604a9981ee) (w 0x260c4b18a9708ce 0x29f24b1c3eb1296 0x59a53ec8290aaa 0x16cc2ed85eb0a16)) (q (w 0x27144ce88f314fa 0x260c26083e114ee 0x244451341679296 0x252c4c181671046) (w 0x258c4128813103a 0x131c1f089f682cf 0x1a2c47988c1027e 0x252c301899d1306)))))) (q (q (q (q (q (w 0x59c24184670792 0x161a0b3c963104a 0x1622460c36f06d6 0xf424b1c58d06ea) (w 0x59c539434b8696 0x7c353846e944f 0x1b84269845309f2 0x260c26083e30852)) (q (w 0x252c4d986650d86 0x103c20c899d14ee 0x2084353c34114f6 0x14ac1b083630b9a) (w 0x209c3ec8813103a 0x1b86513881902ce 0x29f61a1801908a5 0x2082370c6e11501))) (q (q (w 0xd8c3ed86a709aa 0x20542958241065a 0xf243ec8813103a 0x29ec206882708ce) (w 0x289c40c86e11502 0x11a446d44d582ce 0x173441046a7889e 0x1a9c1a086e1904e)) (q (w 0x26744a589b30d5a 0x1f6e2e688268d4f 0x208a46dc1670dc1 0x29ee2a285550a66) (w 0x17f452582df07c9 0xf9c35e804514f6 0x113c2348a7d07a2 0x18844d983770d5a)))) (q (q (q (w 0x180c4ce8a771296 0x1a9c41288db0682 0x1f6440e8a271032 0x120c414848108fa) (w 0xe820b3c16709aa 0xf2440a85550abe 0xc9428985e087cb 0xc964798813103a)) (q (w 0xc9435989110841 0x206c1f288290922 0x26421b840d08fa 0x26744d9844f08a6) (w 0xeac1e843e58682 0x2a2420444d5875e 0xcbc19985870b12 0xaa42ed850b142a))) (q (q (w 0xaa62fe85f70b62 0x1d4402380610c29 0x161c1f0840507a2 0x1a0a030c7d91026) (w 0x1026276881f07c2 0xf4402380190c29 0xf44030840887a3 0xd04229844f0132)) (q (w 0x1a6440987d91032 0x16cc2ed850b0a26 0x10842c982a91052 0xf9426a83250d66) (w 0x113c22984370132 0x252c4d988f30d5a 0x204c40e8341133a 0x206423e81670792))))) (q (q (q (q (w 0x180c34589f680c3 0xc961f0899d11e6 0x113c22980990841 0x102648886e087cb) (w 0x12fc19246a79052 0x1af605e8960864b 0x113c229841b07a1 0x1b2c366868f0676)) (q (w 0x1b8451c86cd892e 0x26cc3ec8813103a 0x178c356899d11e6 0x252c4c184c702aa) (w 0x4e407e87ba91b7 0x29d453ec451144f 0x236c1d5852f0dc2 0x155441181550f36))) (q (q (w 0xddc4ce89b31036 0x260c263854514ee 0xf4435b48db9296 0x113c22980990842) (w 0xc9446d86a687a3 0xc96030881902ce 0x164c15489111051 0x18423e83c90dc2)) (q (w 0x186192899d11e6 0xc962bc85e50bb5 0x23cc192850d0811 0xfac34b8a01133a) (w 0x5543664325904a 0x10263ec8813103a 0x11442cb82b512c1 0x1024249879b144e)))) (q (q (q (w 0x180c337881b11da 0x131c356899d1366 0x1f6c1f5894b1306 0x20640308325104a) (w 0x1b2c24b432582ce 0xc9441044098d1e 0x113c2ca83d0864b 0x13b41a089070dd6)) (q (w 0x59c3ec8813064a 0x23cc4d983eb1032 0x20944a586ad133a 0x29f43cd432580c2) (w 0x131c192848f086e 0x26744a589b31306 0x2064030882507d6 0x14f2030c1671036))) (q (q (w 0x27aa192c557072a 0x10b623d842d020a 0x1842e78911104d 0x5541e684c6892f) (w 0x14bc2da83850812 0x174c41084cd0b36 0x1034211833706c6 0x15542af88230742)) (q (w 0x207c40a82a90a8a 0x11f41e48813103a 0x26744798a1700c2 0x252c4c18a7706ee) (w 0x59c40d84971052 0x1a6c1a543858b26 0xeac125817b0a1a 0x146428b81550812)))))))) (q (q (q (q (q (q (q (w 0x1aac2a285790afa 0x204c40e88ed0b6e 0x2804356847d0fb2 0x260c1f584c70d2e) (w 0xe144128a391296 0x267447980610896 0x1845398167092e 0x15fc1d9853880c3)) (q (w 0x14ba1a5c50d0af2 0x20421c2c3b30756 0x18542fd81e105fe 0x20742ef86990b62) (w 0x1af451c87d91026 0xd0c1e588210a66 0x103422784510682 0x208c0aa83a10f36))) (q (q (w 0xaa42a285550abe 0xf9c1f18a091052 0x23cc1bb89830982 0x29dc4a589311366) (w 0x206c1e48815133a 0x29bc412881902ce 0x1e6a154c59300c2 0x282441484a102aa)) (q (w 0xaa44ce893111e6 0xaa603081671036 0x114c0aa8a270f35 0x26cc49886e10682) (w 0x206c40c82a9133a 0x24c20b3c06102ce 0x1860b3806107d2 0x130a0b3c9790985)))) (q (q (q (w 0x2a42154c30b130a 0xb9451b43438b66 0x1eec24a867a8757 0x102608381110f36) (w 0x178224bc3e10b0d 0x143426086d511e6 0xdcc1bc89728a73 0x11fc47d834a8af3)) (q (w 0x10c229cc50d0a72 0x174440744318146 0x1a6e1a0844e8cf7 0x126e24f849b066d) (w 0x14f42a183c312a1 0xba439a84c4893f 0xef447046a7892a 0x10c423d46ab8882))) (q (q (w 0x1ade173830a8863 0x28c235ec2e70619 0x28414746cb872a 0x285c2cd46cd85ba) (w 0x4fc09e46e1933a 0x157418185fc8dd7 0x1f6e01c80f28e6b 0x202618083031011)) (q (w 0x1fc220ec4130839 0x4fc04548db85ce 0x121439a879a91f7 0x105c34d473588fa) (w 0xee423d469b8e86 0x16404449518786 0x25e62b085f892c3 0x276424f83330861))))) (q (q (q (q (w 0x28c61cc83da944f 0x10c2024c0490699 0x8540fb434d8722 0x29ce26684f2946f) (w 0x29d6129863f0cb9 0x10fe223843f124d 0x289a1a6c3330699 0x841a44a278732)) (q (w 0x24aa010c451089e 0x249a495c927081a 0xe644954a7d88f2 0x240648084c29257) (w 0x28862a28a210a5d 0x129a540c50d0bc1 0x93c30b4a89865e 0x65c27a424b8496))) (q (q (w 0xe6447141978a2a 0x2a5e2cb82b49523 0xf6c4ae80511531 0x5343cd8a998f76) (w 0x5641f0877702aa 0x244c26184c1027e 0x13ca489c061102e 0x741a44a9b8672)) (q (w 0x2a760a687ba8693 0x2a7e09f80b1027a 0x161a477c39311dd 0xfe422b4aa18772) (w 0x15e43ba833688af 0xccc23247758aaa 0xee43944aa3865a 0xa3614e828c8e53)))) (q (q (q (w 0x1a0a14ecaa10f71 0x10041ee47298e52 0x14f41db86a29543 0xd842d285ab0bee) (w 0xd8640f88150482 0x109c2fd82d70b5d 0x198413e45a58b82 0x14c452a80488b57)) (q (w 0x1a5c3f283771402 0x204c40e84cd14ee 0x208c412854700c2 0x26cc1a484528093) (w 0x11c2994349933a 0x1f9c1a441e183c2 0xfc434c89c70d22 0x1ee21a4c491091a))) (q (q (w 0xce41c884f30a16 0x25121c8c3dd07b6 0x114c26386618672 0x1c7439289b71306) (w 0x1a8e03088170bbe 0x11f41cc892d0859 0x120c40d84950f36 0x10b603088171226)) (q (w 0x123421680491315 0x209c48984830922 0xd741ef442d9052 0x28c08289eb0f73) (w 0x249c1cc8a270892 0x78420488108fcb 0x204c40e84c70692 0x244c241881b0fb2)))))) (q (q (q (q (q (w 0x242c368854700c2 0x208c0248a7706ee 0x209421688190fca 0x123423e8061102e) (w 0x1e6c241881b0922 0x20a44138913092a 0x1b444db892a8093 0x11f453e83e1098e)) (q (w 0x78603088171226 0xff419b84231032 0x205453e892707f2 0x120c40d847d103e) (w 0xd2603088171226 0x199426383e10721 0x1334485899d0da2 0x120c40d85d31042))) (q (q (w 0x206441188291226 0x1a8a1c8c061102e 0xe442d985d50dd2 0x209c02488290692) (w 0x29141b489c68813 0x304226804509e6 0x16742cd809b14ae 0xe0429a852f0bca)) (q (w 0x199426383e107b6 0x267436883771476 0x2084266890b14ee 0x1f64409881d0812) (w 0x205c4898491091a 0xd241c8882300c2 0x12641380491052 0x1243dd80fd1035)))) (q (q (q (w 0x244c24184950f36 0xd262e780499052 0x19ea1c8c945098d 0x187c07e87bb0e1a) (w 0x1241a488191296 0x120c40d84950f36 0xe42024c9131052 0xe4648583498da2)) (q (w 0x205c1ac8061102e 0x7da204c81900c2 0x292c29e853f073a 0x161a216c5550e6a) (w 0xce4279850b1442 0x199426383e107ba 0x29dc4ce86d106ee 0x10b441184cd1216))) (q (q (w 0x102441084490d7e 0x244c024881b104e 0x113a204c061102e 0x1b4454584c70cc2) (w 0x18440b890b1296 0x206c4138409082e 0xccc2af8a148813 0x19861f089148bcb)) (q (w 0x1eec4e1835d0721 0x1754407894f0e1a 0x18440b85d31032 0x161c41243918812) (w 0xce4279850b0ae2 0x14bc1f083dd0a8a 0x1b441bb8665098e 0x13344858a77133a))))) (q (q (q (q (w 0x11ec49383811046 0x18440b891308fa 0x209c1c888210812 0x131c1f084788723) (w 0x10241c8890b0da2 0xcda1c8c061102e 0xff44b94409877e 0x16a440482410a42)) (q (w 0x10b42aa86550bfa 0x906242879b08fa 0x191426989571509 0xd8c29c89c707c2) (w 0x20942e683611042 0x204c40e852b0482 0x164c2f18061102e 0x11fc24080490722))) (q (q (w 0xcda120c9131036 0xccc1d143618f32 0x173c1ed836111ae 0x31450f8a7a885b) (w 0x2304227845308d2 0x10b41b183dd0672 0x131c1f08a81104a 0x2a2c4c188f306ee)) (q (w 0x20644a5899d14ee 0x17342e7880f1042 0x207c40a82410ba2 0x18440b87d9103a) (w 0x206c24083910092 0xccc2b442419226 0x17842bb830e885b 0x260c4798681098e)))) (q (q (q (w 0x14e64a5899d1216 0xe422b8c5cf0721 0xb5c14645778b9a 0x174423c85af0142) (w 0x19842fd8061102e 0x205426b891308fa 0x2064024839103c2 0x1262bb82410ae2)) (q (w 0x1240f0c5b111d9 0x90607e8a9c8093 0x2a7c146c41708a1 0x113a16bc3e91032) (w 0xb5c0244391882e 0x206c413894b1516 0x1734546882085af 0x2a6216bc2d7104a))) (q (q (w 0x5643bb813f029a 0x12143cd82d70802 0x18440b89131036 0x1240ad87510092) (w 0x554120879a80c3 0x26b2024c04900c2 0x263c16840618b66 0xb5e2e185f88483)) (q (w 0x17e21f4c62105a1 0x120c46d44798436 0x15de07b89bc8ae3 0x25aa2d4c04f02e9) (w 0x3e42bb467b8e8a 0x12140af879c8aef 0x1d441846a38ea6 0x197403282528d7f))))))) (q (q (q (q (w 0x10041ed42538c7e 0x1ba6176830a8cbb 0x1cd611d823f0c1d 0x1d16173860b0d79) (w 0xc2a3a8c3b10aa5 0x8fc0bd477785c2 0xb943fe47998476 0x344de479b9216)) (q (w 0x1b5a3ddc8390022 0x1c3dd47d9890a 0x1f9617f85fc8f77 0x8ca3f3c0651061) (w 0x161411a47fd84ba 0x6d411b480989fa 0x28c23d481188e6 0x20561d183da88f7))) (q (q (w 0x176240bc25d0469 0xe8a40dc4d70b5e 0x20761ee83df076a 0x207e261898d08d5) (w 0x1aee23886bb089d 0x208608681091379 0x150c29f83b9073d 0x1eee41c87ba9047)) (q (w 0x1ef43bc895d0aed 0x5540a681590f3a 0x72401e4825827e 0x201201ec08b011e) (w 0x6d2402c2470a1a 0x245c27b48298a0e 0x27409a48d78bc2 0x244e0e281b491b7)))) (q (q (w 0x8da050c0a105b9 0x54c3ca49178322 0x25161fe83d49257 0x27fa147c2a1051d) (w 0xc324a7c18304ae 0x60c0fd498b8c16 0x13c0de8811036a 0x80c51a498d9022)) (q (w 0x26b60d481bc931f 0x270e0ba8173046d 0x37e07180df1329 0x27ae17281510619) (w 0x14f250fc2610121 0x510c543146e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,846849518089057877544720253000),(17,95),(24,1950091627960090666),(30,7674741838960152158348),(36,11677712430),(47,1085497268072218825),(48,68727194746912),(62,1666400589322010674),(80,103366643761299),(82,57178295943190),(87,1630433364417462346),(111,8043748777478558138458),(139,107214867251356),(141,119859250970780),(142,125903880405126),(146,1035945575932575878),(179,209463274078240),(180,80273610948643),(185,873790146729820294),(186,873792345753075846),(187,68915929865480813025755282),(188,124804368777350),(189,14905419600110310195234),(190,873791246241448070),(191,873793445264703622),(192,873797843311214726),(199,107214464712872),(203,1612345298024587305),(207,10847144907794660253702),(215,819750800968704134),(216,9335079442423026933899),(217,1035923583082487942),(218,1035927981128999046),(222,1053944579131490442),(232,1035927981598785687),(240,2007134),(241,10994520702001000833034),(242,10994736874783114616842),(243,10994736881380184383498),(251,837765199746654346),(252,1053937981860438154),(253,1053944578930204810),(254,1053944579064422538),(270,9335151511563212128460),(286,1139545411738575036),(288,190769294434346),(293,15089945614031377539106),(297,18611220377559431438428876180721778719),(307,131953275027600),(308,13960339595),(318,11289668611578937106450),(319,11289920815357093109778),(326,12618090912057635037206),(327,1103514961828012178),(328,1089973376486105234),(334,9298244509318241714379),(340,51683221012512),(354,76472970792329436844384458),(355,175925014822929),(363,1139544312226742453),(392,80273610948675),(402,1085496717980950733),(408,15369707734),(410,132505715417264),(417,14020088509202183315548),(419,12027664488512367419398),(420,1855596859218444320),(421,500916249433730844048614312445708524388418),(422,8929215044004330725581),(431,1035941177416278150),(432,626470506145563411690359947458),(443,3416427),(445,826976288808761382545797021775),(450,1630361895557636173),(452,12322934004626561294410),(454,12175256455500821782538),(455,12175328513094859710474),(456,12618090912057635037254),(463,981897982156300426),(464,70730278001252019864174786),(465,1053962173263995018),(466,1053962173398212746),(467,851278747542053002),(469,423388946467520541),(488,3813882065134348640283093646355903765662941218),(492,114363102478407),(498,846853145309238580850876645446),(500,238048294428714),(516,8744783628215627874498),(526,2332724719933924086383570313297926),(527,12470512451469814947858),(528,12470512453668838203410),(532,14942313105852063088706),(534,1080994218402029740),(535,981902380739747986),(536,8929215044004330766538),(537,1089990970819895442),(543,1103511116020621519),(548,16242229475),(555,8892357580805304344770),(557,139104060407989),(558,1135020363647705166),(569,11745444009),(572,1139544858761240749),(573,120960977551507),(587,132506990739537),(589,8412710713539151020189),(591,9298240006267967611082),(596,1950088878576943126),(612,15906234541),(615,194620672491619),(616,194621209362531),(617,194621209395299),(618,12322848430735546228806),(619,128658297348290),(620,15302680791),(621,133056612294850),(642,133056142303399),(653,13282160193960348811304),(657,131957033582792),(658,1080992019110232232),(659,128108541313192),(660,131957033337000),(662,567652471836953652352421959925243681923154),(667,1657386792527716400),(668,7584071712),(679,13429734148749316948012),(680,2515288693821595292415957181939756),(681,13429788193594314162220),(690,1135039063399416012),(691,1135039063399415980),(692,1080994218401956012),(693,1135037413930401964),(694,1135039063399170220),(696,4612109406824099610656),(699,819742553893027894),(700,1139543212648243401),(721,134706416484532),(722,76473524226179594905624763),(724,106664104706182),(725,14757656497436332810258),(726,1612350795918622790),(735,13724936101522781667380),(740,138554908754100),(741,15637995687),(754,1139543762806735053),(769,3539038),(770,2170465435547780508135207559380998),(771,1103514963975757970),(772,14499438098204019736582),(773,176475643273258),(774,14647012050793696149510),(775,14315123789751604543522),(776,2312442300355490579888528234397714),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,1040455772025438313),(781,132505044328646),(782,1067481768574460076),(783,3514655),(784,3547451),(785,21476384800),(788,3186967),(789,131953073455153),(791,3318039),(793,3416349),(794,3383583),(797,963869287847886934),(798,15302680759),(799,14499591230488700059682),(800,14794739135668052885538),(801,14499591248083033849922),(802,3187043),(803,131951059410991),(804,3186983),(806,14020088508102268911676),(807,3186987),(809,3350827),(810,1139544862318485724),(811,13577366650333239574576),(812,3481903),(813,3547439),(814,132505044336785),(815,3186995),(816,14026522656),(818,3449191),(820,3449143),(821,3481963),(823,3547447),(824,12685009069),(825,127008023109834),(826,936862535503896711),(827,1080963428250878096),(828,8892371093803075444872),(829,68725785452592),(831,80273610948709),(833,8892393619499203035336),(837,3547457),(838,190223900958794),(839,14647165200672710262850),(840,3187015),(841,129206576603275),(842,3252579),(843,3473502),(844,15052993570294320398402),(845,4243215059397970157647),(847,3318099),(849,55012065360180836074700816),(851,37782916783059432370339869),(852,8389353504),(853,1026942225639678146),(854,3514703),(856,1914089222441615402),(858,711649014735487006),(859,175930249535520),(860,3514715),(861,3468397761257745760326),(862,1441220604195110944),(863,927841582420713503),(864,3383643),(865,3416411),(866,43982612848662),(868,51681073520690),(869,1139539913509396685),(870,8929070911221921120426),(871,1035908187906162790),(875,50583642456096),(876,626470808524592267935048097930),(878,1089951383434608754),(879,1080944184179867760),(880,522480785271013458),(882,15772434571),(883,172634801668155),(884,175930249486368),(885,10671538209),(886,1396163716932059167),(887,2271889873848535090615370251567138),(889,119310971953353),(890,1695939),(891,1711436585595797564),(892,684627416971264024),(896,13466573562360965169186),(897,702641815480746012),(899,1053922586415644778),(900,508963937866612768),(901,51683221176352),(902,1288077325875019807),(903,2028448957264014187361744988487686),(904,11745411211),(905,16616688732438838669006218255830958086),(909,15705358563),(911,47833453879327),(912,51683154083914),(916,623994626214575619725585899720),(917,175925820129309),(919,51683221266514),(920,2842718),(922,14315123789751940145186),(924,3948026620722459328591),(925,2129908054257763068531062230843426),(926,68727262249052),(927,128654538801323),(928,132506990280809),(929,2809950),(930,562982392235900960),(935,120410483581133),(936,13429788193594314203180),(954,76473450479740094625972418),(955,175925820301344),(972,14905419600110645796898),(973,423370803787333661),(988,127007486197895),(989,819754099772031030),(1004,50033282252829),(1005,65288783422205408773849233),(1007,100616052662425),(1009,8486466091509342396455),(1010,1139540462862295197),(1011,927841582420582417),(1012,123617277192007761833295906),(1014,118208238706823),(1016,423388946534629408),(1018,128655344132262),(1019,6308626464),(1020,1414193508939948087),(1022,132502896590993),(1024,73449918319475173581283462),(1026,62129319567392),(1028,1085495618804785327),(1030,1135006073687965820),(1032,1035927981598785670),(1034,8634058125577939419274),(1035,132502896558225),(1037,604185469818179189645885489330),(1038,1053962173465280650),(1039,3468402267056396386336),(1040,842273196547817526),(1041,8670987648019868237962),(1042,12214255649),(1044,896316392680513670),(1076,981886983818264711),(1077,563013731404709948),(1085,6308724768),(1091,819734300642893855),(1120,132506990485703),(1131,57181517430822),(1132,1504246261309063238),(1133,8117414157133615882380),(1134,196819561537603),(1135,196819561537571),(1136,8412692695292954902722),(1137,13893189713),(1138,13893189833),(1139,13577587343757813801040),(1140,1035907085977903135),(1141,3383655),(1142,950366),(1143,129206509478033),(1144,29058531360),(1145,3449209),(1146,4746653365566915466453483746058440),(1147,21542895720),(1148,63778654126112),(1149,936828446482432033),(1150,128106997817542),(1151,8412692696941886718105),(1152,207264250822688),(1153,63777983299616),(1154,23622975519),(1155,206715971575911),(1156,2892063),(1157,3383390),(1158,129207314800838),(1159,3448948),(1160,8389550174),(1161,1049465169229701254),(1162,6308888608),(1163,11745443879),(1164,3383611),(1165,1080990364070625361),(1166,2028448957264014187371642338213922),(1167,3481959),(1168,1914086473058533414),(1169,63779258556510),(1170,27649802344),(1171,1058466873409683663),(1172,15839617219),(1173,711654505246343185),(1174,118211393175687),(1175,1711436585663037499),(1176,6308986912),(1177,113813212455110),(1178,129207784521837),(1179,508963938806399024),(1180,8412670175645416308881),(1181,1139544860908806301),(1182,139102986297517),(1183,3547423),(1184,129205167055014),(1185,11142297321521979711530),(1186,1085481323207401670),(1187,175929444130848),(1188,1080983767806247005),(1189,3506270),(1190,51680737902614),(1191,8892393619499202764973),(1192,130306826453197),(1193,9298240006267967471818),(1194,1080949679992578107),(1195,13960339527),(1196,10738720915),(1197,8670739917045080899614),(1198,87971601784967),(1199,10738720791),(1200,6494033124652764766344),(1201,132506990485680),(1202,8965991420966902775942),(1203,8043712770668483002454),(1204,2271899778577775247328590166507564),(1205,175930249535536),(1206,132502896615594),(1207,139104596893867),(1208,873778601320824878),(1209,1139543212648366288),(1210,7490080713748104462364),(1211,1139543212648317130),(1212,1139544862318100653),(1213,118208238706841),(1214,963850593868234838),(1215,65289669010057027776749704),(1216,55314591967526261657600136),(1217,3514721),(1218,2892097),(1219,3481935),(1220,563013731270230048),(1221,270248416456818720),(1222,8634112156677162000518),(1223,16616688737389691836617105506075492358),(1224,3416379),(1225,86320656105530),(1226,981864992377716826),(1227,1134987379708313724),(1228,837749804301860922),(1229,837756952402509882),(1230,3440734),(1231,100616052662407),(1232,1139544860908822701),(1233,113813010128967),(1234,14765744323),(1235,175930249314333),(1236,8892393606303452627088),(1237,3383607),(1238,8633913996643820191879),(1239,2629943),(1240,16980418780),(1241,3449175),(1242,2810143),(1243,3383639),(1244,3088727),(1245,2547999),(1246,819735405792378934),(1247,9335079443521531822237),(1248,9335079443522806939842),(1249,873794544776331398),(1250,3416445),(1251,14315123807345938333762),(1252,16980418748),(1253,102815008604250),(1254,1058448728581857446),(1255,13356005721448725102666),(1256,118209782218911),(1257,170978085134386),(1258,3383631),(1259,1035945575462789254),(1260,76171182131347190535807180),(1261,127005875364010),(1262,8929260079443331440723),(1263,138548934582331),(1264,51681073430560),(1265,563001633689305117),(1266,1035930179346415677),(1267,1089973374874959933),(1268,1612350795918393382),(1269,1441184319573041169),(1270,927821796849270862),(1271,132505111232617),(1272,132505110650929),(1273,8633787858466026315806),(1274,8929278060856559296542),(1275,1693529397926690848),(1276,12765628835850359627855),(1277,134702725243050),(1278,102816149790859),(1279,8892393619499202773160),(1280,3481969),(1281,563001634427633696),(1282,1135039063399211180),(1283,131955691233424),(1284,25233956979),(1285,1139545411738632373),(1286,127007553347719),(1287,1414189110893436975),(1288,11585118287070851620893),(1289,11745411121),(1290,1139543762471190740),(1291,3449203),(1292,118211460325511),(1293,12416630957),(1294,833263249520951440),(1295,8892267485169968095368),(1296,8670987639222433071242),(1297,1062978719844114637),(1298,1058466323385409671),(1299,623994928667413969166757707983),(1300,102816149790893),(1301,13892149319),(1302,27649343520),(1303,32989308665888),(1304,129207314809039),(1305,1139539913509298381),(1306,2028404384168011861222355525255174),(1308,25233875029),(1309,3416435),(1310,1135024761694216278),(1311,13208332681418425950255),(1312,1134993975368638494),(1313,7651115062),(1314,14351864145614343323654),(1315,13651108582383788974135),(1316,1139543212648317098),(1318,87421443293329),(1319,9335115470669551730844),(1320,114363102060679),(1321,1666456664415027250),(1323,51679194243094),(1324,139102985822317),(1325,109413219557511),(1326,157783609982998),(1327,1139540462862213293),(1328,129205167063215),(1329,65893320060417479803330592),(1330,1657386792527921231),(1331,76472970792326687528386754),(1332,139104597278781),(1333,1585318751183118368),(1334,6308986905),(1335,62128715956303),(1336,62129386946608),(1337,13208386729564038815814),(1338,2271877479334687806636249575604240),(1339,3407966),(1340,68725785231389),(1343,563013732344250460),(1345,62129319985222),(1347,852062),(1348,995415378108162204),(1349,3514711),(1350,7584145502),(1351,21475328025),(1352,129207314800721),(1353,51681006338090),(1354,423386197420032025),(1355,11437508310083813433366),(1357,1612398074985767010),(1360,132505044304017),(1361,14564376781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168251bc3990a85 0x65451a4a4b881a 0xf0c2534195833a 0x183a0cec5fb0bf2) (w 0x28ec2cf464f8c9e 0x29ee32d822c94ab 0x28d253ec2770565 0x177251ac31909ba)) (q (w 0x91435e4a818b66 0x186e1a8861a950b 0x27ba54cc3fd13ad 0xedc1d14a9d87c2) (w 0x2a961b789d6953f 0x1672553c507046d 0xee42a14aa9899a 0x30c2284aab8a7e))) (q (q (w 0x15662ac853e955b 0x1942018c0310c05 0x26620f1c1e30c26 0x2abe428800d000e) (w 0x2ac60ba81730461 0x2aba559c4170dad 0x17f44214aaf8022 0x10ca55ac47d0916)) (q (w 0x1ad255bc475087a 0x443e68007001a 0x111c2d14ab98f9a 0x15aa55dc5fd0bf2) (w 0x2af62c4858f077e 0xb72480c9010bbd 0xbf43664abf8546 0x10be21e842e9583)))) (q (q (q (w 0x6f211ec23d0b45 0x253a561c23703d6 0x157429f494f8ac2 0xa6c55f455d83d6) (w 0x8f611e85c8957f 0x17261f683f51119 0x2b1624184850f69 0x1e7a563c0671091)) (q (w 0x15542c44ac9890a 0x185c37184d09597 0x2b3602781fa89a3 0x2b143d38495115d) (w 0x2b3e1a08830958b 0x172568c4cd1075 0xf0604480910782 0xb722b4c3c30ad1))) (q (q (w 0x68c11a4ad385f2 0x2b5e0d6823695ab 0x208a56ccad51571 0x7c42a14adb83e2) (w 0x2b7e014894095bb 0x135a40dc5cd1035 0x2842d781f10b9a 0x1f4226bc0130146)) (q (w 0x15a42fd4ae18a8e 0x2b8e15385698bf2 0x8d2217c475085d 0x2b640ba4475835a) (w 0x8cc3e181e903de 0x2b96014823495b3 0x2b9e12d82571571 0x26fc1de89c1094d))))) (q (q (q (q (w 0x7ac2ac43bd888e 0x2ba61f584c4894f 0x91c575c50d0af5 0x97c1308ab895db) (w 0x2bc601d80ec95df 0x282e2aa8a0b0ca9 0xef62fc83bd0bf9 0x17e2579c02314d9)) (q (w 0x101419b4af58aaa 0x15c6011857095ef 0x14c257cc3010bf5 0x120c3e44afb83ba) (w 0x2bfe23e85fc95fb 0x482580c7190b7d 0xc0c300412180a2 0x5643fb4b03937e))) (q (q (w 0x13344908696960b 0x2c1e1ba85289243 0x2c2607081a9005d 0x1f52117c1d3045d) (w 0x71411a4b0b8b9a 0xe8c4724b0d8396 0x1bd44f64b0f865a 0x194c3524b1182e6)) (q (w 0x5340ad874a8ca7 0x20fc1f588309627 0x136026805c962b 0x1d4a58bc0ab01e9) (w 0x171c19b47e78fce 0x32c06889bc9633 0xde41be80f49637 0xc8426d43798a4e)))) (q (q (q (w 0x136e272863c86fb 0x187226cc4e509b1 0x28c55b461d8436 0x20a601688288c7b) (w 0x5da55bc0d31635 0x12ec55641778022 0xa36259828c8977 0x253a556c0d11499)) (q (w 0x12d44fc494f8316 0xdee25a837a93f3 0x252a379c3730de5 0x5c451a4b1b8962) (w 0xe864d283a0946b 0x78a34dc4b50d35 0x5544f141e382da 0x2c0e0c58b02963b))) (q (q (w 0x169235dc4b30d75 0x5ac0ca44998932 0x169626f873a832b 0xe7a25ec4bd0e41) (w 0x1c8629e853f00a6 0xe420bbc18f02ed 0x12bc57443918966 0xa2e14584d68967)) (q (w 0x1ce226bc4af14dd 0x5641544739896a 0x14423b83a28553 0x21464288aae8e77) (w 0x21a2537c4cd09e9 0x13fc48948698006 0xfb43b644ff805a 0xfb43d14aaf9122)))))) (q (q (q (q (q (w 0x8540fd4ae98e92 0x13da58fc53b00a6 0xcb42b548eb91d6 0x2c8e0fd82329643) (w 0x8d2592c34109ed 0x2a641ef4b278322 0x142c4754a9987b6 0x139c274858891d7)) (q (w 0x6ac0d089fe9653 0x2c842934b2b846a 0x2cb602981249643 0xf6c19c83810d75) (w 0x14344644b2f87ba 0x2cce2e888d09663 0x23a59ac5d70f8d 0x14c0fb4b3780b2))) (q (q (w 0xf5a0fbc53f0a7a 0x3844e14b398702 0xe640de4b3b81ba 0x2cfe0558134967b) (w 0x102c5a0c39911c9 0x14fc555856c9687 0x2d1628688c68adb 0x270a5a3c50d1185)) (q (w 0xaf25a4c00d0022 0x4925a5c1a901c2 0x227a5a6c003073a 0xe1c29a4a3d947a) (w 0x2d462c1853c969f 0x1724b6c1e912d9 0x15842fe43c5878a 0x2d5620b859a96a7)))) (q (q (q (w 0x8f62b0823d12f1 0x5e25abc1f10a7d 0x1394003800d0022 0x5de140817689cb) (w 0x2d6646985b311a1 0x2d6e3d9848b1159 0xf7a33ec6410cf9 0x14408c4a5b94b6)) (q (w 0x6b42244b5d8142 0xa2614482dc96bf 0x2b8a5b0c1a90469 0x10b42d14b638312) (w 0x2d72216c5691576 0x86c55d4b6588ee 0x86c29f4b67885a 0x68411a4b698ada))) (q (q (w 0x2c865908abc96d7 0xa325b6c05307b5 0x1f123a1c7c90e86 0xd041e84b6f8682) (w 0x2dc613b82b487a3 0x2dce06e80e10df1 0x2824d0c9a10bf5 0x1c0ba4b7583d2)) (q (w 0x66c4184b778022 0x19c4f64b799112 0x2df6001812496f7 0x229a563cac70ea9) (w 0x6441174b7f899a 0x1dac033888e9703 0x30c05987829707 0x20ac0ee883c970b))))) (q (q (q (q (w 0x2e260118930970f 0x2e2e38184851329 0x20ca591c0031645 0x2e165c28779016a) (w 0x1b3a5c6c00d0029 0x22cc0068011000e 0x1d9c03187d09167 0x29ee53d8602971f)) (q (w 0x2e463b580630fa9 0xada5c9c4010b1d 0x1144c74b958186 0x6a44a0498f845a) (w 0x2e66123830c972f 0x8ca5cdc2750571 0x3640ba4b9d96d2 0x25ac4674b9f819e))) (q (q (w 0x22c0e482649743 0x90423741c9811e 0x87c10d808e8483 0x1d7403187c69747) (w 0x2e9e2468428974b 0x25f23f4c2ed0fd1 0x1140f34ba981f2 0x2eb64ab84f69757)) (q (w 0x1a625d5cbab0459 0x2e9a5d7c491091a 0x91c40c4ba78922 0x16cc2de84d09763) (w 0x2ece28b869889a3 0x25f200fc01f033d 0x179c2bd4bb581fe 0xbe431d4bb78bba)))) (q (q (q (w 0xecc2a84bb985fa 0x154656a897c8767 0x11ea5ddc66b0a61 0xe6c1ed4bbd8732) (w 0x12c4173887a977f 0x14ec1ed4bc1829a 0x2f165e087c69787 0x18ea1f4c3e90c05)) (q (w 0x21ea12bc25b04ae 0x18ea258c4b1029a 0x8e41194bc780b2 0x2f165e2884a9793) (w 0x242a517c277145d 0x2f363408bcb8046 0x2f461738bcf8616 0xc5e9c02d1039))) (q (q (w 0x7425eac2371022 0x212a373c13d0dce 0x8e45724bd797a2 0x1a040f9897d12d6) (w 0x4f448c81d1013e 0xb9c5eb813f0dce 0x25f2373cbc51096 0x7440148919809e)) (q (w 0x4fc09e809f0fea 0x17345e286e717ae 0x2f5e01186c88dcf 0x227c5ecc2e7145d) (w 0x2c44e98b7097b7 0xb9c5ed813f027a 0x20cc373889f04ee 0x2462373cbc51096))))))) (q (q (q (q (q (q (w 0x246604f823315ca 0x24524e9c1a50469 0xefc5184b718046 0x2f6e05f8a44978b) (w 0x1fda5eec51f1595 0xb7c43d4bdf8472 0x2f8e2e6889897c3 0x2f7a5f2c0230f35)) (q (w 0x8c5f04bdf8046 0x78601181e097c3 0x17ec5f3c47d1711 0x22845f4cbe103c2) (w 0x8c4f04beb8dce 0x1926324860e97db 0x29da5f7c0230fed 0x9dc5eb4bf18046))) (q (q (w 0x1f1c0a68bea97e7 0x2fd6011860297d7 0x1e0a5fbc68b0615 0x25745d44bf982b2) (w 0x2f3c09f8bfb81ee 0x2fe65e78bf917d6 0x17ea5fdc15d17f5 0x2ff637388a103c2)) (q (w 0x2ff248cc9190279 0x17ea5fccbf905be 0xb9443d4bfd8886 0x8c4258bf90f4a) (w 0x2fe65fc87a502aa 0x5542628bf70db5 0x11f42c683e10046 0x58448c4bf78f4a)))) (q (q (q (w 0x260c26283f50eba 0xaa418587830d12 0x2fec57987829233 0x2bce5fc847d17d6) (w 0x2fe423e80230755 0x8e44258af30f4a 0x2c8c27e89128757 0x15542b082350b1e)) (q (w 0x260c2628bf707c2 0x2464185889d0d12 0x1b9c450802302aa 0xb945fc847d17d6) (w 0xeac4258af30f4a 0x1b9e28c8a348757 0x228248cc4850e15 0x28d642587c71782))) (q (q (w 0x18a4064c0190191 0xadc13782750e6a 0x227a314c19b0566 0x8c45085cd1222) (w 0x1a2c54786291132 0x4dc301866f05ce 0x228433d88950fde 0xeac40c8a350046)) (q (w 0x1b2233dc84b1066 0xf0c19b427584ea 0xaca364c58d066a 0x2e45ed4a358326) (w 0xc60ee803095e7 0x9bc0bd862f0191 0xacc15b823f0476 0x1a2c3378a8f0612))))) (q (q (q (q (w 0x225430184b104ea 0x2064419884b0fde 0xb42064c0230756 0x26443458309044a) (w 0x8c4258a770c06 0x32606483ab1032 0x177c536843b0b7d 0x185c03487190c52)) (q (w 0x8b400c823f0e26 0xacc15b8a7d0596 0x267432d866f11e6 0xb84171819b0c06) (w 0x8c0648be304eb 0xeac40c867b0bc6 0x22543f7884b1066 0x76c549462990c2))) (q (q (w 0x28ec2d080990c26 0x774549462f94ee 0x183c322862f099e 0x29f451a819902f6) (w 0x9dc301894d0cde 0x218413a8629113e 0x206441987ef112a 0x8c33d85e30756)) (q (w 0x212c06482e105c6 0x1bc03486128193 0x9d62e085fa8333 0x1f1a1d5c5550b19) (w 0x11043644629970a 0x2204033875c8c5f 0x19ee09f87de8c8b 0x1632364c04f0a85)))) (q (q (q (w 0x100c57b484b84ba 0x2bde0ee82cc94db 0x17e25e0c4011461 0x27da5edc2a70546) (w 0x242c38e86810cc2 0x16825f1c0230cc3 0x2f8c44e4beb899a 0x16344b183bc97ef)) (q (w 0x8c546889897f3 0x2fde5fb80c90baa 0x2fba02fc40500bd 0x1c042a94405848e) (w 0x24de28689368e03 0x133453b83770a69 0x1f1c3ef878297ff 0x2fdc09f814d02b2))) (q (q (w 0x6643cc4bf78192 0x300e15f8b169803 0x20d203ec41700f9 0x7a455e4c058d52) (w 0x28a612a8a28980f 0x1152604c6130f31 0xc3a605c313062e 0x2974386424d849a)) (q (w 0x19f417a4a5d8186 0x19f624185ee85eb 0x28fa606c2550465 0x18c3b44c0f8682) (w 0x304e57484c69823 0x304c24a8aaf098d 0xfac3b44c138986 0x1d922e4c5c90eb6)))))) (q (q (q (q (q (w 0x1d44474c1587da 0x242c34082c6982f 0x306e1f688829833 0x307626184c70906) (w 0x1ef2435c48310d5 0x301442146bf8d7e 0x2e1405b8770980b 0xfb43af4c1f8896)) (q (w 0x2dae12c8b6a9843 0x2dda611c24713c1 0x1daa5bbc18f001a 0x157c2fe4c2580c6) (w 0x24c2613c9bf066e 0xfac48a4c29890a 0x30b617e8b529857 0x14da617c0750fa5))) (q (q (w 0x120c3af4537848e 0x2bf43eb4c318eda 0x1ec417988d295fb 0x124c24786989867) (w 0x30d61e6846e8927 0x2d4a61bc0630ebd 0x89c1f44b538606 0x30ee26f85da9873)) (q (w 0x30c41a4c3d89c6 0x26bc5ca4c3f9126 0x2cde12f8b36935f 0xc3a620c05b0115) (w 0x11ba4d7c14d135e 0x29dc38586c30752 0x40c5da43a98902 0xc002811894ef)))) (q (q (q (w 0xc2c4a38c32976b 0x310e3f48bae9867 0x2e3600380111719 0x482622c03b0115) (w 0x3aa090c3c711b6 0x21d460448db8156 0x1f6a604c247116e 0x91c3fb42c18582)) (q (w 0x9842908b928fb7 0x311e02b808a8fef 0x31260aa815b0e91 0x11b2066c0cd0d69) (w 0x2c9220ec46f083a 0xd0427c4b258336 0xbec17b8ab89897 0x222c2a3888c85f7))) (q (q (w 0x1e6e0aa879a989b 0x1b7a627c3e71229 0x314600680070022 0x314e13b84170b41) (w 0x228c3f988651239 0x22dc43a891c98ab 0x86c044491d9006 0x1c3e208870e98af)) (q (w 0x11c262cc1dd05a5 0x83c5bb4c5b8716 0x29ba62fc1cb18bb 0x52c3a44c618336) (w 0x30bc4464c638286 0x215c0ee88ca985f 0x318c495874a98cb 0x1db403287d69257))))) (q (q (q (q (w 0x304660887d298c7 0x1dc2633c1590f1d 0x295a634c14d02b2 0x22e462840b5816a) (w 0x1e0c0ab875c98a3 0x1d8e3b18b8c98d7 0x2e363d184951121 0x131c2618483155d)) (q (w 0x31be2aa81f698db 0x31b46188c1d115d 0x24444684c1d8986 0x7744674c3191a6) (w 0x11e42b44c6d90b6 0x31c6150829088f3 0xf5a564cac91099 0xb40d94c738772))) (q (q (w 0x31d61cc8a208367 0x23444658b591551 0x6560ca8a7a98ef 0x31e63d88c291155) (w 0x150a53fc54714fd 0x2a445624c7b82ea 0xe5424f843098fb 0x125457443958666)) (q (w 0xf742e44c7f955e 0xefc5d14c8187c2 0x4921dfc5670aca 0x2a3436f456580a2) (w 0xedc39d45678d9e 0x87e10f83c48e77 0x307a1e2c0d316e5 0xa8c5b14b73855e)))) (q (q (q (w 0x12de25b8c5a96c7 0x27fa257c4af14d5 0x62411e49ff9652 0x25a62708968847b) (w 0xeca268c17109a1 0x138438043b389c2 0x1c4e0b787128e03 0x30d2256c4ad1825)) (q (w 0x12ac6144a6b896a 0x134627184d09747 0x21aa317cb290c5d 0xc941ca44ab8956) (w 0xe5625a841c864b 0x2e8a1e8c4b907a1 0x3740ba441d8286 0x31dc46240dd81c2))) (q (q (w 0x12e65ac85de896b 0x1b72435caeb1155 0x272c5c5897d1566 0x13343674ab3821a) (w 0x17ec2f28b189827 0x7e260fc18d1382 0x28ec2964c35841e 0x2dbc3e7452d8d86)) (q (w 0x316e2cc853496df 0x2cc654389111661 0x218263bc54715d5 0x42d54c0b9816) (w 0x2a1c5988b448b57 0x2c8659089fe9663 0xd1a598cb311861 0xba416743478d42)))))))) (q (q (q (q (q (q (q (w 0x21ae43588a68d43 0x320e3e989230f9d 0x321642480650ea9 0x16b2643c5b70b49) (w 0x5d42b64c898672 0x323616f8c229917 0x2d12116c2470459 0x7c45ce4b45851a)) (q (w 0x323e0ac877a973b 0x2812648c5d11661 0x8cc2a083db0436 0x1b7a502c1f3073a) (w 0x1f4a649c109021a 0x5540a687b101f6 0x53433d87d2992b 0x32662eb8bf6992f))) (q (q (w 0x2c406d845317ed 0x81e10382d081b7 0x59e24181670cf9 0x127e1cc849f08f5) (w 0x270a33ec0f90dbd 0xffc1eb49c38dea 0x2bb42a285fe9937 0x16c423e82df193b)) (q (w 0x248c49889e10e0a 0x10744534c9f9216 0x1f1a650c7cf0f5a 0x2bb23a1c7d50e86) (w 0x23cc500890714b2 0x1fc4342868708fa 0x3272343c2df061a 0x24c438285b108fa)))) (q (q (q (w 0x1fc6024890b1246 0x40c08a8ca1191a 0x241e6488049021a 0x42407d85d71565) (w 0x1b3c07f8ca094b3 0x2acc34387f09567 0x12412385d114b2 0x44c64f86ce8d0f)) (q (w 0x91c64889070d0e 0x40c3ca46878092 0x34c06647f1821a 0x42407d8702819b) (w 0x1e5407f86b4920f 0x5540a687f1120e 0x31e2343c6870fe3 0x31e252cc103022a))) (q (q (w 0x1b7c559c11301fe 0x1a1c64a868714b2 0x29c0b180ea8d0f 0xec4df85fe98f3) (w 0x23c04581c9042e 0x24dc57583e10a8a 0x1220e4c90b0e0a 0x34c3b745ff8fb6)) (q (w 0xf6406d47db81f2 0xf841f58a8b0f8a 0x31a43e789371296 0x72206dc0510fb6) (w 0x1f3c3e68c830b62 0x4f46348b130236 0x4fc024824701b6 0x17fc0ac814d02aa))))) (q (q (q (q (w 0x12c0078c910d0e 0x4f408287948393 0x12412380db0392 0x5640a68155027e) (w 0x1be206dc6870bfe 0x564375809f019a 0x2a343e740cd829a 0x17fc0a680db019a)) (q (w 0x24c407c894881b7 0xb8c60481948393 0x31641688295012e 0x21d440188cb18ca) (w 0x215c3018621116e 0x1a4c1f08904832b 0x656446806f032a 0x1ec41728c390f35))) (q (q (w 0x295c03a819487b3 0x10402481c90fa6 0x656462890b0da2 0x1240ca810507b1) (w 0x65634380db10ae 0x72608580f71291 0x1abc1fb8513150d 0x1d40378069148a)) (q (w 0xebc0e487d300c6 0x21d440189151262 0x1240ca86df012a 0x19f204ac0db118a) (w 0x5343d887d301ee 0x25606d809502aa 0xf841f582691111 0xd2206dca8d122a)))) (q (q (q (w 0x1aec23883390d82 0x1b3a0cac1250702 0x30a43d64349951a 0x44c07f8a8d114e) (w 0x27721ecc0db0692 0x30ac44481950ba2 0x6565468899114e 0x65408089e510f5)) (q (w 0xf6406d8a8d0692 0x5343ca40db8bae 0x5343a1419582aa 0xf660a687c48693) (w 0x1dba1fbc14d0f9d 0x3e42ffc15502b2 0x2a341fb46038cf6 0x159a33ec6030cf7))) (q (q (w 0x36c33e813f12b2 0x1a1e0a686b48cfb 0x19ea349c19501fe 0x49a06dc0db0cfa) (w 0x1e6c48c86310102 0x29343b482e51216 0xb94154878f01a6 0x215c3d888ab1292)) (q (w 0x20608680f9021e 0x20436f81c91261 0xfcc03c408181b6 0x183434c8627189e) (w 0x1e600c80bb0c2a 0x1ddc54382e30b49 0x34e4858681151e 0x242c340807f061d)))))) (q (q (q (q (q (w 0xaa606d8a5880ff 0x278400682df167d 0x23c01c823904aa 0x1e3c3b481630116) (w 0x11fc1f080d300fe 0x200c498891508fa 0x215c1d488b910ea 0x12e02588ab0236)) (q (w 0x1fe3d882e50961 0xaa442b804b020a 0x2043e988c5012a 0x105c599404b81b6) (w 0x227403c804708e2 0x22dc43a88030446 0x1ae445583a914ae 0x245423f85d71296))) (q (q (w 0x2043e988ab1262 0x1fa03cc0db012a 0x2acc42b80790202 0x2043e9804b0dbe) (w 0x325c633404b81b6 0x1682025c0db0096 0x14ca03cc16f02e2 0x105c5f5407f8a8a)) (q (w 0x2924108823c8103 0xfe41b0409598de 0x198402540d38666 0x29241088c6e81b7) (w 0x8461ee888e8237 0x31ea154c45707b9 0x306c3af43a9934a 0x18360af89d08963)))) (q (q (q (w 0x189e0ad81590e8d 0x18c63e889f90f89 0x1f3c3ea869b0f89 0x332330c14d0f92) (w 0x1a4a066c0db0c06 0x3b233dc1950206 0x275c1b68371013a 0x10042b283dd0d0e)) (q (w 0x2fdc1a486610162 0x19ec5898c69027e 0x36c02580cd0bae 0x554381409d8ba2) (w 0x180c1a4c0fd019b 0x40434346038216 0x180c0ca8101820a 0x2d3a04ec0db013a))) (q (q (w 0x10044ab40db899a 0x19860a687cc8c07 0x2efa20dc41b0e1d 0x182c4f5467d8802) (w 0x1a4e0e3826a8c17 0xf52357c35d1219 0xa721eac31b063a 0xf6c35dc72909ce)) (q (w 0x1ca60f882628e1f 0x1d0e27384e90b0d 0x150a314cb730c51 0x2dec00a474796ba) (w 0x1e6e13882b28eef 0xe8243dc0d51499 0x322a485c333084e 0x17248ac17902fe))))) (q (q (q (q (w 0x24c604580910432 0x20f43ce8a111055 0x72c107872892af 0x1ca62c6853f0b0e) (w 0x6f40fd81831051 0x274608686dc9053 0xf7a4f0c1ef1021 0x43c36e49eb8746)) (q (w 0x29662aa87209423 0x233c44889f9115d 0x1f1439c87d09567 0x56c3ad4aeb8f92) (w 0x2cfe0ad875e9667 0x1f225aec15b0ecd 0x5343e84b73829a 0x280e0118a0296f7))) (q (q (w 0x902398c0230e61 0x1e325dfc02305d2 0xf3c2d64beb82b2 0x2b8657087d2879f) (w 0x28b2385c0230e15 0x33c0764a2d85ca 0x15544b14c09814e 0x2a261968a889837)) (q (w 0x30a63e283eb0fa5 0x1d4a61cc2470611 0x2ac2627c7650336 0x2142558c10301fe) (w 0x2b52632c25f04c2 0x1c5a44c7b84b6 0x222c62685309693 0x7bc0ba4c4d9122)))) (q (q (q (w 0x23140cd883e9907 0x2676011899c9917 0x1ec25e4cbc9061d 0x1a5437e4c8d82aa) (w 0x32465e586d08d2b 0x1a0a397c0230e5d 0x32564e48555077a 0x4ea480c0231201)) (q (w 0x8c227413b8046 0x131e01184c6889f 0x11ba261c0230985 0x8c236446f8046) (w 0x11ae011846a88db 0x1302262c0230989 0x8c22944c18046 0x1156011845488a7))) (q (q (w 0x11c2228c02308a1 0x8c4f144718046 0x2446011891093c7 0x2a524a6c0231299) (w 0x8c4764a958046 0x252e011894a91db 0x2a4a34bc0230d2d 0x8c1f24a938046)) (q (w 0x295e0118a5687cb 0x1a9a26ac02309a9 0x8c02446a78046 0x8601180208093) (w 0x248258ec0231639 0x8c37049218046 0x240e01189028dc3 0x248a582c0231609))))))) (q (q (q (q (q (q (w 0x8c12049238046 0xc601180308483 0x2ffa48cc0231231 0x8c53d4bff8046) (w 0xfa601183e894f7 0x308a05ac0230169 0x8c5464c238046 0x2cc60118b30951b)) (q (w 0x29fa618c0231861 0x8c2b34a7f8046 0x30760118c1c8acf 0x29e2543c023150d) (w 0x8c6054a798046 0x14b6011852c9817 0x306204ec0230139 0x8c0b34c198046))) (q (q (w 0x12e011804a82cf 0x14e2615c0231855 0x8c49b45398046 0x8e011881e926f) (w 0x114a40fc2330091 0x18a43de4c979516 0x122c5df4629970a 0xa7614e83da977f)) (q (w 0x12264ec2350091 0x26d422a4c9f80ea 0x217c03a87c2936b 0x18dc361846c9943) (w 0x1d1e0f887468c6f 0x1312651c1e90441 0x276a652c3e30902 0x26fc09a49db83e6)))) (q (q (q (w 0x32a61eb888e994f 0x2ab436ec0f70db9 0x56c3b58cab81f2 0x5643c881550f66) (w 0x1302656c14d0faa 0x4d2657c94b1306 0x2f2c3964085810a 0x2a4a659c5f11963)) (q (w 0x174c1af4cb583ba 0x32e61798b98996f 0x1cba1ebc36d07ad 0x2a2c1c84cbb882e) (w 0x32fe20b8470997b 0xe7a151c2a30bf5 0x2db440a439f876e 0x7e40018b2c902b))) (q (q (w 0x2db613b8856965b 0x206a660c2370091 0x81a40dc5af09b6 0x15541d04207841a) (w 0x74402443a18abe 0x330e494887283a3 0x5600780130029 0x13cc0cd84cd1081)) (q (w 0x105c2364cc589ee 0x331e20b845488db 0xef2664c9850989 0x1c82494c5551252) (w 0x28b2665c53d076a 0xe842fb4a2d9796 0x333e19f84f2999b 0x792668c0c314ad))))) (q (q (q (q (w 0x30321c7c38f0ca6 0x2a2c22a41eb83d6 0x194e65885ec88ab 0x12f252aca5517e1) (w 0x2d7a25ec387082e 0x16325afc941050a 0xe042374c0d8802 0x334e01980909963)) (q (w 0x2ab407c810912f9 0x5640a687830f8e 0x1ac6358869699ab 0x1e9247dc03311f5) (w 0x33565fb815519aa 0x52c3e380f71751 0x33543ae81530f4a 0x31ac0a587c712ba))) (q (q (w 0x52e66a875d027e 0x26025d4c10d12f9 0x2f3a4c0c03701ae 0x130a635c2df0296) (w 0x2c452b4cd58906 0x335e5fd87c70296 0x3366368814b19a9 0x52c31a86d119a9)) (q (w 0x336e5fb81071126 0xbc4186820b0be1 0x271430986e902f6 0x1b6c36980470d16) (w 0x1b0466a84830d1a 0x336c09d80b919b2 0x52c43087ef112a 0x20cc00b8bfb0f8e)))) (q (q (q (w 0x41c4498a77036e 0x2ff423241b797ee 0x1221b6c36d137e 0x336e5d28bfd95aa) (w 0x2241b6812d01d9 0x225c431802f19b6 0x29dc01b8bfb18d6 0x335c0e081c717ee)) (q (w 0xba0e0c1b71142 0x218c66d81bf06da 0x335c0e080f3112e 0x2fec6358a77006e) (w 0xdb65fb81b71142 0xdb404583730811 0x2b4096812f0bfa 0x22840e080eb01e6))) (q (q (w 0x218c01b8cd7036e 0x2fdc6358a77112e 0x4b462b863a806f 0xa9c16141b78156) (w 0x158c47080928383 0x2ac096863b0436 0x18e21b6c89710c6 0x3ac058813b121e)) (q (w 0x16c422181c106da 0x8e4478436d8296 0x4c426180930db6 0xdb42fd847d0d56) (w 0xcc0a5889710c6 0x165c159436d94ee 0x183c187841f0372 0x2bcc21c82f10d66)))))) (q (q (q (q (q (w 0x17ac37485f10002 0x1a2c4e280b9008e 0x1b6c369813b08de 0x1b5c31a89ab0d82) (w 0x22842418cd919aa 0x21843f7889506da 0x41c44987c70296 0x20cc5fd8c6b002e)) (q (w 0x15145fb8a77006e 0x2c40db80ec86db 0x22721b9c14b0276 0xcc0db441f9762) (w 0x4d41538bc6836f 0x11f42fd81b701ea 0x8e466983e1098a 0x228418780330296))) (q (q (w 0x18d434086d119aa 0x1f1c0a5836d06e6 0x2fec63581071126 0x2fdc53b8033006e) (w 0x22844c18cd4826b 0x70418785f90d12 0x4c42fe41b78296 0xf8466c808b1142)) (q (w 0x2c409d86c50c6a 0x41c44987c70296 0x29dc0198bfb18d6 0x1b6a098c13517ee) (w 0x17f44508cd511e2 0x6dc09880eb025e 0x31ac08388930296 0x2fdc53b8033006e)))) (q (q (q (w 0x29b420f412f826a 0x4b431d80931946 0x225c43180ad0156 0x4b611c8a770066) (w 0xbc430781bb0bc1 0x11c18586e915e6 0x4ec346868b11e6 0x18d436086db0daa)) (q (w 0x17e44508cd919aa 0x225409880eb0382 0x1f1c0a588610fde 0xcc41981071126) (w 0x4d4097812d14ee 0x2fdc5fd8c6b006e 0x147c2c7403782c6 0x16c2018092825b))) (q (q (w 0x4c60a58538825f 0x194a09ac66b0d2d 0x2ab45d441b78a8e 0x52c5f741c18212) (w 0xdce04b861086db 0x2f22201c2950c21 0xfac263441f83e2 0x2d3c2cc84708887)) (q (w 0x3ec3144563870e 0x18ec12b89d28b2f 0xbe44fd85f88b33 0x18e60f88a488c6b) (w 0x194e5b88a9d150d 0x141c1ef46c18296 0xa9c2fd873b046a 0x18e450d859905f2))))) (q (q (q (q (w 0x1b160648131113a 0xa0c2e380a90559 0x115c2b0859905f2 0x13f44be858f0b12) (w 0x27f444b8863035a 0x4c444e86c5046a 0x2a61b682390192 0x2a1c2ccc1bb0ddd)) (q (w 0x1fbc44a8293095e 0xc2c10486d109da 0x18ec0a58bcb0d02 0x1a045e481e913a6) (w 0x52c05488811796 0xdb411c80c90262 0x14c42a28bf88153 0xc2c5e482df03a6))) (q (q (w 0x2f2c34b86810cd6 0x8e40548899099a 0x225c0a5886306da 0x227431c889b113e) (w 0x8ca054c0c90262 0x160c530436d8b02 0x2f7a31cc1f10a7e 0x1b5611986c58296)) (q (w 0x142c36bcbcb1249 0x7c40f48abd0ddf 0x8cc098889d0192 0x252a3f7c0a90d8a) (w 0x16cc3f748e18d5a 0x2a644f80a91142 0x2a41be81f10da9 0x11f426240a98192)))) (q (q (q (w 0x260c2ef85b10caa 0xc34342868911e6 0xb7c4b9823907c2 0x18ec366851f17ba) (w 0x11240a586351582 0x22741be85550192 0x98c60d46358262 0x23e2342c3bd14da)) (q (w 0x16342c382390a16 0x52c43186850dab 0x17f422385b1112e 0x4c444e85550bf2) (w 0x6142aa8aba8d0b 0x10fc44947ef86fa 0x131423e84850caa 0x1a24440898308ae))) (q (q (w 0xbfc18680670f4a 0x1d741f087ef05be 0x218c28f826112e6 0x11241be88970296) (w 0xbe434246898472 0x2f72342c0c90c76 0x2a440c86850d12 0x7b42248131113a)) (q (w 0x18d61be80c90c6a 0x18d451e814b1205 0xf845b8468987c2 0x23c6362858e8fdf) (w 0x227451e86890dde 0x2dc231ac6350262 0x1a12344c3e10296 0xeac4b981ed0396))))))))) (q (q (q (q (q (q (q (q (w 0x4c444e80c91492 0x1b5a31ac0a90c6a 0x1bbe478850b147a 0x1a2431a8131113a) (w 0x1ce42ca852e8c6b 0x17ec449847d070e 0x1b5c17c85c7183e 0x4b428e863b066e)) (q (w 0x157c2b08c611132 0x163c2c6850b0a8a 0x20cc43180c90d8a 0x227c098889d112e) (w 0x19ac48f889b0d12 0x206444086350d2e 0x4c444e86ef0152 0x23c444e46358d12))) (q (q (w 0x17e236bc6890262 0x1b542d88a3d1772 0x160436046ef8296 0x147c34480c90dde) (w 0x1b06098889d0dae 0x2eb2377c6651339 0x142c31a8697123e 0x2264419819b0dae)) (q (w 0x2a440c86890d82 0xa14217881a8153 0xe1c358442f8516 0x8cc0f785508c6b) (w 0x1554217863b04ae 0x218c2fd85f90516 0x163c1f089028517 0x52c2af83370a42)))) (q (q (q (w 0x95c2e085b1112e 0x95c5fc88630b86 0x218c14585c30c76 0x227406480a9112e) (w 0x191212bcc6b0262 0x17d436a845714da 0x16c444b814b10c6 0x1d7466482c68517)) (q (w 0x1b5423e83e114da 0x225c0a588630bfa 0x8e4536858e885f 0x1546163830f0eba) (w 0x157c19b8521179a 0x16c42e0828b085e 0x227444b814b10c6 0x95c40c80a90262))) (q (q (w 0x52c43185508517 0xcdc2908bcd112e 0x17ec1e1889710c6 0x1f8a290c8190bf2) (w 0xf8411c82b3025a 0x2fd43858bef0cde 0x148421e881b04da 0x17ec23e814b10c6)) (q (w 0x2f8440c85f90aaa 0x20cc098889d0152 0x95c31d828b0296 0xa2e39f82dc825b) (w 0x61414282f90d0a 0x95c06480a9025a 0x17042178818825b 0x15844bc896d0b62))))) (q (q (q (q (w 0x4c444e812d05fa 0x29e2096c0c90152 0x2c8212bc8a10296 0x95a217c1f10b9a) (w 0x30643ae4257825a 0x52c12b87a5006e 0x52c5c28a56806f 0x3ec12b87a4887b)) (q (w 0xdc21e87c70192 0x25b4217823284af 0x4b405482570092 0x2a60648131113a) (w 0x165c3d2442f961a 0x52c01b89a7056e 0x2f2c34088330336 0x4b44508bf50cde))) (q (q (w 0x226421788190192 0x2a4098889d0a3e 0x2a637784f4806f 0xda217c19b14f5) (w 0x1c2a01bc14b17be 0x301c119443d8906 0x2274096803714c2 0x95c40c86c50262)) (q (w 0xe1c23840378192 0x20f4096c4170193 0x1f52098c8351062 0x1f143e487d1025a) (w 0xf5440082dc84af 0xf6c1db88f487ab 0xb641f4882a8a3f 0xdea290c2df03a6)))) (q (q (q (w 0x1c744fb437b91c2 0x2bfc23745518d02 0x252c17386b91086 0x20ac0e983e90a42) (w 0x20d440e81f10a76 0xe0401482370006 0x2cf2290c02b07be 0xac1ef85210222)) (q (w 0xf6a014c0030052 0x14ec2aa88e50816 0x15c442185fd0ab6 0x47c095815f0252) (w 0x4fc0028003106a 0x8e411b8029027a 0x14864a0882b046a 0x21c3a982e50c15))) (q (q (w 0x148407e8a310f3a 0x25040e982391056 0xa409e8237046a 0x676503819c8a43) (w 0xb42b8c7ef07b9 0x4f409f85210b2f 0x125438545218052 0x2c8c30e845a8beb)) (q (w 0x6f40d1893d0f76 0x17d4421460b8006 0x3f43ce860b0c77 0xf7440e847707c2) (w 0xc0de802d07be 0x1484014813d027e 0x18741de863a8c17 0x4fc417883907c2)))))) (q (q (q (q (q (w 0x1e745878029027a 0x8dc16c823501f6 0xc088881d005a 0x20fa014c60b0a42) (w 0x19ac29985470d76 0x2ad423788430d8e 0x147c1dc83810bfa 0xb64014881507b6)) (q (w 0xd74016823703a6 0x2074587879d06b6 0x182c08880fb106a 0xa60018521107a) (w 0x20a228fcaa71021 0xf741ed851f00a6 0x147c02788288a43 0xe8a305c0291042))) (q (q (w 0xed402889bd0216 0x2084290860b07be 0x21c13543b58052 0x160c4de809f027a) (w 0xf7429f839d0992 0x11cc28f850307be 0xa41198811046e 0x246441a4503876a)) (q (w 0x4fc2bb879d0216 0x7cc4de809f027a 0xf8401483b50a06 0x148609f8b708a3f) (w 0x90442182df149d 0x20d43ce8485177e 0x74c410882b01ee 0x28c401481f3137a)))) (q (q (q (w 0xf6c29d83930702 0xa61da85030a3e 0x252a0a8c15117c9 0x2672120c341192e) (w 0xed614683939366 0x131c26183ed0d45 0xa4418813f1922 0x20c41f685208a07)) (q (w 0x28b43ce451f8052 0x1d4c0af81111056 0x4fc28188350a3e 0x147e615883e8a07) (w 0x1de40a78ae504ba 0x27c55b879d137a 0x20c4087813d01fa 0xfb45b845218052))) (q (q (w 0x148430ec7530c17 0x18ee01488310a06 0x18ec0a980fd0f39 0x54e28185210ea6) (w 0x1e7431dc4851975 0x20d44af83b48c8b 0xda0a9c50302a6 0x14843a9450392f6)) (q (w 0x131c24283ed106a 0xa4418814f1712 0x2f2c36885030ef2 0x1fb40a985770f3a) (w 0x2a3a0a7c153006e 0x4fc516450385ca 0x1a1639889f88a43 0x20d456d8485107a))))) (q (q (q (q (w 0x1364290882b0222 0xc0a780291062 0x18720a9c153006e 0x54c3ce861d82be) (w 0x53c09f80291062 0xa430e883082a7 0x20aa30ec14f027e 0x18743ce85211042)) (q (w 0x20c20a7c14f02a6 0x20ec52180290482 0x54e0a788410b9a 0x163c2a8819111d5) (w 0x20fc09f825d046a 0xfb41f5813d0ea6 0x173441d834107c2 0x290c01488311082))) (q (q (w 0xa60a980b1029e 0x2c401486eb16e1 0x20c653402982a6 0xb9c65940838076) (w 0x54e2d9873c829f 0x16742d884790465 0x232c4ce84cd142e 0x234422480510a86)) (q (w 0xb7414486df04da 0x6a40d588c50142 0x105c26686e080a3 0x44c44e88d11156) (w 0x1b7c2eb85d10b62 0x7a40f788cb0ad2 0x6ac462805103e2 0xbf462840518352)))) (q (q (q (w 0x1460d0805105f2 0x248452b844d0dc1 0xb642b688cb099a 0x2d6464987d30282) (w 0x174426d889d11a2 0x314417b85d70f62 0x1440d481a10322 0xa2633881ab118a)) (q (w 0x11e607f81030dbd 0xa240f482bb05b9 0x148602782dc8577 0x174444e8cbb11a1) (w 0x44c455848b0bae 0xaec0bb85210dbe 0x14446981a11172 0x6a423c87b10512))) (q (q (w 0x8da0d0c23700a3 0x285c25a428985aa 0xb544ce842d0577 0x148613689cd0462) (w 0xaee5b382bb1339 0x60c29082891282 0x14fc15d428984da 0x7a411882170436)) (q (w 0x1754224828918a2 0xa0413680510ba2 0x12e417f8c8c8463 0x2f2c340871d0616) (w 0x10b2144c5d105be 0xa2461882bb96c6 0xaf40d081f103d2 0x14602885d10462))))))) (q (q (q (q (q (q (w 0x1e3c3e9814514ad 0x2c404f86df01ae 0x14443b81ef01ba 0x122c3d740518342) (w 0x4d429a409f919e 0x114c61f87c881bb 0x12a45fa41358722 0x68651d8bf0828b)) (q (w 0x16cc2ce42318b3a 0x10b62d9892e8513 0x27fa245c24714f5 0x2a4a0c1c1830ac2) (w 0xd5c28444a984ee 0x30c2e9889e86af 0xe740f985428973 0xacc165830a873b))) (q (q (w 0x10fc32a45218372 0x14d61fe84571382 0x2bc22b6c3990d91 0x72c4b9461d82c6) (w 0x21c04246898756 0x18be355862e810b 0x331a32bc2470cad 0xeec02646a38682)) (q (w 0x23410981f8809b 0x22b455488a88777 0x1ac612289e28d57 0x167e2cf84170d55) (w 0x1f543e789f50461 0x1aae17987488463 0x24fc4a3813b0fa5 0x2dc22946c18d16)))) (q (q (q (w 0x2cec4ed8b4c8d8b 0x1592072c6f501ca 0x160c13545658006 0x1b262e988108d8f) (w 0xf7236ac93307bd 0x103422741b38366 0xd3624e834c8daf 0x2b0224ec25b13a5)) (q (w 0xcc0b2473f8312 0x241a3f1c08f011a 0x7b42ac4801821a 0xf163ed83c483db) (w 0x18ba0e0c87b0381 0x1d0c34145599652 0xef64e483bc8c5f 0x2d22192c6cb0649))) (q (q (w 0x137c2cc4683831e 0x2d60a380b48b33 0x106a09ac44b0269 0xcbc2034147862e) (w 0x34e19480d2880f 0xcda194c333080d 0xc842d7433386a2 0x2c422844079036)) (q (w 0x1f6e11d85988837 0x1c3240cc9850985 0x10241ed481b927e 0x1f43e4440991ca) (w 0x2dc463f8b889053 0x28ec2cf89dc9067 0x317c2c3483994aa 0x2aac2ab8ccb0b1a))))) (q (q (q (q (w 0x2bf439886308aaf 0x155c52c46318f92 0x23860678c788aaf 0x2242475c8ff1811) (w 0xbcc42d48f18906 0x2be247ac9df0f3e 0x23c444148f98b86 0x240e2d2859891e3)) (q (w 0x2072483c341089d 0x57c4cf490f86b6 0x55e0ab8b709233 0xb4c173827711a9) (w 0xf4c5a842d385a2 0x24965ad88d487a7 0x2b3c41d80c30f9d 0x2dbc228844f0976))) (q (q (w 0xf9c5d744bb889e 0x2ae2497c4c3098e 0x17f2499c25504b2 0x3fc56c493d843e) (w 0x2a1a4bcc933032a 0xc24248824b1766 0x16ec4e286810c9a 0x6dc5f88bcb0b7a)) (q (w 0x1f2c3db87c10fa2 0x2a343e941b78fa6 0x1344298424b8f9e 0x19360c2897889a3) (w 0xb7435a8b5f16d1 0x40c050825d1266 0xb24111895b14c2 0x3ac05882b492f3)))) (q (q (q (w 0x1ad44ce80330cd2 0xa04141829b0f7a 0xa0e055813f04da 0x27d41c087b90f9d) (w 0xddc3e285310a66 0x26163e88bf10c6a 0x2edc3e384190dcd 0x173c397830705e2)) (q (w 0x14cc1c58afd036e 0xddc500871d0a62 0x1f445f886971796 0x1f5c57087d30526) (w 0x65432682fb12f2 0x1ad44c280170f92 0x74c08380ff0f92 0x1f5c570828305ba))) (q (q (w 0x193417d810312f2 0x18c20dbcc69032a 0x41c5588cd30802 0x4fc0db825d0f86) (w 0x65417d897918d2 0x25b41df41b78c9a 0x2ae40f480590442 0x25e409f81b71266)) (q (w 0x6de0ca864d05f6 0x2b8c110c1e10559 0x2c44a642838312 0xa0414d87bd01d6) (w 0xbec055828304da 0x1ad456f80ea8503 0x88c4ad80a1157e 0x97404182810592)))))) (q (q (q (q (q (w 0xbec08187c30f9a 0xa9c11040838156 0x6242b480ab0542 0x2e7c07340eb94c2) (w 0x18746018cd301fe 0x26fc2ac8a6d0076 0x2ac3e187cd0946 0x1ad45368cd28157)) (q (w 0x2ac49d80ff0b8e 0x1f3404180eb0466 0x20e17d81030f86 0x2dd435a803312c1) (w 0x40c04189331572 0x19340ca82fb036e 0xf72041c13f18d2 0x174c01b40ab89fe))) (q (q (w 0x40e2a2862e81d7 0xd040dbc4cd0b59 0x3cc15280ec8443 0x62c3a1826a8503) (w 0x18dc09d4283830e 0x5060a087a08537 0xa8652b80c30fcd 0x2f72152c1dd07d1)) (q (w 0x20446242ad84b6 0x227446888ab1196 0xe2e123857c85f7 0x22a44498221114d) (w 0x8640458266877f 0x99e15382a28433 0x2dc457484850961 0x2f45cd42a39712)))) (q (q (q (w 0x9d62518274854f 0x10665e5868112d5 0x214a258c1550edd 0x20f22acc855099a) (w 0x7744a145c795a2 0x18c626c85428c3b 0x1ff44ae80cb0b51 0x1a2413145a9949a)) (q (w 0x288c52c46378756 0x5243e9464d8aaa 0x120c65741498ed2 0x55e1f681568dcf) (w 0x1cbe09f899f18d1 0x2fba3e6c50b1535 0x8e4083895b9256 0x32b45f74979846a))) (q (q (w 0x6a40888978930b 0x41c088895a92f3 0xf84482874a92b7 0x13d2482c3db0222) (w 0x14bc11285450e82 0x1334482838117fe 0x191c122876b0eca 0x252c4c1895b0472)) (q (w 0x175434b866b123e 0x2e3c2e889790092 0x13d64bc80490222 0x252c4c180631209) (w 0x2d0a3a0c3990092 0x9144f187d70a6a 0x13a43a0874b0f2a 0x1abc22483250a7a))))) (q (q (q (q (w 0xe641ed81071256 0x17444bc804909ea 0x17ea192c1110012 0x102416c89c1087e) (w 0x14f42a18a2709d2 0x28c45a084490802 0x242e883990d5e 0x41c0ca8b708813)) (q (w 0x65221fc3e10222 0xeea27ac111020e 0x186c38743bb986a 0xbcc3d646af8baa) (w 0x2d8402447419192 0x1a2c11c8c33120b 0x41c3578bf517de 0x13d6204843f09ea))) (q (q (w 0x1ec405d82eb1801 0x22dc40187d3113a 0x1244a386c110ea 0x1f8c02e8213046e) (w 0x6545f78bcf0472 0xd34001843f0222 0x17445fa868b09ea 0x2f7c3f14213820e)) (q (w 0x18bc083821f032a 0x10fc08882130c36 0x24f2109c0030baa 0x8e416f808d16ca) (w 0x1a2c09f830f0616 0xeec0838bf51262 0x84c0d480250cea 0x102421f84f5069a)))) (q (q (q (w 0xc942e881110006 0x87e1a888fc8427 0x14ec55f43258a4a 0xe8c0f68729000e) (w 0xcb41a883fd128a 0x112410985270006 0x17540e684e70ba2 0x7b62ea81cd064a)) (q (w 0x225210fc21f0a45 0x137445188bb16aa 0x25c2d5432589c6 0x12dc2cd8451052e) (w 0x1d9c20b8081099a 0x18c3ae876b0ebe 0xabc47488dd11be 0xd34163874a869b))) (q (q (w 0x252c35c8a8b1626 0x1a5c48f8bf50d16 0x16821a6cbf11476 0xeee27988c713ba) (w 0x113a204c391114d 0x1026204859f0b2a 0x22b43d984850985 0x226a1ddc3bb0812)) (q (w 0xeec44c889f14e6 0x4fc07d833904da 0x3844cf802f057a 0x260c48f8a3b069a) (w 0x252c34b8bf11516 0x7140e78b0d0092 0xb2400b8b0f0a4e 0xc2ea850b0ba2)))))))) (q (q (q (q (q (q (q (w 0x1db21a6c21303da 0x1f63b5875f00fa 0x18c5c888290fad 0xeee5f88a3b00fa) (w 0x15c2204c3e1098d 0x73c017443f9626 0x38430d8527038a 0x7162ea821f087e)) (q (w 0x1d743d286b11141 0x22bc4f187a6839f 0x2494237443f997e 0x1f4122843f115a) (w 0x252c5f886b91476 0x29242a18381039e 0x267c09f80fb05b6 0x17442ea84490426))) (q (q (w 0x1f61368b970092 0xc52483a71929 0xeec5d241cf8012 0x9b403e81cf074f) (w 0xd44016802b057a 0xd345cb8049038a 0x17542248213043e 0x2c4a0e2c1ed0ba2)) (q (w 0x2fbc0e7c13f133e 0x7a434941ed8c8e 0x1240d48237046a 0x20e45f841ed83da) (w 0x235463b88cc843f 0xe44457434d918e 0x252c545821f0b66 0x22640db889a8777)))) (q (q (q (w 0xb545b3834d0776 0x1c1448f82bd04da 0x1a5c19c802b030a 0x207411c826b1796) (w 0x2e5c028823503d2 0x174400181a9046e 0x6de0f685d50426 0x1243ae814b1831)) (q (w 0x6741ed426b836e 0x308c16f85fb0e76 0x6764cf80fb027e 0x15141d188e30715) (w 0xc2fd85f90786 0xbfc4958b9885ab 0x1a2c0ce82d505be 0xb565e5870517ea))) (q (q (w 0xd363b280810ecd 0x1f3c3e480810fa1 0x30dc031834c8103 0xf8449b434d8102) (w 0x10fc3a0838107b6 0x267c07d813f1846 0x87c2d882d5069a 0x1ae4315804904d6)) (q (w 0x2fc451d82fb1296 0x174410985d5036e 0x6742d88922843f 0x3ec3d98cb911aa) (w 0x87c4638cad1722 0x2fd4345804905f6 0x17540db8bf11476 0x29ea0cec2130ba2))))) (q (q (q (q (w 0xaf40c882dd03a6 0xc015881c843f 0x9ac5e982bc84d7 0x84c001819d04da) (w 0xe2c0a4419d83da 0x4fc29f899f0a8a 0x29ec1f08bed03a6 0x6440d381b305be)) (q (w 0x174422482bd043e 0x2f2c382862b0092 0x150c1c08cbe8293 0x231c57688d08367) (w 0x2264576889c843f 0x1514435821f0366 0x12422482db0a7e 0x1c144a586b90c56))) (q (q (w 0x17442ea81b71796 0x1f3a0d9c19d0426 0x2d143af421f91ce 0x3044538821f00c6) (w 0xac1ee83e1174a 0x6cc0a480b101c2 0x2f2c5458705033a 0x6dc024862b1296)) (q (w 0x17442ea821303da 0xf840e78b708293 0x6ce01583dd033b 0x9b403e85d1074d) (w 0xe8c0df8689057a 0x86c1dc8a1d04c6 0x6741ed858f0b0e 0x84c00180490366)))) (q (q (q (w 0x1c3a03ec149038a 0x73c30d85d50fde 0x6760a4807d172e 0x1fbc14180d31029) (w 0x8dc30d85d5033a 0x73c10981a9046a 0x1f60a4807d172e 0x2dc20a4c62b17dd)) (q (w 0x321a0cec3e10e5e 0x21d440182090876 0x2a3c5f785df11a2 0x2fd434585e1100a) (w 0x2e241d78bcb0e3a 0x14e43c741b396e2 0x23120d9c72f0366 0x12439781b30a72))) (q (q (w 0x2f2c2a841b38ba2 0x8fc2db8c54836f 0x10ec1b483af0412 0x2f3c5f788ed150e) (w 0x7164568b8916e2 0x6740d9872f036d 0xbfc64a83a2833b 0x121446a87b301a6)) (q (w 0x22f465684c319aa 0x252c54589830722 0x2420083dd0672 0x1f420083db0c36) (w 0x7120d9c0030426 0x1f455681b316e6 0x120c0a941b38426 0xee41d185551142)))))) (q (q (q (q (q (w 0x227c449862f0a8a 0xc30d83db0366 0x6742e880490426 0xcca0a9c07d0802) (w 0xb040178aa3088a 0x9940c381bf1302 0xcc06b80910432 0x58c5da41b38012)) (q (w 0x54c55682130366 0xfda0d9c19d00fa 0x1f4a0dbc247126e 0x6de0db81bf829a) (w 0x2ab40d983e116e2 0x12403e819d02a6 0x1cbc5f741538baa 0x54c0d482350472))) (q (q (w 0x5dc15f82bc833b 0xe4445241b398ba 0xce40d98897117a 0x35c01985d1005e) (w 0x28a44a58a8b033a 0x6a411b8b6b046a 0x1f603e821302a6 0x2120a9c2bf11b5)) (q (w 0x24e405680ed0882 0x258402c82170116 0x6762e882908117 0xbc056835108c9) (w 0x1c0d389810582 0x65433081530116 0x73c01985d7133e 0xbe06b8009027e)))) (q (q (q (w 0x26b2045c19d0579 0x91c38440d78006 0xbe017872e82a7 0x53a0cec00313c1) (w 0x69e501870b0aea 0x14ca0d9c1590789 0x61433b41c58796 0x70c04e81b4839f)) (q (w 0x16ec47641b5804a 0x1a0418487e90d32 0x1c142bd85171796 0x2d3c3ff41c39796) (w 0x2fda0f6c16d02e2 0x2ab44e842138ba6 0x15b463a42198212 0x25740858a108437))) (q (q (w 0x5642028826843f 0x10ec1b4890284c7 0x23b454382990412 0x131c1d78bcf17de) (w 0x21e44038c910986 0x98e3c8826302b2 0x2dc423f83e70d31 0x252c4c18ca51712)) (q (w 0x9ae11f8bee84cb 0x1012141ccad0fdd 0x11c2148c827195a 0x252c35c8a570132) (w 0xb066568b70857f 0x108435980690001 0xb564138879100e 0x1634113807f1199))))) (q (q (q (q (w 0xb5424188d50756 0x113c05d80c1086e 0x19ac545882708a6 0xce41ed83810d2e) (w 0x260c261823907ba 0xe8a03fccad1296 0x58c2af808f00ae 0x23543d983ab0b1a)) (q (w 0xf6c2338483090a 0x33120b1c2630802 0x28c446685d713de 0xd644638163115a) (w 0x209c261807f113e 0x19944a58983195a 0x10041ee8339133a 0x261411c829111a2))) (q (q (w 0x114a03fc827182e 0x297c31b41638682 0x1a32148c5550756 0x1fc61242d58702) (w 0x3e436e407f904e 0x1f54655826285f7 0x3ec3d9433380fe 0x1f5417382f310b2)) (q (w 0x9146568bed00fe 0xd3641383330ed6 0x32b41a68a790f65 0x8645078858869b) (w 0x1dac4668bf50c42 0x98c11c82450756 0x2354141807f0faa 0x32b461188d1069a)))) (q (q (q (w 0xd366568bed104e 0x87c0ae811113cd 0xd3403f87d504c6 0xf6c2428cb0843f) (w 0x1fc3ea80fb0f66 0x252c35c88ad0506 0x257417d421f843e 0x98c10f89e702ba)) (q (w 0x87e1a6807f0faa 0x98c199821913cd 0x2e0c1a6807f0faa 0x235203fc21f104e) (w 0x295a10cc85917a2 0x1541c7421f8972 0xb4423782050086 0x18cc4c886c3024e))) (q (q (w 0x1562a2884a8087 0x116a093c3eb0be9 0xb9c1f4420588ee 0xa0e60d892884c7) (w 0xbee4b183bd0b19 0x2072199c46911b1 0x231a029c3df00a6 0x1adc42c434d93d2)) (q (w 0xe3e656807f083e 0xd321d3c7e9179d 0xf740c883390a0e 0x1fc1f5888f046a) (w 0x714447434d87c2 0x13dc11983dd03a6 0x1fc27e85cb118e 0x16342a286970cd6))))))) (q (q (q (q (q (q (w 0xd34468858f0a16 0xb041f0899d0cca 0xce41e58ca8838b 0x8d21dcc38107c2) (w 0xeac466807f038a 0x2674332834d11a2 0x261411c82c107c2 0x261411c807f164e)) (q (w 0xf841f58210838b 0x5ec5d38b888423 0x1ba4126824907e6 0x272124cbcb0d02) (w 0x231a0d5c1a90356 0x1f540dd84f7043e 0x216410480fb14ea 0x269c35b830b0f66))) (q (q (w 0x8d40c881ab1082 0x8e44ce86650446 0x1a04374807f0ade 0x71446a82491796) (w 0x22ec65682c1130a 0x78a10fc80710f2 0x2e42f38533008a 0x1f542ee82b7017e)) (q (w 0x29d407d81bb0372 0xc2c3d988590412 0xe3c46689a70d6e 0x88c45d8879100e) (w 0x267433488f300fe 0x32b437486970cd6 0x8d2126cbcb0d02 0x934420834d8356)))) (q (q (q (w 0x15bc124821f0772 0x1fc45d8879100e 0x261411c82c1195a 0x86210fc1c511aa) (w 0x74c29988cd173a 0x8d411983810a0a 0x15d4108888f07b6 0x71410f88d107d6)) (q (w 0x32b403f89850472 0xb041f086970cd6 0x163c055823480ff 0x71614183aa8157) (w 0x846196855f0c5d 0x1a3c13984150b41 0x1c0437d86fd148a 0x82c0dd85730aa6))) (q (q (w 0x29ec1b38047003a 0x28ec34b891f14de 0x133406e83ad17e2 0x87e2e7807e8433) (w 0xba45eb42338b66 0x29f45c082cc8493 0x93613b866f0c42 0x5d2139c5cd00fd)) (q (w 0x29ea141c0f901ee 0x271a160c3e9060e 0x13021c7c47f0902 0x2c412043338666) (w 0x4fc63483ab827a 0xeee09f87ec8773 0x3e41e1c0f70df1 0xee43c183c58776))))) (q (q (q (q (w 0xf0a1dccc690962 0x12c21e1c0f90fda 0x1e2a1e2cc69078a 0x105c03f83b90b9a) (w 0x1e0a1dcc3c50f06 0x2a2c1e1813d0836 0xee409f8c691296 0x16c01e43b98962)) (q (w 0xd2a01ec3fb0daa 0x1734229878b067e 0x11bc346852b00fe 0xe8c3c78435197e) (w 0xf8420089390702 0x1df401e8a5107be 0x4fc3bf87890f0e 0x1be401580b108ce))) (q (q (w 0xf0c09e80f70f06 0x1c1454586b901f2 0xee43c08bcb1296 0x4fc3138c690962) (w 0x29f411282cc807b 0x15140a742cd84ee 0x12c407e8c68867f 0x2b721a5c03d0f0a)) (q (w 0x20fa1dcc321063a 0x17621e1c78f016e 0x19bc5fa43c58b26 0x3d60e680f48797) (w 0x24ca0e6c517150d 0x25ac3df43f3829a 0x2d1c46543fb8fae 0x106e2d986e0882b)))) (q (q (q (w 0x8ac0a24421882e 0x1fa0a2c4a904ee 0x174403f442b8856 0xa16142807e887f) (w 0x1fa143c28700fd 0x170c03f44418b8a 0x11962d7807e888b 0x1fa234c5930b45)) (q (w 0x164c1be447f92ca 0x10ce2c9843286fb 0x1fa240c5c100fd 0x169c03f4427884e) (w 0x12de2c986d88963 0x112225cc5930c0d 0x164c50a44498b26 0x10c62c9843089cf))) (q (q (w 0x289a279c5930bc9 0x126403f44f58b26 0x13de2c9863c8933 0x2aea11ec5930479) (w 0x164c59844fd8b26 0x148e2c98c308a0b 0x12d2292c593183d 0x164c04a44b58b26)) (q (w 0x154e485807e812b 0x1fa2cac5930d99 0x164c1474407880e 0xf561ea807e851f) (w 0x8c212bc59304ad 0x164c39f42318b26 0x168e47c807e8b3f 0x1fa169c59305a5)))))) (q (q (q (q (q (w 0x164c192427584ea 0x169e2c98c70864b 0x1fa15dc5930575 0x255442b407f85ae) (w 0x164e001890e85af 0x4fc2d5cbdf0469 0x1706071813d0b5f 0x29bc24484870b49)) (q (w 0x158c444885d0f46 0xda462a448782de 0x130c5b88487075e 0x252c35c8bcb0da2) (w 0x6ec34b866b123e 0x2f3c1048a871472 0x174c5e481d317de 0x9c45e5871d0d02))) (q (q (w 0x4f409f85930566 0x267433480e301f6 0xa42e081910222 0xe52243c21f0bae) (w 0x1ebc4458485095e 0x5bc24388b51152 0x3ec00b85930566 0x644071813d027e)) (q (w 0x1ae45e586d10b82 0xa44ce86691296 0xe56088821f0bae 0xf7426480870d8d) (w 0xe545308adb16ae 0x13642e0802d0346 0x38c09e81110006 0xe562eb86c901c7)))) (q (q (q (w 0x174c10f8c1301b9 0x27b41c3839503a6 0x270c56d87071396 0x42408681790222) (w 0x175c4de40e381c6 0x96412a800c872b 0xc0f9881084ab 0x121e1e582b683e7)) (q (w 0x2c62244c2771299 0x6342fe85fb0abe 0x1a5c2668bba8993 0x158e444888b0abf) (w 0x19ac31a8b7f0a61 0x175461f45938d2e 0x215449088528b83 0x17162868a6e8b87))) (q (q (w 0x21544298c611055 0xf60ac803c8b97 0x32d22e6cac91711 0x78420345cf84ee) (w 0x117c27b821e8ba3 0x107e20f804889ef 0x32fa0a3c06b028d 0xd941c78a45008e)) (q (w 0x2ec0608b711712 0x17664a586b9076a 0xc222f2c401110d 0xa43de4607979a) (w 0x31cc2b54627901e 0x10045c98c0d09fe 0x31245f744ff846a 0x258c250823904be))))) (q (w 0x15ae0c589c10ac2 0x18bc315c3e1195d 0x11f42b5832704e6 0x9cc0c1456b8ac2) (w 0x17f4319c2170307 0x2b5c5610ad6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,107212048482320),(15,10847144907794660253719),(16,103375185313601849316196424),(17,414381199000682528),(20,100067303481398),(23,113811735502881),(24,481918149437308975),(27,14362787926),(30,10201292833),(33,567608602161276519391595796364699833180177),(36,1425454),(37,131956831871110),(38,111611974221965),(40,1080966727188471920),(41,1053962173465280683),(42,1085481871150817389),(47,1085497268072161425),(48,68727194746912),(60,203417369329699),(62,963884132261617799),(63,1139540460714762354),(64,7505070978810781734718419558088734),(65,6899870500373311791134),(66,66498631664601462463430801),(69,56221839838157080735432850),(74,76473450479738993033724019),(78,15436537990),(79,9298212941231439978587),(80,103366643761299),(82,57178295943190),(84,57181517660198),(85,8892267506062165672111),(87,1630433364417462346),(90,5838725145),(100,1558304301049856079),(102,702641815480746017),(105,76473450457222095818039496),(107,1053944579668435079),(109,109412029908202684592807978),(110,58830449360938),(111,8043748777478558138458),(113,118210050777247),(114,8670902060383414247575),(117,15503638614),(122,70427898747188300177637512),(128,986375190349922337),(129,1085493967993765997),(139,107214867251356),(141,76473450479738993235148974),(142,125903880405126),(144,321263112565330333312722423503567937839244),(146,1035945575932575878),(147,563012081130143773),(150,12765664871794137030735),(151,72845344589573134576918664),(152,856725237389638863760793460790),(154,103371201177208933120139334),(157,157232310509590),(160,107212852961311),(162,517946396431998998),(163,19109680895795185801375669406971191302),(164,131953073455136),(165,14362001441),(167,68726725247035),(168,32438814482449),(169,508963937866604576),(171,5301805073),(177,1540287703248658454),(179,563013731203121184),(180,80273610948643),(185,873790146729820294),(186,873792345753075846),(187,8412557571359201657000),(188,124804368777350),(189,14905419600110310195234),(190,873791246241448070),(191,873793445264703622),(192,873797843311214726),(193,1139543208688459890),(199,107214464712872),(202,10604478497),(203,1612345298024587305),(204,14942159963120948469778),(206,1035930730847658123),(207,10847144907794660253702),(208,371),(211,563012082002780192),(213,12282355879),(215,819750800968704134),(216,9335079442423026933899),(217,824246153116917788),(218,15436406921),(219,8855473070161667678241),(222,1053944579131490442),(223,131951999451169),(224,842260551761535062),(225,2535581007550024119655122025644066),(226,9335137998015148032176),(228,1080951331609247837),(230,925769),(231,131953543487632),(232,1035927981263085614),(240,245),(241,163425616307353245215308726278),(242,10994736874783114616842),(243,10994736881380184383498),(245,129204361732241),(246,1630431714076123171),(249,1058472368484507787),(251,8707921672960638042284),(252,1053937981860438154),(253,1053944578930204810),(254,1053944579064422538),(258,1139540462795317429),(259,172630640910381),(264,1139543212312625357),(265,15503671382),(268,1382802750310584181911351040286974821047517218),(269,8670987648569691291822),(270,9335151511563212128460),(271,1761394),(272,108203104115611853010952271),(278,1360149213027319846),(279,96768768655403),(280,70730646661362233630933022),(281,14429429877),(286,1139543209493766259),(288,56630687948822),(292,68723436568605),(293,131956831666206),(294,130872714015390714659561527),(297,18611220377559431438428876180721778719),(298,8412526042863006523531),(299,856725237389638850566653927454),(305,8389091370),(306,15052993574142812373024),(307,139102986379445),(308,13960339595),(309,3154452512),(313,1892466),(314,1139527816330846322),(318,11289668611578937106450),(319,11289920815357093109778),(320,7969808679346279465096),(321,873792346625646726),(322,102816485367922),(323,99517816004722),(324,1666400589322141746),(325,8633923006042299809964),(326,1540294300586926102),(327,1103481976277581939),(328,76473450479735695975235728),(333,3394610782210772688918),(334,9298244509318241714383),(336,7600878292671192629279),(337,981897978934591520),(338,58827899101231),(339,11437373171306787553299),(340,8892357580805170053314),(342,9335137998015349252265),(349,76473413581726355199197299),(351,409868250168680467),(352,265738219356995617),(354,76472970792329436844384458),(355,175925014822929),(358,777520040665260331767813251119),(361,11585690248621574250538),(362,190229135728731),(363,1080966175620202557),(378,2515266397298923014271456770277404),(381,9335137998562622144688),(392,80273610948675),(402,1666451723256750181),(404,131955691233486),(408,15369707734),(409,106397794961001806547247174),(410,132505715417264),(415,130300517253179),(417,14020088509202183315548),(419,15052930516600733884422),(420,8080390056899146465313),(421,10200817688),(422,12282364079),(427,8560329705973458714759),(431,1035941177416278150),(432,626470506145563411690359947458),(438,1085497817961980074),(441,2312442300355490579888528234397719),(443,3416427),(444,70428415323580756971954324),(445,3948067152569081397327),(446,15705333875),(450,1630361895557636173),(452,12322934004626561294410),(453,1657386792527724591),(454,12175256455500821782538),(455,14315123812294747291714),(456,1540294300586926150),(457,343),(458,968354193495605302),(462,1058470171138973835),(463,995415378242396298),(464,76473450488742895968469198),(465,1053962173263995018),(466,1053962173398212746),(467,15089999657226100555808),(468,581900130890490747562029564038),(469,720663358466613327),(473,307042076882487431396084695084),(474,63228026216470),(476,129205704024239),(477,118208171401249),(478,9335115465721481019580),(479,7261682063566961941832633420562511),(480,53199082463666751790989448),(481,8855256894083166822423),(482,126458199982195),(485,311),(487,13208377720165357969483),(488,465561775529117575924014466722377843097634),(489,72846451619424479909306545),(490,62871780418786778531545202),(491,977395482241876169),(492,113260301500449),(498,103375628089504463476916294),(500,4027015210),(505,6641625099887354978337),(507,126454441230369),(509,11807051216545395376158),(513,2312442301262406305528384630046738),(514,7583686688),(515,9003065067944904376434),(516,23624032288),(522,1080992568865276009),(524,8389091376),(525,68727195058258),(526,6107160605),(527,1441281085924556832),(528,563013181917323351),(531,120410819158130),(532,14942313105852063088706),(533,120410953375858),(534,1711436585595928635),(535,463901001410535466),(536,8117553798412569755763),(537,981901281160478835),(542,68725584298016),(543,1499250),(544,134704470073458),(545,193521630437408),(546,139104664068210),(548,15436898419),(551,188022327492678),(552,188022327492630),(553,188022327394326),(554,1932092074401251350),(555,8892357580805304344770),(557,139104060407989),(558,1135020363647705166),(562,1099002567986659442),(564,134704402956403),(565,1558296054712647754),(566,1558308699163549783),(567,190221686366282),(568,190221619183690),(569,11745444009),(570,127005405601927),(572,1080966725443305584),(573,120960977551507),(575,7158178972145177116786),(576,139104664330354),(579,3691298838),(580,63225878470678),(581,62125561430054),(585,15052993575241854238749),(587,132506990739537),(588,9335070435223637811314),(589,8412710713539151020189),(590,132506654728361),(591,76171182131347190535807123),(595,1085496717980590253),(596,63225878470698),(597,68727262109756),(598,106394770212927811797835808),(599,193519348686880),(600,16443138162),(601,1585329197416046624),(602,916151800253308249208303517746),(603,626468390451520031307223613555),(604,1103499570611110003),(605,103371644007166290231484498),(606,4243233072146943696927),(608,23623073872),(609,23623073824),(610,193520221159456),(611,23622975520),(612,76473450412170705508991157),(615,194620672491619),(616,7342541796896791240926692544692264),(617,194621209395299),(618,1504253408134668358),(619,7584055375),(620,1859799),(621,1859767),(626,124806650757288),(627,1139540462862499955),(633,1139543211641512051),(634,623994324019996184869802205299),(635,995414279334707350),(638,1139540460714754163),(639,5111763977948954719381432126767249),(641,175925820104729),(642,138554573111411),(653,13282160193960348811304),(655,1080963971429089312),(656,792375319070627035314632597536),(657,138554572169328),(658,626470505739608931382236455027),(659,128108541313192),(660,131957033337000),(662,1032479775976032704315389599826),(666,626470506330030856275813327042),(667,1657386792527716399),(668,925728),(679,13429734148749316948012),(680,226515570262048),(681,8634067138824910782578),(683,626470506330030860124707995828),(684,8634112156672665083962),(686,1139539913509036205),(687,517973337956999210),(689,70730646877534465519370282),(690,126458200187019),(691,1080990364205138054),(692,9335151511563211866284),(693,1139543211574141042),(694,1058470171944542347),(696,13893156896),(699,819742553893027894),(700,1139543212648243401),(713,69521277926230652866912298),(714,6936818044912748806259),(715,113810661761056),(716,277330306866150144393750085666),(719,9334894774494520754291),(721,1139531664151781490),(722,259998541189180248672323338274),(723,1103484175300837491),(724,72844938756699913473695889),(725,11745411104),(726,1612350795918622790),(727,11745411233),(735,13724936101522781667380),(736,8523377664426363838487),(737,70730646787462470421659686),(738,13208386732862775025702),(739,8634112154473641828406),(740,131955220938833),(741,7261682063565781206096727329161263),(742,981886983817609248),(743,517972784979566639),(744,1053959974643187826),(748,2332724719934071624302412618268703),(754,72845492303149400416706591),(762,68724845707293),(767,10470228001),(769,132505043869767),(770,2170465435547780508135207559380998),(771,491568),(772,14499438098204019736582),(773,5301862417),(774,968374535870193809),(775,14315123789751604543522),(776,2312442300355490579888528234397714),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,1040455772025438313),(781,132505044328583),(782,91277847448039477437923375),(783,3514655),(784,3547451),(785,21476384800),(787,100059182383134),(788,963870386419859479),(789,1712220),(791,1085497268005109960),(792,129207046324394),(793,1139543209560875122),(794,486447589735653418),(796,8892389113699277168815),(797,63228026216477),(799,14499591230488700059682),(800,14794739135668052885538),(801,14499591248083033849922),(802,6715317467600172802102),(803,131951059410991),(804,10884029392041627942946),(806,76473450479738995382894798),(807,11031603344631304355874),(809,16174678048),(810,1139544862318485724),(811,13577366650333239574575),(812,3481903),(813,3547439),(814,132505044336785),(815,3186995),(816,15369224225),(818,3449191),(820,3449143),(821,3481963),(823,3547447),(824,12685009069),(825,127008023109834),(828,8892371093803075444872),(829,102814941495329),(830,1085487920612253835),(831,80273610948709),(833,1026919682832433320),(834,58830046847055),(835,711649014735487009),(837,3547457),(840,3187015),(842,2990435),(843,424),(844,15052993570294320398402),(845,517970588104056911),(847,3318099),(848,1414199006430904349),(849,103367400792108542871592982),(851,4612172451171568713757),(852,8389353504),(853,702640715096104976),(854,3514703),(858,711649014735487006),(859,175930249535520),(860,3514715),(861,76171219020333936612565192),(862,1441220604195110944),(863,927841589400092719),(865,3416411),(866,1540278906014588953),(869,1139539913509396685),(871,1035908187906162790),(874,13893214406),(875,188030649032774),(879,1080944184179867760),(880,63779392733266),(882,15772434571),(883,8389353552),(884,175930249486368),(885,10671538209),(886,1396163716932059167),(887,359),(889,14564319433),(890,1695939),(891,1711436585595797564),(896,307042983687456028022492430370),(897,702641815480746012),(899,1053922586415644778),(900,508963937866612768),(901,6174670880),(902,1288077325875019807),(904,11745411211),(905,2028404386284037923462673126735878),(909,15705358563),(911,47833453879327),(912,8707921672962785788108),(917,175925820129309),(920,347),(922,14315123789751940145186),(924,481935743771099215),(926,68727262249052),(929,16175112400),(930,562982392235900960),(931,581900130816564151434351984796),(935,120410483581133),(936,13429788193594314203180),(945,810742502202146832),(954,76473450479740094625972418),(955,7600716163088030679087),(972,14905419600110645796898),(973,1396179110094872614),(988,127007486197895),(989,819754099772031030),(998,1612416773058781282),(1004,50033282252829),(1005,277330306866150144393750110242),(1007,100616052662425),(1010,1139540462862295197),(1011,927841588460568607),(1012,15089999657227509891106),(1014,118208238706823),(1015,1712160),(1016,12550455329),(1018,128655344132262),(1019,1085481323140030609),(1020,1414193508939948087),(1022,132502896590993),(1024,102815008604188),(1026,62129319567392),(1028,1085495618804785327),(1030,1135006073687965820),(1035,132502896558225),(1036,21542699040),(1037,1950106471098482719),(1038,1053962173465280650),(1039,11812552750),(1040,842273196547817526),(1041,8670987648019868237962),(1042,12214255649),(1049,1135020366265188384),(1064,837768498281513018),(1076,119859250954375),(1077,111230030877649032968880176),(1085,118208171548817),(1091,819734300642893855),(1113,1035926881885814886),(1120,132506990485703),(1131,57181517430822),(1135,196819561537571),(1136,64986551913254707258335368),(1137,13893189713),(1138,13893189833),(1141,4624921765511848427887129443590280),(1142,116),(1143,129206509478033),(1144,1135026966689980494),(1145,3449209),(1146,138550948626493),(1147,21542895720),(1149,7674534665130150518817),(1151,8412692696941886718105),(1152,7785381920),(1154,100617126207534),(1155,1540287703248683087),(1156,2892063),(1158,129207314800838),(1160,1024115),(1161,1049465169229701254),(1162,76171182131329593450250374),(1163,11745443879),(1164,824246153520488583),(1165,1080990364070625361),(1166,594245071879327059109264850984),(1167,3481959),(1168,517972787932479526),(1169,7785554023),(1171,1058466873409683663),(1173,86871888756769),(1174,118211393175687),(1175,123323420671525001649209376),(1178,129207784521837),(1179,62129319837744),(1180,8412670175645416308881),(1181,1139544860908806301),(1183,3547423),(1184,129205167055014),(1185,11142297321521979711530),(1187,175929444130848),(1188,1080983767806247005),(1189,428),(1190,3691397142),(1191,1139543212312354989),(1192,130306826453197),(1193,9298240006267967471818),(1194,1080949679992578107),(1195,777497073694674804765800972335),(1196,10738720915),(1198,87971601784967),(1199,10738720791),(1203,8043712770668483002454),(1204,277331515939597768003812868140),(1205,175930249535536),(1206,132503701938349),(1207,139104596893867),(1208,873778601320824878),(1209,1139543212648366288),(1210,7490080713748104462364),(1211,1139543212648317130),(1213,118208238706841),(1214,963850593868234838),(1215,65289669010057027776749704),(1217,3514721),(1219,3481935),(1220,563013731270230048),(1221,270248416456818720),(1222,8634112156677162000518),(1223,3367548648892260790728930442054176270729756678),(1224,3416379),(1225,86320656105530),(1226,981864992377716826),(1227,1134987379708313724),(1228,837749804301860922),(1229,837756952402509882),(1230,420),(1231,100616052662407),(1232,139104597278893),(1233,113813010128967),(1234,14765744323),(1236,8892393606303452627088),(1237,3383607),(1239,391843407372533791),(1240,16980418780),(1241,3449175),(1242,1292580927314640918),(1243,3383639),(1244,3088727),(1245,2547999),(1246,819735405792378934),(1247,9335079443521531822237),(1248,9335079443522806939842),(1249,932341339932147846),(1250,3416445),(1253,102815008604250),(1255,13356005721448725102666),(1258,3383631),(1259,1035945575462789254),(1260,76171182131347190535807180),(1266,1035930179346415677),(1268,1612350795918393382),(1269,8634058125027982229642),(1270,927821796849270862),(1272,132505110650929),(1273,8633787858466026315806),(1276,1558304301117038671),(1280,3481969),(1281,68723436552224),(1282,9298240006266692165771),(1284,25233956979),(1285,1139543212648267957),(1286,127007553347719),(1289,11745411121),(1291,3449203),(1292,118211460325511),(1295,8892267485169968095368),(1296,8670987639222433071242),(1298,1058466323385409671),(1301,13892149319),(1303,517946946456313888),(1304,129207314809039),(1305,1139539913509298381),(1306,1396146124410445865),(1307,1058470171944542378),(1308,25233875029),(1309,3416435),(1311,13208332681418425950255),(1312,1134993975368638494),(1314,14351864145614343323654),(1315,13651108582383788974135),(1316,1139543212648317098),(1317,1666447868322136114),(1318,87421443293329),(1321,1666456664415027250),(1322,63779392602162),(1323,2147737622),(1324,76473450479738995181469900),(1325,932356185352691847),(1326,391843407506702367),(1328,129205167063215),(1329,65893320060417479803330592),(1330,1657386792527921231),(1331,76472970792326687528386754),(1332,139104597278781),(1333,1558296054712639567),(1334,8892357580805304238225),(1335,13208386729564038815782),(1338,2271877479334687806636249575604240),(1340,8388870173),(1341,26391433527334),(1342,1396179110363324454),(1343,563013732679901276),(1344,206716575572072),(1345,62129319985222),(1346,11806479189566281744401),(1347,104),(1348,121510666248348),(1349,3514711),(1350,925799),(1351,21475328025),(1352,129207314800721),(1353,3959832618),(1354,47832447205401),(1355,11437508310083813433366),(1356,8892366589103936454790),(1359,1053963823470960778),(1360,132505044304017),(1362,1049465171377447046),(1364,13651113095330943262770),(1366,87421443252359),(1367,1135020365459718225),(1369,104581381609640746623664220),(1372,810742502202261534),(1374,9298244509318241452204),(1377,837765749569536138),(1378,138553096110173),(1379,927843787483856943),(1380,981886983817895994),(1381,1139543212648366256),(1382,128655344107691),(1385,1139513522210095274),(1386,96768768680071),(1387,127005338452103),(1389,71032730812578761746538634),(1392,8855491084563197567006),(1394,96768768532615),(1395,8892141388779454971934),(1396,927827294809628700),(1397,70730204155700334916419614),(1399,8892141388778314014750),(1401,117570471175457090184601610),(1402,1139544862318485692),(1403,11585037196439035723823),(1405,13355929156955920621615),(1406,1135026963468754974),(1408,15053101674829869383732),(1409,76473561164692741804105885),(1410,393241),(1411,131957033410728),(1412,7305734908138730094727),(1413,127004197142558),(1414,15637799081),(1416,752181411381821518),(1417,10604380193),(1418,1080977172481056822),(1419,65288783476248604570755208),(1421,3506207),(1422,8389001245),(1423,130305752514731),(1424,76171219020333934464827560),(1425,8633913992795529773191),(1426,108202698242195238399959087),(1429,8892393618396671246511),(1430,70730646913613844503167147),(1431,936862528054157394),(1433,113259361976353),(1434,100615917846558),(1435,8892267487368991449233),(1436,114363102445643),(1439,119856431841313),(1440,129207314800841),(1445,6789226075725204021383),(1446,1058472370632253579),(1449,1139543211641249949),(1451,1062978719843836079),(1454,128652524994593),(1461,100617059377297),(1462,8855274888140710928435),(1464,655392),(1465,119857371365409),(1467,1026919682631098536),(1468,8486430115490425069607),(1469,128653464518689),(1470,1035945575932575883),(1475,8633913996085943459883),(1476,753696),(1477,8043483057952845250653),(1478,1135020366264770638),(1481,1085495067438088337),(1482,1396163716931960863),(1484,1441214007192444960),(1486,9298240006267967332527),(1487,7932973744041330139274),(1488,11807051242930184871984),(1489,6107168797),(1491,14942425704639981224002),(1493,747805852612901954708832616486),(1502,1058466873409659027),(1504,1085496717511090321),(1505,1067482318263410859),(1506,1067482319001608397),(1508,175933605888032),(1509,413),(1510,321),(1511,491552),(1512,8389091360),(1513,8634058125025498710151),(1514,70730646931628243549544618),(1516,563013179299782688),(1517,139104060121269),(1518,9335137998015349260457),(1519,1450016),(1520,1548320),(1521,1974304),(1523,1810464),(1524,2072608),(1525,128653061865505),(1526,4026925088),(1527,393248),(1528,416),(1529,63225945612343),(1530,432),(1531,14362820694),(1534,96768365748270),(1537,65288746582760457151651976),(1538,1135026965079048224),(1541,188030850195478),(1542,1085497266461343889),(1543,108202661326189092844003375),(1546,1035907085978181711),(1548,3154378769),(1550,12987642854858214735904),(1552,981863889644429391),(1555,626470506071704371203474423965),(1556,1080977170870444062),(1557,7583948832),(1558,1139543211641364653),(1559,1080977170870698031),(1562,1053939631262097546),(1564,175929444237359),(1565,25233883237),(1566,3080293),(1568,7674768860558251925640),(1569,309515236398254127625273671714),(1570,7674750846159474008204),(1571,7674566196924947456136),(1572,10470162465),(1573,13208332681419566997542),(1574,896344759624742151614636867626),(1575,8486322008206566809616),(1577,111829881506892948957519927),(1580,1414189110826254383),(1581,109412029908191688335450154),(1585,1134993977180651599),(1586,8892168412026620747834),(1587,131951596797985),(1588,10604445729),(1590,9298212957725321977899),(1591,76473450479738993033724076),(1596,55616380669045303061651592),(1597,132502896582791),(1598,9298217472871969300561),(1600,131954684067921),(1601,7158178969948368552070),(1602,927843787483856927),(1604,1612398075589746786),(1605,8855473083357954695207),(1606,131951865233441),(1607,102264782405665),(1609,1080966725577523312),(1610,76473450479741192996667580),(1612,12483747926),(1613,932356187030601873),(1614,11812519982),(1615,11677589535),(1616,113262785183791),(1618,1585317101915709472),(1623,753744),(1626,58827831918639),(1627,968387183005720710),(1629,63228093358167),(1630,1932107468168159302),(1631,1558308699096408138),(1632,11409866798),(1633,15839289450),(1636,176477790928928),(1638,76473561187221736735260878),(1639,13208337187768711700553),(1640,47832447057951),(1641,7674638256168789745799),(1642,193522435842080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18de3cf8155179d 0x1a2c02482cd0611 0x932184c6210cde 0x2fd411e82df042e) (w 0xb7c5fa83090ad6 0x131210bc56b047a 0x11f44e087a102aa 0xb7c10b86368613)) (q (w 0x15ac11e830305fa 0x139c1818a88842f 0xc0e1978561047a 0xf844d0847d195d) (w 0x2c0c624825f0b1a 0xc0c47685b10ac2 0xbf427e4303842e 0x19c402442fd8312))) (q (q (w 0x158466182df0062 0xc0c4238277047a 0x17e217ec56105fa 0xbf4319856103c2) (w 0xbf60aa879e83c3 0x60e0f08bdf0305 0xc0e5ca8a7d0f7d 0x60c0f08be10479)) (q (w 0xad400f82b28307 0x240078686803f 0x52c05883b483c3 0x2f6c03f88e118f2) (w 0x2baa03fc3010076 0x4c475423d829a 0x105c14384068ac3 0x15542f9823d081a)))) (q (q (q (w 0x12845b9847d00fe 0x26fc01d85610296 0x4fc58980130cc2 0x49203fc4a518d2) (w 0x15541d183d70cf2 0x29b4250800b000a 0x129401d85610946 0x4211ec013137e)) (q (w 0x161c12f837917b6 0x1fdc11e805f181a 0x198453689bf027e 0x29c25180131626) (w 0x24a03fc07f18d2 0x42049c25f00b2 0xec03f8093143e 0x198463489bf14da))) (q (q (w 0x128c009813f1626 0x50c3814011832a 0xd4c0cd83f680ff 0xac33780e7056e) (w 0x2c42c0837f17ea 0x16fc2ef402b97b6 0x105c20784290e2e 0xf64575871d07c6)) (q (w 0xa4c3798bcb195e 0x1f043e585e315de 0x15e458983630f92 0xcd463484630296) (w 0x129419b84a108fa 0x5340ca84a30f86 0x2c5c01588248127 0x2bbc0248c030502))))) (q (q (q (q (w 0xec049809104ba 0x4fc5898c6914da 0x5343e183370022 0x19840ca84a3094a) (w 0xae18382cc8023 0x3c009807f0f85 0x10dc48340938012 0x104421d86e081cf)) (q (w 0xa1e1b48cce847b 0xaca149c4170041 0x19a425481d3122e 0x20c2166c277133a) (w 0x5421a9c8250a3e 0x1b0c0964151848a 0x1c1c0888bf1132a 0x4b608681091622))) (q (q (w 0x4b41dc810902e5 0x2504096c10d035a 0x1c1c1c389ec82e7 0x1cc408489cb197e) (w 0xdc09685aa86f3 0x3442ff437f8baa 0x4fc09e80fb06f2 0xdc0b9837f021a)) (q (w 0x72c58340d18baa 0x28341ae85090b0a 0x320c2d789588397 0x8d406886f50396) (w 0x4b40b9837d046e 0x34602485d5006e 0x153a096c4551295 0xc120b9c4cf0d2a)))) (q (q (q (w 0x17e40c5818d0266 0x4ce4d884e909d6 0x26c20e5c8190615 0xbfc3d5815517ce) (w 0x4cc27484eb0bf2 0xc162a3855e8267 0x62c0c38a8d1165 0xf843a188b9031a)) (q (w 0xe9c28a85dc86f3 0xf5e488880c86ff 0x61c0c5818d0266 0x101c1398378880f) (w 0xf5c139437996e2 0x6340c581870266 0x29c06580ee880f 0x2ab404e811d0586))) (q (q (w 0x1eac3c4876301f2 0x19840aa815902b6 0x62c0c3818d0662 0x29e2038379027e) (w 0x4cc05383d7043d 0x29e0c6818b030e 0x181a077c47d0c01 0x35c04e411d85be)) (q (w 0x61e1c984508267 0x26e42f0418b8f8e 0x101442b418d88a2 0xde620287d28663) (w 0x23fa19bc0a7066d 0x29c25b43d7814e 0x103e05389c0880f 0x6c2162c0a70589)))))) (q (q (q (q (q (w 0x29c00641b1814e 0x1e0538006801b 0x126a208c0a70ee9 0x29c4df4437814e) (w 0x126e0538a6688ab 0x5da22bc0a708ad 0x29c5bb4177814e 0xd8605383608947)) (q (w 0x29b2069c0a701a5 0x29c34144a5814e 0x133e0538938896f 0x309a274c0a70a69) (w 0x29c2ab44eb814e 0xaa605382a88a3f 0x71229ac0a71655 0x29c12a41c5814e))) (q (q (w 0xc26053830884ab 0xada053c0a70ac1 0x9cc3e7454f816e 0x1b141468a8709e2) (w 0xabc3b886290a9e 0x252c5458bf50cde 0x30c60544f18f8e 0xc6420d455790c2)) (q (w 0x113c430441b862e 0xc4c4a58a8b0ba6 0xb9c3fc4561862e 0x8e416f81c48ad7) (w 0x291a2bcc30f0616 0x28c22c0c3170632 0x6842c044e989d2 0xc5c1c9844e8b03)))) (q (q (q (w 0x87c1c9c8610626 0x2fba2d5c5810b0b 0x9743ab85af82b6 0x2d5c1b6858f0472) (w 0x11242d5884503e2 0x21121b6c5610b0a 0x161422485810c72 0x13e21b6c36d0ac2)) (q (w 0x204c2c2c19b0dde 0xc64189836d0b57 0x16121b6c56110da 0x161643683190626) (w 0x19940e9891709f1 0xc54189899d01ba 0x21b41b688710632 0x158443685ab0ac2))) (q (q (w 0x21b21b6c3190626 0xc6418982730b5a 0x4440ca45618dde 0x11f423588650942) (w 0x10142d886b90bf6 0xc6418a86e11296 0x4741b68875062e 0x21d4123841b10fa)) (q (w 0x21d208ec81306da 0x47608e836d0ac2 0xe644ec8bc50a79 0x11ae2c088448837) (w 0x2d0424d411d823a 0x1612215c42b0732 0x476409811d04e6 0x21d418c83131505))))) (q (q (q (q (w 0x2192189c86d06da 0x2b5c1888471022a 0x158618b831503e2 0x11cc2cf8ad30019) (w 0x2b5c4e7831110fa 0x37434b81d30cd6 0xc6418a856110e2 0xc4c1b68875055e)) (q (w 0x3608e894b0d72 0x3413681a10b41 0x3623583170632 0x1f04085847110c9) (w 0x2a2c18b83150aae 0x342e9894b0d72 0x3618982730626 0xe4c00685d71059))) (q (q (w 0x476252858c801b 0x17842ef85b70b31 0xc4e1f184c48623 0xe641ef84590589) (w 0xc5623b85fc858b 0x78218bc4011431 0x56c3ac43198026 0xe4e2d7876886db)) (q (w 0x291222cc4051119 0x11ae006807300da 0x2fbc04b82950e6a 0x20fc64582b70566) (w 0x116420288b71006 0x11665e7899d0cd2 0xacc57982950c1d 0x8fc1148069056e)))) (q (q (q (w 0x2f3c5f786690476 0x20fc40188b7133a 0x9ac30b4557801a 0x282a135c00d04ca) (w 0x7d452445618c9a 0x5c462587fa83eb 0x2bcc1c7458182d6 0x2dc45c483e700d6)) (q (w 0x158428f4585801a 0xad44dd813a8a3f 0x1c0bb8ad2856b 0x158616b8bce82ef) (w 0x146a2d5c9090985 0x133446545af8de2 0x324c16b81ca8c03 0x72407b8c8d000a))) (q (q (w 0x72e2068a528393 0x153a16bca130091 0x34302454f8336 0x600680008c0b) (w 0x1852309c00d0c25 0x342144615801a 0x18ce00686988853 0x291231bc00d0c85)) (q (w 0x343044639801a 0x78e00681e28c13 0x25a22d2c00d0b49 0x345d3463d801a) (w 0x1936006898e8c87 0x6621e8c00d07a1 0x345794199801a 0x19c600687128cc3))))))) (q (q (q (q (q (q (w 0x124a1d9c00d0765 0x344974493801a 0x99600682648ceb 0x8620e1c00d0385) (w 0x346214219801a 0xe3e006838e8cef 0x121a006c00d0bb1 0x121e41f80491916)) (q (w 0x492068c0e301a1 0x32641cd80030896 0x2df2071c1150baa 0x15b44c645d98736) (w 0xc339819d09b2 0x1c4226cc0e30736 0x136409283df0a0e 0x1c3226cc39b0006))) (q (q (w 0x2622283c0c3136a 0x18c45a64495892a 0x1f5a318c04f0736 0x1d9233cc7950bea) (w 0x18c3b38c4f1242 0x87c211849b0cf2 0x49419c83e108ae 0xf7c49588e507b6)) (q (w 0xe6c00780030cfa 0x18c4087810501c6 0x1592211c4d90092 0x15241c64565843e) (w 0x185457d80dd0d4a 0x20f441f8b871056 0x30c05d87dd0b8e 0x210a1c6cbf106ee)))) (q (q (q (w 0x188408289570362 0x18c4071811517ea 0x248233cc4d90092 0x66c30a850f068e) (w 0x215c42987e10b96 0x6c446743478b9e 0x21543d782770d42 0xdc33c80b9068e)) (q (w 0x18843328019071a 0x15945fa899d14ae 0x41402084670792 0x18c421184d90092) (w 0x114a0d8c0e3022a 0xdc33883450032 0x87c1048a8b0486 0x2a4c152894b14f6))) (q (q (w 0x1f4c0ee819b0b9e 0x1f2c3e887cf0f7e 0x9e415c42438f7a 0x2154037819b068e) (w 0x2fd4337814510a6 0x112c09c899d0cca 0x6c441285650bb2 0xf2431884230486)) (q (w 0x136402480e30082 0x1e7a020c10f022a 0x41408a81450286 0x209406184d90092) (w 0xe6c0208673006e 0x9cc020413981c6 0x132c525849a8287 0x92450b856d0fae))))) (q (q (q (q (w 0x173c13b899d0fa2 0x50c09c87950f7e 0x1364024800f104a 0x23940878115020a) (w 0x1f5a09cc0e30736 0x1684206849b0d4e 0x150426585450342 0x173c13b87d10ada)) (q (w 0x13c26c8049001e 0x4e41ed83e111ca 0x1e541cd80e30f7a 0x45408787bf020a) (w 0xfa2027c04104e6 0x141c5c3882b14d2 0x126c207840d0972 0x1364024800b001e))) (q (q (w 0x4e41ef833911ca 0x1043398037009e 0x4540a180e30736 0x210c17483e88017) (w 0x1245c3879d1056 0x41426c800b19a2 0xdc0278139022a 0x38c1cd80410ce6)) (q (w 0x2c280856c8017 0x2e1cd804107be 0x5e40058bbd0751 0x1f5a020c47b0016) (w 0x6f4024404f829a 0x4163778a6e81c7 0x12da09cca970bbd 0x22e11a808b038e)))) (q (q (q (w 0x3e40a1c95d0dbd 0x68652e8212828b 0x270a0d8c6390c1d 0x6f607c895d12b2) (w 0x1a1a11ac14d0f7d 0x23c669805780ae 0x2c4c0ca8c69027e 0x1edc48883d08487)) (q (w 0x252c38f86ad1516 0x2b2a124c3410dce 0xf6207ac41101ea 0xf8420088250492) (w 0x13c21a809116d6 0x4bc19580ad01ea 0x31a45898039032a 0x12741fb825b027e))) (q (q (w 0x15c04440f58296 0x118405380ed01b2 0xe409780ad01ea 0x2c4c12d819518d2) (w 0x12941214057827e 0x242044cb1303c2 0x15c0448013094a 0x96c5898c690072)) (q (w 0x98c4cb4039827e 0x2260e984a880af 0xabc4cc89bd04e6 0x4be51081fc81eb) (w 0x5d407a85d5105d 0x6bc294850881eb 0xa6a0d7c1f112ee 0x217a0fec47d03c2)))))) (q (q (q (q (q (w 0x1f942a28635103a 0x25f420b80c303fa 0x1ad4383831b0ba6 0x6140d781d3137a) (w 0xc9c18d831d0baa 0x264c07a817902ea 0x88c06882c9020e 0x6140d781f904e6)) (q (w 0xc6c18e80f50baa 0x6240bc8175064e 0x11f42d5870c83fb 0x174c218897d0487) (w 0x1ad40fe81190126 0x26f4195827301a2 0x6bc0c481f90446 0xc6c18e85d5030a))) (q (q (w 0x3d40bc8175064e 0x142c061818c8127 0x69406885090d6a 0x26f418d81790446) (w 0x15ea08cc18f12fa 0x29ec38281910c32 0x151436f82471796 0x124203853d12ee)) (q (w 0x11a420b896f0232 0x74c2e9827312fa 0xc74195831b02f2 0x17540ba899501ea) (w 0x19ec12140938126 0x1ad42e989a512fa 0x3d40ba80930222 0x25f2049c5d5137a)))) (q (q (q (w 0x41c0a085d319a2 0x44435a85d5137a 0x21ca07ac17501ea 0x271429685eb126a) (w 0x16cc2418bf1063a 0x5e42e9897d082e 0x3d41398997132a 0x157a049c09302ea)) (q (w 0x162443b40f58432 0x85453d850b0ae6 0x7e461a855f020a 0x66c0ba81d30e0e) (w 0x12404986cf137a 0x82401e826a8233 0x120c39e85f10b72 0x2f2c396867f02d2))) (q (q (w 0x5844af86a28283 0x4444ca81410382 0x1bd44f68ca10eee 0x265c4a58a7b1516) (w 0x1514024819b12ee 0x50618e81790a7a 0x1240cd848b0091 0x26f408c81410dbe)) (q (w 0x4bc04986cf03a6 0x4660bc8175063a 0x25f407d8b8b1975 0x32840888395132a) (w 0x4bc08c82af0dea 0x1240ba831d02f2 0xf842c888768233 0x2c941bd83890a16))))) (q (q (q (q (w 0x87c4be4141870e 0x4444ca8141030b 0x252c34b86ad123e 0x7e461a82151942) (w 0x10fc4de80490e0e 0x5e40ba831d025e 0xf2404986cf0232 0xf2465080488283)) (q (w 0x63632c86968313 0x5e44bb822d0dbd 0xb6c232418f863a 0x265c241873d0b62) (w 0x4444ca818d031e 0x50429e85450312 0x26f40cd831f03a6 0x5d418e812f087e))) (q (q (w 0x24c367811902f2 0x1bd442f41198092 0x4660ba8119025f 0x992097c12f02e9) (w 0x2664549827b0c2a 0x19ac06d887303e2 0x19fc0b481d30d2e 0x1b3c097811902ea)) (q (w 0x6120a0c9950126 0x10fc41741858186 0x5040ba8a57030a 0x1c6097807100d6) (w 0x2c41f68a4d0eb1 0x1b143bf816316e2 0x252c545834102ea 0x50604986cf025e)))) (q (q (q (w 0x25f40a0809d105d 0x1f0c0ba8093043e 0x25f2038c17500e2 0x26f20a0c5d70d36) (w 0x7c44cc81410952 0x1a5c33580db10e6 0x1b3c09781d300e2 0x5d408c89950126)) (q (w 0x87c0b1897c80e3 0x2a2c07d899b0952 0x4bc0e989bd1296 0x10fa0a0c0930d9e) (w 0x25f41a0812d082e 0x1b3c09781410bae 0x1c406689950126 0x24e038813f12be))) (q (q (w 0x1c404981e102e9 0x21dc02a853280e3 0xc2425983e1079a 0x29e443f89a508fa) (w 0x252c34b89830cd6 0x1c1c381832703a6 0x1943ac81e10772 0x4bc03886b50232)) (q (w 0xb24233899302ea 0x128402b405580e2 0x5d403889a5022e 0x15602a899903a6) (w 0x3f438182e507d1 0x154088899903a6 0x128408b405580e2 0x2db441f4057934a)))))))) (q (q (q (q (q (q (q (w 0x24e009805480e3 0x262a066c4ef0b39 0x19841c7411785be 0x22fc4c1806b095e) (w 0x12208cc4831016 0x282c42d412d94c2 0x13220a0c47d0906 0x1220b1c30108aa)) (q (w 0x6e453a418583d6 0x2fbc15982e105c6 0xcc14041898616 0x122410f418d81b2) (w 0x7540ed8670831f 0x188416783e9034b 0x2c424441af97ea 0x75648887b48383))) (q (q (w 0x25fa0f0c15b0ec9 0x16419b800706aa 0x2c4a02cc00900b6 0xeec63483bb11f6) (w 0x7f61dd8c6883d7 0x3cc07680ad00b1 0x3645898033031a 0xeec09f81eb03fa)) (q (w 0x310202cc3bb032a 0xf5c0ca8b130066 0x1641dd8009027e 0x2c4a02cc3bb18d2) (w 0xcc63441eb8776 0x122019c3bb03d6 0xb0c0e38ad5036e 0x3cc0c683e10bae)))) (q (q (q (w 0x3b405684a50ba6 0x31a4019813f01b2 0x241dd8b13032a 0x174c1fb403380b2) (w 0x1294056c1bf151a 0x2406ccb1308c2 0xeec634803300b2 0x1660ca81010067)) (q (w 0x164085810f0691 0x25ec2ff40598066 0xf406f40ed827e 0x3e402c86eb01aa) (w 0x1ff4024403d81da 0xdac0198cb681ab 0x3b6051843281bf 0x36601e80d918d1))) (q (q (w 0x66c079c8170091 0x174c1fb82b30322 0x87c13b8bf50cde 0x40658985d7104a) (w 0xca421981c108bd 0x175c4128059043e 0x37c18c80d90202 0x3b2080c03d046a)) (q (w 0x33c22f821f084a 0x16406f80d90202 0x33e01e831918d2 0xf458984010159) (w 0x2c7c3fe40ad819e 0x12a441240cf8c5e 0x8dc0e9821f0bae 0x27a40c8803d046a))))) (q (q (q (q (w 0xf7419c80cf037e 0x2c4c4ce866507b6 0x33e01e83f7015a 0x20940cd8a7d043d) (w 0x19bc06780490bae 0xf41fb823517ea 0x311c0538686819f 0x654067832d0076)) (q (w 0x2b45898033027e 0xee01e8c69007a 0x12aa053c03d18d1 0x133406d859d0596) (w 0x2fc451d837716f6 0x97c0fb40cf8b66 0x142c0df859104ba 0x112405685db1246))) (q (q (w 0x33c2a285b31626 0x1c74027872d085a 0xec1ec83f71796 0xf411a805916e6) (w 0x16d430b8632819f 0x9dc0cb859d0b6e 0x16b419e85d7104a 0x237c26685490a96)) (q (w 0x13844ce86650a1a 0xd7c051845e81b3 0xe5c1968687173e 0xcc29e87210a7e) (w 0x36429740a38632 0x299206cc4cd070e 0x3645bd80a30a8a 0x1c145b984490a1a)))) (q (q (q (w 0x2fc451d83771796 0x29c11a83d907ee 0x6fc02c803d0076 0xcbc31740a3807a) (w 0xe1c297854509ce 0x13cc52c8b7b099a 0xddc5b984490022 0x3661ec83f717e2)) (q (w 0xc041d28255011d 0x15140248121078e 0xe1c06d852f03ba 0x8d409f8b7b099a) (w 0x2c4c02d83d916e6 0x156c273405b832a 0x118c1eb845500b6 0x33c06c80a308c2))) (q (q (w 0xc641fb8bf106ee 0x2b401e8059032a 0xee10f80a70076 0x12201ec3f30091) (w 0x174c01d405984ba 0xec01987f08077 0xee0ac834a8067 0x2c44cc818f1379)) (q (w 0x57c3f680f70c1a 0x3ec0af813d01f2 0x3e407b870680b7 0x2d740aa87af155a) (w 0x2932047cb7b17d6 0x161452b40a38196 0x6c00e8920814f 0x1e9c58e88ae815b)))))) (q (q (q (q (q (w 0x3660f48048819f 0x122030c2e700c1 0x4e422840df9792 0x3b647986691366) (w 0x3658d800d1979 0xe3a080c191056d 0xe441b282930d22 0x252c5c48b711516)) (q (w 0x1f1434d87c8821f 0x241a090c7c70f9e 0x261c26a83e7028e 0x2e245b880c11366) (w 0xd04120899d0d2e 0x4e65058ab88183 0x4c18e80550a85 0x231445b80c0828f))) (q (q (w 0x267433285811856 0x2134354885a831b 0x3354405800c831f 0x7a629c87d2838f) (w 0x7ae57e81a70fad 0x23120fbc69b1841 0x2dc20fec8891856 0x1cd45f7421587e2)) (q (w 0x2fc44c8856a8433 0x20f425e8834846f 0x95606183b48487 0x2fc451d8325021d) (w 0x1c34098425f806e 0x98e24084568263 0x2bd2132ca8d1075 0xcca135c4450602)))) (q (q (q (w 0x2ccc59f89070682 0x1b442e48b7103c2 0x252c54586ad1796 0xa6e5e887be8503) (w 0x1b8a00fc649003d 0x20d2161c4d30c2a 0x1c2a165c79d083a 0x1ea40c442e994d6)) (q (w 0x2b2424282770f2e 0x2fd4337868b05d2 0x1942ea82cb14c6 0x15bc03a8bf10d86) (w 0xb2e1398137032a 0xc065a9845b09c9 0xc0423e8cbb0425 0xc062aa851f055a))) (q (q (w 0xf2418081310425 0x252c30f8bf10d86 0x210a184c2cb0baa 0x295c17484830232) (w 0x2fc436183091296 0x1940c441198baa 0x213441a82770313 0x175408c87f31146)) (q (w 0x2fd4337868b0ade 0x81c0b941198446 0xc04027842d0842 0x3242388b7b0706) (w 0x52c5b98235082e 0x15bc27681190066 0x1b0c4c882cb0792 0x327c09b8bf1138a))))) (q (q (q (q (w 0x174c12f40c984e6 0x1754064811989da 0x5ce35b88908193 0x244442d42079092) (w 0x326064827284bf 0x8e428588f70d79 0xb2e2d9858d0b0e 0x23cc35e89f10bb5)) (q (w 0x17b439b87330d16 0x16cc17382cb0a8a 0xba60cc87988597 0x178426383690621) (w 0xc3c17183018fe6 0x260c340871d0616 0x2fdc376866d1356 0x9dc2b784ed0ba6))) (q (q (w 0x32442685d5106a 0x13fa064c14d04e6 0xc26200825d166e 0x29a188c6610c1d) (w 0x32441f8803116e 0x14e444640a79856 0x3242ea80a70633 0xc7e29c88aa814f)) (q (w 0x462053c0c9014e 0xc7c2ea80a70792 0x198a053c14d0192 0x29c13940c98c26) (w 0x46629c8856814f 0xc7e1f184910989 0x15e2193c6170ce9 0x11f42508ae91992)))) (q (q (q (w 0x155416f82e50bfa 0xca451787e68653 0xca60538c850baa 0x794195c6130ca1) (w 0x1f9c5ec8c6283cb 0x17546428329026e 0x20c411b8890865b 0xca464285d5065a)) (q (w 0x31945ee8850846f 0x85c02f840f1416 0x20ac12f88470aaa 0x85e11b85d5014e) (w 0x2b2c3dd84fb0ab9 0x1d4024825d055a 0x17f416f8a2f1062 0x155402f840f1416))) (q (q (w 0x210a02bc13700ae 0x1bb4109405f80c2 0x9dc18786811356 0xb4c03581e48427) (w 0x6e453e86671322 0xb8405c80bf14ea 0x84c51782b505c6 0x15bc295880b117e)) (q (w 0x17c030827700f6 0x8dc10b805700ea 0x224202fc0a70baa 0x85c02b805f00c2) (w 0x15e05385d5046e 0x30ac03881a1107d 0x15c18c80570baa 0xb84127801e80af))))))) (q (q (q (q (q (q (w 0x15c139405f85c6 0x68606180ec80af 0xe645f387b90081 0x1060a680a700ae) (w 0x299202bc34f1935 0xc2a053c4df09c2 0x82c31e405f80be 0x175441241e5891a)) (q (w 0x2fa450488428427 0x2f2c38e899d0342 0x5342ea85d317ee 0xe0462d8cb48343) (w 0x85e20681dd0936 0x2a1a0d0c1a104e5 0x87c5fb42378b32 0x5ac1168802855b))) (q (q (w 0xc6629a8048856b 0x158a194c1330091 0x2f342bc432d8b26 0x10a42498312865f) (w 0xc4e175817b0c2e 0x12dc20b81410045 0x2742eb8c7b17ee 0x21341c08095094e)) (q (w 0x8e22489770732 0x34c1d187ef07b5 0x34e04e80030c36 0x3164254822f0091) (w 0x5065fa862104ee 0x6220c6c18d17ed 0x175c22c883f00e2 0x223440188b7031a)))) (q (q (q (w 0x26743348bcb0d02 0x2a3444440718342 0x6363f78a308313 0x9dc5f7840500bd) (w 0x231445887fb1076 0x26743348bcb0d02 0x16b419c857080bf 0x9741a6422f8b8e)) (q (w 0xdfc33a425d8092 0x216c42988490b66 0x1c74368884f0fc2 0xcce0d08be91796) (w 0x6ac40b860b0ed9 0x7942f6433d993e 0xc7c1738a030bde 0x14ac257833d0b66))) (q (q (w 0x2f2c39686d10ade 0x5ce5e5868102e6 0xb8c0dc819b04a5 0x9dc18582b305c2) (w 0x232442188bf1016 0x5cc1038bef0d6e 0x2f2c340856f0666 0x6845f4899d0cd2)) (q (w 0x1aa40c6884c82e7 0x148418841e590b6 0xb4c17082e3008a 0x175c5f788430616) (w 0x202c52b81c717ee 0x1b4434088af117e 0x18844ce86691796 0x1a0435b81c797ea))))) (q (q (q (q (w 0x2fa40f2818d1796 0x16cc491417382e6 0x63642b885b10a6 0x13d40058a251229) (w 0x30ac44881c7093e 0x634224887f11a6 0x229c49188aa838f 0x6842d982e702ce)) (q (w 0x17b42ba8b7082cf 0x1c45e58a030e5a 0x16cc17384490836 0x6840c681c702ce) (w 0x2242038cbe902e6 0x1db41c080750cba 0x124636806301ba 0x232446784cd0266))) (q (q (w 0x8e40c881408267 0x4cc4218bef14fa 0x97c4678bf50cde 0x2f440d08be900e2) (w 0x234a038cbe904be 0x1a0435b81338a72 0x2fa412f80711796 0x764105853080e3)) (q (w 0x59e02386128283 0x10fa0b9c4290dfd 0x30c156418d80e2 0xfd41288708838f) (w 0x186c1f0862e83b3 0x18ba0f2c09d098e 0x9462aa897306de 0x20fa129c071043d)))) (q (q (q (w 0x35c02442ad84ca 0x2fa40e3884281af 0x1c6038818d14ae 0x18520e3ca91098d) (w 0xb4e04e8675002e 0x1ba40cc879917dd 0x2fda18fcbcb0d02 0x634415825319a2)) (q (w 0x1952038c07117a2 0x10fc412418d8902 0x1c60a6807084a7 0x712127c24f061d) (w 0x46c5248c6f041e 0x155436589a88237 0x8744a885f6838b 0x16742d085b1081a))) (q (q (w 0x4ea10ec4cd041f 0x65209dc1c71212 0x1d45bc43338942 0x120c1198a7e867b) (w 0x8ce45388c9118a 0xd1e5a0840b1461 0x126a161c1710585 0xf6c26783ff084e)) (q (w 0x100405543498732 0xd3618280f48157 0x1bc13c82710c09 0x1be4ce86690572) (w 0x9c41a683450c09 0xae42e1851104f2 0x1f84427819b0b96 0x19a442a882b10a6)))))) (q (q (q (q (q (w 0x51a138c99d0cca 0x51e1908009001e 0x1de03b86090c49 0x335442d42b98032) (w 0x7cc4e14321909a 0x30a45b8434592b2 0x30a457e870a869b 0x222422e8aa8869f)) (q (w 0xd9647884c286bf 0xf121b5c43d1069 0x31f45b842c5858a 0xdbe4a589830986) (w 0x28dc512810b025d 0x1e7a097c3c90016 0x21221bfc85b14f2 0xe0e3bd875502ae))) (q (q (w 0x1dbc3a481570f45 0x29f406685dc82af 0xb0a066c2770b66 0x9441ee42c3818a) (w 0x7c60f880488713 0x1220d4c1a90091 0x68c02441ad835a 0x96e12d80488347)) (q (w 0x1220fcc22303f1 0x96402441ef83de 0xe363fa804884b3 0x1221c8c4730091) (w 0x253c02443959012 0xe6e5738048872f 0x1221d2cac30091 0x2c2402443a995b6)))) (q (q (q (w 0xeee4a08048876b 0x1221e3cb4b0091 0x296c02443d795ca 0xf9e586804887c7) (w 0x2521f6cb230091 0x88c10d40958446 0xfc650280488437 0x12208dc2230235)) (q (w 0x88c59643f388ea 0xffe25b804887eb 0xa2a203c7470091 0xa4024428b8446) (w 0x14602880488053 0x122205c55d0091 0xe74024440f893a 0x104663d8048873b))) (q (q (w 0x12220ecad70091 0x20c02440e581ca 0xa4611182908107 0x1220a4c2230291) (w 0x16a4024442197aa 0x6760ce80488847 0x122212cb9d0091 0x93402443b98772)) (q (w 0x6ae0d58048849b 0x122214cc830091 0x25b402442cd859a 0x7ce0f98048885b) (w 0x122218c9c30091 0x88c24340d181a2 0x22e04580488447 0x12201cc0390091))))) (q (q (q (q (w 0x2ac02441bd837a 0xd161a280488157 0x24a024c3090091 0x52a049c009001e) (w 0x9c552414b8066 0x2e2c23740278122 0x303c03682c28613 0x93439385de8587)) (q (w 0x86c0e58926849b 0xe6402b84368397 0x11c15c40578396 0xae6038824a8397) (w 0xf42219c14b1855 0x110c260814b01ce 0x1c944ea89b71306 0x39e28685e10e3a))) (q (q (w 0x1efc22480890a7d 0xf4615c855500e2 0x2c4c1358aef0239 0x6342aa87c3032a) (w 0x2f2c34085790022 0x47603882b907a2 0x2c4a0c6c0710535 0x18f20c6c18d1782)) (q (w 0x82c2dd85130762 0x12ac3738a87029e 0x1f2457e82e70c0e 0x1f5c3e7852b031a) (w 0x63603887d30f7e 0xf8425f833f0b15 0x142c47684390492 0x52c11c85e1120e)))) (q (q (q (w 0x2f3c303871d1516 0x6343e28bcb1296 0x1f5c1738a8d0fa6 0x1c43df87cf023a) (w 0x6440cd8c9c823b 0x17c33782390566 0x9dc1578bf517de 0x57c64084c6831b)) (q (w 0xf5c64e813d005a 0x1a04368830f0472 0x6360c681188417 0x9ae4298a8d10ad) (w 0x15141c08cbf10d5 0x74c183853f0a86 0x1ae431084a90ff2 0x2f2c4a58bf50e0a))) (q (q (w 0x634135814b0892 0xb5a14dc2af058a 0x19bc53e8bef0322 0x5740de42c597ea) (w 0xabc22c82c4837b 0x9dc4a680b10dd6 0xa6e14d811d04d6 0xabc1e28033065d)) (q (w 0x6d4048429b8536 0x2b241f08c9d02be 0xc3c26184c70472 0x1c9c392868b1306) (w 0x7643aa83490bc2 0x214c28686f50536 0x25741a24091823a 0xabc048813f191e))))))))) (q (q (q (q (q (q (q (q (w 0xf842bf4091823a 0x1c8c19c8a0107ba 0x66c12385e111ae 0x214c42b850d0122) (w 0x158410584308123 0x6d65e585390392 0x126c19c89b70dad 0x71c5a0890d0da2)) (q (w 0x7cc0da41d98732 0xea0dac11d055e 0x4fc01dc34512ba 0x6d608e82af036a) (w 0x1584111815f12bd 0x47415784050292 0x10e401042d7836a 0x18fc38a869d0b7e))) (q (q (w 0x1fec17182e10c82 0x2a3428b85191872 0x7240a1402189be 0x23b454586810042) (w 0xf244a58bcb150e 0x5641a5814b027e 0xcc5a685e30287 0xa6c08e81b505ae)) (q (w 0x82c2b040918122 0x14e40e486df1796 0x6d608e82af03e6 0x32c0858a4d0501) (w 0xd2c065c95d0ace 0x6d40a5813f02b2 0x47415781f30122 0x2441578458836b)))) (q (q (q (w 0x10ec1d9420b836a 0x84171853709ae 0xb0a140c5171872 0x322c4468223054e) (w 0x19bc3328281118a 0x23b454586810e0a 0x2f2c5fa899d150e 0xa06157826b1296)) (q (w 0x6d4105814b0bc6 0x246295829b0122 0x257462480f712e1 0x4fc0ac834b0846) (w 0x25cc23e862a836b 0x2a1c2d8850b0caa 0x10041c4420b91da 0x24610580908537))) (q (q (w 0xb9c4698c2b1121 0x24416b826b179e 0x4fc157803a8587 0x6be06281ae8077) (w 0x25ac61c823f0446 0x141461e814305ce 0xcc5a6814b055e 0xec5e5871d0d02)) (q (w 0x474161809104d6 0x32e0f980ca8077 0xa9c03680c50c25 0x322c446822302f6) (w 0x30e411d823f1006 0xa04173896b0b7a 0x14144768c3d0196 0x14ac15781590696))))) (q (q (q (q (w 0x244161814b027e 0x1c74340811d04d6 0xec5fa866f1796 0x149c29d85888077) (w 0x186c01681a307be 0x23d440f8c9d0506 0x2445f78bcf0472 0x32e08e86f50076)) (q (w 0xce437184d3147d 0xb841ee861714fa 0x8ec11f866f0cca 0x2fd44ce8bcf0802) (w 0x30640cd876d17de 0x216c40588bf1192 0x1b4451883208287 0x30643aa8bcb0802))) (q (q (w 0x14ac065814317a2 0x2a1a065c03b0122 0x1b4433a83a70a2a 0x214c42d88491796) (w 0x29d20a1c7e1109e 0xb8430585e10a2a 0x2f2c5e782090e3a 0x22fc44888c917de)) (q (w 0x50c01d856f1016 0x50c5e880910196 0x19c20acc0910196 0xadc1598037018a) (w 0x1db4036819b00b6 0xb9c10388bf1192 0x8fc340866f11ea 0x2f2c5fa8bcf0476)))) (q (q (q (w 0x50c0ac8c1917de 0x32c048811d055e 0x24c06a836c8197 0x50e0f98093836a) (w 0xadc06281a50581 0x2a1c33785150566 0x22fc464819b17ea 0x181a0acc14b10b6)) (q (w 0x18440bdc2f10476 0x16f415982b7012e 0x2444476866f0a2a 0x214c0cd8bf5150e) (w 0xada0d1c7e1109e 0x2fd4337819b035e 0xf920d2c607047e 0xd9c1b4869f0dce))) (q (q (w 0x6943fd85990f32 0x137c2dd85bd0476 0x244447686071516 0x6be173894b150e) (w 0x15bc04881590346 0xec06581430296 0x167201dc2af023a 0xcaa048c4e309ba)) (q (w 0x5b410181e7012e 0xacc15b80450032 0x30e40cd894314fa 0x25744cd40cb848e) (w 0x47609f8c8f05fa 0x2a6429e858307c5 0x4be1cc812f1462 0x108a055c0590155)))))) (q (q (q (q (q (w 0x303c424414382c2 0xb1408c41a390a6 0x6e40b5801e836b 0x2fbc53e82e305c2) (w 0x2445fa866f179e 0x7e13b899d142e 0x192c31f82e3059d 0x14642db8303033e)) (q (w 0x23b44c8866f018a 0x2fc45fa894d150e 0x52c276816b84ee 0x1edc3df87d3036a) (w 0x67e01d80410f96 0x6d40cf82cd0239 0x18419787d6833f 0x60c00881388373))) (q (q (w 0x2904173824c8273 0xe402c81390fae 0x1043df81b91626 0x213201cc19f0076) (w 0x106480848301fa 0x10447a84950f3d 0x67c197885b0b66 0xe401d84ed003e)) (q (w 0x24e07c80928083 0x24c62481430bfd 0x51c01c819f0082 0x29f411584a88073) (w 0xe2020cbf50cde 0x2fa446940938662 0x24c01c840500c2 0x15c65d884c80c3)))) (q (q (q (w 0x14dc1c58849097e 0xbd4326820d0562 0xa6428c80c5017a 0x1c1432d8a1701da) (w 0x181c3aa88ed150e 0x5545e58bf5133a 0xbf4123891102b6 0xec3f0884f10ae)) (q (w 0x104030814b0072 0x82c12f40578072 0x51c02b80390082 0x8ec17082368073) (w 0x10145f78bcf1006 0x2dc41b48a8680af 0xe4139405780ae 0x47411a40398076))) (q (q (w 0x18603881e88077 0x267450b84cd0511 0xccc107409384ee 0x314c5b98093009e) (w 0xfdc01d84cd04ee 0x285c030814b16f6 0x25d2049c039133a 0x27941728477043a)) (q (w 0x3f40168bf307be 0x2c071810b0862 0xe44ce8a1708ce 0x1082071c3c904ee) (w 0xe415780e30112 0x232c615888a8113 0x12bc0a0891c81c7 0x2fbc44681970b6e))))) (q (q (q (q (w 0x1b4426183850a72 0x2fc41bb86651796 0x13342ce85a10872 0x267450b82af00be) (w 0xe404480e304ee 0x17a044c26b0126 0x1c741578133019a 0x285c5fa866f1796)) (q (w 0x17e1358089133a 0x22609f81c10279 0x17e049805f0076 0x1faa049c6011189) (w 0x3360b687f301b6 0x18142d082970dc1 0x31405e822d089a 0x9c40cd8a3f0a22))) (q (q (w 0x15642e5885510ae 0x196c157884f10a6 0x267450b866517ea 0x230a099c05f0072) (w 0x2f2c34088cb0196 0xe45fa866f0cb6 0x52c09985cf00be 0x7a02fc05f031a)) (q (w 0x5ac3e9401f89da 0x17c27681a10f6e 0xec13b80910296 0x2244ce8a17036a) (w 0xad2048c1b50076 0xcc404840cb82da 0x17c27680568267 0x72a02bc1330122)))) (q (q (q (w 0x18142a585330a6e 0x16dc06280bd05ea 0x30e42ef80ed0a32 0x1c14340899d0bc2) (w 0x2fc41bb8bcb0e3a 0x56c01c8855109e 0x52c11a813702aa 0x32c02b88570bc6)) (q (w 0x17e0488bf50cb6 0x17c01c85cf011d 0x97c02fc0570122 0x2f2c3408ba081db) (w 0x173c076805f0072 0x3b4015809101da 0x2fd4337862100ae 0xec08c402b8122))) (q (q (w 0x17e080838c80af 0x7fc2b440918162 0x3b616f85e305ea 0x1692080c3ef0385) (w 0x178447683af0876 0x82417084c3098e 0x200c4628bef0616 0x1b4434080570a72)) (q (w 0x1f3a08ccbcb0e3a 0x19bc02f4133951a 0x4f4058803917ea 0x4640388133027e) (w 0x7240a28c6680bf 0x1c402f8c8d0fa6 0x3ba02fc119027e 0xb7c29b84d70a8a))))))) (q (q (q (q (q (q (w 0x23b461c85b10042 0x1a042f1802b0bc2 0x2a2c5e5871d0e0a 0x15c02f814b1296) (w 0xc1c30e40218232 0x8445b88c5034a 0x4640a5808f00be 0xe402b8bf50cb6)) (q (w 0x11aa010c02b04e6 0xcec2274133817a 0x9bc2e88599081a 0xc1c11d8af704da) (w 0x1884543814b0066 0x4cc4a6413797ea 0x462099c6710c1e 0x4f208cc02b04e6))) (q (q (w 0x9cc02f40918122 0xe4048405f8056 0x10644644091827e 0x234a09cca8d048e) (w 0x52c02b8139035e 0x9cc010805f0232 0x9c1ee40218056 0x82013cb930802)) (q (w 0xee01d802b97c6 0x1642858b931999 0x2c4c00885e10102 0x1684206802b0296) (w 0x8c43e785b1099a 0x285c5e5871d0fa2 0x1c401c8021133a 0x2c4a02bc03b04ee)))) (q (q (q (w 0xacc0c8801f01e6 0x9dc0108bf50cde 0xea00fc03b00ae 0x7c01d8089058a) (w 0x244c204858e803f 0x1b4411c8c9d07da 0x60c01c8bcb17de 0xabc010801f04e6)) (q (w 0xdec13983f680af 0xf84252855316e6 0xf64543850b0b1e 0x2c4c00880590156) (w 0x17e047814b0f86 0x9cc09e8acd03a1 0xabc02b813f00be 0x8403881830072))) (q (q (w 0xb7c152401f803e 0x4447685b10bf6 0x7c3e887bf17d2 0x15e01c80710042) (w 0x28fc0d186030ea9 0x104429855902b6 0x17e01c814b0042 0x1844302823b14f5)) (q (w 0xadc14b8097018a 0x66c47685150566 0x1f8442788530bc2 0x2fd43378bcb0e3a) (w 0x7843b081a48103 0x181c11c8245004e 0x2260a58033027e 0xdc41a88c470d9d))))) (q (q (q (q (w 0x10041ee84eb01ee 0x9d430e81e110de 0x4fc04482df060e 0x17c0408bf50cb6) (w 0x8402b899d0cca 0xe45f4808f0296 0x4dc4444119803e 0x1c740a58c3d034a)) (q (w 0xc40b786071796 0x64c0994137811e 0x22c4444801b00da 0xb8430e8a7b0ff6) (w 0x52c09b830705c6 0x23c0ee8bf50cb6 0xc1c30e89e48037 0x20400d80890232))) (q (q (w 0x2a2c32d866500be 0x15bc4a58bf5133a 0x2fa4047814b0042 0x15a00dc01f0072) (w 0x9ca02bcbe9023a 0x7c00d80570082 0x75c11d89428037 0xbb411f8372803f)) (q (w 0xc2c5f782b3056e 0x2fd43378bcb0d02 0x153425f814e80af 0x16f42dd8a750492) (w 0x25ac1ec81bb11da 0x1f2c024807b0bc2 0x2c4c02783f70f6e 0x1a042b782af032a)))) (q (q (q (w 0x52c09f8bcb0e3a 0x19bc0108091011e 0xac01c801b17ea 0xa92024c03b00e2) (w 0x6c0ac405f85ce 0x15bc01d8049035e 0x126015814b0042 0x16f453a81ff1579)) (q (w 0x178428581bb0bbe 0x2f2c38e856f02b6 0x1f2c3eb83fb0472 0x2f2c34080710f6e) (w 0xac01c801b0042 0xac5fa866f0122 0x2a1c0dd8a7a8103 0x1fa42d740898326))) (q (q (w 0x185c1918b008123 0x181c137823b0fb6 0xc8c2df40318062 0x185c37887190a36) (w 0x22401882e305c2 0x202c45f85e10bbe 0x17c0ee8bcb0e3a 0x13b42b7803b0082)) (q (w 0x20400d80210092 0x6e0158039011e 0x6a41e382670115 0x3dc2fd84310b4e) (w 0x8609e81290256 0x28c409280871209 0x39409e8399068e 0xc6434804a8057)))))) (q (q (q (q (q (w 0x102c2eb80210056 0x394224839d1466 0x8615c801b0052 0xae3e981eb0f7d) (w 0x210c41a8483034d 0xe600d882b107e 0x24141d281cf0115 0x57c07b84310352)) (q (w 0xe40728031027a 0x8420d802b07e2 0x1ef2010c44900e2 0xae038801b0652) (w 0x6c41f822f1075 0xc6010899d0cca 0x8401880d70095 0x6c21f87bc8043))) (q (q (w 0xa2018c02100e2 0x8400d8031087e 0xa600d80288043 0xc600d85d50f79) (w 0xee010803980e2 0xec020c5d50051 0xbc02540218042 0x8400d88250077)) (q (w 0x17e00d82128093 0x189a010c0210092 0x1e52024c01b00e2 0xb7c23e86d30086) (w 0x282c0f281630f92 0xf242aa81d9192a 0xe6c30d87c30a56 0x274079874b120a)))) (q (q (q (w 0x1d143eb40438356 0x330411c81d30086 0x2740d58bf7120a 0x1efc02480210bae) (w 0x3252015c02b00e2 0xff40e98239022e 0xe2452483190046 0x1bd422480490aaa)) (q (w 0x8e02483290042 0x122021c12f0041 0x105c5974081813a 0x1d141da88af07a6) (w 0x8e40de81d3007e 0x3cc20888691982 0x2040d489050c36 0x10c0108bf7031e))) (q (q (w 0x12401584490046 0x12419480490bae 0x1242ea8049087e 0x8e017809c8043) (w 0x6c010802b904a 0x6c01088250baa 0x2094202883e8043 0xde2017c0210036)) (q (w 0x2464434403f80e2 0x4f40af81488087 0x1400180e1023e 0xfc224821b0096) (w 0x5e2002c02f0042 0x8410d800b0216 0xbc002843e807f 0xab2002c02f0046))))) (q (q (q (q (w 0x1014465402f8036 0xa1c0b987508093 0x2314049855f047a 0xb4417382e3080a) (w 0x30f41d7833103ba 0x175c5fb84c316e2 0x252c4c180050092 0x2fd43108bcb0e3a)) (q (w 0xbc010899d0cca 0xbc011802f087e 0xf841c48afc800b 0x260c5b884c3038e) (w 0x8e03880051296 0xf6c1c081030a65 0x186c017cb7107c2 0x1404e8bf106ee))) (q (q (w 0x1f440ee801b0f7a 0x1c43df80210046 0x12600d85768047 0x1aa41f083891085) (w 0xfc41a800516e2 0xa9201fc01b0046 0x20ac024879d05ca 0xfc41e80210036)) (q (w 0x9a01fc01b0046 0x16c0af8bef0472 0xb7c64a8842804f 0x20bc3a9830b150a) (w 0xa6c013836e8093 0x186c5e586810092 0x2e1c017883c804f 0xfc1bb861b004e)))) (q (q (q (w 0x8400d882b17e2 0x274013c023000a 0xc8448c8290805f 0x71c2e683e108fa) (w 0xbc0028b710986 0x844a589830046 0x30643b6403f804e 0x21a4185891905ce)) (q (w 0x841ee8a3104a2 0x14011802f007e 0x1fbc0138bcb0d02 0x7942ac80ae807f) (w 0x21544a58983087e 0x2dc41f083db0702 0xfc0138bf106ee 0x85c4ba4049800a))) (q (q (w 0x34c21f846701fa 0xddc30d80090792 0xc2c17283db17e2 0xce42278bcb0d02) (w 0x2fdc02487ef07ba 0x8c01780050bae 0xfc013894b1516 0xf6c30d86bb0042)) (q (w 0xbc002803f0fde 0xc4002c01b0056 0x1754002402180e2 0x2c08589bc8047) (w 0xf840878a0d106a 0xf242e98b7117ee 0x14010883709da 0x8c00282730036)))))))) (q (q (q (q (q (q (w 0x4fc3ef85fe8043 0x6c10980208047 0x6cc09e4005800a 0x8609f80230246) (w 0x8e002801b06a5 0x8c00285d50311 0xdac42140279856 0x2554547878e8057)) (q (w 0x1582017c919155a 0x172401786df01f2 0x8c5e5868116e2 0x1403081c910ae) (w 0x145634023804e 0xae402f8022804f 0x4fc4cf804a805f 0x6c0118825005e))) (q (q (w 0x6c01188250baa 0x1bdc32187988047 0xbe50186e905ce 0x2c4a018cbe30045) (w 0x1c43de802304ba 0x201fc0310036 0x264063862d00da 0x252c1208a8b120e)) (q (w 0x27400b814b0036 0x1f143db801b0f7a 0x1f3c01f8031000a 0xc463480e900e2) (w 0x194c01140018072 0xffa01cc02300b2 0x25dc0e2825b040a 0x141cb85550a3e)))) (q (q (q (w 0x257404e403f8046 0x3f4419404982ba 0x3072030c00500bf 0x1845e580050da2) (w 0x401c8449007e 0x222c3058766807f 0x6a40fd8cc080c3 0x8c1cb809d0006)) (q (w 0xfe01f80010052 0x2dc41f082cb155d 0x8c25680490706 0x2fdc0028bcb0da2) (w 0xe401f80290bae 0x1cac3ce40298002 0x2e1c06d883501fa 0xbc4218095107a))) (q (q (w 0x1b44396866b095e 0x20ec5e586970d02 0x20ac3ee88371062 0x1422480230036) (w 0xfe556809c8073 0x2e341698a8f0f25 0x2e240b681db04f6 0xdfc1f482cf187a)) (q (w 0x260c04e891911ea 0x2f2c38e86811296 0x8c08d8bf50c42 0x17c01f80050892) (w 0x1422480230236 0x8e00080290072 0x21543d785030f19 0x246447a837f054a))))) (q (q (q (q (w 0x2fa45e58681013a 0x5443d1403f807e 0x1cac3a440498eb6 0x2f2c340804900ce) (w 0xfc07e8027000a 0x401480230072 0xe4021809c8047 0xfe60c875a804f)) (q (w 0x2dc401f81f71829 0x8c2eb8bf7004e 0x400280290072 0x8c02080008047) (w 0xbc5f48842804f 0x1a044a58983095e 0x144188bcb0e5a 0x20ac3ee8837004e))) (q (q (w 0x1601185d50036 0x1441280210001 0x29e444840018036 0x94c01840058f46) (w 0xb24000c0010036 0x41c0ca841e8037 0x860008bcb0d02 0x2011c28f0ad1)) (q (w 0xbac3804027820e 0xc2c17780dd075a 0x232c04981970abe 0x20fc40188c50f62) (w 0x1a5c48f8bcb0d02 0x74c01385390053 0x652017c0210bc6 0xbe0178031804e)))) (q (q (q (w 0xe65e5868101bd 0x40178107032a 0x37451585ac805f 0x74c34b891f099a) (w 0x233c20a8a80807f 0xd0a020cbcb0e3a 0x93c18582150cee 0xfc3fd88b11192)) (q (w 0x148c5e5872d0d02 0xcc1e2403f8082 0xf3c06e403f807e 0x19ac48f84cd189a) (w 0x49c44440438d2e 0x372021c0431192 0x234c04985f5079a 0x752021c043111a))) (q (q (w 0x40208043020e 0xfdc11081be8093 0x104024814b07b2 0x1a5c48f81d3007e) (w 0xf1401980de807f 0x8401f8bcb0d02 0x8841fb402f805e 0xa14000403f87b2)) (q (w 0x17e17c80008093 0x2033c2f70001 0x11fc000407183e2 0x21e08a80008103) (w 0x2045c1130001 0x43400040938222 0x2be16d8000812b 0x2063c0fb0001)))))) (q (q (q (q (q (w 0x3fc00040d38212 0x37e16e800081af 0x9fa070c2ff0001 0x6c13e40e58036) (w 0x36606c800081d3 0x207bc1ef0001 0x272c00040f985b2 0x3f6410800081f7)) (q (w 0x207fc4990001 0x6c0f140a18142 0x41e1d480008207 0x2eaa084c3bb0001) (w 0x6c17a410b8036 0x44633d8000821b 0x2089c8010001 0x165400041159926))) (q (q (w 0x4662038000822f 0x208dc28b0001 0x11e4000405180a2 0x47e0968000823b) (w 0x2093c3d50001 0x6c3084129883e 0x4b62cf80008257 0x2041c0830001)) (q (w 0x674000412f9276 0x4de21280008267 0x209ccc2d0001 0xee4000407d80fa) (w 0x50e3f880008283 0x20a2c4290001 0x3440004149885a 0x53e0fa800081a3)))) (q (q (q (w 0x100a000c1770001 0x6c07641518036 0x6e00d805681db 0x2fb202bc39107fd) (w 0x16820acc2010406 0x2e404b80990b8e 0x5660ac810282bb 0x87c01b8cd104c9)) (q (w 0x87c40d803682bf 0x7a45fa815f107e 0x7a2017c02f02bf 0x5ae01b835319a2) (w 0x5aa0b6c25917f9 0x30a4073416b843e 0x1f4c3db87c50f9e 0x16615800481cf))) (q (q (w 0x1f2017c031005d 0x5de02581738bae 0xd320c4c2bb0579 0x3e40c480b114ae) (w 0x12c0d480d9015e 0x62401380048313 0x840bb843f00a2 0x5cc04e4005805e)) (q (w 0x12c0d48cc08043 0x16018802f000a 0x128a017c4bb006d 0xd6c2b841738822) (w 0x6ec5434177878a 0x55c261848f0626 0x59418783c10412 0x1e42cd80f109ba))))) (q (q (w 0x99c20685b10556 0x117c01285630bf6 0xcd464e854509ee 0x1a040e982fb07ae) (w 0x267450b8bcb0da2 0xf145e7835506c6 0x3e40bb81490a4a 0x3dc045805500e2)) (w 0x5cc5ef8005004e 0x22c02a80050292 0x2581ee 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9334876754598251790471),(2,1080990369104248878),(3,98967590600839),(5,14698537099),(6,34760307072610727811612703),(8,1139543211708235809),(10,107212048482320),(13,2535583481010590713603295122047008),(15,11142315362309238022189),(16,15436734647),(17,5132043911671826842771677682745459),(18,42041500863183181189413321305644974112),(19,1794205),(20,39881586526902160630003468126866718752),(21,9298140897929308061728),(23,103371644043208283001176146),(24,14698135585),(25,1761313),(27,14362787926),(28,11408883744),(29,1080990368299147297),(30,6641625090540632916001),(31,7261672152790878685956351009153057),(32,9298240005718479364202),(33,41875550224955185618134010721649033245),(36,12148170866),(37,131956831871110),(38,111611974221965),(39,138549069316129),(40,131953677172782),(41,1053962173465280683),(42,94018043199622),(43,98967590617134),(44,132503030603822),(45,118208171581585),(47,16980091061),(48,1053955572166901792),(51,12685058205),(55,19109822904840388723010964683852341270),(56,15771983918),(59,23575307996200166655868934),(62,117661637206151),(63,5756041752418271371295),(64,873796743262683250),(65,711648458804830238),(66,66498631664601462463430801),(67,1794187),(68,30239724224553),(69,1794195),(71,15704342561),(72,2535578530763325079249585648762914),(73,1794207),(74,1302667),(78,15436537990),(79,9298212941231439978587),(80,12617859219),(81,87421443268753),(82,57178295943190),(83,202317723639887),(84,57181517660198),(85,1085481321864765486),(86,63229100089351),(87,1466539),(90,5838725145),(96,284757342565233211270530072607),(99,1302685),(100,1382623778508455942),(101,166042362306595),(102,109415830383344830013825059),(103,1135026963334512688),(104,127004264259630),(105,1302675),(106,132502560841774),(107,1286291),(108,11611234350),(109,109412029908202684592807978),(110,58830449360938),(111,12617924778),(112,16980091037),(113,1080992567254663200),(114,1378164161628233746),(115,72544035606980049184178206),(116,1378131176279400466),(117,15503638614),(118,42041784868923200195219892078146502684),(119,1139544861982556253),(121,132502292406318),(122,20605366676720917908702815054700265506),(123,11476754478),(124,1548459),(125,10671407194),(126,100066229534774),(127,1139534965237260402),(128,309519165960696306416409182242),(129,1697298636805591089158),(130,517972787999858726),(131,8670987648019867975726),(132,15771942958),(133,91284894117780385517895718),(134,307039355139001662269479469084),(135,34760380900121621876555808),(136,10604298273),(137,10671407132),(138,131952066740336),(139,846776797584769139),(140,71032730812568864195575854),(141,1053945678844493871),(142,131951932522608),(143,15772024878),(144,69521278372140895469199390),(146,1035945575932575878),(147,7674777883151541780594),(148,175937631404064),(149,282280554021248159845097685010),(150,1139510772894089331),(151,139104597278877),(152,57494912166266088324436146942078353439),(153,126456052146222),(154,103371201177208933120139334),(155,1135039063265132590),(156,139104395952301),(157,8670956116763484610582),(160,15772180526),(161,1097761),(162,873792345753042990),(163,1925315),(164,16174653486),(165,704545),(167,1139543212648317067),(168,282280554353289553171869614098),(169,508963937866604576),(172,1697294127158649765894),(174,916146359717950851494646571027),(175,8855473083361042251808),(177,9335137978771412787357),(179,1823999083052941318),(180,80273610948643),(181,8855364996969985359904),(182,92918464438318),(186,873792345753075846),(188,124804368777350),(189,8388993069),(190,873791246241448070),(191,873793445264703622),(192,873797843311214726),(193,139104395567159),(194,129204227285038),(195,5839142934),(197,963857187179053078),(202,10604478497),(203,1612345298024587305),(204,1823983689890258962),(214,127004801294382),(216,247603725516224686323537100806),(219,8855473070161667678241),(223,131951999451169),(230,925769),(231,131953543487632),(244,131951998795806),(246,1630431714076123171),(252,1053936882281431087),(254,1080990368231374880),(264,1139543212312625357),(268,14315123789751805820960),(271,1761394),(272,108203104115611853010952271),(273,8855473083357954695190),(280,70730646661362233630933022),(281,76171182108824794083188838),(289,579421831557859770564293869599),(293,131956831666206),(295,175929444081696),(298,517963990765592607),(299,856725237389638850566653927454),(301,132503030800430),(302,132503433257006),(305,76473598080703836034973810),(308,13960339595),(313,1892466),(314,1139527816330846322),(326,1540294300586926102),(328,76473450479735695974989871),(329,846849518568709254457546358856),(334,9298244509318241714383),(336,7600878292671192629279),(337,981897978934591520),(340,1085484072321990850),(351,409868250168680467),(355,175925014822929),(362,190229135728731),(372,30225064172451617707384850),(381,9335137998562622144688),(384,62480855749848149292737970864663134240),(386,4612203994514123972650),(388,856720399398693899938487296074),(392,2028377149487147582856308617043978),(394,1139540462795317436),(395,1085485721588998279),(399,37782621423459779951714322),(402,1666451723256750181),(403,7139717695721269644438905274253344),(406,579425459663894030720105799722),(407,139104396075040),(411,116561924391106),(414,8486430115488344629279),(422,1080977170870042654),(423,76171182054774997659156510),(427,8560329705973458714759),(431,916151799884247203722090364978),(432,76473450457213299792085186),(434,12987642854858214195232),(443,3416427),(444,1080950775141892126),(445,3948067152569081397327),(446,15705333875),(455,1747451637243011144),(457,131951059927088),(458,1085495618804785198),(463,995415378242396298),(464,76473450488742895968469198),(465,1053962173263995018),(469,720663358466613327),(478,9335115465721481019580),(479,7261682063566961941832633420562511),(481,8855256894083166822423),(482,126458199982195),(485,311),(492,113260301500449),(499,15637749806),(505,127005405274158),(506,70730646913613844368941103),(507,126454441230369),(514,7583686688),(519,132506654679086),(520,132502493650990),(525,9298240006267967594703),(526,127005002620974),(531,120410819158130),(533,76473229046746468576673906),(535,463901001410535466),(537,7584006223),(543,1499250),(544,134704470073458),(546,139104664068210),(548,15436898419),(555,1085484072456282306),(558,1135020363647705166),(562,1099002567986659442),(565,1751943688910815250),(566,1558308699163549783),(567,190221686366282),(587,132506990739537),(593,98967590625448),(598,106394770212927811797835808),(599,193519348686880),(600,16443138162),(602,916151800253308249208303517746),(609,23623073824),(610,193520221159456),(611,23622975520),(616,7342541796896791240926692544692264),(621,1859767),(628,9335137998014544208066),(632,7895918115857803698206),(633,1139543211641512051),(638,1139540460714754163),(655,9335137998015014060238),(657,138554572169328),(658,626470505739608931382236455027),(660,131957033337000),(668,925728),(679,11437445244293988343833),(680,226515570262048),(683,8855256872088571740191),(687,517973337956999210),(700,1441290985154633760),(704,1612415116274950179),(715,113810661761056),(721,1139531664151781490),(722,31738103172507353634668578),(726,1612350795918622790),(736,8523377664426363838487),(738,13208386732862775025702),(739,8634112154473641828406),(754,72845492303149400416706591),(767,10470228001),(770,264949393471234821048244518918),(771,491568),(773,5301862417),(777,1823976541990764550),(778,1841990940500246534),(781,132505044328583),(783,3514655),(785,21476384800),(788,963870386419859479),(793,1837523629186318408),(795,1769969634775760968),(796,1751918947952836614),(797,63228026216477),(802,6715317467600172802102),(803,131951059410991),(807,11031603344631304355874),(810,1139544862318485724),(811,13577366650333239574575),(812,3481903),(813,3547439),(815,3186995),(816,14351814606019314769930),(818,3449191),(820,3449143),(821,3481963),(823,3547447),(826,15054128499942016802848),(831,80273610948709),(834,58830046847055),(837,3547457),(843,424),(853,702640715096104976),(860,3514715),(863,927841589400092719),(871,1035908187906162790),(874,13893214406),(879,1080944184179867760),(880,63779392733266),(882,15772434571),(883,8389353552),(884,175930249486368),(899,1053922586415644778),(900,508963937866612768),(901,6174670880),(902,1288077325875019807),(909,15705358563),(911,47833453879327),(920,347),(922,14315123789751940145186),(924,481935743771099215),(935,120410483581133),(972,14905419600110645796898),(973,1396179110094872614),(989,819754099772031030),(998,1612416773058781282),(1004,50033282252829),(1005,277330306866150144393750110242),(1012,15089999657227509891106),(1019,1085481323140030609),(1026,62129319567392),(1038,1053962173465280650),(1039,11812552750),(1041,8670987648019868237962),(1042,12214255649),(1077,111230030877649032968880176),(1085,118208171548817),(1091,819734300642893855),(1113,1035926881885814886),(1120,132506990485703),(1131,57181517430822),(1137,13893189713),(1142,116),(1143,129206509478033),(1152,7785381920),(1154,100617126207534),(1160,1024115),(1162,76171182131329593450250374),(1165,1080990364070625361),(1167,3481959),(1168,517972787932479526),(1174,118211393175687),(1179,62129319837744),(1183,3547423),(1185,11142297321521979711530),(1187,175929444130848),(1188,1080983767806247005),(1189,428),(1193,9298240006267967471818),(1198,87971601784967),(1203,8043712770668483002454),(1211,1139543212648317130),(1214,963850593868234838),(1217,3514721),(1227,1134987379708313724),(1230,420),(1233,113813010128967),(1234,14765744323),(1237,3383607),(1239,391843407372533791),(1246,819735405792378934),(1255,13356005721448725102666),(1259,1035945575462789254),(1269,8634058125027982229642),(1270,927821796849270862),(1273,8633787858466026315806),(1276,1558304301117038671),(1286,127007553347719),(1291,3449203),(1304,129207314809039),(1306,1396146124410445865),(1307,1058470171944542378),(1308,25233875029),(1311,13208332681418425950255),(1312,1134993975368638494),(1316,1139543212648317098),(1322,63779392602162),(1323,2147737622),(1340,8388870173),(1347,104),(1348,121510666248348),(1349,3514711),(1350,925799),(1354,47832447205401),(1359,1053963823470960778),(1360,132505044304017),(1366,87421443252359),(1369,104581381609640746623664220),(1374,9298244509318241452204),(1378,138553096110173),(1392,8855491084563197567006),(1406,1135026963468754974),(1410,393241),(1413,127004197142558),(1417,10604380193),(1418,1080977172481056822),(1424,76171219020333934464827560),(1434,100615917846558),(1436,114363102445643),(1464,655392),(1465,119857371365409),(1469,128653464518689),(1476,753696),(1477,8043483057952845250653),(1482,1396163716931960863),(1484,1441214007192444960),(1489,6107168797),(1505,1067482318263410859),(1509,413),(1511,491552),(1513,8634058125025498710151),(1519,1450016),(1520,1548320),(1524,2072608),(1527,393248),(1528,416),(1530,432),(1538,1135026965079048224),(1542,1085497266461343889),(1548,3154378769),(1550,12987642854858214735904),(1556,1080977170870444062),(1557,7583948832),(1559,1080977170870698031),(1564,175929444237359),(1565,25233883237),(1570,7674750846159474008204),(1572,10470162465),(1588,10604445729),(1604,1612398075589746786),(1610,76473450479741192996667580),(1614,11812519982),(1616,113262785183791),(1618,1585317101915709472),(1623,753744),(1629,63228093358167),(1631,1558308699096408138),(1632,11409866798),(1640,47832447057951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x942088bdf1641 0x22c02a80050292 0xcda012c07101ee 0x1e622b861b0e9e) (w 0x1c213844108c9 0xe82003c41100f2 0x128c12d82fb0be6 0x5b45904079888a)) (q (w 0x119403c84ad00b2 0x87c01b802f081a 0x2f2c368802701f2 0x154003894b1516) (w 0x1c6c01280f70116 0x2bc03880050292 0x35458940058072 0x160188004800f))) (q (q (w 0x22c40f89050289 0x6545f74005800a 0x160028239004e 0x210a012cbd31939) (w 0x2072017c83b060a 0xd7a03cc1350672 0x267450b84b51856 0x152c127810c815f)) (q (w 0x2bc14a816f0a8e 0x1a2c021830b0a46 0x10419684e117ea 0x29e05388848087) (w 0x92015cb150055 0xa45f7811d0472 0x1c40e981330a72 0x2072014c0050bc6)))) (q (q (q (w 0x247c11984cd1912 0x1e409980370d2e 0x148c4a58a8b0266 0x1c400280290082) (w 0xce4029402982be 0x209412580710e3e 0xa600280290296 0x11bc1ee847d0109)) (q (w 0x73c14f886b005a 0x45c11c8cc10302 0x47c08c80df0142 0x252c5f087050d72) (w 0x14fc2a281331796 0xb622485430702 0x45c6608bd30301 0xb40998be10142))) (q (q (w 0x3302016c029000a 0x2f8406f80810b2e 0xb6014802d0266 0x37c0408bd31981) (w 0x12602480568083 0x52c5b982550495 0x12406f4057904a 0x65458980e1030a)) (q (w 0x64428680a88093 0x132c08483f7037e 0x92024c049026e 0x2c4c0888067007a) (w 0x1240028041032a 0x4cc014802d00ae 0x16c40774025800a 0x15cc2ba85dd0e16))))) (q (q (q (q (w 0xa62a28bcb0e3a 0x231445580db1119 0xb40148bee805b 0x3e402180e3065a) (w 0x1a5c33581d300e2 0x41a014c025000a 0x8c06f402d8dca 0xa40968be10142)) (q (w 0x140128449005a 0x804101830c8047 0x2fc022815d0206 0xd3c015804314ae) (w 0x1a2c50b802d0046 0x142248bf5133a 0x940b54023804a 0x1c7c04140238046))) (q (q (w 0xfdc1ec8b130682 0x8c014c8250296 0x1a2c0944023804a 0x8c038800717ea) (w 0x1e745d18834800f 0x2af41f38b20804b 0x8c0a48bef0472 0x2c4c003c00717d2)) (q (w 0x1a011c0230156 0x272003c0230052 0x112401081070006 0x1c21f8007000a) (w 0xa601080068047 0x247c44185d7077d 0x2202015c0510d2e 0xafc0ac402d801a)))) (q (q (q (w 0xb41c380db00d6 0x1a5c33580cd0bae 0x2f2c3828051014e 0xac0fe804b002e) (w 0x1f141108b348057 0x247c071802b0f9e 0x23a015c0510d2e 0x144015814b007e)) (q (w 0x1d7a015c697123e 0xb201ec8830c16 0x104c39c402d8fd6 0x185431c8633071e) (w 0x329403584af057e 0xf4016838703da 0x2f2c368832500c2 0x267450b86970cd6))) (q (q (w 0x97400b85d70242 0xac12e8b13013a 0xa40118007000a 0xf72002c007087e) (w 0x12003c29d0f9a 0x2b145c440238126 0x8c5f480c70053 0x25740a14023800a)) (q (w 0xae09f80c70bfe 0x1e8a002c0050046 0x11b2011c8830c76 0x25406380fb1716) (w 0xf64be802d81a6 0xbe41e802f107d 0x1e5201fccd1006d 0x27a020c7d714f2)))))) (q (q (q (q (q (w 0x10e65d8cbf070e 0x1b3a024ca410461 0x14a2025c08b010e 0xf74284837507ce) (w 0xfca028c1ad06ba 0xe541ee40578472 0x1860d6835d0a12 0x14e038835900a5)) (q (w 0x22ba033c2431061 0x202c45f87d7001a 0x1ae28e8356801b 0x334441b810f1069) (w 0x174c1e484ed006e 0x1440a2808b03d2 0x1e6002807106fa 0x22c0a2805717dd))) (q (q (w 0x174c0024057800a 0xdc09882568103 0x187c35c80570102 0x15e03880791296) (w 0x1440a280d70329 0x146038837d000a 0x52c018814d04ad 0x15c028894b0d72)) (q (w 0xa84020405180e2 0xdc20784a30a4a 0x174c030806b01e6 0x9c0458145035a) (w 0xdf407c80d9000a 0x1702020c05100e2 0xdc52b80c30c8a 0x1e5420b87d880af)))) (q (q (q (w 0x14c01b80570f92 0x1840a280d70082 0x14028807106fa 0x5140d6806a80a7) (w 0x15c00280d702c6 0x142e9840f0946 0x1c41be805101b2 0x1cc412b40578082)) (q (w 0x142e9803700ae 0x15e029804100e2 0x2402030ccd100cd 0x342d9806115fa) (w 0x14c02b8081006e 0x512006c0710082 0x2c4c06b805907e6 0x14028800d032a))) (q (q (w 0xe4006c00504e6 0x33c562846c8073 0x1420e81108083 0x142ea8039001a) (w 0x22c0438180801b 0x1406882728073 0x10142ab4005801a 0x146327810a801b)) (q (w 0x14e002822917dd 0x1e6415982790331 0x1faa02bc7ff116a 0x137c1c080f507be) (w 0x248408280dd0672 0x250c03a8057099a 0x19a43cd86970cb2 0x89c5f74057933a))))) (q (q (q (q (w 0xba202bc05700b3 0x22c41598bef04f2 0x14c3cd80570ff6 0x144ce86690bc6) (w 0x151431184fc80a7 0x1865e586810abe 0xce403a8aa11061 0x1d4c030822b09f2)) (q (w 0x20ec2e3883d00c6 0x1434b891f00a6 0x1a4330873480a7 0x22fc5f7879b056e) (w 0x66c4ce86691016 0x19e48888c880c3 0x1ba034c71d0bbd 0x3d40ef81d70622))) (q (q (w 0x233c2668921032e 0x1a5c48f880b117e 0x2674334819b0f36 0x57461d831e80d7) (w 0x267450b8bcb0e3a 0xadc159816f0b66 0x66c4ce866900d6 0x23242d9806880d7)) (q (w 0x1ae0028bcb00d6 0x2b42a680470361 0x1812023c55f01ba 0x1e6c13c8047003a) (w 0x66c0cb8a3f0b3a 0x29043e887d713e6 0x1ac3db87cb0f9e 0x285c3348697123e)))) (q (q (q (w 0x1014462401d933a 0xf8459c80dc808f 0x16b449b822b0672 0x1ae34b891f0b8a) (w 0x1be60684011785 0xaa2038c6510215 0x1d8418f40799182 0xc7a040c0630e9a)) (q (w 0xce451f817109ba 0x184040840107ba 0x295c05c8697123e 0x1fac18f4081800a) (w 0x2e40408891110a 0x1403a806714ae 0x1f2457e846e80cf 0x11242a18a370702))) (q (q (w 0x914037874a8103 0x2040e9842f0472 0x184a037c7cf000a 0x2fbc3cc82b304f2) (w 0x1bc3e2806d00e6 0x267435c86690f36 0x1f2c3e7819b1296 0x19e00280670f6e)) (q (w 0x28c41ed82d51069 0x20c43a986b90802 0x210c03a80631296 0x19e00280670f7a) (w 0x664178824700e1 0x1840658bcf0aae 0x2e434b86590a56 0x11c002819b14ae))))))) (q (q (q (q (q (q (w 0x142023c00500ce 0x2e64123824f05e2 0x1f5c3e9819b0f36 0x11c3db87cb0f9e) (w 0x19645e586810a56 0x19c4ce86690d2e 0xb544a94047800a 0x221c20d88ef106a)) (q (w 0x11c3de88430d7e 0x14033894b0d72 0x1e419b40478892 0x11dc1db839f088e) (w 0x25dc07c85fd0bf2 0x11245248555029e 0x1864a388c480a3 0x1402380510019))) (q (q (w 0x25dc07c831480cf 0x1b628f8a490aaa 0x1a044a385790fa5 0x11c00280671796) (w 0x19e2028004808f 0x11c00e406f907e 0x35c3d6401d800a 0x259c367846f090a)) (q (w 0xf74134804b0702 0x184200831707b6 0x12e00288890eca 0x15a030c0f51241) (w 0xdc025819b0bc6 0x1a04386806300ea 0x1ae45fa893f1796 0x182025c0051296)))) (q (q (q (w 0x1f4402bc19b00b2 0x12c3e787b70f96 0x11c002801d0bc6 0x12e123806a803b) (w 0xe8c29283510071 0x8441ee83db00be 0x20fc200805304d2 0x20f441d85c70096)) (q (w 0x1d441880630ea6 0x743de8047000a 0xe044d184f88073 0x273c11582270afa) (w 0x1c1441f802f0a8e 0xddc4ce86651796 0x20f441d85c717e2 0x1004003402f9086))) (q (q (w 0x1d4c4188039005e 0x1ef441d806300ea 0x2674332801d0b8e 0x3aa003c005008e) (w 0x1c5fa893f0e1a 0x9e40b38532803b 0xacc2a280190f32 0x89c17d82b70f36)) (q (w 0x2fbc16f82390452 0x19bc3e587b7179e 0x1f445f8837717ea 0x1200cc005003a) (w 0x641bc402f86f2 0x26f200cc005003a 0xce409a82690116 0x221c2008a0d07ba))))) (q (q (q (q (w 0xdc4a58a8b0f7a 0x6400386bf0ba6 0x1e00c806f000a 0x1200cc02f065e) (w 0x1c1978019001a 0x3635f8004800f 0x1c00e89110fad 0x6448888428033)) (q (w 0x1d40024007800e 0x762ea80068033 0x2312017c5d7000d 0x22dc446889d0182) (w 0x2fd432d80cb080a 0xd3400e802f000a 0x8fc3f4830a805f 0xe634086d10cea))) (q (q (w 0xc7c04b809914a9 0x1b4448404794ae 0x74224802f0032 0x89c11480608097) (w 0x1fac445805397de 0x12c00c8889110a 0x11a025c01d000a 0x1d444287eb08ba)) (q (w 0x11e002804b0bc6 0xbc00e844900d9 0x8ec11f8326805f 0x1ba45f787cb0f6e) (w 0x260c345802f0fae 0x143e2894b17ea 0x1edc029402f808e 0x1401787d10f96)))) (q (q (q (w 0x12e023801d0f9e 0x26c074865f0431 0x16cc37480490dc2 0x27cc345804b0bc6) (w 0x743e7802f17ea 0x1402387b70f96 0xc7a017c007055e 0x7401040478176)) (q (w 0xc4003c007005e 0x860a68006803b 0x32bc05e846b071d 0x1f2420b818b039a) (w 0x52c0198825003a 0x1f4c3e587b7000e 0x8461487c5000a 0xfbc31b402f8baa))) (q (q (w 0xa4c106869d0afa 0xa6400e8b73021a 0x177c51c85190a2e 0x1edc2f08c391222) (w 0x2a2c12381550f96 0x1c145fa868b1296 0xf240028bcb0e3a 0xbc01080070296)) (q (w 0x7601087d309da 0x840038c29036d 0xa32017c01d000a 0x1f2400b8077017a) (w 0x10bc0138111008a 0x56c0ca87b7104a 0x1f4c4a58a8b048e 0x1f3c003814b000a)))))) (q (q (q (q (q (w 0xbc1e48021003a 0x1c00e802f0076 0x76008812e802f 0x24442ef87d70b62) (w 0x5c0ca8bcb0e3a 0x25f2003c021000e 0x1ae401640179976 0x31242ff894b155a)) (q (w 0x860a58093018e 0x31c20289491711 0xb600380050126 0x860168021000d) (w 0x260c60e805b0051 0x125c5b8402d9296 0x8428f855509f6 0xc626d851e805f))) (q (q (w 0x24c2e980510059 0xba019c0070042 0xc02017c0070126 0x2b140208cbb0476) (w 0x15bc00284ed005e 0x260c35c80c70042 0xdc5e5871d1296 0xbe00380930066)) (q (w 0x22bc01dca790f4d 0x144020cac51976 0x840198037005e 0xbe0038093018e) (w 0xb60498be90059 0x2b1455980430075 0xb401b802317d2 0x31c017894b0d72)))) (q (q (q (w 0xa2011c0070126 0x24c06380210062 0x8a014c023000e 0x25401e402d8bae) (w 0x232017c09301a6 0xf84151803504c2 0x4279805d16e2 0x11f4562813903f2)) (q (w 0x252c35c802f1712 0x140118029005a 0x24c06380950042 0x1443834001800e) (w 0x22cc53c8057132e 0x6040bf81690ba6 0x3f4089867f02fa 0x34c04a8021000a))) (q (q (w 0x2b142624023800e 0xe8c1f0898300a2 0x1b541ef83dd1296 0x25401185d306b6) (w 0x40038093018e 0xef2011c5d70042 0x1442aa8a0d0c46 0xfe44f540298c36)) (q (w 0xa41e28a0d06ba 0x24c5fa868b012a 0x1ae40178041000e 0x31c01080371296) (w 0x8c00080070126 0x3ec5c580168043 0x4011802100fa 0x25404980c701a6))))) (q (q (q (q (w 0x6003802b000e 0x30645e786ab0ed9 0x5e40ba8822800f 0x10fa00bc093012a) (w 0x410f40218002 0xa600082728047 0x1e0441880b314ad 0x8ec00d40198032)) (q (w 0x1f5c0cd802b97de 0x666348018805b 0x1f5c5e580391609 0x1f145f487cb0f6e) (w 0x1463480190ee2 0x17fa00cc001087e 0x66c00d402f818e 0x1dcc3c9878b05e2))) (q (q (w 0x6200dcbcf0f0e 0x169446440318126 0x10ec2f482990b02 0x130c11d8365075e) (w 0x2fbc5b888ed150e 0x19945e586d1179e 0x2fa41398005133a 0x8c01b802f0062)) (q (w 0x88a00cc0190002 0x181a018c4050786 0x8400c40338122 0x8c01880368033) (w 0xa4000843f000a 0x1f2201ac32f0063 0x153a01cc7bd09e2 0x1ef43e785511356)))) (q (q (q (w 0x3fc22b8a570ee2 0x140188629006e 0x10fc01480350e36 0x6601180010032) (w 0xe466880b50ef1 0x10fc01180370032 0x295a00ccc690002 0x421f80230c52)) (q (w 0x1f2c3db802a8063 0xae3de8001000a 0xd63e787d70336 0x1401480310f7a) (w 0x6600c8001087e 0x62018c3cb0a9d 0x26c0a8401998d2 0x2a5445887fb030e))) (q (q (w 0x40028031016e 0x8fc01180370036 0x10fc5e78bef0476 0xa40028be90002) (w 0xbcc063879c8037 0x2fa400d8843179e 0xbc00c8001087e 0x24b448a40198032)) (q (w 0x6e00583990116 0x12017c33d135d 0x91c0174031985e 0xc40738037000a) (w 0xa423380010046 0x6a017c0050d7e 0x4ea00dc0010856 0x6e00d80370186)))))))) (q (q (q (q (q (q (w 0xc63e788050fa5 0x20ec28688e302a5 0xe64018801b107e 0x6e0148005005e) (w 0xb2017c023007d 0x1edc3e587cf065e 0x6c0028001005e 0x1435f802d8052)) (q (w 0x1ef42f283da8063 0x6c0188399005a 0x6e000843f000a 0x1f4c10f803f107d) (w 0x421f80670002 0x3344602402d865e 0x6c018c023006e 0x2c2c01a401b805a))) (q (q (w 0x14016801b0f7a 0x17f200dc0210002 0x6a008c5550022 0x11403b402d829a) (w 0x2f41a0865b1286 0x29446b8727018a 0x91c0cd850d0bc2 0xb43db8b0b0f9e)) (q (w 0x140708011037e 0x2c4c03d8001032a 0x4600d814b104a 0xadc04b817b0255) (w 0x19a428a85bd0566 0x66c4ce8a8711da 0x1edc3e58b0b0f9e 0x2094008804f005a)))) (q (q (q (w 0x8400d8001000a 0x6e0238a568023 0x26f2006c02f0019 0x22c07f83610c36) (w 0x2dc454683e1107e 0xbc41d800d0016 0xa4008871b0002 0x20dc00d88428017)) (q (w 0x87c01b8cd10fba 0x2e00280010016 0x9d41b087f70f75 0x11f41f081390b46) (w 0x2dc435f80e1107e 0x1b440128a8d0986 0x20ec0318bcb0ea6 0xa40028001005e))) (q (q (w 0x2e00580310016 0xddc03485e709a1 0x64c0cd82250476 0x2fbc5e78bf11796) (w 0x1ef400287d70056 0x2c5f480110fa2 0x360a6800b8042 0x30e428c829901d9)) (q (w 0x1edc0ca8123037e 0x16c45e586810f96 0x440028a8711da 0x16c400e800b001a) (w 0x6e005819511da 0x91c32b85190201 0x1f2c3db81bf15c2 0x2dec5e58705150e))))) (q (q (q (q (w 0x77c06280c8803b 0x22415b809701ca 0x40028193146a 0xca010c99d0cd2) (w 0x2dcc37383690fb6 0x2a1c3e58195004e 0x16f4010801d0ade 0x1edc00d804f11da)) (q (w 0x2dec0028825001a 0x76005814b0022 0xacc15b80970255 0x8400e819b003e) (w 0x23b433486590b7a 0x6c027899d0d2e 0x209400687b70f96 0x2c5bd814b0002))) (q (q (w 0x421f8011000a 0x3655681148017 0x292008c0c71891 0x34058819b0a1a) (w 0x4f404a86cf137a 0x140b08aad0146 0x36014800b0032 0x143434582c70ec9)) (q (w 0x6e26387090db6 0x191c00d88051235 0x1400686470726 0x34008401b8052) (w 0x5a006c00b0036 0x5e00c80a3155a 0x1c1c4f68b8b0d09 0x2ab4063809501f6)))) (q (q (q (w 0x2c04980190146 0x311200bc00b002e 0x4944eb817f009a 0x31c5508401012a) (w 0x2ab4051801710f6 0xa4005801902c2 0x31c0034017801a 0xdc06384ac800f)) (q (w 0x2fa45e586d10046 0xa4200cc0170016 0x4002865504c6 0x2a245f08c948037) (w 0x31c00b84e90036 0x2c00680190052 0xf6c54f85fa8037 0x46c09384b10006))) (q (q (w 0x2dc40c183e107ea 0x14000821f004a 0x2fd4345830b05be 0x2c063801b0126) (w 0x1c00680190052 0x4400b800b000a 0x421f800b002e 0x2001c0090003)) (q (w 0x3c00040058636 0x260098000800f 0x152005c31d0001 0x3600380030012) (w 0x2e52007cca10001 0x2fd43378cc10322 0x17542e9882f10c6 0x3400087c3001e)))))) (q (q (q (w 0x4e0a380008023 0x5e38580c71715 0x252c35c80c70611 0x217c0098873070e) (w 0x1c008809310ce 0x4600080090006 0x9c23e807f0e15 0x1c0048003134a)) (q (w 0xdec21940198002 0x217c1f5801910ce 0x1f0c008886f0dbe 0x4007814110e6) (w 0x3e0048003000e 0x3c1f58093002d 0xc003885f0dbe 0x52a00bc0010012))) (q (q (w 0x217c00b813f0756 0x4007801110de 0x328406a8014801f 0x3c42f87c300ca) (w 0x360018001001a 0x219c0638b8b13f1 0x252c35c800d0126 0x1c42f801310e6)) (w 0xf7c00080090006 0xb000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4008,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),Z2047,(R Z3229 u128 128)⟩,⟨⟨Z369,Z4103,Z369,Z369⟩,Z1262,(R u48 Z2331 48),Z3614⟩,⟨(R u77 Z651 77),Z1545,(R u123 Z2634 123),Z3817⟩,⟨(R u82 Z903 82),Z1852,Z2898,Z3928⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1126,Z2089,Z3339⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4123,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,(R u82 Z1323 82),Z2365,Z3651⟩,⟨(R u77 Z670 77),(R u98 (R u65 Z1695 65) 98),Z2692,Z3861⟩,⟨Z948,Z1901,(R (R Z2938 u59 59) u61 61),Z3948⟩⟩,⟨⟨⟨Z194,Z4047,Z194,Z194⟩,Z1188,(R u98 Z2154 98),Z3489⟩,⟨⟨Z530,Z4152,Z530,Z530⟩,Z1428,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3733⟩,⟨(R u32 Z780 32),Z1763,(R (R Z2750 u119 119) u125 125),Z3884⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),Z2997,Z3967⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4081,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1227,Z2253,Z3559⟩,⟨Z555,(R u32 Z1501 32),(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨Z808,Z1796,Z2794,Z3910⟩,⟨Z1043,Z2011,(R (R u60 (R (R (R Z3096 u28 28) u44 44) u59 59) 60) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1087 18),(R Z2059 u112 112),Z3319⟩,⟨⟨(R Z400 u71 71),Z4108,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1274,Z2338,Z3618⟩,⟨(R u77 Z656 77),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2643 u119 119),Z3829⟩,⟨(R u82 Z910 82),Z1867,(R (R Z2907 u119 119) u128 128),Z3933⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4033,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u7 Z1135 7),Z2100,Z3422⟩,⟨⟨Z495,Z4128,Z495,Z495⟩,(R u82 Z1332 82),(R Z2381 u112 112),Z3683⟩,⟨(R u77 Z700 77),(R u98 Z1731 98),(R Z2699 u124 124),Z3866⟩,⟨Z960,(R u34 Z1906 34),Z2946,Z3953⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4053,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1196 32),Z2166,Z3498⟩,⟨⟨Z534,Z4157,Z534,Z534⟩,Z1447,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3739⟩,⟨(R u32 Z785 32),Z1769,Z2756,Z3896⟩,⟨(R u82 Z1008 82),Z1958,(R Z3013 u124 124),Z3971⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4089,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1233 u96 96),Z2281,Z3575⟩,⟨Z565,Z1510,(R u98 (R u82 Z2586 82) 98),Z3787⟩,⟨Z830,(R u34 Z1811 34),Z2802,Z3914⟩,⟨Z1051,Z2017,Z3196,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1107 82),Z2067,Z3324⟩,⟨⟨(R Z404 u71 71),Z4113,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1286,(R u48 Z2343 48),Z3633⟩,⟨(R u77 Z660 77),Z1659,Z2654,Z3835⟩,⟨Z917,Z1880,(R Z2911 u128 128),Z3937⟩⟩,⟨⟨⟨Z158,Z4038,Z158,Z158⟩,(R (R Z1177 u95 95) u119 119),Z2114,Z3451⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,Z1355,(R u63 (R u48 Z2392 48) 63),Z3697⟩,⟨(R u77 Z706 77),(R u98 Z1737 98),(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨Z965,(R u34 Z1917 34),Z2965,Z3957⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4058,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R u32 Z1202 32),(R (R Z2193 u44 44) u59 59),Z3524⟩,⟨⟨Z543,Z4162,Z543,Z543⟩,(R (R (R Z1471 u13 13) u31 31) u61 61),Z2512,Z3758⟩,⟨(R u32 Z791 32),Z1779,Z2778,Z3900⟩,⟨Z1021,(R Z1979 u55 55),(R u127 (R u123 Z3057 123) 127),Z3976⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4093,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1239,(R (R Z2302 u13 13) u61 61),Z3589⟩,⟨Z615,(R u32 Z1515 32),Z2604,Z3800⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),Z2871,Z3919⟩,⟨Z1064,(R u48 Z2028 48),(R (R Z3201 u61 61) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4023,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1114 82),Z2077,Z3331⟩,⟨⟨(R u1 Z421 1),Z4118,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),Z2361,Z3641⟩,⟨(R u77 Z666 77),(R u34 (R u1 Z1669 1) 34),(R u60 Z2665 60),Z3849⟩,⟨Z934,Z1892,Z2932,Z3942⟩⟩,⟨⟨⟨Z184,Z4043,Z184,Z184⟩,Z1182,(R u34 Z2125 34),Z3463⟩,⟨⟨Z524,Z4146,Z524,Z524⟩,(R (R Z1367 u31 31) u59 59),(R u63 Z2399 63),Z3716⟩,⟨(R u7 Z729 7),Z1746,Z2733,Z3880⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z2972,Z3962⟩⟩,⟨⟨⟨Z287,Z4062,Z287,Z287⟩,Z1214,(R u123 Z2210 123),Z3540⟩,⟨Z547,(R u77 Z1481 77),Z2538,Z3763⟩,⟨(R u48 (R u32 Z796 32) 48),Z1789,Z2783,Z3905⟩,⟨Z1032,(R (R Z2007 u71 71) u119 119),(R (R u123 Z3068 123) u124 124),Z3981⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4097,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1251,(R u77 Z2320 77),Z3595⟩,⟨(R u77 Z646 77),Z1533,(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64),Z3923⟩,⟨Z1072,Z2040,(R (R Z3225 u125 125) u128 128),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4009,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),Z2053,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z391,Z4104,Z391,Z391⟩,Z1267,(R u48 Z2332 48),Z3615⟩,⟨(R u77 Z652 77),Z1546,(R u123 Z2635 123),Z3823⟩,⟨(R u82 Z906 82),Z1854,Z2901,Z3929⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4029,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,Z2091,Z3341⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4125,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,(R u82 Z1325 82),Z2374,Z3661⟩,⟨Z671,(R u34 Z1720 34),(R Z2694 u124 124),Z3862⟩,⟨Z949,Z1903,(R u123 Z2940 123),Z3949⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4049,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1189,(R u98 Z2157 98),Z3493⟩,⟨⟨Z531,Z4153,Z531,Z531⟩,(R (R Z1442 u96 96) u124 124),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3735⟩,⟨(R u48 Z781 48),Z1764,(R (R Z2752 u119 119) u125 125),Z3885⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z2998,Z3968⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4082,(R u7 Z308 7),(R u7 Z308 7)⟩,(R Z1229 u96 96),Z2258,Z3560⟩,⟨Z556,(R u32 Z1502 32),(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨Z814,Z1799,Z2799,Z3911⟩,⟨Z1044,(R u48 Z2013 48),Z3177,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4015,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),(R Z2063 u112 112),Z3320⟩,⟨⟨(R Z401 u71 71),Z4109,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1280,Z2339,Z3619⟩,⟨(R u77 Z657 77),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2647,Z3830⟩,⟨(R u82 Z912 82),Z1872,(R Z2908 u119 119),Z3934⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4034,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u7 Z1141 7),Z2102,Z3424⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,(R u82 Z1334 82),(R u63 (R u48 Z2385 48) 63),Z3684⟩,⟨(R u77 Z701 77),(R u98 Z1732 98),Z2700,Z3868⟩,⟨Z961,(R u34 Z1910 34),(R u123 Z2952 123),Z3954⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4054,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,(R u32 Z1197 32),Z2170,Z3500⟩,⟨⟨Z539,Z4158,Z539,Z539⟩,Z1452,Z2488,Z3745⟩,⟨(R u48 Z786 48),Z1770,Z2757,Z3897⟩,⟨(R u82 Z1009 82),Z1959,(R Z3015 u124 124),Z3973⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4090,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1234 u96 96),(R Z2297 u61 61),Z3577⟩,⟨Z612,(R u32 Z1512 32),(R u98 (R u82 Z2587 82) 98),Z3789⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z2804,Z3915⟩,⟨Z1053,(R u48 Z2019 48),(R (R Z3198 u61 61) u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1108 82),Z2070,Z3325⟩,⟨⟨Z405,Z4114,Z405,Z405⟩,Z1288,(R u48 Z2344 48),Z3635⟩,⟨(R u77 Z663 77),(R u34 (R u1 Z1663 1) 34),(R u60 Z2655 60),Z3837⟩,⟨Z922,Z1881,Z2912,Z3939⟩⟩,⟨⟨⟨Z172,Z4039,Z172,Z172⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2115,Z3452⟩,⟨⟨Z518,Z4142,Z518,Z518⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u63 Z2394 63),Z3703⟩,⟨(R u77 Z707 77),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3876⟩,⟨Z966,(R u34 Z1922 34),(R u60 Z2966 60),Z3958⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4059,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1205,(R (R Z2195 u44 44) u59 59),Z3525⟩,⟨⟨Z544,Z4164,Z544,Z544⟩,(R (R (R Z1473 u13 13) u31 31) u61 61),Z2513,Z3759⟩,⟨(R u48 Z792 48),Z1780,Z2779,Z3901⟩,⟨Z1023,Z1985,(R u127 (R u123 Z3061 123) 127),Z3977⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4094,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1245,Z2307,Z3591⟩,⟨Z616,(R u32 Z1516 32),(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),Z2872,Z3920⟩,⟨Z1065,(R u48 Z2029 48),Z3220,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4024,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1115 82),Z2080,Z3333⟩,⟨⟨(R u1 Z426 1),Z4119,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1316 82),Z2362,Z3642⟩,⟨(R u77 Z667 77),(R u98 (R u65 Z1689 65) 98),Z2670,Z3854⟩,⟨Z935,Z1893,(R (R Z2933 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨Z185,Z4044,Z185,Z185⟩,(R u32 Z1184 32),(R u34 Z2134 34),Z3465⟩,⟨⟨Z525,Z4147,Z525,Z525⟩,(R u123 Z1382 123),(R u63 Z2401 63),Z3718⟩,⟨(R (R Z747 u13 13) u31 31),Z1751,Z2736,Z3881⟩,⟨(R u18 Z983 18),(R u98 Z1938 98),(R u60 Z2977 60),Z3963⟩⟩,⟨⟨⟨Z288,Z4064,Z288,Z288⟩,Z1215,(R u123 Z2212 123),Z3543⟩,⟨Z548,(R u77 Z1490 77),Z2539,Z3764⟩,⟨(R u48 (R u32 Z797 32) 48),Z1790,Z2787,Z3906⟩,⟨Z1037,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64),Z3982⟩⟩,⟨⟨⟨Z353,Z4098,Z353,Z353⟩,Z1254,(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨(R u77 Z647 77),Z1534,(R u123 Z2622 123),Z3810⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R (R Z2881 u55 55) u64 64),Z3924⟩,⟨Z1074,Z2041,(R (R Z3226 u125 125) u128 128),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1082 18),Z2056,Z3317⟩,⟨⟨Z395,Z4106,Z395,Z395⟩,Z1268,(R u48 Z2333 48),Z3616⟩,⟨(R u77 Z653 77),(R Z1547 u96 96),Z2636,Z3826⟩,⟨(R u82 Z907 82),Z1855,Z2904,Z3930⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1130,Z2094,Z3384⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,(R u82 Z1328 82),Z2375,Z3670⟩,⟨(R Z692 u13 13),(R u34 (R Z1729 u2 2) 34),Z2696,Z3863⟩,⟨Z950,Z1904,(R u123 Z2941 123),Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4051,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u32 Z1190 32),(R u98 Z2158 98),Z3495⟩,⟨⟨Z532,Z4154,Z532,Z532⟩,(R (R Z1443 u96 96) u124 124),(R (R u48 Z2459 48) u64 64),Z3737⟩,⟨(R u32 Z783 32),Z1766,Z2753,Z3886⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z3001,Z3969⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4083,(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1230 u96 96),(R (R Z2270 u112 112) u124 124),Z3572⟩,⟨Z557,(R u32 Z1503 32),(R u98 (R u82 Z2577 82) 98),Z3784⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1800 34),Z2800,Z3912⟩,⟨Z1046,Z2014,Z3194,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4016,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),Z2064,Z3321⟩,⟨⟨(R Z402 u71 71),Z4110,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1282,(R u48 Z2341 48),Z3620⟩,⟨(R u77 Z658 77),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u60 Z2652 60),Z3831⟩,⟨(R u82 Z914 82),Z1874,(R (R Z2909 u119 119) u128 128),Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1151 u31 31) u55 55),Z2103,Z3427⟩,⟨⟨Z498,Z4130,Z498,Z498⟩,Z1337,(R u63 (R u48 Z2388 48) 63),Z3686⟩,⟨(R u77 Z702 77),(R u98 Z1735 98),Z2706,Z3873⟩,⟨Z962,(R u34 Z1911 34),(R u123 Z2953 123),Z3955⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4055,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1199 32),Z2185,Z3510⟩,⟨⟨Z541,Z4159,Z541,Z541⟩,(R (R Z1469 u31 31) u61 61),Z2499,Z3749⟩,⟨(R u48 (R u32 Z787 32) 48),Z1777,Z2762,Z3898⟩,⟨(R u82 Z1011 82),(R u7 Z1962 7),(R u127 (R u123 Z3055 123) 127),Z3974⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4091,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1235,(R (R Z2299 u13 13) u61 61),Z3578⟩,⟨Z613,(R u32 Z1513 32),Z2594,Z3791⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z2805,Z3917⟩,⟨Z1058,(R u48 Z2020 48),(R (R Z3199 u61 61) u64 64),Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4021,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1109 82),Z2074,Z3327⟩,⟨⟨Z406,Z4116,Z406,Z406⟩,(R u18 Z1293 18),(R u48 Z2345 48),Z3637⟩,⟨(R u77 Z664 77),(R u34 (R u1 Z1666 1) 34),(R u60 Z2656 60),Z3847⟩,⟨Z924,Z1886,Z2920,Z3940⟩⟩,⟨⟨⟨Z173,Z4040,Z173,Z173⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2117,Z3460⟩,⟨⟨Z519,Z4143,Z519,Z519⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u63 Z2396 63),Z3704⟩,⟨Z723,(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3878⟩,⟨Z967,(R u98 Z1932 98),(R u60 Z2968 60),Z3960⟩⟩,⟨⟨⟨Z262,Z4060,Z262,Z262⟩,Z1211,(R Z2196 u59 59),Z3536⟩,⟨⟨Z545,Z4166,Z545,Z545⟩,Z1478,Z2525,Z3760⟩,⟨(R u48 (R u32 Z793 32) 48),Z1781,Z2781,Z3902⟩,⟨Z1025,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127),Z3978⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4095,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1247,(R u77 Z2309 77),Z3593⟩,⟨Z617,Z1525,(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),Z2875,Z3921⟩,⟨Z1069,(R u48 Z2031 48),Z3221,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4026,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1120 82),Z2083,Z3335⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4120,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,(R u82 Z1319 82),Z2363,Z3644⟩,⟨(R u77 Z668 77),(R u98 (R u65 Z1692 65) 98),Z2679,Z3858⟩,⟨Z936,Z1894,(R (R Z2934 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4045,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1185,(R u98 Z2148 98),Z3467⟩,⟨⟨Z528,Z4148,Z528,Z528⟩,(R Z1388 u95 95),(R u63 Z2402 63),Z3719⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1752,(R (R Z2747 u119 119) u125 125),Z3882⟩,⟨(R Z995 u28 28),(R u98 Z1942 98),(R u60 Z2978 60),Z3964⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4079,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1218,(R u123 Z2216 123),Z3546⟩,⟨Z550,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨Z804,Z1791,Z2788,Z3907⟩,⟨Z1038,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z3983⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4101,(R u7 Z356 7),(R u7 Z356 7)⟩,Z1256,Z2329,Z3602⟩,⟨(R u77 Z648 77),Z1535,(R u123 Z2629 123),Z3813⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),(R (R Z2883 u55 55) u64 64),Z3926⟩,⟨Z1075,Z2043,(R (R Z3227 u125 125) u128 128),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),(R Z2058 u112 112),Z3318⟩,⟨⟨Z399,Z4107,Z399,Z399⟩,Z1271,Z2336,Z3617⟩,⟨(R u77 Z654 77),(R u32 Z1620 32),(R u123 Z2640 123),Z3828⟩,⟨(R u82 Z909 82),Z1866,(R (R Z2906 u119 119) u128 128),Z3932⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4031,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u7 Z1132 7),Z2096,Z3385⟩,⟨⟨Z486,Z4127,Z486,Z486⟩,(R u82 Z1329 82),(R Z2377 u112 112),Z3680⟩,⟨(R Z695 u13 13),(R u98 Z1730 98),(R Z2697 u124 124),Z3864⟩,⟨Z951,Z1905,(R u123 Z2942 123),Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4052,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u32 Z1191 32),(R u98 Z2160 98),Z3496⟩,⟨⟨Z533,Z4155,Z533,Z533⟩,(R (R Z1445 u96 96) u124 124),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3738⟩,⟨(R u48 Z784 48),Z1768,Z2755,Z3895⟩,⟨(R u82 Z1007 82),Z1955,Z3010,Z3970⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4084,(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1232 u96 96),Z2276,Z3574⟩,⟨Z564,(R u32 Z1504 32),(R u98 (R u82 Z2583 82) 98),Z3786⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1802 34),Z2801,Z3913⟩,⟨Z1048,(R u48 Z2016 48),Z3195,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4017,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1103 82),Z2065,Z3323⟩,⟨⟨(R Z403 u71 71),Z4111,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1285,(R u48 Z2342 48),Z3632⟩,⟨(R u77 Z659 77),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2653,Z3833⟩,⟨(R u82 (R Z916 u66 66) 82),Z1875,(R (R Z2910 u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4037,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R Z1176 u71 71) u95 95),Z2112,Z3428⟩,⟨⟨(R Z506 u66 66),Z4132,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1341,(R u63 (R u48 Z2390 48) 63),Z3689⟩,⟨(R u77 Z704 77),(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨Z964,(R u34 Z1916 34),(R Z2963 u125 125),Z3956⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4057,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R u32 Z1200 32),(R (R Z2191 u44 44) u59 59),Z3517⟩,⟨⟨Z542,Z4161,Z542,Z542⟩,(R (R (R Z1470 u13 13) u31 31) u61 61),Z2511,Z3756⟩,⟨(R u48 Z790 48),Z1778,Z2776,Z3899⟩,⟨(R u82 Z1012 82),(R u7 Z1971 7),(R u127 (R u123 Z3056 123) 127),Z3975⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4092,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1236,(R (R Z2300 u13 13) u61 61),Z3579⟩,⟨Z614,(R u32 Z1514 32),Z2598,Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2859,Z3918⟩,⟨Z1063,(R u48 Z2025 48),(R (R Z3200 u61 61) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨Z88,Z4022,Z88,Z88⟩,(R u82 Z1113 82),Z2076,Z3328⟩,⟨⟨(R u1 Z420 1),Z4117,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1297 18),Z2354,Z3639⟩,⟨(R u77 Z665 77),(R u34 (R u1 Z1668 1) 34),(R u60 Z2664 60),Z3848⟩,⟨Z926,Z1888,Z2922,Z3941⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2122 34),Z3462⟩,⟨⟨Z522,Z4145,Z522,Z522⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 Z2398 63),Z3706⟩,⟨Z724,(R u98 (R Z1745 u66 66) 98),Z2732,Z3879⟩,⟨Z970,(R u98 Z1936 98),(R u60 Z2969 60),Z3961⟩⟩,⟨⟨⟨Z275,Z4061,Z275,Z275⟩,Z1212,(R u123 Z2204 123),Z3538⟩,⟨Z546,(R u77 Z1479 77),Z2537,Z3762⟩,⟨(R u48 Z795 48),Z1782,Z2782,Z3904⟩,⟨Z1027,(R (R Z2006 u71 71) u111 111),(R u127 (R u123 Z3063 123) 127),Z3980⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4096,(R u7 Z322 7),(R u7 Z322 7)⟩,Z1248,(R u77 Z2311 77),Z3594⟩,⟨(R u77 Z645 77),Z1532,(R (R Z2619 u55 55) u59 59),Z3805⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1838 98),Z2878,Z3922⟩,⟨Z1070,Z2034,(R (R Z3224 u125 125) u128 128),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1121 82),Z2088,Z3337⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4121,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,(R u82 Z1322 82),Z2364,Z3649⟩,⟨(R u77 Z669 77),(R u98 (R u65 Z1694 65) 98),Z2680,Z3860⟩,⟨Z940,Z1900,(R (R Z2935 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4046,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u32 Z1187 32),(R u98 Z2151 98),Z3488⟩,⟨⟨Z529,Z4151,Z529,Z529⟩,Z1423,(R u48 Z2450 48),Z3722⟩,⟨Z777,Z1754,(R (R Z2748 u119 119) u125 125),Z3883⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z2990,Z3965⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4080,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1224,(R Z2218 u111 111),Z3553⟩,⟨Z551,Z1500,(R u34 (R u18 Z2557 18) 34),Z3769⟩,⟨Z805,Z1795,Z2793,Z3908⟩,⟨Z1039,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R u60 (R (R (R Z3094 u28 28) u44 44) u59 59) 60) u64 64),Z3984⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4102,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1260,(R u48 Z2330 48),Z3613⟩,⟨(R u77 Z650 77),Z1536,Z2630,Z3816⟩,⟨(R u82 Z902 82),Z1850,(R (R Z2884 u55 55) u64 64),Z3927⟩,⟨Z1076,Z2044,(R Z3228 u125 125),Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
