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
private def s2577394 : Store4 := (node (node (node (node (node (lf 90119) (lf 797232803100295312) (lf 778319) (lf 3309933)) (node (lf 1204243) (lf 401441) (lf 129207784521898) (lf 16912679036)) (node (lf 8117414157133615890572) (lf 120410416439435) (lf 1892535) (lf 113261375242286)) (node (lf 58827831877675) (lf 120410953375891) (lf 3277107) (lf 126458199326806))) (node (node (lf 4764917767) (lf 133603213598867) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 117108525670547) (lf 1679561) (lf 139104396091597) (lf 10603487262)) (node (lf 270367) (lf 14832771277) (lf 139104597278908) (lf 1491045)) (node (lf 8633859947400709554314) (lf 9003002018649834406036) (lf 3227973) (lf 16108003440))) (node (node (lf 2885902347) (lf 32439015923739) (lf 57731273482311) (lf 86871082516496)) (node (lf 118209782161559) (lf 98531217821732469624815622) (lf 132506990739664) (lf 138549069316126)) (node (lf 160535408902178) (lf 5436465229) (lf 3383707) (lf 131953878499386)) (node (lf 12684992653) (lf 12765570287955625001034) (lf 3260753) (lf 12684992653))) (node (node (lf 5301854219) (lf 68723570860077) (lf 13282160193960349040712) (lf 1245219)) (node (lf 50031738724379) (lf 15638077641) (lf 16309313715) (lf 1876003)) (node (lf 100616656707719) (lf 132505178546321) (lf 3178789) (lf 16107724912)) (node (lf 1450033) (lf 8389369941) (lf 3408225) (lf 1450033)))) (node (node (node (lf 1335431) (lf 1080961228892078224) (lf 6376087583) (lf 3457393)) (node (lf 3422773267) (lf 614467) (lf 62129722712109) (lf 12215091228)) (node (lf 2214846487) (lf 8634004080183119200394) (lf 25233883240) (lf 15369355310)) (node (lf 90067113590792198824411146) (lf 1744981) (lf 3506491) (lf 138552827412566))) (node (node (lf 13355901063) (lf 12148170901) (lf 8634112179769926238370) (lf 3416479)) (node (lf 47830836371475) (lf 1876173) (lf 8855504637150434525356) (lf 102265185058846)) (node (lf 88521357631633) (lf 1695823) (lf 3129438) (lf 16107618416)) (node (lf 4094009387) (lf 1540282755446259734) (lf 3211591) (lf 16913309820))) (node (node (lf 13624500363) (lf 1414162721943142426) (lf 1612345298024710182) (lf 102264245534736)) (node (lf 100615985488007) (lf 127008023109831) (lf 1085497268139327664) (lf 1491107)) (node (lf 1876137) (lf 7583965261) (lf 3293455) (lf 14362001475)) (node (lf 1433647) (lf 120960977617098) (lf 3293523) (lf 1433647))) (node (node (lf 5301985311) (lf 11658900734477227884572) (lf 1080992019110461640) (lf 12483493946)) (node (lf 50029859659787) (lf 58829174317131) (lf 7852679253) (lf 15704342563)) (node (lf 8486285992611741450374) (lf 63227757764691) (lf 3309861) (lf 117661569302606)) (node (lf 62125695688721) (lf 8389369885) (lf 3539297) (lf 62125695688721)))) (node (node (node (lf 1597579) (lf 1378164161560985618) (lf 6241787937) (lf 3391859)) (node (lf 14161191059) (lf 1663171) (lf 68727060930605) (lf 117658213859356)) (node (lf 1310879) (lf 7315497035) (lf 1711436585663037532) (lf 133052584837166)) (node (lf 129204361732267) (lf 14832804051) (lf 3375425) (lf 128657491050586))) (node (node (lf 92919001325703) (lf 100617327796375) (lf 860261) (lf 3383707)) (node (lf 87421443301523) (lf 47834058006599) (lf 62129722695729) (lf 117658348077086)) (node (lf 319523) (lf 12322848423588720623686) (lf 3227907) (lf 13087752250)) (node (lf 7315365933) (lf 14430134423) (lf 3244363) (lf 138553901154406))) (node (node (lf 918828892453707914) (lf 12617998514) (lf 128108608413863) (lf 119856431841296)) (node (lf 7896026202252887867526) (lf 1646665) (lf 63228563054643) (lf 1335363)) (node (lf 1026919682631073954) (lf 7583965201) (lf 3293463) (lf 1876035)) (node (lf 3154468903) (lf 1810525) (lf 3490135) (lf 3154468903))) (node (node (lf 5436219409) (lf 139100906021037) (lf 1630362445917470794) (lf 14362542166)) (node (lf 1286173) (lf 99739700883462732043010058) (lf 139104664330421) (lf 16241279011)) (node (lf 15637749927) (lf 63227757748243) (lf 3162411) (lf 126457662455886)) (node (lf 11216124826914795126800) (lf 139103053766861) (lf 3424615) (lf 11216124826914795126800)))) (node (node (node (lf 1105927) (lf 133603213615283) (lf 193520355377184) (lf 3252619)) (node (lf 945853788350218387) (lf 696393) (lf 139104396091627) (lf 128653330300956)) (node (lf 2214846493) (lf 14027432139) (lf 139104664395965) (lf 1597622)) (node (lf 129205167055019) (lf 16443449557) (lf 3506497) (lf 15435874405))) (node (node (lf 2885787659) (lf 100617260679318) (lf 1908965) (lf 3506559)) (node (lf 100615985504407) (lf 47834057990151) (lf 1657386792527724592) (lf 126454441230366)) (node (lf 1368227) (lf 13960339658) (lf 3350935) (lf 12483076154)) (node (lf 15906218155) (lf 1794139) (lf 3490127) (lf 133057014022256))) (node (node (lf 3154370577) (lf 1548349) (lf 1908841) (lf 131951059927056)) (node (lf 972861642219094152) (lf 14564270279) (lf 1666395090623021106) (lf 14362001443)) (node (lf 1324114368157466630) (lf 132505178595529) (lf 3408159) (lf 15436636262)) (node (lf 96768768688294) (lf 6241869853) (lf 3178845) (lf 96768768688294))) (node (node (lf 936836693155217544) (lf 851282596235411612) (lf 130307900137643) (lf 15436284006)) (node (lf 990879889489035404) (lf 129206509478091) (lf 1990887) (lf 12215238702)) (node (lf 1044931881915957384) (lf 118211795902611) (lf 3457327) (lf 138552290541646)) (node (lf 132503030849705) (lf 139103053652125) (lf 3391851) (lf 132503030849705))))) (node (node (node (node (lf 9518817198302440800262) (lf 1080961229026328744) (lf 778271) (lf 3342701)) (node (lf 1812127763) (lf 175925887369248) (lf 1941613) (lf 86871887822876)) (node (lf 1302559) (lf 129206509461643) (lf 1761463) (lf 117659421818926)) (node (lf 58827831894059) (lf 133605361344659) (lf 3309875) (lf 128657222615126))) (node (node (lf 4765048839) (lf 8929043885775664726162) (lf 106994141352965631956762658) (lf 3219847)) (node (lf 99516339658901) (lf 1745097) (lf 139104396091565) (lf 10940039198)) (node (lf 270365) (lf 15906513101) (lf 139104060407996) (lf 1876150)) (node (lf 8633913990596238000266) (lf 1761367) (lf 3293509) (lf 16241279077))) (node (node (lf 5033385995) (lf 1414163272303001642) (lf 1612345848116297798) (lf 10939924496)) (node (lf 100615985488019) (lf 118211393167559) (lf 132506990739632) (lf 11677319203)) (node (lf 1384611) (lf 5436465225) (lf 3162383) (lf 133053390143546)) (node (lf 15906349229) (lf 12765570287955625000986) (lf 3342673) (lf 15906349229))) (node (node (lf 5301985291) (lf 4094009373) (lf 132506789404873) (lf 1335448)) (node (lf 32437673615379) (lf 15638143177) (lf 1099011914909499570) (lf 1335397)) (node (lf 100617059360903) (lf 941365585509941392) (lf 3195173) (lf 16241279043)) (node (lf 3288719405) (lf 6241820701) (lf 3440993) (lf 3288719405)))) (node (node (node (lf 1597575) (lf 1466419) (lf 6376054863) (lf 3482023)) (node (lf 5570256915) (lf 680003) (lf 68726792478797) (lf 102265050841116)) (node (lf 2080595991) (lf 8634058123378647646346) (lf 2072701) (lf 126455514972206)) (node (lf 90068884478223274941366282) (lf 6241820755) (lf 3522875) (lf 14630559834))) (node (node (lf 13356032135) (lf 16443154611) (lf 8929260084949279064226) (lf 3441021)) (node (lf 47830836371463) (lf 1876181) (lf 9298226494919463764140) (lf 10603749406)) (node (lf 88521357598865) (lf 44535523139655) (lf 3162371) (lf 16241836146)) (node (lf 3020251149) (lf 12617996332616565440534) (lf 3293511) (lf 128658296356966))) (node (node (lf 42333143965709) (lf 103916399648939) (lf 15638257891) (lf 13087408144)) (node (lf 118208171532423) (lf 118211393151111) (lf 1990771) (lf 12482723875)) (node (lf 1482925) (lf 5436448785) (lf 3162391) (lf 14362894422)) (node (lf 26941189349415) (lf 14765744338) (lf 3359063) (lf 26941189349415))) (node (node (lf 9961593097067841011718) (lf 103916399665309) (lf 1049465172316979368) (lf 1245251)) (node (lf 50031738740763) (lf 58829979639883) (lf 13724936101522781798484) (lf 15704809578)) (node (lf 8486322021408760414342) (lf 63228026200147) (lf 3326245) (lf 119860592590926)) (node (lf 3288702993) (lf 105181121517887267174711324) (lf 3228003) (lf 3288702993)))) (node (node (node (lf 1335443) (lf 102816619602099) (lf 193520355475536) (lf 3424627)) (node (lf 12013723795) (lf 1728707) (lf 110016382146554406048989228) (lf 119857237147676)) (node (lf 10738720918) (lf 6241787981) (lf 1711436585663037500) (lf 138550143057966)) (node (lf 102815948431499) (lf 16443416787) (lf 3408193) (lf 131956025983066))) (node (node (lf 92919001391241) (lf 12282388647) (lf 893029) (lf 3408255)) (node (lf 100615582834835) (lf 56630151028807) (lf 62129722499121) (lf 119857371365406)) (node (lf 352291) (lf 114912858300615) (lf 3260675) (lf 113262180548666)) (node (lf 11879686315) (lf 14430036119) (lf 3342667) (lf 131957099724906))) (node (node (lf 2080514059) (lf 12617998506) (lf 15504007335) (lf 15369109520)) (node (lf 720660063086346376) (lf 5436416071) (lf 1666395641519816786) (lf 1597603)) (node (lf 1368103) (lf 101553901283135817486237712) (lf 3244315) (lf 1597541)) (node (lf 1360113478899417126) (lf 6241869909) (lf 3359067) (lf 1360113478899417126))) (node (node (lf 114910844559501) (lf 139100906021021) (lf 1630362445917470762) (lf 14630977626)) (node (lf 85837127663781805736280076) (lf 99740291179273090748661770) (lf 1135041812513980596) (lf 16241680498)) (node (lf 11879653513) (lf 102157552558725185994768402) (lf 3309867) (lf 128656685744206)) (node (lf 97318524526737) (lf 121510733389981) (lf 3457383) (lf 97318524526737)))) (node (node (node (lf 188423) (lf 102816619585683) (lf 193520221159456) (lf 3375481)) (node (lf 86321931657363) (lf 11953940565911115726914) (lf 132507057873101) (lf 131951865233436)) (node (lf 2214846493) (lf 14832738507) (lf 139104127525053) (lf 13825917006)) (node (lf 129204361715851) (lf 14564368533) (lf 3522881) (lf 15436914790))) (node (node (lf 221195) (lf 1531963) (lf 1941733) (lf 3539327)) (node (lf 118208171548823) (lf 56630687883271) (lf 1657386792259289136) (lf 128653464518686)) (node (lf 1400995) (lf 13960339654) (lf 3482023) (lf 15369453626)) (node (lf 12685025453) (lf 51133398278219) (lf 3178833) (lf 138554572243056))) (node (node (lf 5301854225) (lf 4094124077) (lf 7584161895) (lf 133050571571216)) (node (lf 972865490711134344) (lf 15638012103) (lf 16443662547) (lf 14362632278)) (node (lf 100617059377319) (lf 114912858284177) (lf 3440927) (lf 15704342595)) (node (lf 11812593834) (lf 68725718605909) (lf 3244381) (lf 11812593834))) (node (node (lf 936845489248239752) (lf 1135011022027194524) (lf 129758144512202) (lf 15704719466)) (node (lf 990895282853224596) (lf 129207314784459) (lf 1990871) (lf 102266258800686)) (node (lf 1400875) (lf 133605361361107) (lf 3522863) (lf 119861129461846)) (node (lf 132503030849681) (lf 995415378645057692) (lf 3457387) (lf 132503030849681))))) (node (node (node (node (lf 1138823) (lf 1080961229026328720) (lf 6376087639) (lf 3285391)) (node (lf 3422740499) (lf 1597507) (lf 68727060930667) (lf 10940022812)) (node (lf 18144022454295) (lf 129207314768011) (lf 133056343752886) (lf 119858445107246)) (node (lf 58827026554891) (lf 8929206034056162730178) (lf 3326259) (lf 131955757547606))) (node (node (lf 13355786375) (lf 8929061900174174208146) (lf 106994141370980030466244642) (lf 3375485)) (node (lf 117108525703317) (lf 1876169) (lf 9298240007368016167116) (lf 95668115193886)) (node (lf 270353) (lf 15906611405) (lf 1139544861982818492) (lf 15436529766)) (node (lf 1417261) (lf 1540282755446358086) (lf 3342661) (lf 16242221170))) (node (node (lf 11476770955) (lf 1414163272303001626) (lf 1612345848116297766) (lf 95667175669776)) (node (lf 118208171532435) (lf 127007486189767) (lf 132506990543024) (lf 11678277678)) (node (lf 1417385) (lf 7583965263) (lf 3211535) (lf 138550948364346)) (node (lf 15906218125) (lf 12765570287955624935450) (lf 3162451) (lf 15906218125))) (node (node (lf 3154370567) (lf 8389107757) (lf 132506789404841) (lf 11678187566)) (node (lf 50029859659795) (lf 1663051) (lf 2007157) (lf 15435874339)) (node (lf 127005875364007) (lf 1728595) (lf 3227941) (lf 16241942642)) (node (lf 3288719377) (lf 8389369933) (lf 3490145) (lf 3288719377)))) (node (node (node (lf 1204363) (lf 63225878437907) (lf 6376054815) (lf 3506545)) (node (lf 5570453523) (lf 811075) (lf 68726792478765) (lf 13087506460)) (node (lf 10551960966121102983190) (lf 5436448843) (lf 68727329366109) (lf 128654538260526)) (node (lf 90068884532266470469812234) (lf 7852499029) (lf 3277117) (lf 15369715802))) (node (node (lf 891803995751907463) (lf 12685058197) (lf 8929278099347788546210) (lf 3539325)) (node (lf 1252017190627065862) (lf 1026937276964864194) (lf 9298240007367613317292) (lf 13087522846)) (node (lf 88521223381137) (lf 5436465227) (lf 3187075) (lf 16912924796)) (node (lf 7315234859) (lf 14564384967) (lf 3342663) (lf 131956831289446))) (node (node (lf 86321394720907) (lf 103366643826858) (lf 15638257863) (lf 113259361976336)) (node (lf 118209782210711) (lf 127007486173319) (lf 64329148555347) (lf 12483584058)) (node (lf 1876141) (lf 7583965257) (lf 3211543) (lf 14630469699)) (node (lf 3288719403) (lf 14765744330) (lf 3408215) (lf 3288719403))) (node (node (lf 9961593105863934033926) (lf 139100906021045) (lf 1080992018976014504) (lf 1597592)) (node (lf 50031738707979) (lf 58829174300683) (lf 139104664576213) (lf 16107044899)) (node (lf 11879653543) (lf 63228026216531) (lf 3162407) (lf 13825253454)) (node (lf 7583703085) (lf 139103053766869) (lf 3309923) (lf 7583703085)))) (node (node (node (lf 1597587) (lf 100617462112403) (lf 193520355475488) (lf 3309941)) (node (lf 14161207443) (lf 1859779) (lf 110016824868412175078228012) (lf 15369207836)) (node (lf 1302678) (lf 7315529805) (lf 1711436585662906428) (lf 12483739706)) (node (lf 129205167038635) (lf 14295916693) (lf 3440961) (lf 133055537627226))) (node (node (lf 110511187435657) (lf 12282388631) (lf 958565) (lf 3441023)) (node (lf 118207768879251) (lf 56630687899719) (lf 1657386792527921232) (lf 10604027934)) (node (lf 417827) (lf 114363102478534) (lf 3293443) (lf 117660227125306)) (node (lf 12684992683) (lf 972895731106496662) (lf 3359055) (lf 133056611369066))) (node (node (lf 2080514055) (lf 103366643826858) (lf 15503777959) (lf 126453501706256)) (node (lf 7969714099905612644488) (lf 7047094345) (lf 1666395641519816754) (lf 13825064995)) (node (lf 56628003266567) (lf 132505178595533) (lf 3391773) (lf 1876163)) (node (lf 97318524510375) (lf 6241869901) (lf 3391835) (lf 97318524510375))) (node (node (lf 114910844690577) (lf 139100905971869) (lf 1630362445917274154) (lf 1245285)) (node (lf 121508719763613) (lf 99740291233316286277107722) (lf 1103514964915290292) (lf 16912449571)) (node (lf 15637815465) (lf 102158438020455122562727954) (lf 3326251) (lf 131955220676686)) (node (lf 132503030849709) (lf 139103053766813) (lf 3211625) (lf 132503030849709)))) (node (node (node (lf 319495) (lf 133603213631667) (lf 1859683) (lf 3424633)) (node (lf 99516071190675) (lf 1679555) (lf 132507057873069) (lf 133051376877596)) (node (lf 2214846481) (lf 15906480331) (lf 139104597410012) (lf 14362787926)) (node (lf 129205167022219) (lf 16443482325) (lf 3178821) (lf 15705350250))) (node (node (lf 352267) (lf 33539064487979) (lf 2007269) (lf 10201726992)) (node (lf 100615582834823) (lf 98530627489893313900199942) (lf 132507057660081) (lf 131951999451166)) (node (lf 1466531) (lf 13893189830) (lf 3514795) (lf 126456320278586)) (node (lf 11879686285) (lf 51133398278171) (lf 3211601) (lf 138554706460786))) (node (node (lf 5301985297) (lf 4094124061) (lf 7047274569) (lf 138548129792016)) (node (lf 32437673631771) (lf 13490512009) (lf 16443662515) (lf 14630469667)) (node (lf 96218610196615) (lf 132505178595473) (lf 3490079) (lf 15705071722)) (node (lf 11812593830) (lf 68725718605901) (lf 3318163) (lf 11812593830))) (node (node (lf 936845490254913676) (lf 499761) (lf 129758144512170) (lf 16107372656)) (node (lf 990895282853224588) (lf 120410282221707) (lf 1990839) (lf 11677491246)) (node (lf 32438747504683) (lf 120410819158163) (lf 3211569) (lf 14362124374)) (node (lf 132503030833297) (lf 778331) (lf 3178861) (lf 132503030833297))))) (node (node (node (node (lf 1204359) (lf 1080961229026295952) (lf 6376087631) (lf 3375473)) (node (lf 5570224147) (lf 581699) (lf 62129722712141) (lf 95667980976156)) (node (lf 2214846491) (lf 8043708269824413548682) (lf 958569) (lf 11677769774)) (node (lf 58827831861259) (lf 8929188018558074372242) (lf 3391803) (lf 133055269191766))) (node (node (lf 11208417415) (lf 12685058227) (lf 133606435250403) (lf 3391869)) (node (lf 1237015) (lf 1745101) (lf 9298240007368016167084) (lf 12215107614)) (node (lf 88521357631641) (lf 15906480269) (lf 1139544861982818492) (lf 15704965226)) (node (lf 3288703019) (lf 1540282755446358038) (lf 3162439) (lf 16912449637))) (node (node (lf 13624254603) (lf 1414163272302936090) (lf 1612345848116068390) (lf 12214992912)) (node (lf 118209782145171) (lf 113812943986823) (lf 132506722107568) (lf 1490979)) (node (lf 1482921) (lf 5436465169) (lf 3244303) (lf 13826023502)) (node (lf 8707709976289488486540) (lf 12765570287405265141786) (lf 3277139) (lf 8707709976289488486540))) (node (node (lf 5301854215) (lf 8389107741) (lf 132506789159081) (lf 1491096)) (node (lf 32437673615371) (lf 50033081294923) (lf 8389566579) (lf 15436374118)) (node (lf 127005338427527) (lf 50033618231379) (lf 3260709) (lf 16913031292)) (node (lf 7583703087) (lf 6241755165) (lf 3514795) (lf 7583703087)))) (node (node (node (lf 1335435) (lf 1378133375235407890) (lf 6375989279) (lf 3359091)) (node (lf 12013707411) (lf 1630403) (lf 68727060930637) (lf 113260167282716)) (node (lf 10738720918) (lf 6241755211) (lf 68726792364093) (lf 131953073193006)) (node (lf 102816082665643) (lf 14564368595) (lf 3350935) (lf 126458467762266))) (node (node (lf 84122371432583) (lf 16443220149) (lf 827491) (lf 3359103)) (node (lf 1252047976952643590) (lf 1630279) (lf 1974385) (lf 113260301500446)) (node (lf 1335331) (lf 5436465223) (lf 3195139) (lf 12482797626)) (node (lf 7315267629) (lf 118211661586583) (lf 3195211) (lf 133056342933606))) (node (node (lf 95118293082253) (lf 103366643826858) (lf 15638257831) (lf 117657408552976)) (node (lf 7895918115861830975622) (lf 8486466154191170060422) (lf 64329148424243) (lf 1597475)) (node (lf 1876149) (lf 5436416017) (lf 3277079) (lf 14631329882)) (node (lf 3288719399) (lf 14698561738) (lf 3424599) (lf 3288719399))) (node (node (lf 1187857) (lf 103916399599773) (lf 1925227) (lf 13825671246)) (node (lf 85231410240267290920763402) (lf 58829979607051) (lf 139104664576181) (lf 16107462768)) (node (lf 11342766217) (lf 50033618214931) (lf 3211559) (lf 15369617486)) (node (lf 7583703057) (lf 121510733455517) (lf 3342691) (lf 7583703057)))) (node (node (node (lf 873787397950750854) (lf 102816485367955) (lf 1585318752055590944) (lf 3342709)) (node (lf 14161436819) (lf 630857) (lf 110016824881924623227781164) (lf 126454307012636)) (node (lf 1318945) (lf 7315628109) (lf 1711436585126035516) (lf 1491011)) (node (lf 102816082649227) (lf 14832836821) (lf 3473729) (lf 138553095848026))) (node (node (lf 1138699) (lf 12282290327) (lf 1876195) (lf 3473791)) (node (lf 87421443301511) (lf 56630687948871) (lf 1657386792527921200) (lf 15369224222)) (node (lf 811043) (lf 114363102478534) (lf 3326211) (lf 119859250413626)) (node (lf 11611234445) (lf 119311374647496) (lf 3457359) (lf 138554169589866))) (node (node (lf 5301739527) (lf 12550815914) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 972865490711134356) (lf 14027399367) (lf 1666395641519685682) (lf 13825761358)) (node (lf 1324083581831888902) (lf 114912858316945) (lf 3359007) (lf 15435874371)) (node (lf 96768768688294) (lf 8389369947) (lf 3490139) (lf 96768768688294))) (node (node (lf 792721505079361672) (lf 139100905906333) (lf 1630361895557480490) (lf 1876120)) (node (lf 846764701413179532) (lf 120410416455883) (lf 1135041811574325428) (lf 16912769148)) (node (lf 15637749897) (lf 120410953392339) (lf 3359023) (lf 133054732320846)) (node (lf 97318524493969) (lf 139103053717661) (lf 3309929) (lf 97318524493969)))) (node (node (node (lf 581639) (lf 133602945163411) (lf 63229100089443) (lf 3449251)) (node (lf 117108257235091) (lf 1745091) (lf 139104127639725) (lf 138548935098396)) (node (lf 2214846481) (lf 13758980237) (lf 139104597409980) (lf 14631223386)) (node (lf 6862972516324592599178) (lf 16443416725) (lf 3195205) (lf 16107044965))) (node (node (lf 614411) (lf 33539064422427) (lf 1892455) (lf 85771570872336)) (node (lf 118207768879239) (lf 98531217785703672605851654) (lf 132506789224625) (lf 133051511095326)) (node (lf 1859747) (lf 1712209) (lf 3547567) (lf 128655343566906)) (node (lf 15906250925) (lf 51133398212635) (lf 3244369) (lf 15906250925))) (node (node (lf 3154370571) (lf 8389107771) (lf 7584161865) (lf 10604445726)) (node (lf 50029859676187) (lf 14564335817) (lf 134706483585203) (lf 14631067738)) (node (lf 127005338443943) (lf 132505178579089) (lf 3522847) (lf 16107044931)) (node (lf 11745444006) (lf 68725718605853) (lf 3375457) (lf 11745444006))) (node (node (lf 936845490254913672) (lf 499745) (lf 129758144315562) (lf 16241590386)) (node (lf 990895282651824268) (lf 129207314800843) (lf 1892567) (lf 13087653934)) (node (lf 58827026571307) (lf 133605361377491) (lf 3162419) (lf 15369683030)) (node (lf 132503030800529) (lf 778327) (lf 3244397) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19123dfc4330929 0xcc23e0c1ef03ce 0x110a3e1c3450802 0x11123e2c287051a) (w 0xab23e3c131026e 0xcfc19c47c985be 0xcf416b83388f97 0x1f3e3e084ba8f9b)) (q (w 0x155a3e8c0590ca9 0x18c42c845578c62 0x1f56075810c8fa7 0x166a3ebc3570671) (w 0x187c30e459b8a7e 0xcea3edc5950fb3 0x187c2f147dd85c2 0x100c20c461d8c3a))) (q (q (w 0x116c28447df8242 0x155e2ab85de8fc3 0x15062a0862f0a51 0x177c3f1c6310c5d) (w 0x1f9e20c87e58a52 0x1fa63d683510ca9 0x1fae35e83510c81 0x5042d185dd0ad1)) (q (w 0x14ec2f947ed8536 0x1ae23f7c4490be7 0x1f8c30d47f18fa2 0x15da3f1c7e10a52) (w 0xbfc1e445778fa6 0xa4414a847a8fe7 0x1fde157833c8feb 0x12ec31786310c0d)))) (q (q (q (w 0xd6c15647f98a52 0x14fc2af47fb86ae 0x159430c85fe8ffb 0x77a24ac141092a) (w 0xcfc19d47ff8332 0x1e4c1ec869a9003 0x201631c85289007 0x157c294853f0c75)) (q (w 0x201e12e869a8abf 0xe94404c2af0675 0x1a940cc86a89017 0x203e05b8112901b) (w 0x20461fe83ff0ef5 0x10623e7c45b0f9d 0x177c20c4813822e 0x4f41108016902b))) (q (q (w 0x15fe310857e8443 0x8460a082110ac2 0x76a40bc0cd0229 0x1264260481983ea) (w 0x207624c847a9037 0x207e31386290bc1 0x44a410c27304a1 0x2ec38e48238176)) (q (w 0x209e08780b9104b 0x20a63a586db002d 0x1664415c5e70bc9 0x16de30585b6905b) (w 0x174a2dcc5e70b71 0x20be2ef85d38c62 0x161a2c4c53d0b11 0x16242eb45878c52))))) (q (q (q (q (w 0x1d3c36f80168b13 0x1bdc3b380168dbf 0x1cc436680169063 0x18d631a85288d9b) (w 0xfc4398c2f70799 0x20b641682829067 0x14722bcc53b0af1 0x173a41ac43b087a)) (q (w 0x156e2ad85cf8c3e 0x5a2e5c6310b95 0x15ea41bc7190d92 0xfc4156457b8a7e) (w 0x20ee2e585de9073 0x157241ec6290c4d 0x1b6c0a8453d8a7a 0x167414d455d8efe))) (q (q (w 0x10ec21e851e907f 0x1ea437b81509083 0x50429c856a8def 0x15ae04a83ca8a73) (w 0x772421c19903b1 0x18c42da484582ca 0x18a42ea45b58bbe 0xcea424c5cd108f)) (q (w 0xa3c167484b8586 0x213e0b281de909b 0x21463d7836d0f1d 0x14a414187d30c5d) (w 0x1cf412e86968c5f 0x1a7412e87428fa7 0x215622d844690a7 0x1b1636286ff002d)))) (q (q (q (w 0x1b5e3a386d7002d 0x215e1ff84030d61 0x1afc42cc41f0d75 0x21760cb81da90b7) (w 0x11aa0b4c13902d1 0x217e26284c305c2 0xeda31cc5e70c71 0x131a152c2a50556)) (q (w 0x182216fc2df05c6 0xb3419d42e38a76 0x182619984c08a77 0x184a430c1e103b9) (w 0x11403b46138c3e 0x1644318860e90c7 0x18c6165833a8c1f 0xb2432c127021d))) (q (q (w 0xa4c1e748678596 0x31400b48698522 0xf3c08a83010196 0x12ae21d84aa90d7) (w 0x21ae08a83b110d5 0x1fda436c18f03b5 0x45c08847f785ca 0x95c0da81a090df)) (q (w 0x1884295487184a2 0x504001856110e7 0x5fe0bf818510eb 0x1e22308c6290c21) (w 0x139c360487789ce 0x1c7427e878690f3 0x140c27d872a90f7 0xa43dc87b10fb)))))) (q (q (q (q (q (w 0x2132295c52d0a56 0xce4280852d85ae 0x3418080d1067a 0x30c00b487f800a) (w 0xcfc20d48818192 0x21fe43f81148837 0x452441c0290675 0x139c26b456b8ad6)) (q (w 0xcf42968338910b 0x221e0d981a28a5b 0x2202304c60908ad 0x77243fc0b910fe) (w 0x1c72440c1df110e 0x1b6c3b4811510fe 0x204442b886907fe 0x4ec0ef46db8802))) (q (q (w 0x215e44088118272 0x1b6c28186c910d5 0x100438d46c990d2 0x1b2636d86c90a06) (w 0x1b2428183fd0e3d 0x140c35346c98db6 0x121435e486b8806 0x1b24435487f88e2)) (q (w 0xd6415646c98db6 0x14fe29f858a8db7 0x4522c5c4e70a29 0x10dc215486b8186) (w 0x97c2894881827e 0x222617f833c910f 0x1472445c49908f9 0x126428e488d89ca)))) (q (q (q (w 0x224605c8114911f 0x10aa449c51b08f5 0x20e2215c4fd0a02 0xf261e4883987da) (w 0x223244ac3f50795 0x225e269888d8906 0x14722fdc60b0bf5 0x76a305c523045e)) (q (w 0x76a44cc1b9037e 0x76a44dc1b50376 0x9c0b5489d82da 0x227e0ed81df02da) (w 0xf3a2fcc6290bf1 0xe1a1d8c1150762 0xd6419d48a18726 0x229629f82429147))) (q (q (w 0x11c2231c4630981 0x120c26048a78906 0x22ae1ce85229153 0x1de22e2c6210b89) (w 0x4ec43848ad89ce 0xb6c0bc487184ae 0x79432c48af85ba 0x7240f388b18e1e)) (q (w 0x1f063e088b09167 0x12e2458c17b04ad 0x187c2f848b5890a 0x187e16183348be3) (w 0x1304262817508d5 0x81c0a28204916f 0x81e44b8470840b 0x11d245cc19b03bd))))) (q (q (q (q (w 0xa3c19e48bb8bf6 0x19b43318016917b 0x19b614888bc8cc7 0xa6c00188730b39) (w 0x146411784f68b3b 0x50e0a1801689ef 0x148a28cc21d04ad 0xe6428e487384b2)) (q (w 0xb3e45782ce917b 0x1052214c4370851 0xd4420c482d905a 0x18362f3860c915f) (w 0x22fe1f882fb0799 0x191a460c2ff0669 0x148438948c380b2 0x4342ab8414918b))) (q (q (w 0xf3c18d83ca8aaf 0x15663148558918f 0x18ca464c7e50829 0x14a41e088cb908e) (w 0x233e1fe83d7119b 0x234611584df09e9 0x234e22c84e50a11 0x175246ac48508e1)) (q (w 0x3ac1e287d50ab2 0xdbc1b3859c8ab3 0x175622c84c686df 0x37c1e248d783c2) (w 0x9fc20a48d985d6 0x237606e810c91b7 0xce244ec89d03bd 0x236c28a48df85ca)))) (q (q (q (w 0x20bc20a48db89ce 0x163c2d948e18786 0x238e00182f30a6e 0x1792472c12b0225) (w 0x4a408845e58c1a 0x10642da83308c1b 0x4362af810c8b6b 0x12d2473c25904a5)) (q (w 0xd0c20c48e9868a 0x23b61e888c891d7 0x1742477c16d02d1 0x1f5231cc5290c72) (w 0x18cc294455f8abe 0x23ce1f488c891e3 0xf6438982730d0d 0xf5c46288f587ae))) (q (q (w 0x199405380d6918b 0x189c31488f091ef 0x232247dc51111f3 0xf4446248fd87ae) (w 0x189c3148632918b 0x16962d2829a8c4f 0x1992319c0d70cc9 0x179c2e848ff8182)) (q (w 0x240627e86f88ba3 0x924481c53f0c75 0x43c35249058a52 0x24263f28412920f) (w 0x189e29486270a25 0x110a485c12b0221 0x173c1d3490d88b6 0x208c33245e38bc6))))))) (q (q (q (q (q (q (w 0x208e08b81210d4a 0xce22d0c5a10535 0x3ac124490f8606 0x244607583c48493) (w 0x20ee1d4883b0825 0x14222d1c5a30535 0x18dc294461d8c3a 0x175e2f385d68c6f)) (q (w 0x1c3a2f3c9030a51 0x44a481c70b0fc6 0x179c12249138172 0x23fe47f86f8848b) (w 0xf5c48ac51d0e25 0x1f9420b491787a2 0x14a446583c29233 0x246e22c84c29197))) (q (q (w 0x1f0a48ec2b70661 0x6d40cf491f856e 0x18e41d249218496 0x220614a88809247) (w 0x892214c13f0851 0x10f427a4225827a 0x10b609f842c89eb 0x67a111c13d0445)) (q (w 0x4ec0d1419f8276 0x68609d81a08347 0xe12183c291060d 0xa4c1c343858526) (w 0x5ae09c816a870f 0xc2a279c43d09e5 0x10ec254430b8522 0xc2614883088953)))) (q (q (q (w 0x11b2234c43908d1 0x10ec256446d8872 0x129621d84a4895b 0x11aa253c43b094d) (w 0xa4c450446b8872 0x10ae09f842a9143 0x13da468c43d11a1 0x4f449044f7873a)) (q (w 0x62e099818a9243 0x13aa230c43108c1 0xa1c16044eb886a 0xbd614482f48583) (w 0xbc2179c28905e5 0x4cc0c642f18512 0x83e09a820e831b 0x125a0abc13102ad))) (q (q (w 0x10cc24944978866 0xdd614583748927 0x6221b9c28b06e5 0x4c40ac41898266) (w 0xafe14382be82b3 0x108a15ec2870579 0x4dc2104423826e 0x109609b84248843)) (q (w 0x227a3eac4090fa9 0x4d410848119022 0xb3e14782ce8423 0x5fa144c28911c5) (w 0x10042da417f8266 0x227e1fe88fc8b6b 0x20ea1b7c28b06dd 0xff4470483b87fe))))) (q (q (q (q (w 0x14d629a800291c3 0xa29bc5370005 0x14c4001452f8a5e 0xe29980028a63) (w 0x502299c5610281 0x15940a045618ac6 0x15962b381408ac7 0xa6a0a0c5690281)) (q (w 0x18ec294429b8b3e 0x155631485548a53 0x150a2b3c6210b4d 0x18842a545438c42) (w 0x15a6310856c8a97 0x16ba2b6c6210ae1 0x188c29745718c46 0x158631185608a5f))) (q (q (w 0x17aa14dc6230535 0x1864298459f8c32 0x158e30c85628a63 0x17022d0c6190b41) (w 0x181400145a78c0a 0x159630285648007 0x15422a4c5dd0a91 0x17742d545518bba)) (q (w 0x16be2ee85c88b57 0x168a29ac5dd0a69 0x163c2ba45a38bba 0x16162c785848aeb) (w 0x5a29bc58f0a6d 0x4fc00b41398272 0x4be0978016827f 0x5a09dc13b002d)))) (q (q (q (w 0x1b4400b413d827a 0x170637180168b1f 0x5a2e4c6a3002d 0x1bcc00b45dd8dce) (w 0x181637780168bd7 0x5a30cc685002d 0x190c00b46218dd6 0x260048150802f)) (q (w 0x542007c00f02a1 0x1b4c0a840138026 0x108e146842282a3 0x1092210c28d0841) (w 0x10bc2114425851a 0x108621784208847 0x10a2212c42f0849 0x10dc2164429852a))) (q (q (w 0x10ae14a842a885b 0x13da311c39311a1 0xa5409f44f7887a 0x4be367812e827f) (w 0x1702142c2850b1d 0x1d540a8458f8ea6 0x170635685c882a3 0x17aa2e4c7590bb9)) (q (w 0x1d8430245dd8eca 0x181634686188bd7 0x5a30cc75d0c41 0x10242ac40178c96) (w 0xf1c08583aa8ab3 0x23c431a88470b9e 0x18a6175891c8c43 0x6fc0a2846b098d)))))) (q (q (q (q (q (w 0x190e45b863b8956 0x192e00780090279 0x2332342c84711e1 0x11743f6468d85d6) (w 0x1b3e00688708d47 0x22da368c2f70671 0x6fc25546d38942 0x12a2371c4c1098e)) (q (w 0x14e2373c5210386 0x164414146eb84ca 0x4c00486c48ddf 0xd941e546f3801e) (w 0x1d5647c85148ea7 0x2336002884d0675 0x12b2468c3930a41 0x11ec24088e38372))) (q (q (w 0x18ce47f863291fb 0x180247fc5010df1 0x1c2a300c4930b46 0x17d4230491d89fe) (w 0x32408949258ac2 0x173c40483a8924f 0x124424787ec9253 0x1b9e373851c8923)) (q (w 0x18ba495c2ff11f9 0x139c48a492d84be 0x8bc291491589ca 0x148c11784f4925f) (w 0xc6c23d49318a3a 0x11c40d684968637 0x1bca49ac4771267 0x48c41646f38e12)))) (q (q (q (w 0xf4447a8522926f 0x24e6480871091eb 0xf1c02080830a6d 0x1694020c2eb08ea) (w 0xf0415882b907aa 0x211c2fc83a5074e 0xbac31a88f10b9e 0x1264156870d0712)) (q (w 0x1c2437f84830942 0x24ee36186fd0e0e 0x18d42e788f7074d 0xf4448b8931073e) (w 0x1c041b6893b0996 0xb0600f82c091ef 0x69c12347c38f86 0x14840a086fb04b2))) (q (q (w 0x1b0c38384e5118a 0xeec26946fb87a2 0xbac1df84210df6 0x168c2d485ed0f86) (w 0x12e422d845f0536 0xf5437e8707096a 0x14a429f834507a6 0x20142dc86350c26)) (q (w 0x18ca1ddc5410c0e 0x18ce48b8931073e 0xe8c26583bb0906 0x132c31943bb87a2) (w 0xd14484463387a2 0x118623085088df7 0x18d43ec841f099a 0x16842fa85ff126a))))) (q (q (q (q (w 0xbac346836b0536 0x1c2a3e1c8f10bf2 0xe9415b88c591fe 0xeec381836d1213) (w 0x11c21ddc6350b9e 0x126438682eb083e 0x18cc38589358906 0x1c3c47b870309fe)) (q (w 0x1c0447885f90776 0x126447f88b68777 0xd0c1a087c30e1a 0x20144158413067e) (w 0x1c4c37e87070e12 0xeec319c6fb0e1e 0x1c4c38287011272 0xfdc1fc82ac8777))) (q (q (w 0x148a47bc52307f3 0x13ec388493d8376 0x250637d870e927f 0x23124a1c5390c05) (w 0xb8c1a284b508b6 0x2516380870f0c6e 0x120c48b83991261 0x24e41e884cb128a)) (q (w 0xe6638987011282 0x139434382750a3d 0x116437985090246 0x131426081ff03fa) (w 0x104c19f83470c8a 0x18d4464882b0fb2 0x22f248bc713100a 0x7f437948bd872e)))) (q (q (q (w 0x18cc49c46f383fe 0x2472319c7050e02 0xdb449d491d926a 0x23c42fc891d0e06) (w 0x24d445e8930926b 0x18cc1e889390996 0x1c1438083bb0732 0xd043e143998e26)) (q (w 0x14421ddc4130686 0xf5c37d4633890a 0x22f60f687ec8f87 0xd1425a84b908be) (w 0xf4c1ea863705c6 0xee41948398926b 0x120c49a493b8f86 0x24ec15184cb1262))) (q (q (w 0xd14402882b1026 0x1f0c38986fb07a2 0x1bee38386fd0d86 0x22da3e1c5ff0925) (w 0x126448b481389fe 0x116445449178e26 0x245c27385090a22 0x23c441e86350fb2)) (q (w 0x20144158413067e 0x144424681409153 0xeec1b584e70b46 0xd04454870d0d1a) (w 0x20ac41e84130686 0x1bf4383880511e2 0xeee37d870f0d86 0x24c2288c91d0e25)))))))) (q (q (q (q (q (q (q (w 0x245e1cc88a98546 0x245a48ec713022e 0x10641a38645025a 0x19943898329123a) (w 0x20ac26583b90a22 0x1043864511900a 0x1b0c37e84830932 0x191409686648083)) (q (w 0xe6408b8419068e 0xac42d280411152 0xdb41d383a50572 0x20ac2fc85110e06) (w 0x201447885d10bae 0xee419486fd0e0e 0xf4c1ea83d10996 0xf5c38983d90d0e))) (q (q (w 0x10637d870f0776 0xe6616d82d70981 0xeee26282e10985 0x24e2160c2c10661) (w 0x6c1d440418082 0x13ac28445118572 0x1c4427c870a89d7 0xf441e587048ccb)) (q (w 0x18d42e783a506ca 0xc3c19846fb856e 0x1bcc1b149178626 0xa8c15384c10986) (w 0x8bc28484591262 0x8be291851d09ca 0xd8e38180410df5 0xe941d4808706e9)))) (q (q (q (w 0xd8e1b188c48de7 0xc2237dc109120d 0x45c37d48c5863a 0x12e237dc3a9014e) (w 0x241e18b82818502 0x176e2d085db07d5 0xdca483c123120e 0xdce26a84d3011a)) (q (w 0x247624d82fb08f5 0xa0a49ac4ff06c5 0x5041328513035e 0x104636187070822) (w 0x107c198803f05e9 0x171420883730882 0x16842d1883f0b62 0x1c1c273850908ba))) (q (q (w 0x184c294859b0dfa 0x23c441e86350fb2 0xf841f288050b72 0x1c441d189350e16) (w 0xdce020836309f6 0x176c091832d0831 0x134c23884e905d2 0xb4427f870b083e)) (q (w 0xf2c1b28377055a 0x120c24c84a10e1a 0x1c1c38486ff045e 0xd8c1e883290dfa) (w 0x17e431a87d90c26 0x1c4c402882b11e2 0x132c020870506e6 0x142422f8906845f))))) (q (q (q (q (w 0x18d43ec86fd0e0e 0x20ac20c863705c6 0x16ac16042e9900a 0xc3c0f6814108b6) (w 0x12e422f81230bb6 0xba448a8483096a 0xf4436186fd0e0e 0x106431b82e30b72)) (q (w 0xb06402882b068a 0xe2449884830501 0x1c3c1a284190582 0xe8c1e884cb045e) (w 0xb8c402882b06c6 0x1041b987130c6e 0x11c2117c363127e 0x2422140c317061e))) (q (q (w 0x18d42e783cb06ca 0xb0638180410e0a 0x1c4c1fa81230d0d 0x232441e882b11b6) (w 0x1c1416088f1100a 0x1bea020c22f0082 0x173c4648665056e 0x8bc38180410c6a)) (q (w 0x8bc41188c88083 0x207c20a40418082 0x18ca160c515045f 0x8ac27a42e989ce) (w 0x95c13881a0861f 0x148426f825086c7 0x10462f1841486e7 0x1302220c25d126d)))) (q (q (q (w 0x89c11144df867e 0x171612b85ab84a6 0x2622f1c19d04a5 0x120c26446338136) (w 0x199615b83a48993 0x1322367c0970d9d 0xc241e644c988b2 0xf2c1c3800d0df7)) (q (w 0x21ce43982829047 0xfce1f983ef0559 0x11ec240832511c5 0x238e10684d691b7) (w 0xf341b282e5040d 0x2a41d542078796 0xc843e4490786e2 0x97c14147c9872e))) (q (q (w 0x245617283cc9213 0x15b6299856d0311 0x24d631a861309a5 0x11642234937883e) (w 0x127c13b85229273 0x24ee01980da893f 0xf441ec849f0d0d 0x19961b68664893f)) (q (w 0xc84156493f8c72 0x1de02780769283 0xf324a2c4a30a3d 0xbfc19c48db91b6) (w 0x16b414b82be928f 0x10c04185370512 0xe941e083c30042 0x6e40cf4043874e)))))) (q (q (q (q (q (w 0x7c42b0857c8107 0xe741c987f283e3 0x15f617f88da852f 0xafa322c1250c89) (w 0x1fce1d383a50042 0x1492021c36d0085 0x18c436249498c46 0xbfc1e646c5921e)) (q (w 0x120c46f84709297 0x12dc0d3847291bf 0x13a42d181410912 0x240c22d834d0692) (w 0x1b0c37e87070e1e 0x17e42a08607083e 0x16a2361c70b11e2 0xa8c1fd45a98536))) (q (q (w 0x1c1e0f685388dfb 0xcea387c2ff0f95 0x444352494d889a 0x1f9420a81170242) (w 0x248e1578922929f 0x13023ebc2f90fad 0xd5436d4951863a 0x187e1ac861e8db7)) (q (w 0x254e15082a7076d 0x18ea4aac3591095 0x2544371463b863a 0x18ee31d88b692a3) (w 0x255e19d82db0dc5 0xf2a4acc35d0675 0x174c021495b86f6 0x10e20a85df0b96)))) (q (q (q (w 0x13624aec581041d 0x168c30a495f8416 0x258e157880092c3 0x1c144b2c3d11295) (w 0x104380894f07ae 0x1c044b2894e92cf 0xdf41e549658082 0x14343a984d292d3)) (q (w 0xcfc19c82e508e2 0x177c2fc86110832 0x1c2c20f854111e2 0xf5c38283d111fe) (w 0x1c340208701129e 0x13ec388871312ce 0x23fe400841889f7 0x202a4b3c3830795))) (q (q (w 0x174420c833f0ea6 0x1c0c2a088050bbe 0x1c14020870109f6 0x253c1e8871307ae) (w 0x15042ef88fe89f7 0x1c0416480410e02 0xe82389c7030082 0x28448184e5075a)) (q (w 0xbe416182ad06f2 0x1bfc36283390676 0xf6434383d10e12 0xcfc0208701129e) (w 0x1c342a085df0832 0x15042ef84190d86 0xc0c0cf40a18e06 0x127c47a847b08fa))))) (q (q (q (q (w 0x237c26042f98932 0xcec157844308b2 0x17e42f88419067e 0x150447886350bbe) (w 0x28417c870d083e 0x1c44389870b1102 0x1c044a784fb0e0a 0x116c22240a18082)) (q (w 0xde630e841885f3 0x174420c89630749 0x1c042a088050bbe 0x1c44050836d0082) (w 0x128449840a18e0a 0xcfc3f343a1854e 0x127e1e88752875b 0x1c0230ec0a1129e))) (q (q (w 0x1c0c49180410676 0x1061d6861d09fe 0x23c42fc8611040d 0x2821d6c70d083e) (w 0x253c1e883ad12ca 0x10438580a109f6 0xab2020c9010e22 0xa9c25440a18da6)) (q (w 0x13ee2f284ba875b 0xe9a2f2c351115e 0xdb41d2461d86da 0x48430686a48d87) (w 0x191402081230d0e 0x88412840418082 0x1a1e061810e8c8b 0x18ba2c4c589048d)))) (q (q (q (w 0x16142d246a584b2 0x13bc29046c5841e 0x1bfe29f82468da7 0x1062380c097070d) (w 0x32c08a44fb89f6 0x1cb413986888197 0x94a384c3d707b2 0x66412b470b832e)) (q (w 0x1c4e0bd81da8e1b 0x117c248480b848e 0x12460ce825688bf 0xce246fc0690e35) (w 0x39c29b48f586ba 0x78c29948ff81c6 0x39407485349203 0x248e18a84969207))) (q (q (w 0x502220c3d90881 0x89c12b494f83c6 0x1bba4b2c25312c7 0x20da377c54104ba) (w 0x25ae3918013001e 0x25aa470c3d911c1 0x113c0ec496b8012 0x25be02d871a92db)) (q (w 0x94a4b8c1fb03b5 0x12fc0ee49738332 0x25de058811492eb 0x77a4bac44f12e9) (w 0x14824bcc89d02d6 0xfc144497b844e 0x25fe185833892fb 0xc2a4c0c1fb03b9))))))) (q (q (q (q (q (q (w 0x260e19d833d0632 0x20be20a882f0781 0x21261e388490749 0x120423e831d060d) (w 0x25864b084ea930b 0xfd413983730795 0x25ae391896a86e7 0x484344860d0d4d)) (q (w 0x11540b549878246 0xa41d980d09313 0x5ae0b8816a9317 0xab24c6c05d0e35) (w 0x96414142c5858a 0x264641c83ca931f 0x88a4c9c48308e5 0x158c2d849958456))) (q (q (w 0x5140fa885e8b63 0x77c1188256932f 0x266e049813c9333 0xf3c1e683911281) (w 0x267624685129283 0x215a4cfc1970b89 0x4e40ef49a182c6 0x20c23d49a38276)) (q (w 0xb7406a40838902 0x9741fa8690934b 0xce416b8940934f 0x55443a49a9867a) (w 0xa1c2d482bc9357 0x16a630884d6857b 0x147a4d6c57b03a5 0x15dc0e949af8456)))) (q (q (q (w 0x26c617284768aef 0x20a24d9c3f50799 0x9424dac0c90186 0xe441e6436386c6) (w 0x3424dbc3cf070e 0x228a4dcc005001a 0xd644ab48a3858e 0xfb4468899092af)) (q (w 0x74a468c8690546 0xd6442649bb82a6 0x26fe16d884c937b 0x135222ac45503bd) (w 0xc7424049c1883e 0x1a432049c388fa 0x16432649c580ba 0x1a3a4e2c9c50d5e))) (q (q (w 0x271e39986af01ba 0x1d0435e80dd0d35 0x272e24e847c9393 0x97c452c8a50a51) (w 0x62429a8572939b 0x3c00485dc8313 0x4ec0ec49cf8f4a 0x4e40a8800f0012)) (q (w 0x1b3209cc00f0012 0x274639d800f0012 0x274209cc1510271 0x4c09c49d18026) (w 0x2400785c08273 0x274e35b80130d6e 0x148c28f839d09e9 0x131c19184aa93ab))))) (q (q (q (q (w 0x226c12949d78986 0x276e04b83ce93b3 0x13d24eec27104a5 0x128c4cb48ab9156) (w 0x27660c789d8932f 0x1dd2279c8ab09e5 0x1a7a455c34706a2 0x130a4efc3d707b2)) (q (w 0xbac19849e18932 0x195c0f9864a93c7 0x231c18449e58f3a 0x17432348c7879e) (w 0x26364c6864693cf 0x277c34983e90f2d 0x27a6456877693bf 0x196a4f5c4e70f69))) (q (q (w 0x1c6a4f6c65d09ce 0x107c39249ef856e 0x27ce19284a893e3 0x26120aec15d03b9) (w 0x66424049858332 0x27de19c876e93eb 0x27ce28f89f30a41 0x7724fcc16703b9)) (q (w 0x7d44e949fb804e 0x20e41fd49fd83f2 0xc861ce83f90642 0x105a1cec1911395) (w 0x116c25b43fb868a 0x274a500c1e713ff 0x94a501c1fd03fe 0x2141074a0584e6)))) (q (q (q (w 0x1264497888e940f 0x147c1908522925f 0x282624c851e8643 0x1482505c2eb0789) (w 0x60c2394a0d84ea 0x28461eb86b2941f 0x1fbe20f87ef0c6d 0x20a2170c2e108d9)) (q (w 0x66c0ed446d8a06 0x5d40b881dc9427 0x255e1508956942b 0x285e150830b0f99) (w 0x94412981971335 0x15d62ba85b29433 0x286e09081250c81 0x191a50ec04700a1))) (q (q (w 0x13c4156496f92de 0x2c405b8836943f 0x10b614a842c9443 0x26d2215c4370855) (w 0xac4c449b5819a 0x288605c8a209313 0x192a488c4091221 0x101430e464b8026)) (q (w 0x288e05b88e48c3b 0x23624cbc14d132d 0x101c31448d9880e 0x199620386648c53) (w 0x2012206c40d120d 0x101c49f49078806 0x25064348940927f 0x23420c4c1330311)))))) (q (q (q (q (q (w 0x102c28848d18556 0x144620288488817 0x256a22fc43108bd 0x4c44d543ed87da) (w 0x1a8e21886a29093 0x18824adc75d13c9 0xff4021440f881e 0x11f402483068087)) (q (w 0x544325430788f6 0x101620286c28c43 0x11021fdc40107f5 0x344cf444187fa) (w 0x1a36203868c8c97 0x1b2361c1b90951 0xc3a4cfc5310a8e 0x1cec4e8430f89ba))) (q (q (w 0x27460d887ec9357 0x11124f2c71308e5 0xbfc4d44a25883e 0xac228816a944f) (w 0x1146011815682d7 0x28a63bc83470cb9 0x28ae31f83470d1d 0x4e2516c2a10955)) (q (w 0xcf2517c1dd02b6 0x130a4dec339137a 0x1ec2518c4390876 0x217a519c779056e) (w 0x28d60ee816502b6 0x2132516ca2d08d5 0x28e64c18a37942e 0xce415782e50a21)))) (q (q (q (w 0x133422145118676 0x28ee28186b0899b 0x28f623d8049033d 0xad41b74a3f88fa) (w 0x290e17283369483 0x291606180c91345 0x12b23e6c2ff0f99 0x1eba256c47d1386)) (q (w 0x116c3d54a4788b6 0x3c00989a29493 0x14181852c9347 0x21de43b87868607) (w 0x362525c2eb08ed 0x27e04f8099071e 0x14240cc18f1031 0x128c2914327864e))) (q (q (w 0x293e1b684d2949b 0x251625184f31289 0x29463d284e70f51 0x4c41884e7139d) (w 0x29465288009001e 0x240078013027d 0x84c310413f886e 0x1eec27387b894a7)) (q (w 0x295e0d4856c94ab 0x1afa2b2c5650b19 0x276c128458d90f2 0x14bc2a680ac93b7) (w 0x163627e858c94b3 0x296e13582130499 0x13d252ec16303b9 0xeb64f989d5075a))))) (q (q (q (q (w 0x275252fc21b049d 0x11f2530c3ad037e 0x772256c4ad037e 0x28b44eb4a6382b6) (w 0x29960248338945b 0x162a533c2130759 0x216c17c48f991f2 0x105440f858a85f3)) (q (w 0x18e631c861c903f 0xadc3574a698d66 0x117e22f850894d7 0x94a536c26d04a1) (w 0x2409d4a6f831e 0x2436b4a718026 0x29ce3b78013001e 0x1e3a349c0dd0d25))) (q (q (w 0xd7c1564a75883e 0x1a4e075869294ef 0x17632d805d0eed 0x29e638a81830e4d) (w 0x1b7a53dc6c91191 0x1a0a53ec60507b2 0x5a53fc0e101d6 0x242e44a81801e)) (q (w 0x2a0e3cd800f0026 0x1aea4e7c013139d 0xb9423a4a8580b2 0x2a1432b4a878906) (w 0x26b64d68528950b 0x2a2632d80590d7d 0x2272545c35d098d 0x58c3ff4a8d8332)))) (q (q (q (w 0x2a460f38282951f 0x76a549c0b70229 0x10d40a044ad895a 0x2d405f813a952b) (w 0x1e40b98202817f 0x16241e24a9780fa 0x7140df807c8b13 0x193c02c86b09533)) (q (w 0x2a760d785129537 0x274254fc3e10b45 0x2a8625d84b70692 0x11d20c6c03d0319) (w 0xf943514aa382f6 0x6360c681d2954b 0x2a9e1f283e10b49 0x2a7a554c3050901))) (q (q (w 0xb542844a9f87ca 0x74c00e81589557 0x2ab610b825082b3 0x2a8655084e90a11) (w 0xa0c557c25b0a71 0x13407b4ab183ce 0x14cc2b4815881ef 0x5641c687e09567)) (q (w 0x14cc2bd85691192 0x2ac412d85290b4a 0x1da20acc2830306 0x15a619f8345128e) (w 0x11124d8c17b1361 0x114622d890d08a2 0x26ea558c5fb08e5 0x2a9c46449bb82f6))))))))) (q (q (q (q (q (q (q (q (w 0x15042ef88eb0a72 0x2ade096807e956b 0x26c612b89b10799 0x14aa55cc3010671) (w 0x15a43f34abb81ce 0x158c3e145698ef6 0x1bfe37f85288ac7 0x1f0e0fc81f50ab9)) (q (w 0x150255ec0350559 0x2b062c88abf8d92 0x912561c02b1305 0x57c0ee4ac58d92) (w 0x179e2f3880a958f 0x1f9a405c53f1015 0x9dc2ae4ac98d92 0x11944f04acb84ea))) (q (q (w 0x22f61a488bc959b 0x17a2567c6c90ddd 0xeec41c480b9016 0x2b4e1e88a7a95a3) (w 0x1b4e56586d30ab9 0x784565c6c90c5d 0x2b5e36488f095ab 0x1b4e0f981f70da5)) (q (w 0x44256cc6c90a51 0x79c4964adb824e 0x24e6157893895bb 0x131416f83250559) (w 0x2aee0718aba864b 0x1ac2452c1831149 0x17c29a4adf8242 0x13b42904ae180ca)))) (q (q (q (w 0x2b9624c84c495c7 0x1c72192c3970649 0x45c4894ae789fa 0x2bae54f894e95d3) (w 0xfa43488127104d 0x2a9c55587e6904f 0x189428981af0a72 0x23e42a0892d0c36)) (q (w 0x1df43a4812104be 0x1e1c39a86c90db2 0x1ac441388f895db 0x2b9c3c3887715da) (w 0x1e2412f86c90ce2 0x22410848278e6a 0xcc2121c2470486 0x169417a82b30686))) (q (q (w 0x26bc11c42f58b66 0x15642c480a704b2 0x7542ae892f07a2 0x5ec24c871d03f2) (w 0x1572198c73501d6 0x154057455994c6 0x8fc26c810d010e 0x136202ac473047a)) (q (w 0x120c4f2423f883e 0x23c42fc814710be 0x269c3bd4877883e 0x1f0c198862f125e) (w 0x217a198c73503c2 0xb9419889e1142a 0x1dfc24c888b08f6 0x248c2394331932e))))) (q (q (q (q (w 0xf4426a8919047a 0x142c28f852309ca 0x120c02a47c384b2 0x50430185510f86) (w 0x18bc327825b0a72 0x1b643be81e103f6 0x23c430885f90f0a 0x21dc2ac40558e6a)) (q (w 0xcc43c1841f00aa 0x10ac43d8781132e 0x1b243bf86b10a02 0x45202ac7850e3a) (w 0x222c38e819b136a 0x1f9a198c71d0856 0x1fbc4de87690656 0x11c40a9816305ca))) (q (q (w 0x107c38e848303ba 0x1e043c188f10bf2 0x51c13c83208657 0xcac42f84c50776) (w 0x2b6c34886ef03c2 0x21ec4cb83310ce2 0x1d2c3bf80550a02 0x209c364871d0e6a)) (q (w 0xd2424a40558f0a 0x181c40a825b13fe 0x1df4195c5410c5e 0xcc623787350db2) (w 0x9f42f380eb0ad1 0x4ac338455183c2 0x7bc358864f0222 0x14043c083310aa2)))) (q (q (q (w 0x1c0c28586c90e6a 0x23b436943318e3a 0xd44550864f0f0e 0x18bc40a8691069a) (w 0x1df43a481e10dde 0x150430d86070db2 0x147c27287e28aa3 0x18bc4ff82590906)) (q (w 0x90a2acc5410c0e 0x15bc228841f0e26 0x1df40f6827d0ac2 0x14a429f87030db2) (w 0x1cd436486350be2 0x1e0422d85510ab2 0x140439a87030d92 0x209c38e83310f06))) (q (q (w 0x1e0202ac70300aa 0x90e36c877d0656 0x2b9c4408a3d1115 0x209c24c81c90296) (w 0x6d44a2432b80aa 0x222c23d8049033e 0x7241958ae71102 0x67e413849900aa)) (q (w 0x67a195c36108c5 0x1cd20cfc71d0a02 0x11bc28586c90486 0x67c3c281e7104e) (w 0x140438e419f80aa 0x21920cfc19f0487 0x250c24b43318172 0x1146317825b06c3)))))) (q (q (q (q (q (w 0x1da41c482b30b41 0xd7c15685ff0886 0x193c24b845906ba 0x78c26184c50776) (w 0xc4422881e103ca 0x107c50784770906 0x1d242578ae70f0e 0x1d2c36c877f0efa)) (q (w 0x17e43c081830a16 0x1b2431a85f111e2 0xd340ac44518e6a 0x1e140f388150692) (w 0x15042c8861b08a2 0x1b2436c877d0e92 0x67c12187830e6a 0x1fe202ac055104e))) (q (q (w 0xcac47b415988b6 0x23c42fc8476833f 0x244c3384243883e 0x15408b81210d62) (w 0xdb444240558e3a 0x118e44f871e88a3 0x21b22a8c4651515 0x1a94128455983e6)) (q (w 0x95c0da827a8ad3 0x14d44a7427b84a2 0x1a9619f807a8bcf 0xeae143828b0755) (w 0x1452134c56504d1 0x7cc0ed456587ae 0x1b6602c86588da7 0x1062381ca2b0831)))) (q (q (q (w 0x105438183e91452 0x19341a286588e07 0x37c2ab464d9156 0x1cd603487768aaf) (w 0x1daa3e1c1e10c5d 0x10641eb87f9868e 0xf5c3aa4827882a 0x219646f86a68eab)) (q (w 0x1cb2436c0690ee9 0x1a4337487788c6 0x1ddc03486be9157 0x1de403486c091bf) (w 0x248e0fb8a6291ef 0x29c24a1c1e70c5d 0x196a4d3c151001e 0x128429149af80b2))) (q (q (w 0x23224dac3f9055a 0x7fc31049bd87b2 0x98c29c49e583fa 0x155e1ec8556947b) (w 0x4342e883bd074d 0x273a1dec8051192 0xd143f349cf8f4a 0x2a861388a4c94e3)) (q (w 0x2b9e14181e50c8d 0x2312576c0690d79 0x11fa462c04908f2 0xf5c328447f860a) (w 0x28443604aef8cba 0x1a6c13387ba9423 0x17f629585fc95e3 0x2bce31089a704ad))))) (q (q (q (q (w 0x169257ac5a3129d 0x19421f3c3e707c6 0x9dc5264af780b2 0x2be616986f2949b) (w 0x1dca57dc1cd0dfd 0x1a6257ec77515ca 0x142257fc69b15ca 0x502580c4350862)) (q (w 0x18bc2d18b0384b6 0x14e41f34b05869e 0x2c26072859c960f 0x211c186c30d0789) (w 0x2c2e1ea88f11232 0x2c363bd89bd0d21 0x29b2587c04f01f9 0x2a9a588c00f14a6))) (q (q (w 0x4c5404b138dd6 0x3ac38a4a818012 0x2c5e01a8078962b 0x3e213bc277161d) (w 0xfbe1f78b0f814a 0xd4a58cc0a301a5 0xef22dfc5a10b7e 0x2a408643bd8242)) (q (w 0x1e7c3af85e69637 0x153405745e783ce 0x18fe12e863e8a9b 0x2c6a2a8c1ff0aa1) (w 0x2c6e0328ae11206 0x2c760ff84671515 0x13c0ca849d038d 0x14c42a980ee893b)))) (q (q (q (w 0x2cc2e040ef8116 0x2c7e1a184128aa7 0x1122467c36d119d 0x9ac4e94b21856e) (w 0x4c3024b2384de 0x1bba592c00f0012 0xd0c3f346ef8246 0x2400985ea964f)) (q (w 0x1d7c3f64b29801e 0x1692595c6ed0f3e 0x70c4eb4b2d87a6 0xf5c3c84b2f8986) (w 0xd041b74b318f6e 0x2c7e58f868d0826 0x1692599c3690b39 0x42408585371616))) (q (q (w 0x296259ac05f00ca 0x29661d483a5010e 0x29061d38a410751 0x169459bc45d09d5) (w 0x2c6c29b83d30c2a 0x424054889f1192 0x186c032805f1482 0x42631a85cf0a82)) (q (w 0x232420981070619 0x177c423810907aa 0x922083c54111e2 0xf6446c41098306) (w 0x11dc0c28b1e8493 0x177c17583d70816 0x17e431a85cf0a82 0xbbc1e3418591e2))))))) (q (q (q (q (q (q (w 0x6cc4d3430d81d2 0x924345441382ea 0x19943d542498e7e 0x1a435c48d98ee6) (w 0x2bb657687749483 0x2c6e3a081830f65 0x1af246ec11b11b9 0x48432f46d98db2)) (q (w 0x1e141de8792963f 0x3c00486de877b 0x1e845944b398026 0x2ce63c68b389653) (w 0x2322329c6531501 0xf5c5144a8193be 0x18d259dc419082a 0x24a63f3833f1252))) (q (q (w 0x258259ec0690ee1 0xd3418987d9071a 0x232431a845b0fc6 0x126451f49618fce) (w 0x18742ad87d4967f 0x94446887008ab7 0x1e5a380c3f50796 0x105459d8aef104e)) (q (w 0x1ddc1a3865a904f 0x1d140c187b691a3 0x29443f0879a9683 0x29461098b2914a6) (w 0x1fa432c89ed0fc1 0x22a645488b693db 0x275a5a1c8ed0a41 0xac0b449d788ca)))) (q (q (q (w 0x20e17f8082968b 0x1ee43d98a551381 0x27ae24289ea968f 0x17925a4c8491359) (w 0x107c10341e983d2 0x1a6c4de8792840f 0x2c9634a8b248bcb 0x2a6217dc2fb11b5)) (q (w 0xc8e25384a50646 0xc9a253c4e70fc5 0x4c454a41c5838a 0x236e20389e2864f) (w 0xc32201c40311b9 0x24c128430d8812 0x102620088ea8127 0x217a24ec1fd0939))) (q (q (w 0x52c4a2485f9462 0x15b6099856c91bb 0x1802475c13314ad 0x10cc2b146018866) (w 0xd8621983608ac7 0x1c022abc3fd0aad 0xffc381470184e6 0x1c0e1fe89bc87ff)) (q (w 0x282a137c26f0939 0x28c41924407880e 0xff61fe8754864b 0xbea24ec11b0aad) (w 0x100417a42fb923a 0x46e08d870285eb 0x100606480c30275 0x1dd43b889e90fc1))))) (q (q (q (q (w 0x1d565a387ac8aaf 0x1bea4a2c35113d9 0x231c1c38391054e 0x1d8c20287488723) (w 0x6e44d346fb850e 0x238607088e0937b 0x6823f6c4e90fd9 0xda435149e38366)) (q (w 0x283c49a848b091a 0x18dc2fd84e7083e 0x27b653586b8891b 0xea430e82b70f1d) (w 0x295e24289fe9417 0x25721d5c3ab0e91 0x28b442f495d8006 0x111401182bc90bf))) (q (q (w 0x1af417c86b8857b 0x28b620f87b685f3 0x1ae2520ca410ee1 0x1922535c6bd0fc6) (w 0x1a4c3594a9580b6 0x25143f34a9994fe 0x1d0a4a2c6350fb2 0x1d143a0873d094e)) (q (w 0x5be0b78168968f 0x74a5a5c2591285 0x187452341d383ce 0x2d364378b1e948f) (w 0x1f82256c1990959 0x1a0433c867f09ce 0x13f42a0861b0cfa 0x4a60948686969f)))) (q (q (q (w 0x20c251bca370675 0x2d462ee85c9094e 0x1ae435f84a70d81 0x155c5328252894f) (w 0x29c430d833f04b2 0x2d4e2a087e71286 0x96411c89bb14bd 0x79c29489430af6)) (q (w 0x2d44059821b0082 0x26ee0208b4f16a6 0x484489858d14d5 0x16365a789bb022e) (w 0x2a7c375894f0c5d 0x1af24ddc8c9154e 0x45c52fc1211226 0x142422e89bb14d7))) (q (q (w 0x1eb452a85410c36 0x1bb43af879f0f76 0x16365a780410b1a 0x294431782590499) (w 0x217444e855903c2 0x65c2a089450c36 0x2a0c04e80d894a3 0x213442a82d905ba)) (q (w 0x56c2ac833b055e 0xcfc2ab823902a6 0x2514538861b0be2 0x86c2a086350fce) (w 0x29445a885030166 0x129a04ecb4f0b1a 0x27406cc12115d2 0x1d4c49a409d969e)))))) (q (q (q (q (q (w 0x227c20f83d10f26 0x29ac3d687b31192 0x1eec52a87b9095a 0x22045a7858d013a) (w 0x140c02a409d89fa 0x139c2598512894f 0x1ec43d7825f125a 0x1c1c12d862e8aaf)) (q (w 0xe342d185a50282 0x116c3e287c70fc6 0xd241a68b010aae 0x232430d86250be2) (w 0x3642a086350fce 0x3665a7809d168e 0x1a8c0d78a6b0c5d 0xf941f085090a26))) (q (q (w 0x150447c861b0c4a 0x29543d6875f0dda 0x155e3dd825f0f72 0x8be1eb822f0ac9) (w 0x2745a380d90aad 0x2c4204ec4fd169e 0xcda06cc25304e2 0xf341d7883906b6)) (q (w 0x2c2219bc301079e 0x13a41ea834d00ca 0x1f8c46487e7021a 0x155e44983cc875f) (w 0x36606c81931621 0x4f42f181930759 0x94410d8213043a 0x18f22b2c27304a6)))) (q (q (q (w 0x19e40f4c45b03d2 0x18f618087708b1b 0xcda0f4c1e90fe1 0xebc33f43378022) (w 0x19cc33586610cea 0x28042418524875f 0x181c27283d104b2 0x15043f188c90c5e)) (q (w 0x10433c852583ce 0xab242ac09d0fe3 0x2152449c2c31066 0x29a43584855969a) (w 0x64c53349458d7e 0x64e1298251033a 0x1045a5809d09fa 0x9a40d88a0094a3))) (q (q (w 0x2324317860707b2 0x1ad435086b30a82 0x22345004a6783ce 0x1f64171888d8fc2) (w 0x20b42ca859707a2 0x1d92534c2590506 0x94409d821d0c72 0x1274302827304a6)) (q (w 0x4ec4cd8256843b 0x170410e86df10d2 0x29c06080b31052 0xe341a68b34893b) (w 0x1f8c46487e70152 0x4bc14286df043a 0x94410d846d0b1e 0x8ec2858a6714d2))))) (q (q (q (q (w 0x15a210ec04103ce 0x79c10e85c90436 0x86c09d421d8082 0x1dc22b4c25304a2) (w 0x17241a286cf05fe 0xf2c1e6888d0832 0xf443ec82e31056 0x20b42ca85970b32)) (q (w 0x21a42b482590506 0x2744488a51043a 0x87642a804103ce 0x244c34186ad0ac9) (w 0x48c08b8855013a 0x154a10ec21d0242 0x87433e45538172 0x165e180886c8acb))) (q (q (w 0x1af41de8639936e 0x29c06080b909fa 0x64a1dec00d0082 0x18e20c9c5e504e6) (w 0x1af40c98503001a 0x15941de84fd022a 0x64e10e809d0082 0x16d21dec5770505)) (q (w 0xbfc3ba82b70d4a 0xef4459855705ca 0x5bc2f288bf00a2 0x8e4215815311de) (w 0x9c40bd867d0166 0x95c3c2825904e6 0x86c281856906c6 0x1040c985eb002a)))) (q (q (q (w 0x5be10e87ad013a 0x64e08b8a5f0cf9 0x25820b7c21d02de 0x250a10ec6750cd6) (w 0x183429283bd8fa6 0x5bc020809d0b1a 0x132c1d7865e8857 0x157c3c7421d843a)) (q (w 0x8741d7c73d0d72 0x197c19b88aa843b 0x33c10e81e90cee 0x10404e850b0856) (w 0x29c01b800d02de 0x7a629283ae819f 0xf341b283d10821 0x29c43b8421d879e))) (q (q (w 0x7a410e83010a4a 0x33c05c80c100aa 0x5bc020809d014e 0x14dc1a68b2c8183) (w 0x2a5a067c419082a 0x7a6096804d04ee 0x7a210ec5250081 0x1f9c32a83d1067e)) (q (w 0x7a602080591192 0x2a5c01a83f904ed 0x7a434b433780f2 0x1e3c02081e70882) (w 0x1fc4292873d0d72 0x5bc06081150082 0x1f4c41641e9813a 0x2cf2208c3d107ea)))))))) (q (q (q (q (q (q (q (w 0x79c20883cd0602 0x4540f4821d0d72 0x5bc020809d0182 0xfe458782ac8183) (w 0x4419b835b06ae 0x56435c41e9809a 0x1adc0f486af068a 0x44458f8a1b0d06)) (q (w 0x1040f381230242 0x30604e80c1022e 0x177c032805f019d 0x33e07585411616) (w 0x7a604d812d01a5 0x4a609487e90fcd 0x1b9409480cf0d71 0x20439e87990eae))) (q (q (w 0x19e2067c3bd0f1e 0x1f4c3f480fb025a 0x2444a187e704b2 0x33c0f384110796) (w 0x5bc04e821d0b92 0x5a048c0410182 0x33e2e086050c1a 0x9dc07d82750025)) (q (w 0xcc01a812987f2 0x1a0c05981e90136 0x1a1c58f8a1b0d6e 0x33e08b80cf002a) (w 0x198c2e08553021d 0x49409080ce843b 0x27406080910246 0x19644598b048123)))) (q (q (q (w 0xc4c40183d30c1a 0x1d7c37687e71192 0x152060c7930f3e 0x45440b80a7074e) (w 0x3041e883cb06ca 0x17443a080411192 0x179c5a440c1900a 0x424123808504b6)) (q (w 0x1d7c37687b31636 0x3ac294853f0f3e 0xcfc3ef40cf8e82 0x1dd403280cf121e) (w 0x1043c980690abe 0x15042ef80370e82 0x97457d86ee866f 0xf341fa89c90d36))) (q (q (w 0x30435e83370b2e 0x5bc04e87410082 0x19f2060c0910f5a 0x179419bc687024e) (w 0x13ac16984cc877b 0x2cd422e87e70a12 0xa2448883c707a6 0x2c2c067861508de)) (q (w 0x3ac032805f15c2 0xef435e80690abe 0x1e7c3af86ed0f26 0x150430d80810e82) (w 0x18d42f888050bae 0x22cc095867c819f 0x1a1c19b869b0dde 0x1ecc58d82428513))))) (q (q (q (q (w 0x1a415787751182 0xe0c02a87b9074a 0xf2c17283650702 0x232419f83d1079a) (w 0x1af440285d10fce 0x1d0428580cf0512 0x10404e80c10bd6 0x30604887ad02de)) (q (w 0x1a6c32c860d0d79 0x30409181250242 0x1f0c0eb40918122 0x95c12c82310183) (w 0x33e00881971432 0xabc4b0833b0ee1 0x2c041d583a90c3a 0x29c430d85d1067e))) (q (q (w 0x5be2a088050fce 0xf443398753074d 0x2014464816f0ba2 0x2e406780550a16) (w 0x27408a8817014e 0x78442e40cf8122 0x65c12982590c5e 0xf4c2a1883e82df)) (q (w 0x2324457806d069a 0x15042ef8a710fce 0x18bc0d889fe8463 0xe342d287070a72) (w 0x116c3e287c70fc6 0x2c0431a85f10c0e 0xeba144c5410c36 0x1d5c3c782310036)))) (q (q (q (w 0x2c041a4834d0512 0x150430d87e71192 0xf3219bc0370463 0xd341e882890c7a) (w 0x29c43f388c90692 0x5be0b781c9066e 0x5ba19bc19b1551 0xa22067c091019e)) (q (w 0x1f9c4648349069a 0x7b41a68b0682df 0x1a5c31787e71192 0x542b4825904e6) (w 0x1b943ab87990b92 0x18cc3e9428982de 0xf448282470416 0x2ac33c8abb0a6e))) (q (q (w 0x45441f85a50d72 0xe9405383650716 0x1dc419d82af0752 0x14fc19f8349069a) (w 0x1f9c4648a710ba2 0x1b9402a88050a52 0x20439e87990eae 0x20fc2a580ae8757)) (q (w 0x1e3c1d7800107a6 0x23243cc87570462 0x63f3834d0692 0xb0c00083811321) (w 0xcfc3b881150676 0x1e6c0e487e714e2 0x31c1d18081002a 0xa240b785c90756)))))) (q (q (q (q (q (w 0x60678091013a 0x2be0cc821b04ad 0x8e404a88ed0795 0x48434140c78436) (w 0x48410e40cf8246 0x33c139870b02df 0x87608b8b4d15d2 0x45c08880f7019d)) (q (w 0x3de11282270452 0xbe2118c1211289 0x48435742898242 0xadc14483030587) (w 0xa2611c8153088e 0xe9c11883651129 0x286c07b8289014e 0x44427e8055019e))) (q (q (w 0x17c440285d1022e 0x874281845b0c6a 0x87609086b881ef 0x5bc08b811101ee) (w 0x9cc2b440f7822e 0xd415281288513 0x540f480d70066 0x33c50d85030136)) (q (w 0x45c3438b1f0166 0x4048809d01ee 0x35e09085c08003 0xcfc07bc33b0ee9) (w 0xea43f382af056e 0x205c2e880a70f0a 0x43d68805022a 0xa960f0880a8253)))) (q (q (q (w 0x36412c815b0181 0x1b2060c19704a6 0x16942a38b27069e 0x6c05485370a62) (w 0xe8e0388b0485f3 0x1f405181f71651 0x13409680f904ee 0xcfc33e83a30cb2)) (q (w 0x23243f383d107a6 0x17943cf875f0dda 0x1d043c980eb1616 0x14aa051c7a10182) (w 0x20fc00d80f9810a 0x97420183e3048a 0x1d7c376869b1392 0x201429e86bd0f3e))) (q (q (w 0x4b458b42458e82 0x176c1c482ad0cfa 0x1934204824501e2 0xc0402382fd0eea) (w 0xf4419f8313079a 0x1e7c3af88c90fce 0x177c01b80110f42 0x30405183b90a82)) (q (w 0x28e35e87a10a16 0x56c33e849d0471 0x86c13682711652 0x54048809d0ad2) (w 0x7a2122c0010bd6 0x3ec13a8b290066 0x196404d812d04ee 0xf4c05383a30cfa))))) (q (q (q (q (w 0x1bb43c988030abe 0xc4c1e8879f0ebe 0x3da13bc8c90fce 0x1e141d282af056e) (w 0x9dc1e583650702 0x23243f383d1067e 0x1d042f588050ba2 0x24404e80a3048a)) (q (w 0x409486bd0f5a 0x1012000c0010326 0x27634780919012 0x1f9c49f85d1067e) (w 0x1a5c348869d100a 0x2e433940a387b2 0x13f446480a3022a 0x19fc20286708147))) (q (q (w 0x173c19f833b055e 0x44409386350fce 0x1141cf80fe81ef 0x94c128822b09ea) (w 0x2cec1e882730a42 0x1162a085df1192 0x11427e80f70145 0x19cc27e80a30c1a)) (q (w 0x242022c0a30662 0x20143f385d1067e 0x1ac435f893f0d5e 0x13f402286b90d66) (w 0x1a404e40458a06 0x1f9c1ec833f0d3a 0x2c3440288c90ba2 0x1a5406040918082)))) (q (q (q (w 0x24446483d913be 0x4dc26c409189fa 0x169429b809d826a 0x101405580a9056a) (w 0x11d2051c36d0c3a 0x1bc408340f78906 0x2c0430985d10146 0xf541e986350fb2)) (q (w 0x3fe402882b082a 0x2ac05482d30b39 0x1b943d7861d080a 0x2c043f385d101fe) (w 0xf541e986350fb2 0x3fe402882b082a 0x148c094c17b1325 0x1e2420f827304a6))) (q (q (w 0x3fc3c087870f06 0x105444f86fb07a2 0x17e4402882b0ba2 0x4a44ea40ff91e2) (w 0x3641398253028e 0xdc07f80408253 0x1ef43d280c081ff 0x1ec43cd80c08327)) (q (w 0x1dfc0608788848b 0xf540c982450146 0x227c37d8b0107a6 0x20142e880371192) (w 0x3fc31a86130fb2 0x227c47b40ff89fa 0x76a0c9c1030082 0x10ec007819303f2))))))) (q (q (q (q (q (q (w 0x222c18189cb14b6 0x24407f819d08fa 0x13f444080450002 0xd4c16888cc8123) (w 0x2a429b85c300b2 0x1a43b589290156 0x1b743a68037095e 0x1e3c20f88c90502)) (q (w 0xcfc47885f90f22 0x1b1207fc77b0fce 0x1354269845d011a 0x1e5c1f084e70a12) (w 0xa0407f87050182 0x232430d86130bf2 0x150420f863511e2 0x1e2c3a6823b0f22))) (q (q (w 0x189a060c78f0f1a 0x120c12c879709ce 0x67423e85e31116 0x220404887950182) (w 0x116022800109fa 0x9cc420841f0251 0x306019807a8123 0x2322022c5030089)) (q (w 0xd8c54040ff94fa 0x1b1207fc0ff0436 0x204094c4d905a6 0x20c420f836d074a) (w 0x2cc43c487bd0f62 0x1bec58083d307aa 0x174446487e7113e 0x18d430987d9100a)))) (q (q (q (w 0x8fe1b6823e8327 0x1d743b2820b0b92 0xa241b180150e96 0x140c11d80ff0326) (w 0x3fe02286350c26 0x9641698af50c5d 0x1bd42b4836d074a 0xf543b387890f7a)) (q (w 0x227c37d8b0107a6 0x20142e888c90fce 0x91602086350fb2 0xcfc31781e115fd) (w 0x96446487e707b2 0x11ec14882890ad2 0x3fc23782450932 0x140c4408001095e))) (q (q (w 0xa4409e40ff808a 0x2bc0cc82570902 0x56c167833a848b 0x2c9419f868f03f2) (w 0x1a5c53687e7127e 0xf6410d86910d3a 0x64c4cb88c914fa 0x220400082450476)) (q (w 0x2d0a13bc0ff008a 0x9cc14f8251061e 0x9140c982770512 0x3fc11d80451102) (w 0x26ea07fc4fd0a06 0x1f64273850908ba 0x126445441938c6a 0xcfc0c9879706c6))))) (q (q (q (q (w 0x1c1446487e707a2 0x1b743c5874d0002 0x1b7c3c7821b0f1a 0x9de07f8795008a) (w 0x142426a845d0d89 0x8e214fc4e707c2 0x4c339815b0166 0xa7c3cb899714da)) (q (w 0x1d3411d88c90502 0x86c040878d0f16 0x18d430987d9083e 0x1e443c788f10bf2) (w 0x22043ca8277048a 0x3fc02286df0002 0xcc4337404589fa 0x1994051868f0d5e))) (q (q (w 0x1a419886b881ff 0x3fc34b87710cf2 0xdc20282af0676 0xcc408386be81ff) (w 0x1ebc378869d0cfe 0x174437d861301fe 0xcfc1ea83d907a6 0x1f6458088050fce)) (q (w 0x10402a88c90c6a 0x28c35740ff808a 0xefc37f41078cca 0x283c23b83610362) (w 0x2cc437a87b1083e 0x17e43a28b410f7a 0x23241ea889f11e2 0x3fe28180fe84ef)))) (q (q (q (w 0x1bc415d82d306dd 0x1ebc30e83a9074e 0x202408342818c3a 0xdc35d86bf0fde) (w 0x28c37882f8853f 0x18d430988050ba2 0x28e46483d507a6 0x41c0a98a6503bd)) (q (w 0xdc05186bf053e 0x184c40285d10392 0x23241ea83d30c6a 0x1b9417c40a3867e) (w 0x29c08a80a30d72 0xf5437d8b010502 0x1f9c2e887d907a6 0xdc40286351192))) (q (q (w 0x11428180550392 0x1f9459d40a381fe 0x222c4b885030606 0x220407f80a30336) (w 0x206a051c4fd0002 0xf4419f888f11a6 0x18d446487e70fb2 0xa060fc8a6281ff)) (q (w 0x17441b681290809 0x4a631a8613100a 0x10641e983d5094e 0x1ce42a085df082a) (w 0x1cfc20f80810e5e 0xa7e3a186cd0e7a 0xb4c41f854b0159 0x2c0430e84050042)))))) (q (q (q (q (q (w 0xcc433f42bb8df6 0xc3435742cf8d3a 0xdb433288d9020e 0x1b5a17cc8df020f) (w 0xaec15780810676 0xb3c19f84050cca 0x14b417c42bb8206 0x175c1d0830b0576)) (q (w 0x2c0405186350c26 0x425782770c36 0xf541ec83d307a2 0x15042ef8419082a) (w 0x20142e886fb00aa 0xf1a13bc0450082 0x14ac3f980ed05da 0x84169883f0ace))) (q (q (w 0x1eac040861d080a 0x1b942e487af10a2 0x174402a86fb04ee 0x28c14f88050bae) (w 0xf4c30d8b010832 0x15042ef841507aa 0x3b627e8503008a 0x1014157833b1465)) (q (w 0x227c2e8833f0f7a 0x237213bc8050fce 0xa7e59f888b036a 0x220414f8277094d) (w 0x13f400080ed008a 0x101451b8a3281db 0x227c2e8833f0f7a 0xaee02a88050fce)))) (q (q (q (w 0x1cfc040841f0251 0x4a639e86cd0e86 0x24fc20288090dad 0x20142e885c90bba) (w 0x41a167c7e7067e 0x2b2083cb0110d6 0x41c372852b061a 0x20fc2a5833b11b2)) (q (w 0x1014157802105a6 0x2c0419f836d0c3a 0x25c432d41078102 0xb3c08386f10746) (w 0xf5458086fb0252 0x17442eb861307a6 0x18d446487e70c36 0x265c0d18541100a))) (q (q (w 0x3b402a80010576 0x152083c0450146 0x26aa094c04504ee 0x20bc1e8892f0502) (w 0x11ec172874306da 0x4a13bc8810932 0xa0649788350502 0x21ac2e989110d7d)) (q (w 0x105441785df06da 0x4ec13b828107a2 0x222c23d82e50522 0x41c09489970932) (w 0x3b4051804500aa 0x282051c8810002 0x28a076c2a706aa 0x149a051c4fd0a06))))) (q (q (q (q (w 0x41e112822b044e 0x110c19a82b70ed5 0x1e3c2608459137e 0x90c23982e50906) (w 0x17e419f8183083e 0x23c43f387910be2 0x64c3cb80ff0c6a 0x1e3c36e878b0e9a)) (q (w 0x1a8a094c7950e6e 0x24b42848513035e 0x186c1f084e704be 0x232418985410c4a) (w 0x168c19342278fce 0x1a8c3288445069e 0x11cc0bd818112e2 0x136426a848306d2))) (q (q (w 0x1e2c3a6820b020e 0x18d430985f10dba 0x107c39b88f10bf2 0x24a43b541078f2a) (w 0x20142e880a71416 0xadc19d876a84ef 0x8e40a987ef055e 0x3fc3c8810704ee)) (q (w 0xc4c19f82270f2e 0x1d3446487e707a2 0x1e5439b878f0dba 0x402a81290082) (w 0x7e40ad81d8820f 0xadc19c876a84ef 0x54c1d087ef0616 0x9dc00982150472)))) (q (q (q (w 0x68c3c886730166 0xcfc3cb899701fe 0x23243f3822707a2 0x1e3c3c686dd0e9a) (w 0x3402a87950e6e 0x1540948041020e 0x140c02280a30002 0x26ec2d78af8808b)) (q (w 0x232449683e1129e 0x28e40285d10fce 0x112083c2d3088d 0x6d459f404589fa) (w 0x344db41299116 0x1c2c2b441b58092 0x89e18289b6842b 0x2ad2057c0af048a))) (q (q (w 0x139c4f487630de2 0x1d8c37889ba8503 0xa0428484d705aa 0x2c0431a86130fce) (w 0x150431781e30c36 0xaee51983a4854f 0x96410582a70f12 0xc04024825304ae)) (q (w 0x20c2153c8050ba2 0x4bc14285dd0326 0xd9436782a70b92 0x186c1e583cd1602) (w 0x104464854107a2 0x54f 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1080990366688133214),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(32,11677712430),(33,19109802627393729415825154918708428832),(34,8486484159239467810848),(42,14362820694),(46,1089984369185931311),(59,6494033124652764766344),(65,71032730817082911062605962),(72,60152698858116670169921037640324178023),(73,103366643605651),(78,203417369329699),(79,7859114700256647995528),(80,626470506145563411690359947458),(81,170160126987882887079469848920895311331360),(87,4908925024214557817328407430946950),(95,7932973744041330139274),(96,7674638261116592070796),(99,66195588530434515827146784),(101,14429708423),(103,10604478497),(107,711649014735487009),(108,9335079424828693086347),(118,626470506145563408941379551426),(119,1683603422718953213516427619811334),(123,1630433364417265706),(124,117570471157442691138142214),(127,1139543212647235616),(131,13208337187767570735142),(132,94904624852840169098043423),(134,423355959239458838),(141,6107160605),(148,76473450479738993235148974),(151,80273610948643),(156,8412526042313250930856),(157,873792345753075846),(158,873796743799586950),(159,124806650757288),(160,222108060057634),(161,873791246241448070),(168,107214464712872),(171,161631296610310),(172,508963389050585136),(174,96768768680071),(180,1035923583082487942),(181,128106460790951),(183,6752228987191686119457),(191,32342455320769489149247494),(194,20771357899584531250911722324917346338),(196,163425616307353245215308726278),(197,10994736874783114616842),(198,747805852612901954708832616486),(201,2535585957799024067722728379269152),(207,5132046388157954950503711359869073),(208,1053937981860438154),(209,1053944578930204810),(218,1089991520709599371),(226,130302598029450),(233,1360149213027319846),(244,5792966772361025167496),(248,33853612518726032263757840),(258,131953275027600),(259,916185046192899940984959098983),(263,168229171781650),(264,513465336524537874),(266,7158183480145871233158),(270,126454441230369),(272,8965991420966902775942),(273,1089971177462849682),(274,1089973376486105234),(275,8929282597998740783243),(279,4612208487667316785184),(280,73148055830958390418612246),(287,111829881547431942942285874),(289,4243233078744483184682),(290,71032730672954528108724358),(292,856725236208822013031818412063),(308,37480390031619712386088988),(311,8892389092256384262289),(315,1085468127255675049),(317,1135009922515615900),(320,5111766445363526994035726677803040),(322,80273610948675),(324,76471716269599640775639174),(331,1103511116020621519),(333,14499591248083033849922),(335,76473487400253688703828142),(338,13024189478963041935386),(339,343044839749831830745383771218198062153760),(349,846827157684265913274669391954),(350,487301631484064890391735115939970007236679),(351,12027736546106405347334),(352,4612208487667383894048),(353,113260301500449),(354,69823878752919380542677186),(367,132505715417264),(368,131957033410728),(369,3481969),(372,14020088509202183315548),(376,12175256455500821782538),(377,12175328513094859710474),(378,555396320233986056471557229193251877568522),(381,1135036313882026189),(385,1058472370632253579),(387,8707921672962785788108),(388,1053955576194228362),(389,1053962173263995018),(390,12765628834200420605963),(397,1062978719844114637),(400,76473265980763713637466300),(401,9298240007368015610001),(402,8892326058356624605360),(403,222109200908327),(405,1085497268072161425),(411,1058470171944280203),(432,4575296993366718644258),(433,9335106446426121814154),(439,2028466291749516060052333485178886),(441,1139544311085883549),(442,12470512453668838203410),(444,522474737688510496),(450,1089990970954121427),(451,1089988771796639890),(456,73148646149317541103812746),(460,132506990485703),(462,1085496717980590253),(464,1139543762806735053),(470,76473487395749536770457772),(472,120410953302175),(477,132506990485680),(484,76472970792326687528386754),(499,15052993575241854238749),(502,139104530161877),(503,8080633258976881090700),(505,8412710713539151020189),(508,9335079443521531822237),(509,1585329197416046624),(510,68727262109756),(511,106394770212927811797835808),(512,7158160953350030549130),(514,1540294300586926150),(515,12765628834750780792858),(516,193519348686880),(517,188022327468039),(518,12618090908207934595091),(519,27506272499040244306853919),(521,1049464069583937707),(525,193528072994848),(528,194620672491619),(529,194621209362531),(530,194621209395299),(532,15705358563),(534,16242262243),(552,13651153627726515724338),(554,127006949105834),(559,930968692754622515673381224482),(560,13873572903074627633224),(561,119858982264864),(564,131957033582792),(565,128108541313192),(566,824239005419749462),(575,1062978719373934731),(582,170160293283386466029647195974474408517666),(584,129205167079563),(585,13429734148749316948012),(586,37480722275698114281439266),(587,13429788193594314162220),(591,14697603155),(594,1135039063399416012),(595,12483747926),(596,1080994218401956012),(597,1135037413930401964),(598,9298240006267967332527),(612,1085481871217631337),(623,132506990739537),(629,13873626950668336824404),(633,1103514965451964596),(635,16443482301),(637,4169432586702020804640),(648,7674777829819657371674),(652,133603213631658),(661,14351864145614343323654),(663,14499438098204019736582),(665,213311967035426),(666,14942159955973048975366),(667,15089733908562725388294),(668,224856839127074),(669,127007553347719),(671,3547451),(672,3383390),(676,3318031),(678,1765458334472880134),(680,1085494517682217105),(682,3416349),(684,102816082665617),(685,34759975013187609233186838),(686,963869287847886934),(687,3468397745861227175958),(688,216060746104866),(689,4132561623149539852322),(691,3187015),(692,7158183480145870930054),(693,120960977199251),(694,3689610048812018393098),(696,3219787),(698,2711851),(700,3481903),(701,3547439),(702,9298240006267967594703),(703,3186995),(706,3350835),(707,3416379),(708,232760536037143348928926007322),(709,1711436585595797564),(711,80273610948709),(717,3547457),(718,2028448957264014187361744988487686),(719,3252579),(720,14647165200672710262850),(721,14942313105852063088706),(722,15052993570294320398402),(723,3285329),(724,1878064824006098994),(725,8929066404873313271954),(728,181975885643810),(731,3481935),(732,3514703),(735,2271877489007275099306782794203152),(738,1089973926376063122),(740,1035908187906162790),(741,3383639),(743,3449175),(744,3514711),(745,3383643),(746,132505111232617),(747,3514715),(749,2515266406971510306941989988876316),(750,1089951383434608754),(757,1080944184179867760),(760,3449191),(761,3481959),(764,3416427),(765,3481963),(766,13466420430076284846086),(768,277331515939597768003812868140),(772,596758434119240261596547211430),(773,139104060407989),(774,10671595665),(775,3039553),(776,3416435),(777,3449203),(780,1053922586415644778),(782,1540294300586926102),(783,1085485721589465289),(784,1026919683100868776),(785,16443400371),(788,100949254004974105169363023),(791,51681073430560),(792,118211460325511),(794,3440734),(795,3473502),(797,623994626214575619725585899720),(799,702640710801121296),(801,623994626214575619725585907912),(802,8965991421517195460742),(805,1089973926376104075),(806,131955220938833),(809,810742502202146832),(822,1695939),(834,2842718),(835,100616052662419),(838,481935743771099215),(841,981870484633411611),(865,1080994218401956011),(868,95),(871,1053958323832209555),(872,120410483581133),(873,96218878656657),(875,927821796849270862),(876,1080950781652107311),(877,8892357580805304344770),(879,981864992377716826),(881,9298244509318241714380),(883,9335151511563212128460),(885,1842040973782655010),(887,51681006321693),(889,846853145309238580850876645446),(891,1135006073687965820),(894,995415378108162204),(895,423371354281426970),(896,9335142492817742848157),(897,6107168797),(900,851283146124795995),(901,103366643802251),(902,129205167079599),(903,129207314800721),(905,11812593707),(920,120960977592525),(922,1089984367172116511),(937,14765744211),(938,916151800327122249307646722098),(991,13429788191944845393964),(992,131953073455153),(993,97313087782944),(994,196819561537603),(995,196819561537571),(996,1026942225639678146),(997,13893189713),(998,129207314800841),(999,13577587343757813801040),(1000,1035907085977903135),(1002,10551947470165694996502),(1003,129206509478033),(1004,3449209),(1005,3088705),(1006,128106997817542),(1008,206715971575911),(1009,63779258556510),(1011,6308888608),(1013,1080950781651853342),(1014,289712729499784032815606497314),(1015,4243233078744483151910),(1017,846849518089057877544720253000),(1018,15839617219),(1019,13892149319),(1020,981897974504890385),(1021,8412670175645416308881),(1022,3547423),(1023,129205167055014),(1024,13893156945),(1026,3506270),(1027,1080949679992578107),(1028,13960339527),(1030,8670739917045080899614),(1031,87971601784967),(1032,1035927981598785687),(1033,8892393618398818992328),(1034,226505704210464),(1036,132503701938349),(1037,1139543212648366288),(1038,1139543212648317130),(1039,4612203984067756523552),(1040,139100771729565),(1041,599233709292125307270466224332),(1042,819742553624731734),(1043,106394770266998495117033504),(1045,3514721),(1046,423388946534629408),(1047,3468402267056396386336),(1048,1134987379708313724),(1049,139102919450829),(1050,16980418780),(1051,100065357152390),(1052,9335079443522806939842),(1053,414378999843176470),(1054,3416445),(1055,14315123807345938333762),(1056,16980418748),(1057,1058448728581857446),(1058,127005875372207),(1059,3416411),(1060,255045873673460613462607675402),(1061,118211460325577),(1062,1035945575462789254),(1063,127005875364010),(1064,8929260079443331440723),(1065,1089973374874959933),(1067,1053944579131490442),(1068,8633787858466026315806),(1069,8929278060856559296542),(1071,76171219020333934464827560),(1072,11745411121),(1073,6494024117452704669832),(1074,113261912768559),(1075,7933032288087505436807),(1076,1794243),(1079,1302561),(1080,1053945129088696458),(1081,11807055747636974190624),(1082,30225580658760535538483206),(1083,138553096323104),(1084,1134993975368638494),(1085,933974),(1086,1761394),(1087,896341129821526332853537292318),(1088,16242229475),(1089,114363102060679),(1090,1666400589322010674),(1091,1711436585663037499),(1092,129207314800838),(1093,1139543212648317098),(1095,1139544862318485724),(1097,626466576730762747728709083330),(1098,139102919475357),(1099,111834973357709642949214290),(1100,15906234541),(1101,12685009069),(1102,11745444009),(1103,8389353504),(1104,1103514963975757970),(1105,132505044328583),(1106,3948026603128125538351),(1107,1630433364417462346),(1110,1135020363647705166),(1112,12550815787),(1113,131951059410991),(1114,13577366650333239574576),(1115,8892393619499203035336),(1116,129204361674891),(1117,1914089222441615402),(1118,279804675123404143396439597090),(1121,100065222189087),(1122,130305953980587),(1123,1053962723422486666),(1124,6308986912),(1125,423388948615282714),(1126,8486466158589753491595),(1127,563013181447528522),(1128,1089984369185931345),(1130,13356005721448725102666),(1131,132505110650929),(1133,12322906976431257542726),(1134,1139543762806472877),(1135,1089984370125455407),(1136,409872650027139101),(1137,13651113095329265180691),(1138,87421443293329),(1139,12550750269),(1140,1657386792527921231),(1141,3689623566208104488970),(1142,14831829024),(1143,1035925232752582790),(1144,3407966),(1145,68725785231389),(1146,132505044336785),(1148,563013181648896060),(1149,563013732344250460),(1150,9298240006267967471818),(1151,123615100291544634567647238),(1152,1747451634289860642),(1153,122407096840658888262115334),(1154,423370803921633306),(1155,3506207),(1156,1441220604195110944),(1157,10671562897),(1158,1612350795918622790),(1160,12765561280205473407007),(1162,14765744203),(1163,12322848430735546228806),(1164,51683221176352),(1165,132506990280809),(1166,1085496717980950733),(1167,12322934004626561294410),(1168,851278747542053002),(1169,100617059377297),(1170,33853797224887238302990370),(1171,100616052662407),(1173,76171182131347190535807180),(1174,563001634427633696),(1175,1139543212648267957),(1176,1139543762471190740),(1177,7383693401798483610300883088785451),(1178,522480785271013458),(1179,4280162597888548651090),(1180,1612416773058781222),(1181,7969754636150751019153),(1182,1139540462862213293),(1183,517970588104056911),(1184,1026941125591122120),(1185,508958438966288416),(1187,129207314809039),(1188,9335115471769533120691),(1189,129207382008015),(1190,128108608487631),(1191,1819509228327788578),(1192,9298244509318241714379),(1193,14564376781),(1194,132505581248713),(1195,1135039612953682121),(1196,132505044304017),(1197,4746529559774594979481672800354320),(1198,19949416075656205592248326),(1199,1666430276136091730),(1200,307043588298061411508329922592),(1201,103916399665322),(1202,12550840490),(1203,133605428519059),(1204,120960977641619),(1205,100067639132328),(1206,1049465718582927530),(1207,113261912653855),(1208,132502896590993),(1209,129205234262191),(1210,1085495618804785327),(1211,10671562899),(1212,1035927981598785670),(1213,1139544860908757171),(1214,32039412254177977467813894),(1215,8634058125577939419274),(1216,132502896558225),(1217,1053962173465280650),(1218,71032730812578761746538634),(1219,12215001121),(1220,109413622153383),(1221,896316391606640786),(1222,113261912653871),(1223,175934544412704),(1224,9335079442422691332290),(1226,1103514961828012178),(1227,1139543212312354989),(1228,842273747377668247),(1229,873796744135131270),(1230,14020088509751536091181),(1231,193138595101796551330933850118),(1232,8633913996643820191879),(1233,68915929865478614002499718),(1234,65289410746611903719719060),(1235,1026919682631098536),(1236,1026941125456904386),(1238,423364756406353958),(1239,1089950282311655455),(1240,109415904228907507191210082),(1241,139102919409821),(1242,626470506071704371203474423965),(1243,1089991520709853330),(1244,963870386017198219),(1246,1067478468093370536),(1247,1049465171377447046),(1248,13651113095330943262770),(1249,129207784546474),(1250,113260302041135),(1251,7600896314770914394139),(1252,8855274911783164182555),(1253,1085496717980573866),(1254,563001634427650090),(1255,1089970077414260850),(1256,269901154809098583199109849122),(1257,810742502202261534),(1258,1139543762470928564),(1259,76171219020334484220641449),(1260,12550791341),(1261,986399381686542483),(1262,139100771688618),(1263,138553096110173),(1264,1139543212648366256),(1265,1053939631262097546),(1266,8892357563211104788625),(1267,100065222451247),(1269,8929278042715557077101),(1270,8486430102296889712670),(1271,927841585709375559),(1272,1035927977571737699),(1273,9335151511563211866284),(1274,1058470170803527855),(1275,125908041678926),(1276,127005405601927),(1277,96768768532615),(1278,8892141388779454971934),(1279,1657386792527913008),(1280,1657386792527913007),(1281,8892141388778314014750),(1282,139100771664029),(1283,168229171781655),(1284,1139544862318485692),(1286,1139544860908757149),(1287,13355929156955920621615),(1288,1135026963468754974),(1289,129204428857483),(1290,15637799081),(1291,1053962173465305226),(1292,7158183480145334165638),(1293,10604380193),(1294,918845935957803149),(1295,76473598022154291630325941),(1296,87421443301514),(1297,87421443252359),(1298,13208386729564038815782),(1299,1058471271456170178),(1300,1135020365459718225),(1301,927827294809628700),(1302,9298212923639857995875),(1303,8412539555311223431340),(1304,16175112368),(1305,9298194954321929101383),(1306,8892393618396671246511),(1308,70730646931632093517660294),(1309,100615917846558),(1310,1842027227269840925),(1311,8707921672960638042284),(1312,1035941174596911151),(1313,114363102445643),(1314,7158160955549053804682),(1315,846824135369298031490825379862),(1316,1053968764226060393),(1317,13355924648408021327914),(1318,1139543211641249949),(1319,13651113095330339184727),(1321,8412557571359201657000),(1322,1135040163111411824),(1323,13577366650333239762992),(1324,6936816843472976354526413979729926),(1326,100617126535303),(1328,76473487395749536770457777),(1330,114363102224523),(1334,139100771754162),(1335,103366643802285),(1336,62128715849760),(1337,927840490828922958),(1338,8486484121854260568154),(1339,72846193301957052722593937),(1340,1053944579600277547),(1341,753696),(1342,8043483057952845250653),(1343,711654509138894875),(1345,1035926881885814886),(1346,1053929183887835183),(1347,1630433370859986986),(1348,1089957980906864687),(1349,1085495067438088337),(1350,129205167055017),(1351,1058448729051619463),(1352,1441214007192444960),(1353,10671562887),(1354,837748700830187551),(1356,981871590654828571),(1357,963857191340261423),(1358,14020088509748381884461),(1359,14942425704639981224002),(1360,1139543211641364653),(1361,1630397080600928330),(1362,309516747924558112874048094242),(1363,15053106169082238533698),(1365,206715971313737),(1366,103366643851411),(1367,1842027227270045730),(1368,1914089222441812010),(1369,747746615026334872448526532642),(1371,7674638254519522304136),(1372,120410483581067),(1373,117570471193471488694116358),(1374,68916594056362102688456841),(1375,413),(1376,321),(1377,8634058125025498710151),(1378,32989308665882),(1379,127005405601961),(1380,655392),(1381,4026925088),(1382,9335137998015349260457),(1383,32438814507037),(1384,626470506366924345523415040176),(1385,1810464),(1386,11878760480),(1387,416),(1388,432),(1389,10671595673),(1390,4612194976866287083552),(1391,117658348077089),(1392,14942159963120948469778),(1393,1139544311153205436),(1394,1139543212648169648),(1395,11806735941475158581280),(1397,309515236398254127624468422690),(1398,1080977170870698031),(1399,1135026962529230864),(1400,1135039057962598461),(1401,1026923531458674856),(1403,981863889644150815),(1406,76472232863998246252265550),(1408,3080293),(1409,1819509229133193250),(1412,136128068440738034159215693611858126782470),(1413,423388397919535130),(1417,37782621630646255813632034),(1418,837769592356200475),(1420,6678442016945168629896),(1421,8855491099955487432747),(1422,1085481323140030609),(1423,10604445729),(1424,13208332681419566997542),(1425,6973711525362110013470),(1428,1080962878159519856),(1429,8854941604723439501356),(1431,9298244509318241558704),(1433,156546505898354161178027518096747805097990),(1435,113652751979875015198408777),(1436,981883686357368922),(1439,76473450479738993033724076),(1440,9298212957725321977899),(1442,1035937327380496551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26dc02487c303b5 0x132428942cf801a 0x86c45842ed8a12 0x14343da85dd08ea) (w 0x17e40f082ed09ce 0x18bc19f861b0c4a 0x23243f3854111e2 0x96400083cd05ca)) (q (w 0x23b40228869042a 0xf442fc89b085f3 0x2324478821b083e 0x20c43d887bd0f6e) (w 0x85412c82cf05f2 0xa9e0228869054e 0x21a42b481b504a5 0x89e0068226836b))) (q (q (w 0x4bc14281930bb9 0x130a097c58f0b92 0x8e40b4817111de 0xf2c1e6809508f2) (w 0x95c27382c107a2 0xbfc14041698436 0x7840f183cd05da 0xf4419f861b0c4a)) (q (w 0x23243f385410c5e 0x10409781690f46 0xd9417f82ba82d3 0xf442e883cb079a) (w 0x5a43c488c9100a 0x2bc0da8259044e 0x1144408001054e 0xe9c33840af8a06)))) (q (q (q (w 0x2e608a80a70172 0x107c29c82f515f9 0x237c26c8137051a 0x95c10580b91482) (w 0xee401b83010092 0xd8a05cc5d10b72 0xe2405c4169827a 0x19fa05cc365070e)) (q (w 0x1fb2060c65b0182 0x136426b8137051a 0xddc15682d10182 0x7840f181e50172) (w 0x95c12c820b0c5e 0x364024804704a6 0x2c041b286cf02d2 0xf2c1e683a1106a))) (q (q (w 0xc4c19f861b0c26 0x1504402863507a2 0x21a425788c90fce 0x402280af0082) (w 0x2e6057800101fe 0x28c4060c51b15a1 0xf4441681e101b3 0x31c0a1416984b2)) (q (w 0x784263813902e2 0x9b43f3862f067e 0x20d42818259059e 0x265c434821502d2) (w 0x402280af0172 0xaac151863a815f 0x140c3f3833f070e 0x64a05cc001001a))))) (q (q (q (q (w 0x1eda063c885026a 0x4e60638b410486 0x1cf43d88aeb1211 0x1bc405141438dca) (w 0x50c09c87430f7a 0x1541d2828705a6 0x17442c887e71192 0x2c0431a8613100a)) (q (w 0x20c2051c5410c36 0x28c1c0812f825e 0xf341b282e50172 0xee446483d10796) (w 0x28e02280af0082 0x50c15b80c70eed 0xe94519828705a6 0xf2c1e6836505fe))) (q (q (w 0x174430983d11602 0x23243f385910c36 0x1542a088050c6a 0xc1409740b98082) (w 0x23b41e583cd0702 0x2bc02080a30172 0x2a7431740a3808a 0xa3455386eb0a72)) (q (w 0xb541b28935026e 0xf442848b010796 0x23243f3861b0c4a 0x2a7a05cc4e70a82) (w 0x7640a08153020e 0xb9423a817b0302 0xbb41e6850d0a0e 0x17c42fc83d1067e)))) (q (q (q (w 0x1f9c0f0861b0c4a 0x150431a88f11192 0x1bc43da825f125a 0x1d0c3d787a30ec6) (w 0x6041b040c78172 0xf34172847708e2 0x107c2fc83d10626 0x1edc47888c90fce)) (q (w 0x1ec437a87bd0e8a 0x7a2063c4af018e 0x234404a837d157a 0x19fc18282ff0bba) (w 0xf4434e83cb079a 0x21a446487e711e6 0x220448e80b90f4a 0xaec02a40b9818e))) (q (q (w 0xc1417f88310702 0xf441e583cd06ca 0x2e440288c90ba2 0x11405780a3018e) (w 0x8ac4bd40a38002 0x81c19d87728173 0x20fa063c2af056e 0xdc1c3852b0712)) (q (w 0xcec1844107801a 0x1b9435c80a9020e 0xe9401082af050e 0x1dda010c365074e) (w 0x8415b80c70676 0x29c15782d3022a 0xe841b283a7074a 0xc4c58083cb079a)))))) (q (q (q (q (q (w 0x184c2fc83d1067e 0x23243f3861b0ba2 0x201431a88f101fe 0x28c28180550a82) (w 0x8605780450002 0x82022c6db0675 0x69c108402189fa 0x2be3fc86508147)) (q (w 0x31e053886f0461 0x1a8435d81850d5d 0x1acc36086b910b6 0x1aba07fc231020a) (w 0x1acc50886bb080e 0x23c442380ff0242 0x2b7c2a0861b1602 0x1e401a88cc81ff))) (q (q (w 0x33c02680ff06ba 0x31c0878b1f1436 0x24da07fc041022e 0x172441884e706da) (w 0x1b7c30c85dd08da 0x3fe010800101fe 0x1ae435f80910d75 0x31c08780cf0242)) (q (w 0x5bc08b88f10bf2 0x246010811701fe 0xcec03c82dd1099 0x24fc35740ff86ba) (w 0x48435986b90d7e 0x33c02680ff020b 0x31c08781171436 0x15401081170002)))) (q (q (q (w 0x8408b816f0122 0x86c36780988123 0x3fe43c8934818f 0xcec42682d91349) (w 0x2cc04d810506ba 0x2c7c50d80cf15be 0x45c00080910d0e 0x24ec4d340918042)) (q (w 0x9ac1c282ab071e 0x86c2b482570132 0x26c059801504de 0x21e412f83fc820f) (w 0x1acc35f86c10d52 0x35c083829f0242 0x24456f81050606 0x2c7c44081170002))) (q (q (w 0x8443780cf1436 0x1b02048c4fd0a06 0x96413983d111f2 0x1afc1c381b50796) (w 0x1341f781210a06 0x45c58f8a1b01ae 0xcd2083c86f019e 0xadc357835d0602)) (q (w 0x6c52c412f855e 0x1aac01b812f0752 0x173c25381210d42 0x406b81070c6a) (w 0x244437821d1436 0xb7c49d41078042 0x1adc5918a03055a 0xbec135837d0242))))) (q (q (q (q (w 0x31c14485690132 0x220450d81170436 0x26c059800d002a 0x31e43780cf163e) (w 0x120c30081a5147d 0x144c35d83e107ca 0x97c22e848d11f2 0x12bc43c86c10a12)) (q (w 0x189430d86a10d56 0x4be35480410a82 0xfd414f82070d75 0x4bc25341398d7e) (w 0x23c430985f90272 0x31c09086bf0c6a 0x33c0008881020e 0x84048886f043a))) (q (q (w 0x107c525409189fa 0x216c52586ae818f 0x13f409086b30d76 0x1f41ae88f10bf2) (w 0x25c40268a1302f6 0x7ec10e80cf022e 0x216c07f41079436 0x2641b281210d7e)) (q (w 0x874122821b0512 0x35c04d80b3002a 0x3fe44080cf163e 0x414202835d1011) (w 0x173c2818a1b00aa 0x48435f86b30c6a 0x244437810701fe 0x41627e80010042)))) (q (q (q (w 0x29da083c1210d6d 0x218c1f7807d006a 0x7ec0088971009a 0xd427e80fe806b) (w 0x2c7c50d80cf020e 0x45c048810510de 0x2a9207fc0010042 0xda447c8513035a)) (q (w 0x142426b825f139a 0x1a8435588790d82 0x184c2a086250c36 0x82c44a84a70c6a) (w 0x1afc04d80b30132 0xd406b81210d52 0x286c0678107022e 0x3fc0008091163e))) (q (q (w 0x84082886f043a 0xadc4ac86ae825f 0xe0402a83a5055e 0x18d42e7812f06ca) (w 0x45c01a80d70242 0x286c067821d020e 0x3fc0008091163e 0x3fe010810510de)) (q (w 0x3fc1c1821f0131 0xd406b80b30136 0x2c7c04881170002 0x21bc08380cf1436) (w 0x2cca010c021020a 0xd7455c409186e2 0x35e06481148167 0xcd207fc21b06c5))))))) (q (q (q (q (q (q (w 0x2542082c28f0522 0x190a097c63b0872 0xce209cc6e30872 0x10ec260412f825e) (w 0xe041e541438872 0x5be0f384b682d3 0x1e403f81bd00a1 0x616242847480a3)) (q (w 0x215c0d181451311 0x6d60cb89788327 0xf0a0f4c499060d 0x195a103c6c901d6) (w 0x4843594211824a 0x89e09086ba843f 0x1a12115c6c91259 0x7f459c42318d92))) (q (q (w 0x1b2448c41fd83fe 0xa063648adc84df 0xa163b583450f25 0x1bf2144c4990775) (w 0xd1435e42a78542 0x54c01642bb8d5e 0x8640c786208583 0xb660a289d6859f)) (q (w 0x3ba16ec70b0c89 0xf04203803b00ae 0xd1c20b85df0ba6 0x94202bc6c905d6) (w 0x21c2077c253059e 0x13c0d042cf8442 0x7e40ae42df809a 0x15e02d805685db)))) (q (q (q (w 0x4ea17ac0091345 0x1b2431a42f9832e 0xbf62cf85fe85f7 0x232a182c1ff1389) (w 0xc8445b430f8d92 0xe92198c8410932 0x1b2420c43358d92 0xe16364841486ab)) (q (w 0x105a1cfc6c90789 0x1b241d443a38d92 0xe9e36483a6874b 0x20521d4c6c9078d) (w 0x1b2441643ab8d92 0xeee3648804875f 0x24121dec6c90c6d 0x1b2437943c18d92))) (q (q (w 0x436364810c8787 0x1021e2c6c9122d 0x1b243f940418d92 0xfbe36487ee878f) (w 0xde2201c6c91269 0x1b243f143798d92 0x105636488fa8823 0x162220bc6c911f1)) (q (w 0x1b2445244198d92 0x90e36482428857 0x2c2a21cc6c91359 0x1b2437f44418d92) (w 0x123636486ee88db 0x258224ec6c91285 0x1b2441344a78d92 0x132636484fa8987))))) (q (q (q (q (w 0x82266c6c9103d 0x1b2411740218d92 0x63648000845f 0x56227ac6c914e1) (w 0x1b242af41598d92 0x1436364882e89f7 0x10228dc5d10749 0x1a4020452583ba)) (q (w 0x14b607084188a53 0x14c63a380690d59 0xce429d83010bb9 0xe8c18b84b88a7b) (w 0xc5e1a485df0c0e 0x15061a083d50745 0x16722a1c19b109d 0x1efa2a3c38b0116))) (q (q (w 0x1ef22a5c1831212 0x183432d4553890a 0x48c09286bf0d3a 0x2c42ee45578242) (w 0x1cc080455f816e 0x40655f862480e7 0x60c1e045178a2e 0x15a604a88c68acb)) (q (w 0x65c44e89d9001d 0xc3e1b6830e801f 0xea22bbc5d10809 0x17f424b458986da) (w 0x1ec02381c4892f 0x29944bf40478672 0x16360ef8040838b 0x125e0c38181092d)))) (q (q (q (w 0x163e0d881ad048d 0x5e0088015002d 0x165e221841f0e55 0xc822cec36d0805) (w 0xc1a2cfc4990fea 0x181a2d7c47b0632 0x110a2dac4bb157e 0x15d40c545c1856a)) (q (w 0x644369418b85e6 0x40608085128323 0xdb42bac5a915ad 0xea41868b088b53) (w 0xac442383dd07b6 0x103c56b868d0572 0x10bc20142b185d6 0x4dc23b42b9886a))) (q (q (w 0xa1c15843db8266 0xf6c1b6840f0572 0xac61758ad70bf2 0x1ac215cc35d0989) (w 0xef2207c1210c1a 0x103c34845c39176 0x21bc358440f8246 0x47e207864f023e)) (q (w 0xc601880bd01a5 0x102069c3d70709 0x1194263415d82ba 0x9641e880fa881f) (w 0x51c0a5820288cb 0x174e2fd83bc8b93 0xfea2f1c4850201 0xbdc16245e587ae)))))) (q (q (q (q (q (w 0xb163fd83390676 0x9ba2f3c3510745 0xf641cf45fd87a2 0x18662dc83ba8c0b) (w 0x170a313c33f1591 0xbac1d445c385d6 0x1c6c393836d0c5f 0x60443a46338e3e)) (q (w 0x434123803d0036 0x18a231acad70b0e 0x45c53d46198c32 0x266a314c3d10222) (w 0x18de3ff870d004e 0x65c32584f91021 0x13de27b83ca8c73 0x199a31dc82b0709))) (q (q (w 0x18e608a86391442 0x18f627c842d08ad 0x2de08a80b70ccd 0x25e2321c6270675) (w 0x1240c9445588aa 0x191619d833908aa 0x49c34483d91075 0xecc4c5871f0e3a)) (q (w 0x4540888941014e 0x11541998193001a 0xcfc39182af05ae 0x64e05b86390c8a) (w 0x20dc18586290ad5 0xcf418c804905af 0x2dc31c86450326 0xdb447086888767)))) (q (q (q (w 0x26e408b871f024e 0xb5c08881150602 0x13e427f872b0e3a 0xcf418c83b312f2) (w 0x18e438a86450326 0x1d41044193816e 0x12f444c889d0222 0x77c4bc845308fa)) (q (w 0x64c22a81db0676 0x45c56442d7816e 0xece19f81110633 0x26fa070c0e10c09) (w 0x1ca4396881b089a 0x1834323835101a6 0x211c2ef80e10d12 0xe9418c85cd0b96))) (q (q (w 0x1c5405380c50e3a 0x45c38f82af106e 0x66c31c81150222 0xb944a3833b016e) (w 0x64c16b83b30672 0x38628d83ba818b 0x173c17d4193856e 0xc621d9c61d05af)) (q (w 0x316062871b068e 0x314323812b0ccd 0xc6627a8728818b 0x4421a3c3471591) (w 0x8c420340c5818a 0x101e12f85168463 0x14ca226c4e70829 0xcd2229c28303d6))))) (q (q (q (q (w 0xd3c41f436f86de 0x1d8410a434b8696 0x9c4594421582c6 0x9c60ad821504da) (w 0x107c04c83650805 0x1c340cb87b30bd6 0x1ee452a87ad04ae 0x294c594822d09fa)) (q (w 0x9c40b1815b0f42 0x95a138c89b02ca 0x9c410a44558466 0x9c612581de842b) (w 0xeb425ec6130ea9 0x210c0ec824b05f6 0x12f417d45178416 0x9c43ff84bd94c2))) (q (q (w 0x51610581450a2e 0x6ec0df847d0979 0x514594818f03b2 0x85427e85011102) (w 0x85411c82130416 0x2b2a10ac999028b 0x8dc0ee81e10242 0x65c20082590d7a)) (q (w 0x8560a28761042a 0x8540a2823504a1 0x8562e98476828b 0x16aa11ac4050e3d) (w 0x1c020cec491033a 0x13dc128423786e6 0x2b5a138c4dd09b6 0x1021b9c4d50c22)))) (q (q (q (w 0x139c443449183ea 0x20e414b888e897b 0x206a14bc3590db6 0x1ca0bacae502ea) (w 0xae4183407380ea 0x1d624c8ae506be 0x188215cc7c90649 0x9dc0ec81f583ea)) (q (w 0x167435941d98426 0x127c1d343078d7e 0xc9617d85cf14f6 0x28721acc1e71169) (w 0x6dc0d0435f863e 0x27043c844db80f6 0x135e26b836d0f2a 0xdca26ecaf10505))) (q (q (w 0xdce35f86b910b6 0x33452285430605 0x2d1419d40cd8cda 0x13de1b283348607) (w 0x12a228bc1f9158d 0x3fa254c6c313ba 0xddc4c840ff801a 0x24c08a451b8546)) (q (w 0x150e21d89bc8127 0xe820cac1951395 0x342b443a187e2 0xae651882b887e3) (w 0x22da155c2ab0a35 0x2104190451b8286 0x15a614788928643 0x24920a8c15105e9)))))))) (q (q (q (q (q (q (q (w 0x12a425242f58862 0x12a61458546894b 0x672048c28b0121 0x4b401a419d801a) (w 0x125e0998496806b 0x289a0d6c1ad0a95 0xa7407645478022 0xa7616382ac81db)) (q (w 0x138a0e1c1c30955 0x78c17a427184e2 0x986130899c85eb 0x2142255c4510d65) (w 0x135e2ba861109ae 0x130205cc0b90c41 0x126c2d784c50826 0x9cc16e44139386))) (q (q (w 0x126e075862e85bb 0x1de2209c41303d1 0x2d404c44e387ae 0x2d62778a0c8133) (w 0x7d2271c4e30ed5 0xadc19a41f583f2 0x11ec2a184808a97 0xcd44f787248a87)) (q (w 0xd541a18aa68ad7 0x7dc4e9459d870a 0x248c35341f383e6 0x72440682528b57) (w 0x84c35345af8476 0x16ac59182510b9b 0x206419145d3819e 0x274c0c7804f038e)))) (q (q (q (w 0x16bc08b85d303e6 0x71e06785ab1646 0x1da191c5cd14d9 0x29bc4e945af805e) (w 0x33c59181c70646 0x5ac19d41c78b56 0xc8e241851a82d7 0x24322d5c05b0c7d)) (q (w 0x174e15b85cd883e 0x5240a681430411 0x37c53f868a8c0b 0x1a3a314c6930e6e) (w 0x60c236462f84ba 0x18fe58a871e8c73 0x1ed2322c1f91599 0x16a62e187830b52))) (q (q (w 0x1a6a331ca910e51 0x12e208cc6bd0232 0x174c3c744b983ce 0x812332c7910ef6) (w 0x110a0dec1bd00f2 0xf6405742bd857a 0x2be53d8ac91456 0x1cf21fbc3f715c5)) (q (w 0x1c9a33bc73f083e 0x5d4100468593e2 0xc6c0f4468795ca 0xb9445341e98932) (w 0x196408e86bc8637 0x45c4938b1e823b 0xdb407583a88cb3 0x19e4121867a8d17))))) (q (q (q (q (w 0x2f4014833d05ca 0x77c0bd82130472 0x19ee0b18a8f0a02 0x1ec2347c4fd136d) (w 0x1a4623a8243090a 0x1edc4ff89eb08bd 0x1a443ad86e90f56 0xb1c53082ad0712)) (q (w 0x2c11c802d0496 0x117e28081e102f6 0x12ec52482430cf1 0x117c05e8883067e) (w 0xef4303861b0bf6 0x7e40b98145157e 0x63c0bd867b02a2 0x14040ee81e103be))) (q (q (w 0x5ce0b184fd151e 0x7d453085530289 0x11d405e82390426 0xef412c85fb0cfe) (w 0x5cc2ab87b51596 0x5ec34782e505ee 0x58c0ee81e103be 0x1a3a0b9c4fd151e)) (q (w 0x1e6c3ce824305ca 0x58c0ef817b0f4a 0x5cc27e8a8f0a02 0x6c42d882f082e7) (w 0x257a178c4330622 0x5ec0bf824f06e2 0x2b5c308841f0486 0x10cc1468ab31512)))) (q (q (q (w 0x11d410a81a51536 0x964129817b0342 0x2b642bd80411596 0x286c1de85fb07b6) (w 0x644db80d705ca 0x1112146c4fd02e6 0x11c40e584831236 0x107c4db82e50486)) (q (w 0x22cc0f2865b0caa 0x17ec2f9828d03c2 0x5cc0208501077a 0x10406b8a8509fa) (w 0xbfc4db417382e6 0x5ce27e81730397 0x1b9a0e5c4fd0395 0xf2a146c35d06ae))) (q (q (w 0x20e427e828d1142 0xa36005835b0396 0x48413783d11069 0xcfc06b828d0d6e) (w 0x23541e88914851b 0x1ea420f812104de 0x1e6c3ce86b70f42 0xd5e1de85fb0f4a)) (q (w 0xf2c052838f01a9 0x196406780bd005e 0xd5c3fd8627022e 0xd74280800b01ae) (w 0x9ba1b8c4fd067e 0xdc41e883f3019e 0xd741ad828d06ae 0x140406b800b067e)))))) (q (q (q (q (q (w 0x21fa146c4fd0396 0x84c17285fb13ca 0x21c44db807f077a 0x71c35d885b0d82) (w 0x2c7c090821d005e 0x140406b8117020e 0x5cc14684fd0396 0xd5e4f184da838f)) (q (w 0x1041ab88e70939 0x256c34889ce86b7 0x7742ac81f702f6 0x84c3aa835b03be) (w 0xef42fd806f0416 0xdc62808ad70c22 0xe3e3d882670d2d 0x72c0e3813906e1))) (q (q (w 0xb1c17b853b09fa 0x5cc1468339004a 0xac11c8005000e 0x5fc12141398052) (w 0x1eb43c287b3081a 0x1d7c3cf87b90d7a 0x146c4f2804682ff 0xd6c0bf40478286)) (q (w 0x5fe1dd85d10392 0x77c0ee824b14c1 0x45c023817f0082 0x84c09c823700a2) (w 0xac01280290472 0x35c00c82af058e 0xbdc29d81cb09fa 0x1c0b9828d0672)))) (q (q (q (w 0x20d405c4051800a 0xb94028833a8273 0x1c0b9828d0672 0x29740204051800a) (w 0x5fe0db825282e7 0x6de23482c70fb9 0x1e2c3d18a4f0ef9 0x25720e3c435085e)) (q (w 0x8fc18683a7010a 0x196c328865706da 0x1f143e380590c9e 0x15fc1a541cb8fa2) (w 0x187411f84e9140e 0x216c35983071592 0x1ac435f86bb0d72 0x286c0e586410d56))) (q (q (w 0x17cc1dd85d70ba2 0x2b5c30881c7077a 0x11ac50a804101ae 0x13f411d8019142e) (w 0x144002850108b2 0x1944228865c8397 0x12ac36042378cb6 0x8dc02c8a89051b)) (q (w 0x190a183cad70c22 0x5dc016430d9436 0x324451846b02e2 0x5c628081b7061a) (w 0x1444589210661 0xc1c54d41778016 0x82c06b8177060f 0xb1c01580290472))))) (q (q (q (q (w 0x72c547804102e2 0x14044408051036e 0x249c50d417189fa 0x135c56b4177822e) (w 0x1ef452b87b4836f 0x10143cb41cb8f5e 0xeec2e881b709ce 0x1e042e68782836f)) (q (w 0x92c53081cb036e 0x181c2f982390416 0xef41578029028e 0x260c0f08209157e) (w 0x2a3c0a281dd031e 0x13f4002816303be 0x1ac20dbc50100a2 0x104327805901ae))) (q (q (w 0x1f2c25c41cb836e 0x195411f86568413 0x1acc11f86ba861b 0x164186423f8d72) (w 0x72c06b823f15ee 0x6dc56b86110082 0x2a220e5c0510a02 0x6dc02081cb01ae)) (q (w 0x5ec21c41cb89fa 0x8fe11c8153049e 0x93e00280291305 0x82c1278ac30471) (w 0x72e02880050396 0x249c24184b90239 0x2b2c0bd811708fa 0xc0c12c8439067e)))) (q (q (q (w 0x8e411f815302c2 0x1f0402084fd1102 0x2b2a08ecabf0c0e 0x8fe3e0825902ee) (w 0x150c19e802502f1 0x8dc02c828c804b 0x2a24012847913aa 0x94c56b86111536)) (q (w 0x82c102804102e2 0x72c11f82330426 0x13f42808881036e 0x1ae2012c0d700a2) (w 0x291c32841798f9e 0x1b642da817900b2 0xa419d833f1536 0x9408e80a70192))) (q (q (w 0x2afc2e886070396 0x6dc02087c10776 0x9627e850100a2 0x32619f81771591) (w 0xc1a08ec0290676 0x8e410580d709fa 0x804185816d02ea 0x131c26081bf063a)) (q (w 0x10408e80c90672 0x940b88051000a 0x1404313812e8193 0x32454781771146) (w 0x3b40e2411d804a 0x140408e86270c0a 0x58c0ee81df1146 0x324547817700a2))))))) (q (q (q (q (q (q (w 0xd344e84025804a 0xf4c24e8a010193 0x19cc330866b0cfa 0x181c5648a7b0626) (w 0x2b5c30881c7157e 0x10433c865900a2 0xf4c2df411d89fa 0x2b2453d82b50626)) (q (w 0xeec2e88659080a 0x19d433c866b0cfe 0x1bc19486730ce2 0x4742578051004a) (w 0xcc4185411d89fa 0x1ef434e80ed04e6 0x155c1c280d307b2 0x174441584050f4a))) (q (q (w 0xd7419d82af0776 0xd7419c88a30016 0x4be0028051004a 0x84c02381fd156d) (w 0xbc05e812f0472 0xd7419d802b1146 0x1132015c051004a 0xc2c24c878907ae)) (q (w 0x1dec28d8483063a 0x228c19c802b0f0e 0x47427e8051000a 0xa72015c02506ba) (w 0x24ec01689530736 0x80c0a4816d0062 0xbc05e807f037a 0xc5406440478016)))) (q (q (q (w 0x56422d8a010f8a 0x27541c484dd071e 0x1f5c23c8131055a 0x94c0bd83570872) (w 0x80c0b6802d058e 0x2afc30380bd0082 0x18440e383bd0be6 0x9642e4812d15ae)) (q (w 0x140f083391596 0x14427e8ad90b36 0xbc0158047022e 0x32608e800b004a) (w 0x322097c1b304a5 0x96409782030292 0x11c08b81e11596 0x32608e80250056))) (q (q (w 0x5fa097c35f0671 0x32403d812f0382 0xbc0158047025a 0x872023c11d004a) (w 0x1af2064c1e702b2 0x326064812f8242 0x288c023833f1592 0x104012811d0056)) (q (w 0xaa4529402b8a02 0x2b2419f81c50472 0x248c2ac81df0cb2 0x14400289830052) (w 0x9401581630ffe 0x4765298238808f 0x1dfc3d284050f19 0x13f401682af023a))))) (q (q (q (q (w 0x174402380bd005e 0x58c49185590776 0x9601280510056 0x29406a839700e5) (w 0x13c0dd80790ff6 0x13f4112402b80ee 0x13e16383b6808f 0xc449d802d014a)) (q (w 0x2c64015800902c2 0x140c49380cf020e 0x2c08b8177005e 0x11c11c4009817a) (w 0xc600289a08057 0x6d2004c0090cb1 0x12cc2034047800a 0x258a039c22b04de))) (q (q (w 0x3e50c800f032e 0x4cc09b8a4b0dd1 0x1e627f805480ef 0xde2052c7130081) (w 0xb0206ac4b10966 0x151c041411d855e 0x3f416f82528107 0x3f65138ad3025a)) (q (w 0x14f4000863100a1 0x1cac313894701fe 0x3f434e82670f7a 0x12bc33f87650f4a) (w 0x1a43bb849d04b2 0x189a028c7110aae 0x3e42b240fd8aae 0x1ed42998abb021a)))) (q (q (q (w 0x1d0c12d80fd128e 0x19402f849d00a2 0x155c3b180690eee 0x14638887a30de2) (w 0x3e608680870751 0x39408680a910f5 0x29ea07fc7950aae 0x12e41a685a507a6)) (q (w 0x12743d187630362 0x2afc18b83bd05c6 0x5042ab871103ce 0x19402f85370f2a) (w 0x1d8c02880ff15c2 0x14637887110f46 0xeec2eb80e501f1 0x3fe2ab8ac881f3))) (q (q (w 0x17441e183d709d5 0x20ac1c282fb0fb2 0x11d20b0c5570776 0x74442484250362) (w 0xb243d784470886 0xa6416a81610f0e 0x171c1c2831306a6 0xc2f686150b76)) (q (w 0x20ac0378ae10a56 0x17ec17d85f10776 0xce41728329077a 0x1ee41ae833b055e) (w 0x19402f8acb00a2 0x1e8c37885570ec6 0xe920b0c0ff0e22 0x177431887870152)))))) (q (q (q (q (q (w 0x20407c87950166 0xeec2e8855702c2 0xcec157833905ca 0x20602887b906ba) (w 0xdd42e3805f0005 0x2ce38887630de2 0x13140e680f70f69 0x2cc1eb87bd15ca)) (q (w 0xcd405480ab0716 0x17ec2e88711074a 0xabc19c82e5077a 0x20ac1c281e10676) (w 0xc2a059c5570776 0x4b4250807d009a 0x1ef434e8ae5098a 0xce41dc83d707b2))) (q (q (w 0x165a026c67f06ba 0x251c3da85030baa 0xb243d7804d0f2a 0x155c1c280b30f0e) (w 0xbec2f883bb1056 0x1ee41ae833b055e 0x1cd404081e100a2 0x24f4343404d8e22)) (q (w 0x26ba028c49915ca 0x19fa026c711009a 0x1f602686bf1216 0x196a040c55f0229) (w 0x1afc33f81e51216 0x155c5658711009a 0x94c53280808167 0x3f402686bf0cfe)))) (q (q (q (w 0x214a040c0b304b2 0x1afc33f808115b6 0x172026c0b3009a 0x136026871100fa) (w 0x220a02ec3150929 0x157c33f407d8c4e 0x1d94002800e8103 0x204007c04d0f4a)) (q (w 0x266c4c7824c8103 0x76c0ef81e1004e 0x1343b28abf0b22 0x155c44f8794804f) (w 0x2cc56983ca8167 0x155c00785dd012a 0x9bc25984748167 0x3041e882e50f72))) (q (q (w 0x37c3ca83cb079e 0x9cc565869d03c2 0x2cc3de8a1904b2 0x2541de810d0bf6) (w 0x1343b287a50bba 0x9c0bd87b5014e 0x155c04086bf001e 0xfec0fd87b8812b)) (q (w 0xcfc441877711a2 0x177c2ab804d04de 0x120c43940b3957e 0xf441e682e508ea) (w 0xef42c885fb0166 0x9c0bd87b5157e 0x27ec0f08557001e 0x236a07bc04d012a))))) (q (q (q (q (w 0x20fc21183430566 0x1ddc29585ed042a 0xf5448183d3077e 0x1bc43ca898301ca) (w 0x16e43da87a30ec6 0x143c56540e58776 0xf343de82e508ea 0xec1e880e501ee)) (q (w 0xef408680b30bf6 0x6401489fb03c2 0x1ed4053804d012a 0x1afc007802702f6) (w 0x3c31b85570102 0x62a007c04d0eca 0xe7c0d580390096 0x161c42380f3048e))) (q (q (w 0x30444740278aaa 0xe6144859e8053 0x12e19e80491305 0x25cc1298aa30f69) (w 0xf4428783cd05ca 0x1d0c44f8a7b0f2a 0x164402687bd1212 0x9641de85fb157e)) (q (w 0x16a2040c5571596 0x1e5454687770362 0x94272820b14a6 0x140c29082390e02) (w 0x1cac280802102c6 0x3c413481a50352 0x1343d287a30de2 0x142c2ab8acb04b2)))) (q (q (q (w 0x3e00780810476 0x168c30b8b370f5d 0x1cac0a085390a02 0x1f643d187630de2) (w 0x1a741f1826305f6 0x2042858acb001e 0x155c53d831307a2 0x52c05c400f81fe)) (q (w 0x58c0158239028e 0x82015c007017a 0x19fc01580958a02 0x29ec1e8800f0e56) (w 0x2042ab804d0f4a 0x50454f8a7a801f 0x82040c1eb069e 0x1cac059c16302ca))) (q (q (w 0x3c02681e103ba 0x13605981dc801f 0x2e6263816b03b9 0x146a01cc03915c9) (w 0xd82060c2a10942 0x289421c81af0962 0x85418883bd0be6 0x139c2f140e5883e)) (q (w 0x3de27c800e81e7 0x3f61e983d5107d 0x3fe08980a70325 0x44e14a829113e9) (w 0x2b2a0b0c4cb0a09 0x4663a088070232 0x100a0b2c1af0ac5 0x5b61b6816b89ce))))))))) (q (q (q (q (q (q (q (q (w 0x5c61ee848f0829 0x3a0bac37f001d 0x864007417789fa 0x5fe277800e82f3) (w 0x3a0c5c427001d 0x132c21641a58442 0x6d6270800e8357 0x3a0dbc4cb0445)) (q (w 0xdec00741bb89da 0x6fe2658386837b 0x22020e0c383001d 0x132c49841c58996) (w 0x76e26588228397 0x192a0eec3ed001d 0x132c27941df8996 0x7f626588dc83cb))) (q (q (w 0x2752101c4cb14a9 0x132c1d642058996 0x8864b3800e8433 0xa7a111c4cb0ea9) (w 0x132c1d042258996 0x3be077800e8467 0x3a11bc2cf001d 0x132c1c8423f8a32)) (q (w 0x9362658994848f 0x17120cec4cb0339 0x132c1b9424f8996 0x9a6138800e84c7) (w 0x3a138c4cb136d 0x2d4007428d85ba 0x3e1fb800e816b 0x1d020e3c4cb038d)))) (q (q (q (w 0xf7c1184295900e 0xebc15283848463 0x14842508a1e853b 0x2ac214fc14f0a46) (w 0x1dcc150c3bd083e 0x29d423942a58ee2 0xace1de85fb0b86 0x22f215ac45b1449)) (q (w 0x13d439942c1869a 0x96456542c78e82 0x24603080908593 0x14ac074803f0b11) (w 0x2b2453d82d301fa 0x175c1d980a90156 0x49432340e98776 0x31435342cf930e))) (q (q (w 0x17dc23042dd8df2 0xda41c6840285bf 0xb5616a85c085c7 0xb7a181c36d078d) (w 0x1c5c3908a9f09ce 0xc1e50a815085bf 0x3ec114808f036d 0xc6438d408f84a2)) (q (w 0x2b22186c2cf0453 0x1404062431d865e 0xbf4249434b8082 0x44435b42fd8842) (w 0x10641abc0eb069f 0x150c23e82e502f6 0x9640a48437029e 0xf4421d843d0a3e))))) (q (q (q (q (w 0xd6e3c6873b106a 0x21c1778071133d 0x1f5410389110036 0x41c4e98acb04de) (w 0x1d4437083290222 0x2b643fe814904b2 0xd6c3ce8ad7108e 0xf4439d80f50f1a)) (q (w 0x5340a7827907ea 0x20d421d843d0a3e 0x24441a740718392 0x211c038876f05d6) (w 0x1e341ad879d15ae 0xfd41e8873b01ea 0x147c0a6814f04f2 0x1c641a843b087a))) (q (q (w 0x1c402083570c71 0xfd43c6835b0f3a 0x53c39d827901ea 0x10f428f8259029a) (w 0x20d2038c8350876 0x9cc34a812315a6 0x1c421d843d0a3e 0x3d624282a080e3)) (q (w 0x1dbc49588cf0f19 0x10dc2a182e5123e 0xef42db86f70552 0x5340a4814f00e2) (w 0xd144fb42078f42 0x1e7420f88d505ca 0x2a0c37b87a1040e 0x1c456b85f90aba)))) (q (q (q (w 0xcfc0a68149029e 0x81e281872280e3 0x50c038850112d5 0x5240a6814f067e) (w 0x1c40bb872280e3 0x194a038cac9040e 0x48c09286950c1a 0x5340a4814f020e)) (q (w 0xc4010407180e2 0x49657783a2820f 0x1c7c34483d90bcd 0xab20a1c7290c8e) (w 0x1c441c414980e2 0x4e0388012829b 0xfe20a7c0711025 0x1c44d4420780e2))) (q (q (w 0xaa6038862084f3 0x2642156c0710791 0x1c436d42ef80e2 0xd5e0388a52869f) (w 0x269a0cfc071033d 0x1c4050435b80e2 0x3b603880ec8143 0xd21afc0710ad1)) (q (w 0x1c4077403580e2 0x546038815081df 0x1fea1b8c07115e5 0x1c414b437380e2) (w 0xdd60388a2e852f 0x26d20ecc07103b1 0x1c40fa437980e2 0xb1603882c483eb)))))) (q (q (q (q (q (w 0x104a1bdc071144d 0x1c4022437f80e2 0xe0e0388a34808b 0xa2041c0710105) (w 0x1c4015402980e2 0xe603880388057 0x251a038c071060d 0xb5c19a4297852e)) (q (w 0xa1e3a482870516 0x1c5a041c18b0105 0x912143c2870a06 0x2ab2122c163066e) (w 0x25940a8428b84d6 0xc1e0cc8a8d13b2 0xe9a19bc35d0c61 0xc7c03d43878952))) (q (q (w 0x6bc0f3836080f7 0x2afc2c88662863f 0x1c941a28158871b 0xe3e394871b03ce) (w 0x24ba1c8c45d0a11 0x49c1ff41e983d2 0x4dc59086e4872f 0x7a41bf41378262)) (q (w 0xdfe0fc84c683d3 0x11b21cdc3d10709 0xa543a08119039a 0xa5618e80e08233) (w 0x8218ec5030e51 0xe863948501000e 0x1021d6c41f0f65 0x30c39443af90c2)))) (q (q (q (w 0x24cc52540c3822a 0x14c1a943b785d6 0xa1c00143bf80c2 0xf0e14385348007) (w 0x176a1e3c2870a6d 0xa1c2d043c9850e 0xf7e14385a287bb 0x16921f6c287107d)) (q (w 0xa1c14d43f3850e 0xfde143852a8537 0x240a1fcc2870a5d 0xa1c02143fb850e) (w 0x101e14388fe8087 0x21220c4c2870311 0xa1c300440d850e 0x10561438a9e8827))) (q (q (w 0x2aea20cc28715c1 0xa1c1f34423850e 0x109614384a687cf 0x125a02bc28700ad) (w 0xa1c31a4427850e 0x10be143899e885b 0x1672160c2870581 0xa1c4ae4437850e)) (q (w 0x20614380808877 0x3f221ec2871625 0xa1c07440fd850e 0xa1e081862881d3) (w 0xc06180801104f1 0x191a222c0dd08d9 0x1eea0f7cacb03de 0x5d41e5444789ea))))) (q (q (q (q (w 0x11461fb83ec82eb 0x12a222ec1210d81 0x2a5222fc2d30626 0x99429944699302) (w 0x272408c446b9596 0x55c2b0856e8233 0xfdc2de83be82af 0xf4c1ea80fd0536)) (q (w 0xefe1fb85328537 0x1c621eac1210d51 0x140441b447d8a02 0x39607282a0891f) (w 0x124e09d866d0e8d 0x4ec24780210e31 0x66e0cd847e891f 0x1d1223fc3d90c75))) (q (q (w 0x125e1e883d7125e 0x9d613a8207053d 0x10214fc1ff081d 0x12860f0894f108a) (w 0x1532253c3f701f9 0x140c16743f987f2 0x12ae1b983388953 0x102258c9710081)) (q (w 0x75c02044b99302 0x132e29c83f283af 0x1a6226bc1fb0081 0x89c10881230c1a) (w 0x7400f83ee8247 0x63e0c78040803b 0x1282108c9d90081 0x96c55944a187be)))) (q (q (q (w 0xc1e183804089b7 0x15da17ac2f50a11 0xfda074c90701d2 0xc4c1c34187830e) (w 0x1744169801f0076 0xeec070810d14f6 0xecc36e878b1592 0x1db436a845e870f)) (q (w 0x7c14a8a7b1592 0x17441d3810d0076 0xeec2e883a50776 0xc0c2b380fc803f) (w 0x2b242e8840505a6 0x1aca01dc3bb14f6 0x1ac435c86af127e 0x7c4f680e0852b))) (q (q (w 0xd0c048854a803f 0x2ac2e785b7078a 0xbec1de8a7b1592 0x1622048c2b70326) (w 0xeec2eb844112fa 0x1ce4365809081c3 0x1e7c04843038e66 0x17c409b84f50f5a)) (q (w 0x1bd4074413785f6 0x1cc36043b381a6 0xc0c35443c59422 0xec3c7430380aa) (w 0x1dc427a87ac88bf 0x1e4437480e889bb 0x1bb4074879289c3 0x104419382b489d7))))))) (q (q (q (q (q (q (w 0xb8c16a83df09d6 0xbec2f884e1083e 0xb5653d8ac90626 0x11aa171c34d1591) (w 0xac438f43279202 0x71c01d42b18e4e 0x13b638e8ad70c22 0x1092277c1bb069d)) (q (w 0x2782279c7250e42 0x1c7a038c1f900e2 0xe7a08dc6890236 0x46a196c26f065a) (w 0x51c10044f98a02 0xe4504819f03ca 0x4fa0cfc49903fa 0x1e209fca4d0c16))) (q (q (w 0x191409f83d1061e 0x1e20f2c49903d2 0xca458a81e50c66 0x13e42808ad7108e) (w 0xcb41eb872c80f3 0x2b5c42380790c7e 0x1e6280871f0a02 0x12f40b6858f05f9)) (q (w 0x89c17381e508ba 0xdb4075849b0752 0x12a408f821f07aa 0xca4257843f00f2) (w 0x20f4423858709f2 0x1e6294810315ae 0xfb417580f907ed 0x5b603087210e4e)))) (q (q (q (w 0x150419683d30812 0xeec03380771056 0x1e603c80f680cf 0x13b20f2c0e900a9) (w 0x1e4100c43f09fe 0x2c0c22940798a02 0x166c113c3f70786 0xd5432385e900a6)) (q (w 0x2ac288833f06ba 0x156c39086c70152 0x103a173c36d01d6 0x1e407b42fd83f2) (w 0x24243ed850880f3 0x131426081e108b2 0x235c284430f89ce 0x18ac2cd87d91212))) (q (q (w 0xc3c24185130c5a 0x1c7a187c4e704be 0x89203cc0790a02 0x1e209fc499027e) (w 0xbcc07c40798242 0x13d403c8728865b 0xeaa03cc5010e36 0xca410043ab86a2)) (q (w 0x140438f850100f2 0xf4c1ef40798242 0x1e407b42018282 0x10c421984b680f3) (w 0xf560c18ab28787 0x2a41f98aaf0859 0x13ec22083d3069a 0x1b1c3938a7b1592))))) (q (q (q (q (w 0xe8a075c0eb0e42 0x10da1d1c34107ca 0xe4c17743ed8a72 0xe414481490052) (w 0x14044b740298466 0xbbe115872c8513 0xf2a207c5010e29 0x5340a4888f0726)) (q (w 0x21a411984990656 0x162c20482de88a7 0x166441e87d91056 0x40222cc5930b2a) (w 0x116448481f1035e 0x1b1c396825f09ce 0x114c034843f0e42 0x1404144806f081e))) (q (q (w 0x140438d8079095e 0x1bc280831880df 0x21c27488e280df 0x108c1fb83f3021a) (w 0x96c30885330a72 0xd241a6806500be 0x406564849d15ae 0x3dc03785010e35)) (q (w 0xa26266872c80df 0x1bc18ccad31295 0x12640e5406f80f2 0x1be090806e8693) (w 0x1c6a207c12115a5 0x1545648335065e 0x1e41e5836509fe 0x14041dd85d1081e)))) (q (q (q (w 0x10c421988e8865f 0xf840d78412881f 0xcbe090832e8827 0x1182218c501059d) (w 0x13942fa827505a2 0x14842b0868912d6 0x96412d825d03fa 0x7f63638b01095e)) (q (w 0x131c25181a312d9 0x7f456581e1098a 0x186c180843f05fa 0x11d217ec105157e) (w 0xf3456582e5063e 0x164323855103fa 0x142c17e804114f2 0xe141e88313087e))) (q (q (w 0x41455f861b0bbe 0x1c9c3638ac9067e 0xb7e55582de85fb 0xe1417e872d09ce) (w 0x177c257843f1592 0x140438a8abf0c36 0x1bc03c8ad70bf2 0xda419a406f865e)) (q (w 0x2c0419d83c9055e 0xe1418b833f069a 0x2afc30d85df1592 0x123417ec3bb0ba2) (w 0xb141c482c11212 0x186c58085910772 0x2b2419f8105157e 0x1b1c39483ab0c8e)))))) (q (q (q (q (q (w 0x1542808715157e 0xcbc03c806f09fe 0x1bb2037c0f70242 0x25aa03cc13103a6) (w 0x148c29084a302fe 0x1a240dd8378820b 0x4c612c825d0a42 0x1cca0bfc0f30e59)) (q (w 0x18e20ddc7370492 0x1a62124c0690c5e 0x102162c79108fe 0xb14124832f820e) (w 0xeec2eb81bb050e 0xa9208dc11b00de 0x40c00f41bb8566 0xb4c04e84a6803f))) (q (q (w 0x1744202836d00be 0x29ec17d86130776 0x2443b5409d9592 0x10404e86dd0f1e) (w 0x9dc09c8238854b 0x140d182a502c6 0x29ec1e88a4d0042 0x29c17d8613038e)) (q (w 0x15400f80a90156 0x140c03781c503d2 0x1c6c31f8066803f 0x17e408d801f0e3e) (w 0x7a41dd8ad70bae 0x11a200fc06f038a 0x19e39987150166 0x7ec56585ab0c5d)))) (q (q (q (w 0x89424c838303c2 0x225208dc06f038a 0xfd41a4888f0726 0x111208dc11b04ef) (w 0x9dc34442a584ba 0x5ec033811b054a 0x1bc0e282251116 0x140c1814067803e)) (q (w 0x46e08187150e7a 0x40c3b989c70491 0x1bc083424980d2 0x19c08d82490082) (w 0x225c150427780de 0x1dcc3b88183083e 0xd9417d861300d2 0x96456a42b38796))) (q (q (w 0xe4c13a852106ea 0x293428181db0546 0x102151c3f50796 0x9dc1fa82a30566) (w 0x8cc033811b10d2 0x7c213bc06f003e 0x123415281a700b6 0x1c8438d86890492)) (q (w 0x90421641f18d8e 0x147412c84830542 0x134c10684e50a42 0xfd41e5836509b2) (w 0x1b1c393868503e2 0x46c13b87250e42 0x7c03382fb0c26 0x143200fc4af00de))))) (q (q (q (q (w 0x1540a8836d092e 0xe74010850305da 0xbfc39b82e5044a 0x1bc38a81c5103a) (w 0xa1c14e4067803e 0x24bc13a825907a2 0xbb445181510662 0x1fd4112839d0042)) (q (w 0x71440e82ff0932 0xf6412e852c83e3 0x24bc038896a8483 0x81a038c1c5073a) (w 0x12643fa807112aa 0x1c4173805480e3 0x89438f82410d12 0xbfc172888b02f6))) (q (q (w 0x19c0f881c5103a 0x146a033c01f00de 0xd7445183390636 0xc402080590c92) (w 0x17e438a873f0042 0x7c037867715ae 0x3e4213407180ce 0x13ec00d821508e2)) (q (w 0x906313833883e3 0x1445180ed0616 0x19c00f806f0042 0x906172824081db) (w 0x2b5c22085f903e2 0x1c7c31f87270d0a 0x12bc285806f01da 0x3b60388067003e)))) (q (q (q (w 0x53415787530669 0xcdc451833b00aa 0x10402c865706ba 0x21a439380210062) (w 0xcea0f8c3bb0ba2 0x926155834f06be 0xafa13bc20d07f1 0x60419a82990486)) (q (w 0x14cc2d6836507d6 0x108c20383cb0bb2 0x3761e883b901ba 0xd84299818708e9) (w 0x2a406e842d04b6 0xc4c58083250156 0x92402a8ac9070a 0xca4257850b07b6))) (q (q (w 0x2afc30d85df10d2 0x9040f883bb0ba2 0x3b40378ad70bf2 0x7e00f806700e2) (w 0x19e365873903c9 0x1cdc03385030e29 0x13d436a80e880e3 0x71c564828509d6)) (q (w 0x37617d861300aa 0x7c06e85030619 0x38605480e081bb 0xb04345848d0791) (w 0x116c27482e50f8e 0x117c3f08339069a 0xe1419f831309d6 0x140c02a81c71592)))))))) (q (q (q (q (q (q (q (w 0x175c55f861b0bbe 0xbec30985f10776 0xe4415e40ed8652 0xf041e984d1099e) (w 0xfc01e89110752 0xeec2eb8abf0c36 0xbca01ec2fb0be2 0x1b407c85450ae2)) (q (w 0x96c24a406d885e 0xf4036838d1402 0x11041d5801b01c2 0x18fc394845b09f6) (w 0x1c9439086c70e3e 0x3b40378abf0c0e 0x142c06e832900de 0xf6038846f003e))) (q (q (w 0x12d2036c01f058d 0x120c55f86070e1e 0x116c03682ff08f6 0xf40e287410e7a) (w 0x152036c06f003e 0x1dd418e8071826e 0xac33740e180de 0x140c038838507a2)) (q (w 0x1b54080402b8042 0x1c656483450eda 0xac076c4f50e35 0x7c07080710082) (w 0x1bc0368abf0bbe 0x1cda015c03d0632 0x122416a403d80ce 0xf404e8a0f0f26)))) (q (q (q (w 0xe1c27080a9083e 0x10402a81c708be 0x400c80310a06 0x2b5c2fc82fb0c26) (w 0xca4037801f0056 0x3e4217403d81ba 0x260c19e803705ca 0x9da01bc3290392)) (q (w 0x104084805f01d6 0x243400e82af006e 0x1b1c38f868509f6 0xbec2f887270e4a) (w 0x1ca41d58ad90a7e 0x2afc06e803d0e2a 0x7600f806f0056 0x1c01bc503048d))) (q (q (w 0x1bc0158001000a 0x55a01ec01d003e 0x16d448681ed0046 0x1c8434282b5068a) (w 0x116c3e387270e36 0x1ca439282fb0be2 0x7c015803d071e 0xbc410a402380de)) (q (w 0xad424e805f03a2 0x1d0439e86771402 0x2afc30386cb0e7e 0xf603782fb0be2) (w 0x107c1fa89150429 0x1eb43d981191636 0x1e6437283d480cf 0x8341e0406d8f56))))) (q (q (q (q (w 0x180c21183f7035a 0x1f1c21985390a66 0x17c036845b1402 0x12740f3825b062e) (w 0xc4020803d00ce 0x181c2c880010032 0x15ec17d85f1157e 0xee4037810315b2)) (q (w 0xabc321403d8652 0x19e3928685121a 0x1ca403782fb0be2 0x7c0158023007a) (w 0x7ec026401d803a 0x1bc08d401f8082 0x26041a3865c8047 0x144a015c5290166))) (q (q (w 0x97c11585150826 0x102401584e70746 0x18942ef84af08de 0xf940b2402b957e) (w 0x8ac28a803d8a26 0x1b543bc88ad04be 0x1894257846f0056 0x1b1c0b2402b957e)) (q (w 0x139c1d1825f0a26 0xac38d82ef0e5a 0x18942ef84af0046 0x8e237801d157e) (w 0x1d1444f83190e6d 0x154281872c8057 0x177c3cb87a70766 0x1b742b1406d957e)))) (q (q (q (w 0x144c1fe83e5035e 0x139c12f822b14f6 0xc6455f862500da 0x12bc00e846f0056) (w 0x139c20840238046 0xae3a087450e7a 0x13d43bc857d00d9 0x1e4a036c1c50f76)) (q (w 0x97c117878f0822 0x2b22038c06f09ce 0x8ac31285130966 0x7142be80e1157e) (w 0x1b403884e704be 0x74011806f0056 0x122c04083528047 0x10dc235844d04de))) (q (q (w 0x16142bf85a7082a 0x23410785810b06 0x186c309839109aa 0x2afc17d84af1056) (w 0xac27383bb0806 0x1cfc3a2873d0cee 0x1de2015c7390d96 0x1974172806911ea)) (q (w 0x1045a08059042a 0x1ec43db841f020e 0x1bc00e80230e5a 0x29ec312803c80db) (w 0x1ba412f8abf0456 0x38c09a83be807b 0x10431c842b01ce 0x10cc0d7803d009a)))))) (q (q (q (q (q (w 0x8ac31281e10a26 0x12bc0108019157e 0xe44265404d84be 0x98439287210d8e) (w 0x186c31283e507c2 0x139c55f8a7b007a 0x12bc03684e7009a 0x1bc00e80230056)) (q (w 0xbc05e802c807b 0xabc39680210d02 0xad4486865d02a6 0x1edc3dd841f0756) (w 0xbec2f88abf0f62 0x1b606a87b2809b 0x3cc3d683911655 0xf941f081af00da))) (q (q (w 0x8ac2738a7b0a26 0x186c312804d04be 0x1bc015803d157e 0x17200ec023003a) (w 0x9f44ff84bb0362 0xf4c1ee402388b6 0xf61e884168057 0x13600e81770c7d)) (q (w 0x17600e81770e29 0x42c1b283a700a9 0xe141e883cb02ea 0xeec2e88abf0bbe) (w 0x5da026c04d003a 0x212c0a4406d803a 0xcfc28d407186e6 0x20601083551146)))) (q (q (q (w 0xdba04ec2db0a35 0xadc03084410812 0x1c9439086c70e36 0x177c43e80550e3e) (w 0xeec00d85d1157e 0x1bc00e8177021a 0x376029822681ab 0x27624c809d1035)) (q (w 0xd5446682d10535 0x274060830b070a 0x191c1ae83390676 0x2a439086c701ba) (w 0x35443e80550e3e 0x4342c885df0036 0x1bc2578177157e 0x13cc39440c1803a))) (q (q (w 0x174060801d01ab 0x306037806d009a 0x306060806d0e59 0x1142018c0310081) (w 0x15ac03084090716 0x412070c3850e36 0x10b412c8131163a 0xc4c07089470e4e)) (q (w 0x2b241c2833f07a2 0x1c8436380dd0c8e 0x177c43e80550152 0x21a41dd801b0ba2) (w 0x43455f85910e2a 0x74060806d009a 0x1b400e80d500de 0x6e036872d00de))))) (q (q (q (q (w 0x11aa036c70f06a9 0x17c20c83f7129e 0x10d4219851280df 0x43404280a28183) (w 0x3040268ac508da 0x97c1158abf0c4a 0x6e00e801b00ba 0x6a00ec177059d)) (q (w 0x248c0a8401b8242 0x6cc01c404d8322 0xe6094888b167e 0x1761aa80d30509) (w 0xc92051c35d0171 0xaec56440c1814e 0x138c02e844681a7 0x119c0a4405d870a))) (q (q (w 0x27604e833a81ab 0x10206ec15b0081 0x58c02040e18332 0x39e0b3804081c7) (w 0x682075c1f90081 0x65c02041018392 0x4160af80408207 0x102083c1f70081)) (q (w 0x22e4020410983aa 0x46644e80408217 0x10208dc9750081 0x7241b1412983be) (w 0x4d64cb80408263 0x10209bc9fd0081 0x1ffc0204157930a 0x57e0e4822482b7)))) (q (q (q (w 0x10201cc1c90071 0x3bc0204035806a 0x58e0e4887081df 0x1020b2c1c9046d) (w 0x544020416793f2 0x5d6386804082a3 0x102062c0c50081 0x145c0204145828a)) (q (w 0x61e17680408303 0x1020c8c1d90081 0x7d402040cd819a 0x6660f98040832f) (w 0x102028c1c900a1 0x12b40204047808e 0x44e08980408343 0x10205cc0b90081))) (q (q (w 0x2cc02041af851a 0x6c617c80408167 0x1020d9c8190081 0xdfc02041d5848a) (w 0x66e0cd804083b3 0x4fa041c1c90105 0x28c020413f8392 0x10602680408147)) (q (w 0x47a026c1c9033d 0x67e27a811f8952 0xab415785cb09ed 0x1b43e688890bbe) (w 0x54c2c641c985fe 0x28e26b80a283bf 0x452095c12b1371 0x13d43b940c18182))))))) (q (q (w 0xeb43d641e58f66 0x1b7406386d483db 0x4cc03c41f18266 0xe5404d81be80f3) (w 0x3ee1fa889501f6 0x4ce22e8adb0d3d 0x2b2a0dfc3e714f5 0x5cc30381e10046)) (w 0x1a8435a8001157e 0x6c35386bd0d72 0x3e7 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131956831871110),(1,1805962143481282566),(4,113811735502881),(7,1139527816330846322),(9,98967590600851),(11,107212048482320),(13,1523743),(14,933921),(15,132503433257006),(16,15436537990),(17,911161349783889534680591474722),(18,963884132261617799),(19,4649849668905177246855952763819621033412083729),(20,76473450479735145279914099),(21,14647165205621519253576),(24,1053944579668107310),(26,72845861012834956428271662),(27,70730241049202229855207539),(28,9335137998015013797935),(29,34760380900121621876555808),(30,121504424419388),(32,1058446529826791470),(33,2332739578539273610330219106025504),(34,1085484072321990850),(35,1035930730847363118),(37,1053962173465280683),(38,5132046387855723342474366119993391),(39,8006850814872328396935),(40,76473450479735695974989871),(42,14362820694),(43,2170445636063934488356869393055761),(46,12987642866953648455712),(51,886435798775214351727029264416),(54,1585396276149215264),(55,309515234700982517364443725830),(56,7933054828629255012497),(57,563012082002780192),(58,76473450479738995181224081),(59,1630431714076123171),(60,166042362306595),(61,7674768884199026991240),(62,113809588019232),(64,106394364519706865167687712),(65,71032915284523648157630511),(71,66497856896849516015362163),(72,284757342565233211270530072607),(73,103366643671187),(74,1499270),(76,7933045805483658739859),(78,9335137998015282413775),(79,7859114700256647995528),(80,76473450457213299792085186),(81,1085481321864765486),(82,11811536939),(87,981897978934591520),(89,12282290222),(90,1139531664151781490),(91,12215115911),(92,8892267506062165671982),(95,7932973744041330139274),(96,120407194263584),(97,131952066846832),(98,12215115822),(99,109412029908202684592807978),(100,8855473070161667678241),(101,14429708423),(102,8670902060382340440110),(103,10604478497),(105,1080977170870042654),(106,8892380098803105546409),(107,12282224775),(108,76473450416684750496833712),(110,100616656707630),(112,129205167022126),(113,100616522227758),(114,307043890308155357140560953378),(115,127004801294382),(116,34760307072610727811612703),(117,132503030800430),(118,113261912399904),(119,846779545558073390),(121,563013182924087356),(122,4612203994514123972650),(123,1892466),(124,409868250168680467),(125,626463856463079548295373332595),(126,1747451637243011144),(127,720663358466613327),(128,1053936882281431087),(129,102815813951534),(130,127004935774254),(131,97318121644078),(132,97318256042030),(133,129203757473838),(134,17594266632214),(137,129205704024110),(140,11409891374),(141,1085495618804785198),(142,675614719956541479),(143,704545),(145,15704342561),(146,106394770266964405961097232),(148,842273195205484590),(149,64684246689392452439253131),(151,131951999451169),(152,9335106446426121519151),(153,1134991227058659356),(154,1139543212312338478),(155,8892141388778313203742),(156,1139531664017686696),(157,873792345753075846),(158,873796743799586950),(159,5132046387855317478064952374616111),(160,222108060057634),(161,106394327545127532753977376),(162,1080966727187955758),(164,116561924391106),(166,1139532216458084546),(167,1085497266998477000),(168,98967590600750),(171,71032730812578761746235438),(172,62129319837744),(173,129205166981166),(174,96768365748270),(175,76473450479738993033240623),(176,126458199982195),(177,1053945129088401455),(178,70729318626405411640459311),(179,127005405274158),(180,120960977658003),(181,68727195058258),(182,318534537220809780375818313398136412037126),(183,1657386792527921199),(184,563013732679770189),(185,100617126207534),(186,129205167079470),(187,1499250),(188,102816485367922),(191,9297978731511298220092),(192,132506654679086),(194,13356005721448724906026),(195,132502493650990),(196,17531121683048928624328710),(197,129208120270962),(198,747805852612901954708832616486),(199,102815948431406),(200,72844680538322124657705006),(201,56630687948822),(202,1085496717980688557),(203,1085466478256726062),(204,6641625090540632915998),(205,1062978719373680686),(206,1058448728984215667),(207,7584006223),(208,9298240006267967332398),(209,1053944578930204810),(210,7158178972145177116786),(213,15705333875),(214,7383589410300383433029353218596896),(215,76471716269585345580777518),(216,7158178967747667476526),(217,132503701921838),(218,15235178610),(219,819754100241612915),(221,579425459663894030720105799722),(222,120410819158130),(223,1837523628380651549),(224,120410684416114),(225,1135037413930401981),(226,15436898419),(227,1666451723256750181),(228,76473229046742069656870944),(229,1139540462862499955),(233,1360149213027319846),(234,71032730817071915744944174),(235,96768433111086),(236,1085495067505139758),(237,579422437386274564424498511987),(238,139102919499890),(239,11408883751),(242,1080992567254663200),(244,9335137998015014060238),(246,8855491124144945102947),(247,819734304602423328),(248,109415830383344830013825059),(249,594280738954510805467037810720),(254,511826721573063613750351754788215342997563),(256,30226576994632791709024290),(257,1135039055345377392),(258,1139540460714754163),(259,1139532215182966941),(260,13577735994431354273839),(263,168229171781650),(264,12550774830),(266,58830449360938),(268,76473413581726354863652979),(270,126454441230369),(271,119857371365409),(272,120960977100914),(273,916151800253308249208303517746),(276,131955221250080),(277,68723436552224),(280,4612167953620597448730),(281,1139543211574403187),(282,12618554831199376433222),(287,102816619511922),(288,13892149280),(289,517972787932512298),(291,70730241085243671257890931),(294,1103481976277581939),(295,842273197286113395),(305,70730646661362233630933022),(308,8338914725096383201394),(311,6174670880),(312,986405979695497331),(314,9335137978771412787357),(316,120410416431298),(317,1135009922515615900),(320,563012079788089376),(324,9297978731509888548896),(325,102816485187731),(330,69521278372140895469199390),(331,9335137998014544208066),(335,1085494517749325969),(336,517973337956999210),(339,121510666248348),(340,98968060395688),(341,1139531116678127810),(344,579421831557904821954267439135),(346,13208386732862775025702),(348,1085489020795371696),(349,1080977170870444062),(353,113260301500449),(356,12683968544),(359,1490977),(363,343),(364,9298244509318174343337),(366,12214190110),(367,7626636658930539983382028734931025),(368,131957033410728),(369,7583899680),(372,14020088509202183315548),(378,930965972523904870228846567458),(381,420),(382,4198765831846425235518301571121180),(384,14698537099),(386,8892258482369363951663),(387,15772114990),(388,1053955576194228362),(390,16107815094),(391,8892267460977691680800),(396,129207314800672),(399,4575283464424082759714),(400,9335115465721481019580),(401,1085493967993765997),(402,120402361974806),(403,14315236406130769149984),(405,1085497268072161425),(406,6693457639999320171120349900070922),(407,1053968769125638190),(408,76473450479741192996667580),(410,188022327492678),(419,5301862417),(421,15503450158),(423,1085484072456282306),(427,842273747646120104),(428,13577366650333239574575),(429,98967590625448),(431,9335038907827156017351),(440,102816418201768),(441,954878033860771985),(445,129207314800834),(450,23623073824),(454,1080963970153963552),(455,1080990368232030255),(459,7140032164530808098789581640097824),(460,132506990485703),(461,23624130592),(463,1558296054712582170),(464,16107331696),(466,188022327394326),(469,226506978885649),(471,11140472878),(472,120410953302175),(475,7383693401798483610300884095459404),(477,428),(478,424),(481,202317723639856),(482,76170370127768642862186526),(483,1841990940500246534),(495,1824012830304206920),(499,1837523629790265373),(502,106390084262509191161462816),(503,517972787932479526),(504,1053962723153600659),(505,1837523629186318408),(507,1751918947952836614),(509,14942272545964605792262),(511,106394770212927811797835808),(512,7158160953350030549130),(513,63779392733266),(516,193519348686880),(517,188022327468039),(518,31133529415584817518624778),(519,202317723639887),(522,1824026575273435208),(524,1823983689890258962),(525,193528072994848),(528,194620672491619),(530,4575306002766809038880),(532,15705358563),(536,1892385),(540,26391433527334),(541,2140052014824209596422),(542,4612136429522247983138),(554,102816619511975),(558,138549069316129),(561,119858982264864),(562,720662261974933565),(574,1892547),(582,3959816221),(583,94018043199622),(584,132503030833198),(585,770195809891303502),(590,62126433886240),(591,14697603155),(592,571983610195820215185021739042),(594,1080994218401956027),(596,1761313),(597,954876934013599889),(600,132502560841774),(604,132502292406318),(609,12987642854858214735904),(612,508963937866612768),(614,563013181514416160),(619,132503030603822),(621,6125540270296214944489640691056674),(622,1080990368231374880),(623,132506990739537),(631,76473598080703836034973810),(633,8486321997215947431968),(634,7583948832),(658,11812519982),(664,113262785183791),(668,224856839127074),(669,127007553347719),(672,1585317101915709472),(676,3318031),(677,1540287703248683087),(680,1085494517682217105),(693,12618608887593540706386),(694,3689610048812018393098),(698,63779392602162),(700,3481903),(701,3547439),(702,9298240006267967594703),(703,3186995),(709,1711436585595797564),(710,11409866798),(717,3547457),(727,53199119357155449502834823),(730,62129386946608),(744,3514711),(745,108203104115611853010952271),(747,3514715),(754,12987070839973460172832),(757,1080944184179867760),(760,3449191),(761,3481959),(764,3416427),(765,3481963),(766,14831714336),(772,596758434119240261596547211430),(774,10671595665),(775,3039553),(777,3449203),(780,3948067152569081397327),(782,1540294300586926102),(783,1085485721589465289),(785,16443400371),(787,1712160),(798,1053969871657287846),(806,131955220938833),(818,7261682063566961941832633420562511),(834,1053968768856645731),(838,481935743771099215),(872,120410483581133),(875,927821796849270862),(879,981864992377716826),(897,6107168797),(900,851283146124795995),(920,120960977592525),(1003,129206509478033),(1008,206715971575911),(1013,1080950781651853342),(1019,13892149319),(1024,13893156945),(1027,1080949679992578107),(1031,87971601784967),(1040,139100771729565),(1042,819742553624731734),(1045,3514721),(1048,1134987379708313724),(1049,139102919450829),(1051,100065357152390),(1062,1035945575462789254),(1068,8633787858466026315806),(1071,76171219020333934464827560),(1074,113261912768559),(1075,7933032288087505436807),(1079,1302561),(1083,138553096323104),(1084,1134993975368638494),(1086,1761394),(1090,1666400589322010674),(1093,1139543212648317098),(1095,1139544862318485724),(1098,139102919475357),(1103,8389353504),(1105,132505044328583),(1110,1135020363647705166),(1113,131951059410991),(1121,100065222189087),(1122,130305953980587),(1123,1053962723422486666),(1138,87421443293329),(1139,12550750269),(1141,3689623566208104488970),(1150,9298240006267967471818),(1157,10671562897),(1158,1612350795918622790),(1171,100616052662407),(1175,1139543212648267957),(1180,1612416773058781222),(1188,9335115471769533120691),(1189,129207382008015),(1190,128108608487631),(1191,1819509228327788578),(1195,1135039612953682121),(1196,132505044304017),(1202,12550840490),(1204,120960977641619),(1205,100067639132328),(1207,113261912653855),(1211,10671562899),(1217,1053962173465280650),(1222,113261912653871),(1229,873796744135131270),(1241,139102919409821),(1244,963870386017198219),(1250,113260302041135),(1261,986399381686542483),(1263,138553096110173),(1267,100065222451247),(1273,9335151511563211866284),(1281,8892141388778314014750),(1282,139100771664029),(1284,1139544862318485692),(1287,13355929156955920621615),(1288,1135026963468754974),(1291,1053962173465305226),(1293,10604380193),(1297,87421443252359),(1298,13208386729564038815782),(1300,1135020365459718225),(1302,9298212923639857995875),(1308,70730646931632093517660294),(1309,100615917846558),(1310,1842027227269840925),(1313,114363102445643),(1330,114363102224523),(1334,139100771754162),(1337,927840490828922958),(1340,1053944579600277547),(1341,753696),(1342,8043483057952845250653),(1347,1630433370859986986),(1349,1085495067438088337),(1352,1441214007192444960),(1353,10671562887),(1356,981871590654828571),(1360,1139543211641364653),(1369,747746615026334872448526532642),(1375,413),(1376,321),(1377,8634058125025498710151),(1380,655392),(1381,4026925088),(1383,32438814507037),(1385,1810464),(1386,11878760480),(1387,416),(1388,432),(1389,10671595673),(1395,11806735941475158581280),(1398,1080977170870698031),(1399,1135026962529230864),(1420,6678442016945168629896),(1422,1085481323140030609),(1423,10604445729),(1431,9298244509318241558704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x314066c0cd0229 0x7ce237850b03e6 0x7d635e83c50d51 0x1cb438f83d700e5) (w 0x7d406687150e52 0x71400d81f30afa 0x6c19786a680e7 0x17c4033872883e7)) (q (w 0x2033c07305f6 0x1cc03380318062 0x6c0bb86a680cf 0x5dc062407380ce) (w 0x1a9a033c06700e6 0x19c039c01b0a02 0x2033c0670696 0x10c403382cf0012))) (q (q (w 0x6c16e406780ce 0x1a0c54c802683eb 0x1acc12c83d10bc2 0xcc4497808104ea) (w 0x11bc19484990392 0x5cc09b88a30d5a 0x2cc01084b90c82 0x227c1bd86b2804f)) (q (w 0x140c02a80270d82 0x1ab435481f500ce 0x7d406681f30036 0x7d428081f5065e) (w 0x260048020804f 0x14040138067859e 0x8a013c027059e 0xe34040cabf0c0e)))) (q (q (q (w 0x1ca43928281019b 0x1c543638721059e 0x127209bc46f004e 0x1ad435c82810102) (w 0x6c35e86a90d42 0x20406b80008103 0x2409b802708de 0x90c2794081826e)) (q (w 0x15241d5806b007e 0x2afc0aa825b0282 0xe3414081e70872 0x1ca453c87250e4e) (w 0x1c543638721059e 0x204013801b0652 0x36c1c4804e807f 0x219c09683f3005a))) (q (q (w 0x1fac171802f017a 0x14e40a984870002 0x10e4303816f0d06 0x564567825b0cbe) (w 0x12740c18abf08b6 0x1ad435d86b903ce 0x6c35e86a90d42 0xb601f8081004e)) (q (w 0xfa027c001007d 0x24016804f01ae 0x274508402d807e 0x2b241c2806d067e) (w 0x6c01683bb1056 0xb941918474807f 0x228c564833f0672 0xb40108ad70bf2))))) (q (q (q (q (w 0xfc35d81830d4e 0xb600d86a9004e 0xfe08781270ccd 0x97457388e50ccd) (w 0x164438a803f0d12 0x209201fc027157e 0xcec1578667074a 0xeec2e88ac9067e)) (q (w 0xfe016803f014e 0xfc01680d70042 0xc540d6402d80ce 0x1354283816f0b6a) (w 0x8f42f786030842 0x15ec3098ab30a72 0xbec12d85910c0e 0x79c24e8abf15b2))) (q (q (w 0x13e12f84cc807f 0x2b6424e857b09b5 0x1404016406783ce 0x1b1c01f871480d7) (w 0xc4c10040818e42 0xb8c5648a7b02fa 0x204041871f00ce 0x1b1c38a846f087e)) (q (w 0xb439480270e42 0xf44027408180d6 0x1c5414b894b0e5a 0x183c573404f8e32) (w 0x13942a8825909a6 0x223c09f804d083a 0x1cb41e886890072 0x227c021836d07b2)))) (q (q (q (w 0x13fc02a804f0e3e 0x11bc21f80270652 0x10e01687190d8e 0x62c041803910ed) (w 0x20401680270086 0x72a01cc02d0a02 0x20dc4b483cd150e 0xc3c38f872d0602)) (q (w 0x17e419f803b0a76 0x2b2402a872907a2 0x13fc0338a7b15ae 0x1b1c38a843f0652) (w 0x3dc013802d0e42 0x9c53c8727005a 0xb4218806b0072 0x9c00d80d2804f))) (q (q (w 0xe6013830c805b 0xee3268a230cdd 0x9c2808ac90002 0x10e27a802d0072) (w 0x19f2018c5010061 0x2b24326804d9446 0x30c059810b0bd6 0x9c01c80310086)) (q (w 0xec5644031805a 0xe4000802d004e 0x60c01f403b89ea 0x1ccc36a876d00ce) (w 0xec21f84f5004e 0xf8c25040318062 0x1834403869b1596 0x19341a0804d0002)))))) (q (q (q (q (q (w 0x177c2048ac9070a 0x1e7c3768039157e 0x9c3ba802d0e82 0x5dc01c402d8062) (w 0x9c4c6402d805a 0x1040d181d68063 0x140cc80b30b5e 0xb3c05e802f1632)) (q (w 0xaec00080c9022e 0xb3c58f80cf1436 0xe600d8027005a 0xe601c84310059) (w 0xe408b89270001 0xb3c280802d059e 0x10544a7402d805a 0xe6115825f0b16))) (q (q (w 0x2c64501862700fd 0xb4010802f017a 0x197c039801b0d4e 0x4b432f403b8036) (w 0x1aba01dc01b0076 0xfe3208027068e 0xfa01dc01b0076 0x6c01686a7003e)) (q (w 0x14e420481be807f 0xeec565882b03c6 0x1aa412e86b50d42 0x1a0c013801b0d5e) (w 0xee00d803f0076 0x286a01fc53907cd 0x6c353802d003e 0x18c00140418076)))) (q (q (q (w 0x152c04380ad0a9e 0x47c1dd81930ba2 0x1a8435380210032 0x10401d80270d5e) (w 0xe039801b0d72 0x149433380e30041 0xb4001890b09ae 0x66c20081148037)) (q (w 0x9c24c81e91116 0x8201dc02d0006 0x152020c127101e 0x10e06285030182) (w 0x2afc01385df0985 0x3140e2803b0086 0x195a01dc0030036 0x1632021c773068e))) (q (q (w 0x8400280e30346 0xc062802d026a 0xc3c514403b8076 0x1043348ac9067e) (w 0x2afc2ef802d07fe 0x3142818055004e 0x6e001801b0076 0x26cc344831f0919)) (q (w 0x31c18882e50e3e 0x1c9c53c8a0f08ee 0xe4396815f0d0a 0x177c31285fb0812) (w 0x1c6c3928abf077a 0xb438a86c70e42 0x8201dc027038a 0x6c01d804181ae))))) (q (q (q (q (w 0xd2c001401b8006 0xbd4141403b8036 0x147429184e504b2 0x12bc24c832b029a) (w 0x1cb430d801b087e 0xeec41584090072 0x1c6c55f86250b22 0x1b1c390803b004e)) (q (w 0x253a026c02d0e2a 0x7f41c4828307be 0xc4c1e8829f03b6 0x10fc5648385067e) (w 0x1cb4119861b0036 0xeec41584090072 0x1c6c55f86250b22 0x1b1c390803b004e))) (q (q (w 0x13fc026802d0e2a 0xb600d85010036 0x6c01685010061 0x18344f3402d8076) (w 0x1c7c38186890063 0xec00180270e36 0x6e00d8501005a 0x6e00d886f0005)) (q (w 0xc01380310e35 0x78c01f400383ea 0x2b241a1848d14f6 0x9c38d87210d8e) (w 0x1c54001868903ea 0x6c00e801b02ee 0x1c6400580948007 0x6e11d80038006)))) (q (q (q (w 0xbfc00ec0cf0451 0x7140d08481140a 0x3b2013c00301c2 0x2814067872900da) (w 0xc55f85df01c2 0xc60ba8002805b 0xc401681b50341 0x56a013c003004e)) (q (w 0xc01381c503aa 0xa013c02702ee 0x9344f9402d860e 0xf44400826e8073) (w 0xaac252835f0396 0x9c00181611066 0x188c25285268077 0x20841fa88951066))) (q (q (w 0x252201fc00304e6 0x20841fa8895118a 0x13600182731366 0x13201dc03b0619) (w 0x9c01d80cf007e 0x1c9c0ef82b48077 0xef42f987290e4a 0xee013803b007f)) (q (w 0x107c10a87f71219 0x1c940bd83bd0be6 0x582026c7270e52 0x3d4392404f8952) (w 0x80c20140558e5a 0x231c1b2805503da 0x5ec081804d0e4e 0x239c0bf404d8006))))))) (q (q (q (q (q (q (w 0xec013804d0e4e 0x87201dc7290006 0xa026c2c30ba6 0x85c00140638426) (w 0x1ae0bc800280cf 0xa036c26d0005 0x384001407384d6 0x2060d2800280ff)) (q (w 0xa041c2530005 0x944001409d84aa 0x2ce1398002815b 0x83a061c2570005) (w 0x63c00140c98036 0x386081800281b7 0xa076c21b0005 0x1c2400140f58496))) (q (q (w 0x42e09480028207 0x622087c1310005 0x55c00141298036 0x4c61088002825b) (w 0xa09bca050005 0x6c2b6413f86ae 0x55600d88ea829b 0x6320abc9db0005)) (q (w 0x29b4001415b8036 0x3be077800282bf 0x15a0b7c27b0005 0x58c00140578036) (w 0x5960b2800282c7 0xa0b9c23f0005 0x514001417586e2 0x5e622a8002828b)))) (q (q (q (w 0xa0bec19d0005 0x64400141839042 0x24e04980028313 0xa0c5c24f0005) (w 0x9a4001418d832a 0x11e0238002831f 0xa00dc01b0875 0x2a8400141918342)) (q (w 0x9601280028327 0xa0cac9650005 0x6bc00141138226 0x66e0d880028333) (w 0xa047c08f0005 0x754001419d8366 0xe14580028343 0x2b2a08cc11902a1))) (q (q (w 0x4a609481a70352 0x4c60ca81310231 0x546394850b09e5 0x614393403b8076) (w 0x6161de85fb0e5a 0x5ec01387290482 0x41c0ae403b8076 0x4c401d830c8347)) (q (w 0x140c012403b859e 0xda0d2c001004b 0x5dc000800701c2 0x9e01d8027034a) (w 0x1632012c0250041 0xec013800101c6 0x5a407580d8804f 0x67403681610026))))) (q (q (q (q (w 0x7641be80d4806f 0xf4419f83cb0e62 0x1cc00983851592 0x2afc2ef819b033a) (w 0xe0404c86668027 0x2661d78aca8077 0x5bc116803b02c1 0x2b40cd80370026)) (q (w 0xcfc2fe4013804e 0xb2c1bb833b0796 0x9e417b814902c2 0x9c00980379146) (w 0xee2b5871c8027 0xc2407580d90799 0x1fc036823306b6 0x139c26940d581c2))) (q (q (w 0x217a06cc6850e5a 0x61c03f825915aa 0xec1c0848f01aa 0x231c1b283bb0ba2) (w 0x9c0ce80ad0026 0x522009c07f01c2 0x38e1a788a30da2 0x123c07182d70075)) (q (w 0x63c1b281c1037a 0x4c43e80e1004e 0x2e2009c07f0852 0x58415c83b50666) (w 0x55c1e588c7032e 0x66c4cd809700ce 0x4c07a80e1004e 0x9c01b809780fe)))) (q (q (q (w 0x51c1cd8138806f 0x2afc2ef8007036e 0x139c51687b08173 0x15d430984d90172) (w 0xdc463836505f6 0x1fc013819d012e 0xde009820b01c2 0x1ac077819702b9)) (q (w 0x4c07a80370102 0x462009c02701c2 0x4e201bc19d032a 0xdc013406b95a6) (w 0x682009c2cf0026 0xc40b98189038a 0x94009403780fe 0xc240ab82468103))) (q (q (w 0x25e11980e101aa 0x25c05cc17903ad 0x25e01b81350a06 0xfc442f80dd0471) (w 0x384281824701da 0x2e404b803701b6 0x4fc16480ac8173 0x2e40f0849101d6)) (q (w 0x5ac22e40b982ee 0x107c463809706ca 0x286c10e803509ae 0x2e40918b1f019e) (w 0x9c01b808102ee 0xdcc03d40138026 0xcc04f84ab00e2 0x5d40f78667017e)))))) (q (q (q (q (q (w 0x2b40af82590e52 0x862013c0db0216 0x9c07a803380ce 0x28e40cd802d01b6) (w 0x9e009802d0216 0x28e201acac30a49 0x42c01a80270952 0x66a013c013005a)) (q (w 0x1c7201ac0db0066 0xd41658037846a 0x17445658259015a 0x260c15781e10776) (w 0x42c009802d004e 0x2cc103808e804f 0x285c0138117019e 0xfc009802d0216))) (q (q (w 0xd61148027805a 0xb0c10e80c7043d 0x17ec0bd80350246 0x714013812d077a) (w 0x7201ac0130216 0x9c01a80830166 0x9e0bf8728803b 0x197201ac2b50e49)) (q (w 0x66a038caef05d2 0x41c16582a900ce 0x54c03885251306 0x82c11183ab006a) (w 0x5840138259015a 0x17cc55f86250e4e 0x4c17d8613077a 0x740c880e101b6)))) (q (q (q (w 0xabc4c14035838a 0x174401a811f046a 0x64407080130776 0x1cb201ac1c5003a) (w 0x1c9c0dd8729090a 0x740c8817b006a 0xfa01ac013038a 0x20a01fc1c50322)) (q (w 0xd401f407184b2 0x68c077401d803a 0x33c50d81990166 0x4c43b801d02a2) (w 0x103c3b6401d859e 0xfe157804a806b 0x1c9438f80c70e35 0xc84081826e8097))) (q (q (w 0xb9430f814f067e 0x17ec23984770906 0x7ac565407b877a 0x14c03d814d02aa) (w 0x1c9c38f86850c8e 0x1a9c0b080a30e42 0x14e00e802d0026 0x61c1ad806d01dd)) (q (w 0x1ee098887d1472 0x20634487030e3d 0x11c009805300f5 0x21dc00e802d033a) (w 0x740518a1b0026 0x1c9c052804a808f 0x11c00983bd0bf6 0x135c4b74053805a))))) (q (q (q (q (w 0x14e023801d00a6 0xedc2ff802b14f5 0x1abc42c84090a82 0x1ad435c86bb0d66) (w 0xef42ef85fb00a6 0x742578013157e 0x76285802d008e 0x10242a0840b02d9)) (q (w 0x177c38e86c70e36 0xd9c1dd85d1157e 0xeec2e8803b0e3e 0x74353887d0e3a) (w 0x21dc01680470026 0x8200ec2cf0026 0x714012812d000a 0x740bb801d0026))) (q (q (w 0xb6012801c8057 0x17cc3b585030cc9 0x1da201dc145077a 0x3e4094404781d2) (w 0x11c17580c700c2 0xef42fd81f10a06 0x2afc3038145006a 0xec26e80010032)) (q (w 0x1abc2e98a3a806b 0x17cc0f280350d72 0x48a01ac145077a 0x51401a811f009a) (w 0x194201ac3bd0be6 0x11a01dc76b068e 0xdac34640478daa 0xf1c1fb83f301fa)))) (q (q (q (w 0x1504030840901f2 0xec02382eb00ee 0x2afc2ef81c70086 0xbec30983bd0bf6) (w 0x7c00c8503052a 0xd400f8a1b0042 0xb4015801d0026 0x1c72009c01d02ee)) (q (w 0x31400940198182 0x740208012803b 0x7607a82188027 0x7e39380550e51) (w 0x1c9a010c04b0e4d 0x68c1ad4027804e 0x98a015c0db0336 0x784141402d90f2))) (q (q (w 0x9a01ac1050a4a 0x166c01a835b02be 0xc400980db15b2 0xda013c0ad04b2) (w 0xd601f83bb0ba2 0x33c50d80730055 0x2b412c80e70132 0xba2015c0130336)) (q (w 0x4cc09780f308ca 0x33c04d80f10306 0x45c0188123163e 0x2afc312802b004e) (w 0x9e061801301ee 0x14ec0a382e10c79 0x66c0db80e7059a 0x72015c07f0026)))))))) (q (q (q (q (q (q (q (w 0x9c015806700fe 0xb940c2401d81b6 0xd4018c1570742 0x7403f84ff02f6) (w 0x4c01380f50056 0x3d406d8038803b 0x3d406d803300fe 0xc4123402b80fe)) (q (w 0xeec41584ff00ba 0x5ec009801d0056 0x1fc01380f501c2 0xae0158026803b) (w 0x4bc04783d105d1 0x45c09180cf08ba 0x740158abf0c4a 0x3dc01380f500fe))) (q (q (w 0xcea00ec1310026 0x39c16684570236 0x2cbc2278524804f 0xfa4266402b80fe) (w 0x2532018c72d0d12 0xbdc0e18609097e 0x1fc009810904f2 0x7403f81ab0056)) (q (w 0x277c144402b8026 0x36c0c0835b0006 0x66c056802b04b2 0x6041ad815f004e) (w 0x7403f81ab0026 0x9c0cd806701b6 0x74009818106b6 0x9e03f81ab01b6)))) (q (q (q (w 0x91a015c0eb05b1 0x1fc070801309fe 0x1cc12c80308067 0x36c03f802b06b6) (w 0x36c00e801301aa 0x6041ad4031804e 0x1c6a01ac0db02be 0x1c7401bc72d0562)) (q (w 0x2b4353803109fe 0x7403f8027006a 0x37c11840318026 0x1cb438d871f0d12) (w 0x1aa01ac6a70e4e 0x36c00e80130302 0x15c32040398062 0x1aec3598a110d5e))) (q (q (w 0x12e407880370d42 0x66c27f871d01ce 0xac1ad80670066 0xc406d8013003a) (w 0xd403f80270072 0xac1ad80670066 0x4c01380310072 0x9e03f80db003a)) (q (w 0x6040cd800306b5 0x33c50d84d702ce 0x7400980db004e 0x140400980f70262) (w 0xd2c00940038026 0x33c1c680038006 0xa009c2590166 0x8241c7401d871e))))) (q (q (q (q (w 0x181c102848308f2 0x1c92013c003157e 0x79c03c83c3019a 0xef42bc8abf0c0e) (w 0x1ca400980268057 0x8140dc8218804f 0x72009c0270026 0xcb200ec1c50afa)) (q (w 0x139c2d9841902e2 0x1c7c29c814100be 0xac0f382650786 0x2afc303838d00f2) (w 0xca439483bd0af2 0x7416786a7071e 0x5ec00f800308de 0x1c41c640138026))) (q (q (w 0x4e16780130006 0x33c58f80b301f5 0x1d200ec4a9022e 0x16440f08ae70052) (w 0x7140018abf1596 0x4c24c820504b2 0x96418f8aca803f 0x8542418311040a)) (q (w 0x1c6a013c50b0542 0x1124157806912b2 0x164323802703a2 0x1b1c39286850e4e) (w 0x1a9c00183bd0be6 0x3e200fc013003e 0xd7438f833905ca 0x194432806f06f6)))) (q (q (q (w 0x1a9c39680590c8e 0x4c00186c70e42 0x17c00d4013803e 0x139c26a808d00ca) (w 0x1a9c06c872d0d0a 0x4c17d86130d8e 0x492009c01f0006 0xdec19d833f06ba)) (q (w 0x4e02780128037 0x1c84363850b0045 0x74c07c840c803f 0x23f4132817b05ca) (w 0x1c7c00f872d032a 0x2194461837b0fae 0x1a9c394849d00be 0x71423787210e4a))) (q (q (w 0x15e455f86070026 0x85200fc003077a 0x744157833f1486 0x17cc15a890d02b2) (w 0x1c9c0f38865077a 0x7c39287290d0a 0x24e400d401f8006 0x15cc0ad401b9516)) (q (w 0xe7c07c83fb081a 0x1c7c19c83d705ca 0x2194132837b06ba 0x2b2c323806500be) (w 0x1c84363846f00b2 0x15e41dd85d70d4e 0xae3968003077a 0x191c43281cf0035)))))) (q (q (q (q (q (w 0x7c01581e100b2 0x17cc1dd882b0d4e 0x6e0018725077a 0xcc443283990089) (w 0x1b424c8a0909e2 0x7c00980030036 0x11dc0e883ee8027 0xce419d82e5055e)) (q (w 0x17ec43288c306ba 0x1a143538725077a 0xc00f80130e4e 0x127c19a4013859e) (w 0xcec1578385046a 0x177c35388c306ba 0x1c741dd85d1157e 0xc009886509fe))) (q (q (w 0xbf451e83e68037 0x2b241c2834d01d2 0x79c39086c70a16 0x6c3948003093a) (w 0x13fc38e8abf0bbe 0x4c00186a710ca 0x7e43280028037 0x118a015c61d0f2d)) (q (w 0x6c396801f0632 0xd3421e83848063 0xeec4158359093a 0x1c843638abf0c0e) (w 0xc4393872d0e52 0xe12018c01b0006 0xce2738ac905be 0x12bc55f85df0c36)))) (q (q (q (w 0x10fc00d872d0062 0x1a400140138026 0xc628080128037 0x1dc201ac5030025) (w 0x79c03483c30046 0x181c56c859b1522 0x2443d64023957e 0xde3cf87750f0a)) (q (w 0x2b642bd80790046 0xd423780030a16 0x22b43f040238062 0x2afc30d80690ee2) (w 0x2b642bd8079006e 0xc401a80030046 0x474221402381a6 0xad422d80bd005e))) (q (q (w 0x1dc433789c5083e 0xbec2f8800100d2 0xc009850103ca 0x34c0018aed0046) (w 0x22c04488848003 0x184c086806500de 0x21c2ba402385f6 0x194037402f810a)) (q (w 0x57a011c023005e 0xc14539802f827e 0x6c3bc81e90052 0x7140008013031a) (w 0x39201ac0030062 0x289201bc1cd039e 0x9e013850703a2 0x2b4105806309aa))))) (q (q (q (q (w 0x107c01b8acb04b2 0x1dc436a87790ee6 0xbec2f886130036 0xc40018013006a) (w 0x1b5445680228037 0x6c28580690eda 0xbc501401b8006 0x7a401489c503fe)) (q (w 0x634001801b0026 0x60008031038a 0x1ad435081e307d9 0x2b2c13283ec8047) (w 0x20ac00086c10046 0x1abc35a86a10776 0x98a000c01b0006 0x2b41058063004e))) (q (q (w 0x1b0401b8acb04b2 0x216435d80130d42 0xc00082fb0be2 0x8e00d80310d72) (w 0x234064857f064d 0x142c273802d0806 0x1ae400088590046 0x6c35086b50062)) (q (w 0x2ac03740018006 0xc4012401b8152 0x74000c0130002 0x7609080008027) (w 0x8e28082cf0001 0xd94360803d0795 0xa542a5827f0026 0xeec2e884a90d5e)))) (q (q (q (w 0x47c00e80230d72 0x2435340138002 0x7400080230026 0x2609d818a8003) (w 0x442009c2590125 0x40200ec1150256 0x58c0c581b70296 0x1b5c2f285ea8047)) (q (w 0x272012c6df1062 0x199a013c493027a 0xa600081150176 0xc0400480130719) (w 0x50a009c0010006 0x44400e89b9024e 0xb61dd882b022a 0x9640168093004d))) (q (q (w 0xc0148013071a 0x2dc11483290002 0x35c04a80138002 0x2009c0130002) (w 0x4e00981170222 0x2402483b104e1 0x82013c0010316 0x22010cad70bf2)) (q (w 0x5ec010402d82fa 0x13fc013802d0316 0x34409380ae8043 0x2400e81150222) (w 0x2601080270002 0x2400ec9770ccd 0x32c00040098002 0x6600480010032))))))) (q (q (q (q (q (w 0x126422584df1591 0x442010c01303d2 0x1c743338a23072e 0x7a401081c4804f) (w 0xeec41580cb004e 0x2400980010032 0x1c00280030046 0x35c04a80098012)) (q (w 0x199a004c0090002 0x7401640198162 0x1f408a401d8002 0x760048001003a) (w 0x86001899b021d 0x340c5862714c9 0x45400e80090042 0x266c0b1400d8002))) (q (q (w 0xcea010c0030602 0x49c42689df0836 0xeec415811112ae 0x12bc019402781a2) (w 0x4c55f861b1056 0x841dd85d10056 0x1c740068009003a 0x9a015c029014e)) (q (w 0xa4006802b087e 0x2400e80210026 0x45400080190002 0x1c01140098002) (w 0xc00e8009000a 0x1406b8095000b 0x6000886f0002 0x407b400582ee)))) (q (q (q (w 0x40bb8666800f 0x3600d83248013 0x77405088a3106d 0xcfc39483d10442) (w 0xc04564842514f6 0x142c3908725003e 0x1cb2009c0070002 0x1c743638721001a)) (q (w 0xc000801310fa 0x28458e896a801b 0xcfc0c980b5001e 0x2194059872907a2) (w 0x20421283851592 0x16455f86470bbe 0x428587210e4a 0x21dc00680070006))) (q (q (w 0xb3c00286a7001a 0x592002c00102ee 0x400183011526 0x2b6c004400d8012) (w 0x144858008801f 0x132422d87248013 0x4c1a886468027 0xc00487291166)) (q (w 0x4e002886f000e 0x66004898d0005 0xc44784ef00a1 0x2b04573401b8002) (w 0x6c153833104b2 0x3c0048003052e 0x140098019000e 0x1c0068080800f))))) (q (q (q (q (w 0x1e00c8005001e 0x3c34482670e59 0x1c56c859b15ce 0x21bc00480050006) (w 0x60008177000a 0xa4c00040038016 0x1e1478000800b 0x2004c0110001)) (q (w 0xa44000400b802a 0xc005848e801b 0x14c4000400f8012 0x4e23e80008023) (w 0x9bc012813714f9 0x20ac3a385eb068a 0x2400783cf0776 0x34002800b0006))) (q (q (w 0x341e740158002 0x18640cf4019800a 0x1d1c1a280190e9e 0x1d7400987590bd6) (w 0x2400080110226 0x47a008c00b0006 0x1d1c00a811701fe 0x400880130eb2)) (q (w 0x14c425880168023 0x443a386ad00b6 0x460018001001e 0x227c53e81370ecd) (w 0x20ac1e7874f070a 0x24000800f0776 0x34002800b0006 0x1c19e801110de)))) (w 0x1a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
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
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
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
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1229 u96 96),(R u63 (R u48 Z2390 48) 63),Z3816⟩,⟨Z406,(R u32 (R u28 Z1623 28) 32),(R (R Z2752 u119 119) u125 125),(R Z3939 u12 12)⟩,⟨Z723,Z1893,(R u127 (R u123 Z3062 123) 127),Z4022⟩,⟨Z1032,Z2103,Z3559,Z4118⟩⟩,⟨⟨(R u1 Z103 1),Z1280,Z2511,Z3866⟩,⟨Z492,(R u98 Z1735 98),Z2793,Z3961⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1942 98),(R (R Z3226 u125 125) u128 128),(R Z4042 u27 27)⟩,⟨Z1072,Z2166,Z3635,Z4146⟩⟩,⟨⟨(R u1 Z211 1),Z1464,Z2597,Z3897⟩,⟨Z548,Z1770,(R (R Z2906 u119 119) u128 128),Z3980⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),(R u48 Z2013 48),Z3341,Z4061⟩,⟨(R u82 Z1119 82),(R Z2297 u61 61),Z3692,(R u82 Z1119 82)⟩⟩,⟨⟨(R u7 Z315 7),Z1509,(R Z2670 u20 20),(R Z3920 u12 12)⟩,⟨Z628,(R u98 Z1837 98),(R u123 Z2953 123),Z4002⟩,⟨Z951,Z2056,Z3488,Z4096⟩,⟨Z1182,(R u48 Z2341 48),Z3759,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1234 u96 96),(R u63 Z2398 63),Z3829⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1666 1) 34),Z2757,(R Z3944 u27 27)⟩,⟨(R u7 Z729 7),Z1901,(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64),Z4027⟩,⟨Z1044,Z2117,Z3595,Z4123⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1322 82),Z2537,Z3875⟩,⟨Z525,(R u98 Z1740 98),Z2802,Z3965⟩,⟨Z805,Z1958,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4046 u27 27)⟩,⟨(R u18 Z1081 18),(R (R Z2195 u44 44) u59 59),Z3644,Z4152⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1473 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3902⟩,⟨Z555,Z1789,(R Z2911 u128 128),(R Z3984 u27 27)⟩,⟨(R u82 Z909 82),(R u48 Z2025 48),Z3388,Z4081⟩,⟨Z1129,(R (R Z2323 u111 111) u125 125),Z3704,Z1129⟩⟩,⟨⟨(R u7 Z320 7),(R Z1525 u26 26),(R Z2694 u124 124),(R Z3924 u12 12)⟩,⟨Z633,Z1855,(R u60 Z2968 60),Z4007⟩,⟨Z966,Z2067,Z3495,Z4103⟩,⟨Z1192,(R u48 Z2345 48),Z3764,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1259 u26 26) u27 27),(R u48 Z2450 48),Z3835⟩,⟨(R u65 Z441 65),(R u98 (R u65 Z1692 65) 98),Z2768,Z3950⟩,⟨(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111),(R u34 Z1911 34),(R (R Z3198 u61 61) u64 64),Z4031⟩,⟨Z1053,(R u98 Z2148 98),Z3614,Z4128⟩⟩,⟨⟨Z175,Z1381,(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨Z539,Z1751,Z2872,Z3970⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1979 u55 55),Z3321,Z4052⟩,⟨(R u18 Z1094 18),(R u123 Z2212 123),Z3665,Z4157⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1496 u77 77) u95 95) u125 125),Z2630,Z3908⟩,⟨Z562,Z1799,Z2932,Z3991⟩,⟨(R u82 (R Z916 u66 66) 82),(R u48 Z2031 48),Z3428,Z4088⟩,⟨(R u7 Z1141 7),Z2329,Z3722,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z363 7),Z1535,(R (R Z2721 u55 55) u61 61),(R Z3929 u12 12)⟩,⟨Z671,Z1874,Z3010,Z4011⟩,⟨(R u82 Z1000 82),Z2080,Z3517,Z4108⟩,⟨(R Z1205 u20 20),Z2363,Z3787,(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨Z88,Z1268,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3854⟩,⟨(R Z455 u77 77),(R u34 Z1720 34),Z2781,Z3956⟩,⟨(R u32 Z780 32),(R u98 Z1932 98),Z3222,(R Z4037 u27 27)⟩,⟨Z1064,(R u98 Z2157 98),Z3618,Z4141⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1388 u92 92) u95 95),(R u98 (R u82 Z2583 82) 98),Z3885⟩,⟨Z544,Z1764,(R (R Z2883 u55 55) u64 64),Z3975⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3328,Z4057⟩,⟨(R u82 Z1109 82),Z2276,Z3686,Z4162⟩⟩,⟨⟨(R u7 Z308 7),Z1500,Z2647,Z3914⟩,⟨(R Z615 u92 92),(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),Z3995⟩,⟨(R (R Z941 u20 20) u27 27),Z2043,Z3462,Z4092⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2333 48),Z3742,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z401 u71 71),(R Z1547 u96 96),Z2736,(R Z3934 u12 12)⟩,⟨(R Z719 u77 77),Z1881,(R u127 (R u123 Z3055 123) 127),(R Z4017 u27 27)⟩,⟨(R Z1021 u92 92),Z2094,Z3540,Z4113⟩,⟨Z1215,Z2375,Z3803,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1230 u96 96),(R u63 (R u48 Z2392 48) 63),Z3817⟩,⟨(R u1 Z417 1),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2753,Z3940⟩,⟨Z724,Z1894,(R u127 (R u123 Z3063 123) 127),Z4023⟩,⟨Z1038,Z2109,Z3560,Z4119⟩⟩,⟨⟨(R u1 Z104 1),Z1285,Z2512,Z3868⟩,⟨Z497,(R u98 Z1736 98),Z2794,Z3962⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1943 98),(R (R Z3227 u125 125) u128 128),(R Z4043 u27 27)⟩,⟨Z1074,Z2170,Z3639,Z4147⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1469 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3899⟩,⟨Z550,Z1777,(R (R Z2907 u119 119) u128 128),Z3981⟩,⟨(R u82 Z901 82),(R u48 Z2016 48),Z3382,Z4062⟩,⟨(R u82 Z1120 82),(R Z2299 u61 61),Z3696,(R u82 Z1120 82)⟩⟩,⟨⟨(R u7 Z316 7),(R u32 Z1514 32),Z2679,(R Z3921 u12 12)⟩,⟨Z630,(R u98 Z1839 98),(R Z2963 u125 125),Z4003⟩,⟨Z960,(R Z2059 u112 112),Z3489,Z4097⟩,⟨(R u32 Z1184 32),(R u48 Z2342 48),Z3760,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,(R u63 Z2399 63),Z3830⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1668 1) 34),Z2761,Z3945⟩,⟨(R u7 Z735 7),Z1903,Z3177,Z4028⟩,⟨Z1046,(R u34 Z2122 34),Z3596,Z4125⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1323 82),Z2538,Z3876⟩,⟨Z530,(R u98 Z1742 98),Z2804,Z3967⟩,⟨Z808,Z1959,Z3317,(R Z4047 u27 27)⟩,⟨(R u18 Z1082 18),(R Z2196 u59 59),Z3649,Z4153⟩⟩,⟨⟨Z262,Z1478,(R u123 Z2622 123),Z3905⟩,⟨Z556,Z1790,Z2912,Z3985⟩,⟨(R u82 Z910 82),(R u48 Z2026 48),Z3422,Z4082⟩,⟨Z1130,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3716,Z1130⟩⟩,⟨⟨(R u7 Z322 7),Z1532,(R Z2697 u124 124),(R Z3926 u12 12)⟩,⟨Z634,Z1866,(R Z2990 u26 26),Z4008⟩,⟨Z967,Z2070,Z3496,Z4104⟩,⟨(R u32 Z1196 32),Z2354,Z3769,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1262,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3837⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1694 65) 98),Z2776,Z3951⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u34 Z1916 34),(R (R Z3199 u61 61) u64 64),Z4033⟩,⟨Z1057,(R u98 Z2151 98),Z3615,Z4129⟩⟩,⟨⟨Z184,(R u123 Z1382 123),(R u34 (R u18 Z2560 18) 34),Z3882⟩,⟨Z541,Z1752,Z2875,Z3971⟩,⟨(R u18 (R u1 Z836 1) 18),Z1985,Z3323,Z4053⟩,⟨(R u82 Z1103 82),(R u123 Z2216 123),Z3670,Z4158⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z1497 u77 77) u95 95) u125 125),(R u123 Z2635 123),Z3911⟩,⟨(R Z612 u92 92),(R u34 Z1800 34),(R (R Z2933 u59 59) u61 61),Z3992⟩,⟨Z917,Z2034,Z3445,Z4089⟩,⟨(R (R Z1151 u31 31) u55 55),(R u48 Z2330 48),Z3733,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z395,Z1536,(R (R Z2722 u55 55) u61 61),(R Z3930 u12 12)⟩,⟨Z695,Z1875,(R Z3013 u124 124),Z4012⟩,⟨(R u82 Z1008 82),Z2086,Z3524,Z4109⟩,⟨Z1211,Z2364,Z3789,Z1211⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1273,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3858⟩,⟨Z486,(R u34 (R Z1729 u2 2) 34),Z2782,Z3957⟩,⟨(R u48 Z781 48),(R u98 Z1936 98),Z3223,(R Z4038 u27 27)⟩,⟨Z1065,(R u98 Z2158 98),Z3619,Z4142⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1447,(R u98 (R u82 Z2586 82) 98),Z3886⟩,⟨Z545,Z1766,(R (R Z2884 u55 55) u64 64),Z3976⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3335,Z4058⟩,⟨(R u82 Z1113 82),Z2281,Z3689,Z4164⟩⟩,⟨⟨(R u7 Z309 7),(R u32 Z1502 32),(R u60 Z2652 60),Z3915⟩,⟨(R Z616 u92 92),(R u98 Z1828 98),(R u123 Z2941 123),Z3996⟩,⟨Z948,Z2044,Z3463,Z4093⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2335,Z3745,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z402 u71 71),(R Z1552 u96 96),(R (R Z2747 u119 119) u125 125),(R Z3935 u12 12)⟩,⟨(R Z720 u77 77),Z1886,(R u127 (R u123 Z3056 123) 127),Z4018⟩,⟨Z1023,Z2096,Z3543,Z4114⟩,⟨Z1218,(R Z2377 u112 112),Z3806,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1232 u96 96),(R u63 Z2394 63),Z3823⟩,⟨(R u1 Z420 1),Z1659,Z2755,Z3942⟩,⟨Z725,Z1898,(R (R u123 Z3068 123) u124 124),Z4024⟩,⟨Z1039,Z2111,Z3561,Z4120⟩⟩,⟨⟨(R u65 Z118 65),Z1286,Z2513,Z3873⟩,⟨Z498,(R u98 Z1737 98),Z2800,Z3963⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1948 98),(R Z3228 u125 125),(R Z4044 u27 27)⟩,⟨Z1076,(R (R Z2191 u44 44) u59 59),Z3641,Z4148⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1470 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3900⟩,⟨Z551,Z1778,(R (R Z2909 u119 119) u128 128),Z3982⟩,⟨(R u82 Z906 82),(R u48 Z2019 48),Z3384,Z4064⟩,⟨(R u82 Z1121 82),(R Z2300 u61 61),Z3697,(R u82 Z1121 82)⟩⟩,⟨⟨(R u7 Z317 7),(R u32 Z1515 32),Z2680,(R Z3922 u12 12)⟩,⟨Z631,Z1852,Z2965,Z4005⟩,⟨Z961,Z2064,Z3491,Z4098⟩,⟨(R u32 Z1190 32),(R u48 Z2343 48),Z3762,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1254,(R u63 Z2401 63),Z3831⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1669 1) 34),Z2762,Z3948⟩,⟨(R Z747 u31 31),(R u34 Z1906 34),Z3194,Z4029⟩,⟨Z1048,(R u34 Z2134 34),Z3602,Z4126⟩⟩,⟨⟨(R Z139 u71 71),(R u82 Z1331 82),Z2539,Z3879⟩,⟨(R (R Z533 u12 12) u27 27),(R u98 (R Z1745 u66 66) 98),Z2805,Z3968⟩,⟨Z814,(R u7 Z1962 7),Z3318,(R Z4049 u27 27)⟩,⟨(R u18 Z1083 18),(R u123 Z2204 123),Z3651,Z4154⟩⟩,⟨⟨Z275,(R (R Z1494 u77 77) u95 95),(R u123 Z2628 123),Z3906⟩,⟨Z557,Z1791,Z2920,Z3986⟩,⟨(R u82 Z912 82),(R u48 Z2028 48),Z3424,Z4083⟩,⟨(R u7 Z1132 7),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3718,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z323 7),Z1533,(R Z2699 u124 124),(R Z3927 u12 12)⟩,⟨Z638,Z1868,Z2997,Z4009⟩,⟨(R u82 Z997 82),Z2076,Z3498,Z4106⟩,⟨(R u32 Z1197 32),Z2361,Z3773,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1264,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3848⟩,⟨(R u65 Z447 65),(R u98 (R u65 Z1695 65) 98),Z2778,Z3954⟩,⟨(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111),(R u34 Z1917 34),(R (R Z3200 u61 61) u64 64),(R Z4034 u27 27)⟩,⟨Z1058,(R u98 Z2152 98),Z3616,Z4130⟩⟩,⟨⟨Z185,(R u123 Z1383 123),(R u34 (R u18 Z2561 18) 34),Z3883⟩,⟨Z542,Z1754,(R (R Z2880 u55 55) u64 64),Z3973⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2005 u111 111) u119 119),Z3325,Z4054⟩,⟨(R u82 Z1107 82),(R Z2218 u111 111),Z3680,Z4159⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1498 u77 77) u125 125),(R u123 Z2640 123),Z3912⟩,⟨Z613,(R u34 Z1811 34),(R (R Z2934 u59 59) u61 61),Z3993⟩,⟨Z936,Z2040,Z3452,Z4090⟩,⟨Z1156,(R u48 Z2331 48),Z3735,Z1156⟩⟩,⟨⟨Z399,Z1545,(R (R Z2724 u55 55) u61 61),(R Z3932 u12 12)⟩,⟨Z713,Z1877,(R Z3015 u124 124),Z4015⟩,⟨(R u82 Z1009 82),Z2089,Z3525,Z4110⟩,⟨Z1212,Z2365,Z3794,Z1212⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1274,Z2488,Z3860⟩,⟨Z488,(R u98 Z1731 98),Z2783,Z3958⟩,⟨(R u32 Z785 32),(R u98 Z1937 98),(R (R Z3224 u125 125) u128 128),(R Z4039 u27 27)⟩,⟨Z1069,(R u98 Z2160 98),Z3632,Z4144⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1452,(R u98 (R u82 Z2587 82) 98),(R Z3895 u12 12)⟩,⟨Z546,Z1768,Z2901,Z3977⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3337,Z4059⟩,⟨(R u82 Z1114 82),Z2283,Z3690,Z4166⟩⟩,⟨⟨(R u7 Z310 7),(R u32 Z1503 32),(R u60 Z2655 60),Z3917⟩,⟨Z621,(R u98 Z1829 98),(R u123 Z2942 123),Z3997⟩,⟨Z949,Z2047,Z3465,Z4094⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2337,Z3756,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z403 u71 71),(R u32 (R u28 Z1617 28) 32),(R (R Z2748 u119 119) u125 125),(R Z3936 u12 12)⟩,⟨(R Z721 u77 77),Z1887,(R u127 (R u123 Z3057 123) 127),Z4020⟩,⟨Z1025,Z2097,Z3546,Z4116⟩,⟨Z1224,(R u63 (R u48 Z2385 48) 63),Z3810,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1233 u96 96),(R u63 Z2396 63),Z3826⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1663 1) 34),Z2756,Z3943⟩,⟨(R u7 Z726 7),Z1900,(R u60 (R u28 Z3086 28) 60),Z4026⟩,⟨Z1043,Z2114,Z3591,Z4121⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1319 82),Z2525,Z3874⟩,⟨Z512,(R u98 Z1739 98),Z2801,(R Z3964 u27 27)⟩,⟨Z804,(R u98 Z1950 98),(R Z3229 u128 128),(R Z4045 u27 27)⟩,⟨(R u18 Z1077 18),(R (R Z2193 u44 44) u59 59),Z3642,Z4151⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1471 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),(R Z3901 u27 27)⟩,⟨Z554,Z1779,(R (R Z2910 u119 119) u128 128),(R Z3983 u27 27)⟩,⟨(R u82 Z907 82),(R u48 Z2020 48),Z3385,Z4080⟩,⟨Z1126,(R Z2302 u61 61),Z3703,Z1126⟩⟩,⟨⟨(R u7 Z318 7),(R u32 Z1516 32),Z2692,(R (R Z3923 u12 12) u27 27)⟩,⟨Z632,Z1854,(R u60 Z2966 60),Z4006⟩,⟨Z962,Z2065,Z3493,Z4102⟩,⟨(R u32 Z1191 32),(R u48 Z2344 48),Z3763,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1256 u26 26) u27 27),(R u63 Z2402 63),Z3833⟩,⟨(R u65 Z440 65),(R u98 (R u65 Z1689 65) 98),Z2767,Z3949⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R u34 Z1910 34),Z3197,Z4030⟩,⟨Z1051,(R u98 Z2145 98),Z3613,Z4127⟩⟩,⟨⟨Z172,(R u82 Z1332 82),(R u34 (R u18 Z2551 18) 34),Z3880⟩,⟨(R (R Z536 u12 12) u27 27),Z1746,Z2859,Z3969⟩,⟨Z830,(R u7 Z1965 7),Z3319,Z4051⟩,⟨(R u18 Z1089 18),Z2211,Z3663,Z4155⟩⟩,⟨⟨Z287,(R (R Z1495 u95 95) u125 125),(R u123 Z2629 123),Z3907⟩,⟨Z560,Z1796,Z2922,Z3990⟩,⟨(R u82 Z914 82),(R u48 Z2029 48),Z3427,Z4084⟩,⟨(R u7 Z1135 7),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3719,(R u7 Z1135 7)⟩⟩,⟨⟨Z353,Z1534,Z2700,(R Z3928 u12 12)⟩,⟨Z639,Z1872,Z2998,Z4010⟩,⟨(R u82 Z999 82),Z2077,Z3500,Z4107⟩,⟨(R u32 Z1202 32),Z2362,Z3774,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1267,(R (R u48 Z2459 48) u64 64),Z3849⟩,⟨(R u65 Z452 65),(R u34 Z1719 34),Z2779,Z3955⟩,⟨Z777,(R u34 Z1922 34),(R (R Z3201 u61 61) u64 64),(R Z4036 u27 27)⟩,⟨Z1063,(R u98 Z2154 98),Z3617,Z4132⟩⟩,⟨⟨Z194,(R u123 Z1387 123),(R u98 (R u82 Z2577 82) 98),Z3884⟩,⟨Z543,Z1763,(R (R Z2881 u55 55) u64 64),Z3974⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2006 u71 71) u111 111),Z3327,Z4055⟩,⟨(R u82 Z1108 82),(R (R Z2270 u112 112) u124 124),Z3684,Z4161⟩⟩,⟨⟨(R u7 Z307 7),(R (R (R Z1499 u77 77) u95 95) u125 125),(R Z2643 u119 119),Z3913⟩,⟨(R Z614 u92 92),(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),Z3994⟩,⟨(R (R Z938 u20 20) u27 27),Z2041,Z3460,Z4091⟩,⟨(R (R Z1176 u71 71) u95 95),(R u48 Z2332 48),Z3739,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R Z400 u71 71),Z1546,(R (R Z2726 u55 55) u61 61),(R Z3933 u12 12)⟩,⟨(R Z718 u77 77),Z1880,(R Z3017 u124 124),Z4016⟩,⟨(R u82 Z1012 82),Z2091,Z3536,Z4111⟩,⟨Z1214,Z2374,Z3799,Z1214⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1277,Z2499,Z3861⟩,⟨Z489,(R u98 Z1732 98),Z2788,Z3960⟩,⟨(R u48 Z786 48),(R u98 Z1938 98),(R (R Z3225 u125 125) u128 128),(R Z4040 u27 27)⟩,⟨Z1070,(R u98 Z2163 98),Z3633,Z4145⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1455,Z2594,Z3896⟩,⟨Z547,Z1769,Z2904,Z3978⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,Z3339,Z4060⟩,⟨(R u82 Z1115 82),Z2285,Z3691,(R u82 Z1115 82)⟩⟩,⟨⟨(R u7 Z314 7),(R u32 Z1504 32),(R u60 Z2664 60),(R Z3919 u12 12)⟩,⟨Z622,(R u98 Z1836 98),Z2948,Z3998⟩,⟨Z950,Z2053,Z3467,Z4095⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2339,Z3758,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z404 u71 71),(R u32 (R u28 Z1618 28) 32),(R (R Z2750 u119 119) u125 125),(R Z3937 u12 12)⟩,⟨(R Z722 u77 77),Z1892,(R u127 (R u123 Z3061 123) 127),Z4021⟩,⟨Z1027,Z2102,Z3553,Z4117⟩,⟨Z1227,(R u63 (R u48 Z2388 48) 63),Z3813,Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
