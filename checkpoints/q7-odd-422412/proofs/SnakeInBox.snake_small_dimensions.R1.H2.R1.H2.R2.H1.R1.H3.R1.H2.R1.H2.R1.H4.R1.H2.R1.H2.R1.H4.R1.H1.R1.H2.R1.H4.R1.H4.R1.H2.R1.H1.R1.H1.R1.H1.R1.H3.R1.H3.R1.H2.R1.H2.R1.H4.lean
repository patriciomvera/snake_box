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
private def s2577394 : Store4 := (node (node (node (node (node (lf 548875) (lf 1080961229026328744) (lf 63229100089443) (lf 3375485)) (node (lf 114910844690577) (lf 696393) (lf 132507057873101) (lf 133051376877596)) (node (lf 981886983952629906) (lf 7315529805) (lf 139104060407996) (lf 14362787926)) (node (lf 15637749897) (lf 16443416787) (lf 3293509) (lf 15705350250))) (node (node (lf 581639) (lf 12685058227) (lf 57731273482279) (lf 12214992912)) (node (lf 99516071190675) (lf 47834057990151) (lf 1657386792527724592) (lf 131951999451166)) (node (lf 2214846493) (lf 114363102478534) (lf 3383707) (lf 128655343566906)) (node (lf 6862972516324592599178) (lf 972895731106496662) (lf 3162451) (lf 138554706460786))) (node (node (lf 2885787659) (lf 12550824107) (lf 7047274569) (lf 1335448)) (node (lf 118207768879239) (lf 12101532530700077023240) (lf 16443662563) (lf 14630469667)) (node (lf 417827) (lf 101553901283135817486237712) (lf 3260709) (lf 16107724912)) (node (lf 15906250925) (lf 6241869901) (lf 3440993) (lf 15906250925))) (node (node (lf 3154370577) (lf 139100905971869) (lf 129758144512202) (lf 86871887822876)) (node (lf 12550660253) (lf 99740291179273090748661770) (lf 1892567) (lf 11677491246)) (node (lf 1368103) (lf 63227757748243) (lf 3391803) (lf 15369683030)) (node (lf 3288719405) (lf 1135028616360984732) (lf 3342701) (lf 3288719405)))) (node (node (node (lf 1335431) (lf 1466419) (lf 8929260084949279064226) (lf 3539325)) (node (lf 936845490254913676) (lf 1679561) (lf 139104396091597) (lf 95668115193886)) (node (lf 1286173) (lf 15906480331) (lf 3162371) (lf 15436529766)) (node (lf 32438747488267) (lf 14564368533) (lf 3293511) (lf 16242221170))) (node (node (lf 11208417415) (lf 1098981675319574676) (lf 1612345298024710182) (lf 113259361976336)) (node (lf 1237015) (lf 98531217821732469624815622) (lf 132506990739664) (lf 11678277678)) (node (lf 2214830097) (lf 13960339654) (lf 3162391) (lf 13826023502)) (node (lf 3288703019) (lf 1794139) (lf 3408215) (lf 3288703019))) (node (node (lf 1155211) (lf 4094124061) (lf 132506789404841) (lf 1245251)) (node (lf 100615985488007) (lf 13490512009) (lf 8389566579) (lf 15435874339)) (node (lf 1466531) (lf 114912858284177) (lf 3211559) (lf 16913031292)) (node (lf 26941189349415) (lf 8389369941) (lf 3228003) (lf 26941189349415))) (node (node (lf 5301854219) (lf 499745) (lf 1941613) (lf 12215091228)) (node (lf 12550643851) (lf 129207314784459) (lf 958569) (lf 119858445107246)) (node (lf 100617059377319) (lf 120410953392339) (lf 3277117) (lf 133055269191766)) (node (lf 3288702993) (lf 778271) (lf 3482023) (lf 3288702993)))) (node (node (node (lf 1597579) (lf 102816619602099) (lf 893029) (lf 3441023)) (node (lf 5570224147) (lf 1876173) (lf 9298226494919463764140) (lf 13087522846)) (node (lf 14832607389) (lf 15906480269) (lf 3260675) (lf 16912924796)) (node (lf 90067113590792198824411146) (lf 1761367) (lf 3244363) (lf 131956831289446))) (node (node (lf 84122371432583) (lf 33539064487979) (lf 15504007367) (lf 126453501706256)) (node (lf 1252047976952643590) (lf 118210990497927) (lf 1990771) (lf 12483584058)) (node (lf 88521357631641) (lf 5436465225) (lf 3375389) (lf 14631329882)) (node (lf 4094042157) (lf 1558297154291458122) (lf 3391835) (lf 4094042157))) (node (node (lf 13624500363) (lf 4094009373) (lf 1080992018976014504) (lf 14630977626)) (node (lf 720660063086346376) (lf 14564270217) (lf 139104664576181) (lf 16107044899)) (node (lf 1482915) (lf 941365585509941392) (lf 3326251) (lf 15369617486)) (node (lf 1360113478899417126) (lf 8389369885) (lf 3457383) (lf 1360113478899417126))) (node (node (lf 5301985287) (lf 581699) (lf 68726792478797) (lf 113260167282716)) (node (lf 14698143891) (lf 129207314768011) (lf 1711436585663037532) (lf 128654538260526)) (node (lf 127005875364007) (lf 8929188018558074372242) (lf 3440961) (lf 126458467762266)) (node (lf 97318524526737) (lf 6376054863) (lf 3309941) (lf 97318524526737)))) (node (node (node (lf 1105927) (lf 133602945163411) (lf 1941733) (lf 85771570872336)) (node (lf 14161207443) (lf 47834058006599) (lf 62129722695729) (lf 10604027934)) (node (lf 1288081172622204950) (lf 5436465223) (lf 3416479) (lf 117660227125306)) (node (lf 102816082649227) (lf 1540282755446259734) (lf 3178833) (lf 133056611369066))) (node (node (lf 92919001391241) (lf 172627285393450) (lf 1044962122311188646) (lf 138548129792016)) (node (lf 87421443301511) (lf 8486466154191170060422) (lf 1666395641519816786) (lf 13825064995)) (node (lf 88521290514576) (lf 5436448785) (lf 3522847) (lf 15436636262)) (node (lf 12684992683) (lf 14698569931) (lf 3342685) (lf 12684992683))) (node (node (lf 918828892453707914) (lf 103916399665309) (lf 1630362445917470762) (lf 15704719466)) (node (lf 972865490711134344) (lf 58829979639883) (lf 1103514964915290292) (lf 16912449571)) (node (lf 1482925) (lf 63227757764691) (lf 3277107) (lf 133054732320846)) (node (lf 11812593834) (lf 139103053766813) (lf 3457387) (lf 11812593834))) (node (node (lf 1187857) (lf 1630403) (lf 110016382146554406048989228) (lf 15369207836)) (node (lf 14698373267) (lf 5436448843) (lf 139104664527069) (lf 12483739706)) (node (lf 11879653543) (lf 7852433491) (lf 3178821) (lf 138553095848026)) (node (lf 132503030849681) (lf 193520355475536) (lf 3424633) (lf 132503030849681))))) (node (node (node (node (lf 9518817198302440800262) (lf 1080961229026328720) (lf 106993846205060452603936802) (lf 3391869)) (node (lf 792721505079361672) (lf 11953940565911115726914) (lf 132507057873069) (lf 138548935098396)) (node (lf 981886983952629898) (lf 7315628109) (lf 1139544861982818492) (lf 14631223386)) (node (lf 1400875) (lf 14295916693) (lf 3342661) (lf 16107044965))) (node (node (lf 4764917767) (lf 12148170901) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 117108525670547) (lf 56630687883271) (lf 1657386792259289136) (lf 133051511095326)) (node (lf 2214846481) (lf 114363102478534) (lf 3211535) (lf 131953878499386)) (node (lf 8633859947400709554314) (lf 119311441764505) (lf 3277139) (lf 8633859947400709554314))) (node (node (lf 352267) (lf 103366643826858) (lf 7584161865) (lf 11678187566)) (node (lf 118209782161559) (lf 14027399367) (lf 16443662547) (lf 14631067738)) (node (lf 811043) (lf 132505178595533) (lf 3309861) (lf 16241279043)) (node (lf 15906349229) (lf 8389369947) (lf 3490145) (lf 15906349229))) (node (node (lf 5301854225) (lf 139100905906333) (lf 129758144512170) (lf 10469269532)) (node (lf 14698143901) (lf 99740291233316286277107722) (lf 1892535) (lf 13087653934)) (node (lf 56628003266567) (lf 63228026183699) (lf 3473723) (lf 126458199326806)) (node (lf 3288719377) (lf 778331) (lf 3285391) (lf 3288719377)))) (node (node (node (lf 1597575) (lf 63225878437907) (lf 8929278099347788546210) (lf 3359103)) (node (lf 936845490254913672) (lf 1745097) (lf 139104396091565) (lf 12215107614)) (node (lf 10478164998020239958028) (lf 14832771277) (lf 3187075) (lf 15704965226)) (node (lf 58827831894059) (lf 16443482325) (lf 3424585) (lf 16912449637))) (node (node (lf 13355901063) (lf 12282388647) (lf 15638257891) (lf 117657408552976)) (node (lf 47830836371475) (lf 118211393167559) (lf 132506990739632) (lf 1490979)) (node (lf 2214830097) (lf 13893189830) (lf 3211543) (lf 14362001475)) (node (lf 4094009387) (lf 51133398278219) (lf 3424599) (lf 4094009387))) (node (node (lf 13624254603) (lf 8389107771) (lf 132506789159081) (lf 1597592)) (node (lf 118208171532423) (lf 14564335817) (lf 7852679253) (lf 15436374118)) (node (lf 1859747) (lf 132505178595473) (lf 3260711) (lf 117661569302606)) (node (lf 3288719403) (lf 6241820701) (lf 3309923) (lf 3288719403))) (node (node (lf 5301985291) (lf 401441) (lf 68727060930667) (lf 102265050841116)) (node (lf 14698127499) (lf 129207314800843) (lf 25233883240) (lf 11677769774)) (node (lf 96218610196615) (lf 118211795902611) (lf 3350935) (lf 138552827412566)) (node (lf 7583703085) (lf 6376087639) (lf 3506545) (lf 7583703085)))) (node (node (node (lf 1335443) (lf 100617462112403) (lf 958565) (lf 3473791)) (node (lf 5570453523) (lf 1876181) (lf 9298240007367613317292) (lf 113260301500446)) (node (lf 8117414157133615890572) (lf 1695823) (lf 3293443) (lf 12482797626)) (node (lf 90068884478223274941366282) (lf 47834326425623) (lf 3342667) (lf 133056342933606))) (node (node (lf 92918464454791) (lf 1414163272303001642) (lf 15504007335) (lf 128652524994576)) (node (lf 87421443301523) (lf 127008023109831) (lf 64329148555347) (lf 1597475)) (node (lf 88521357631633) (lf 7583965263) (lf 3391773) (lf 1597541)) (node (lf 7315267629) (lf 1558297154224275530) (lf 3473755) (lf 7315267629))) (node (node (lf 42333143965709) (lf 8389107757) (lf 1925227) (lf 1245285)) (node (lf 7969714099905612644488) (lf 1663051) (lf 134706483601589) (lf 16107462768)) (node (lf 1417385) (lf 1080978823225868432) (lf 3522863) (lf 126457662455886)) (node (lf 97318524510375) (lf 105181121517887267174711324) (lf 3211625) (lf 97318524510375))) (node (node (lf 5301985311) (lf 614467) (lf 68726792478765) (lf 117658213859356)) (node (lf 12550660235) (lf 8043708269824413548682) (lf 1711436585663037500) (lf 131953073193006)) (node (lf 127005338427527) (lf 8929206032956583854226) (lf 3473729) (lf 128657491050586)) (node (lf 132503030849709) (lf 6376054815) (lf 3342709) (lf 132503030849709)))) (node (node (node (lf 73735) (lf 133603213598867) (lf 2007269) (lf 86871082516496)) (node (lf 1466515) (lf 56630151028807) (lf 62129722499121) (lf 15369224222)) (node (lf 10738720918) (lf 5302214727) (lf 3482023) (lf 119859250413626)) (node (lf 129205167055019) (lf 12617996332616565440534) (lf 3211601) (lf 138554169589866))) (node (node (lf 110511187435657) (lf 103916399648939) (lf 1908841) (lf 10470227996)) (node (lf 100615985504407) (lf 1646665) (lf 1666395641519816754) (lf 13825761358)) (node (lf 1335331) (lf 7583965257) (lf 3178789) (lf 15704342595)) (node (lf 15906218155) (lf 120960977617098) (lf 3318163) (lf 15906218155))) (node (node (lf 2080514059) (lf 139100906021045) (lf 1630362445917274154) (lf 16107372656)) (node (lf 972865490711117960) (lf 50033081278475) (lf 1990887) (lf 16912769148)) (node (lf 1876141) (lf 63228026200147) (lf 3309875) (lf 138552290541646)) (node (lf 11812593830) (lf 139103053717661) (lf 3178861) (lf 11812593830))) (node (node (lf 5436219409) (lf 1663171) (lf 110016824868412175078228012) (lf 126454307012636)) (node (lf 14698373259) (lf 6241755211) (lf 139104597410012) (lf 1491011)) (node (lf 15637749927) (lf 7852499029) (lf 3195205) (lf 15435874405)) (node (lf 132503030833297) (lf 193520355475488) (lf 3449251) (lf 132503030833297))))) (node (node (node (node (lf 1138823) (lf 1080961229026295952) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 936836693155217544) (lf 1679555) (lf 139104127639757) (lf 10603487262)) (node (lf 981886983818330250) (lf 14027432139) (lf 1139544861982818492) (lf 1491045)) (node (lf 58827026571307) (lf 14832836821) (lf 3162439) (lf 16108003440))) (node (node (lf 4765048839) (lf 16443154611) (lf 1612345848116297766) (lf 9664225296)) (node (lf 99516339658901) (lf 98530627489893313900199942) (lf 132507057660081) (lf 138549069316126)) (node (lf 2214846481) (lf 114363102478534) (lf 3244303) (lf 133053390143546)) (node (lf 8633913990596238000266) (lf 119311441666201) (lf 3342675) (lf 8633913990596238000266))) (node (node (lf 614411) (lf 1548349) (lf 13282160193960349040712) (lf 1491096)) (node (lf 100615985488019) (lf 14564270279) (lf 1099011914909499570) (lf 1335397)) (node (lf 1368227) (lf 114912858316945) (lf 3326245) (lf 16241942642)) (node (lf 15906218125) (lf 6241869853) (lf 3514795) (lf 15906218125))) (node (node (lf 5301985297) (lf 851282596235411612) (lf 129758144315562) (lf 10940022812)) (node (lf 12550643859) (lf 120410416455883) (lf 1761463) (lf 113261375242286)) (node (lf 1324083581831888902) (lf 102157552558725185994768402) (lf 3506491) (lf 128657222615126)) (node (lf 7583703087) (lf 778327) (lf 3375473) (lf 7583703087)))) (node (node (node (lf 1204363) (lf 1378133375235407890) (lf 827491) (lf 3383707)) (node (lf 1204243) (lf 1876169) (lf 9298240007368016167116) (lf 102265185058846)) (node (lf 12684894365) (lf 15906513101) (lf 3195139) (lf 16107618416)) (node (lf 58827026554891) (lf 16443416725) (lf 3162443) (lf 16913309820))) (node (node (lf 13356032135) (lf 100617260679318) (lf 15638257831) (lf 119856431841296)) (node (lf 47830836371463) (lf 127007486189767) (lf 132506990543024) (lf 1491107)) (node (lf 270365) (lf 1712209) (lf 3277079) (lf 14362894422)) (node (lf 3020251149) (lf 12765570287955625001034) (lf 3490135) (lf 3020251149))) (node (node (lf 1400971) (lf 68723570860077) (lf 1080992019110461640) (lf 13825671246)) (node (lf 118209782210711) (lf 15638077641) (lf 13724936101522781798484) (lf 15704342563)) (node (lf 160535408902178) (lf 132505178579089) (lf 3162411) (lf 119860592590926)) (node (lf 3288719399) (lf 8389369933) (lf 3342691) (lf 3288719399))) (node (node (lf 3154370567) (lf 175925887369248) (lf 62129722712141) (lf 10469531676)) (node (lf 14698373277) (lf 120410416439435) (lf 2072701) (lf 15369355310)) (node (lf 100616656707719) (lf 133605361361107) (lf 3375425) (lf 14630559834)) (node (lf 7583703057) (lf 6376087631) (lf 3391859) (lf 7583703057)))) (node (node (node (lf 1597587) (lf 102816619585683) (lf 1876195) (lf 3506559)) (node (lf 1220755) (lf 1026937276964864194) (lf 1974385) (lf 117658348077086)) (node (lf 1302559) (lf 44535523139655) (lf 3326211) (lf 13087752250)) (node (lf 102816082665643) (lf 1540282755446358086) (lf 3457359) (lf 138553901154406))) (node (node (lf 92919001325703) (lf 172627352576050) (lf 127008828350631) (lf 131951059927056)) (node (lf 100615582834835) (lf 118211393151111) (lf 64329148424243) (lf 1335363)) (node (lf 88521357598865) (lf 5436465169) (lf 3408159) (lf 1876163)) (node (lf 7315365933) (lf 14832853203) (lf 3490139) (lf 7315365933))) (node (node (lf 86321394720907) (lf 8389107741) (lf 58830516477995) (lf 1876120)) (node (lf 972865490711134356) (lf 50033081294923) (lf 139104664330421) (lf 16241279011)) (node (lf 1482921) (lf 1728595) (lf 3211569) (lf 128656685744206)) (node (lf 96768768688294) (lf 139103053766869) (lf 3309929) (lf 96768768688294))) (node (node (lf 9961593097067841011718) (lf 680003) (lf 68727060930637) (lf 119857237147676)) (node (lf 14698143883) (lf 8634004080183119200394) (lf 1711436585662906428) (lf 133052584837166)) (node (lf 8486285992611741450374) (lf 1744981) (lf 3506497) (lf 131956025983066)) (node (lf 97318524493969) (lf 6375989279) (lf 3252619) (lf 97318524493969)))) (node (node (node (lf 188423) (lf 8929043885775664726162) (lf 1892455) (lf 10939924496)) (node (lf 1728659) (lf 56630687899719) (lf 1657386792527921232) (lf 126454441230366)) (node (lf 1318945) (lf 12322848423588720623686) (lf 3514795) (lf 12483076154)) (node (lf 129204361715851) (lf 14564384967) (lf 3244369) (lf 133057014022256))) (node (node (lf 900812294652559497) (lf 12685107379) (lf 7584161895) (lf 10604445726)) (node (lf 118208171548823) (lf 5436416071) (lf 1666395641519685682) (lf 14362001443)) (node (lf 319523) (lf 5436416017) (lf 3195173) (lf 15705071722)) (node (lf 12685025453) (lf 1810525) (lf 3375457) (lf 12685025453))) (node (node (lf 2080514055) (lf 139100906021037) (lf 1630361895557480490) (lf 16241590386)) (node (lf 10671595667) (lf 58829979607051) (lf 1990871) (lf 12215238702)) (node (lf 1876149) (lf 63228026216531) (lf 3326259) (lf 119861129461846)) (node (lf 11745444006) (lf 139103053652125) (lf 3244397) (lf 11745444006))) (node (node (lf 44533509398541) (lf 1728707) (lf 110016824881924623227781164) (lf 128653330300956)) (node (lf 837756402579685514) (lf 7315497035) (lf 139104597409980) (lf 1597622)) (node (lf 11879653513) (lf 14564368595) (lf 3227973) (lf 15436914790)) (node (lf 132503030800529) (lf 1585318752055590944) (lf 3187075) (lf 132503030800529))))) (node (node (node (node (lf 1204359) (lf 1080961228892078224) (lf 8634112179769926238370) (lf 3441021)) (node (lf 936845489248239752) (lf 1745091) (lf 139104127639725) (lf 10940039198)) (node (lf 981886983952547978) (lf 14832738507) (lf 3129438) (lf 1876150)) (node (lf 58827831877675) (lf 16443449557) (lf 3211591) (lf 16241279077))) (node (node (lf 13355786375) (lf 16443220149) (lf 1612345848116068390) (lf 13087408144)) (node (lf 117108525703317) (lf 98531217785703672605851654) (lf 132506789224625) (lf 11677319203)) (node (lf 270367) (lf 13960339658) (lf 3293455) (lf 138550948364346)) (node (lf 1417261) (lf 119311374647496) (lf 3359063) (lf 1417261))) (node (node (lf 5033517067) (lf 4094124077) (lf 132506789404873) (lf 12483493946)) (node (lf 118208171532435) (lf 15638012103) (lf 2007157) (lf 1876131)) (node (lf 1400995) (lf 132505178595529) (lf 3162407) (lf 16912449603)) (node (lf 1433647) (lf 68725718605853) (lf 3539297) (lf 1433647))) (node (node (lf 3154370571) (lf 499761) (lf 129207784521898) (lf 95667980976156)) (node (lf 14698127507) (lf 129206509478091) (lf 133056343752886) (lf 117659421818926)) (node (lf 1324114368157466630) (lf 102158438020455122562727954) (lf 3522875) (lf 131955757547606)) (node (lf 62125695688721) (lf 778319) (lf 3457393) (lf 62125695688721)))) (node (node (node (lf 1335435) (lf 1378164161560985618) (lf 860261) (lf 3408255)) (node (lf 3422740499) (lf 1745101) (lf 8855504637150434525356) (lf 10603749406)) (node (lf 14832378013) (lf 15906611405) (lf 3227907) (lf 16241836146)) (node (lf 58827831861259) (lf 9003002018649834406036) (lf 3195211) (lf 128658296356966))) (node (node (lf 891803995751907463) (lf 1531963) (lf 128108608413863) (lf 15369109520)) (node (lf 1252017190627065862) (lf 113812943986823) (lf 132506722107568) (lf 12482723875)) (node (lf 270353) (lf 5436465229) (lf 3293463) (lf 14630469699)) (node (lf 7315234859) (lf 1558297154291458130) (lf 3359067) (lf 7315234859))) (node (node (lf 1663115) (lf 68723570860061) (lf 1049465172316979368) (lf 14362542166)) (node (lf 7896026205551422750854) (lf 15638143177) (lf 139104664576213) (lf 15704809578)) (node (lf 1417379) (lf 132505178546321) (lf 3309867) (lf 13825253454)) (node (lf 3154468903) (lf 6241755165) (lf 3424615) (lf 3154468903))) (node (node (lf 5301854215) (lf 1597507) (lf 62129722712109) (lf 13087506460)) (node (lf 12550660243) (lf 129206509461643) (lf 68727329366109) (lf 126455514972206)) (node (lf 100617059360903) (lf 120410953375891) (lf 3408193) (lf 15369715802)) (node (lf 11216124826914795126800) (lf 6376087583) (lf 3424627) (lf 11216124826914795126800)))) (node (node (node (lf 873787397950750854) (lf 133603213631667) (lf 1908965) (lf 3539327)) (node (lf 1237139) (lf 1630279) (lf 62129722695761) (lf 119857371365406)) (node (lf 2214846487) (lf 5436465227) (lf 3350935) (lf 113262180548666)) (node (lf 129204361732267) (lf 1540282755446358038) (lf 3490127) (lf 131957099724906))) (node (node (lf 110511187370119) (lf 172627352576042) (lf 15503777959) (lf 133050571571216)) (node (lf 118207768879251) (lf 127007486173319) (lf 63228563054643) (lf 1597603)) (node (lf 88521223381137) (lf 7583965261) (lf 3440927) (lf 15435874371)) (node (lf 11879686315) (lf 14832853195) (lf 3244381) (lf 11879686315))) (node (node (lf 95118293082253) (lf 11658900734477227884572) (lf 1630362445917470794) (lf 15436284006)) (node (lf 972861642219094152) (lf 58829174317131) (lf 1135041812513980596) (lf 16241680498)) (node (lf 1876137) (lf 50033618231379) (lf 3162419) (lf 131955220676686)) (node (lf 96768768688294) (lf 139103053766861) (lf 3391851) (lf 96768768688294))) (node (node (lf 9961593105863934033926) (lf 811075) (lf 68727060930605) (lf 10469810204)) (node (lf 14698373279) (lf 8634058123378647646346) (lf 1711436585126035516) (lf 138550143057966)) (node (lf 8486322021408760414342) (lf 6241820755) (lf 3522881) (lf 133055537627226)) (node (lf 132503030849705) (lf 6241787937) (lf 3375481) (lf 132503030849705)))) (node (node (node (lf 319495) (lf 8929061900174174208146) (lf 57731273482311) (lf 95667175669776)) (node (lf 86321931657363) (lf 56630687948871) (lf 1657386792527921200) (lf 128653464518686)) (node (lf 2214846493) (lf 114912858300615) (lf 3547567) (lf 126456320278586)) (node (lf 129205167022219) (lf 14430134471) (lf 3260753) (lf 138554572243056))) (node (node (lf 1138699) (lf 12685107371) (lf 62129454243913) (lf 1245219)) (node (lf 100615582834823) (lf 7047094345) (lf 1666395090623021106) (lf 14362632278)) (node (lf 352291) (lf 7583965201) (lf 3227941) (lf 16107044931)) (node (lf 11879686285) (lf 6241869909) (lf 3408225) (lf 11879686285))) (node (node (lf 5301739527) (lf 139100906021021) (lf 130307900137643) (lf 16912679036)) (node (lf 10671595659) (lf 99739700883462732043010058) (lf 1990839) (lf 102266258800686)) (node (lf 1026919682631073954) (lf 50033618214931) (lf 3359035) (lf 14362124374)) (node (lf 1450033) (lf 995415378645057692) (lf 3309933) (lf 1450033))) (node (node (lf 114910844559501) (lf 1859779) (lf 139104396091627) (lf 131951865233436)) (node (lf 981871590655541386) (lf 6241787981) (lf 139104597278908) (lf 13825917006)) (node (lf 15637815465) (lf 14832804051) (lf 3260741) (lf 15704342629)) (node (lf 797232803100295312) (lf 193520355377184) (lf 3219847) (lf 797232803100295312))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187a3d1c41108f5 0xc723d2c1ed03ca 0x108a3d3c33307ce 0x10923d4c27104ee) (w 0xa523d5c13d0286 0xcb419347ad8596 0xcac16183268f5f 0x1ece3d284a28f63)) (q (w 0x15b23dac0610c61 0xd1419347b78c1a 0x15de28f85768f73 0x15c43ddc5fb0bf1) (w 0x1efe16683288f7b 0x17023e0c3a50529 0xffa2e0c5f90bf6 0x13aa2fcc12707d2))) (q (q (w 0x182c28347c3887a 0x183430547c58a42 0x1f2628385bd0f8f 0x18342af47cb87fe) (w 0x1e4419f86308f9b 0x1a8419f861a8f9f 0x16042dd85428fa3 0x17423e9c283029a)) (q (w 0x1f5e21487d58a36 0x1f0c28387c70bed 0x1f6617583ba8f8f 0x1f6e13d827f08c1) (w 0xcaa3eec2970655 0x1f8600b87df856a 0xca23d6c3050f59 0x18342f247e3860a)))) (q (q (q (w 0x1f9628384a30c16 0xd161a283490529 0x11ec29f85f50bb9 0x66c0ee4349829a) (w 0x1f9e196832888f7 0x1fa63ba83c50cfd 0x185a3f5c6150a0d 0x14e629c85070a3e)) (q (w 0xca23f6c2490cfd 0x25c08d47ef852e 0x1fce05c811a8fe3 0x1fd61f183e50eb9) (w 0xffa3d9c43d0f65 0x16f41ff47f7823a 0x52410d80168ff3 0x155e2fe85568437))) (q (q (w 0x83e0a6820f0a76 0x15b23fdc1f303b1 0x11fc25447cd8f9a 0x19c4175867c8ffb) (w 0x11fc23047ff8cea 0x180c30285be9003 0x201605e811a9007 0x201e39686bf002d)) (q (w 0x15d4404c5c50b85 0x16562f485949017 0x5a2cbc5c50b2d 0x16ba406c0e701d6) (w 0x203e2de85af8c1a 0x158228ec51d0ac9 0x14742da45658c0a 0x1ac4406871a8a3b))))) (q (q (q (q (w 0x1b0c00b480d8e2a 0x39407486c38e62 0x5a406c80d01da 0x5a408c6db0e92) (w 0x141a358c7150d62 0xe8c3e046118c22 0x1c56405826c8747 0x406081800d0201)) (q (w 0x40e008801501f9 0x5a363c6c7002d 0x202e07887c181ea 0x204e13d827d0775) (w 0x115a40ac3e30edd 0x13ea40bc40d0822 0x16aa40cc4190836 0x14de29b85ab8bf6))) (q (q (w 0x5a2d3c60d0b4d 0x206e37e860d8d5a 0x154a40ec5e90c25 0xf5c14a45538a3e) (w 0x20863028602903f 0x208e3b086bf02bd 0x13f2412c5790505 0x57a413c4190836)) (q (w 0x151236dc78d0db6 0x1c6228bc14d0a2e 0x3bc361454587ca 0x75a3c6c0f701e6) (w 0x66c23248298336 0x20b60b881da9057 0x16a4417c6050b61 0x20c615583288b53)))) (q (q (q (w 0xeea15cc2790571 0x5c40ee483385da 0x1e4c1ae8770906b 0x92c1248682906f) (w 0x9b43db860a9073 0x1ede12a860b8a0e 0x20ee38f82490cf5 0x20f634082490e49)) (q (w 0x5a41fc43d084d 0x5a354c6a90dc6 0x1a52420c7290d76 0x1a7a421c3e507d2) (w 0x211e35188458802 0x113a0bac14502e9 0x212625684ab059a 0xe9a30ac5c50c29))) (q (q (w 0x12ba146c28d0526 0x179a149c2cb059e 0xc3424942cb8a36 0xa3c1a942cf8832) (w 0x2cc3e0484b8516 0xca2426c11b0172 0x62c11b484f856e 0x17ba429c24f10a3)) (q (w 0xad419445ef8bf6 0x215e15a802e90ab 0xa1c40980e307c1 0x31c00b4287850a) (w 0x106424843e18196 0x25c06587c08923 0x6540ec47c18236 0x216e16987dc90b3)))))) (q (q (q (q (q (w 0x474426c84d0c9d 0x17f4284485d8d7e 0x534001853b10bf 0x6160c2818d10c3) (w 0x1daa0c6c6050bd9 0x132435245ed8992 0x1c0426f876890c7 0x139426e870e90cb)) (q (w 0x8b2432c86510cf 0x142400148698412 0xb0c15c45098a16 0x32406280168a17) (w 0x21b6015832890d7 0xc9a437c4c90979 0x692285c32b0a16 0x3d44354871836e))) (q (q (w 0x77c0ec86e690d7 0x8dc13681e30306 0x4d42af856f0c56 0x180c32785210a32) (w 0x46c26484f50c02 0x217435f886b10ca 0x14861e8824b07ca 0x157e0ee887103b5)) (q (w 0x151433985210e01 0xf943b580f701c6 0x14863fa8843050e 0x157c0a2814703b9) (w 0x1f363e682368abf 0x217629084e50c89 0xee41d087070745 0x183415a832b05ca)))) (q (q (q (w 0x217405e80f501e2 0xa1e143852109ca 0x13941d1c3e70dfd 0xa1e290828710bb) (w 0x21c61f183e70e99 0xa1c27283e30e05 0xb9419542878a42 0xfa4272868a90e7)) (q (w 0xa1e290828710eb 0x159a290c3470529 0x132427a451f8a3e 0x21de07b87188acf) (w 0x1c0a43cc2eb0fbd 0x1f8243dc7f509ca 0x105420447e181e2 0xbac1d1487d8296))) (q (q (w 0x21fe12584f28747 0x2206026804f08cd 0xd42441c2eb0655 0x221625584ad059a) (w 0xbac443c3e50e95 0x128a444c3e70fea 0x118a0f3c33f03ce 0x131c27d488b88fe)) (q (w 0x223e01681da911b 0x2246280838b07bd 0x13f2449c19b03b1 0x91427f48919122) (w 0x225e23f84fa912b 0x13941f183a310f5 0x3d43f043a39112 0x9b412488768fc3))))) (q (q (q (q (w 0x12742f3851b0ae6 0x1d9c21e833f03da 0x11a423f862b0ce6 0x193c23081350262) (w 0x1d8435f872d0812 0xa1c27184e50ec6 0x2194258811d0746 0x1f8437f41ed87ca)) (q (w 0x7b437e87010d5a 0x7b61d183e707ca 0x210a2f3c3e90d15 0x7b60f687e190ea) (w 0x21f423381470f81 0x1c0437e84dd09c2 0xf942f383a303da 0x1afc396884c8747))) (q (q (w 0xf941d184e51086 0x138c20441ed83da 0xf8c43d43a389be 0x207a0f6c1ed0bcf) (w 0x207e1dd87c187aa 0x1ca2405c2b11015 0xf9c443484387ce 0x21d6234888c909b)) (q (w 0x1f0441948778972 0xbb4195839f0556 0xaac3e048338022 0x21ee19583bb04f2) (w 0x158c2f4c5e90bb1 0x140411384fa910f 0x6ec0e081d89113 0x6e40de81d8911b)))) (q (q (q (w 0x226e44685011133 0x21ea44ec17903b1 0x9e407a80f10d8e 0x77243dc2b5073e) (w 0x22862af889f809a 0x1f84143887b0bcd 0x1d4440582948bcf 0xf541eb83e70d76)) (q (w 0xa1c2f388710776 0xe7e1cf82790fc2 0x140427d822709b1 0xedc14785e78612) (w 0xa1c43882f50ea2 0x1aee02784dd03da 0xbdc14783070bcd 0x13740f68287102a))) (q (q (w 0x1aec15a860c8bcf 0x179c07884e507ce 0x1f8413c839f009e 0x116c4438236873f) (w 0x12940ec86f50316 0x11a40e1848f034a 0xe1c27f84fb048a 0x1c941f083a10f5a)) (q (w 0x13740f687990dae 0xa1c40c87e101ee 0xf9c35d832905ca 0x13c2f383b70772) (w 0x2142306c39f05a6 0x76428d86dd0ac6 0x115c0d284a50bb2 0x91423481c3091e))))))) (q (q (q (q (q (q (w 0x1eb41c384ff09f6 0x1be41f084010742 0x183438586ad0e12 0xf9c35d82e50652) (w 0x3dc1db83b91032 0x7b4143804f0bce 0xe7c27084e50fc2 0x18142eb43e185a6)) (q (w 0x183612482348bcf 0xe7c1f0832b10b9 0x9ec195884287c3 0xeea1cfc39f07c2) (w 0x13ea1f0c3d506da 0xf5c18683bb0986 0x11621f0c3e1052a 0x1b9c0c58237110e))) (q (q (w 0x91423488a10802 0x13fc27d802d0ec6 0xe04403854509c6 0xdc407a80f70e02) (w 0x1da43e083bb01e2 0xa1c3b2876107c2 0x9e43fa87e103da 0x213419583270586)) (q (w 0x8da1f0c3e5073e 0x176428d85630492 0x1ab61c083708987 0xca2261c4c308b5) (w 0x129424746bb868e 0x1fd407b87e08f5b 0x21ac380480b873e 0x1fd41f0827b0fc2)))) (q (q (q (w 0x20561cf83e50d7e 0x116c12284690a01 0x15862eb8561046e 0xca40af87ad1111) (w 0x226c0ec802d02d6 0x60c0c586e71142 0x175e35f87610eca 0x228444d816b1045)) (q (w 0x193c09a862a9087 0x210c373826d03c6 0x116c23484fb044e 0x8dc2b1851b0bb2) (w 0x15bc08d811d048a 0x5c2eb85610a32 0x9ec17686bf01e2 0x1fd41db884d05ca))) (q (q (w 0x202c2a287e1102a 0x7b41cf83e50eca 0x146614383e105a6 0x146428084690985) (w 0xedc00b86730bae 0x202c2a280f101c6 0xbb41f287650d7e 0xf8413d82d305ca)) (q (w 0xa1c1cf87f5109a 0x12a20f6c7e103da 0x11a422b4287888e 0xf8623484a8873f) (w 0x1682223c38b0a01 0x17f42c644c38bfa 0xa0c16f85790a33 0x1586264875a8a37))))) (q (q (q (q (w 0x158e37981e30c69 0x158a2c6c1c703ca 0x11ac27b45638f4a 0x175e23584a08b43) (w 0xcaa2e7c5fb0b9d 0xaac19045d98566 0x1e960ac82068d7f 0x12a4256817f089d)) (q (w 0x8140a982028fc3 0x81602783268407 0x116a3fac19d03b9 0x9e4195480b8bd2) (w 0x192c3208016902b 0x192e13d88148c83 0xa0c001885f0af1 0x20561c384fa8af3))) (q (q (w 0xfea203c415080d 0x17142f547158e2a 0x210e03086208bd7 0x21f2426c4ff0ded) (w 0x181429a4435886a 0x21763e483fa8a6b 0xeb442fc82f0c1d 0xf8c1e1886b8a0e)) (q (w 0x1374270840890e3 0xb5416d85788813 0xeec02782f485b7 0x10ec26384ea85eb) (w 0x221e235845690f7 0xec408c85350b61 0xd7c1ab85788a6b 0x228621d84ae8b63)))) (q (q (q (w 0xb641d848a383be 0x229e13483fa914b 0x22a611282270485 0x772455c3c30761) (w 0xb4c193489d913a 0x132445384f4915b 0xebc40783fa914f 0x14542b58592915f)) (q (w 0x1182458c00305c2 0x22d617388b3890a 0x170a45bc1350235 0xcec24e45c38bd6) (w 0x14e408c443f887e 0x17ae199849c8a73 0x217245cc33107fd 0x5e40ba48bb877a))) (q (q (w 0x141c30a85ac917b 0x183e30785068c2b 0x199a45fc3d110b9 0xf0c1e286f704be) (w 0x21361e1884d1183 0x230e32180a901a9 0x180e30186050c1d 0xf0c42e48c589e2)) (q (w 0x21361de884c918f 0x190a2c1c5830505 0x20742e848c981aa 0x1bcc21e84230a0e) (w 0x207606186428ba3 0x1b722d6c5c50b59 0x147c30b48cb89be 0x233e2838239119b)))))) (q (q (q (q (q (w 0x234614b832d0641 0x108a469c7c907f1 0x201432148d5887a 0x235e08e81270d12) (w 0xc9a2bec57d0505 0xa5c19248d985de 0x16062c08282864b 0xfea2e0c5c109d5)) (q (w 0x184c28348db8242 0x16d62e285b48c27 0x1bca2e2c8cd0a0d 0x174437748cd8f8e) (w 0x233646686ee8ba3 0x8d246ec0bb0235 0x207436e48df8b8a 0x238627d86f6903b))) (q (q (w 0xff2471c3bd0786 0x217c1d748e58f92 0x10ec255485f8a0e 0x23a614f831c91cf) (w 0x682475c29f0f4d 0x21f2476c23b0372 0x9e421a487d84fe 0x101e0a58406886b)) (q (w 0x136210fc149043d 0x52c20544d98836 0x8760a4821c8817 0x6821b9c27d06e5) (w 0x51c0d241a1828e 0x68e0a381a2834b 0xdc2179c27b05e5 0x5140bb437184fa)))) (q (q (q (w 0x135e20d84d682ef 0x123a17bc27b05ed 0x105c226448f8832 0x114620b8450889b) (w 0x1232249c4190925 0x105c227448d8832 0x9f613e86ac889f 0x10221d1c14b0745)) (q (w 0x52447644098296 0x64e09f81928d5b 0x1332222c40f0889 0x9c415444cd8826) (w 0xb8e13982e28553 0xb7a170c27305c1 0x50410642df84e6 0x59609e8164841b))) (q (q (w 0x11e223ec41108f9 0x9d41b344798822 0xd9613a836486cf 0x59a0c8c13f0321) (w 0x9c41534167827a 0xa9613882a4854f 0x1012201c1430805 0x10643d644058286)) (q (w 0x4661f781188f5b 0x83a455c3e31155 0x9cc458420f8282 0x61609f81849163) (w 0x231a16dc27305b5 0x9d42d848c787c6 0x22be1f188ae8b63 0xa289c5130005))))) (q (q (q (q (w 0x143400145158a2a 0x143e28780028a1b 0x532001c5110005 0x14f40a645118a76) (w 0x14f629f814c8a77 0x53229fc5410299 0x15ec141414d8a86 0xa0e2bf82828a83)) (q (w 0x141a160c58b0581 0x181429945078c2e 0xb062fd82c08a67 0x14a22a1c5fd0b09) (w 0x17f42a345298bfa 0x15362fe854c8a8f 0x14322bdc5ff0b1d 0x17fc29d450d8bfe))) (q (q (w 0x15062ff85408a77 0x143a2bfc5f50b91 0x17d429e450f8bea 0x15f62fa857c8a7b) (w 0x167a2a5c5e30a95 0x178c00145858bc6 0x14fe2f1853e8007 0x149a141c5e30505)) (q (w 0x16ec29745278b76 0x16262dd85888a5f 0x1602289c5bb0a25 0x15ac2a845818b76) (w 0x15762b5855c8aa3 0x5a28ac56b0a29 0x54400b4145828a 0x52e0a5801682a3)))) (q (q (q (w 0x5a09dc13b002d 0x52400b4147828e 0x53e0a780168293 0x5a2b5c6b5002d) (w 0x1a1c00b458b8d8a 0x167e36580168b1f 0x5a2ddc6d7002d 0x199400b45c98da6)) (q (w 0x17d636780168bc7 0x57a00bc61d002d 0x3c0af40098012 0x4e009815e801f) (w 0x100a0afc6b702bd 0x9dc202440384ee 0x100e206840284ef 0x1b1a13bc40d04ed))) (q (q (w 0x9fc20344058e6a 0x102e20a840a880f 0x10221d1c27f0745 0x9fc0a5440984fe) (w 0x4ee359813a8297 0x162a137c26f0ad5 0x1cd40af456b8e66 0x162e18687ac82bf)) (q (w 0x167a2c7c6910b1d 0x1d142dd459f8e72 0x17263a085c88b77 0x17d22f1c66f0bc5) (w 0x189c00b45f58e7a 0x14d61f78534802f 0xeca2a2c5450f95 0x23a22fdc60f105e)))))))) (q (q (q (q (q (q (q (w 0x113c25745fd85b2 0x17fe24881c102a6 0x240a446058fc2 0x20bc3074617801e) (w 0x189e16c886a8c3b 0x68a332c4410fa5 0xb94193466f809a 0x1ace24487e08d0f)) (q (w 0x12a425781c10921 0x221c2f486128d6b 0x145235bc6f10de6 0x145a362c0ad0156) (w 0x15b413646c784a6 0x4c00486a88d97 0x1c08246cf801e 0xb6e1b182da8da7))) (q (q (w 0xca236bc60309e9 0xbdc399c0050572 0x1d060dd84928e6b 0x23223a2c46108ce) (w 0x2a408d47ad903a 0x21ae27186dc903b 0x232623c85810bbd 0x1112474c4e10ddd)) (q (w 0x46a476c53b0ba6 0x1fbc1cc48ef8192 0x1f741ca48f18b56 0xee61dc83268fbb) (w 0x11d623b84750fa5 0x182a479c2eb0e89 0x132447048f58496 0x89c28048e1898e)))) (q (q (q (w 0x140411384d891ef 0xc1c23048f989f6 0x115c0d7847c91f7 0x1b3a47fc45d11fb) (w 0x230428046cf8dda 0x232c37a48c1877a 0x240e16c83b29203 0x11fc378860f105e)) (q (w 0x16ac4618396920b 0x238c47c838d0c22 0xd7448284b1077a 0x8415448c38dca) (w 0x8da3d3c7a70553 0x53436f82450352 0x1bac263884d09fe 0x12e2426c3bd0d4e))) (q (q (w 0xb64201884d0756 0x16042c385cb0f4e 0x128421e84430a82 0xf0437086eb093a) (w 0x141c28f8333077e 0x1fac2cb86110bde 0x1eb21d5c7c50bca 0xe3647188f9071a)) (q (w 0xe4425883ab08d2 0x12c41c643ab877a 0xccc469438d877a 0x111622284ea8f4f) (w 0x18443dd84010966 0x15f42e985dd11fe 0xb64313835b0a82 0x1bba3d6c60f0bce))))) (q (q (q (q (w 0xe5414f884d90d6 0xeac373835d11a7 0x115a1d5c6110b56 0x11fc37882d90802) (w 0xe3437788ff88d2 0x1bcc46186e709c2 0x1b9430785e70756 0x11fc43587e0871b)) (q (w 0xcc419787ad0de2 0x1fac40483f9065a 0x1bdc37086eb0dda 0xe341d5c7a70de6) (w 0x1bdc37486e51202 0xf6c1ee8294871b 0x230e0de850087bb 0x1bca483c4dd0de9))) (q (q (w 0x145c2f049098f4e 0x127421e884c9217 0x1bcc30982cb0666 0xe1c47c490d8dca) (w 0x12c4486846911c6 0x1b944848901077a 0x98427e43878dee 0x13ac09684c70cce)) (q (w 0x7f40fd843b0d9e 0xcd430f84ad0952 0x20243dd83f9065a 0x1bdc3f5861110ba) (w 0x20561c2881491c7 0x1b3e0fe81fb0d9d 0x1ba437283ab1201 0x23fe47f88e88757)))) (q (q (q (w 0x23fc373835d1209 0x23e2482c60f0bce 0x24042588905102a 0xe341c383ab077a) (w 0xe1e37b86e90dca 0xfe4198832f0f59 0xeae1e187a6871b 0x110c3d6c1eb0fa5)) (q (w 0xb2c199849d0942 0x24161df83c10c26 0xe1a484c0dd0d51 0x24361d583a90626) (w 0x12c447c84691209 0x20243fb890d0516 0x1e9c1de83330fd6 0x1b8435383ab0dee))) (q (q (w 0x177423c43ab8dd6 0x241627087e08fef 0x238e37b847f11c5 0x13ac278843b07c1) (w 0x18443dd88e30992 0xfe4196860f1042 0x5321f0c7eb1012 0x13242c084f108e6)) (q (w 0x1bc4313838d06b6 0xfe4198832f07c2 0x1fac30788091042 0x1bcc35386e10dd6) (w 0x23fc37b438d8756 0x13c614588f887c3 0x1bdc08e88e3870e 0x187c09b88e291ff)))))) (q (q (q (q (q (w 0xc4c47f83ff066a 0xea41f086430dee 0xf863f588090962 0x238e23f89030de1) (w 0xcd430f81370c85 0x13c41c3811d07fe 0xf84373835d11c6 0x183c2da88090bce)) (q (w 0x12c41d483130fd6 0x1bdc1e28667077a 0xeac379838d0786 0xb1c16184a8870f) (w 0x12b416684aa8587 0xeae129814c871b 0x2402154c2a90639 0x741cc4387870e))) (q (q (w 0x133427542a18542 0x1bd426d86ee87c3 0x13c626d86f4899b 0x1b8c23f848905e9) (w 0x6c0b248e38626 0xcc422082c1084e 0x1b84375854b0506 0x16041d5401b8b9e)) (q (w 0x132427584f30882 0xf3400d85a306ce 0x1bac23488e30dee 0xef437486a70dc2) (w 0xd5430788210f76 0xe541cc809106ee 0xa0e14f86110b56 0xb0617f82fb0639)))) (q (q (q (w 0x12a425586cf06a1 0x10ec47c828b051e 0x13ec263822709d6 0x17c28a42278a02) (w 0xd3c18e861f008a 0x1a9c37084a9065a 0x1bb419687e080bf 0x7428a43ab883a)) (q (w 0xeaa2a5c31d008a 0xe54048854b00be 0x1a9c373829f0732 0x10ec22085830dc2) (w 0x89c37b84c909d6 0x6c2d183670962 0xddc04882830582 0x1eec2cb83950732))) (q (q (w 0xa7c30887eb0b56 0xe1c18986e10dd6 0xd9a00dc6e7077a 0x17e1ca83990122) (w 0x152a00dc01b1099 0xa641ca839906c2 0xf4c2db85b90afa 0x45c07186888507)) (q (w 0x169214cc397022f 0xe6404883670a96 0x6c427943ab872a 0x16040a684770942) (w 0x1eec26484eb0886 0xb2c30788210c22 0x13bc27544778c26 0x11dc278454b893a))))) (q (q (q (q (w 0x1bbc35386e10dd6 0x9ae13584a088ef 0x152c21e84770de5 0x18443dd83cd0792) (w 0x1bcc19986130596 0x152e181826a88ef 0x1b84375812d0506 0x18442d583330d4e)) (q (w 0xffc30982cb0b2e 0x13c419987eb1012 0x1b9c00d84770de6 0x16dc1e94283870e) (w 0x4b42a583d38afa 0xa0e14186ee88ef 0x17441ca84b30755 0xa0c20e829f0f86))) (q (q (w 0x1b9c1c386a70dc2 0x18443dd85ab0666 0x6c37987eb0b2e 0xddc14c86668507) (w 0x20241ff82830796 0xccc30887eb0b56 0x1ba4373801b0de6 0x24c1b2401b870e)) (q (w 0x1182141c4bb0972 0x1aa214cc48105d2 0xd961dd836f01d6 0x9b21b7c4e10035) (w 0x53412984f30366 0xeae35386eb07ee 0x100418e804505c5 0x130c1d58283083e)))) (q (q (q (w 0x15f42c088250b22 0x1bac26484eb0882 0x17bc28385770dc2 0x183c41086110f76) (w 0xf241e687eb0b2e 0x1bd41c8836f0dde 0xa0e1c3801b09ba 0xf4c096831707fd)) (q (w 0x12e422b84cb05ae 0xaec27086ef0802 0xbd41aa8369052a 0x11a423f84890de2) (w 0x1bac37686e3044e 0x6c1de83130dc2 0x179c30887bb0bde 0x1bdc3f588090c1e))) (q (q (w 0x12c41c386e90506 0x13ac221847685af 0x18443dd86e10dd6 0x20241ff86130596) (w 0x162415442e38fd6 0xbec0f5814d087a 0x1284221812d07a6 0xb8c4708469093a)) (q (w 0xef435386e10dd6 0xffc30982cb0b2e 0xaa63f588090666 0xdd447c846904d5) (w 0x1bcc19983ff0552 0xe441de84b105ae 0xb2c3f588090036 0xe1c14186f70c26))))))) (q (q (q (q (q (q (w 0x234a00dc01b120e 0x11fc24482f506aa 0x202445386f7044e 0x1fac2d587bb1042) (w 0xc4c37186110c1e 0x1bcc37383870dd2 0x89e258801b0f4e 0x1bdc1ec812d0ccd)) (q (w 0x21744108809114e 0x1ba4113860f0fd6 0x199a113c01b070e 0xa7c1cc812d022e) (w 0x18442d5885d099a 0xe1c37486e7044e 0x235c42e41178036 0xfea00dc1170036))) (q (q (w 0x130423141179006 0x1a241e888da844f 0x9ae07680f70cce 0xdc2141c32d0951) (w 0xa7c1ca42a9813a 0xb8e15482f485af 0x1184233830f0e81 0xc7610584bc85f7)) (q (w 0xdbe1b080ab0735 0x9b2154c2a90775 0xba445943718496 0x90c04d821c870f) (w 0x14442a68190843b 0x18442f784b88737 0x107e08e811a8757 0x11de24382630a01)))) (q (q (q (w 0xb6a260c03901b1 0x92c38a42db86b6 0xf1423b86668987 0xd7416b4477877a) (w 0x20a266c61505af 0x122c27e408380ae 0xbec14782a889bb 0xbac19344f191e6)) (q (w 0x11e023851a8a97 0x108a28dc1bb0341 0x14ec2aa454d8802 0x1464170458983de) (w 0xe043ec4519904a 0xbac27845a58716 0xe5401182a689e3 0xd543ee45b7872e))) (q (q (w 0x215435445b98fb2 0xee43ec45d191b2 0x16e617585b88c3f 0x1b3e23488ad08ad) (w 0x11bc24f81a908b1 0xcdc2658581029a 0x1bcc466843d0676 0x100435386e10dd6)) (q (w 0x183c2f387c50bca 0x15042c347418dde 0x1e9e14583de8b0f 0x1eba3eec1eb0a2d) (w 0x13c484484d85d6 0x199c34483270fe6 0xcb4321812d024e 0x1f241fd83f9023a))))) (q (q (q (q (w 0x108a321c01b0dca 0x8415347c9852e 0x229e0938688854f 0x22b608e80a90236) (w 0x12a23dcc2e70f71 0xd0c29048b38612 0x1afe1a386be8a43 0x234e144828f074d)) (q (w 0x17fa418c3471061 0x22cc35a45ff8612 0x17fe2ff87e09167 0x131246dc34b0651) (w 0x133c1b684ff047a 0x238e2ac820c91c3 0x17c247fc209097d 0x10fc02349018b02))) (q (q (w 0x1adc2f382cb08b2 0x1bac200860f0c26 0x1bcc235801b0dc2 0xa9c1cc40478de2) (w 0x116a153c6110b56 0xa9a21fc18f008a 0x160c41285430d8a 0xa9e1e683c90676)) (q (w 0xb94211843b0d69 0x1ade1948327052e 0xd92362c2970fcd 0x199c1de82eb0fbe) (w 0x190c1e186e907a2 0x23a21b2c01b0dca 0xf341e48365008e 0x1bdc37a86430786)))) (q (q (q (w 0x1f7e15b832a86cb 0x21f404e80eb0d52 0x1aa63ec82eb09e2 0xa9c21f826b0dbd) (w 0x1a9c37086eb07fe 0x6c32183c30dd2 0x179c3e285bd08d6 0x1aa437880470c1e)) (q (w 0x1b9437983650dce 0xf341e483bd0036 0xf4433383c30dd2 0x11e37b86f50c86) (w 0xffc2de85a70b71 0x190c1de861f065a 0xda4373801b0dca 0x1f641a18347052a))) (q (q (w 0xef437686e30c3e 0x1b9432183c30dd2 0xcb435b426b8036 0x18442de85cf07fe) (w 0x138437784010f8a 0x1bdc32183c30dd2 0x6c37286e70de2 0x142415f8824854f)) (q (w 0x2b41c980430846 0x12ec25c80930a72 0xb4c22e845709de 0x173c1ff832d064e) (w 0x18442de85e7031a 0x1bbc20087c50c1e 0x1a9c37086eb10d6 0x1b9432183cd0792)))))) (q (q (q (q (q (w 0x9ac15386f10036 0x11e37a80470dee 0x11c34480e30dd1 0x190c1e183d10cce) (w 0x1f9c1ff40478dee 0x11e465804684d7 0x1f14135c5bd04d5 0x1b94159801b0dca)) (q (w 0xe3a153c6e70036 0x28c46684c7073a 0xb9c155829506d6 0x1b8c2e883270652) (w 0xf1433383bd0dda 0xcb400d86e50c86 0x1bc43e285bd07fe 0x1f142de83ff0e82))) (q (q (w 0xbbc0d040a38dce 0x11dc460846108c6 0x1b3c25442ab88fe 0xca414b84230876) (w 0x179c2e783ff065a 0x1f1430786110b7a 0x28c15586f10802 0x1bd415386ef10fa)) (q (w 0x1b9432180470dd2 0x10f421240478036 0xa9e2fb84ea8147 0xe52155c5c107fd) (w 0x16b41ff83658d8a 0x1b943e287eb0b7a 0x1bd4023835d0036 0x122447c40478dd2)))) (q (q (q (w 0x12a4379436b851e 0xa5c211843b092e 0x115c196832908d2 0x16f42f385cf07fe) (w 0x10043e2860f0c22 0xeec3ec82d30de2 0x6c3728643077a 0x1bd443586ef008e)) (q (w 0xffc19683b8871f 0x11c1c787c50b7a 0xa5200dc01b0dca 0x232c00d4047861a) (w 0xe3e35982948037 0x128a1cec28f091d 0x38c45343b98b86 0x11de1ae8396887f))) (q (q (w 0x13be46b86e7115a 0x6a2dcc35d0729 0x1bd43f585ad09de 0x199a277c8cb0dd2) (w 0x6c277812d087e 0x10fe28e82368037 0x13be106855d0b05 0x8da28ec4d109fd)) (q (w 0x70427e45c18a3e 0xee61dc83fe8b87 0x174633483d10e21 0xf14388825f0cd1) (w 0xf0c261461f8786 0x190e06e881a8987 0x762333c04d028d 0x1a9e11b86898306))))) (q (q (q (q (w 0x190a23ac44308e9 0x1cc37f464381be 0x1ace1a583268d53 0xdc235bc1e10a21) (w 0x11f2362c24b0f9a 0x7840a646cf8602 0x1f1412486ca8dbf 0x4c007881a8d97)) (q (w 0x75a370c0090e0e 0x18c37f46e3885a 0x1ba60fc81d88dcb 0x76a375c17b089d) (w 0x772216c42d094e 0x13fa253c89d02ee 0x11445846ed8442 0x1bc601681dc8ddf))) (q (q (w 0xeea21ac4b10869 0xbdc19346f3813a 0x1d060fc81da8def 0xca4195830505ed) (w 0xfec40783ac8fcf 0xecc2d48394875b 0x3cc077881a8b53 0x118c18482f2901f)) (q (w 0x24041f0486b88ce 0x1b8638386e0914f 0x1a2c32287f30c85 0x47409681270cd2) (w 0x22c621b8176915b 0x1bfa460c17b02ed 0x26c12148cb80ca 0xab61568294919b)))) (q (q (q (w 0x116246bc12b0cc1 0x14f42c848e988d2 0x54c0f988489203 0x241e3e6826c9207) (w 0x129c0bb81530349 0x5de253804d0abe 0x157a239c47309e5 0x5140ee490982de)) (q (w 0x4a4136490d828e 0x146c230490f8492 0x31c320451b88ce 0xf6433940c78c9e) (w 0xbac23349118492 0x24560b188609227 0x13fc27e830f07bd 0x9c42c382a4922f))) (q (q (w 0x161e0c684bc854b 0x13f248cc55303a1 0x78c1b8491b844a 0x3240628806923b) (w 0x1aee15786ba923f 0xae2490c16103a1 0xb1c15c4923868e 0x249e21b81dc924b)) (q (w 0x119a494c4010975 0x186a495c4630612 0x18a2496c06500e6 0x24b6496869300c2) (w 0x118a497c3d107f5 0x144c2a744838906 0x51c0eb41918322 0x5140af800f0012))))))))) (q (q (q (q (q (q (q (q (w 0x153e0af800f0012 0x1c42498c35d115d 0x24ce1de83c70a02 0xdca2a7c0130a9d) (w 0x163a1b9c3b506fe 0x4c34d8009001e 0xe2c26c437f8d36 0x12421dac50109fa)) (q (w 0x24d625584af061a 0x136249bc25d0439 0x122c4814447888e 0x65c24384629273) (w 0x111e22384d69277 0x135e19a833f0ead 0x24f61e183c50d05 0x19aa49fc0650e2d))) (q (q (w 0x11fc2554941878a 0x22be1e188ae9287 0x18824a2c0650c41 0xf443bc48cb9196) (w 0x1d6249ec93d0cea 0x13243cc49478ac2 0x18e426486369293 0x253614f86fe9297)) (q (w 0x123a4a7c4010e11 0x96c1214951861e 0x25560b581da92a7 0x21aa4abc17303b9) (w 0x66c233486b8336 0x256e193875092b3 0x254627e895109fd 0xdfa4aec02903b5)))) (q (q (q (w 0xf7a4afc1f703e6 0xe2c1ee830b0f82 0x120e0cb848292c3 0x864109801310fa) (w 0x86621e849e8427 0x7f41bf496383ca 0x23c106496583f6 0x11fc47b889692cf)) (q (w 0x13f44b0850091ef 0x25a602780fc92c3 0x130a4b5c47f09f9 0x98427f44c383da) (w 0x25be0c5845892db 0x14024b8c3c30d2d 0x13c0834973877a 0x10043eb861292eb))) (q (q (w 0x3240b7802e8faf 0x25e6272880692ef 0x25ee0bf817b03b5 0x25f614482f70f61) (w 0x186a2a8c5510b25 0x18824bfc127025e 0x135414a46e58dca 0x2cc05c881a9303)) (q (w 0x102e13f840a9307 0x10221d1c4150745 0x7042c54409882a 0xdce04e83728b17) (w 0x22c248fc0cd123d 0x2ec4c148b1805a 0x26161f783b09307 0x11da30bc0130c2d))))) (q (q (q (q (w 0x2e445b447787d6 0x24e60ad8938930f 0x17f2452c3ed1149 0xfb416b45fd87da) (w 0xdbe1f9836e85af 0xbd21f4c3e90fd5 0x9cc28c42f59026 0x13361f684cc87e7)) (q (w 0xa820c8c13f0321 0xfac2d442a187e2 0x11d6207847487e3 0x24521eac3d511c1) (w 0x103c3324519827a 0xb8e40982e28b53 0xbca1fac3f50bf5 0x17ee230846300a2))) (q (q (w 0x16e230bc15f0c2d 0x56c48143eb87d6 0x189e1f686268b73 0x1da332c1bb091d) (w 0xbda470c50f0a4a 0x3f2481c04f076e 0x1f4a07ec005000e 0x1a2422c4915836a)) (q (w 0x262e20084249313 0x2302369c0050da5 0x18e2217c02d085e 0x19c2460c75b066a) (w 0x12424c6c619066a 0x5a42a744918512 0x6940ec454f83b6 0xc9c491832a931f)))) (q (q (q (w 0x105c20c84aa9247 0x1d6c14f87949323 0x5c40b488489327 0x1244227499583b6) (w 0x265e4be82b88923 0xc9c14b82d307e1 0x137c3ce49998652 0x267627286949337)) (q (w 0x267e23080510341 0xb4c19149a188c6 0x314064890c8647 0x157a4d2c11b1347) (w 0x29408949a785d6 0x26ae17587b09353 0x6744d249ad86a6 0x118c4958492934b))) (q (q (w 0x26be21e87928927 0x24324d8c43d0f1d 0x8b24d9c00f0026 0x142a4dac16f0192) (w 0x1da24dbc00505de 0xb6422e45ed8bda 0x26ee25284609373 0x1623fdc1950ff5)) (q (w 0x5d411643118622 0x14024dec007012e 0xd7425c49bf8916 0x122c22384dc9383) (w 0x3c009814a888f 0x185a26ec4150012 0x13243ce49c38422 0xf1c3bb49c58f3e)))))) (q (q (q (q (q (w 0x6ac1cd49c78d02 0x14fe29f85689393 0x1a8a2b4c88f0655 0x13c07f488f90c6) (w 0x137c44749cb919a 0x85e10b8242911f 0x13624e6c16f03b5 0xe764a883b5073a)) (q (w 0xed226cc2150485 0x76a4e7c39d0382 0x124449a49d182d2 0x24d602883268923) (w 0x28a301c6030acd 0x200c2b340a3908e 0x185423b480387f6 0xa7c34946158d2e))) (q (q (w 0x275623a84ea93a7 0x31e1c880cb018d 0x31606280c90c81 0x4c00780090be9) (w 0x240a340cb8f02 0x24fc31149d78026 0x18dc0328758927f 0x1be40c5870a93b3)) (q (w 0x27760f6885c93b7 0x277e2f183c50d85 0x5a4c7c005131d 0x242cf49e1801e) (w 0x278e3be800f0026 0x279631980610d3d 0x1a8a48cc9190a0d 0x12ba4f3c63700c2)))) (q (q (q (w 0x66c44e49e98696 0x27b60b7847a93d7 0x5324f7c1e504d9 0x3040a349f18826) (w 0x5f410040b7816e 0xec2060c089010a 0x18434a443f887e 0xf242c049f38c56)) (q (w 0x27de06f880693eb 0x128c24f83371229 0xf341e4858293f3 0x27f6178846693f7) (w 0x13aa4fac3cd13e9 0x7c0b349ff857e 0x132c275416783a2 0x91c28b49f993f2))) (q (q (w 0x280e0f2826d1403 0x2816288854702cd 0x21740b3837b0f85 0x160c28885530a8e) (w 0x62c50182470a0e 0x17a422c416784da 0x280e17586f28a8f 0x22a490c1831241)) (q (w 0xbb41934a07826e 0x14f629e87f69413 0x208a2e0c5c10a0d 0x1f123fbc1f703e6) (w 0xb43f34a0b83da 0x283e0f688de941b 0x1a9a2e2c5c50d4d 0x7b43e54a118a3e))))) (q (q (q (q (w 0xc36186854a9427 0x285613082631045 0x1eb250bc4491285 0x7b436547ad866e) (w 0x284650885c69433 0x208a50dc3bd13b9 0x182a28eca150a3a 0x28760ef8a1583da)) (q (w 0x147250fc1ed0c1d 0x141a28ec1f103ea 0x1fcc4fb4a2183da 0x2392511c13101ba) (w 0x79447a4a25878a 0x1b40338512944f 0x28ae02283b29453 0x12b2516c4cf09fd))) (q (q (w 0x137c3804a2f88fe 0x28ce08e88dc9463 0x19ca51ac04d08cd 0xf0c1e8875d01c6) (w 0x27ec4ff87ca946f 0x180427981b30a2e 0x180c3e288f50bee 0x1d7c39581270496)) (q (w 0x1da438c81ed0d7a 0x1a5451b86029473 0x28c43b485ed1472 0x1c643b5824b03da) (w 0x91448d822c8bdb 0xef429a843f0152 0x7dc0e9882311ee 0x1c640c1847f0e02)))) (q (q (q (w 0x246e4e888228a6b 0x14e4048805d0161 0x17622c8231097e 0x262251bc401097d) (w 0x179c0aa884908d2 0x1d724c4c4010c1e 0x14d430588f71222 0x14d638c81df0fee)) (q (w 0x24464a1897b1091 0x222c23082d30a6a 0x14d649c876108fe 0x239411886cf08b1) (w 0x140426383bd0976 0x28e612284ed09fa 0x14bc51c846900b9 0x91c28b814d0bc2))) (q (q (w 0x77c0fc860b0c56 0x179c3b386bd0ebe 0x17638c860f031a 0x100402e89891235) (w 0x1d8c49c85350eca 0x1a5427183a310ca 0x1d9c38081ed0ec2 0x43c1db810480bb)) (q (w 0x74c47b822d0426 0x1d844d281f70fee 0x67448f84e30e5a 0x222c23089110e02) (w 0xe8c271876108fe 0xc543e542138e02 0xb4c3eb89230e96 0x76c22b816102de))))))) (q (q (q (q (q (q (w 0x179c200870108d2 0x14be3b187650c1e 0xe340aa826512c1 0x77c2978849095a) (w 0x193c51186730d96 0x138c43289390426 0x1c64396876100ba 0x1d9c2f681ed0e02)) (q (w 0x86419b834880bb 0x182c2f287f9048e 0x22ec28e42138f8a 0xcfc4fc862b0ed2) (w 0x182c3fc86730676 0x1d7c39581df0d96 0x1f142fb85e50d7a 0x13f426387c68a3b))) (q (q (w 0x182c10c824508d2 0x1a9a297c7c50bca 0x141c28f86e704ce 0x1474297871903da) (w 0x1b9c0f68763087a 0x17b438084e30e32 0x1d8a02ec6e700ba 0x84e35e875f0426)) (q (w 0x28c443e899f1115 0x17b423f81c702b2 0x6e4223451d80ba 0x222c23080510342) (w 0x71c28e8a3110fa 0x6862f6847f00ba 0x682143c34f050d 0x1c620d0c70109c6)))) (q (q (q (w 0x114c27681ed0426 0x6843b381e50bda 0x138c38041a180ba 0x46a0d0c1a10427) (w 0x11f21a7c0bb0262 0x182c123851d9216 0xdd414d857c8a5f 0xa542ee84230e96)) (q (w 0x11f421d834b069a 0x12ac256838d0c56 0x14bc0ef81e303c2 0x25bc22e846905fa) (w 0x125451887690802 0x1af43b0875f0e56 0x1d8c0c584ed0e5a 0x18442e7860f0bce))) (q (q (w 0x59a14dc71903da 0x7943fc83370676 0x15b42fb829b0ece 0x1af43af872b0f8a) (w 0x84c3b2871903da 0x17602e85ed0342 0x11720b3c43d0fc9 0x686200860f0bce)) (q (w 0x49c34a88dd0c9d 0x176380805d023a 0x1a0a109c1df0b89 0x21ba14dc6810992) (w 0x231c381434d86ba 0x14be22489e88957 0x1b7a29ac1f110b1 0x14fc12b45c58a26))))) (q (q (q (q (w 0x14fe1e184f484af 0x18d22f6c1f103b1 0x26341ff46a780c2 0xf4446083fe8d7b) (w 0x18d2373c3fb0d7a 0x135e26b86290666 0x1d6238cc3350c61 0xcd43a6472d80e6)) (q (w 0xfec1ff83c30fcb 0x1b5e1e186d68fef 0x1c42354c6a90d15 0xcd431648598956) (w 0x1d6403986a290df 0x242e0fa89d09177 0x275a488c1e50c15 0x18da48dc15f001e))) (q (q (w 0xddc1e9491f80c2 0xa5424485009313 0xf1442e499f87ba 0x7ec0fe8616934b) (w 0x27e6128851693af 0x26fa511c3330f95 0xf1435e4a3184ba 0x78c31046bd87f6)) (q (w 0x1cc3504a3984da 0xbc617884649477 0x28f631c83c30c59 0x176a4b8c9710d49) (w 0xf2c2c145db8a12 0x95430143cf879e 0x290618b83b0947f 0x26fa521c0610c59)))) (q (q (q (w 0x72c2e0426384c6 0x104c20784ea937f 0x291e123814c948b 0x145c1e74a498b02) (w 0x20bc17c83b09497 0xbe61e0860f11ca 0x3fe002800701fd 0x2782526c6c713f5)) (q (w 0x3424f0c0090026 0x16741a040a5814a 0x1cfc2e2459d8afa 0x2c22e2c1e50f06) (w 0x92430c452b8a56 0x14be0fe852e949f 0x112e0fe844b13d1 0x35406882d107b9))) (q (q (w 0x4b4097861885a3 0x294e05a858e94a3 0xeba52ac33107f1 0x21c216dc3b105b6) (w 0xa7c214487186ba 0x2966021851294af 0x296e3aa846b0ead 0x1f2a52ec12d0d95)) (q (w 0x4c2e44a5f8662 0x1f4a530c00f0012 0x298e36887830e7e 0x29963cd83c30ee5) (w 0xf822bcc3590af1 0x62c11c4a678882 0x29a61e288a48473 0x246a16ec2dd0765)))))) (q (q (q (q (q (w 0x19aa535c17f036e 0x1e3a536c72114d2 0x1a72537c75505ae 0x49430c4a7180e6) (w 0x28ec3ab4a738242 0x1c8c0c587969477 0x29cc46b861a94eb 0x1a9e35386a091af)) (q (w 0x1b0a539c1270c79 0x29de009800f0012 0x29da530c78514c1 0x18bc4f04a778ede) (w 0x278649e885c8c5f 0x29e633883d10eb5 0xffc1fd83c31181 0x1e7c1e8867e94f7))) (q (q (w 0xcb4478861094fb 0xdec45348f18f96 0x1f1c19d82ff0f76 0x1f2c42e8611087a) (w 0x268623f89a0914f 0x46623b85370231 0x29ec51e87f70ef1 0xccc53c453787f6)) (q (w 0x19ea3fbc3fb07fe 0x1e6a53dc29b0f86 0x1f0a53fc7270316 0x1f3e3e786351296) (w 0x87a2e1c5c312a1 0x250438d494b844a 0x79e21e81e69283 0x146a0bac02d02e9)))) (q (q (q (w 0x2714494451b85d6 0x2522540c79d0f2e 0x146448c494988d6 0x1fdc53e885c9507) (w 0x1dd23fbc7c50b7a 0x119a53ec67f134a 0x213449e4a85828e 0xba417d82a8950f)) (q (w 0xf444c642e9851e 0x21743e58a899182 0x2a3626487c69517 0x240a547c04f0a15) (w 0x7141884903860e 0x2f605e80c6838b 0x27c2062c0bb0189 0xfbc16e40c7827a))) (q (q (w 0xfbe1f388b88623 0x111a424c9911091 0x4fc1cd444782b2 0x22e609f89c88737) (w 0x23224c8c09b1379 0x104429e48c98822 0x1476208851c8a7b 0x29021f2c3e50dcd)) (q (w 0xf8c4d246e787da 0xf9e1f38a54937b 0xba21f1c3e30dad 0xfb416d42998532) (w 0xba609089bc85b7 0x1d5c3a989470f85 0x1b5e540879087db 0x1caa3e7c33f0f9d))))) (q (q (q (q (w 0x251e138874307d6 0x246a4e4c2190ee9 0x24c42dd41bb8376 0x3cc3c689df100e) (w 0xa2418587e09263 0x140427e838b07be 0xdac4c0430b82ba 0xf7e0ae87c109fe)) (q (w 0x1dd24f8c1610459 0x79e3b8862d03ce 0x11724e9c9d30d39 0x18434e4a41896e) (w 0x11dc14f877094ab 0x11ac10c4a818732 0x70e0e184929523 0x1f5a471c00311c5))) (q (q (w 0x264e3cd87951326 0xa6a248c4911091 0xa6e27b84f307a2 0x264e3d089930ed5) (w 0x2a4e39388bf0cd5 0xa9621280250549 0x28e35080a30d39 0x246251ec33f1479)) (q (w 0x29c43a944218842 0x27264e4877094e3 0x2a5635087c70d39 0x1f2a54bc0630c45) (w 0x1f3e30887bb0f9e 0x1c8c38f8a8d0e49 0x51c2494a998e4e 0x2a7612289109537)))) (q (q (q (w 0x1fde07482050fed 0x26ba0e8c1e503a1 0x38449849af88ee 0x29cc0798640953f) (w 0x1f0a550ca7301de 0x197c32b865d0992 0x137c3e285f70cb6 0x265e4cb83289547)) (q (w 0x119419381c1059d 0xb3e0ce82ef03b2 0x119607780f30b91 0x16ec2cf8a8d1021) (w 0x1a8c54686a4954b 0xcb43fb4a8d8d3a 0x248426c47f78f96 0x24442a98245045a))) (q (q (w 0x85400d81e50a0e 0x2a8c3fb8aa5016a 0x17dc0748a7a89b3 0x223c3e347f78f8a) (w 0x1fdc55280ef0d3a 0x136626c812d024e 0x1b1c3fbc6df0c15 0x223e42e89fb13ea)) (q (w 0x49c33f80e10d41 0x11044478921825a 0x27143e285f709d6 0x1cfc3c1879f0f22) (w 0x136600d84d90da2 0x17dc196820507d9 0x29ee3e287cb1446 0xb244f180a101ad)))))))) (q (q (q (q (q (q (q (w 0xa5c15c883f058a 0x5840b485350652 0x173c19683ed045a 0x1f2c3e78a230bee) (w 0x2d410a87c50c22 0x136453d8aa509ca 0x28cc54640a19546 0x2a8c05080b5824e)) (q (w 0x19fc07687748143 0x1a8206bc8bf118e 0x35c10ac1271466 0x137c55180a10f3e) (w 0x35e272805c8143 0x2a4061839900b9 0x132424d84f28187 0x1e543c9824b11ea))) (q (q (w 0x1f74123860a87db 0xdec2c08583029a 0x10f43d487ab0f8e 0xcdc19d8a4507da) (w 0x21742fb86010b9e 0x2d43e286110f96 0x2d655180a11532 0x16a41f6c1af046d)) (q (w 0xf341e484eb09e6 0x180c2fb86010a3e 0x1cfc36887c50a0e 0x92c3ce89c50f22) (w 0x45c29f44d98f3e 0xbec37941178786 0x2d426c42fb85d6 0x1722050c0a11532)))) (q (q (q (w 0x137c05040b581be 0x1366325890c8143 0x14fe4b184690a05 0x179426383bd048a) (w 0x1f143e3885d0c16 0x19ec17487708f9f 0x185434a483f8d3a 0x21d44b146158d46)) (q (w 0xef43dd82cb0f86 0x9b438a85710ae6 0xef429f4573848a 0x1f1c42e85e5098e) (w 0x2a7429fc01b0f8a 0x3cc07480fb107e 0x24c243ac0a10036 0x24c607780e109ca))) (q (q (w 0x20fe2cf80e5107d 0x24c441f85730a7d 0x14fe00d81e509be 0x14fc07c87cf0b3d) (w 0x6c0f280a110ea 0x3cc07486608a7f 0x1f3e05d8a528ae7 0x20fe07780e10bc5)) (q (w 0x20fc33080e50b1d 0x15ce09681270ae6 0x3ec53e453f8a7e 0x39453e483f81d2) (w 0x20fc2e4887581f2 0x14fe29f89210a7e 0x2452490c83b1221 0xcdc3d487ab0822))))) (q (q (q (q (w 0x17943fc85cf12c6 0x10f43e286111222 0x229c26587c69263 0x258c3d489310822) (w 0x59c2f285cf0676 0x10f40f287c50c22 0x27c09b80d09263 0x4e130801294a7)) (q (w 0x6f401d83dd0a05 0x11a404480850182 0x17940b38219065a 0xcec3e940c18f8a) (w 0x1f2c17c8247077e 0x1dc4281c91110ba 0x1c7c3bd87370d92 0x284276801b1262))) (q (q (w 0x3ac49047d38a7e 0x6c29f89310fa6 0x140a3e9c0a109da 0x1c7c3bd87370d92) (w 0x140e276801b1262 0x140c3b880e71241 0x14fc27689310b3e 0x140e3e9801b0142)) (q (w 0x1f4e06f80bb0c75 0x16b434983250185 0x59c3f5832d0666 0x13c3e98a730d3a) (w 0x2a5426380c08187 0x25fc080869d0d36 0x794061811b14e6 0x49c096811d0036)))) (q (q (q (w 0x44050853f0a06 0x3ac33040c18092 0x79406180c10236 0x49c096811d0036) (w 0x1902060c53f0a06 0x49c20f80970f9e 0xebc1bc83f28187 0x39c34b43258762)) (q (w 0x62c192858f0cc2 0xcec2da85c10312 0x9a41fb8333066e 0x1a6454a81670fd6) (w 0x304061869d0d1a 0x49c096801b03ca 0x1fa2060c53f0a06 0x2a0a134c85d01be))) (q (q (w 0x8dc04782470b8a 0x1b443cb8a750472 0x141c28f87830e7e 0xcb42fc43258e46) (w 0x1d5c036832511b2 0x9244df8a5c864b 0x1cc19243798cfe 0x6c13486a10a72)) (q (w 0x1e443e285bd007e 0x9a4075837884d3 0x14fc06087230036 0x3c406e87e884d3) (w 0x12cc1ca80b0864b 0xaf427583e10846 0x14b41a082810882 0x142400185f10b32)))))) (q (q (q (q (q (w 0x1cc03680671452 0xc94350853900c2 0x17dc2d685cf05fe 0x1fac30887cb10ba) (w 0x23439f86d10f8a 0x28427682690b92 0x2c606087910036 0x19fc35080dd0169)) (q (w 0x304058812d024e 0x182c0da82188163 0xdec2c187dd0a2e 0x10f43d487ab0f8e) (w 0x291430885cf0bca 0x27f205ac7c50bee 0xcec05a40c1833a 0x2d63e5885d066e))) (q (q (w 0xcb419982050ea5 0x292a134c0b50f96 0x1f2c42e81eb0676 0x16bc13543798c16) (w 0xb4c1f883b3052e 0x2d42cf426b8a16 0x1dc44d2867a87e3 0xfc407c80e5016a)) (q (w 0x137c41b43f384d2 0x1dc4511875304d6 0xde2135c0b50ec6 0x9ac073867b1076) (w 0x1dec39b86c907e2 0x13941f98269016a 0x4b40938660816b 0x9ae093861484d3)))) (q (q (q (w 0x1a4a051c1270145 0x28c4db8379824e 0x8b40b08427053e 0xfce093869c87e3) (w 0x2a8451980e904d1 0x140e096863a87ef 0x9aa283ca3301be 0x44a29fc0a909be)) (q (w 0x574110822305a2 0x4408e83f1043e 0x1741348a73001a 0x173c21e853f09be) (w 0x3ac1f984e50c22 0x1241fb850704d2 0x28405a80c305a3 0xfde093858e87e3))) (q (q (w 0x4a29fc26901ca 0x205427f80a3090e 0x58414683a707ba 0x35401c803b09be) (w 0x131c2728a53045a 0x47430885cf0f8e 0x54134897f14e6 0x26c04b809507e6)) (q (w 0x28416883f107ee 0x1f40854013816a 0x1f1452e8a250a62 0x2ec45b86350492) (w 0x19fc3ba87e90cb6 0x3cc06f80f50e46 0x1f60ef8a108077 0xec2e4832510b9))))) (q (q (q (q (w 0xcf403b403b8026 0x143c2c1852514be 0x28600e80ab0a2a 0x1ec19e8a490c15) (w 0x28e047850880f7 0x26a205ac013107d 0x7c4305800f048a 0x214044803903be)) (q (w 0x1ec32d8635026e 0x1f2c1de83bf065a 0x1e0c39f86d110ba 0x40439182f90f0a) (w 0x2182007c0490eea 0x237c2e0808f0352 0x3ac33f824914ba 0x1c8c29c801d001e))) (q (q (w 0x1b44058803f016a 0xec35087830e7e 0xd744cd400f8026 0x1d9c05080450766) (w 0x1e0c39f86d1038e 0x16d43ba82f90a72 0x1f2c1df84e50fd6 0xec350877510ba)) (q (w 0x296201cc0130162 0x17040d4814d003a 0x19fc124853914ba 0x21d4391803901ce) (w 0x1b4400785c9011a 0xec35087830e7e 0x85432d400f8026 0xfaa007c013001e)))) (q (q (q (w 0x16b419686710fde 0x1a043f587cb099a 0x4e1e2867b0ce6 0xe60a08143097d) (w 0x2ac14e85830a2a 0xd7423b83eb015a 0x126234845a8077 0x1de433a893d147d)) (q (w 0x12fc15e84ee80f7 0xd741ca808d0163 0x1e843ca88110802 0xefc1e08a650ed6) (w 0x1f2c4638947148a 0x1eec3f585ad10ba 0x28da05ac6110bde 0x110444740bb86ba))) (q (q (w 0x18443dd84c909d6 0xb5c01d8692842b 0x14740da85c085a3 0x1b643ca840112de) (w 0x1c9c53f87a114ca 0xf04463860f0bce 0xaf42d8432590ba 0xe641cb86d50546)) (q (w 0xa8e23b879308ee 0x16b401d86d50141 0xefc30885ef0fd6 0x1aba1f8c85d0782) (w 0x50609f8141119e 0xcb444b887b0ff9 0x21743e587bb077a 0x7dc4e844878c22))))))) (q (q (q (q (q (q (w 0xd7405883ea89df 0x18442f787eb0b5a 0x209429480ae8163 0x11dc1f58023057a) (w 0x1852011c947148a 0xc4434945258a72 0xd7416b8a6f05a2 0x142c16bca711176)) (q (w 0x111a294c05d128e 0x14c64d0888b0372 0x1716264824b022d 0x2042058c4010161) (w 0x171635885bb0b8a 0xa3e1478343071d 0x87c11282210a09 0xc8414f874c8443))) (q (q (w 0x12a421d89250846 0x116416984690ee2 0xcb40c584010342 0x1f2c3b985cf0bce) (w 0x1de424386110c1e 0x1b043b6872f042a 0x14163bb871b0ee2 0x13ac27981b30b51)) (q (w 0xf24264824b11ea 0xbfc3e286010bee 0x31a30ac7cb10ba 0x18b4212833d0b02) (w 0x60c0c386e90b52 0x12ec234835908b2 0x1cbc1048221097e 0x17bc2e786c10eda)))) (q (q (q (w 0x1c6c30785e70c22 0x1d32110c7770802 0x16b40548a8111e2 0xca43a645a98fd6) (w 0x19063eb8297053e 0x8842d4822d02c2 0x18543bc84870ee6 0x1f2c1de82ff065a)) (q (w 0x1dc4360872f10ba 0x141400d87770e36 0x75a110c00f00ba 0x1082243c1f702d2) (w 0x11a4275896f04ce 0x91427f8501098e 0x183c2f387c50bee 0x6e44d044218316))) (q (q (w 0x89437641b99116 0x16a62908328844b 0x2042376c0e913c1 0x278239bc6c3118e) (w 0x1bb439b87cf81ca 0x1ddc10a87788ddb 0xc94522872f0ee2 0x6c0a087c50bee)) (q (w 0x85600784950dda 0x1ba4272850b1515 0x854027804d01d2 0x203403d4325801e) (w 0x139411780b50eee 0x231c4c9407b864a 0x3403d82210a16 0x8540ee8161009e))))) (q (q (q (q (w 0x1b0a05ac4e5009a 0x265c4c942158b8a 0x5843e588c7065a 0x85404b809b045a) (w 0x1c6a05ac07b016a 0x1dc43bb87790c2a 0x2d2192c72f0d82 0x1ee03d832509ca)) (q (w 0x204412a83d10c05 0x3e407d85e30b76 0x22fc33e40b581da 0x20e42e0818b14fe) (w 0xcb410243259526 0x6c37487cb1516 0x171602680eb064a 0x9bc2cf813b0c29))) (q (q (w 0x4ee35885bb1022 0x2a4c41c82130c15 0x4ec07383250036 0x3c03d80b50b8a) (w 0x201c1ae88ae80f7 0x1f3c36185bb1022 0x1ec272887d1102 0x9541e88802816b)) (q (w 0x3e42f185bb1022 0x21f444080b501da 0x21f444040b580f6 0xd74515421380f6) (w 0x251c3ca87a10076 0x2032192c8c7077e 0x1dc43bb87790c2a 0x3744b883250e5e)))) (q (q (q (w 0x17bc49e82ff148a 0x1f2c2fb85ad0b6a 0x1f143f5861110ba 0x83a192c05d0282) (w 0xc9410a420f8352 0x84e27280b50426 0x1a9210ac8131509 0xa6c0f787471452)) (q (w 0x14ec0a6853d0aaa 0x170430580790352 0x29143ec88391512 0x17dc30083bd05fe) (w 0x1f1442e87cb1526 0x3c407384530282 0x220409d808d013a 0x1ec05a821310fa))) (q (q (w 0x198203dc00f092a 0x1a04339867b0076 0x2d61df83c5128e 0x1cc2c882df08b9) (w 0x2ac050850f030a 0x100429c83cb015a 0x1dcc34b86750eba 0x1cbc36087710eee)) (q (w 0x17bc3f585ad016a 0xbfc30785e70c22 0x139405ac85d0f96 0x3a43e285f7148a) (w 0xea09dc03f01e6 0x16d42f783bf0622 0xd742c782f90b5a 0x2a7c3f5861110ba)))))) (q (q (q (q (q (w 0x15ac137859f100e 0x17d436184e50b76 0x9ec0a3403b8276 0x11fc445888108c2) (w 0x1ec43e800f0076 0x19ec058867c8077 0xefc1e286810ce6 0x19043ae40b185fe)) (q (w 0x2c43b887770ee6 0x8b405a81610002 0x17dc1968a4509ca 0x8bc3e2885d0f96) (w 0xc2c1da4001811a 0x21f423f888b047e 0x25c07780e50002 0x1ec007803b0136))) (q (q (w 0x5240a2822c8003 0x217405483bd1026 0x3e407d858f0a72 0x882000c00101ee) (w 0x217427280010026 0x21042d683648027 0x13343f587cb06ba 0x1b0c2dd859f12f2)) (q (w 0x1d4a009c01301be 0x29bc16883b305b2 0xb5c1f8403b86ba 0x142c01d87930d46) (w 0x88415183bf128e 0x41c01f897500ba 0x17bc3f585b50b5a 0x21743e582ff0c22)))) (q (q (q (w 0x4c3e285f7148a 0x1a02009c4e50002 0x14141e283bf0046 0x18b2011c2ff00ba) (w 0x1ba435e80b18fca 0x8c00d8939034a 0x17dc2d6832d132e 0x1fac42e87cb0b7a)) (q (w 0x37427281150f8a 0x234006807b001e 0xf4a011c0010026 0x9d41bb82f70a52) (w 0xae41ca82890576 0x16d42d6805d052e 0xbfc30885ef0fd6 0xefc4a382d6816b))) (q (q (w 0x1fac2da85ad00ba 0xca417f86110bde 0x17dc522801b016a 0x404084885d0f8a) (w 0xcb403d84ed001a 0x401180130f96 0x174007801b0a0a 0xb7401d40b58002)) (q (w 0x28201dc35d14de 0xec351875900d2 0xefc4a38525132e 0x1fac2da85ad0282) (w 0xbfc19686110bde 0x17dc522885d0f96 0xe4c1d5403b8f8a 0x8a40b084c70852))))) (q (q (q (q (w 0x14e4200826103ba 0x1ddc34b877314ee 0x694243803b0ee2 0x173c05a81c71272) (w 0x254006807b0c22 0x4c04d80230202 0x1394000805d001e 0x21240e9822c8027)) (q (w 0x51c04d809709de 0x14c4440846104f6 0x21f4009847f1116 0x4e000800f00f6) (w 0x167c0c584210b81 0x1fda011c5f50d62 0x9c415e82450b02 0x9f41ba839509fe))) (q (q (w 0x13c1dd82a906aa 0xef40a0805d0046 0x1f2c17f87eb0b5a 0x1f142fb8a4510ba) (w 0xee102890c8047 0x77c25786eb03b5 0xe0427f82450c16 0xec17182f50516)) (q (w 0x204c1b580230036 0x21743e583bd065a 0x403d8013001e 0x5ec45e84ae8047) (w 0x25c04d8991045a 0x14e402180a08077 0x19ac34681a10796 0x1c4c38f87250e42)))) (w 0x21743e582ff0282 0x137 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,73148498431232716089049120),(1,14794586003383372562438),(4,1026919682631073927),(7,1080990366688133214),(9,73148498570844304537534496),(11,657604719695413264),(13,11677712430),(17,4908922549543220459107617986035744),(28,203417369329699),(29,72846267070904653654941830),(35,8744783628215627874498),(36,1630433364417265706),(46,14362820694),(47,846853145309238580850876645446),(61,76171255895781842031984672),(62,1589866879756230705),(65,6494033124652764766344),(77,22107821764908820043910663350056168616844849430560),(81,117570471157442691138142214),(82,6678442016945168629896),(88,981897978128842833),(91,7932973744041330139274),(93,111829881547431942942285874),(94,118208171532426),(96,1058470171944280203),(97,824246152245329953),(98,100615985488010),(99,222109200908327),(101,1053941280395296874),(107,12483747926),(126,102265185861767),(127,119857371906183),(129,107214867251356),(139,4612208487667316785184),(140,4243161012350191132694),(162,873790146729820294),(163,873792345753075846),(165,124804368777350),(166,222108060057634),(167,873793445264703622),(168,873797843311214726),(175,107214464712872),(178,161631296610310),(179,508963389050585136),(186,1035937327380496551),(187,8634112156677162000518),(194,32342455320769489149247494),(198,3416435),(200,163425616307353245215308726278),(201,10994736874783114616842),(208,4243233078744483184682),(209,1053937981860438154),(210,1053944578930204810),(220,76473450479738993235148974),(221,1067478468093370536),(225,76171182140359338062487722),(226,130302598029450),(232,1360149213027319846),(243,111230030877649035384799279),(246,95),(257,131953275027600),(258,13960339595),(262,168229171781650),(263,4206308036809350012946),(266,581900130890490747562029564038),(267,1094478076094898346),(268,1657386792527913008),(269,8965991420966902775942),(270,8929070911221921120426),(271,1089973376486105234),(274,139102986346675),(275,1103515515208163498),(284,1414189110826254383),(299,37480390031619712386088988),(305,1139543211641249949),(308,10604478497),(309,73148055830958390418612246),(315,194621209395299),(318,1103514963975757970),(321,132506990739537),(323,1085497268072161425),(326,15369707734),(327,626470506145563408941379551426),(329,132505715417264),(332,76171255918323485374070989),(336,188022327468039),(338,487301631484064890391735115939970007236679),(339,27649802344),(341,522474737688510496),(342,69823878752919380542677186),(348,1035945575462789254),(352,12322848430735546228806),(353,132506990485703),(357,3481969),(359,9298240006266692165771),(365,7017998479299053705295269300813830),(367,12175256455500821782538),(368,12175328513094859710474),(369,599233709292125307270466224332),(372,6107160605),(376,1062978719373934731),(377,981897982156300426),(378,8634067138824709456076),(379,1053962173263995018),(380,51683154042912),(381,76171182131347190535807123),(390,1067482319001608397),(392,12765628834200420605963),(398,13651113095329265180691),(401,114363102445643),(418,8412670175645416308881),(420,37480722275698114281439266),(422,13651153627726515724338),(423,100615985537177),(435,12470512453668838203410),(437,1139543762806735053),(439,12618090908207934595091),(440,1441220604195110944),(441,16242155731),(444,113260301500449),(447,810742502202261534),(451,1139539913509396685),(454,132506990485680),(455,626470506145563411690359947458),(461,3689610048812018393098),(462,76473487395749536770457772),(463,1630433364417462346),(465,1859767),(469,522480785271013458),(470,3468402267056396386336),(474,1139543762470928564),(476,4169432586702020804640),(487,15052993575241854238749),(489,2515266406971510306941989988876316),(490,9335147000265996673211),(494,9335079443521531822237),(495,626470808782806145974608036021),(496,13873626950668336824404),(497,68727262109756),(498,106394770212927811797835808),(499,193520221151305),(500,3506207),(501,1540294300586926150),(502,1414190210405064749),(503,193519348686880),(505,126454441230369),(506,409872651369660447),(507,711649014735487009),(513,194620672491619),(514,125903880405126),(515,15705358563),(516,1859799),(517,16242262243),(527,10671538209),(534,1085495618804785327),(535,128106460790951),(538,124807925784691),(543,28413151371721600211050538),(546,13873572903074627633224),(547,1139543762806472877),(549,1085481323140030609),(550,131957033582792),(551,128108541313192),(552,131957033337000),(562,1080966725577523312),(569,14020088509751536091181),(570,37783101318067909449760802),(571,1540294300586926102),(572,13429734148749316948012),(573,129205167055014),(574,13429788193594314162220),(577,1085496717980590253),(579,1085468127255675049),(582,1135039063399416012),(583,1080994218401956012),(584,76171219020333934464827560),(585,9298240006267967209642),(595,1035927981598785670),(597,119858982264864),(608,7969754636150751019153),(609,562999985160192032),(614,517970588104056911),(619,131955220938833),(620,932341339932147846),(622,124806650757288),(632,623994928667413969166757707983),(641,10470228001),(643,100615985389601),(644,14351864145614343323654),(645,1035945575932575878),(646,14499438098204019736582),(648,213311967035426),(649,14942159955973048975366),(650,15089733908562725388294),(651,224856839127074),(652,255045873673460613462607675402),(653,71032730817082911062605962),(654,4575296993366718644258),(655,3547451),(656,8892357580805304344770),(659,3318031),(661,1765458334472880134),(663,1085494517682217105),(664,76473487400253688703828142),(665,3416349),(666,102816082665617),(667,106394770266998495117033504),(668,51679194243094),(669,216060746104866),(670,4132561623149539852322),(671,842260000998998049),(672,14499591248083033849922),(673,3187015),(674,963872580207853600),(675,1914089222441812010),(677,129207314809039),(678,13208386729564038815814),(679,8412539555311223431340),(680,2711851),(681,3547439),(683,3186995),(686,3350835),(687,1053944579131490442),(688,1135020363647705166),(689,131953073455153),(690,3416379),(691,1711436585595797564),(692,932356185352691847),(697,12550455329),(699,3547457),(700,156546505898354161178027518096747805097990),(701,3219787),(702,14647165200672710262850),(703,3252579),(704,14942313105852063088706),(705,15052993570294320398402),(706,3285329),(707,1878064824006098994),(708,33853612518726032263757840),(709,130307833077937),(710,131951059410991),(711,711649014735487006),(714,3481935),(715,3514703),(718,2271877489007275099306782794203152),(720,14020088508102268911676),(722,1103511116020621519),(723,3383639),(724,8892357580805170053314),(725,3449175),(726,3514711),(727,3383643),(728,2028466291749516060052333485178886),(730,3514715),(731,846849518089057877544720253000),(732,1085497268004839597),(733,1089951383434608754),(736,51681073520682),(737,9335151511563211866289),(740,1080944184179867760),(743,3449191),(744,138550680191069),(747,13577366650333239574576),(748,127008023109834),(749,13466420430076284846086),(753,702641815480746012),(755,3416427),(756,3481963),(757,1657386792527921231),(758,96218878656657),(759,3449203),(762,1053922586415644778),(764,23622975519),(765,8707921672962785788108),(766,100949254004974105169363023),(767,623994626214575619725585899720),(769,563013181648896060),(770,623994626214575619725585907912),(774,172627285393437),(776,3440734),(777,3473502),(779,1026919683100868776),(782,2842718),(783,851283146124795995),(787,481935743771099215),(791,810742502202146832),(801,100066229723270),(805,1695939),(818,1080994218401956011),(819,106664104706182),(823,128654538801323),(835,120410483581133),(836,11812593707),(851,1080950781652107311),(852,113261912768559),(854,851278747542053002),(857,132505044336785),(858,9298244509318241714380),(859,1747451634289860642),(861,132505044328583),(863,1085485721589465289),(866,562982392235900960),(867,1842040973782655010),(869,423370803787333661),(871,13429788193594314203180),(873,119859250954375),(875,916151800327122249307646722098),(877,1135006073687965820),(879,1819509228327788578),(880,100067639132328),(881,1049465718582927530),(882,113261912653855),(883,1558296054712639567),(884,132502896590993),(887,32039412254177977467813894),(888,109413152407687),(889,120960977551507),(891,8634058125577939419274),(906,423388946534629408),(908,1035907085978181711),(918,1089984367172116511),(921,8486466158589753491595),(922,4746653365566915466453483746058440),(928,132502896558225),(930,9298240006267967471818),(966,102815008604250),(977,13429788191944845393964),(978,1080963428250878096),(979,995415378108162204),(980,196819561537603),(981,196819561537571),(982,279804675123404143396439597090),(983,13893189713),(984,13893189833),(985,13577587343757813801040),(986,1035907085977903135),(987,563001633689305117),(988,129206509478033),(989,3449209),(990,3088705),(991,128106997817542),(992,9335079443522806939842),(993,206715971575911),(994,3383390),(995,63779258556510),(996,1612398074985767010),(997,6308888608),(998,176475643273258),(1000,1080950781651853342),(1001,824246153117786140),(1002,3481959),(1003,4243233078744483151910),(1005,15839617219),(1007,127007486197895),(1008,8892393619499203035336),(1009,113813212455110),(1011,1053962173465280650),(1012,1080983767806247005),(1013,3506270),(1014,1080949679992578107),(1016,10738720915),(1017,87971601784967),(1018,129204361674891),(1020,226505704210464),(1021,132503701938349),(1022,1139543212648366288),(1023,7490080713748104462364),(1024,1139543212648317130),(1026,118208238706841),(1027,963850593868234838),(1028,3514721),(1029,1914089222441615402),(1031,102816552312966),(1033,14765744323),(1035,199018786103370),(1036,16980418780),(1037,100065357152390),(1038,10738720791),(1039,76472970792326687528386754),(1040,3416445),(1041,963869287847886934),(1042,14315123807345938333762),(1043,16980418748),(1044,1058448728581857446),(1045,1062978718233223343),(1046,127005875372207),(1047,3416411),(1048,132505581248713),(1049,9335079442423026933899),(1050,127005875364010),(1051,8929260079443331440723),(1052,138548934582331),(1054,1089973374874959933),(1056,927821796849270862),(1057,100065222189087),(1058,8633787858466026315806),(1059,8929278060856559296542),(1061,131955691233424),(1062,129207314800721),(1063,127007553347719),(1064,1414189110893436975),(1065,11585118287070851620893),(1066,118211460325511),(1067,7933032288087505436807),(1068,138553096323104),(1069,13892149319),(1070,6308986912),(1071,51683221266514),(1072,30225580658760535538483206),(1073,1134993975368638494),(1074,933974),(1075,1761394),(1076,100616455241779),(1077,71032730812578761746538634),(1078,114363102060679),(1079,981863889644429391),(1080,563013181447528522),(1081,120410416455878),(1083,111834973357709642949214290),(1084,1058466323385409671),(1086,16242229475),(1087,1711436585663037499),(1088,15772434571),(1089,129207314800838),(1090,8892393606303452627088),(1091,13356005721448725102666),(1092,139104060407989),(1093,1139543212648317098),(1094,15906234541),(1096,9335115470669551730844),(1097,129205167063215),(1098,139104597278781),(1099,1139544862318485724),(1100,12685009069),(1101,139102986297517),(1102,11745444009),(1103,11745411211),(1104,132505111232617),(1105,132505110650929),(1106,1558304301117038671),(1107,307043588298061411508329922592),(1108,134702725243050),(1109,190223900958794),(1110,1490977),(1112,109413622153383),(1113,9298244509318241714379),(1114,1139539913509298381),(1115,87421443293329),(1116,3689623566208104488970),(1119,68725785231389),(1120,1135020365459718225),(1121,1139540462862213293),(1122,563013732344250460),(1123,8389353504),(1124,277331515939597768003812868140),(1125,113261912653871),(1126,103366643761299),(1127,51681006338090),(1128,113813010128967),(1129,14564376781),(1130,1612350795918622790),(1131,86871888756769),(1133,132505044304017),(1134,100616052662425),(1136,193138595101796551330933850118),(1137,19949416075656205592248326),(1138,51683221176352),(1139,132506990280809),(1140,1630433364417462314),(1141,12322934004626561294410),(1142,33853797224887238302990370),(1143,100616052662407),(1145,76171182131347190535807180),(1146,563001634427633696),(1147,1139543212648267957),(1148,1139543762471190740),(1149,1062978719844114637),(1150,7383693401798483610300883088785451),(1151,1666430276136091730),(1152,181975885643810),(1153,15705284811),(1154,8892393618398818992328),(1155,270248416456818720),(1156,8633913996643820191879),(1157,100617059377297),(1158,873794544776331398),(1159,1441184319573041169),(1160,508958438966288416),(1161,1058470171944542378),(1162,269901154809098583199109849122),(1163,9335151499467107565724),(1164,423364756406353958),(1165,1026919682631098536),(1166,11806479189566281744401),(1167,1089950282311655455),(1169,8892366589103936454790),(1170,1049465171377447046),(1171,127006949105834),(1172,13651113095330943262770),(1173,129207784546474),(1174,113260302041135),(1175,1585335794619645981),(1177,8707709979582654013469),(1178,114363102224523),(1179,76473487157030168680571050),(1180,1139543212312354989),(1181,1139539913509036205),(1182,138553096110173),(1183,927843787483856943),(1184,981886983817895994),(1185,1139543212648366256),(1186,100065222451247),(1188,8929278042715557077101),(1189,1103514962096447634),(1190,927841585709375559),(1191,1035927977571737699),(1192,9335151511563211866284),(1193,1139513522210095274),(1194,96768768680071),(1195,127005338452103),(1196,1058470170803527855),(1197,125908041678926),(1198,96768768532615),(1199,8892141388779454971934),(1200,76473265980763713637466300),(1201,1657386792527913007),(1202,8892141388778314014750),(1203,168229171781655),(1204,914332989542072466),(1205,1139544862318485692),(1206,1139544860908757149),(1207,13355929156955920621615),(1208,1135026963468754974),(1209,139104060145757),(1211,7305734908138730094727),(1213,15637799081),(1214,1053962173465305226),(1215,10604380193),(1216,76473598022154291630325941),(1217,87421443301514),(1218,1558296054712582175),(1219,87421443252359),(1220,2515266406971510302438390361505820),(1221,13208386729564038815782),(1222,927827294809628700),(1223,8633913992795529773191),(1226,8892393618396671246511),(1228,936862528054157394),(1230,100615917846558),(1231,626470506071704371203474423965),(1232,76473450479738993033724076),(1233,7158160955549053804682),(1235,66196326490280453752537226),(1237,129207314800841),(1238,72544220132995625224077456),(1239,846824135369298031490825379862),(1240,1053968764226060393),(1241,68915929865478614002499718),(1242,824256600089026695),(1243,1058472370632253579),(1244,13355924648408021327914),(1245,8892389113699277291697),(1246,6107168797),(1248,13651113095330339184727),(1249,8412557571359201657000),(1250,1135040163111411824),(1251,8929206002164486258781),(1252,111230030877649032968880176),(1253,65893947393870761792094364),(1254,100617126535303),(1255,76473487395749536770457777),(1257,8486430102296889712670),(1258,930968692754622515673381224482),(1259,8892357563211104788625),(1260,1089984369185931311),(1261,1053944579600277547),(1262,753696),(1263,8043483057952845250653),(1265,1035926881885814886),(1266,1053929183887835183),(1267,1089957980906864687),(1268,1085495067438088337),(1269,129205167055017),(1270,1058448729051619463),(1271,1441214007192444960),(1272,100617260548135),(1273,963857191340261423),(1274,14942425704639981224002),(1275,7895922622209901772886),(1276,1842027227269840925),(1277,15053106169082238533698),(1279,206715971313737),(1280,1842027227270045730),(1281,1058466873409659027),(1282,747746615026334872448526532642),(1283,7674638254519522304136),(1284,120410483581067),(1285,413),(1286,8634058125025498710151),(1287,4027015218),(1289,655392),(1290,4026925088),(1291,9335137998015349260457),(1292,32438814507037),(1293,1810464),(1294,11878760480),(1295,416),(1296,432),(1297,62128715849760),(1298,423388398120861725),(1299,4612194976866287083552),(1300,14942159963120948469778),(1302,1139544311153205436),(1303,1139543212648169648),(1304,1139543211641364653),(1306,129207784521867),(1308,11806735941475158581280),(1309,1080977170870698031),(1310,9298140877040802046033),(1312,109412029908191688335450154),(1313,981863889644150815),(1314,3080293),(1315,1819509229133193250),(1318,37782621630646255813632034),(1319,702640710801121296),(1320,10470162465),(1322,1035914782559297553),(1323,13208332681419566997542),(1325,8855491110951476633678),(1326,51681006321693),(1328,1080962878159519856),(1329,8854941604723439501356),(1331,113652751979875015198408777),(1332,1558304301049831453),(1333,1049464069583937707),(1334,104580717310647218387673146),(1337,10604445729),(1338,8855491099955487432747),(1339,981883686357368922),(1340,1135020366264770638),(1343,9298212957725321977899),(1347,9298217472871969300561),(1348,9298086840444423741521),(1351,1035945575932059782),(1352,13577366650333239762992),(1355,837748700830187551),(1357,5111761502371808633840335143911558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaec36582751311 0xa5c15c81df072a 0x69404d832903b2 0xb4c01d81c71272) (w 0x1bcc1b582f5148a 0x17dc2d6832d05fe 0x1f143f587cb077a 0x27407880e710ba)) (q (w 0x3c2768023001a 0x17403d80130752 0x992011c4e50002 0x51c47b850101ce) (w 0x11842dc827b076e 0x11fc44585311102 0x1ec00080130046 0x626f800f10fa))) (q (q (w 0x1a7435184cd0d25 0x30a009c1270d2e 0x14fa011c0010a0e 0x34a01dc26901d2) (w 0xae416282c9012a 0xd2c547832907ee 0x17413580130152 0xec4bf8a73023a)) (q (w 0x4007802309ca 0x4b42f1401389be 0x8e078850701c6 0x9a407580e707ed) (w 0x600080130046 0x1a6a009c4011371 0xd842bc4023824e 0x2561a58a0880f7)))) (q (q (q (w 0x220a04dc7cd121d 0x9ec190409d856e 0x105c45940a184f2 0x105c30240b58bfe) (w 0x2d419340c38d6a 0x105c20c84a88203 0x4ee0f2849e820f 0x119a0a0c2550b41)) (q (w 0x53c54d41499396 0x214c37c414f8296 0x22c20f7c70b0cd2 0x84e2af81a502a6) (w 0x1d943b381410ed5 0x3cc2dd42218ce6 0x9ae0cc84a68453 0x16ea137c2f70655))) (q (q (w 0x11fc2fd429b81ea 0xaa609786328547 0x1a7a15cc1270d2d 0x7b447a42c5824e) (w 0xb460f6861c8593 0xb5e0f6824f087d 0x7ee0fe81fb14ed 0x239216ec31b11a9)) (q (w 0x7b4513430b83da 0x1d3419987748637 0xc9623f838c8643 0x1a821b2c2890f4d) (w 0xba1f8c6930666 0x7dc4aa43f782c2 0x108600489b2882f 0x1d6c3aa8a5b08b1))))) (q (q (q (q (w 0x3940a3824289df 0x51a282c0e90436 0x7b430845078332 0x14962bf85dc8a1f) (w 0x1f82294c1ed10bd 0x14fe413847f12c2 0xffa1cac1ed0729 0x7b41fd43ff83da)) (q (w 0xec60f683b087f7 0xff21d7c1ed075d 0x7b41fc43fd83da 0xe660f6839887f3) (w 0xeca1cbc1ed072d 0x7b43fc43b383da 0x15ae0f687b68aab 0x1faa2bcc1ed0e29))) (q (q (w 0x7b4309457f83da 0x167e0f688ce8b23 0x14e202fc1ed00bd 0x7b4160453983da) (w 0x6e0f6801a8583 0x1f5a2d0c1ed0b6d 0x7b41d545b783da 0xaae0f682aa8757)) (q (w 0x23122e2c1ed0f8d 0x7b430145ff83da 0x10fe0f6843e8c07 0x682302c1ed1449) (w 0x7b448c41a183da 0xbe60f682f88c17 0x29722e0c1ed0b81 0x7b4488460f83da)))) (q (q (q (w 0x184e0f688a68c23 0x14da30ac1ed125d 0x7b445f453783da 0xee60f683b88c3b) (w 0x45a000c1ed0001 0x7b4007411783da 0x19060f68a22801f 0xeb20b3c1ed02cd)) (q (w 0x76400d41ed83da 0x1a6e2d68398875b 0xc9a16bc3c705ad 0x76c00d46b19166) (w 0x1af6039801a8d6b 0x1b0e39480730d21 0x16ea0a4c19b0291 0x1b2e193884f05da))) (q (q (w 0x17941fe83030941 0xff2181c3370b7a 0x20d2375c32f0782 0xdc43d146ed833a) (w 0x11ac3d047138316 0x1cbe06e85ba8e2b 0x18dc39bc0df130e 0x19740968681025e)) (q (w 0x16ea3d1c1270d46 0x44a05cc0b90166 0x282c300407f80fe 0x167a27bc4f70227) (w 0x9544f747a78316 0x6c60d885168f6f 0xfaa294c35d0a51 0xd741d947c58b5a)))))) (q (q (q (q (q (w 0x11f62ed847c8f8f 0x712179c30705e5 0x12e19380870096 0x6a0e2c9350ded) (w 0x61c23e45db83ba 0x6d41f6447d831e 0x122423f82f487db 0x4400a80168def)) (q (w 0x108c200870e802f 0xebe1ae83ae8f97 0x25823e6c35d0755 0x17ea3e7c47f0fb6) (w 0x17922fdc461060a 0x108a3ebc4a31416 0x13c17947d9853a 0xb842a881928fbb))) (q (q (w 0x65e0cb85ec8327 0x287a089c11309e5 0x161e1ae85518b0e 0x17b609f814308b9) (w 0xfd616c835d07e9 0xec23f2c34b0959 0x3bc40347eb85a6 0x193c34a898701be)) (q (w 0x202c2c847ef824e 0x4b43f786728fef 0x3744fb47ef80ba 0x4ac33981250d2a) (w 0x1a543f987ef0c56 0x18ac08e864f024a 0x2fc06841258fde 0xf0c1fd4035806a)))) (q (q (q (w 0x4ae4aa801a81a3 0x1642224c449095d 0x11ac08947ef8bd2 0xca417282ac8ff3) (w 0x882156c345064e 0x886339876b07a2 0x200e12d88a909f9 0x284a2cbc5970afd)) (q (w 0xb643fb480b865a 0x19be33782428fef 0xd74406c2d90765 0x1c0c37f870b1023) (w 0x1a7c40886a2902b 0x1cd2408c6930d2e 0x218239ac327060e 0x8dc021801d030e))) (q (q (w 0x61e50f85650a72 0x60c11f85c10df1 0x165c2fe4835848a 0x17f640483fa8b2f) (w 0x16d438889730761 0x170441a857f0496 0x66c22f86f90306 0x77400287030fce)) (q (w 0xac19582d30052 0x20d407b89a6906b 0x14014802b0656 0x1ec41a983268053) (w 0x1404242845f08fe 0x4cc08684c30e22 0x143818105021e 0xa408d811d000e))))) (q (q (q (q (w 0x1be40ed81df03ba 0x92404d448588f6 0x152c33480810c42 0x77c37c848501c6) (w 0x7740ed847b0306 0x245a04dc0290236 0x202c19444859096 0x26c41ac02d0987)) (q (w 0x26e014811b023a 0x222241dc3d10615 0x226c370898f0b16 0x5ae002855f02d6) (w 0x5ac41fc83b0e21 0xedc19680e30cd2 0xb419583290fce 0x46c08e80050abe))) (q (q (w 0x20fa0b5c09b0052 0x1c1c196858b12c2 0xa408d811d0dfa 0x76c070866912fa) (w 0x1f9c01681dd047e 0x5ac04d800501ee 0x11ac05a870c8053 0x1c442d985e908b6)) (q (w 0xb4c28089330762 0x71419387350612 0x7740c1823f0052 0x19a415a82b7005a) (w 0x38438187e712fa 0x26c385816b01ee 0x249c2534029800a 0x26c02882128137)))) (q (q (q (w 0x84a0b5c329064e 0xa4407809b009a 0x206c07882f68427 0x84c1958305009e) (w 0x5ae014880f02d6 0x25c08d8081040d 0xbbc44684a51036 0x10cc195832908c6)) (q (w 0x129c0ee889d0136 0x26e0b5802903b2 0x19a407886050e05 0x25c08d811d0c86) (w 0x5ac04d819d1036 0x284a109c32d0052 0x9144484305823a 0xf1416b843f0e22))) (q (q (w 0x1be406e87030cd2 0x67440d8183101e 0xb9c169854b0052 0x26c109832708be) (w 0x4a450c402982d6 0x4a634d857e8137 0x16ac287416b853e 0xc1216bc4770427)) (q (w 0xb9e01486ff066a 0x1884182c1350c89 0x1c32173c2e708bf 0x260c322455f8c82) (w 0x284a2c5c0f50236 0x181631085b3866a 0x14a22c5c2e70b15 0x1cd6334869b878a))))))) (q (q (q (q (q (q (w 0x162c381881d05ad 0x201438042e785ce 0x145a2c5c2e70c8a 0xff41e7890f03d2) (w 0xfbc1828621066a 0x1c14505856d0b7a 0xc1608e86ab0df6 0xf1438582d11149)) (q (w 0x1be407b870310d6 0xa437f8409060a 0xb9c38080050b16 0xb9e099860485a3) (w 0xa437f82d10cd2 0x1bfa168c58b023a 0x162c08e802905ce 0xc1440786f885cf))) (q (q (w 0x162c16882e70cd2 0x1bfa168c0290dfe 0x1c24432802902d6 0xb46168870f09b6) (w 0x1bfc19a845f0235 0xa616880a90052 0x2a4014841f1425 0x92c27b402985a2)) (q (w 0xb9e26485fe85a3 0x1442182c47f1055 0xe5220fc26d03d2 0xcf4412445f8b62) (w 0x25a41dd43398672 0x131c2e181d88777 0x143c20085ef0976 0x21f402784670f2e)))) (q (q (q (w 0x85c2e482090f3a 0x5c43c888cd0486 0x10041d5404f82de 0x1d9c3ce877506ba) (w 0x139426f84c701f2 0x6643cb89510b92 0x1e44027819b032a 0x2982027c16f02e2)) (q (w 0x5a4027825b04ba 0x14e41c983aa809f 0x124c3cb84010b6e 0x1194350811f047e) (w 0xe8c3b3879d138a 0x964272867f09be 0x5bc0b4816114c2 0x22640b88791009e))) (q (q (w 0x39407485c8823f 0x654115824283b3 0x1341214217823e 0x1d9c294879c8457) (w 0x1dd41e384e509be 0x270c11585c901f2 0x1e7c0b48785042e 0x76433f811f009e)) (q (w 0x47e0ee804f82de 0x1b5a0b4c23b03b9 0x143c1ce81d98bde 0x82441481d70476) (w 0x273c0ec850e842f 0x85c0b4847b03b3 0x7620a9c20902a6 0x75c0de81c108c6))))) (q (q (q (q (w 0x21f40a98a61032a 0x82402784df09c6 0x13e027822d0422 0x25c2e480bf0cb5) (w 0x13e08f804f0332 0x1c0a04bc7ef08b9 0x63450f411f87d6 0x7cc00d41538976)) (q (w 0x766264887e82d3 0x85e177819d08cd 0x14843e085a5112d 0xbac51a422b868e) (w 0x28bc0bf87fc84b3 0x1fe040807e82ff 0x1a5a12ec1f30c2d 0x175a177c6a30f9a))) (q (q (w 0x24a43b9439383ca 0x78c2b543c78eee 0x12f41ae83c688cb 0x1a744238152878f) (w 0x1bb44db41538d46 0x33632580cd1346 0xcaa249c005151d 0x5d419444bd8fc6)) (q (w 0x13de1aa839482eb 0x123c2c5c159126d 0xad4439448f8cca 0x6ee20c81ba8b63) (w 0x3121ebc3d706d5 0x41c3f040c58fa6 0x175e41389608b87 0x108214cc3870531)))) (q (q (q (w 0x103c476415f82be 0x1236247848c8843 0x11f203dc27500f5 0x6bc389447d827e) (w 0xa16142828e835f 0x1082147c2af0529 0x11c193442183c2 0x93423940478f62)) (q (w 0x11ce1a68696849b 0x123e5098a8913b9 0x15440c683c7106d 0x89611286168bff) (w 0x17ec2568a6b0951 0x1412240c92b0902 0x1204151450584be 0x19ac12a87268903))) (q (q (w 0x13444b645fb9072 0x9760fb825c8c0b 0x23ba30bc29f0729 0x6ec23346658266) (w 0xc7c4dd41bb88c2 0x1bb64e387a0863f 0x1c4e1ca894d0e11 0x27ea3e6c5631429)) (q (w 0x1f4e1fd83ff0662 0x7c60f881f506fd 0xca21bfc0310105 0x11a42e1442f885e) (w 0x1f8e0318a4e8fc3 0xa7c3f7c40111a9 0x56c0838206900b 0x924338481d82ae)))))) (q (q (q (q (q (w 0x20a60c585c0904f 0x1e62415c1f7142d 0x161e3fb87650b0e 0x1e423fbc9ef0e19) (w 0x1e743ba87970176 0x79425048398ece 0x1d744028770907f 0x21410148498ee6)) (q (w 0xa9421141bf837e 0x26341e280b08407 0x28b2058c9dd1426 0x100438f42a587b6) (w 0x253c38543db8e42 0x214e20484669097 0x1ba43f980b30ccd 0x5fc0ff4667916e))) (q (q (w 0x23ec151485d945e 0xb4c1cf42a388fe 0x2186096857890bf 0x48e31a81230d41) (w 0x18d608e88ef14e5 0x19623e4c43b0f91 0xcac16986570342 0x84411680bf0056)) (q (w 0x27b427181dd0306 0xac116487382de 0x5bc0ee832b0482 0x684235879490eb) (w 0x25244ea487b88b6 0x1b343c7879b0432 0xa541ba887b0e76 0xbc11d82af139e)))) (q (q (q (w 0x77c0c1800b045a 0x68432b473b89c6 0x21b419684a31362 0x17dc2f4873b017e) (w 0x13c50585910bca 0x21cc0af81f702fa 0x77c0ee81950306 0x137c4f684e303b6)) (q (w 0x1c54027417d82de 0x8b4108825d139e 0x17a432e845b017e 0x1e6450a8591048a) (w 0xb4c172817d0f46 0x77c0ee818310ea 0x137c4f6816f03b6 0x684169887482fb))) (q (q (w 0x60c3c4877d0f02 0x27b4271816f03ba 0xb7a0bec17d09be 0x104417e81b51202) (w 0x2814128867a84bb 0x97422c840d0802 0x154c3058045027a 0x1c562c885e91442)) (q (w 0x12fc20983610309 0x115412182090976 0x287c0c687150306 0x279c1398a15048a) (w 0xd8447f427391ae 0x6840c181850486 0xd8650f818d0802 0x115650a824514aa))))) (q (q (q (q (w 0x115622a80610d1d 0x115431283610c61 0x285412289f313ce 0x27cc46b8273102e) (w 0x17a41d480ed01ee 0x6c27180190b22 0x9ce18984df02fa 0x3dc19685f90c35)) (q (w 0x239c2124455864e 0x68422b81c908d2 0x18c4200845505a6 0x77c2c681e30c6e) (w 0x1f542bf880904e6 0x6c27185910bd2 0x3dc4f284df02fa 0x11520e4c17d0036))) (q (q (w 0x6c2bf880900c2 0x8ac4d6427385d6 0x19840f1856b0d4a 0x118420c82730c36) (w 0x235c04e887d0532 0x724175832701da 0x2c26f817d0036 0x169427f417d81ee)) (q (w 0x1064023823f0f82 0xd2c230846709e2 0x2742a589ab10fa 0x11e00584df05d6) (w 0x3dc07682691425 0x3b4134409d865a 0x95433d41c981ee 0x25244b1422b8f2a)))) (q (q (q (w 0xd82139c79b0f86 0x100444387470f16 0x17dc2f2822104e6 0x16442f48a0b0c02) (w 0x1e841e881408443 0x8aa0a0c7990d02 0x1b5c30881410442 0x774300818d0036)) (q (w 0x90411e8a0b143e 0x640e480ed0186 0xb9442784df008e 0x5f404e8327055e) (w 0xac016822d0412 0xed44e7804a8187 0x6820a0c495047a 0x1d9c3cb836f030a))) (q (q (w 0x1e0c3ce86a10f22 0x275c02541c98e7e 0x722025c1070b86 0x5062bf85ad0282) (w 0x7740ed823b139d 0x3b402581410036 0xac11682110186 0xa5c157802d004e)) (q (w 0x11c26f80f70032 0x11e0be809d109e 0xca2061c8190449 0x27419382d3008e) (w 0x2764e6801a808f 0x50622682af0f7d 0x1db43c389c10ebd 0x238a0bec413081a)))))))) (q (q (q (q (q (q (q (w 0x2ec1888397011e 0x18dc316863306ba 0x1ea43d580610c56 0x155c19c41c98f6a) (w 0x11dc05d84cb12ce 0x211c34b82ef1426 0x1a54351869f0d3a 0x25fc0e4861b0d1e)) (q (w 0x1f542bf85b50b5a 0x287c0c6817d0b22 0x1e4c41b84be8393 0xfac3b842218846) (w 0xf1c2598394847b 0xf141fd423d847a 0x88411e87770d02 0x1da42a687648443))) (q (q (w 0xa5c10482210ec6 0xbc116811d01c2 0x6340e480c911de 0x287c2d688090faa) (w 0x25ec00d857f0b22 0x25f4227817b0302 0x10ec26f822f0032 0x726023800509c6)) (q (w 0x18dc316834d0c71 0x279c23986a48443 0x287c0c6822100c2 0x9ce4bf84c2847b) (w 0x113c0bd8181005d 0x50413980c90d76 0x11943b5417b89c6 0x19d20c0c62b0ce6)))) (q (q (q (w 0x9ce3e387790ad6 0x9cc3bb86ed0761 0x16d40c6822103c6 0xb4c0c0857f143e) (w 0x384120888b08ce 0x21f402388ef023a 0x27b400d84df09c6 0x1ab429f42218412)) (q (w 0xa6600580051116 0xa6411ec23d13e5 0xac11682090442 0x6c0bd82af005a) (w 0x11c0a081c913da 0x50626f84e310fa 0x5ee08e88ef12fd 0x1e620e4c5ff143d))) (q (q (w 0xa663c987a11522 0x72426483eb0ef1 0x1d92172c57f0b5a 0xa6417287630fde) (w 0x8b4104823b139e 0xac0aa85e50faa 0x81c5058591052e 0x76c0ca87e703be)) (q (w 0x5bc0ee89ed009e 0x138c02384df000a 0x61447484fc840f 0x38426383630302) (w 0x91434a84bb097e 0x1d9430880610802 0x1d8c092872b0eba 0x17a400d80190c56))))) (q (q (q (q (w 0x63441c817d0b22 0x11c2718207143e 0x1214193418189be 0x184412284ff1206) (w 0x61647780e1023a 0x11a417b87af107d 0x1427f84fd061e 0x97c46b89ee8477)) (q (w 0x15dc0c2823b048a 0x8ee50585e51442 0xa6631880bb0c65 0x1a7434b80bb0d3d) (w 0x290c03082988177 0xcb40b340bb8176 0x9cc11582d3064e 0x23bc070811d0c22))) (q (q (w 0x724263823b0176 0x16d42b1801b0302 0x287c0c688390afe 0x137c02384e3040e) (w 0x61426385c48177 0x38434087b70f42 0x2ec3c987a313ce 0x28842bb801b1072)) (q (w 0x138c1038a1f031a 0x182a05dc04709be 0x8b40b082430306 0x1401587e68303) (w 0x614506822c830b 0x11c00280bb0412 0x11a441f81228177 0x60c08e846311de)))) (q (q (q (w 0x914305832d142a 0x6040b0816d02ea 0x6c26f887d045a 0x48e50585e50ac6) (w 0x5d623382d30f8d 0x6063c989630f39 0x5d43b189630ecd 0x118c23489c90302)) (q (w 0x158c00d887d0482 0x282c2f2857f0b6a 0x11c26f84e3040e 0x1ecc34e41758176) (w 0x1844d7862c8303 0x27cc35387d70302 0x3240158329065a 0x2ec0ba81230152))) (q (q (w 0x15fc50585ad0bca 0x11c103801b0ac6 0x284a05dc4df09c6 0xca4091c32d02f6) (w 0x137c11e41758056 0x5fc11682090442 0xc240ff82f702f2 0xc9c25784a90382)) (q (w 0x1400d81750246 0x48e05d8141008e 0x1aec271880b0201 0x2ec09189ed02f6) (w 0x207414281c48203 0x1aec27181011016 0x11c0b781db03ba 0x2ec09189ed02f6)))))) (q (q (q (q (q (w 0x258c19d89148177 0x192432d83bf0c22 0x277417f86510c7e 0x5f450585e51426) (w 0x18d40238a1f031a 0x40626f801b0cae 0xa7417f83bf0b39 0x18d41f58a1313ba)) (q (w 0x192432e857f0b5a 0x194432786530cae 0x11c05d80790626 0x40626f8101092a) (w 0xa1412f853f05ed 0x3441e287a10d02 0xfac3c487a307f6 0xa5c2bf85ad1012))) (q (q (w 0x1aec005834b0652 0x11c05d834b064e 0x7ec5034123800a 0x48c11682110096) (w 0xb435d8031017e 0x11c05d834b0652 0x1dac1e182e68097 0x11a418482f708fe)) (q (w 0x12c3b4875d0b86 0x11c00286bb064e 0x2ec1a5810109be 0x234c1c4828e8097) (w 0x5e401a84c1005e 0x22c0df820102ae 0x48e0058031017e 0x11c091813701fd)))) (q (q (q (w 0x40405d804b130e 0x7940b383f281ff 0x50609386a08247 0xcb450981238246) (w 0x404025898701fe 0x12e271801b0176 0x71411682911385 0x77431a8a13065a)) (q (w 0x1f9c015890b0a6a 0x5bc23d8047000a 0x8b2015c0bb0096 0xfac3b740ff9386) (w 0xa5c07f87610f12 0x2fc01884df005e 0x14d42bf85ad0056 0x11c025816f1216))) (q (q (w 0xe1403f402b8176 0x2141a280a701a6 0x12e0418057037a 0xe9a02bc4df043d) (w 0xbc0538083855e 0x240b680350982 0x9a401180a50096 0x5ec01884e511de)) (q (w 0x12e05f800b023a 0x242202bc0570459 0x7941dc4085800a 0x12e02586348177) (w 0x75a069c00504d5 0x4060b7819503e6 0xb24185849b05a1 0x5d60aa87a482db))))) (q (q (q (q (w 0x16f41fc849705cd 0x1b1c27941799416 0x5ee3318677092e 0x11d427981b10941) (w 0x13ac22189fb02f6 0x132433686630cee 0x18042fb85e50792 0x5e4153417b9416)) (q (w 0x5e6264817b1416 0x1b320bdc1c308c5 0x60609f81431372 0x6a0c2c4e100b9) (w 0x126c15541b18d12 0xa5c1fb41bd8932 0x3bc4c38228837f 0x70e12c851a8383))) (q (q (w 0x7163f980f10535 0x1b2c0078855008d 0x1254387880b01f2 0x1bd43d180730eb2) (w 0x7263d1880a808f 0x144429c80a30f4d 0x91c0e4854b0f32 0x19c30880470e4a)) (q (w 0x1d0c039875900da 0x1bd43c386d50f46 0x14e404883b2808f 0x14e405588648147) (w 0xefc4ee41d78f46 0x6d441f833b0b06 0xb2c30887870e86 0x79450583030b22)))) (q (q (q (w 0x1ddc0a687a30dea 0x28a403680670a2a 0x1e1c3a1804703ae 0x28a023c6d50dea) (w 0x284a051c57f0b6a 0xf0c1f041d78f46 0x143c3dd85ad00be 0x1e8c2bf880907f6)) (q (w 0x9dc0da845a80bf 0x109c21181cf0a32 0x17c3b482b30f26 0xbfc1a08281057e) (w 0x17c42cc85a307f6 0x28a428480030b96 0x173c2bf880900f2 0xc4c2c885e90a1e))) (q (q (w 0xca414b832705a6 0x2854023879d0696 0x1e8c3a1806d00ce 0x75c37a87870daa) (w 0x1da4055839880bf 0x1ddc04a85bb10aa 0x1e8c02f808d0146 0xc9c169857f0b5a)) (q (w 0x1e741a58329052e 0x19c001405f808e 0x1d0c36a83670b46 0x1243cc408d8dea) (w 0x1e8451784ad0396 0x2b41bb808d0786 0x1bd41cc83950156 0xb4c2c885e90b5a))))))) (q (q (q (q (q (q (w 0x77c1948297064e 0x1e8c2bf880907f6 0x22402a82f68093 0x28bc25681370912) (w 0xf0c1e287a10d02 0x19741a583270752 0x139445087ca80ab 0x1543bb854b0f32)) (q (w 0x1243b482b30f26 0x15fc40487a307f6 0xca414b850f0b9e 0x77c023879d0696) (w 0x11e37a872d00be 0x11fc51788c310b9 0x15616988aa8093 0x11e37a8047123d))) (q (q (w 0x197202fc0df0e5d 0x22602386a30e6e 0x95439280e10d01 0x285402386a30496) (w 0x22431b81e30f46 0x1874340408d8dea 0x1c92046c7a3011a 0x288428f81c110a2)) (q (w 0x78c51786370f32 0x11c351865d03be 0x1e7404687a10392 0x285437a87a30c22) (w 0x3dc41e408d8f46 0x1a8c32e81c50262 0x1faa0e2c08d008e 0x3843408327078a)))) (q (q (q (w 0x1ddc0e480470d46 0x7160e2857f0b6a 0x20f409887f300bd 0x11c351865d038a) (w 0x70441e405f811a 0x11c351865d0112 0x17c37a89d9011a 0x17e1808348808f)) (q (w 0x22607980b90cb9 0x22435187a30a71 0x14c0c940898152 0x8dc1d881ad0082) (w 0x14cc2b2882f0216 0x14e199883a8083 0x1f3a046c3b71111 0x175c25640b9864a))) (q (q (w 0x1443f3410b871a 0x3b43bb40518656 0xdc43408725118e 0x282c2b687a104aa) (w 0x161a0c9c7a3142a 0x1ddc4f58759036a 0xac26382091386 0x139427f822d01da)) (q (w 0x1c3c271800102de 0x42412b81a70356 0x11c3c487870daa 0x13b43d18a15048a) (w 0x2260448193045e 0x16042f98a670f25 0x1c3c0a6851709c6 0x1eec3c387430daa))))) (q (q (q (q (w 0x1a041e582510a1e 0x64c2768a150112 0x1e8c4ee82ff077a 0x564112408983ae) (w 0x5bc02b822d02aa 0x20aac007017e 0x19740aa815989c6 0x27741de80890e1e)) (q (w 0x64c3d180470f12 0x5344fa89dc8113 0x20c9c1e9067a 0x1c3c0b8c16f02e2) (w 0x22402381df03b6 0x2260b881da808f 0x6b6257842f03b5 0x170a05cc0b9145d))) (q (q (w 0x14720e0c2890912 0x262c30581b30932 0x25c17e85910faa 0x13243fc41c58802) (w 0x75e26d80468393 0x76e1df83c11049 0x77608d80a902d5 0x7ce13f827b12b1)) (q (w 0x13ea0fdc4b109cd 0x6cc29e41ff844e 0xd7426483aa8403 0x87e26f8046840f) (w 0x11a110c4d3008d 0x1314023422589a2 0x86e10d8046844f 0x11a114c4b10815)))) (q (q (q (w 0xdb4023423b899e 0x946258827c847b 0x23e212ac4b110f9 0x12c4171426b8962) (w 0x9de258836a84e7 0x11a13ec4b109e1 0x12c41b9428187aa 0xa3e25884468513)) (q (w 0xe7214cc4b10769 0x12c41ef429b8962 0xa9e2588530853b 0x872155c4b107ad) (w 0x12c4408421d8962 0xb46258848c8597 0x162a0a9c4b102a5 0x141402342e38962))) (q (q (w 0xbbe302804685cb 0x5f2152c2a5008d 0x12c44a5417d8962 0x11e0ff80468613) (w 0xfea0ffc4e50051 0x260203ec57900fa 0x57428084ff0912 0x16442008546861f)) (q (w 0xc9627187028623 0x1eb219cc43d1315 0x25044ee433d8676 0x1c8c3208716868b) (w 0xe841448866869b 0x20241f382da8513 0x1ea16dc57f0b6a 0x1143e3407b80d2)))))) (q (q (q (q (q (w 0x277415e81db0a12 0xb5c05580ad1426 0x210a16bc57f0b6a 0xa434543618696) (w 0x4842f143638dba 0xd9e2ea84448243 0xdae1ac837b0755 0x168215fc2bf0fb1)) (q (w 0x13241b3436d86ba 0xd9e37d870513ea 0xdbe07380eb1035 0x1bfa1b9c97b02bd) (w 0xe16456837b8abe 0xa204dc1e30135 0x11e21c4c01b09c6 0x9921c6c4030a4a))) (q (q (w 0x13f40ad815d0222 0x44640c84190836 0x19e40968a1b1031 0x106420d84fd04be) (w 0x11ac18841118222 0x23cc438876e84cb 0x6ec16988eb0ea2 0x165436d8291082a)) (q (w 0x55c0ae81110b22 0x256a0ddc78502b6 0x100444382d30666 0x1b6c3c281bb0f02) (w 0x287c2f3882313c6 0x56c0ab815d0222 0x13943834111865a 0x44427186e08377)))) (q (q (q (w 0x56c0ae832d020e 0x87c383410782ae 0x41e50981bb020e 0x101404f80b301a9) (w 0x195431780df130e 0x8c096812f0cf2 0x56c0ab815d051a 0x8e0dd8107023a)) (q (w 0xa5204fc0850001 0x8c3e041078046 0x4be01188328223 0x2412004c0230011) (w 0x8c1ee41578046 0x576011881e82b7 0x270a0ddc0230a41 0x8c48d428d8046))) (q (q (w 0xa56011838e8523 0x57a142c0230509 0x8c2a7415f8046 0xe5e011899e871f) (w 0x1202156c0230559 0x8c2d443998046 0xe9e0118994873b 0x55207fc02301fd)) (q (w 0x8c05c41558046 0x8e01183728173 0x9c413a82130729 0xc3423042138e56) (w 0x1bea138c2eb11e6 0x512109c21309ca 0x5bc06081f301f2 0x163c48686bc8183))))) (q (q (q (q (w 0xedc28041459082 0xc361a5885484eb 0x231c4ee8a3d0f3d 0xdce50585bd07fe) (w 0xed60d981e50a39 0x277450983c50641 0x282c2b687f68773 0x1c241998166878f)) (q (w 0x14221e8c6ff03ca 0x1c6109807100d6 0x13aa1e8c3d10e19 0xa8c47b43d58882) (w 0x67e0cf888a8547 0x4f40a18a570d91 0xa8e15183988287 0xe66004828d12a5))) (q (q (w 0xf5e27180070001 0x1c321eec4010f2d 0x23f44dc43d787ae 0x16c1a043df85b2) (w 0x84c00143e180d2 0xf9e10985128007 0xf4a1fbc2130a29 0x84c2be43d38426)) (q (w 0x1016109858087f3 0x160a205c2131049 0x84c2a0440d8426 0x10661098508882b) (w 0x64220dc2130a19 0x84c46441918426 0x109e10989f4884b 0xf3a217c2131451)))) (q (q (q (w 0x84c30943cf8426 0x110e109847c8883 0x23820c3c213030d 0x84c19e44478426) (w 0x113610987d2867b 0x29320c9c2130325 0x84c0ed444f8426 0x84e10982d683b7)) (q (w 0xbb400283910a15 0x35e07d84e301ae 0x34c204825902ed 0x35c17680050bb2) (w 0xcac21b889e82ef 0xbb400281770a16 0xbb442989b682ef 0x20ec352404d809a))) (q (q (w 0xda40ae88430cc2 0xc9c285832d0376 0x1404a88d70f62 0x3ac06b82ed0022) (w 0x2560bb801b01ea 0xb7a16bc8670925 0x25bc04b859308da 0x1c344ed86f907ee)) (q (w 0x2ac355884b0e16 0x1c4216fca1f0bce 0x147c07581ef025e 0x13406b80fb1442) (w 0xb7c38081770036 0xc4c16b8539003a 0x5dc00d803f0752 0x35c07d804d012a))))))))) (q (q (q (q (q (q (q (q (w 0x3d406b868b115a 0x170204ac1d7009b 0x9444ed86f9112a 0x34008815d0222) (w 0x17643d881770036 0x25406b82ed009a 0x93c2e0400d81f6 0x276c33486f90e22)) (q (w 0x3ac0bb800d0036 0x962006c0d701f6 0x134195800d0862 0x280c10a400d85da) (w 0x1bcc006814b001a 0x25620c840a809b 0x2a5a06bc1270d49 0x94c28840eb8e82))) (q (q (w 0x21a411a40f5942a 0x59429d8548825f 0x10642cd83e082cb 0xefc1e081db082a) (w 0x1fcc3f884d882ef 0x49c34641ef81be 0x93e27186fc842b 0x7141884251828e)) (q (w 0x51c3258728838b 0x94400086fc84b3 0x9242e04147828e 0x204c1ec810284a3) (w 0x6760ce82f08207 0x17f216bc245120d 0x224c00d42df878a 0xf0c47b872685db)))) (q (q (q (w 0x56c18742f1877a 0x7f4224430f84c2 0x1b7c416801a86d3 0x10640ed43c183be) (w 0x102620d852a87c3 0x5e634181790cfd 0x6a20ac6e90035 0x1394456441b8e82)) (q (w 0x7560ea801a8863 0x6a21bc5170819 0x37c05e445583f2 0x17d205ec1330236) (w 0x19f44c380df01ba 0xb1432c82a9025a 0x2ce05988b6825b 0x7e00f80210b6d))) (q (q (w 0x6a010c1950035 0x10141e041018202 0xaa61238a04832b 0x1f121e0c42109d5) (w 0x1062109c3e90426 0x150c0ed43e9831e 0x16b41f582bd06da 0xdb62bf89dd1426)) (q (w 0x1a7434984cd0d2d 0x274c09444218d2a 0x1ec30b41298a72 0x16ac2ca82c10662) (w 0x16444ee8a13015a 0x1ee14f816b0a1e 0x1f1a160c9590035 0x15fc2da82f90dde))))) (q (q (q (q (w 0x9ec0a3846688cb 0x1abc03d4473802a 0x1ea23ac7170e3a 0x50c32087910f06) (w 0x1c9a23bc50f0b9e 0x84a23cc71b118e 0x1a9223ec0d10db2 0x1a32240c97102da)) (q (w 0x1dc223ac05d08ea 0x1334437448586da 0x1d4c32087908913 0x173c0a1807a891b) (w 0x1b3410941438a1e 0x84c3ba44938ee6 0x31c19c44978da2 0xafc20284970b8a))) (q (q (w 0x173c249840106d6 0x277450982ff0a1e 0x126619d8a12818f 0x1c0a258c6b701e9) (w 0xdb21fac70b07ea 0x1c0450f818d02fa 0x1c2438284408967 0x894130896a8983)) (q (w 0x7dc011894284c3 0x19a417487028047 0x1316373830a85d3 0x1372266c4e305d1) (w 0x612267c2631112 0x20ac26783bd0a52 0x612267c47f0546 0x20bc18984cf102a)))) (q (q (q (w 0x61626684e3143e 0x61426283c30e21 0x1c0c2718a1f105e 0xfb41c6418589c6) (w 0x133c06b81d9040e 0x20341d982c505aa 0x49415c821506ba 0x125420e81850862)) (q (w 0x20bc2b284cd0626 0x1af408a8a1f1042 0xb64051841881af 0x1a4382870b0816) (w 0x13141df83ef030b 0x1bc0c088090dd6 0x35c0eb406f8afe 0xc404c80ce81af))) (q (q (w 0x17204cc0db01aa 0x138425940cf8426 0x138c06b80d5883a 0xf9c523841e81af) (w 0x16c2bb80db8832 0xd2c1ff86210b8e 0x2ac0568999065a 0xd7408c87050d56)) (q (w 0x7660fb84488233 0x13aa06bc0d703ad 0x77c21d83710f7a 0x81e26484ad0952) (w 0x1eec1b888a309d5 0x13cc30486070aee 0x1324125820708d2 0x49c06b8324840f)))))) (q (q (q (q (q (w 0x138c37f86410e1a 0x85619f855481af 0x138c06b831301a9 0x75c09384e30e06) (w 0x103c208849e81ab 0xae60c58a0481af 0x2ac2068a01030d 0x14e417c83bf0676)) (q (w 0x1aac38589dd1426 0xf341fe42c58e0a 0x145c22642d5865e 0xf9e27186e4871b) (w 0x1be2205c2c90e21 0x10ac49d441f89c6 0x7e441589430dc2 0x23dc37f80730036))) (q (q (w 0x40c23f82870222 0xfbc1b3443b822a 0x20843dd88090ace 0x127e2b785710aea) (w 0xdc42c481b30225 0x1c4412584c9093e 0x1cc20e87050d56 0xf9c03c841f0876)) (q (w 0x1bfc06a849509c6 0x138c2af407989c6 0x132c18e407980f2 0x106420685390122) (w 0x91c0c685110a2e 0xcdc19d806d00ce 0x44e5098611143e 0x75c03c84e30dfd)))) (q (q (q (w 0x286c3ef804c80f3 0x49c06a807905d6 0x1e63018710809b 0x1e20c6c1271435) (w 0x1bfa03cc5fb0ba2 0x17450983950632 0xaac17a835509c2 0x16b40c680d500f2)) (q (w 0x1e602684e30afe 0x93438286ab0b11 0x26218cc7110992 0x77c2248351026e) (w 0x91450a86450dc2 0xdf41c0830f09fe 0xbd4139828b0706 0x26608182ab04c6))) (q (q (w 0x1cc50983350631 0x1be42058a0b0c02 0x138404c86ff0e16 0x45424a84e300f2) (w 0x1e60c6804d01aa 0x26620784110bd5 0x1e603c84e306f5 0x6361e481b30849)) (q (w 0x22b203cc12700f1 0xaec222431989c6 0x1b8426385d3061e 0xa3c27f853b0cd2) (w 0x125412282470492 0x1b8a18ec6ab148a 0x12b4257848b034a 0x76418e8a1503be))))) (q (q (q (q (w 0x282c2fb800d083a 0xed422d41d98142 0xc743798a1505a6 0x1884427852f1036) (w 0x76400d89db00c2 0xbfc006841d09da 0x17dc2de83fb077a 0x284c19680a11416)) (q (w 0xd9a0ecc70b0d56 0x1c44264833593fe 0x107450983fb03b2 0x282c2fb85bd092a) (w 0x287c2f384e30df2 0x13603c804d01aa 0xf4c14b83590729 0xcb419d8a450652))) (q (q (w 0x16f450983fb0606 0x15fc2d68a0b0bee 0xcf41b8860f03b3 0x15b41d482ad06ea) (w 0x28450585f7148a 0x8543108a13065a 0x1be450586ab0e1a 0x134270805d09c6)) (q (w 0x136093807901aa 0x5741698a410f4d 0x75a03cc3550316 0x744368404d809a) (w 0x89437040a1827a 0x35628084ff0916 0x13fc334823b072d 0x6a09ec2450492)))) (q (q (q (w 0x724388423b874e 0x1c6c5368716855b 0x1cc4138828866f 0x1dcc16f867c86a3) (w 0xd6604f801a85bf 0x16d419b82df06a2 0xb7e174804d0afe 0xf82094c1150251)) (q (w 0xd7403382bd0072 0x17bc2bf85ad07d6 0xe650989dd0a1e 0x1b043b8807b0e99) (w 0x8b215ec01b0072 0xaf40b784870186 0x98c0008005034a 0x17bc0be89dd077a))) (q (q (w 0x2ac05680a90a1e 0x954151805d0252 0x1bfa094c4e5009a 0xb7c094870300de) (w 0x15fc50f85b50bce 0x1be02682550546 0x1c5c37c817101d5 0x28543f1882681d7)) (q (w 0x11fc1d381df03f2 0x4a60268255054e 0x7dc0738955028d 0x4a41ec88f70522) (w 0x11fc0ce84831116 0x39e0268255054e 0xf6428082450b81 0x3ac07382510cd2))))))) (q (q (q (q (q (q (w 0x11fc153888b0306 0x39e037804d04aa 0x1be438f84e508e9 0xd443aa40eb822a) (w 0x13404f412980e6 0x39c07581290036 0x21dc188419d809a 0x1d543a9818b0802)) (q (w 0xd5428785ef00e6 0x91450e42bd85ea 0xc3c27f838f05bf 0x1394139828b0702) (w 0x98e1ec82f504c6 0xf6413182bd0035 0x3ac08a8103033a 0x13403782ab01ce))) (q (q (w 0x6a40318588833b 0x19a4094860f04a2 0x4a635587050dfe 0x131c27f8245030d) (w 0xd5425f84b90416 0x212c09483d905ea 0x67438286ab0e16 0x39c28785ef01d6)) (q (w 0x1254026806f0556 0xd7417881ec80df 0x139420b805d02be 0xb4c15384830002) (w 0x95440082eb0e36 0x1bc02686f901cf 0x9141de807c8253 0x1aec0af853f11ee)))) (q (q (q (w 0xa9c2418001082e 0x1f612a847f0fb6 0x6761e28249087d 0x120c47b80230dc1) (w 0x20c40ad402384aa 0x8e23f87db0046 0x19a4011811900b9 0x60c1538703033a)) (q (w 0x200417582d31116 0x134094807d04aa 0x217c2e1402380de 0x188c1a586bb064e) (w 0x4042801b00c2 0x287c2f386f90e42 0x8c037804d07b6 0x115c051844280fb))) (q (q (w 0x46629c801d012e 0xbdc094c80b064d 0x400286bb050a 0x8c037804d02b7) (w 0x4a61698128833b 0x287c17c85e70232 0x674381870b1096 0x1bc24a84ed009a)) (q (w 0x32a08cc07d0046 0xc3c09b80a7006a 0xe5432c83550776 0x4442e182970916) (w 0x1aec194829500ba 0x184319834b061a 0x400380850036 0x16b408a81030e16))))) (q (q (q (q (w 0x82c20440358afe 0xdba065c60d014f 0xf6444486e1082e 0x6c2dc80cb0cd2) (w 0x115c0c5818f08d2 0x74272884b012e 0x288428f83910a72 0xfa422d40cb8bda)) (q (w 0x61c123851d0a22 0x291429c80ad0156 0x17450983fb05fe 0x125427685ed0196) (w 0xd450585f70b7a 0x13450f85e70252 0x1bc011807d0232 0x1abc38e80ce8047))) (q (q (w 0xd427286f8806b 0x1ae4109406f8e36 0x284c19084970c82 0x143c2f7805d02fa) (w 0x1f4272838480fb 0x2ac232407d8046 0x1f1c30783d28197 0x132c16987ab067a)) (q (w 0x1f0c193833b087a 0xcb417f8497090a 0x1740be8a1307f6 0x282c2fb85bd09ca) (w 0x17bc2e7857f0b6a 0x80a067c3130a1e 0xefc25b84b507aa 0x10c4c283b30b3e)))) (q (q (q (w 0x16d450585f7008a 0x10e28785cf0afe 0x28c291857b05c1 0xd2203bc44700ee) (w 0x1dc1e38963048e 0x85400e80cb0086 0x1c3421e853905f2 0x1c2438286ab0e06)) (q (w 0x33c0268a0b0bca 0x13b403e8313009a 0x10e03784530046 0x1272037c0230699) (w 0x11a450585e5109a 0x10f403782eb08c2 0x10c12a87230e3e 0x172037c04d0046))) (q (q (w 0x1394386407788ee 0x32e026875700ee 0xfec1de81550c99 0x1de00084e500ee) (w 0xccc3a786b90225 0x190437f40cf9426 0x33c00d80770227 0x282c2de80230196)) (q (w 0x152a037c04d00de 0x10c03780779016 0xd601a871a8087 0x25bc3ba846f018d) (w 0x2ac20080350072 0x5f424285390926 0x214272801b00ba 0x143c2f7800f0032)))))) (q (q (q (q (q (w 0x8c0218a1f0bce 0xd603e8313009a 0xfc16980a3088d 0xc4c0e387e70656) (w 0x19c16280a68073 0xa5c01c801b0472 0x212c29c88d5003e 0x1c2c38486ab0e06)) (q (w 0x288428f850f0b9e 0xd437c870d042a 0x1340218a0b00fa 0x50c02e401f8046) (w 0x1d5c3c1879109ca 0x42426583d2806b 0xcec2468a450f86 0xfec50980fd05fe))) (q (q (w 0x13b408a800f006a 0x13450585f70b7a 0xd600f83a90046 0x23540f5802502c9) (w 0x212c19c83330fae 0x1eac38586ff0e0a 0x1c2428785cf087a 0x10c01a83d10e1a)) (q (w 0x25a012c04d0046 0x184403381cf04ba 0x1c7c1ed89630672 0x179435787210e46) (w 0x13428785cf1416 0xbf41f6851c806b 0x29d4200809708b2 0x13b436887910f2e)))) (q (q (q (w 0x287c2f38a210a3e 0x1dec36482b8807f 0x82c2cf406f8f1e 0x14442f08419035e) (w 0x258c3d584110a2e 0xc0c033806f087a 0xfc30881e5048e 0x64042801b006a)) (q (w 0x282c2f2856d001e 0x28842a9850f0b9e 0xd618983a9009a 0x212c46a82970985) (w 0x143c2e7803f8e12 0x9401a870d009a 0x7e00f80230086 0x8e00d81f90111))) (q (q (w 0x172012c04d01d5 0x8b4272816114ae 0x1d042d98638806b 0x13ca021c6bd02e2) (w 0x92c16484f5031a 0xfbc02184c905aa 0x18042de849508a6 0xf3410040439416)) (q (w 0xb2427a806f89e6 0x1ae43ad85610496 0x180424a84530086 0x1aac10040439416) (w 0x132416a824b09e6 0x10c37f840b0e22 0x18042de8495004a 0x96229801f1416))))) (q (q (q (q (w 0x1c9c46380770e35 0x17427287108087 0x16f43bc878b08fa 0x1b0429e407d9416) (w 0x13cc1f183cd0366 0x132412582c913ba 0x1dc505860100fa 0x125400f84530086)) (q (w 0x13242e24025804a 0x10e39187270e3e 0x9f40068879029d 0x19043ad807d05f6) (w 0x1f612a87490f3e 0x45c3b885c50ee9 0x29e02684c90496 0x1804279849b1425))) (q (q (w 0x9c40658a0b0592 0x29c264824b04aa 0x94026804300fa 0x64c1a04025803e) (w 0x3d4173830b08e2 0x155c2c28427089a 0x8342ac855b0aba 0x17bc1ea84bb0126)) (q (w 0x143c24a88090bee 0x13242bf83ab1416 0x1c9c38f83db0086 0x10e38e86af0e42) (w 0xb4c03986b30eb5 0x29fc03080970c72 0x1e6c200809f0036 0x7c01287110f2a)))) (q (q (q (w 0x1804037407d809a 0x92c50582c913ba 0x20a400d406f8d9a 0xb240ef806f0112) (w 0x10da044c24b092a 0x1c2438286ab07aa 0x18041e683c9049a 0x282c4ee806f0bee)) (q (w 0x1f426480890992 0x7c0128043092a 0x2fc017406f809a 0x1c44000865f0062) (w 0x235431c8161052e 0x1e7c20082150672 0x173c50587950f36 0x6f43cb407d8a1e))) (q (q (w 0x1e441ea8a628113 0xf240d980890392 0x13244ee84f3079a 0x180403e824b0592) (w 0x10c0378a0b0bee 0x7e012801f009a 0x86425181b500bd 0x195c012c43d04ce)) (q (w 0x10e32d86530c7e 0xfe202fc4050bbd 0x94308406f877e 0x7c10f86f880fb) (w 0x27e00f821e8113 0xffc35d832d0b85 0xb1c2e140a78002 0xbe41f7845e818f)))))))) (q (q (q (q (q (q (q (w 0x1aac37f829f00d2 0x17438187090e0a 0x16b450585bd10ce 0x87c29c857f003a) (w 0x36a065c04d003e 0x31c3fe40cf80b6 0xaec0bb40c788fe 0xbdc1fd83ff0e66)) (q (w 0xc9c19480c70382 0x1aac06786210696 0x17438180ab0e0a 0x16f400e80cb10ce) (w 0x87c50585390ada 0x32e00f804d092a 0x7c06dc4c10e19 0x13404f80890196))) (q (q (w 0x32c04f87108197 0x216042801a8197 0x1a41f783770129 0x2561fd86ff0e26) (w 0x91409e844b01a9 0x2542a5870b030e 0xfec19683bd05fe 0x1aac06786211426)) (q (w 0x219c02e80ab0e0a 0x15fc00e85ad0b7a 0x15b437c81150206 0x32c04f85391416) (w 0x7c06d804d003e 0x27c388804d013e 0x25642683fe809b 0x4226801907ed)))) (q (q (q (w 0x106436f80f4813f 0x13ca033c067085e 0x83a065c4130822 0x283c2e08539011e) (w 0xb2450586010196 0x7c02680890496 0x13610f88ac803f 0x57a00fc127003d)) (q (w 0x2e2044c1971216 0x6e444589a1036e 0x11fc1c388848173 0xcac37884a68197) (w 0x26ac1a9854a819f 0x36e1a581ac81ab 0x9fc005801108e5 0x17941b981e681d7))) (q (q (w 0x34439340f59416 0xcfc2a240d18e36 0x284a07ec6230e46 0x2a1c509410387e2) (w 0x4562bf880907f6 0x244c43c80f104b1 0x19aa08bc313001a 0xca208cc7270c3a)) (q (w 0x66c00d4129818e 0x50e0b7801a827b 0x6a0aac1730035 0x71c0d1416583ee) (w 0x5ce0cc801a82df 0x6a0bbc1f50035 0x1fd400d418783a6 0x63e44e801a831b))))) (q (q (q (q (w 0x6a0c9c42d0035 0x257c00d41979272 0x66e435801a8333 0x6a0cec9770035) (w 0x26d400d41a388f6 0x6ce4ae801a835b 0x6a0dac5690035 0x71c15341b792f6)) (q (w 0x6f60e381c28373 0x2e20e1c2cf0035 0x57c00d40b9838e 0x5260a4801a82bf) (w 0x6a0e4c1c70cdd 0x13c00d40298052 0x74e10b801a809f 0x6a0f3c3050035))) (q (q (w 0x255c00d41eb882e 0x336066801a83db 0x6a0fac1c70f99 0x71c02441f183e2) (w 0x71e333801a8093 0x6a069c0d30035 0x5c400d41f383e6 0x7de283801a82e3)) (q (w 0x6a0fcc7fb0035 0x7fc00d420189b2 0x306060801a83ff 0x6a0f7c1ef0035) (w 0x22400d40db81b6 0xe601c801a8113 0x49200dc0cf0035 0x9c49240cf8862)))) (q (q (q (w 0x33c32040278116 0x7be09881ee824b 0x57414b85a709ed 0x2544d588830b7a) (w 0xd2c094415d85d6 0x83e0b085da8407 0x248c23084a50369 0x45e17581170a96)) (q (w 0x71a06dc45501b5 0x19043aa4135826a 0xf743c841b58f2e 0x1b0400986b8838f) (w 0x4fc0504217827e 0xd2c01383288143 0xf3c4ee402793d2 0x77c0128a148433))) (q (q (w 0x3c505809d0bca 0x1a8434e86850d32 0x6b211cc01f0d16 0x37427f82010612) (w 0x43608d810d021e 0x152c28580810139 0x33408d82eb01aa 0x356369800e8103)) (q (w 0x22d4272810d0102 0xa4066825503a6 0x20622984ed0472 0x43635084810d19) (w 0x1c4438183c302d9 0x15a087c6f90e1a 0x8040a1809d02ea 0x35408d813301ba)))))) (q (q (q (q (q (w 0x4340e1810f019a 0x95400f808104e2 0x7c1ac868a80af 0x173c01f870c8103) (w 0x3a01fc0570a1e 0x15c01f8085810a 0x7c10f868a807f 0x87c0144057807e)) (q (w 0x1a2a01fc03f00ae 0x33600f805789c6 0xfe01f8389007e 0xfc456804b001d) (w 0xd8a01fc03f0632 0x10433040d5803e 0x1a5c12283bd0b7e 0x14fc47b80a7061e))) (q (q (w 0x114c189847f02ba 0x2740cc86bb0d22 0x5c4000841b0c36 0x10436286a48083) (w 0x2742ed81df0306 0x1394000817100ba 0x7c34680d5007e 0xb5c29f40418102)) (q (w 0x39c1a3818303be 0x11fc094888b0476 0xfc325825501aa 0xfa040c0d506b2) (w 0x406a40dd822e 0xc7c1ae899881cf 0xf4362819d0ef2 0x176c0ef81ef0306)))) (q (q (q (w 0x1aec20d81eb0da6 0x11e40738143013a 0x20406e803f00ba 0x139406a804104aa) (w 0x87c06a835901aa 0xf606a84e301aa 0x22b401fc04b0001 0x22b4271803d0083)) (q (w 0x1794012403d807a 0x2061e3804b9416 0x22b438687090636 0xf437c86ab0e0a) (w 0x12c30840dd88a6 0x1a6434e831b0097 0x7c350868d0d0a 0x43633286d281cf))) (q (q (w 0x10a03ec31b00f9 0x4c407a81f509da 0x324082811b0266 0x17940078007000a) (w 0x39c12a81bd1416 0x1e06e803d08a6 0x6f400680f10295 0x1c10f4043807a)) (q (w 0x1e06e803f01ba 0x1d402281a10981 0x91c0a68527042a 0x7943058a0b02c6) (w 0x1c2438583c70636 0x1c14456870d13b6 0x7c18986f90d56 0x20a022c007007a))))) (q (q (q (q (w 0x103401780d906ea 0xc405f8857026e 0x11b400787d10932 0x4ec330851702c2) (w 0x91c31e860b0bca 0x282c21e81671432 0x1a740f286110316 0x1a3434286990d3e)) (q (w 0x1c01e801f0d42 0x1f43c7402f808a 0x17943bf87210f2e 0x28842a980a11416) (w 0x1f6007804480eb 0x20e323898701f9 0x1b3a06ec9f103a1 0xc441b582bf00be))) (q (q (w 0x82406e8791038e 0x8dc3d3824b048e 0x291417f80830316 0x139402e83fb1426) (w 0x15fc404800700ea 0x147c2a98a0b0bee 0xf428785cf1442 0xbc03e80450192)) (q (w 0x11401f8045043e 0xcb40948970800f 0x202450983fb012a 0xbe00f80070afe) (w 0xc9c16987e108b5 0x1aec022ca13065a 0x1c0008a1f0bce 0xbc34f818b0d16)))) (q (q (q (w 0xbe00f868d007a 0x231c19681290e21 0x10c38180071426 0x9244144043805e) (w 0xf437c86430cd2 0x10e01780430e16 0x4cc20581df004d 0x1c42013c203017a)) (q (w 0x28e448e82450a7e 0x45202fc6fd0c42 0x15b402f8203004e 0x1c2a013c6bb1416) (w 0x1aec01389db008a 0x1be450f80430bce 0x9e0178007007a 0x199402440438002))) (q (q (w 0xd1419683bd01a2 0x1c50983fb012a 0x15fc404802f0086 0x197a022c027007a) (w 0x1b4c09781310496 0xca42a580c7005a 0x10c06480450236 0x288428f8007005e)) (q (w 0xe7a022c80b004e 0x202410f80a707b6 0xc9c16987210afe 0x287c2f38a13065a) (w 0x1260038045004e 0xea407180790ffd 0x2c189815b043e 0xc9c50f85e70d76))))))) (q (q (w 0x147c016812f0492 0xca414b83951442 0x139402e80491016 0xbc02180070192) (w 0x114013857f0b5a 0xc9c35d80b5007a 0x10c00380451016 0xc040d740078082)) (q (w 0x12ec274813b0fae 0x8c42e685e10806 0x154c2f78a050a2e 0x143c123856d0bca) (w 0x7943088a0b1442 0x4f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15436537990),(1,1805962143481282566),(3,15436734650),(4,98967590600839),(6,14698537099),(7,131956831871110),(9,109412029908202684592807978),(11,107212048482320),(13,8486434630092149047342),(15,1523743),(16,102815948431406),(17,132503433257006),(18,911161349783889534680591474722),(19,2332756910909118400667172462673952),(20,12215115822),(21,963884132261617799),(26,886421289931254411266049720399),(28,318540521099832580475467699472045355171846),(29,102814941495329),(31,126457730228257),(35,9335115480016474161266),(37,307043285808352090815948144672),(38,933921),(39,1080966727187955758),(40,1053962173465280683),(41,563012081130143773),(42,190229135728731),(43,15503441950),(46,14362820694),(51,309515234700982517364443725830),(55,14647165205621519253576),(56,1751943688910815250),(59,129207314800672),(61,284757342565233211270530072607),(63,66498631664601462463430801),(64,39880531579138626599483461024092536864),(66,8855491124149710413870),(68,1058446529826791470),(70,1139540462795317429),(74,1585396276149215264),(75,58830449360938),(76,202317723639887),(77,32438747373585),(78,100617126207534),(79,58490697221868975291981774101237874698),(80,166042362306595),(81,409868250168680467),(82,6678442016945168629896),(88,981897978934591520),(89,87421443268753),(91,7932973744041330139274),(92,9335137998015013797935),(93,508963937866604576),(94,118208171581585),(96,71032730817071915744944174),(97,1139531664017686696),(98,100615985487900),(101,626470506330021849076357005456),(102,15503671454),(103,704545),(105,1035930730847363118),(106,12483739694),(107,202317723639856),(109,1085481321864765486),(117,1925315),(127,6899906536868456743062),(128,8892172917275247042606),(129,1080977170870042654),(131,116561924391106),(133,9335137998562622144688),(134,8043618186284040855687),(136,1139532216458084546),(137,113261912399904),(140,1135009371148206112),(143,12618554831199376433222),(144,5756041752418271371295),(145,8855473070161667678241),(146,7584006223),(149,96768365748270),(150,15704342561),(154,8892204429277157007406),(158,129205167022126),(160,131951999451169),(161,100616522227758),(162,7600932343567262761094),(163,94018043199622),(164,581900130816564151433211117614),(165,124804368777350),(167,76171182131329593450250374),(168,873797843311214726),(169,70730646661362233630933022),(170,127004801294382),(171,1085497266998477000),(172,1499270),(175,98967590600750),(178,132503030800430),(179,62129319837744),(180,132503030833198),(181,56630687948822),(183,1053936882281431087),(184,12282290222),(185,102815813951534),(186,131953543487632),(187,97318121644078),(188,1135039057962623004),(189,9298240006267967348906),(190,1666451723256750181),(191,1139543212648169641),(192,1630431714076123171),(194,318534537220809780375818313398136412037126),(195,97318256042030),(198,129203757473838),(199,11409891374),(200,17531121683048928624328710),(201,1085495618804785198),(202,571983610195820215185021739042),(203,1139543212312338478),(205,71032730812578761746235438),(207,9335137998015013806219),(209,129205166981166),(210,1053944578930204810),(216,11811536939),(217,96767157788718),(218,1080992567254663200),(219,15637749806),(220,76473450479738993033240623),(221,1085484072456282306),(223,675614719956541479),(224,1139543212312625357),(226,307043890308155357140560953378),(227,8855491124144945102947),(228,8633923006042299793455),(234,96768433111086),(235,1892466),(236,4198765831846425235518301571121180),(237,1747451637243011144),(238,720663358466613327),(243,9335137998013403193390),(245,132502493650990),(246,127005002620974),(248,6641625090540632915998),(249,129205704024110),(251,7158178967747667476526),(252,132503701921838),(253,126458199982195),(255,14429708334),(258,13960339595),(259,8892267460977691680800),(262,168229171781650),(263,11408883751),(265,34760307072610727811612703),(266,226506978885649),(267,109415830383344830013825059),(268,1837523628380651549),(269,7158178972145177116786),(270,6936818044912748806259),(271,1499250),(272,134704470073458),(274,139104664068210),(275,1099002567986659442),(276,15705333875),(277,1135033560404377661),(286,120410819158130),(295,1892547),(298,15436898419),(299,37480390031619712386088988),(304,9335137998011993661554),(306,4612203994514123972650),(308,10604478497),(309,1139540462862499955),(311,8634058125027982229642),(312,9298240006267967594703),(313,579422437386274564424498511987),(314,1139540462795317436),(315,1139543211641512051),(320,9335070435223637811314),(321,132506990739537),(323,1085497268072161425),(324,995414279334707350),(326,842273747646120104),(327,1139543209493766259),(328,98967590625448),(329,132505715417264),(330,76473450457213299792085186),(332,1139540460714754163),(333,76473413581726354863652979),(334,626470505739608931382236455027),(336,188022327468039),(337,9335137998015014060238),(338,1139527816330846322),(340,6125540270296214944489640691056674),(341,1139543211574403187),(342,9297978731511298220092),(352,1058470170803527726),(353,132506990485703),(356,68723436552224),(357,856725237389638850566653927454),(360,72544293987523164351414387),(365,34760307077116529482153990),(366,13208377720165357969483),(367,12685025312),(369,9334894774494520754291),(370,9334926302439617380466),(374,129205167063086),(375,1139531664151781490),(377,995415378242396298),(379,1053962173263995018),(389,6174670880),(392,517973337956999210),(396,1892385),(398,511826721573063613750351754788215342997563),(401,114363102445643),(402,15503933530),(410,7626636658930539983382028734931025),(412,13208386732862775025702),(423,100615985537177),(432,8892272009661791985695),(434,121510666248348),(436,1085494517749325969),(438,34760380900121621876555808),(444,113260301500449),(447,53199119357155449502834823),(450,16107815094),(452,15503450158),(454,106390084262509191161462816),(457,13577366650333239574575),(458,188022327492678),(459,76473450376141908490027165),(460,76471457997162163891142791),(461,3689610048812018393098),(462,1085484072321990850),(465,1859767),(469,63779392733266),(470,11812552750),(471,1558308699163549783),(472,190221686366282),(474,4575283464424082759714),(476,1080983771161034781),(480,930965972523904870228846567458),(487,1837523629790265373),(491,16107331696),(495,7383693401798483610300884095459404),(498,106394770212927811797835808),(501,1540294300586926150),(503,193519348686880),(504,1080977170870444062),(505,126454441230369),(506,70730204047590304023961631),(507,1841990940500246534),(509,23623073824),(510,193520221159456),(514,1824012830304206920),(515,15705358563),(518,1837523629186318408),(522,132502560841774),(524,1751918947952836614),(525,132502292406318),(528,69521278372140895469199390),(531,1824026575273435208),(536,1761313),(538,124807925784691),(544,4575306002766809038880),(549,1085481323140030609),(551,4612136429522247983138),(552,131957033337000),(554,132503030603822),(580,65891770349261106207924303),(582,1080990368231374880),(583,1135020366265188384),(584,76171219020333934464827560),(597,119858982264864),(600,14315236406130769149984),(606,13893214406),(608,8486321997215947431968),(619,131955220938833),(631,896344759624742151614636867626),(641,10470228001),(647,420),(651,224856839127074),(655,3547451),(660,63228093358167),(667,12987642854858214735904),(668,2147737622),(671,76473450479741192996667580),(677,129207314809039),(680,63779392602162),(681,3547439),(683,3186995),(688,1135020363647705166),(691,1711436585595797564),(697,12550455329),(699,3547457),(700,50581561802784),(703,428),(712,424),(715,3948067152569081397327),(726,3514711),(727,3383643),(728,986406529787338887),(729,5301862417),(730,3514715),(736,4027015210),(740,1080944184179867760),(743,3449191),(747,9335115465721481019580),(749,11409866798),(755,3416427),(756,3481963),(759,3449203),(765,138550948626493),(775,3959816221),(776,62126433886240),(778,193522435358749),(779,1540287703248683087),(782,8388870173),(783,851283146124795995),(787,481935743771099215),(800,7583948832),(818,824246153520488583),(835,120410483581133),(845,63228026216477),(852,113261912768559),(856,9298244509318241714383),(858,11812519982),(861,132505044328583),(863,1085485721589465289),(865,113262785183791),(879,1819509228327788578),(880,100067639132328),(882,113261912653855),(885,1585317101915709472),(891,76473450488742895968469198),(905,12618608887593540706386),(908,1035907085978181711),(922,819740901806661719),(930,9298240006267967471818),(966,102815008604250),(983,13893189713),(988,129206509478033),(993,206715971575911),(995,1558308699096408138),(996,1612416773058781282),(1002,3481959),(1006,121510666289355),(1010,1085497266461343889),(1012,1080983767806247005),(1014,1080949679992578107),(1017,87971601784967),(1024,1139543212648317130),(1025,1139540460647653546),(1026,108203104115611853010952271),(1027,963850593868234838),(1028,3514721),(1029,1712160),(1031,102816552312966),(1033,14765744323),(1034,104580717454789900361424983),(1037,100065357152390),(1044,58827899101231),(1050,113810661761056),(1053,68724845707293),(1057,100065222189087),(1058,8633787858466026315806),(1060,7261682063566961941832633420562511),(1061,1053968768856645731),(1063,127007553347719),(1068,138553096323104),(1069,13892149319),(1072,50581561802781),(1073,1134993975368638494),(1075,1761394),(1088,15772434571),(1091,13356005721448725102666),(1093,1139543212648317098),(1106,1558304301117038671),(1109,190223900958794),(1110,1490977),(1116,3689623566208104488970),(1120,1135020365459718225),(1125,113261912653871),(1126,103366643761299),(1128,113813010128967),(1130,1612350795918622790),(1133,132505044304017),(1134,100616052662425),(1143,100616052662407),(1174,113260302041135),(1182,138553096110173),(1183,927843787483856943),(1186,100065222451247),(1192,9335151511563211866284),(1202,8892141388778314014750),(1207,13355929156955920621615),(1215,10604380193),(1219,87421443252359),(1221,13208386729564038815782),(1230,100615917846558),(1246,6107168797),(1252,111230030877649032968880176),(1253,65893947393870761792094364),(1261,1053944579600277547),(1262,753696),(1263,8043483057952845250653),(1271,1441214007192444960),(1276,1842027227269840925),(1285,413),(1286,8634058125025498710151),(1289,655392),(1290,4026925088),(1293,1810464),(1295,416),(1296,432),(1304,1139543211641364653),(1308,11806735941475158581280),(1309,1080977170870698031),(1314,3080293),(1320,10470162465),(1332,1558304301049831453),(1337,10604445729),(1340,1135020366264770638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xbe00f8057000d 0x288430885530551 0x138c003403d83ca 0x34078881a8083) (w 0xcb41b6884f0e06 0xc4c2708a1300ba 0x1c0178705083a 0xbe020800703ae)) (q (w 0x10608e88dd0a05 0x1e0038319005d 0x10408480c50235 0x7c081402f823a) (w 0x1c1c24041800e 0x135c4c3864c8087 0x138c509800f008b 0x19040208043000e))) (q (q (w 0x15e27180848093 0x135c02fc9870cb5 0x5c40c685c91426 0x10c02b804907ae) (w 0x284a024c041000e 0x3c0208007008a 0x9a022c6410086 0x1ae43a7803d0316)) (q (w 0x107432080070e2e 0x652013c049008a 0x1fb433f8a150796 0x17c2e4800f01be) (w 0x284c1fd84d7065e 0x10c50585bd07de 0xf5c39187830da2 0x9c00387570082)))) (q (q (q (w 0x9c10f8042804f 0xf6003893e804f 0x752020c0071195 0x5c41bf8089034a) (w 0xc4052800503e2 0x48c08e88ad017e 0x9a44bf83f1001e 0x1c01388ad14e6)) (q (w 0xc640134043803e 0x23bc00740438086 0x9c4568043023a 0x9e01388ad09c6) (w 0x92c2b384270dbd 0x202c04540438592 0xc405f80a512ca 0x7c34580270002))) (q (q (w 0x11600f863d019a 0x7c02281370c79 0x1c2d98692808b 0x7c02280498c36) (w 0x1a2c0118048808b 0x862024c01f004e 0x20240f0851707de 0x1a64342857f142a)) (q (w 0x7c349868d0492 0x1240228661000e 0x145c1e74045803e 0x9c011897e8093) (w 0x15e022801f0d16 0x2bc296806b0005 0x5ac2d686170122 0x400c80cf0afe))))) (q (q (q (q (w 0x1c34986850d16 0x7c34e8057008a 0x50c0004003819a 0x4d422a86b50c8a) (w 0x57a00fc0270006 0x20040658165011a 0x1c0cb847f0546 0x1fcc0004045804e)) (q (w 0x38c24740578262 0x14da035c00700bf 0x1ac50580070b7a 0xc00f8255008a) (w 0x1d542d98632808b 0xd6104803480d7 0x140a181a50bb5 0xa401381970002))) (q (q (w 0x2302022c0450006 0x191c509832d040e 0x16f401383e500ae 0x139402e80071416) (w 0xc00f80450052 0x19a41da860e803f 0x4c17e870301c6 0x1c2c4ed896f08ba)) (q (w 0x10c38881b91096 0x16f430085e907de 0x1bfc3848a0b0b22 0x9c37c86ab0e0a) (w 0x2022c00704aa 0x27c32f4057930e 0x4fc0c4820b14f2 0x170411a8a4513ba)))) (q (q (q (w 0x433285fb0232 0x282c2fb857f1012 0x9c05c8a210a3e 0x17c02b800704aa) (w 0x1c12a80270172 0x17e001801f008a 0x191c41482490c75 0x15c00086650cb2)) (q (w 0x18cc04d867c80af 0x18a404d867080eb 0x92401a823280f3 0x19431886190802) (w 0x147c03a818b00f2 0x1c2c887d51442 0x406480e3007a 0x7c02f804500ae))) (q (q (w 0x43400040358006 0x122438c403d808a 0x15c1a7864c80af 0x17401e8a130162) (w 0x7c022803509ca 0xa00fc003000e 0x9b201ac01f0712 0x140426382450782)) (q (w 0x11fc143811109f6 0x17dc00f841d092a 0x20241f780430e22 0x282c300856d0afe) (w 0x1c1401a80070dfe 0xf601386f90d56 0xdd413684050dbd 0xef41b48273063a)))))) (q (q (q (q (q (w 0x284c1fd832d05fe 0xaac2fb801f083a 0x20241f780430e22 0x282c300856d0afe) (w 0x1c1401a80070dfe 0xf401386f90d56 0x7c271801f09c2 0x9c2718040804f)) (q (w 0x1f1a013c035003e 0x17450983eb062a 0x1bfc2bf85b50b5a 0x2f44a2403d800e) (w 0x1c0c4de8669007a 0xd400180070dfe 0x7e00f84e3004e 0x7c456802f0005))) (q (q (w 0x9e0718002803f 0xe540ed835f00e1 0x2f402e829f07f6 0x16f42d683ef128a) (w 0x1aac3818a0b0afe 0x9c00386ff0e0a 0x122001c0d50006 0xcc430789dd03c2)) (q (w 0x1bfc38286ab1426 0xc33480d5000e 0x7c10f87090df2 0x7c026801f03ae) (w 0x1bf400581588007 0x1e11780038006 0x9a438680950225 0xc50585bd01da)))) (q (q (q (w 0x95406081a2803f 0x7c10f8003003e 0x9e0768002803f 0xcac16883b704d5) (w 0x51c26a82b50b62 0x8fc07c89510536 0x7ec00181730042 0x9a2010c385003e)) (q (w 0x83c19c4035804e 0x1f5438687090e16 0x8600f80210b22 0x100404b885b11a9) (w 0x1c240c185910faa 0x25a01ec70b0e1a 0x1f5420084ef05ba 0x1d4a020c5910bd2))) (q (q (w 0x106020879500a6 0x71c41d8317012d 0x10602087570f3e 0x1c2c02080ed02f1) (w 0x20140a040418006 0x104067837907e6 0x1f540c1803d0e16 0xce4115403d8b22)) (q (w 0xab407685db02c2 0xf438585910faa 0x1c340018021003e 0xde440283f2803f) (w 0xf610880028043 0xa020c25b0005 0x86c0014043827a 0x12607d8002808b))))) (q (q (q (q (w 0xa026c0f90005 0x3cc001405381ee 0x176120800280af 0xa02fc0e90005) (w 0x3bc001406581c2 0x1d6072800280e3 0xa03cc2430005 0x1c106407d84be)) (q (w 0x2160b980028107 0xa044c23f0005 0x203c001408b8f1a 0x2561408002811b) (w 0xa04dc61f0005 0x1c0c8409f919a 0x29e0cd8002814b 0xa057c1a30005))) (q (q (w 0x272c00140b5851a 0x306003839a8173 0x95a062c0071171 0xec0014007800e) (w 0x31e10e80028077 0xa065c1490005 0x72400140cd9006 0x13e027800281a3)) (q (w 0xa06ac2ed0005 0xb0400140dd83ce 0x386171800281bf 0xa069c0d30005) (w 0x28c400140e381fe 0xae015800281cb 0xa073c1010005 0x15cc00140e983e6)))) (q (q (q (w 0x3be172800281db 0xa078c1f70005 0x67c00140f383f2 0xe1cc800281eb) (w 0x285207bc18f02bd 0x29605281a90356 0x130200dc2d30035 0x7c07cc70d09da)) (q (w 0x1c4430a8668803f 0x3f60bb812a81f7 0x282c2de802701f5 0x1874334401f803e) (w 0xd400f40fb8e22 0x3fe272802a803f 0x14e40814101801e 0x50c02e822d0152))) (q (q (w 0x40600f8101001e 0x176a082c0ff0001 0x7c080800f0286 0x1c4c380401f806a) (w 0x4360f582908203 0xd54263884b0971 0xa4c14483a109fe 0xac428785ef0366)) (q (w 0x10c044829d03f6 0x7c042804d028e 0xdc1d280d8821f 0x11543228139016e) (w 0x51c14e810f010a 0x2240138085009a 0x3cc086801f03f6 0x2140268147003e))))))) (q (q (q (q (q (q (w 0x41a01bc02701f6 0x2de0dd86bb0d0e 0x2411e8221044d 0x1bda004c1eb016e) (w 0xa440b2810b09f2 0x3f424840b7844a 0x89c05b83e508aa 0x219c380810106aa)) (q (w 0x282c2de80270112 0x51c004857f0b5a 0x101c01b8085009a 0x174021801f01e6) (w 0x2416f83ac8013 0x3cc50d80c2806f 0x59401b807901f6 0x2400f8027075a))) (q (q (w 0xde20a897e8013 0x3c2004c0350011 0x2402683ad013a 0x2fc29c863c80bb) (w 0x61c078822d0152 0x2d4026802704d2 0x7c02e816502d2 0x5a400080030012)) (q (w 0x7c004805d02ca 0x9a402e8455091e 0x2400f8105004e 0x1c2413287108013) (w 0x1c0c04d89dc803f 0x21604c874e80bb 0x235400e82970071 0x1c24381884b0a72)))) (q (q (q (w 0x16443ea86ab0d16 0x1c340218a0b042a 0x2442c80f90012 0xef403f401d915a) (w 0x272401683b10652 0x176c0a881750446 0x1e404f80c703be 0x17942da80d50196)) (q (w 0x34c505857f00ba 0x119c169846308d2 0x28340a8402d84aa 0x17404f80c70bb6) (w 0x74004802d01a6 0x11441a85da805b 0x24069805d00f2 0x76456801d005a))) (q (q (w 0x1c2438180130dfd 0xe644080a6805b 0x19c200ec01d0709 0x3da022c3b90c82) (w 0x176021847f019a 0x16f42d7801b1155 0x1c0c38883c307f6 0x2400e80f300ba)) (q (w 0x10c00e80370086 0x9543ee80468037 0x10c445847f01ba 0x2400e801b10b2) (w 0x6e00e8043006e 0xc2a01bc04101ed 0x55c19685d70136 0x117423482d30d7e))))) (q (q (q (q (w 0x11e2c885e908b2 0x30406281e91429 0x212c310805b008e 0x36c382870b0e06) (w 0x6c004868b03f6 0x1aec1cb4047803a 0x16e03e80ef054a 0x17633489bd0e05)) (q (w 0x74004804700b6 0x36c4bf800910b2 0x6c40164047803a 0x242c885e90e16) (w 0x1b92016c01b008e 0x11c00e802d08aa 0x177403789dc805b 0x21141f786eb07be))) (q (q (w 0x1a7434f86970d26 0x16f42f4802d0d32 0x12540048a0b0b22 0x13b400d8047003a) (w 0x1bac1508184803b 0x1c0435586ff07de 0x15fc2d68a0b0b7a 0x16b4080870306ae)) (q (w 0x1a2c43387010afe 0x6c0238009003a 0x6e456800910b2 0x41405380050001) (w 0x87c00d800904aa 0x41400d40058036 0x1d342728848803b 0xb602785910faa)))) (q (q (q (w 0x292023c2130e95 0xb6400980690146 0x17a410b84e5008e 0x179402780850b22) (w 0x123400780191416 0x20144ce4013805a 0x6d4009869d0d26 0x4e02785910faa)) (q (w 0x4c06780210259 0x4e2c887d5009e 0x863a685b30c59 0x189a016c6b9008d) (w 0x106420681db06b6 0x1a41f780a307ee 0xb416c81810dd6 0x16f40be806b0042))) (q (q (w 0x17bc2c885e91416 0x6427284210a1e 0x8c4bf80010046 0x1400d80090026) (w 0x1600d821f003a 0x2635887c90651 0x12009c0530009 0x24f44ee401b8052)) (q (w 0x140c3f980ec803b 0x19ca010c11d00ca 0x1d943ae874b14d2 0x1d3434d86708047) (w 0x1ad40b280e28053 0xa4199804f01ce 0x15fc2da80231426 0x3240a1821f015e)))))) (q (q (q (q (q (w 0x4140ff80650002 0xbc00d80050026 0xeba000c0050036 0x15c032808b13be) (w 0x4e403800580e2 0x6e385801f0e19 0x7e02680490289 0x1142011c86302a5)) (q (w 0xca421c82cd036e 0xca2014c155056e 0x55415b84390326 0x10c1598050805b) (w 0x11e1fa86fe805f 0x1c04382836d0e05 0x13e2708313083a 0x8a401480f1009a))) (q (q (w 0x1461c280010086 0x1c0202dc4e10001 0x9a2034c05b102a 0x401480f100ea) (w 0xb2a014c0430452 0x16d40678035024e 0x10c02880290afe 0xd6372868a8053)) (q (w 0x3c40aa802d0836 0x10c1148001009a 0x1cd419240518052 0x1d4028802f0e02) (w 0x10c114802d01e2 0x1a2a014c0010052 0xa402d8701008e 0x40eb804300a2)))) (q (q (q (w 0x1240a580de8053 0x31a016c2eb009a 0x17c0a8814f00fa 0x10d4195402f80ea) (w 0x10e06580b90bb6 0xbc02180e1006d 0xa400081ed005a 0x5ec21985da806f)) (q (w 0xb40178043006e 0xb6014800103da 0xa400081ed003d 0x10cc057401f805a) (w 0x4016801f0072 0x1240f6881a803f 0xb60148001009a 0x1a2017c001009e))) (q (q (w 0xbc2bf85b5005a 0x115401a401f803e 0xbc014801f075a 0x40f6803a803f) (w 0x40eb801f0052 0x54200fc00109c6 0x2014c04d0092 0x1c22000c01f0712)) (q (w 0xed450a401f8102 0x11a417e8299048a 0xb62768311012e 0xa5c03988db0dfd) (w 0x188401681cf0852 0x1c24425870b00c2 0x42c887d50d56 0xcb41918096805f))))) (q (q (q (q (w 0x23540b381cf052e 0xd62c887d50672 0x1c0a01bc2c30739 0xd2c2a5832700aa) (w 0x15fc37f86210b6a 0x1a2c388807300c2 0x1543a240398002 0x210c13887b90e06)) (q (w 0x16d434587110d52 0x95400080390afe 0xe2c01b81068073 0x13f41db830705e6) (w 0x3d440080890a02 0xde12a888b08fe 0x11fc400808904e9 0x12a01dc2a31116))) (q (q (w 0x1c1435584ed08a6 0xdc38680010e12 0x79401a40398072 0xa741578028806b) (w 0xca4193804105ee 0xd2c01782050382 0x1c2442580350e1a 0x1bfc03086210e16)) (q (w 0x1a2c01c800100e6 0xb4c46884288053 0x221c0e781cb0942 0x1794386801b08d6) (w 0x179c28785cf1416 0x1c2c384884b143e 0xd2c004401b8e22 0x188437f80290036)))) (q (q (q (w 0x1a2c384806100e6 0xe428785cf1096 0x13440d40098002 0xca414b811f040a) (w 0x1a2c421834b109e 0x1384380857f0b5a 0x6e00080090d52 0x84c0ec89f9079d)) (q (w 0x13b450983fb0676 0x18440f287050d56 0x16f400d870d0002 0x1aa427087011416) (w 0x6e00480010d16 0x12aa014c6a90001 0xbe388802900ee 0x113c1fd40358036))) (q (q (w 0x20241c986110676 0x1aac50585e50afe 0x1c2c388870d0e0a 0xd600d8001006a) (w 0x1324509833507f5 0x125450585bd0bee 0x107400d8711006a 0x1cc00040098012)) (q (w 0xd627180088037 0x1d4a01cc4e50011 0x79403980d7004a 0x1794510857713de) (w 0x1ec3c840259416 0x1063c187570ece 0x28842a980a1004a 0xe4229800109da)))))))) (q (q (q (q (q (q (w 0x15843e14025806a 0x282c2fb80730ea6 0x28842a980a10082 0xd401c8001004a) (w 0x6fc21140258206 0xce421e80bf0062 0x1d4c326892d0802 0x143c2e7800f00e6)) (q (w 0x400484e3036a 0x40c0008a3b004a 0x23c0488550801f 0x940368066804b) (w 0xec3ad40258a72 0xd412a800f0036 0x72c0e681c48063 0x13a40e7898a8073))) (q (q (w 0xf425d802d805a 0x91414780d10412 0x1d542008039142a 0x6c3a986b90eb6) (w 0xc428785cf0bde 0xd4000800f0012 0x1ae42b080248037 0x6c27680730e9e)) (q (w 0x95401d401b8002 0xe32012c00f006a 0xc634c868503c2 0xc450a82530719) (w 0x15fc40480250d4a 0x434986990d0a 0xb40a940258036 0xa3c0688209007a)))) (q (q (q (w 0x1a9401c8a15048a 0x1a7c0048685001e 0x9428785cf108a 0x6c01a869d0002) (w 0x20c2ab84b0801f 0x132401183ab0126 0x94422800f09da 0x1a1434c80350d3a)) (q (w 0x19a007c0010036 0x41200dc0ab015a 0x26004800f006a 0x22b4004400f824e) (w 0x9c210402389c6 0x3c01182690862 0xfc34540258012 0x3c0048023004a))) (q (q (w 0x3e29488068013 0x15fc4c385b50009 0x14c0328a510a06 0xcfc3104005819e) (w 0x2772011c645130e 0x23450980230fd2 0x8e004805300ca 0x2402980650089)) (q (w 0x1dd43f482da804b 0x943ab87830da2 0x56400c806500a6 0x56407f80090046) (w 0x1400440198046 0x2f400e40058032 0x662bf88090a6e 0x11fc21582831425))))) (q (q (q (q (w 0xa8a011c0050546 0xdc00c40258746 0x24002805309c2 0x2402980228033) (w 0x8e004806501f6 0x14a43bc861d0ce9 0x8c01b802d927a 0x19400280190e02)) (q (w 0x1c2a00cc00900a6 0x1bfc334870314d2 0x14c032857f0b6a 0x7200cc0090032) (w 0x14c0328005004a 0x6200ec0190012 0x15c009402389ca 0x21a009c05300e2))) (q (q (w 0xcb4058803303fa 0xc13b80591426 0xef449e80e502de 0x15fc2da801313ba) (w 0x400c801d0046 0x14c0328057000a 0x23400440038012 0xdc49e83fc8033)) (q (w 0x15fc17b832d1012 0xad425e832b0652 0x19402b801909c2 0x14001800900a6) (w 0x91451c401989ca 0x11fc42785d70696 0x7635d8001006e 0x213c15b834304dd)))) (q (q (q (w 0x15dc02b801d03f6 0xb400480531442 0x1c042bf85b50026 0x240298065000a) (w 0x3a002c0190006 0x14015808b13be 0x19403880030032 0x84004805700a6)) (q (w 0x1610f80038012 0x1912004c00303ad 0x1ebc05d400f800a 0xbac3868709087a) (w 0x4e00480010052 0xbac3458361064d 0x87c00080130052 0x1c1400f40138006))) (q (q (w 0x2400084530d56 0x4c386885909da 0x1a00cc003043e 0x5fc2bc86e1034e) (w 0xa9428081bb077a 0xc334826100fa 0x1c14355847f09da 0x14fc1b28500800f)) (q (w 0x4241e28861048a 0x1c0c004847f000e 0x78c3f28620800f 0x4014800703be) (w 0xbc00c801308fe 0x1e00288ad000a 0x206a009c01b0a71 0x13404a82950d76)))))) (q (q (q (q (w 0x284c220832d0e1a 0x1c143848029001a 0x1c203800309da 0x4c38840078012) (w 0x219c38086ab0e0a 0x1e0008003000e 0xa9414a844b0dc1 0xef419680e505de)) (q (w 0x284c354807d0e1a 0x16f402e844107f6 0x1c240308a0b0c42 0x400184ed0e0a) (w 0x1c42c80070012 0x87c45680050d16 0x19452840018006 0x2cc02b881a800b))) (q (q (w 0x1e000800f130e 0x4032805300b9 0x87c0008007000a 0xe00580018006) (w 0x2002c2790001 0x5400040078022 0x2e13d80008013 0x1c0018009028d)) (q (w 0x3e3618000801b 0x2008c24f0001 0x1944ef401381d6 0x48418540158616) (w 0xc4098027077a 0x6600080070012 0x6439885970249 0x1ce42e487290666)))) (q (q (q (w 0x3a439e86910022 0xc0038001001e 0x14c00a400f8012 0x1ca42e4800f0666) (w 0x40048003000e 0x4740ee80ce802b 0x4439c8729002a 0x5a007c001001e)) (q (w 0x1a4403186c3082a 0x4006800f0e52 0x277c452400d8006 0x34029873100ca) (w 0x4c39e857f0b6a 0x2400180070e52 0x2c002832b0002 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z1230 u96 96),Z2499,Z3873⟩,⟨Z399,(R u34 Z1720 34),Z2782,Z3958⟩,⟨(R u77 Z667 77),(R u34 Z1917 34),(R (R Z3227 u125 125) u128 128),(R Z4039 u27 27)⟩,⟨(R u82 Z1012 82),(R u98 Z2151 98),Z3639,Z4144⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u82 Z1319 82),Z2598,(R Z3901 u27 27)⟩,⟨Z488,Z1764,(R (R Z2883 u55 55) u64 64),Z3977⟩,⟨(R u48 Z781 48),(R (R Z2005 u111 111) u119 119),Z3341,Z4060⟩,⟨Z1070,(R Z2218 u111 111),Z3697,Z4166⟩⟩,⟨⟨(R u1 Z200 1),(R u77 Z1490 77),(R u60 Z2655 60),(R Z3921 u12 12)⟩,⟨Z547,(R Z1824 u44 44),(R u123 Z2940 123),Z3997⟩,⟨(R u18 (R u1 Z838 1) 18),Z2034,Z3493,Z4096⟩,⟨(R u82 Z1115 82),(R u48 Z2331 48),Z3760,(R u82 Z1115 82)⟩⟩,⟨⟨(R u7 Z308 7),Z1545,(R (R Z2747 u119 119) u125 125),Z3940⟩,⟨(R u77 Z647 77),Z1875,(R u127 (R u123 Z3061 123) 127),Z4020⟩,⟨Z917,Z2080,Z3591,Z4117⟩,⟨(R u32 Z1184 32),(R Z2381 u112 112),Z3817,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1235,Z2538,Z3879⟩,⟨(R Z403 u71 71),(R u98 Z1735 98),Z2793,Z3963⟩,⟨Z671,(R u98 Z1937 98),Z3317,(R Z4044 u27 27)⟩,⟨Z1037,(R u98 Z2158 98),Z3649,Z4148⟩⟩,⟨⟨(R u65 Z128 65),(R Z1337 u92 92),(R (R Z2620 u55 55) u59 59),Z3906⟩,⟨Z512,Z1770,(R (R Z2906 u119 119) u128 128),Z3982⟩,⟨(R u32 Z791 32),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3422,Z4080⟩,⟨(R u18 Z1077 18),Z2276,Z3718,(R u18 Z1077 18)⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),(R u32 Z1503 32),Z2680,(R Z3926 u12 12)⟩,⟨Z555,(R u98 Z1829 98),(R u60 Z2966 60),Z4005⟩,⟨(R u82 (R u65 Z864 65) 82),Z2044,Z3500,Z4102⟩,⟨Z1130,(R u48 Z2341 48),Z3769,Z1130⟩⟩,⟨⟨(R u7 Z315 7),(R u32 (R u28 Z1618 28) 32),Z2753,(R Z3944 u27 27)⟩,⟨(R u77 Z652 77),Z1886,(R u60 (R u28 Z3086 28) 60),Z4024⟩,⟨Z948,Z2091,Z3602,Z4121⟩,⟨(R u32 Z1196 32),(R u63 (R u48 Z2392 48) 63),Z3830,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1262,(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨(R u1 Z421 1),(R u98 Z1740 98),Z2804,Z3968⟩,⟨(R u77 Z707 77),(R u98 Z1950 98),Z3323,(R Z4049 u27 27)⟩,⟨Z1044,Z2170,Z3665,Z4154⟩⟩,⟨⟨Z172,Z1452,(R u123 Z2634 123),Z3912⟩,⟨(R (R Z536 u12 12) u27 27),Z1781,Z2912,Z3986⟩,⟨Z804,(R u48 Z2016 48),Z3451,Z4084⟩,⟨(R u18 Z1087 18),(R (R Z2300 u13 13) u61 61),Z3735,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1514 32),(R Z2699 u124 124),(R Z3930 u12 12)⟩,⟨(R Z612 u92 92),(R u98 Z1840 98),Z2998,Z4009⟩,⟨(R u82 Z903 82),(R Z2059 u112 112),Z3525,Z4107⟩,⟨(R (R Z1151 u31 31) u55 55),(R u48 Z2345 48),Z3789,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u7 Z319 7),(R u34 (R u1 Z1663 1) 34),Z2761,Z3949⟩,⟨(R u77 Z657 77),Z1898,(R (R Z3198 u61 61) u64 64),Z4029⟩,⟨Z961,Z2114,Z3616,Z4127⟩,⟨Z1211,(R u63 Z2399 63),Z3848,Z1211⟩⟩⟩,⟨⟨⟨Z88,Z1277,(R u98 (R u82 Z2586 82) 98),Z3896⟩,⟨(R u65 Z447 65),Z1751,Z2872,Z3973⟩,⟨(R (R Z747 u13 13) u31 31),(R u7 Z1965 7),Z3331,Z4054⟩,⟨Z1063,(R (R Z2195 u44 44) u59 59),Z3689,Z4159⟩⟩,⟨⟨Z184,(R (R (R Z1473 u13 13) u31 31) u61 61),(R Z2643 u119 119),Z3917⟩,⟨Z543,Z1796,(R (R Z2933 u59 59) u61 61),Z3993⟩,⟨(R (R Z827 u96 96) u112 112),(R u48 Z2026 48),Z3467,Z4092⟩,⟨(R u82 Z1107 82),(R u77 Z2320 77),Z3749,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1532,(R (R Z2722 u55 55) u61 61),(R Z3935 u12 12)⟩,⟨(R Z616 u92 92),Z1866,(R Z3015 u124 124),Z4015⟩,⟨(R u82 Z910 82),Z2067,Z3559,Z4111⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2365,Z3806,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z353,(R u98 (R u65 Z1689 65) 98),Z2776,Z3954⟩,⟨(R u77 Z663 77),(R u34 Z1906 34),Z3220,(R Z4034 u27 27)⟩,⟨(R u82 Z997 82),(R u34 Z2125 34),Z3632,Z4132⟩,⟨Z1218,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3860,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1232 u96 96),Z2511,Z3874⟩,⟨(R Z400 u71 71),(R u34 (R Z1729 u2 2) 34),Z2783,Z3960⟩,⟨(R u77 Z668 77),(R u34 Z1922 34),(R Z3228 u125 125),(R Z4040 u27 27)⟩,⟨Z1023,(R u98 Z2152 98),Z3641,Z4145⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1322 82),(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨Z492,Z1766,(R (R Z2884 u55 55) u64 64),Z3978⟩,⟨(R u32 Z785 32),(R (R Z2006 u71 71) u111 111),Z3384,Z4061⟩,⟨Z1072,Z2253,Z3703,Z1072⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1495 u95 95) u125 125),(R u60 Z2664 60),(R Z3922 u12 12)⟩,⟨Z548,(R u98 Z1826 98),(R u123 Z2941 123),Z3998⟩,⟨(R u18 (R u1 Z840 1) 18),Z2040,Z3495,Z4097⟩,⟨(R u82 Z1120 82),(R u48 Z2332 48),Z3762,(R u82 Z1120 82)⟩⟩,⟨⟨(R u7 Z309 7),Z1546,(R (R Z2748 u119 119) u125 125),Z3941⟩,⟨(R u77 Z648 77),Z1877,(R u127 (R u123 Z3062 123) 127),Z4021⟩,⟨Z936,Z2083,Z3594,Z4118⟩,⟨(R u32 Z1190 32),(R u63 (R u48 Z2385 48) 63),Z3823,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1254,Z2539,Z3880⟩,⟨(R Z404 u71 71),(R u98 Z1736 98),Z2794,(R Z3964 u27 27)⟩,⟨(R Z695 u13 13),(R u98 Z1942 98),Z3318,(R Z4045 u27 27)⟩,⟨Z1038,(R u98 Z2160 98),Z3654,Z4151⟩⟩,⟨⟨(R u65 Z129 65),(R u123 Z1382 123),(R u123 Z2622 123),Z3907⟩,⟨Z525,Z1777,(R (R Z2907 u119 119) u128 128),(R Z3983 u27 27)⟩,⟨(R u48 Z792 48),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3424,Z4081⟩,⟨(R u18 Z1081 18),Z2281,Z3719,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1504 32),Z2692,(R Z3927 u12 12)⟩,⟨Z556,(R u98 Z1836 98),(R u60 Z2968 60),Z4006⟩,⟨(R u82 (R u65 Z866 65) 82),Z2047,Z3503,Z4103⟩,⟨(R u7 Z1132 7),(R u48 Z2342 48),Z3773,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z316 7),(R u32 (R u28 Z1623 28) 32),Z2755,Z3945⟩,⟨(R u77 Z653 77),Z1892,(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64),Z4026⟩,⟨Z949,Z2094,Z3613,Z4123⟩,⟨(R u32 Z1197 32),(R u63 Z2394 63),Z3831,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1264,(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨(R u1 Z426 1),(R u98 Z1742 98),Z2805,Z3969⟩,⟨Z723,Z1958,Z3325,Z4051⟩,⟨Z1046,Z2185,Z3670,Z4155⟩⟩,⟨⟨Z173,(R (R Z1469 u31 31) u61 61),(R u123 Z2635 123),Z3913⟩,⟨Z539,Z1789,Z2920,Z3990⟩,⟨Z805,(R u48 Z2019 48),Z3452,Z4089⟩,⟨(R u18 Z1089 18),(R (R Z2302 u13 13) u61 61),Z3738,(R u18 Z1089 18)⟩⟩,⟨⟨Z262,(R u32 Z1515 32),Z2700,(R Z3932 u12 12)⟩,⟨Z613,Z1852,Z3001,Z4010⟩,⟨(R u82 Z906 82),(R Z2063 u112 112),Z3543,Z4108⟩,⟨Z1156,Z2354,Z3794,Z1156⟩⟩,⟨⟨(R u7 Z320 7),(R u34 (R u1 Z1666 1) 34),Z2762,Z3950⟩,⟨(R u77 Z658 77),Z1900,(R (R Z3199 u61 61) u64 64),Z4030⟩,⟨Z962,Z2115,Z3617,Z4128⟩,⟨Z1212,(R u63 Z2401 63),Z3849,Z1212⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1280,(R u98 (R u82 Z2587 82) 98),Z3897⟩,⟨(R u77 (R u65 Z449 65) 77),Z1752,Z2875,Z3974⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u7 Z1971 7),Z3335,Z4055⟩,⟨Z1064,(R Z2196 u59 59),Z3690,Z4161⟩⟩,⟨⟨Z185,Z1478,Z2647,(R Z3918 u12 12)⟩,⟨Z544,Z1799,(R (R Z2934 u59 59) u61 61),Z3994⟩,⟨Z830,(R u48 Z2028 48),Z3488,Z4093⟩,⟨(R u82 Z1109 82),(R (R Z2323 u111 111) u125 125),Z3756,(R u82 Z1109 82)⟩⟩,⟨⟨(R u7 Z302 7),Z1533,(R (R Z2724 u55 55) u61 61),(R Z3936 u12 12)⟩,⟨(R Z617 u92 92),Z1867,(R u127 (R u123 Z3055 123) 127),Z4016⟩,⟨(R u82 Z912 82),Z2070,Z3560,Z4113⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2374,Z3810,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z363 7),(R u98 (R u65 Z1692 65) 98),Z2778,Z3955⟩,⟨(R u77 Z664 77),(R u34 Z1910 34),(R (R Z3224 u125 125) u128 128),(R Z4036 u27 27)⟩,⟨(R u82 Z1000 82),(R u34 Z2134 34),Z3633,Z4141⟩,⟨Z1224,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3861,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1233 u96 96),Z2513,Z3875⟩,⟨(R Z401 u71 71),(R u98 Z1731 98),Z2787,Z3961⟩,⟨(R u77 Z669 77),(R u98 Z1932 98),(R Z3229 u128 128),(R Z4042 u27 27)⟩,⟨Z1027,(R u98 Z2154 98),Z3642,Z4146⟩⟩,⟨⟨(R u1 Z104 1),(R u82 Z1323 82),(R (R Z2616 u55 55) u59 59),Z3904⟩,⟨Z497,Z1768,Z2901,Z3980⟩,⟨(R u48 Z786 48),(R (R Z2007 u71 71) u119 119),Z3385,Z4062⟩,⟨Z1074,Z2258,Z3706,Z1074⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1500,(R Z2670 u20 20),(R (R Z3923 u12 12) u27 27)⟩,⟨Z550,(R u98 Z1827 98),(R Z2963 u125 125),Z4003⟩,⟨(R u82 (R u65 Z859 65) 82),Z2041,Z3496,Z4098⟩,⟨(R u82 Z1121 82),(R u48 Z2333 48),Z3763,(R u82 Z1121 82)⟩⟩,⟨⟨(R u7 Z310 7),(R Z1547 u96 96),(R (R Z2750 u119 119) u125 125),Z3942⟩,⟨(R u77 Z650 77),Z1880,(R u127 (R u123 Z3063 123) 127),Z4022⟩,⟨(R (R Z938 u20 20) u27 27),Z2086,Z3595,Z4119⟩,⟨(R u32 Z1191 32),(R u63 (R u48 Z2388 48) 63),Z3826,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1256 u26 26) u27 27),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z406,(R u98 Z1737 98),Z2800,Z3965⟩,⟨(R u77 Z700 77),(R u98 Z1943 98),Z3319,(R Z4046 u27 27)⟩,⟨Z1039,(R u98 Z2163 98),Z3661,Z4152⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1388 u92 92) u95 95),(R u123 Z2629 123),Z3908⟩,⟨Z530,Z1778,(R (R Z2909 u119 119) u128 128),(R Z3984 u27 27)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2011,Z3427,Z4082⟩,⟨(R u18 Z1082 18),(R Z2297 u61 61),Z3722,(R u18 Z1082 18)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z1509,(R Z2694 u124 124),(R Z3928 u12 12)⟩,⟨Z557,(R u98 Z1837 98),(R Z2990 u26 26),Z4007⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),Z2053,Z3517,Z4104⟩,⟨(R u7 Z1135 7),(R u48 Z2343 48),Z3774,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z317 7),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2756,Z3947⟩,⟨(R u77 Z654 77),Z1893,Z3177,Z4027⟩,⟨Z951,Z2096,Z3614,Z4125⟩,⟨(R u32 Z1202 32),(R u63 Z2396 63),Z3835,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1273,(R u98 (R u82 Z2577 82) 98),Z3885⟩,⟨(R u77 (R u65 Z437 65) 77),(R u98 (R Z1745 u66 66) 98),Z2859,Z3970⟩,⟨Z724,Z1959,Z3327,Z4052⟩,⟨Z1051,(R (R Z2191 u44 44) u59 59),Z3684,Z4157⟩⟩,⟨⟨Z175,(R (R (R Z1470 u13 13) u31 31) u61 61),Z2636,Z3914⟩,⟨Z541,Z1790,Z2922,Z3991⟩,⟨Z808,(R u48 Z2020 48),Z3462,Z4090⟩,⟨(R u18 Z1094 18),(R u77 Z2309 77),Z3739,(R u18 Z1094 18)⟩⟩,⟨⟨Z275,(R u32 Z1516 32),Z2719,(R Z3933 u12 12)⟩,⟨(R Z614 u92 92),Z1854,Z3010,Z4011⟩,⟨(R u82 Z907 82),Z2064,Z3546,Z4109⟩,⟨(R (R Z1176 u71 71) u95 95),Z2361,Z3799,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u7 Z322 7),(R u34 (R u1 Z1668 1) 34),Z2767,Z3951⟩,⟨(R u77 Z659 77),Z1901,(R (R Z3200 u61 61) u64 64),Z4031⟩,⟨Z966,Z2117,Z3618,Z4129⟩,⟨Z1214,(R u63 Z2402 63),Z3854,Z1214⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1285,Z2594,Z3899⟩,⟨(R u77 (R u65 Z450 65) 77),Z1754,(R (R Z2880 u55 55) u64 64),Z3975⟩,⟨Z777,(R Z1979 u55 55),Z3337,Z4057⟩,⟨Z1065,(R u123 Z2204 123),Z3691,Z4162⟩⟩,⟨⟨(R Z193 u66 66),(R u77 Z1479 77),(R u60 Z2652 60),(R Z3919 u12 12)⟩,⟨Z545,(R u34 Z1800 34),(R (R Z2935 u59 59) u61 61),Z3995⟩,⟨(R u18 (R u1 Z833 1) 18),(R u48 Z2029 48),Z3489,Z4094⟩,⟨(R u82 Z1113 82),Z2329,Z3758,(R u82 Z1113 82)⟩⟩,⟨⟨(R u7 Z305 7),Z1535,(R (R Z2726 u55 55) u61 61),(R Z3937 u12 12)⟩,⟨(R u77 Z645 77),Z1872,(R u127 (R u123 Z3056 123) 127),(R Z4017 u27 27)⟩,⟨(R u82 Z914 82),Z2076,Z3561,Z4114⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2375,Z3813,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z369,(R u98 (R u65 Z1694 65) 98),Z2779,Z3956⟩,⟨(R u77 Z665 77),(R u34 Z1911 34),(R (R Z3225 u125 125) u128 128),(R Z4037 u27 27)⟩,⟨(R u82 Z1008 82),(R u98 Z2145 98),Z3635,Z4142⟩,⟨Z1227,(R (R u48 Z2459 48) u64 64),Z3866,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1234 u96 96),Z2537,Z3876⟩,⟨(R Z402 u71 71),(R u98 Z1732 98),Z2788,Z3962⟩,⟨(R u77 Z670 77),(R u98 Z1936 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4043 u27 27)⟩,⟨Z1032,(R u98 Z2157 98),Z3644,Z4147⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1332 82),(R (R Z2619 u55 55) u59 59),Z3905⟩,⟨Z498,Z1769,Z2904,Z3981⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3388,Z4064⟩,⟨Z1076,(R (R Z2270 u112 112) u124 124),Z3716,Z1076⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1502 32),Z2679,(R Z3924 u12 12)⟩,⟨Z551,(R u98 Z1828 98),Z2965,Z4004⟩,⟨(R u82 (R u65 Z862 65) 82),Z2043,Z3498,Z4101⟩,⟨Z1129,Z2339,Z3764,Z1129⟩⟩,⟨⟨(R u7 Z314 7),(R u32 (R u28 Z1617 28) 32),(R (R Z2752 u119 119) u125 125),Z3943⟩,⟨(R u77 Z651 77),Z1881,(R (R u123 Z3068 123) u124 124),Z4023⟩,⟨(R (R Z941 u20 20) u27 27),Z2089,Z3596,Z4120⟩,⟨Z1192,(R u63 (R u48 Z2390 48) 63),Z3829,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1259 u26 26) u27 27),(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨(R u1 Z420 1),(R u98 Z1739 98),Z2802,Z3967⟩,⟨(R u77 Z701 77),(R u98 Z1948 98),Z3321,(R Z4047 u27 27)⟩,⟨Z1043,Z2166,Z3663,Z4153⟩⟩,⟨⟨(R Z139 u71 71),Z1447,Z2630,Z3911⟩,⟨(R (R Z533 u12 12) u27 27),Z1779,(R (R Z2910 u119 119) u128 128),Z3985⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2013 48),Z3428,Z4083⟩,⟨(R u18 Z1083 18),(R (R Z2299 u13 13) u61 61),Z3733,(R u18 Z1083 18)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z1510,(R Z2697 u124 124),(R Z3929 u12 12)⟩,⟨Z564,(R u98 Z1839 98),Z2997,Z4008⟩,⟨(R u82 Z902 82),Z2056,Z3524,Z4106⟩,⟨(R u7 Z1141 7),(R u48 Z2344 48),Z3787,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z318 7),Z1659,Z2757,Z3948⟩,⟨(R u77 Z656 77),Z1894,Z3194,Z4028⟩,⟨Z960,Z2103,Z3615,Z4126⟩,⟨(R Z1205 u20 20),(R u63 Z2398 63),Z3837,(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1274,(R u98 (R u82 Z2583 82) 98),Z3886⟩,⟨(R u77 (R u65 Z443 65) 77),Z1746,Z2871,Z3971⟩,⟨(R u7 Z729 7),(R u7 Z1962 7),Z3328,Z4053⟩,⟨Z1053,(R (R Z2193 u44 44) u59 59),Z3686,Z4158⟩⟩,⟨⟨Z176,(R (R (R Z1471 u13 13) u31 31) u61 61),(R u123 Z2640 123),Z3915⟩,⟨Z542,Z1791,Z2932,Z3992⟩,⟨Z814,(R u48 Z2025 48),Z3463,Z4091⟩,⟨(R u82 Z1103 82),(R u77 Z2311 77),Z3745,(R u82 Z1103 82)⟩⟩,⟨⟨Z287,(R Z1525 u26 26),(R (R Z2721 u55 55) u61 61),(R Z3934 u12 12)⟩,⟨(R Z615 u92 92),Z1855,(R Z3013 u124 124),Z4012⟩,⟨(R u82 Z909 82),Z2065,Z3553,Z4110⟩,⟨(R (R Z1177 u95 95) u119 119),Z2363,Z3803,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z323 7),(R u34 (R u1 Z1669 1) 34),Z2768,Z3953⟩,⟨(R u77 Z660 77),Z1903,(R (R Z3201 u61 61) u64 64),Z4033⟩,⟨Z967,(R u34 Z2122 34),Z3619,Z4130⟩,⟨Z1215,(R u48 Z2450 48),Z3858,Z1215⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1286,Z2597,Z3900⟩,⟨Z486,Z1763,(R (R Z2881 u55 55) u64 64),Z3976⟩,⟨(R u32 Z780 32),Z1985,Z3339,Z4059⟩,⟨Z1069,(R u123 Z2210 123),Z3692,Z4164⟩⟩,⟨⟨Z194,(R u77 Z1481 77),Z2653,(R Z3920 u12 12)⟩,⟨Z546,(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z3996⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2031 48),Z3491,Z4095⟩,⟨(R u82 Z1114 82),(R u48 Z2330 48),Z3759,(R u82 Z1114 82)⟩⟩,⟨⟨(R u7 Z307 7),Z1536,Z2736,(R Z3939 u12 12)⟩,⟨(R u77 Z646 77),Z1874,(R u127 (R u123 Z3057 123) 127),Z4018⟩,⟨(R u82 (R Z916 u66 66) 82),Z2077,Z3589,Z4116⟩,⟨Z1182,(R Z2377 u112 112),Z3816,Z1182⟩⟩,⟨⟨Z395,(R u98 (R u65 Z1695 65) 98),Z2781,Z3957⟩,⟨(R u77 Z666 77),(R u34 Z1916 34),(R (R Z3226 u125 125) u128 128),(R Z4038 u27 27)⟩,⟨(R u82 Z1009 82),(R u98 Z2148 98),Z3637,Z4143⟩,⟨(R Z1229 u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3868,(R Z1229 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
