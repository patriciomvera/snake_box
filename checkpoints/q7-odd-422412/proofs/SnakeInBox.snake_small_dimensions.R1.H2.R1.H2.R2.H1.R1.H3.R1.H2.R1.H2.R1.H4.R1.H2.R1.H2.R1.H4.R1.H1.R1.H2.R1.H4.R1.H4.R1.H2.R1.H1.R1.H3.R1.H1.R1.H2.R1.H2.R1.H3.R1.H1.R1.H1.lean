import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131955220676686) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816485367955) (lf 12617996332616565440534) (lf 3162419)) (node (lf 12282159251) (lf 103366643826858) (lf 6510338139) (lf 3408231)) (node (lf 15100813469) (lf 5973286983) (lf 132506789404841) (lf 10201096216)) (node (lf 102816082665643) (lf 62128917192721) (lf 7852679253) (lf 117659421818926))) (node (node (node (lf 5033517067) (lf 128657491050586) (lf 5033517067) (lf 5033517067)) (lf 7852204085) (lf 12691792317210304249880) (lf 3350935)) (node (lf 50031738724379) (lf 103916399665309) (lf 123709890961617) (lf 3506545)) (node (lf 10773348927599370633250) (lf 50033081278475) (lf 129758144512202) (lf 102265050841116)) (node (lf 7315234829) (lf 8855378520966094717072) (lf 7852630077) (lf 123157516910646))) (node (node (node (lf 5570207763) (lf 16242221170) (lf 5570207763) (lf 5570207763)) (lf 1396146674501828630) (lf 12765570287955625001034) (lf 3162443)) (node (lf 1286173) (lf 680003) (lf 8929260084949279064226) (lf 3359103)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 1080994217999302828) (lf 12215148598)) (node (lf 96768768688294) (lf 133604958691475) (lf 3285391) (lf 126456320278586))) (node (node (lf 99516339626131) (lf 11511025036863824265240) (lf 53332555816989) (lf 3178841)) (node (lf 10738679958) (lf 1876181) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 12416524455) (lf 114912858300615) (lf 1990771) (lf 1876131)) (node (lf 132503030849709) (lf 7852433429) (lf 3178789) (lf 15435874371)))) (node (node (node (node (lf 188423) (lf 123159664394326) (lf 188423) (lf 188423)) (lf 133603213631667) (lf 118211661586583) (lf 3424567)) (node (lf 963870386017198226) (lf 102816283967642) (lf 6376087631) (lf 3309929)) (node (lf 88521223381137) (lf 7047159881) (lf 9150666052578913616040) (lf 119856968712216)) (node (lf 837765199746654370) (lf 123709085573321) (lf 136905641320629) (lf 15369355310))) (node (node (node (lf 5301739531) (lf 15033213024) (lf 5301739531) (lf 5301739531)) (lf 12685058227) (lf 123709622509769) (lf 3506497)) (node (lf 10404368996933625331722) (lf 4094107697) (lf 15101304993) (lf 3309941)) (node (lf 1417385) (lf 129206509478091) (lf 1062978719843958954) (lf 117658213859356)) (node (lf 15906218155) (lf 63227757764691) (lf 208914994790460) (lf 128655075131446))) (node (node (node (lf 3422773267) (lf 131956831289446) (lf 3422773267) (lf 3422773267)) (lf 101717107859607) (lf 121510733439131) (lf 3359055)) (node (lf 85837127663781805736280076) (lf 1728707) (lf 860261) (lf 3473791)) (node (lf 127005338443943) (lf 15906480331) (lf 62129722499121) (lf 1335363)) (node (lf 11812593830) (lf 133605361344659) (lf 3449251) (lf 16644522042))) (node (node (lf 954862087519273109) (lf 136901614297241) (lf 6510321693) (lf 3490139)) (node (lf 1310870) (lf 56629748359175) (lf 127008828350631) (lf 15369109520)) (node (lf 11879653513) (lf 13960339654) (lf 1666395641519816786) (lf 15704809578)) (node (lf 1080961228892078224) (lf 14295916693) (lf 3309861) (lf 16107044931)))) (node (node (node (node (lf 4765048839) (lf 128657222615126) (lf 4765048839) (lf 4765048839)) (lf 8929043885775664726162) (lf 118211594469526) (lf 3211577)) (node (lf 119307817394325) (lf 4094124061) (lf 53332555800609) (lf 3457387)) (node (lf 352291) (lf 13490512009) (lf 1630362445917470794) (lf 126454038577176)) (node (lf 1417261) (lf 123709085573265) (lf 16712114409) (lf 133052584837166))) (node (node (node (lf 5301985287) (lf 131956428636256) (lf 5301985287) (lf 5301985287)) (lf 12685058197) (lf 119311441666201) (lf 3195205)) (node (lf 102814874558611) (lf 175925887434800) (lf 1013430876934635680) (lf 3187075)) (node (lf 1876141) (lf 1053955576194228418) (lf 62129722712109) (lf 126454307012636)) (node (lf 15906349229) (lf 63227757748243) (lf 2040049) (lf 12482797626))) (node (node (node (lf 12013723795) (lf 133056611369066) (lf 12013723795) (lf 12013723795)) (lf 101167352037526) (lf 990912328639266970) (lf 3162451)) (node (lf 121508719763613) (lf 1646787) (lf 1908965) (lf 85771570872336)) (node (lf 1035923583082487970) (lf 15906611405) (lf 1657386792527724592) (lf 14362001443)) (node (lf 3288719401) (lf 8929206034056095482002) (lf 3383707) (lf 14362894422))) (node (node (lf 47832446984211) (lf 1531963) (lf 121510733455517) (lf 3440993)) (node (lf 53328528777241) (lf 127007486189767) (lf 127008761233574) (lf 133050571571216)) (node (lf 1400875) (lf 53331750412361) (lf 134706483716307) (lf 16241680498)) (node (lf 32439284424723) (lf 16443482325) (lf 3162411) (lf 2031683)))) (node (node (node (node (lf 352267) (lf 123159932829786) (lf 352267) (lf 352267)) (lf 4094074931) (lf 53332287348761) (lf 3440955)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 12986944728738600517664) (lf 3375473)) (node (lf 1400995) (lf 15638012041) (lf 130307900334283) (lf 16644243480)) (node (lf 4094042157) (lf 132506252353737) (lf 16712016089) (lf 13087719478))) (node (node (node (lf 936836693155217544) (lf 15705350250) (lf 936836693155217544) (lf 936836693155217544)) (lf 31339772796951) (lf 9150593986187843240136) (lf 3342661)) (node (lf 14698111123) (lf 1441184869865881632) (lf 106994141352965631956762658) (lf 3416479)) (node (lf 30239724216359) (lf 6241755211) (lf 110016382146554406048989228) (lf 16644276252)) (node (lf 3288719403) (lf 133605092925651) (lf 3162371) (lf 119859250413626))) (node (node (node (lf 14161436819) (lf 16644980850) (lf 14161436819) (lf 14161436819)) (lf 3825655849) (lf 1810525) (lf 3408215)) (node (lf 8117414157133615939724) (lf 1745097) (lf 57731273482311) (lf 100065222246416)) (node (lf 3825606697) (lf 44535523139655) (lf 16175177905) (lf 15033172003)) (node (lf 7583703085) (lf 6241853525) (lf 3326235) (lf 15033983072))) (node (node (lf 118207768879251) (lf 1414163272302936090) (lf 1008927827197329612) (lf 3539297)) (node (lf 6509830169) (lf 1035941177416278210) (lf 13282128667113555558440) (lf 10939990040)) (node (lf 58827831894059) (lf 62128917192781) (lf 134156727763122) (lf 102266258800686)) (node (lf 92487031319405306755432466) (lf 48934106587207) (lf 3359023) (lf 123159127523406))))) (node (node (node (node (node (lf 1335443) (lf 133054732320846) (lf 1335443) (lf 1335443)) (lf 133603213615283) (lf 119311441748167) (lf 3277107)) (node (lf 14429642899) (lf 103366643826842) (lf 6510338135) (lf 3424615)) (node (lf 10805780625) (lf 7047028807) (lf 136904835915977) (lf 13087473688)) (node (lf 129204361732267) (lf 123709085573325) (lf 7852679221) (lf 119858445107246))) (node (node (node (lf 94568470151309) (lf 131956025983066) (lf 94568470151309) (lf 94568470151309)) (lf 7852236853) (lf 123709622509781) (lf 3375425)) (node (lf 50031738707987) (lf 103916399599773) (lf 15101305049) (lf 3391859)) (node (lf 1384611) (lf 99739700883462732043010058) (lf 129758144512170) (lf 10469531676)) (node (lf 11879686315) (lf 8855446076609772716176) (lf 7852499005) (lf 12214640694))) (node (node (node (lf 1812127763) (lf 2031717) (lf 1812127763) (lf 1812127763)) (lf 1396146674501730326) (lf 12765570287955625000986) (lf 3244363)) (node (lf 33537319477261) (lf 811075) (lf 8929278099347788546210) (lf 3383707)) (node (lf 88859811084653856798556166) (lf 100344827939109294114947084) (lf 1974385) (lf 12482723875)) (node (lf 96768768688294) (lf 133605361377491) (lf 3293443) (lf 128655343566906))) (node (node (lf 99516339658901) (lf 136901614297269) (lf 6241869853) (lf 3211609)) (node (lf 10738679958) (lf 1026937276964864194) (lf 1612345298024710182) (lf 119856431841296)) (node (lf 11342766217) (lf 114363102478534) (lf 64329148555315) (lf 15435874339)) (node (lf 97318524493969) (lf 14564368595) (lf 3195173) (lf 15436636262)))) (node (node (node (node (lf 319495) (lf 14362124374) (lf 319495) (lf 319495)) (lf 133602945163411) (lf 118761685926086) (lf 3473719)) (node (lf 1253401) (lf 1548349) (lf 6376054863) (lf 3342697)) (node (lf 1008894837687255184) (lf 14027399367) (lf 1925227) (lf 123155503644696)) (node (lf 1053937981860438178) (lf 132505178595529) (lf 134706483601589) (lf 126455514972206))) (node (node (node (lf 5301739527) (lf 15369764960) (lf 5301739527) (lf 5301739527)) (lf 16443154611) (lf 136904298930391) (lf 3522881)) (node (lf 10537361555) (lf 4094107681) (lf 15101272273) (lf 3342709)) (node (lf 1482921) (lf 129207314784459) (lf 129207784521898) (lf 119857237147676)) (node (lf 12685025453) (lf 63228026200147) (lf 208914994659388) (lf 131953610063926))) (node (node (node (lf 5570453523) (lf 133056342933606) (lf 5570453523) (lf 5570453523)) (lf 828762948696850582) (lf 121510733373595) (lf 3408207)) (node (lf 121506840682651) (lf 1859779) (lf 893029) (lf 3506559)) (node (lf 127005875314855) (lf 13758980237) (lf 62129454063665) (lf 1597603)) (node (lf 11745444006) (lf 8043744303020015894674) (lf 3482023) (lf 13825065027))) (node (node (lf 1237015) (lf 136901614280857) (lf 123709890978005) (lf 3318163)) (node (lf 1261718) (lf 56630687948871) (lf 127558852821190) (lf 126453501706256)) (node (lf 15637815465) (lf 13893189830) (lf 1666395641519816754) (lf 16107044899)) (node (lf 1466419) (lf 14832836821) (lf 3326245) (lf 16107724912)))) (node (node (node (node (lf 110511187435657) (lf 131955757547606) (lf 110511187435657) (lf 110511187435657)) (lf 8929061900174174208146) (lf 1777753) (lf 3326265)) (node (lf 119309428072601) (lf 499771) (lf 53332555735073) (lf 3506539)) (node (lf 417827) (lf 14564335817) (lf 1630362445917470762) (lf 128653061865496)) (node (lf 3288703019) (lf 132505178595473) (lf 16712114393) (lf 16644423726))) (node (node (node (lf 1216014781417340934) (lf 133055940280416) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 16443220149) (lf 136903762043033) (lf 3227973)) (node (lf 120407060603027) (lf 175925887434784) (lf 1859683) (lf 3219847)) (node (lf 1876149) (lf 1053962173263995074) (lf 7315742765) (lf 128653330300956)) (node (lf 15906218125) (lf 102157552558725185994768402) (lf 2040033) (lf 13087752250))) (node (node (node (lf 14161207443) (lf 16644915306) (lf 14161207443) (lf 14161207443)) (lf 100617260679318) (lf 120960977617050) (lf 3277139)) (node (lf 6936696433977169445004) (lf 1679555) (lf 1941733) (lf 9663963152)) (node (lf 1035927981128999074) (lf 15906480269) (lf 1657386792259289136) (lf 14362632278)) (node (lf 3288719377) (lf 1744981) (lf 3211535) (lf 14630469699))) (node (node (lf 47832446984199) (lf 33539064422427) (lf 121510733389981) (lf 3473761)) (node (lf 2214830097) (lf 127008023060679) (lf 1908841) (lf 16644177936)) (node (lf 32438747504683) (lf 62128917192783) (lf 133605898215603) (lf 2031651)) (node (lf 63225878470707) (lf 14832803989) (lf 3244331) (lf 2031811)))) (node (node (node (node (lf 614411) (lf 14630559834) (lf 614411) (lf 614411)) (lf 7852171315) (lf 53332287332377) (lf 3473723)) (node (lf 7969822190145161560200) (lf 499765) (lf 12986944728738600452128) (lf 3408241)) (node (lf 1466531) (lf 1663051) (lf 130307900334251) (lf 10940022812)) (node (lf 3288702989) (lf 123709085524113) (lf 16711884985) (lf 113261912113206))) (node (node (node (lf 936845489248239752) (lf 16107044965) (lf 936845489248239752) (lf 936845489248239752)) (lf 31339772698647) (lf 9150593986187708924056) (lf 3162439)) (node (lf 14698373275) (lf 1597507) (lf 106994141370980030466244642) (lf 3473789)) (node (lf 30239724199943) (lf 6241787981) (lf 132507057873101) (lf 11677319203)) (node (lf 3154468903) (lf 118211795902611) (lf 3187075) (lf 123157785346106))) (node (node (lf 7748434236364146507923) (lf 3825655833) (lf 53332555817045) (lf 3424599)) (node (lf 8117414155484147122316) (lf 1876169) (lf 57731273482279) (lf 102264245534736)) (node (lf 7046832169) (lf 5436465227) (lf 16175145137) (lf 15033720928)) (node (lf 7583703081) (lf 7852466261) (lf 3375389) (lf 1876035))) (node (node (lf 12282175639) (lf 1414162721943142426) (lf 1008927827197329564) (lf 3162467)) (node (lf 6509830161) (lf 1035945575462789314) (lf 13282160193960214593576) (lf 95667712540696)) (node (lf 90067113590792198824411146) (lf 53331750395921) (lf 1099011914909499570) (lf 11677491246)) (node (lf 102816619602099) (lf 12617996333166656897094) (lf 3440943) (lf 13825253454))))) (node (node (node (node (node (lf 1597587) (lf 16644685902) (lf 1597587) (lf 1597587)) (lf 133602810945683) (lf 119311441748119) (lf 3359031)) (node (lf 118209782145171) (lf 103366643761306) (lf 6510338127) (lf 3457383)) (node (lf 15100813465) (lf 5973352521) (lf 136904835915945) (lf 113259898847256)) (node (lf 129205167038635) (lf 132505178595533) (lf 13724904574675183108148) (lf 123156980039726))) (node (node (node (lf 112161729937549) (lf 133055537627226) (lf 112161729937549) (lf 112161729937549)) (lf 7852171285) (lf 136903762043093) (lf 3408193)) (node (lf 50031738707979) (lf 103916332548268) (lf 15101305041) (lf 3424627)) (node (lf 1417379) (lf 99740291233316286277107722) (lf 1062978719843958954) (lf 13087506460)) (node (lf 12684992683) (lf 1728595) (lf 7315628093) (lf 15369420854))) (node (node (node (lf 3422740499) (lf 2031845) (lf 3422740499) (lf 3422740499)) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3342667)) (node (lf 51131384602653) (lf 1630403) (lf 1876069) (lf 3408255)) (node (lf 88859811120682653817520134) (lf 14027432139) (lf 62129722695761) (lf 12483584058)) (node (lf 96768768688294) (lf 120410953375891) (lf 3326211) (lf 131953878499386))) (node (node (lf 117108525703317) (lf 101717107875993) (lf 6510321749) (lf 3359067)) (node (lf 10738679958) (lf 1630279) (lf 128108608643271) (lf 123154966773776)) (node (lf 15637749927) (lf 114363102478534) (lf 64329148424243) (lf 15436374118)) (node (lf 132503030849705) (lf 14832804051) (lf 3227941) (lf 15704342595)))) (node (node (node (node (lf 2617434119) (lf 15369683030) (lf 2617434119) (lf 2617434119)) (lf 133603213598867) (lf 118761685926038) (lf 3506487)) (node (lf 31337759301653) (lf 4094124085) (lf 1843297) (lf 3359083)) (node (lf 1335331) (lf 14564270279) (lf 59930565173323) (lf 10201374744)) (node (lf 1053944578930204834) (lf 114912858284177) (lf 1103514964915290292) (lf 128654538260526))) (node (node (node (lf 5301985297) (lf 126458870415456) (lf 5301985297) (lf 5301985297)) (lf 12685090997) (lf 123709622509721) (lf 3547567)) (node (lf 12550643867) (lf 4094042145) (lf 15101272225) (lf 3252619)) (node (lf 1876137) (lf 129207314800843) (lf 1941613) (lf 123155772080156)) (node (lf 15906250925) (lf 63228026216531) (lf 208914457788476) (lf 133053121708086))) (node (node (node (lf 14161191059) (lf 16644882534) (lf 14161191059) (lf 14161191059)) (lf 101167352135846) (lf 120410684874907) (lf 3457359)) (node (lf 121508719730843) (lf 696393) (lf 958565) (lf 3539327)) (node (lf 127005875364007) (lf 14832771277) (lf 1657386792527921232) (lf 13825064995)) (node (lf 1450033) (lf 8929188018558074372242) (lf 3514795) (lf 13826023502))) (node (node (lf 30238247673875) (lf 136901614182553) (lf 123709890977997) (lf 3375457)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 127558852821158) (lf 128652524994576)) (node (lf 12416524425) (lf 1712209) (lf 1666395641519685682) (lf 16107462768)) (node (lf 32439284441139) (lf 16443449557) (lf 3162407) (lf 16241279043)))) (node (node (node (node (lf 109962438312073) (lf 133055269191766) (lf 109962438312073) (lf 109962438312073)) (lf 1482805) (lf 53332287348821) (lf 3359035)) (node (lf 7969714099905612644488) (lf 4094124085) (lf 53332287299617) (lf 3244397)) (node (lf 811043) (lf 15638077641) (lf 1630362445917274154) (lf 131951596797976)) (node (lf 4094009387) (lf 132506252353741) (lf 16712114361) (lf 102266795671606))) (node (node (node (lf 1187857) (lf 16644833376) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 136903762026649) (lf 3260741)) (node (lf 120409073885339) (lf 175925887369248) (lf 63229100089443) (lf 3375485)) (node (lf 1026919682631073954) (lf 1679437) (lf 7584194637) (lf 131951865233436)) (node (lf 1433647) (lf 102158438020455122562727954) (lf 1974497) (lf 113262180548666))) (node (node (node (lf 12013756563) (lf 133057014022256) (lf 12013756563) (lf 12013756563)) (lf 1515577) (lf 120960977551514) (lf 3342675)) (node (lf 8117288054694580748428) (lf 1745091) (lf 2007269) (lf 10939924496)) (node (lf 3288670247) (lf 8707854109071898132620) (lf 16175177961) (lf 14630469667)) (node (lf 7583703087) (lf 5973385299) (lf 3277077) (lf 14631329882))) (node (node (lf 10268893331) (lf 1414163272303001642) (lf 123709890928797) (lf 3490145)) (node (lf 6509830173) (lf 127008023109831) (lf 62129454243913) (lf 85772107743256)) (node (lf 58827831877675) (lf 53331750412305) (lf 134156727894226) (lf 2031779)) (node (lf 63225610002451) (lf 9003002018649834406036) (lf 3309867) (lf 117661569302606)))) (node (node (node (node (lf 2885902347) (lf 15369715802) (lf 2885902347) (lf 2885902347)) (lf 4094107701) (lf 53332287234073) (lf 3506491)) (node (lf 1269787) (lf 499757) (lf 12986944728738332016672) (lf 3457393)) (node (lf 1859747) (lf 50033081294923) (lf 130307900137643) (lf 95667980976156)) (node (lf 7315267629) (lf 132506252353681) (lf 1121530463204868280) (lf 117659958689846))) (node (node (node (lf 936845490254913676) (lf 16108003440) (lf 936845490254913676) (lf 936845490254913676)) (lf 30239992635415) (lf 1794139) (lf 3211591)) (node (lf 120409073868947) (lf 581699) (lf 133606435250403) (lf 3506557)) (node (lf 56628540203047) (lf 7315529805) (lf 132507057873069) (lf 11678277678)) (node (lf 1360113478899417126) (lf 133605361361107) (lf 3195139) (lf 12483076154))) (node (node (lf 10182981059645284720658) (lf 3825639449) (lf 53332555817037) (lf 3473751)) (node (lf 8117414157133615890572) (lf 1745101) (lf 1612345848116297798) (lf 13087408144)) (node (lf 7046897705) (lf 5302214727) (lf 16174948529) (lf 1876003)) (node (lf 7583703057) (lf 5973385237) (lf 3490077) (lf 1597541))) (node (node (lf 14429659287) (lf 103916399583387) (lf 1008927827197264028) (lf 3309923)) (node (lf 10805813401) (lf 1646665) (lf 136905372803303) (lf 100065759117336)) (node (lf 90068884478223274941366282) (lf 62128917192777) (lf 133605831098546) (lf 13087653934)) (node (lf 100617462112403) (lf 12617996333166656897046) (lf 3457327) (lf 15369617486))))) (node (node (node (node (node (lf 13020446866) (lf 119861129461846) (lf 13020446866) (lf 13020446866)) (lf 102816619585683) (lf 119311441649815) (lf 3408183)) (node (lf 14429905047) (lf 846779546229620890) (lf 6376087639) (lf 3211625)) (node (lf 15100813457) (lf 7047094345) (lf 8855486620552901755048) (lf 117657945423896)) (node (lf 129205167055019) (lf 114912858316945) (lf 136905641320661) (lf 11677769774))) (node (node (node (lf 112161730035853) (lf 16644784218) (lf 112161730035853) (lf 112161730035853)) (lf 12416622771) (lf 119311441764505) (lf 3473729)) (node (lf 10404224881745549475850) (lf 103915929829532) (lf 123709890896033) (lf 3277173)) (node (lf 1482915) (lf 120410416455883) (lf 129758144315562) (lf 113260167282716)) (node (lf 11611234445) (lf 50033618231379) (lf 208914994790492) (lf 126456051843126))) (node (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 101717107957927) (lf 12765570287405265141786) (lf 3375437)) (node (lf 85837127663781805736280084) (lf 1663171) (lf 827491) (lf 3441023)) (node (lf 100617059377319) (lf 14832738507) (lf 62129722695729) (lf 1597475)) (node (lf 11812593834) (lf 133605092909203) (lf 3350935) (lf 133053390143546))) (node (node (lf 954862087250813074) (lf 136901614297257) (lf 6510321741) (lf 3391835)) (node (lf 1310874) (lf 47834058006599) (lf 128108608413863) (lf 9664503824)) (node (lf 12416589993) (lf 13960339658) (lf 63228563054643) (lf 15704342563)) (node (lf 132503030849681) (lf 16443416787) (lf 3260709) (lf 15705071722)))) (node (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 6863008549520194945170) (lf 118761685827734) (lf 3522871)) (node (lf 48932092846101) (lf 4094124077) (lf 53332555800657) (lf 3391851)) (node (lf 319523) (lf 15638012103) (lf 58830516477995) (lf 15369175064)) (node (lf 1053944579064422562) (lf 132506252353743) (lf 1117027413064843444) (lf 131953073193006))) (node (node (node (lf 5301985291) (lf 128657893703776) (lf 5301985291) (lf 5301985291)) (lf 16443187381) (lf 136903762043081) (lf 3178821)) (node (lf 14698127515) (lf 3825606689) (lf 15101206689) (lf 3449251)) (node (lf 1482925) (lf 981897982156300482) (lf 7584194667) (lf 15369207836)) (node (lf 12684992653) (lf 50033618214931) (lf 3129438) (lf 16644489270))) (node (node (node (lf 10403111059) (lf 131957099724906) (lf 10403111059) (lf 10403111059)) (lf 101167352135830) (lf 120960977617098) (lf 3490127)) (node (lf 103914654638229) (lf 11953940565911115726914) (lf 1876195) (lf 83572547584016)) (node (lf 819750800968704162) (lf 15906513101) (lf 1657386792527921200) (lf 13825761358)) (node (lf 3288719405) (lf 8929206032956583854226) (lf 3547567) (lf 14362001475))) (node (node (lf 47832447000599) (lf 1116994424494424216) (lf 123709890977949) (lf 3408225)) (node (lf 2214830105) (lf 118211393167559) (lf 127558852591782) (lf 131951059927056)) (node (lf 15637749897) (lf 53331750412365) (lf 1666395090623021106) (lf 16241279011)) (node (lf 63225878454323) (lf 14564368533) (lf 3309863) (lf 16241942642)))) (node (node (node (node (lf 221195) (lf 16644751446) (lf 221195) (lf 221195)) (lf 3825639475) (lf 53332287348809) (lf 3391803)) (node (lf 7969822190145161576596) (lf 4094124077) (lf 12986944728738600517712) (lf 3285391)) (node (lf 1368227) (lf 15638143177) (lf 1630361895557480490) (lf 133051108442136)) (node (lf 7315234859) (lf 123709085556881) (lf 136905641238745) (lf 12214362166))) (node (node (node (lf 114910844690577) (lf 15436914790) (lf 114910844690577) (lf 114910844690577)) (lf 31339772796967) (lf 136903761928345) (lf 3293509)) (node (lf 12550627475) (lf 175925618933792) (lf 106993846205060452603936802) (lf 3391869)) (node (lf 1368103) (lf 5436448843) (lf 7584194605) (lf 133051376877596)) (node (lf 26941189349415) (lf 120410953392339) (lf 16644964576) (lf 117660227125306))) (node (node (node (lf 14161240211) (lf 16644964464) (lf 14161240211) (lf 14161240211)) (lf 3825655861) (lf 120410617757850) (lf 3359063)) (node (lf 8117414157133615939732) (lf 1679561) (lf 1892455) (lf 95667175669776)) (node (lf 3825541159) (lf 1695823) (lf 16175177937) (lf 14631067738)) (node (lf 3288702993) (lf 7852433491) (lf 3277083) (lf 15033172035))) (node (node (lf 100615582834835) (lf 1414163272303001626) (lf 123709890863261) (lf 3514795)) (node (lf 2214797329) (lf 963883583378350274) (lf 62129454243881) (lf 10200834072)) (node (lf 32438747488267) (lf 62127843434513) (lf 134156727894194) (lf 100067235512366)) (node (lf 92487031301390908245950482) (lf 1761367) (lf 3326251) (lf 119860592590926)))) (node (node (node (node (lf 5033385995) (lf 126458467762266) (lf 5033385995) (lf 5033385995)) (lf 3825639445) (lf 12691760790363645214744) (lf 3522875)) (node (lf 50029725442067) (lf 499741) (lf 12986944727638820388896) (lf 3482023)) (node (lf 434217) (lf 58829979639883) (lf 129207851638955) (lf 100066027552796)) (node (lf 7315365933) (lf 8265082710607389065360) (lf 7852630109) (lf 119858981978166))) (node (node (node (lf 7674638256168252833928) (lf 16241279077) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396146674501828646) (lf 50033349713947) (lf 3293511)) (node (lf 981886983818403986) (lf 614467) (lf 8634112179769926238370) (lf 3539325)) (node (lf 56628540137479) (lf 5436448781) (lf 130307900154029) (lf 12214255651)) (node (lf 97318524510375) (lf 120410819158163) (lf 3260675) (lf 15369453626))) (node (node (lf 86321931657363) (lf 3825541145) (lf 6510321755) (lf 3490135)) (node (lf 10805797015) (lf 1876173) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 1085497268139327664) (lf 1335397)) (node (lf 97318524526737) (lf 7852499029) (lf 3522845) (lf 1876163))) (node (node (lf 118209782161559) (lf 102816351084699) (lf 995415378645057692) (lf 3342691)) (node (lf 10805813393) (lf 5436416071) (lf 132506789404873) (lf 102264782405656)) (node (lf 90068884532266470469812234) (lf 53331750363153) (lf 2007157) (lf 113261375242286)) (node (lf 133602945179827) (lf 12617996333166656798742) (lf 3522863) (lf 128656685744206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216e0ee81d50dad 0x21761b9848506bd 0xd9a189c31305c5 0xc2c1b3485f86da) (w 0x1abc2fd486186d6 0x218e36186228bf7 0x18aa432c38706cd 0x219e15b862b8b9e)) (q (w 0xada434c09d0505 0x12f4275486b83ba 0x10c621882e290db 0x16ba437c6c30bf1) (w 0x19b2438c5d10d82 0x1b0c36048738d86 0x127443ac5af0cda 0x1856361861490ef))) (q (q (w 0x48431b866b0bd1 0x1a1243dc2cf10f3 0x21f627186858b96 0x113a2fcc8630bf1) (w 0xb2c290487f865a 0x9541274881858e 0x22160b285089107 0xda4189c3450625)) (q (w 0x22261a28368910f 0x1b04445c6c30d31 0xe1c1c682e2911b 0x223e0c381ca871b) (w 0xa02448c13d0379 0x75415b48938412 0x208c2308734912b 0x226636585ae912f)))) (q (q (q (w 0x39a44dc2910e69 0xa0a44ec0e9009e 0x201a44fc20d016e 0x114a450c4810906) (w 0x121c40c48a38172 0xdaa450c8a11012 0x8340034887910e 0x41c07448a58236)) (q (w 0x17843588600914f 0x3aa300c12103ee 0xa4c15848a9810e 0x22b6117858e9157) (w 0x60c457c1e1038d 0x21a614588689163 0x188a459c227041d 0x53427648b58c2a))) (q (q (w 0x1adc35c866e916f 0x22ee03e80e89173 0x1a45ec07d01c9 0x19d245fc7d10ea6) (w 0x230e31488c18cee 0x1a7c32648c58936 0x193e33b864e918f 0x18922e4c5c90c11)) (q (w 0x1992464c6b70d72 0x173430e48cb8d86 0x233635c86168b9b 0x1a2e6c5cd0cd1) (w 0x1ad23abc7d50eae 0x1f6400348cf9196 0x1d14003475b8eb6 0x234605587458f66))))) (q (q (q (q (w 0x4842ea86970bcd 0x171c31c405d80ba 0xd8a2eac5eb059e 0x1b1c2d748d385ea) (w 0x10c6213843091ab 0x20222fec5cb0bf9 0x1e1246bc4850916 0xb8a46cc7810906)) (q (w 0x1d8400348db8706 0x1a46ec2e30ec3 0xb2422748df8172 0x1b0c30248e1858e) (w 0x90c471c6230c0b 0x239e357865a91cb 0x1a32bc6c30cad 0x17fa3a0c7990e82))) (q (q (w 0x53412945ff8b9e 0x23ae35c86b691d3 0x179c0fc85c10c05 0x20343a9813483f3) (w 0x1d4e31782ce8b83 0x171e09085c70bd5 0x17ae167821f10f1 0x2dc43cc07501c9)) (q (w 0x23be26a857691db 0x12043ab48f1899e 0x230c15a48f38eb6 0x23de05d80ea91eb) (w 0x23e63dd84830f6d 0x23ee08b811b04a5 0x23f605d80b70ead 0x23fe16282c90821)))) (q (q (q (w 0x3a2480c1870a4d 0x23343034903810e 0x241612282770c0f 0x392483c4bd0a45) (w 0x5340e449098172 0x2436241849a9217 0x199a487c6c30c91 0x244e32c89118d72)) (q (w 0xda248ac4bd0af9 0xbbc1b4491785ea 0x52428084ee9233 0x17ee2fd86089237) (w 0x72a304c2c505f5 0x218c360491d829a 0xa7c48fc5af056a 0x248e14f871c9243))) (q (q (w 0x13c2492c29f0e65 0x1a493c2c50596 0x1a494c73d0efa 0x1a47dc8ff11f6) (w 0x20ba3a7c7cd0e9e 0x13542ba492b896a 0x14fc292492d899e 0x1032497c3290306)) (q (w 0x542498c4270776 0x19dc3654151822e 0x1dc103824e8d97 0x24d62e5869c9267) (w 0x24de39684631031 0x24e6269834f0a81 0x24ee16c82dd0745 0x9e2346c6c30d19)))))) (q (q (q (q (q (w 0xada49ec29902f2 0xe9422b493f83a6 0x250e0e681c89283 0x392352c6af0d49) (w 0x251e03e894581fa 0x23262d588c90565 0x25263cf813d103d 0x14444a5c68d0d69)) (q (w 0x253e05580e4929b 0xa0a4a8c083000d 0x71a4a9c227045a 0x2ec07349558302) (w 0xacc45a827692af 0x1fe4244881892b3 0x257635885b892b7 0x257e09080010bc2))) (q (q (w 0x2351c6b90d45 0x18222dcc5bb0b72 0x23ac34d45bb8616 0x9d430382448d37) (w 0x1d6a303c83303e6 0x16ec1b349618172 0x68c0c645bb86d6 0x259612d871892c7)) (q (w 0x1e4a45ac8b504f1 0x114a4b3c7c902f2 0x12143fb49698176 0xb8a4adc95b0902) (w 0x173c30f496b8716 0x25b612d87068b9f 0x3aa4b7c08301d5 0x204075497180d6)))) (q (q (q (w 0x25d609e84e292e7 0x130608e84cf0981 0x1fd24bbc32d06d5 0xcb44bcc7f90906) (w 0x3aa4bdc8d71142 0x222c324497d92a2 0x172e2e586268c93 0x2562445c1710395)) (q (w 0x61c0e349598522 0x172e2e5869c92ff 0x256234ec95101d1 0x14c075495983e6) (w 0x25e646b89789303 0x9024c1c05301c9 0x261615988e391c6 0x1a424c3c0bd08a5))) (q (q (w 0x6ac0e346918d3e 0x57c0e34989834a 0x26360f982769317 0x1d3a347c6b90d1d) (w 0x145a4c7c75b090a 0x173c13a4991896a 0x1ee424087ba9327 0x207a4cac0b9016e)) (q (w 0x115a4cbc82d0902 0x19424ccc2c70592 0x1ac432046518d62 0xb3c191862f0c83) (w 0x209c3f988de8647 0x267619684569337 0x1bba4cfc0b90e89 0x7544d0c78f03a6))))) (q (q (q (q (w 0x216c4d049a3836a 0x269609b82429343 0xda24d3c52f0b59 0x108c17149a985e2) (w 0x26ae208840d05de 0x26b621482ef081d 0x1a0a4d7c52f0aa1 0xbd41b549b18d5e)) (q (w 0x26d623684549367 0x113a4dbc46d05c5 0xfac17149b988da 0x26f625480e69377) (w 0x3aa4dfc40901d5 0x10a417149c18172 0x4a413749c38846 0x271e1f282e2938b))) (q (q (w 0x102a4e4c46b136d 0x25342d649cb86c2 0x27363488514929b 0x236a4e7c9bd08a5) (w 0xb141b548db8712 0x274e1c7836293a3 0x93c4eac16102a1 0x1a4ecc25313af)) (q (w 0x274237cc7030df2 0x1ad42d649d1858e 0x257431745d18ba2 0x257a317c2cf0002) (w 0x209a4aec1ed03e2 0x1a4edc8050912 0xe6417141238246 0x1c1424487088733)))) (q (q (q (w 0x277e104825293bb 0xa224f0c0b901cd 0x121c3c149e38412 0x121c38449e58f02) (w 0x41c07349e78e0e 0x12fe26784be93d3 0x11f247ac8f50931 0x127223dc47b05ba)) (q (w 0x19dc350447d8702 0x27ae1e1840c8d43 0x114c4f6c3f10ae9 0xcb41b149ef877a) (w 0x7e60fc812093e3 0x27ce0e681c71341 0x27d622b834708a5 0x13024fbc2090af9))) (q (q (w 0x21d424c49f989d2 0x27f648886c493f7 0x117c4ffc5af0882 0xc843174a018902) (w 0xc2c2774a03863a 0xcc42274a05862a 0x282614f82b2940f 0x1992505c0bb0505)) (q (w 0xa222e8c4410ba2 0x283605d84570a3e 0x52507c52f0a21 0x18ba0b6c16d0622) (w 0x502188c3af074e 0x50627184dd09ee 0x22721cac3950731 0xbd4208439981fe))))))) (q (q (q (q (q (q (w 0x284e22f84449423 0x16ba4c5c98b0395 0xc6c1b34a158d8a 0x286608180e8942f) (w 0x153a350c6a10ce9 0x17a409084f703b6 0xa7416786370cd6 0x169c2d683db0446)) (q (w 0x15da50dc6990d6a 0x8841594a1d8412 0x25f2510c29b143f 0x1cf4241878111be) (w 0xab42d6497d8efa 0x28842d44a238936 0xdf42a64a218536 0x2b40734a2589ea))) (q (q (w 0xada514c0ff144f 0x188c0ed854f02ba 0x25f43c14a2b8d32 0x286c24c897d8902) (w 0x18dc27c82cf08ca 0x17a4359866b0d0e 0x87414e81210bc6 0xde41be82b7056a)) (q (w 0x1cec3bd854f0aa2 0x1a6433686230f0e 0xf6c2ea4a2d9456 0x1dec51584990242) (w 0xde433687870e76 0x3b451345d586fa 0x1ad42ea85a69457 0x2bc07345d592fa)))) (q (q (q (w 0x248c517c0ff12fb 0x248e24085ad0f06 0x126c2ea829b0b59 0x19b4516885b1246) (w 0x1f450c45d58d6a 0x248e08180e090b7 0x13b2516c3730a99 0x27ea518c14b0a02)) (q (w 0x1ac0704a3388be 0x16bc365865e81c3 0x28d623489fa8d97 0x28de35b86b90d89) (w 0x28ee2d38a398b5e 0x16a231cc639059d 0x1440034a3d8d6a 0x10942bc8a3f881a))) (q (q (w 0x1b242d74a418b0e 0x1e4a522c69f1487 0x29063be873d1482 0x1df452082fb06d5) (w 0x290607680e485f7 0x1a6435a8a230aa1 0x16bc36086c30cda 0x1e3c1b9845f1447)) (q (w 0x291e2d884890a5a 0x117c3608873092d 0x21ce1b984890b5e 0x291c524c5b30f09) (w 0x197e33b865e948f 0x28de2d78a370b59 0xbec3bf8a470f25 0x173c36642fb8f06))))) (q (q (q (q (w 0x237a13dc5af04f6 0x115c46fc73d0efa 0x161c3c942fb85f6 0xbec28c8a478aea) (w 0x19e43158a0885f7 0x292e07680e68a33 0x1b34307c62d0c1d 0x3a2526c5af0482)) (q (w 0x3e44fd4a4f81da 0x294e35c8a1494a3 0x19d433b86bd0b59 0x295614c82768ceb) (w 0x295e2a686a1092d 0x1de252cc27f0311 0x183c1224a5b8502 0x291e25e8a4694bb))) (q (q (w 0xbe420542fb85f6 0x125c5128a1a94bf 0x1b04361866d0d32 0x1e1c39d877b0b5e) (w 0x1dfc1b9878b0f1e 0x12043c78a6186ce 0x15fc51d4a6388be 0xcd42968a6294cb)) (q (w 0xb8c29d834f0692 0x298e3c4877d05f6 0x1e4a533c3730aa1 0x298c3c28a698b66) (w 0x298c227878294c7 0xbec17183510692 0x622531c7890efa 0x12f42be852b114a)))) (q (q (q (w 0xb8c1a4853f14c6 0x1df43c4873d05f6 0x1e3c2968a6085f7 0xa2c1498a5a94c3) (w 0xd3c22f8a6094b7 0x28da530c481066a 0x6a4295857314b6 0x1e24530854108be)) (q (w 0x296e24082fb0a5a 0x1e12530c34f06cd 0x16c43c94a5b94b6 0x280252dca5b14c7) (w 0xbec18d8a6b874a 0x1a52dc78514b6 0x1e0c3be83c90e7a 0x1c7252dc2fb14b6))) (q (q (w 0x16cc52d4a6d815e 0x223644685ae94b7 0x1532537c4ad01d1 0x296c3c94a71911a) (w 0x29ce33586a894b7 0x91e2ce82471165 0x1bea459c053049d 0x29d607680f91176)) (q (w 0x1624171853f0269 0x6242954a7787ce 0x29e617183490a7e 0x29ee2c481ff0aed) (w 0xe04076803f0dad 0x1ae433784970932 0x120422f85a70d6e 0x1e0c1e48006807f)))))) (q (q (q (q (q (w 0x58c0af803f0d6f 0x14141a7835309da 0x15fc1f38a7705c6 0x14b43be87890e7a) (w 0xfe52d84bd05f6 0x13b420188a5048d 0xdcc52b84f309d6 0xd241a788d30efe)) (q (w 0x1e2439e82e30796 0x15dc02c852d0efa 0xbec52d84bd007e 0x1614539863e82bf) (w 0xdf4111800f05da 0x169c1fd83fd06e6 0x19b435a8659092e 0x199433386c30d72))) (q (q (w 0x14ac18d84410ba2 0xee42a087810352 0x117c0af82dd07a6 0x1e1c3bd843d0902) (w 0xe9429685610f12 0x296c25e84d705f6 0x296422a415f8f1e 0xd241a8853f0a56)) (q (w 0x1e0c25e83bd05c6 0x12f401f815f0aee 0x1df417d878f14b6 0xfe524873d0f12) (w 0x29920afc633059d 0x91e22f84810a5a 0x234c3bf83731445 0xb8c1e58349069e)))) (q (q (q (w 0x120421e8a5b0a5a 0x1643c4877d08be 0x37438e435385f6 0xd0c24d80c301da) (w 0x1a5c31a82cf06f2 0x169c11185850d4e 0x1b0c323866d0d6a 0xc6c22085d10cca)) (q (w 0x6c40d984170a56 0xf942a087810352 0xb741e983b907d2 0x117c123857706a6) (w 0x15843c3877b0902 0x296c25e83a50a5a 0x1e2417d803f0f1e 0x1df439e86b71492))) (q (q (w 0xbdc275403f85f6 0x13ac44284f08187 0x6ce529861681bb 0xf1c003424784f2) (w 0xbec1a1c77d0e7a 0x163c119828286a7 0x29e402b80590aee 0xbec3be873d0796)) (q (w 0x1e2425e8353087a 0x1a01fc03f14b6 0x1df439e803f0782 0x1df439e86b705f6) (w 0xf04494403f85f6 0x1e2401f853b05c6 0x9d201fc2fb0efa 0x1cf44a842fb8526))))) (q (q (q (q (w 0x3ec36b43538efa 0x126c1b3838707a7 0x1b04361866d10be 0xca4240845f0b5e) (w 0x14fe43a849687d3 0x104c3c788730efd 0xb8c1f4877d14be 0x27d21f4c7890efa)) (q (w 0xfa430bc78311be 0xfa63c4877d05c6 0x236c319c32906cd 0xfa43c2842b14be) (w 0xfa63c4877d05c6 0x1b0c07d866d1219 0xdb41c386c10dae 0x120c19483670b5e))) (q (q (w 0x1c420043878f02 0x138c09f83111406 0x18dc335867d0976 0x105c20a8321059e) (w 0x1a0c326849710ba 0x1abc34f866d0cb6 0x1b0436386c90d86 0x16bc1b982eb0906)) (q (w 0x1dec1c3877f0c7f 0xcd428587870e76 0x1e3c3c4877d05c6 0x1e0424187770f16) (w 0x1df4171861708be 0xfa42b08a490f12 0x191e19589b88c2f 0x138a32cc8751219)))) (q (q (q (w 0x17bc25d81410016 0xb3c31b866b0cfa 0x1a0c24b8417082a 0x1b1c36186af0cda) (w 0x1e1c39d877b0d82 0x5061b982eb0906 0x15841c3877f0b5e 0x1e2c3c783350a16)) (q (w 0x117c3c08483046a 0x1e0424185ae870f 0xd341b3877f0282 0x1e0c195844f08b2) (w 0xcd42858561070e 0x1e043c4877d05c6 0x8d43c5878f07d2 0x1dda0a0ca490c2e))) (q (q (w 0x1e1c39d877b0c7e 0xfa631b82ce870f 0x163a2f7c4b30ae9 0x185e2ba857d0456) (w 0x5062d881410f25 0x1df439e80ed0d39 0x5060a087928c6f 0x1cf431fc425147d)) (q (w 0x19dc334465b8efa 0x1de4515871c8cd3 0x187c24d82fb01ea 0x1b34361862d0cda) (w 0xdb422f85af0d82 0x1e1421e89e506ce 0x217418e83868d3b 0x82434e877f05d6)))))))) (q (q (q (q (q (q (q (w 0x149c0b882fb0ef2 0x7ac01f850b0ac2 0x187c3c2845f0f1e 0x1a7c32686cd0c5a) (w 0x1e2c3c085af0d92 0xbee21e89e50b62 0xde426e85451435 0x27ec24d841707f2)) (q (w 0x1a0c36086c30cda 0x292c2d786c70d5e 0xc6c5098441013a 0x1b1435c866705f6) (w 0x16c43c7845f0b5e 0x1e1c39d877b0f0a 0x1e2c3c0843d13ca 0x15d4259865b0b66))) (q (q (w 0xbee0a085870af2 0x27413f827b0ef1 0x7ac293845702e2 0x2174522864c870f) (w 0xc6c196877f05d6 0x120c2c38579070e 0x1e143c7863f0f02 0xbec3c185b30b62)) (q (w 0x1e2c01f877d0e7a 0x5060a085870af2 0xfd217dc8630cc9 0x108c52f406580ca) (w 0xfd628c8498870f 0x3a228cc32f0a41 0x18fe03d861f820a 0x3aa326c07b01d1)))) (q (q (q (w 0x6cc13b465b813a 0x5060a087928ccb 0x39c333c09d0885 0x16bc4fe84428d07) (w 0x1a7e175835e8d3b 0x102a357c2eb10b9 0x291c0a046b785ea 0x164451f80c28d73)) (q (w 0x15d43be87930b26 0xb8c194873d0afa 0x14843be87890d72 0x50601f8141097a) (w 0x130235cc25b056d 0x58c00a44c18596 0x1b0e16289f88d83 0x84a25fc11d097d))) (q (q (w 0x45c0a742138236 0xf2e16483ca829f 0x130a2c6c4d50b19 0xb1417b44c3823a) (w 0x84608d821085ef 0x6221e7c2c9079d 0x4640c641898232 0x62e08c818a831b)) (q (w 0xf32197c2c7065d 0xb241e843cd8592 0x54e08b815287a3 0x83a17cc2c505f1) (w 0x1354456420f8236 0x163e26a858e8d8b 0xcca0c7c119031d 0xb1c1984333858e))))) (q (q (q (q (w 0xc4e16383128663 0x1422283c4d10a0d 0x134c2a0450989a2 0x1b1e08c89628a83) (w 0xc920bec11102f9 0x4440bf4325857e 0x13e626484f882ff 0x161227dc4c909f5)) (q (w 0x44c0fb4585899a 0x14e6265853883ef 0xeca1dac2c10769 0x4440bd43b38582) (w 0x516087814482f7 0xbb20a1c10f0285 0x45425c42ed857a 0x12de08a84b68973))) (q (q (w 0x24c225dc1150975 0x120450946c980f2 0x218e3ba899a8e7b 0x1a300c1130c01) (w 0x23fc4d541198232 0x221615f8a0290e7 0xc42456c4811465 0x170c00043118582)) (q (w 0x17162e280008b87 0x22dec5bd0001 0x178409040018b7e 0x17862f181208b7f) (w 0x4822f1c5e50241 0x17a409045e58bce 0x179e31882ce8243 0x16ba167c635059d)))) (q (q (q (w 0x19dc2ee45af8d9a 0x177e31685de8bbb 0x18ea2f4c6b10cf5 0x1ac42f6462d8d62) (w 0x17c635885f08bdb 0x17822dec6b30b79 0x1acc2f345e18d66 0x178e35685e28bcf)) (q (w 0x20afc6ad02bd 0x1a5c2f240018d2e 0xb3e34b82ce8bcb 0xfa22e1c66b0b85) (w 0x18842ec43e98cd6 0x17de31085f68bb3 0x1712309c6210c25 0x45c00345c58c42))) (q (q (w 0x49e0938006822f 0x1a08ec11d000d 0x46c003410d821a 0x49609280068237) (w 0x1a310c749000d 0x1d9400346318ebe 0x18ee3b880068c6b 0x1a335c76d000d)) (q (w 0x1dd400346778e36 0x1a5e3b480068cf7 0x4d2003c6d5000d 0x1d2c09a40038006) (w 0x12e616184b8826b 0x12ea25bc2c3096d 0x131c25c44bb8586 0x12de26384b68973)))))) (q (q (q (q (q (w 0x1d8225dc4c70975 0xb2c25f46ad8fbe 0x130e26784c28d63 0x43208ec2cb0239) (w 0xaec310410d8e8e 0x18863ee86308577 0x18d209ac7df0269 0x1fbc31d46318fc6)) (q (w 0x18ee3f5866a8c6b 0x19ea335c7250ced 0x1f9c34b46778fe6 0x1e36e80068cf7) (w 0x46a34bc2e506c5 0xc7c34f46b380b2 0x1b36297854c8d3f 0xaca36ac0a114a9))) (q (q (w 0x14c4ec471b8522 0x1d2e0d2818a8e93 0x188a3afc2890506 0x21a4221476190e2) (w 0x285435a89110b56 0x22342a8476590e2 0x1db604e80e68ed3 0x15f23b8c3e513d9)) (q (w 0x290a3bac57707ce 0x1e343c78a0f0d22 0x21a614e85c68fbf 0x17ba446c0810239) (w 0x1d8415b45ef874a 0x243602c83ca91a7 0x15e2498c4b30af9 0x2740704951874a)))) (q (q (q (w 0x7ac1d2893092c7 0x5d60ba887a9263 0x1e343c7852f146d 0x82c040824e9337) (w 0x220e0f588829357 0x113a3b4c52f0ed1 0x23ac34049b9868a 0x279651c85aa8d03)) (q (w 0x17424f6c62b0565 0xaca4fcc52f063e 0x18ac15c49fd8ec2 0x159422142b98d7e) (w 0x16aa501c5ab0daa 0x7ac2b645658aca 0x15b650a87650d46 0x14ac3b2c1a90a81))) (q (q (w 0xff2511c5211427 0x1ac0744a2b80de 0x28de1f486889467 0x24a251fc32d08a9) (w 0x29162068453009e 0x21ea523c1051175 0x113a524c5370a6a 0x10041af83a50636)) (q (w 0x235444c88e70c9e 0x288e1968a2294a7 0x280e23180a11405 0x23d23a4c0590e91) (w 0xc7c4ff4a5581ea 0x11041ac849693ff 0x239c48888c107f6 0xd6646a8a151132))))) (q (q (q (q (w 0x14fa52bc8c1092d 0xeb41ac453f86e6 0x296603e840c86b3 0x110252dc09d01c5) (w 0x12f41d285210636 0x3e41594a658282 0xb941d2840a94e7 0x1b5a53bc85d0882)) (q (w 0x3b424d83750206 0x14e634a853894f3 0x146234ac2f309d5 0x18dc24d4a7d85ae) (w 0x1e3c1b988750c6f 0x2a0603e840e94ff 0x1df425e8a7d14c9 0x12f430b4a65887a))) (q (q (w 0x2a0e00b85b894fb 0x103a542c4bd0a41 0xce41af4a8785e6 0x242e24a898676) (w 0xed2004c35f0036 0x2a2e1fd83ff008e 0x11c1da80090ca9 0xb9c004c3fb07fe)) (q (w 0xbf4167404786e2 0x2a2c1d286530282 0x1e443bd878707f6 0xb8c1de814085cf) (w 0x24a21dac7890efa 0x12c1d9465380a6 0x14821d9c56b0ad2 0x24a2546c53b0656)))) (q (q (q (w 0x6c1924a8f878a 0x2bc229401b86be 0x11a438e84590786 0x29161e18a44864b) (w 0x1c72548c5c70d15 0xed2549c0f512fa 0xbcc2054a958656 0x22e645c8498952f)) (q (w 0x150254cc8c30931 0x14ac01f81a905ae 0x13b254dc4bd150a 0x295254ec4f1061e) (w 0x8cc2c74a558522 0x2a141a38518953f 0x8a41084519897a 0xada550c289050a))) (q (q (w 0x15c1e64aa38c46 0x1541274aa588aa 0x247a554c04f154f 0xbac1fd4aab8526) (w 0x2abe1d283fa955b 0x1152558c86d0f15 0x8241264ab38662 0x2ade2e386aa956b)) (q (w 0x126c2348a6d01c5 0x226452988c100d6 0x56c27c4a5385d6 0x15a42cf854d0aa2) (w 0x294c22984b7074a 0x3f405785e90d12 0x1bec38e875307d2 0x105420b846908ce))))))) (q (q (q (q (q (q (w 0x230424e849b0832 0x290c44c86a5126a 0x298c3c7837311aa 0x142c3c2877b0f0e) (w 0x194c0714a538f22 0x3d438e80af08a6 0x38e3c28a5301da 0x298c3c783730cb1)) (q (w 0x11cc23882e28ca7 0x19660768a9288e7 0x148429583510ec9 0x3b446f80e68ecb) (w 0x38c22c865314a7 0x17cc0be40e38f0a 0x2a3c22945f38bc6 0x11a438e8653815e))) (q (q (w 0xdcc44c88c10936 0x392536ca630f1e 0x29b446f80ed06a6 0x2a3e43a849a94db) (w 0x1164531878f06e6 0x1e14071878114da 0x1d4a071c7850cb2 0xce4320c01b0c82)) (q (w 0xdcc357841705d6 0x38c3c14a6d87b2 0x28de51b84f881c7 0x56c184846508ce) (w 0x15342a8849b093a 0x290c44c89351182 0x192632485509527 0xdcc55cc52f1525)))) (q (q (q (w 0x1e1c26b85b10f1e 0x2aee3c687930ef6 0x39a55ec59f0a21 0x2af42b44abf81fe) (w 0x114c22a83a50636 0x2af6234871d015e 0x126c1b98a630f1d 0x1a9434788c1157a)) (q (w 0x12d446a8a151132 0x1e343c18abb0f16 0xa6433a849a9577 0x2aec3c8467588d2) (w 0x1e3a071c0e30f0a 0x2b061b98abb8b62 0x38a561c0af1495 0x38e3c287830cb2))) (q (q (w 0x84a562c14f09d9 0x2b1e1298251044e 0x2304529ca530935 0x11643c98ac11132) (w 0x38e3c1878501c6 0x1482189c3e30625 0x10941714ac18a76 0x140c275442f885e)) (q (w 0x1a5628186949593 0x2b2e2328415092d 0x2b36275830d0185 0x10de21b843505c5) (w 0x18e427b81d90b8d 0x2894510854d0aa2 0x288639d877b0f0e 0xaca552caa5089d))))) (q (q (q (q (w 0x56c51b4acf8526 0x15342a88309146f 0x2ce059845295a3 0xea569c2930569) (w 0x15242d64ad5804e 0x16fc2f8817a95af 0x2354352856895b3 0x2b7627984ea95b7)) (q (w 0x38e3c985b301c5 0x19b43348a790d05 0x106437d88711132 0x117c3c883ad06b2) (w 0x94a1acc78501c6 0x16c453f4683840e 0x1e4c1ac878114f3 0x16cc3c280e308be))) (q (q (w 0x1a3450740e38f26 0x29fe29f8aba86b3 0x258a56fc29311e9 0xeb45564ae181da) (w 0x1e4c22f8a7e955b 0x1b2e3658aac95c7 0xc3456684030281 0x2ab63be886d097a)) (q (w 0x2b3610481850501 0x2a562818a951535 0x29da572c3c90af9 0x13e253bc90f1196) (w 0x113a166c585059a 0x1272573c3510692 0xd341714ae981f2 0x1bec20c8ae895d7)))) (q (q (q (w 0x8241414ae984d2 0x104c571878495db 0x1e4c1928a7e95c7 0x2b8c3c184130f0a) (w 0x12cc290432581c6 0xfec32e868509ba 0xcac542878b05d6 0x50401f83b5074a)) (q (w 0xdcc366403f8f06 0xbac5578574876b 0x1e3c27e878b097e 0x226434c865f076a) (w 0x165c01f878d10e2 0x1e4c3be84f3062e 0x38c57184130f0a 0x2201fc3250f02))) (q (q (w 0x14fc327865f08ca 0x261b982eb1132 0x1e142b0873b0ef6 0x2ab43c58ae30826) (w 0x1e041ab80e3007e 0xfe3c98abb064a 0x15442338047146d 0xed4004853f1596)) (q (w 0x1a6433683730a5e 0x226432f864f10e2 0xfc3c68abb008f 0x1e1c57183250f02) (w 0x38c2b0873b0ef6 0xfe20987850f26 0x15343c6852d14c9 0x1a643348373076a)))))) (q (q (q (q (q (w 0x13f443888990f1e 0x38c3c9835709e6 0x1e4a192c78508be 0x1e043c2845f14f2) (w 0x105418e83e8897f 0xe941fd8441082e 0x142c25d85750cfa 0x18ba2cbc4b30ac2)) (q (w 0xdc41b780170016 0x1a7c39e83a7075e 0x193c22f831f13fe 0x165a1d3c8990cd2) (w 0x13841d3878d0b22 0x19a44d882eb09ba 0x226446a878b0cbe 0x1dec3c384f3064a))) (q (q (w 0x117c3c980e30e76 0x83c4a843258f0a 0x27405580ad0886 0x1bec38e826b01ce) (w 0x2ba420c80ed01ea 0x1e3c1b9853f0936 0x1e4c071859d0b62 0x21c4336803f0f0a)) (q (w 0x154a1d3c8990cd2 0x105c52482ad09ee 0x14fc14d849b1596 0x1e2c2d8878f06e6) (w 0x1cec3bd878714ca 0x19b4071879306ae 0x16ac44c86690d32 0xe9c2bf85a70a5a)))) (q (q (q (w 0x117c43886b5064a 0x14bc55d43af8f0a 0x15fc2d383af0f1a 0x1e4c43886b5074e) (w 0x12fc192878508be 0xb941758ab0864b 0x1e141b98a52874f 0x21c433683250f06)) (q (w 0x221d7c7931576 0x1e3454a878b14da 0x1dec3c38543076a 0x1a643c285610e76) (w 0x1e0444c864f10e2 0x1e4c1d78459148a 0xfc07183250f06 0x263c98abb09e6))) (q (q (w 0xb9c321841702bd 0x1e1c28583a70036 0x28820afc5610ef6 0x14bc0238ad10922) (w 0x1e1c1b9815f0f1a 0x188c2b0873b0ef6 0x193c43886b50d32 0x119c23288990cbe)) (q (w 0x116452287810f0a 0x38c1928783075e 0x1e4c55d8009007e 0xfe05a80e68013) (w 0x11e07680f50e3a 0x38e2ba890d0aed 0x220afc4bd0d29 0x280a004c7930b66))))) (q (q (q (q (w 0xb7455242e78532 0xd9a192ca230eca 0x258c22143a7865a 0x3b432f866907fa) (w 0x124617a84ea875f 0x27ea25fc0210645 0xebe1d68899075e 0x165e2098a751159)) (q (w 0x104c2cb83af0f01 0x19644fd43af8f22 0x1e1420983af0f06 0x165e0d48188875f) (w 0xd4e17a8353081d 0xdaa317c4191455 0x144141464389ca 0x24a41d2809d081a))) (q (q (w 0x168418d856d088a 0xad429087790516 0x14bc2a4878d15a6 0xdf41bc8a1b0a5a) (w 0x2444315866d0936 0x28542d788ad10e2 0x29d41a9878b0982 0x1dfc39d877b0f0e)) (q (w 0x1e3c1d787850012 0xd4e3c187910b62 0x243bf8a171401 0xe6449443af875a) (w 0x3ec38e86d70733 0x9542ce456d81ea 0x27452546598afe 0x244433684430936)))) (q (q (q (w 0xeba32eca1510e2 0x1e041d6865d06da 0x1e443c2878306a6 0xebe1b68a8e86a7) (w 0x1dfa192c32d0649 0x175232ec009074e 0xa4c14e8779008e 0x1e344cd852f10e2)) (q (w 0xebc32e40478f1e 0x16c41a980470ada 0x11cc22a40478f0a 0xfec00782ec86a7) (w 0xdb431b400f87fa 0xebe1948ac085db 0x1e4a2b6c5e70c79 0x76c2e34047808e))) (q (q (w 0x85c30045d583b2 0x18de17781408c03 0x24a40a083c105c5 0x18f63c4877d05e2) (w 0x3d41ccc3990e39 0x125c1c086d70932 0x19763c288750f1e 0x171c34586ab0599)) (q (w 0x15342a8815b0332 0x1aa42c242cd8446 0xcb454d468b87d2 0x226433484448d2b) (w 0x88c1bc868a8d53 0x245a166c5a7059a 0x29ac0a042ed85da 0x1e0c31e886d0a06))))))))) (q (q (q (q (q (q (q (q (w 0x2a6c34a831b0652 0x1a6435a82cc8c7b 0x1e34297899b10e2 0x1cec3bd87870c7a) (w 0x105c26b878f0ac2 0x21d41768781082a 0xb36004877f0f26 0x1a2a176cab70b09)) (q (w 0x103231ec22307b6 0x15d234ac3c7010a 0x18f42d346cd8b0e 0x18dc205463d8b5a) (w 0x243bf87810686 0xd0e32e8413008e 0xc6c1968a010f05 0x137417283f906c6))) (q (q (w 0xfa42a2867d0976 0x1e1c1b683790c7a 0x105420b850b0ef6 0x17c03a809487f3) (w 0x3b400980f50e3a 0x2192009c0fb0dae 0xf0450082e30636 0x24a40098141074a)) (q (w 0x3ec36b87890efa 0x50204ac0090efe 0x1e0c49483c90026 0x26c41fc849b012a) (w 0x158443888d50d6a 0x1dfc3c584130f1e 0xd0c20c86fb0012 0x11c32e82cd10ea)))) (q (q (q (w 0x6642f240138f0a 0x15342a886a709ee 0xf6c11183790b0a 0x1ad451285a70c7a) (w 0x14bc438899b0d32 0xb343c580130f1a 0x1e1439d877b0f0e 0x19743c780470ac2)) (q (w 0x11e19488648027 0xd8a04ac40306c5 0xe144b541418652 0xb361e3840c8447) (w 0x19e2009ca630025 0xc34443434390ce 0xb5c16e843887f3 0x169e14985aa8873))) (q (q (w 0x271a31bc20d0511 0x289425f465d868e 0x1f7c34789350a26 0x1e1c25a8a151486) (w 0x1e3c29780090ef6 0x116432944bf8f1a 0x117c3c184690e3a 0x114a329c7850026)) (q (w 0xe0454946fb877e 0x1e1c3c784bf0a5e 0x39a25fc78d0ef6 0x3841fe473b81fa) (w 0x226436b865f01fe 0x298c3c180af097e 0x114c1d286530f02 0x11640578455065a))))) (q (q (q (q (w 0x1e44004877f0f06 0x119423384690e3a 0x3863c2801308be 0x285434786a31579) (w 0x1154196878d096a 0x1164234871d015e 0x1e14009845f0f06 0x1e3a25fc0090efe)) (q (w 0x123c3c985b11572 0xcb43c684bf01c2 0x1e1c3c880af08aa 0x11a438e84590ef6) (w 0x1e14009845f0f06 0x2ca004c0090efe 0x2449480e18792 0x117c23487830e3a))) (q (q (w 0x2600984590f0a 0xbd420780530d6d 0x15c0278a10897f 0x13ac18b80dc8ca7) (w 0x1de61788ac88daf 0xff23bdc34f05c5 0x10c4540477d875a 0x1e0c23083988eff)) (q (w 0x241e987850026 0xeb41fd40138f0a 0x3d4517871c8733 0xf4c3c280090026) (w 0x2653480090f0a 0x392009c8a50505 0x244c20043d38102 0x173413c471d8882)))) (q (q (q (w 0x25604a844e8f0f 0x144a3c4c31b0d5d 0x284221478b82e2 0x1e3e02981168f1b) (w 0x5fa3c9c4690935 0x2b7a3efc5bf0be2 0x10402e486588be 0x66c04783dd043e)) (q (w 0x324063844302b2 0x177c46582b3056a 0xa4433c866d0c56 0x85c10d88c88083) (w 0x1e7430183ad03ee 0xe941ea8a59059e 0x1114221804b066e 0x1e5c30a88cb04ee))) (q (q (w 0x12e18284130f46 0x66c19f83dd0bd5 0x17606480c702b2 0x188c2ed82b3056a) (w 0x1cfc3cb80a10096 0x1d02025c3050f46 0x11a41fa408f8156 0x7de0c382888337)) (q (w 0x86e22f88c515a5 0x1d0210fc4bd0a55 0xa642d642cf809e 0xfd60b881c687bb) (w 0x17ae3bb85df84f2 0x1ebc2d887ab03aa 0xa440e6809d0b9e 0x3a407f871f0f2a)))))) (q (q (q (q (q (w 0x16b2301c6d9059e 0x16c43d5854908d2 0x1e5414888a70f42 0xb3c07480ff0e3e) (w 0x1afe30186bf0db2 0x1d023bbc44d06d5 0x1afc3d748678172 0x2dc30186790f26)) (q (w 0x219c3cf84810e82 0x1c7c45387a101da 0x1b6416780e901fe 0x1064206879c8c07) (w 0x12042318a550826 0x2dc02b879f0f2a 0x1bf445387a10172 0x3a407f871f0206))) (q (q (w 0x1d0430186d9059e 0x1204433879e859f 0x74c2e785ea8c07 0x126452a8679039a) (w 0x10424d45eb8522 0x118c14885eb0096 0x1c7c085879f0f2a 0x1cfc05580b9016e)) (q (w 0xb3c01a809d0f46 0x12e3a08603091a 0x12e025889d0e81 0x1e842f5c5b30f5d) (w 0x3cc38f404b8096 0x12e167804b011e 0x120c3ce80830e81 0x117c451879e811f)))) (q (q (q (w 0x14c2f587a108b2 0x1e72167c04b01d6 0x1d404186fd0832 0x12c04780ea8c07) (w 0x27ea047c5eb0f42 0x3b40758603059e 0x1e84047804b01ce 0x172c4d7408f8bd6)) (q (w 0x23e0478740859f 0xa6c15982210b55 0x73c0e885be8b97 0x180e45a8ad28bd7) (w 0x1afe23b847505c5 0x1e4e0e781d10241 0xa22433c0bb08ad 0x2b7243ac2850452))) (q (q (w 0xf8c2ba48c58966 0x79c0e3490d87da 0x245e0c382849227 0x3aa4b1c4bd1219) (w 0x266e05c896b80ea 0x271e4c581530395 0x1b1e0e486c70395 0x280e22a8057089d)) (q (w 0x13b250dc1e70391 0x4040734a218292 0xcca51bc0ad1457 0x2dc3a04a45868a) (w 0x148c1a4832e94a7 0xa0a531c52b14ab 0x2c406b4a65841a 0x5940a9406180c2))))) (q (q (q (q (w 0x2a1425e8a1294d7 0x80c2c485769427 0x17be2f78a0e94db 0x29d614280550501) (w 0x26ba49ec0a11279 0xbc41714a79839a 0x20d4219870a94ff 0x4dc0e54a8184b6)) (q (w 0x4dc0e681c49527 0x100e2018886838b 0x154254ac38b06c5 0x1e3c2074a9b8a5a) (w 0xfac2294aa58816 0x71c0e68ad2955b 0x2ab655682e2955f 0x180a558c0831381))) (q (q (w 0x72c0e681710522 0x1c2a301c0ed0392 0x2ac44c74ab784b6 0x2ae64ad8979131f) (w 0xa9a4c2c25b1309 0x6ae0d58abb8452 0x1d6a55ec2911309 0x2b064ad89791562)) (q (w 0x20c2564c0750eb5 0x1454085852f03ce 0x115c229831b01a2 0x2b44029875a95a3) (w 0x20bc12181370392 0x7dc302868d02e2 0x7ac31182890506 0x3b412d89850566)))) (q (q (q (w 0x3ac564870b00d6 0x1d6a564c7bb0176 0x3ac564808f0102 0x1d6a564c7bb0176) (w 0x26543ad4ad18106 0x2b7e56880eb15bb 0x46a564cac91142 0x2ba61418ae380a2)) (q (w 0x2b7c45080bb01d6 0x1eec3ec8ac90516 0x2b7e47282b69593 0x2b265648add01cd) (w 0x115c22a83e515d5 0xdac1b3830b15bb 0xdc2ae893a95d7 0xa64303455d86d2))) (q (q (w 0x11cc1f8872d0af2 0x15740e3817108a6 0x1ac3ec882b05b2 0x13c073805300a2) (w 0x1b1c09b80810f42 0x9c43ad808312f6 0x6322aecac11592 0x1b1c4e381530252)) (q (w 0x14bc149894c8c0f 0x13ac259845308b2 0xb8c18a838b1062 0x1f6441583690aba) (w 0xc9c18d804f00a6 0x20c4bd8607105e 0x2b24138875b0102 0x16c441a438b9582))))))) (q (q (q (q (q (q (w 0x14540b88aae8abb 0x188c2ae88310a5e 0x91430586050d22 0xb8c4f7883303e6) (w 0x181c1c582f109d2 0xc9c41786c7026e 0x1f64415831b12f6 0x2043d0808300d6)) (q (w 0x1d6c02780e701da 0x115c5608ac904e2 0xe2e3ad804f00a6 0x15f42ba822b041d) (w 0xe2c4b080ea8abb 0x182e134824e8717 0x20d249dc653017d 0x15c127840d0b36))) (q (q (w 0x24ec30380bf00aa 0x22840758ac904e2 0x1d6a05fcac10716 0x2fe07580bf0156) (w 0x24ee1b58a4506d1 0xda4189c313081d 0x10962128834929b 0x11c08584331069)) (q (w 0x2fc074842505c6 0x1044177840d0156 0x1f64415811700ae 0xe2c4508ac101d6) (w 0x2ac301872c817f 0x3a404e80bf0eb6 0x16a205fcac901d6 0x188c56744258a66)))) (q (q (q (w 0x239647282b2948b 0x2fa557c29104b6 0x2fe1c588a115a2 0x24221c5c98f12b5) (w 0xc3417c49098106 0xf144adc411081a 0x2b061e1857c931f 0xf0c2ba822b0af9)) (q (w 0x2b24107857c9593 0x1a6c4d34ac98786 0x2ab64fa8aac8d37 0x2bbe0ee82cf15a5) (w 0x2bc615b81cd038d 0x22fa579c14d04a1 0x2bde0438af58102 0x2be607580bf0906))) (q (q (w 0x1eda472c96511c9 0x2bee14582930506 0x16ac40885630a2d 0x11640b881870636) (w 0x23ac4c3828908ae 0x188c31287b70d1a 0x2bec4c282b303e6 0x1ac07380ed12da)) (q (w 0x14c0288af90f3a 0x3ac45f80750e0e 0x261605f8483102a 0x11644b68afb1191) (w 0x26142bc84530afe 0x22fc028805300ea 0x3ac05f84830f3a 0x232657c80e701da))))) (q (q (q (q (w 0x25b608c81170395 0x2ae44e888c91562 0x232405c896c9193 0x218a464cab913a2) (w 0x271c4c2c24f0b36 0x15c206865300aa 0x232424188070eae 0x2ae407580bf0902)) (q (w 0xb740978ad495f3 0x5b421d826f0216 0x93c0a3859b0126 0x218e217886282db) (w 0x6fc0b686070652 0x3a44e8860315f2 0x15447e87b9013a 0xd84055872b0ca6))) (q (q (w 0x15c206841105de 0x2ae4075881d0eae 0x120c24088c9100e 0xd3c431416d817e) (w 0xd3e40e84c10a42 0x15e41f685930b1d 0x181c0a9812b069e 0xbd41b388fd13a2)) (q (w 0x1d5c02b805506d6 0x1cac2068603130a 0x1d5c055805500ae 0x23f43dc809d01d2) (w 0x120c0b6880701d6 0x2ae405f84811192 0xd3e12d8ade82db 0x5b41b0c0830ead)))) (q (q (q (w 0x120c24088c9100e 0xd8407440bf817e 0x5940a7416d9142 0x1c220a7c4eb09e2) (w 0x12043ad460381f2 0x20c074416d82da 0x5b6450816d0c0f 0x21aa431ca810f41)) (q (w 0x2584073486b81ee 0x165c29048c982da 0x20c07245978a56 0x2a0604186f8930b) (w 0xbd42784ad58e0e 0x232424188be95bf 0x1d140788aae95f3 0x39c4be80bb0cd6))) (q (q (w 0x13c4557c631027a 0x2bee08b811d0e82 0x1ac57d82f5155d 0x1d04241807d15aa) (w 0x2ae44e88929010e 0x5b405f80e915f2 0x5b60b689e11192 0x14aa464c2f5029d)) (q (w 0x138c25a867b065a 0xa4413b861b0d0a 0x278609e81f3023a 0x18c23bbc7770821) (w 0x1ddc17282f513c2 0x23ec3a08ac90c6a 0x19ac08e87450232 0x2ec05780b911be)))))) (q (q (q (q (q (w 0x93a3bbc8ff013a 0x54409581610426 0x7543c24151958e 0x1ddc47949e1817e) (w 0x2abe05f816d01be 0x15fc27186810b55 0x1a062be85790966 0x1c2c063808d047d)) (q (w 0x186421985dd0b92 0x1b5448288350c3a 0xa64340883303e6 0x103404e80ed08c6) (w 0x5b406f841105ca 0x2fc3c2813d1032 0x27644cb872d0f42 0x2360b680df017e))) (q (q (w 0x684183815d10f5 0x16b411283e1067e 0x32424f823f0b56 0x172435a84e1018e) (w 0x185434285dd1182 0x9dc30d861d0c32 0xa64340882503e6 0x5b404e80ed08d2)) (q (w 0x4f43e987551036 0x1e7c05f84810f06 0x104c04684810e56 0x2764208840d05ca) (w 0x2ac02a8057132e 0x1ddc5578653132a 0x2360b680df017e 0xc6c063c52d0a4d)))) (q (q (q (w 0x68604680ea8193 0x42a112c5f10b7d 0x7541a7433f8182 0xd341d143e1827a) (w 0x127e454808e8747 0x17fc0de4619811a 0x24a41f086f88c37 0x2fc035808300fa)) (q (w 0x186630c816d01da 0x3aa329c1f3047d 0x20da30cc08d0c32 0x124626784d10922) (w 0x1a0617a811d029d 0x2ac405f88a90c62 0x1ae236ac08d0c32 0x20c47946b983aa))) (q (q (w 0x28423bbc6d50eab 0x26cc1b487770626 0x124436a899705ea 0x253450843138c32) (w 0x100a248c2f51366 0x17e40de440387c6 0xb0c263895e8bf3 0x6863aa81a08c33)) (q (w 0xa4c472813d1251 0x18ec14485b10e8a 0x1a0457181190c62 0x3ac558806b00fa) (w 0x684454808f1332 0x5b4076808d0626 0xc3c207408d817e 0xb437241a1862e))))) (q (q (q (q (w 0x236046838a861f 0x2ab2189c1b10a81 0x23fc208840d05e6 0x1a0621d840c8717) (w 0x236236ac1d315a5 0x26023aac08d017e 0xdb42a847778172 0x2baa46cc52d0f0b)) (q (w 0x2034472c97912f6 0x23445080bb0fa2 0x241657a80ea91e7 0xa0c494c051117d) (w 0x253605d80eb0e96 0x3ac4a689290511 0x1a6c4d749298176 0x23cc05f89288d37))) (q (q (w 0x23ce04688a10906 0xd9a494c381135d 0x23664bd852711b2 0x9e40b881791022) (w 0x188c3138615126a 0x2bc3948291056a 0x22844bc80ed013a 0x120c0ea88f311f2)) (q (w 0x2536046816d0eaa 0x239604688e51141 0x1240f685310c31 0x145c0058139002e) (w 0x6f413c82750a2a 0x188c43786150d1a 0x24143ce8293056a 0x25e40768aeb0636)))) (q (q (q (w 0x20440bc87511142 0x20343e8894d11ca 0x120c0ea88f311f2 0x14c6046816d0eaa) (w 0xcc0548035067d 0x403d85d30bae 0x258457540338b7a 0x20ac04688a112f2)) (q (w 0x14bc417897b0fb2 0x1a2a01ac531011a 0x47c12c81390ca6 0xc1c1f4868909f2) (w 0x15442a783df0676 0x135c01a85ad0b52 0x181441487d70eaa 0x24d431288eb0c46))) (q (q (w 0x3b44f082b50c4e 0xd6298829302da 0x5e4417896111c9 0x1d5404688a1037a) (w 0x188c43787d91056 0x3b429889e1056a 0x20b208fc29302da 0x1d5408f813d006a)) (q (w 0xd629887a10a62 0x274024803301d5 0x6f413c80170016 0x228421e88d704ea) (w 0x1d643eb8755011a 0x188c30a886f006a 0x3b429889e1056a 0x20ba019c29302da)))))))) (q (q (q (q (q (q (q (w 0xcc0b8817911b2 0x3b415a8627126a 0x1d54046897902da 0xce149853113c2) (w 0xd61288ae30499 0x2b8c05d874b0511 0x20ac3ec88e5017e 0x23e405d80eb0a62)) (q (w 0x2ba404688a10066 0xcc47c80bb01d6 0x23445085310fb2 0x204c24188308067) (w 0x20b2019c033011a 0x120c41a40bf827a 0x16c440b80330b62 0x15e2019c033011a))) (q (q (w 0x16c440b408d80a6 0x5b627e84ec823f 0xcfe0f6829504e9 0x121c01985b3104d) (w 0x93c02a80ea8a63 0x2af22e9c0810b7b 0x16d4019461983e6 0x1d561c883668e97)) (q (w 0xd2629183490a55 0x2286400802d0ddd 0x1cb205fc0bf0f41 0xcac4da48d7853e) (w 0x239629e852291b3 0xd2429183130509 0x23ce4c985ae8627 0x192442e48f98526)))) (q (q (q (w 0x14ac291831b0a5a 0x2ec144464986e6 0x257e05c8878929b 0x4d408c81170385) (w 0xf941e749798006 0xae44d3497b8892 0xae614f80f308c6 0x26062bb87750d89)) (q (w 0x264e03a80b701d5 0x3a24cac05504a5 0xa124cbca590126 0x2a7417b49b59312) (w 0x284625e84f093c3 0xa02556c4bd09d9 0xb942784aaf845a 0x72c0c186c69573))) (q (q (w 0x26d60c089b4957b 0x2002557c227155d 0x1d6a57ac3750702 0x265a57cc7bb016e) (w 0xb43da499780f6 0x2bf618f835e95f7 0x261257fc0ab1309 0x27d41984985816e)) (q (w 0x2dc4b7445788ae 0x266455881189603 0x21c47d4b038176 0xeee1dd82e2960b) (w 0x1caa583cae301d5 0x298a584c45f08d2 0x61c2954a63830e 0x25462bf89509617))))) (q (q (q (q (w 0x11fa4c1c98308ad 0x24da586c2d705b2 0xe6c17149379612 0x60c4724397872e) (w 0xe7e16e839e8737 0x1112587c3730935 0x14bc5384b11863e 0x1234019886494e3)) (q (w 0xc5c186886c90cb 0x2c4e28284ec862f 0x60c58ac5091589 0x5ac0e44b178252) (w 0xc4a58cc14909da 0x96c4694b1b8b62 0x21f452148d381f2 0xeb438e487d896a))) (q (q (w 0x1aa605086a88e3b 0x20d258ec3150a11 0xf4a58fc7190832 0x45a4cac081132a) (w 0x2c7c40b4b218172 0x1c1420c87f4963f 0x2c9647d88be9647 0x2c9e41784190e25)) (q (w 0x84a594c6b10af9 0x2cae128824d00a2 0x2cb60b581650391 0x2cbe16b833310c1) (w 0x2cc608b89d10e9d 0x2cce22c8453126d 0x2cd63d583730f35 0x130a031c0630135)))) (q (q (q (w 0xb243c7409b8596 0x1e3e02b897a8987 0x18232ec2c90cb9 0xc08d40618542) (w 0x1df6243877c92f7 0x1a7a359c2c90d65 0x120c565469f8912 0x241645489049597)) (q (w 0x1a2a30bc92d0c2d 0x1224365468b899a 0x2b764cc8adc8d97 0x100a30cc0ef0c31) (w 0x2e44c144038592 0x29262658a489307 0x148210dc4810435 0x4d44bd4b37865e))) (q (q (w 0x18be241862e92f7 0x2c3a1ccc4870731 0x121429f4b0f890a 0x14fe24489fe890b) (w 0x1c7215cc1dd0571 0x2840204487890e 0x1c76148891e8083 0x15da4ffc44b0665)) (q (w 0x114a2c7c7750b1e 0xbdc4364b3988b2 0x2cf61968aea9677 0x2cfe36883750e4d) (w 0x3aa5a0c2eb09c1 0xd141974b4380ae 0xbe617c840e968b 0x94a5a3c0ab07a5)))))) (q (q (q (q (q (w 0x18225a4c0810416 0x1422304c93b165e 0xf4a597c4ed153a 0x392553c081154e) (w 0x6242914b4b80f6 0x2a4654884f8969b 0x25b201ac1170069 0xddc3fc4b4f8102)) (q (w 0xd242a04b518dca 0xc4b64b538a46 0x2d5e04089c096ab 0x2d6642280030ced) (w 0x16f24f0c9e109e1 0x16f64e88035169e 0x23fa54dc9351535 0x145a5adc8bf15ee))) (q (q (w 0x6044574b5d863e 0x2d860c181c296bf 0x93a5b1c04f0505 0x8244c0407f80fe) (w 0x15a61d685689303 0x2d9626780030239 0x45a5b3c1fb12f5 0x16325b4c1350006)) (q (w 0x65456c43e787ce 0xf0c2ba458d8042 0x2db605a845496d7 0xa225b7c29f134d) (w 0x175431c4b71809e 0x23fc18689ba96e7 0xa024ddc40d0822 0x6b42914b75840e)))) (q (q (q (w 0x51c0e44b7796a6 0x2dee042824e96f3 0x16aa59cc3a51671 0x1ad44a8c44312a2) (w 0x2df644c88710cd2 0x9025bfc08715e5 0x112c4de4b8183e6 0x26ea225c3670066)) (q (w 0x1c3c1a3865d15aa 0x197456a89ac8cbb 0x112c4f3853106ce 0x112e01984a50066) (w 0x26fa252c4a50065 0x122c38389dd0892 0x103a32ec44b0e0a 0x11b44e1865d15aa))) (q (q (w 0x1c0c019870f13ba 0x112c382848b0e0e 0x197456a840c8cbb 0x122c23687071386) (w 0xcc225870513ba 0x1be2225c7030e1e 0x60453a446d8102 0x26fe00181188cbb)) (q (w 0x9324eec02d0e9d 0x2bec36d41fd83fa 0x1d6c230875693cf 0xc3ad4ad58cd6) (w 0xc3184afb9056 0xc6c28a4837906e 0x186e30d85ae9707 0x2e163d7813d1099))))) (q (q (q (q (w 0xf0c4fa89bb08a5 0x2e26571840c970f 0x28725c5c1871315 0x1fe25c6c9810b2a) (w 0xfb4362430f861e 0x2e3e0b881bc87db 0x149a5c8c1d50569 0x15645bb4b938656)) (q (w 0x7c412245598a46 0x9dc00e817c972b 0x234127417d84ea 0x2b8c0464b978416) (w 0x2e6603c8118811b 0x3a25cdc0810069 0xb5430b4b9d80ea 0x15e25cfc2cb0592))) (q (q (w 0x238c35c4ba18412 0x4bc4e248e384b6 0x1e1e3c38444938b 0x1fd25d1c03310e1) (w 0x23e43db4ba586ce 0x20425d3c1eb0412 0x12cc296850d0a42 0xdcc5d2450d8636)) (q (w 0x21bc34c855106da 0x16541268137037a 0xcc2598ba70aee 0x204c0ea85b31012) (w 0x21be286831b0b62 0x5c4287852b1021 0x288a287c31b0966 0x186a319c7f50c66)))) (q (q (q (w 0x143c437879d027a 0x204c0ea85b30066 0xdcc319486f8b62 0x186a319c81306da) (w 0x16c4019881303aa 0x2e963ce813d0b66 0x1eda5d3c0ed0c99 0x11941f44ba992fe)) (q (w 0x2eb619688069757 0x71a434c29b10d1 0x1edc5d7c1870ab2 0x227445f4bb18526) (w 0x24cc45f4bb381da 0x5fa5dac7071267 0x289c394417f8032 0x2ee60b88514976f))) (q (q (w 0x71c1b381711705 0x2eee2ea86aa9707 0x2eda5c1cb830fe9 0xadc5dbc0ed01ea) (w 0x2efe1068ae4977b 0x2ef64558bbd0f6d 0x16ba5c1c36d1705 0x18ac40b85b30066)) (q (w 0x5fe0bf81bc9783 0x154c2a884db0a6e 0x2f165d98ad29787 0x97c12e83ab1491) (w 0x24cc40387071402 0x154c286863306fa 0x20243a887cf0a9e 0x1a6440a84b304aa))))))) (q (q (q (q (q (q (w 0xcc2d8881310e2 0x2eb2383c8170b66 0x2743fa89338e7a 0x143c2958b1b0c92) (w 0x136426d81bd02e2 0x1e0440985b31012 0x12cc40b85b1175e 0x148c0b88ba489b7)) (q (w 0x136c2a787070a5a 0x16bc44c85ff0cd2 0x16cc01988710d32 0x16c45d787811026) (w 0x2e92287c4b3102e 0x148c1d2817113ee 0x153c403852d1402 0x19a45e184db0c66))) (q (q (w 0x16bc44c86990bfe 0x1e04437881310e2 0x12ec33f85f7175e 0x2f143db850f0ac2) (w 0x2ef425985b10066 0x205c2d988091782 0x2b5c54744db9022 0x192643886b50a1f)) (q (w 0xc0447c81ef1491 0x1434291885d02e2 0x12cc3a887cf0a5a 0xcc52188c71012) (w 0x205c2d888130b66 0x289426c864083df 0xc943fa81ef0a9a 0x24d440587cf102a)))) (q (q (q (w 0x204c0198a43118e 0x202440888070c66 0x12cc40b85b10b66 0x175410b817c83df) (w 0x158425d867f0bee 0x201c319887703de 0x192422f846708ca 0x1d4440585af0b9e)) (q (w 0x1edc0ed81d90066 0x2ecc5e082b3175e 0x1e045d885b31012 0x16c440984db03aa) (w 0x7be2598811102e 0xa4c5698493134d 0x1a644d786b50c46 0x18f415588ac864b))) (q (q (w 0x1366297845f134e 0x13644038bbf117d 0x28941bc83250f6e 0x1a6435a8bbd135e) (w 0x202c3e788710c46 0x16cc40480330966 0x205c2d888130a5e 0x13660f784b5102a)) (q (w 0x119c23282210d15 0x14bc4d385a90566 0x119c232863889b7 0xde41ed868a8a1b) (w 0x14345478a3b13f6 0x289426d829b0baa 0x21c431186990d6a 0x2eec2c244db8a5e))))) (q (q (q (q (w 0x2ecc26d46338442 0x1f3c0f784b509b2 0x202401987511016 0x205c2d888130b66) (w 0x13660b88b5283df 0x16cc40b44db8322 0x21be2618ab48e0f 0x1d8256bc4671755)) (q (w 0x2d1c45f4ba58066 0x1c1c5d28bc49757 0x2eae5d5879c974b 0x2e8a5d2cba50f6d) (w 0x2ed43ce4bad8e0e 0xa742e3825904be 0x2ef412a82b50536 0x2ed65db87511016))) (q (q (w 0x1c1c4048ba51782 0x2e960f784b70cfe 0x204c5d781d50f01 0x85c0d9817c975f) (w 0x7642ea8bb30566 0x16c4019881303aa 0x17dc3a8880b0b66 0x19fc40b81b38526)) (q (w 0x2f045d281ef096e 0x1edc08f8bae9777 0x2e9440884b31776 0x2ebe2b08b2a974b) (w 0x2e8a5d5cbab0e51 0xc944044ba38b66 0x205c5ddc5b31746 0xc2443b4bc3974a)))) (q (q (q (w 0x1754286837d14e2 0x269c2d482b30442 0xcc40486b51766 0x202c3e785b31746) (w 0x205c5e3c52f0ea2 0x2f045d288131786 0x2eaa5e1c7b70526 0x2f0a5d5c0ed01ea)) (q (w 0x2f1c15a4bc3823e 0x16c44048813176e 0x2e9440b8bc98b66 0x2a425e5cbc31782) (w 0x26bc2a7837d02ba 0x14bc3a8880b177a 0x2c3c5c1849a979b 0x117c5b688069707))) (q (q (w 0x145418d8b8308b2 0x7543c081c702e2 0x290c3488bcd039a 0x19b434c8bb70a5e) (w 0x2e8c01988091026 0x5125c1c5b30b62 0x2882005c1bd0016 0x2e0c40b41458a02)) (q (w 0xa6c14f829d0e52 0x7bc5e08bc31796 0x340a141ef974a 0x6f426d817e801b) (w 0xcc5d8891e8287 0x144a26dc5b31766 0x153c34c868d1116 0x222e45b814d09e6)))))) (q (q (q (q (q (w 0x119c23283730645 0x26bc512802108be 0x24d45078513134e 0x1894313868d11d6) (w 0x14bc1498ad3064a 0x13dc0108ad88647 0x283c289829b053a 0x1a6434882b50a9e)) (q (w 0x14bc4388a430c46 0x14bc445880f0646 0x20245d984db1022 0x202c3e785b30066) (w 0x205c0da81ef0ea2 0x96412b858c8043 0x2ef415a8a0f0a26 0x21c452186230d22))) (q (q (w 0x14bc0f787511016 0x2ecc26d88111776 0x6d42d980331012 0x8601088170f3a) (w 0x7ac191c56b1029 0x9542d0824d156a 0x6f45de82b5026e 0x21c42fe86a30c46)) (q (w 0x1edc0f78a43142a 0x20245d580331556 0x14b42918171046a 0x27ea192c5b30f02) (w 0x2b5c1f482610836 0xa742f081210c22 0xc1c1bc815d0536 0x153c2a88bbd056a)))) (q (q (q (w 0x290c43889350c46 0xcc3a8880b0f9e 0x136e2d988091756 0x201a192c235064a) (w 0xc6c04e80b50e7a 0x16cc404852b1636 0x8419288168c23 0x2edc5e287b6864b)) (q (w 0xcc4388623056a 0x2e3c5a9488b9012 0x2b142768129026e 0x222e2d9888a95b3) (w 0x17042d08a6d0645 0x2b6427985050a9e 0x4f411b8185101e 0x244435181430c22))) (q (q (w 0x7bc2d78a150bfe 0x1a642d980330f3a 0x1e0440887b71746 0x9642df85f10a86) (w 0x202c5d18623177a 0x16cc404879d0ea2 0x1ca4149829d0536 0x28fa0a1c88b053e)) (q (w 0x50c40b4323816a 0x860108811064a 0x8429784db102d 0xf6c4fd4143846a) (w 0x48456b83e91476 0x95c14e837906fa 0x2ef45e489af04b2 0x1edc3118699176e))))) (q (q (q (w 0x2eec5d180331012 0x1d4440587cf0b66 0x8440b83258a5e 0x21e2010c1430f3a) (w 0x17b400541438156 0xef4171400b8b7e 0x201c19187288c23 0xc8e22c845f08d2)) (q (w 0xdb41b983a70fe9 0x1fd4180801a8f3b 0x117c23383230a1a 0x202c3e7849d0936) (w 0x24ca445c6451022 0xc6c28f8285013a 0x3b444e811c9267 0x2eb4311802115a6))) (q (w 0x27ec1ea8ada947f 0xdf431c850d0b02 0x2ed4463888b06f2 0xcc4048a43176e) (w 0x1c1c0f7880b0f9e 0x188c01084bd102a 0x28fc3db8bad0cda 0x5819022))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1026919682631073939),(3,9799073808),(4,11677712430),(5,411078048925814595148352666896638757109794),(6,10847144907794660253719),(7,6937391252185562137352696987500616),(9,1094481374696923290),(13,6775141880085588885621298107613254),(16,1017931171113910320),(25,1835103),(26,106664977424530),(31,120409073909917),(32,58654213787730314096133783631901753373),(35,129206509478033),(37,12215083062),(46,212523165492200682788326650029407069528578917757329434),(48,8117409665079062012051),(49,65288783476248604570755208),(50,73752592536779443454320793),(63,968375087236792473),(70,1099011912761532563),(71,1490998),(74,66499000730108219992170698),(77,16242262243),(89,990912328638898323),(95,8486511180284925698087),(97,70126220951341723301773506),(99,129206173646957),(100,129204025663563),(110,74962256293719262832951494),(112,1094495670428213395),(113,9003105606939157643476),(134,1196067),(139,13020487826),(140,13020520594),(141,13020586130),(142,1859730),(143,16174989398),(144,14905419600110310195234),(145,13020504210),(146,13020536978),(147,13020602514),(154,107214464712872),(160,1058460275534569670),(161,87971467567251),(162,1085494518957334697),(167,1040455772025569454),(168,73148498426729119146492050),(169,126456052383911),(175,9187573052624927908041),(182,1121528813870399654),(186,145657470096019569166547312004427082432546),(189,10994520702001000833034),(190,777516413555760094553181634604),(191,747805852612901954708832616486),(196,102266259734699),(197,128654538801323),(198,128655344107691),(199,128655344124075),(205,3579091737046895820829),(208,128107534688406),(213,103915862761628),(217,1012731675388452612508962218033),(226,96218676338727),(247,14362107990),(251,1058448728716075162),(252,2312442300355490579888528234397714),(254,828762948898177171),(263,837769598330101906),(264,1089971177462849682),(265,1089973376486105234),(269,3579078221850168655904),(271,1094503917571096746),(273,8892357580805304344770),(274,11031603344631304355874),(291,423371354281426970),(317,423370803921633306),(348,4169446095850024706065),(349,1196099),(358,1094493471136465043),(359,1445717609974202416),(371,940939013525358918276846411805),(374,289712427268365146958739079202),(379,117661570236615),(380,8486475169637231820950),(381,2842945),(391,1008919575893114927),(392,2028466291749516060052333485178886),(393,8855495625550381531290),(395,1094503917571219657),(401,71032288041170945415290966),(402,75263527986439801350316080),(407,119860593524939),(408,128656686547147),(409,128657491853515),(415,1414162722278776874),(417,194067560792096),(420,129207784546474),(423,2029358041783033077782),(425,68916852301775236653883546),(428,1860048775692435530),(432,119861197070426),(451,569520428081687583222958457026),(453,69823878784448976383066262),(454,8412670175645416308881),(458,8892357587952331268290),(459,8412728724089973784721),(460,12618090910408166268998),(461,1085496717980590253),(463,8265100726655300206736),(465,8855446083207178027152),(467,129207314809039),(471,1085496717980852429),(473,916177787583101432530488442964),(474,13577312603838975057999),(477,68916704768357243050016915),(485,981902380739747986),(486,1089988771796639890),(487,1089990970819895442),(488,1089990970954113170),(489,100616052621459),(494,1711427238203187229),(496,34155954681116278529400854),(499,134706416476340),(500,14942313105852063088706),(502,136355885293753),(506,11812593707),(508,8412692695292820660418),(513,1026940026482221263),(530,1711431637256339501),(535,9187505488733838868674),(536,8412692696941886718105),(539,9187505488733100589209),(540,1117015867454570701),(549,121506236194840),(555,1053962723422486682),(566,100615515725848),(569,8412710713539151020189),(573,123160135155868),(574,106389641527148872540094481),(578,508960090381549647),(579,34760011924705551143452694),(584,1040456872678252694),(591,14429667382),(594,14832771167),(603,194620672491619),(604,194621209362531),(605,194621209395299),(607,1040450275608486035),(608,16242229475),(609,14161338519),(620,1080993118353195051),(621,75263527986440351106121776),(636,1621353597059530792),(637,1621357445551554600),(643,1080992019110232232),(644,1117024664621220008),(646,15052993577442286829634),(647,940868585590384861443707510816),(652,601710194387062244390360170690),(664,14630510679),(668,14610325769466728251436),(671,481935743771099215),(672,131957301805228),(684,129207784317098),(686,8966135548799832473746),(690,14020043460559512240179),(692,13651113095330339184727),(694,12064621030353373036610),(704,8523359594503591346224),(706,1675403390463148084),(710,2028426669809318655084077496205346),(711,1117026313418735794),(715,1058470170803519662),(723,208914994659387),(727,3539038),(732,14351864145614343323654),(733,126458200187082),(734,113811803005103),(735,14315123789751604543522),(736,963869287847886934),(737,14942159955973048975366),(738,15089733908562725388294),(739,15089887040847405711394),(740,3449143),(741,1711543786435682336),(742,2842939),(743,3547451),(744,32644465531862044113453116),(745,12349530259),(746,15089945614031377539106),(748,3350811),(750,3514653),(751,11585348008035310067738),(752,14499591230488700059682),(753,14647165183078376472610),(754,14794739135668052885538),(755,14499591248083033849922),(756,3187043),(757,14315123789751940145186),(758,3186983),(759,109416789780668749611425866),(760,3186987),(761,2150183021712667094620374800023562),(763,3350827),(764,1445681871819456550),(765,2548015),(766,3481903),(767,3547439),(768,282280554205729115229634494482),(769,981868288160776225),(770,3383607),(771,14429716627),(772,1053968771273375951),(773,1121496924475826326),(775,3547447),(776,73450656243290664481652930),(777,3350841),(778,3383611),(779,1117026313418997970),(780,4243016879569727856662),(781,423364756406353958),(783,15100747926),(784,1196133),(789,3547457),(790,3187015),(791,12618009843415447429145),(792,15436234854),(793,289712427748052568062283882530),(794,16241541234),(795,1094477525197996179),(796,15052993570294320398402),(797,16107323504),(798,7707597932361278720592461202784322),(799,15100993689),(800,3724368744495445259213762556098501381221564482),(801,1049465722005741770),(803,1058469622188753101),(804,34155733495852520373100576),(806,12282232985),(807,3514703),(808,3187027),(809,11437499272096421175334),(811,3383639),(812,1121523865060548665),(813,1228827),(814,846779546028318867),(815,3514711),(818,423371354281492506),(819,12765845008632473411666),(820,3514715),(821,10470178844),(826,32644576221327636767703069),(827,2031762),(829,15704670314),(832,614085967264501865862002835606),(833,842273746773524627),(834,3481959),(837,35365286459720864111280180),(838,3383659),(839,3416427),(840,3481963),(842,1094493471136735379),(843,114363102478407),(845,4169446096401391386672),(846,423388948615282714),(847,100949254004974105169363023),(848,3023201),(849,3416435),(850,3449203),(852,3468402267055859392541),(854,1876114),(855,100949475365906288218857546),(856,15705358563),(857,1728691),(859,1040450275608510671),(860,11806425144171730042905),(863,8412728729037172129949),(864,109962371203209),(865,133056142303399),(866,136355885252793),(867,128655344132262),(868,118211795427475),(869,4243215057748501389391),(870,1121529913046376658),(874,1441184319505956881),(875,74962256293719262833090758),(892,10201743384),(893,990912328840200339),(909,1441184320109936669),(910,423370803787333661),(925,10537353369),(926,1558298803491651610),(928,12215009334),(930,12483444794),(932,1035943925054292115),(933,1974367),(935,13825622094),(937,14315123807345938333762),(938,123708951314577),(939,14630928474),(941,15033581664),(943,1053945129088696474),(944,2629726),(946,1080993118353596618),(948,508965588073840688),(950,1310747),(952,133605831188693),(954,133605831123122),(955,14698569875),(956,1121523315976560841),(957,8744783628215627874498),(958,12618090910408166268950),(959,8412683683694915371161),(962,1657439569421631536),(963,232760536037143348928926007322),(964,100952795824878851417890895),(965,1630397080600928354),(966,104575551798932480008347677),(967,133055739748507),(969,14905419600110645796898),(974,71032472540096197972115537),(1007,2150183023526277184971203076702218),(1051,1035926881885814886),(1069,14429659281),(1070,12322934001327489499206),(1071,13893189713),(1072,13893189833),(1073,8265118744350733107257),(1074,3579078226248215167008),(1075,120410617757883),(1076,1842027227269890082),(1077,1441214006923829265),(1078,1094503917638443206),(1079,8966067982160903987351),(1080,3383390),(1081,68917073721256414755258518),(1082,102816485294234),(1083,436900846807679008),(1084,87971266240659),(1085,2028448957264014187371642338213922),(1086,4243233078744483151910),(1087,1058466873409683663),(1088,15839617219),(1089,100615380738099),(1090,2028466290842674116885172300431366),(1091,8412692695292820635842),(1092,113813212455110),(1094,15235211415),(1095,129205167055014),(1096,11142297321521979711530),(1097,1094478076094898346),(1098,1441214006924009504),(1099,8855419025868775497821),(1100,3506270),(1101,1080949679992578107),(1102,1310867),(1103,133603280773267),(1104,1080977169931173935),(1105,120960977617043),(1106,133603683426483),(1107,15100723345),(1108,14429905050),(1109,175925820325936),(1110,53332421574688),(1111,132502896615594),(1112,132506923163821),(1113,950360688727310483),(1114,1445688469694529562),(1115,1044962122311065775),(1116,14056855885013754511392),(1117,14429716633),(1118,118208238665881),(1119,14362493014),(1120,3514721),(1121,2892097),(1122,127006881423459),(1123,3481935),(1124,8523413693780991590574),(1125,3383643),(1126,3416379),(1127,3121499),(1128,102265118744634),(1129,436900844592824345),(1130,3440734),(1131,123155772080189),(1132,1058469622188712090),(1133,8412728724089973891266),(1134,954875284611940498),(1135,120408201453614),(1136,14765744323),(1137,34154183771167204275593238),(1138,1085496717980573866),(1139,3449175),(1140,1040432131183337622),(1141,3416445),(1142,102815075868819),(1143,133606032556210),(1144,16309330098),(1145,423371354281492522),(1146,29319919527920163138961440),(1147,14698373270),(1148,51681006338090),(1149,118209782136978),(1150,12550627418),(1151,14430003350),(1152,1062978718233223343),(1153,14429905056),(1154,12282183766),(1155,1094504467595583658),(1156,120410952958099),(1157,127005875372207),(1158,133605831155925),(1159,3383631),(1160,3416411),(1161,132502896590993),(1162,1094503917571162290),(1163,1058449279075868826),(1164,118211460325577),(1165,1085494517078286505),(1166,127005875364010),(1167,51681073430560),(1168,51680267993117),(1169,84672664223889),(1170,128653330300989),(1171,15503745190),(1172,13577312603838504894481),(1173,8634085096041432768608),(1174,16309330130),(1175,8670987641972487217325),(1176,133597307232307),(1177,57493877746043932650417691032980037718),(1178,3481969),(1179,123159933321309),(1180,131957301846188),(1181,128657491878086),(1182,11585037213481465929757),(1183,1441182670238515217),(1184,120410080493651),(1185,11745411121),(1186,86321998798998),(1187,118208037339289),(1188,8486484158686758821927),(1189,3121515),(1190,120409074057386),(1191,87971467542675),(1192,7708172377343631250118097261527066),(1193,102816753819802),(1194,102816149790893),(1195,14698373280),(1196,34758794281953104350126106),(1197,1035946125889749142),(1198,16616688732438838669006218255830958086),(1199,120407261913235),(1200,123160000421984),(1201,1094503917571219669),(1202,136349642858551),(1203,1116994973847085099),(1204,120960977617083),(1205,10336018579),(1206,13020553362),(1207,14429667475),(1208,1261591),(1209,12282183827),(1210,13208332681418425950255),(1211,129207314800838),(1212,8412526042313250930856),(1213,1026919683100868776),(1214,14698152093),(1215,129205167063215),(1216,9150679559526753444023),(1217,1053962723153674387),(1218,118210050654355),(1219,990912328639144083),(1220,12685009069),(1221,11745444009),(1222,11585073225236054728730),(1223,8486488680436113522835),(1224,13355960682153647882282),(1225,12550611091),(1226,100616455323795),(1227,968389381022212249),(1228,14698438810),(1229,14698094739),(1230,1058466323049865370),(1231,120409006759994),(1232,131953073455153),(1233,131951059410991),(1234,1396207697464320022),(1235,1711429987989159996),(1236,127007553347785),(1237,133603012305043),(1238,1013428127551529110),(1239,1657386792460615728),(1240,3449191),(1241,127008023109834),(1242,102816082665626),(1243,68917073748282960657318082),(1244,990912328639324365),(1245,8412710711340798935190),(1246,15101304986),(1247,8412589094906856038568),(1248,14698070163),(1249,8412728726839155589314),(1250,136351858401432),(1251,126456052441258),(1252,8412728729038447247554),(1253,7969961829225159319755),(1254,1914089222441615402),(1255,123709756686490),(1256,1695939),(1257,1085491219147604166),(1258,126456253759655),(1259,8486326530506415726742),(1260,1035928531555958934),(1261,136354073264223),(1262,113259495940113),(1263,1094477526070509718),(1264,1040455773099507878),(1265,1094477526070542490),(1266,63777983397948),(1267,927843787483856943),(1268,15100756113),(1269,1094495120471548054),(1270,238048294404128),(1271,1094498968963555482),(1272,1058466322915647686),(1273,131952805019697),(1274,120410617782426),(1275,1094498968359362743),(1276,279806791112572900514021892156),(1277,436900847076180000),(1278,51681073496096),(1279,1053963822531436699),(1280,53332421525578),(1281,120960977551507),(1282,127007620407462),(1283,70730278001252019864174786),(1284,175925618802717),(1285,120409141239986),(1286,8670992152169519997106),(1287,1630365194696540234),(1288,1094503917571063974),(1289,8966198612941531087050),(1290,3407966),(1291,13960339531),(1292,10268885137),(1293,132502896558225),(1294,1099011914909311159),(1295,1441216206215749664),(1296,1044962122311000233),(1297,8855495625552529318092),(1298,13577312604388663763017),(1299,12550668445),(1300,12550643857),(1301,15100780698),(1302,13577312604388730871887),(1303,14698127505),(1304,1085494518957400233),(1305,1310743),(1306,436900846807285789),(1307,15101026461),(1308,3121246),(1309,63778922938460),(1310,226507180834876),(1311,963832448436101168),(1312,10335993889),(1313,3473502),(1314,226503355203616),(1315,15101255833),(1316,279807395206457740615961870370),(1317,1261601),(1318,423369154989801494),(1319,1228833),(1320,436900847076179993),(1321,102816552280118),(1322,8670987648019868508330),(1323,15827743316089871466576),(1324,118761685926041),(1325,10738647067),(1326,1950088878576943126),(1327,69521204589670402503540930),(1328,130306021105866),(1329,8670987648019868377263),(1330,1094478076094660755),(1331,13577312604388260962352),(1332,15100919854),(1333,128108541165735),(1334,1121529913046163637),(1335,15101272214),(1336,508965588745044048),(1337,1441205211099496473),(1338,103366643761299),(1339,68625776815219043325679982822327705674),(1340,1657421977235578960),(1341,1121529913046130869),(1342,74962366992199753001500882),(1343,69823878752919380542677186),(1344,118207701770264),(1345,14351864145614947368966),(1346,1094504467595583690),(1347,1040450275608436886),(1348,12322848430735546228806),(1349,6937420966373282454330931436748870),(1350,1085496717980950733),(1351,436900847076114464),(1352,259998239548003133278107533346),(1353,11745443879),(1354,1085481323207401670),(1355,1040450275608510665),(1356,11843246596168608317472),(1357,1914160141344309296),(1358,127008761258150),(1359,136355885252797),(1360,8929066404872709161106),(1361,226503153811488),(1362,972895730301157543),(1363,101167351988371),(1364,101167351947411),(1365,51681006321696),(1366,1094503917638443174),(1367,102816753819818),(1368,14698602643),(1369,8634067138824441004186),(1370,1094477526137757862),(1371,1008889885857620023),(1372,127008760971335),(1373,103915862720668),(1374,102266326851750),(1375,10537353361),(1376,1094498968963571890),(1377,14698127393),(1378,8560329705972183711912),(1379,8929061901822569136274),(1380,73450582456316567458594962),(1381,1585320400987529296),(1382,8966176069101918019757),(1383,175925820325920),(1384,123159731953760),(1385,175925820260384),(1386,1008926173768597597),(1387,14942313113000029519938),(1389,522480785271013458),(1390,8412701700842472407194),(1391,1040455773166624934),(1392,2214813719),(1393,13020586135),(1394,1094498968963268755),(1395,130306826453197),(1396,873801694353506455),(1397,8412701699742960730266),(1398,1094478076094898330),(1399,4169446089802912104465),(1400,1441248099434954784),(1401,1040432681274695830),(1402,1080977166776803345),(1403,12282159190),(1404,123155704971322),(1405,1008905284121591904),(1406,100949253964441708053258310),(1407,118208238690451),(1408,14429937811),(1409,120410953179307),(1410,14429905042),(1411,13020586138),(1412,119857237205085),(1413,1058470170803527855),(1414,121510666248348),(1415,12987016787981905813536),(1416,104576031423286146071388186),(1417,1121523315976249510),(1418,614090803558139179633424580776),(1419,5030631863957386563715866889134251),(1420,127008761045161),(1422,1117024664621293736),(1423,1117015867252736089),(1424,120409543729307),(1425,7896134288640320413774),(1426,100615381467222),(1427,8634085116382599127127),(1428,1094503367748239538),(1429,8929061902373466046630),(1430,15637799081),(1431,9150666051479267508390),(1432,11208376398),(1433,1008921775722152029),(1434,8855364996965891448886),(1435,8707921672962785788108),(1436,120406858768467),(1437,73450914556265487358607560),(1438,8670996655768946098330),(1439,7600761199081552486428),(1440,13208337187767973437478),(1441,14161199251),(1442,119860794867915),(1443,100616052646035),(1444,133602945056915),(1445,100616052621465),(1446,8707921672960638042284),(1447,106664910250135),(1448,8265069165717538734161),(1449,1080993118353195178),(1450,8412589094907057373352),(1451,14698340499),(1452,136351522848936),(1453,107214665826390),(1454,13355924648408021327914),(1455,132503701938349),(1456,1058442681200779430),(1457,846779546229465235),(1458,124806650757288),(1459,8412557571359201657000),(1460,1026919682631073959),(1461,1099011914909573335),(1462,990912328102273181),(1463,1711429987989159965),(1464,842270998262898835),(1465,2292159898610742275262896285294626),(1466,846779546565165203),(1467,1080993118353236138),(1468,100617126535337),(1469,968375087236792467),(1470,73448811005867911578877978),(1471,1040449723772100783),(1472,11437499272096421175318),(1474,1117019163639275559),(1475,8966144560948835467414),(1476,972895731106463923),(1477,129205167055017),(1478,1094498966815842487),(1480,1441214007192444960),(1481,1062978719374221482),(1482,11437247068317056942099),(1483,1099011912090706067),(1484,968380583989420183),(1485,106664977424535),(1486,10738671763),(1487,16644989123),(1488,1099011913835569335),(1489,3383545),(1491,12282175521),(1492,8670933581732514545722),(1494,27717714006),(1495,6863017558368784269427),(1497,14362001441),(1499,963873131104747553),(1500,1630397080600928330),(1503,1094498968963342483),(1507,792356888670629815736789860401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1e2a885a50935 0x1514499869709b9 0x285431e86851222 0x7bc40587cf1486) (w 0xc8c1be837906da 0xc8c24c83730fea 0xa2c38383730fea 0xcc4048bb7056a)) (q (w 0x13042b088170b66 0x28fc3db8581101e 0x1a6433686230042 0x864088bad0d6a) (w 0x205c297832509b5 0x184440a40218042 0x1fd41d9804710fe 0xc042a6801b0b3e))) (q (q (w 0x1e7417e88770612 0x201c31c86450caa 0x117c23384650366 0x231c31586a308b2) (w 0x16bc50a8649126a 0x202c3e782931486 0x1b840f787d1101a 0x20245d9803303ba)) (q (w 0x2ea440880210b66 0x840ea8781039a 0x173c2ef41b39022 0x6ce0d9881685fb) (w 0x144c14d82930b19 0x188c3488bc7141e 0xcc2978ba31486 0x7bc3a8880b0b66)))) (q (q (q (w 0x6cc01081db03aa 0x7be2308a8e8367 0x2272191c09d13d1 0x150c2db88bf020e) (w 0x6cc01081dd0dc2 0x6ce34885128043 0x280a192c45f0935 0x298429043b3865a)) (q (w 0x204a26dc32d1446 0x2c4a010c021023e 0x151625e811f8292 0x290a29cc5e30a71) (w 0x2e4a2c0c52f0366 0x1dd41e5453b8a76 0x24444a8458d8afa 0x5240e4459f91d6))) (q (q (w 0xc961c083248bbf 0x1e322f1c37916e5 0x17b42df461188c2 0x192607e897c8bdb) (w 0xd9a32ac10101d1 0x13ea1d1c8610746 0xc0e26f84e30606 0x137a27dc52f0a9d)) (q (w 0x5e447946978976 0x1b8631182b08d47 0x83a383c1730379 0x198c20f475180b2) (w 0x6b4293441f8bce 0x5e413a45e78346 0x9d402486008cc7 0x12d42b7404984f2))))) (q (q (q (q (w 0x285434785168c03 0x8b41264781896a 0x75455542298452 0x1e761058ae48f1b) (w 0x209a3fac1471655 0xdd4402480788be 0x77c4aa48098936 0xa240d282a6901b)) (q (w 0xcf42d6487f8506 0x1e4e12b879307d2 0x222e15e82c10801 0x71a479c45f0b55) (w 0xa7c393493383be 0x28fe175897492a3 0x1ce2404c8090de5 0x2b664048a6188d2))) (q (q (w 0x2bd436f83730ddd 0x13be28284ee8dbf 0x1eba4f2c45f13c9 0x78c5bc4ae592ca) (w 0x2c4e0ea891e95eb 0x21024dfc135137d 0x74c3794841925a 0x7545334b1b856a)) (q (w 0x299c3508b0e94cf 0x2cae22f86e28d43 0x22525bcc29f0e69 0xa225c1cb0f1186) (w 0x1f925c7c97b137e 0x2e4e16087d30a7e 0x13aa5d1c1eb0cc9 0x11125d2c2cb058a)))) (q (q (q (w 0x28545478911066e 0x22545bc433788ba 0x21a42864ba98566 0x259e4b388529757) (w 0x2eb616582c5029d 0x19925d8c3070d15 0x3ec3684bb383e6 0x4f45a04bb581ea)) (q (w 0x2ede17584e29683 0x20025ddc09d1245 0x19aa5dec7ff0a5e 0xc31d4bc18006) (w 0x2f1607a87269787 0x2f1e0f983ad0add 0x21ea5e4c0f50e39 0x21ee3b5883b0fd2))) (q (q (w 0x3525e5c45f1041 0x90a06ac2a5035e 0x2942e141af80d6 0x7ac12240a58146) (w 0x2f360d189be854b 0x2f3e4bd80030b19 0x2f463e4817910a5 0x209a5e9c97b0b19)) (q (w 0x1f244298739127a 0x1f140bc884e927b 0x2f5e2698b4c97ab 0x1c525ecc6b5134d) (w 0x2d945e94bdb81f2 0xc3ab4bd38006 0x2f0e41e8bc297bb 0x2a125eec81d17b9)))))) (q (q (q (q (q (w 0x1c9a5efc21f0352 0x11a439a4be188d2 0x202622f880897c7 0x1cd25f2c4190e21) (w 0x16b2078c71501e2 0xfcc0334be7977a 0x21da069c0d301b2 0x202441340d986e6)) (q (w 0x2fa6042811c9013 0x103a5f5c4d109d5 0xc3421d4bed85ea 0x221a186c40d0822) (w 0x26ce17a89b3058e 0x28ea5f7c32d0b2d 0x4642954bf18a5e 0x2f063978bc097e7))) (q (q (w 0x2cfa5fac2c70069 0x10644094b3f88d2 0x269c41148138e2a 0x2046593881097ef) (w 0x1ede37f84190f6d 0x1ca637a84190e51 0x20125fcc0b907a5 0x27fa5fdc6f3005a)) (q (w 0x1f454049ff868e 0x11b603d846c9503 0x2bf25fec0fd0285 0x12043084afd8912) (w 0x2d8e0288b628c23 0x2a42192c4810649 0x132c29c4a918992 0xd4e4cc83528a73)))) (q (q (q (w 0x2b624aec11312b9 0x12f42ba44838906 0x2d6e0028b5a95b3 0x2c42046c0050119) (w 0x12044f244898912 0x66e07a819a8903 0x4621cfc2d9073d 0x2c4607589e58102)) (q (w 0xf341f282dd1565 0xe643e743cd88ae 0x26fa5ffc2bd0fda 0x4dc1254c018352) (w 0x68e0d1818a8497 0x25da601c52f105d 0xbac40f497785ca 0x1f3a602c3ff0efa))) (q (q (w 0x6c45a9488b9116 0x301e103811a8363 0x1fd20e0c1470381 0x2a5c17147f58256) (w 0x30260c089be952f 0x2d4a5bdc20b16f5 0x7540de4c0b8232 0x303e07c86fe981b)) (q (w 0x275e10489d713bd 0x2652608c0ff07a5 0x29224eacaa713aa 0xd2553c7670fca) (w 0x26065cf811d1302 0x304e19687651405 0x30561298059158d 0x25b260bc48d0b6d))))) (q (q (q (q (w 0x81c08c4c1993a2 0x19aa60dc2850506 0xad260ec0b7015a 0x2bdc47d45f98bf2) (w 0xbf433c4c1f8172 0x85c5b942fd839a 0xcdc332837d07aa 0x7bc30882b313f6)) (q (w 0xa442308bc90142 0x226433488710c46 0xa4c22f850e83df 0xf5643886b51556) (w 0x2d2a287c0b70ced 0x1d8449f4b4b81fa 0xb641f182f896e7 0xeb430042f9879e))) (q (q (w 0xbe617c895a879f 0x474093811b0b1d 0x18064388a4487c7 0x22ca0e0c1e50381) (w 0xfc436248b380b2 0x291610589ab0af2 0x307a5f9c8e117e5 0x15c2be4c1f87ee)) (q (w 0x3fc4814c2180aa 0x155e2ab83a69847 0x309607d80f90d9d 0x19aa613c0f51839) (w 0x12d45ae4c2981ea 0x30b63b884789857 0x19da125c2550495 0x1b543794c2f92e6)))) (q (q (q (w 0xacc44182769863 0x27c230ec6290c3a 0x30224f8c32d15ba 0x2b760e481cb02ce) (w 0x82604c29f0e41 0x4c45eb4c338a62 0x21c4ad4bd7899e 0x141dd8872986b)) (q (w 0x272c22743bb935a 0xb141638362889f 0xb24162840a86c7 0x1bee05c86fa90e7) (w 0x122e40b848b1009 0x205e0438c1f01d5 0xd4129807b04dd 0x49c09181170236))) (q (q (w 0x272e5ab8676935b 0x30ce61980330b66 0x25cc02b8a6f0819 0x21c47d80870066) (w 0x2144c748fb9866 0x1b5e5f586d6931f 0x26b416882c501b9 0x2b7a537c11d0d5a)) (q (w 0xbd425f8aa5023a 0x2b7e0ea854e897f 0x270a4dcc9b9140d 0x19da503c2c7064e) (w 0x1fcc1714beb9406 0x30ce2158429108a 0x114261bc42b10e5 0xb2416388ff01be))))))) (q (q (q (q (q (q (w 0x27764ee800688a3 0x2a9a46fc0b911be 0x3cc3674aa78a5e 0x276c4c186769873) (w 0x8a4c1c033095a 0x8e2938355034e 0x1f2439c80ef12b1 0x27405d80af10b2)) (q (w 0x1c6432388d90786 0x23ec572808f1866 0x260c0198423085a 0xddc167435593b6) (w 0x191e06f8452885b 0x26da224c44901c9 0x41404b84b107e6 0xcc12a8ae500fa))) (q (q (w 0x25e3f9884511f6 0x1bcc50481dd0859 0x40408388570e72 0xcc25885b501da) (w 0x1fcc42980971392 0xd540198805108a 0x8e195802287e7 0x1ab2216c6470819)) (q (w 0x2a6c01146479212 0x7741bb82e30c4e 0x1ce437983b71412 0x404083842d10ae) (w 0xcc25885b501da 0x272404b87f3108a 0xfcc40288450fe6 0x122c4ed83550066)))) (q (q (q (w 0x3bc07b86d08047 0x4145728a08812f 0xd5647d803301da 0x215a166c0830599) (w 0x214c39c86f30572 0x4140838965104e 0x23ec04785b50202 0xb341f142b98066)) (q (w 0x39c4ff836687e7 0x8c15c84b10c4f 0x30e437a46ad8066 0x1bbc07b871491b3) (w 0x3a4203888692b3 0x1ab4203c0330846 0x211415c802313a2 0xcc04183ba8573))) (q (q (w 0x1ab60928c0a8777 0x1ab40418b430819 0x274425f83f30982 0x101a443c0330b6a) (w 0xae444384ad13a2 0xae642280330046 0xedc5f5832711b9 0x2724258842d078a)) (q (w 0x8c01982b913a2 0x101c5038094880f 0x274415c88451392 0x2cba04ac0230066) (w 0x19da15cc1170246 0xc9c17184078df6 0xcc1b189c906ce 0x8c04a80210a62))))) (q (q (q (q (w 0x25608e82b88047 0x8a15cc3c91145 0xb441f94023908a 0x821f9c0330852) (w 0x276c29880231232 0x1bee0ee869a895b 0x12a416b80df1565 0x25b446f40df8066)) (q (w 0x41c16880df01d6 0x10a4254842d078a 0x47435640df8066 0x10b41e280df0d5b) (w 0x12b416885b50952 0x37e01980230852 0xfcc31a86190cd5 0x112c4de80bb0e8a))) (q (q (w 0x23ec047806b00fa 0xfce484803308de 0x12c41f984490819 0x8c019842901be) (w 0x19da06fc48b095a 0x12b401984a90572 0x37c4d4802287e7 0x12d41ac8622885b)) (q (w 0x2134429885706aa 0xfcc21688590e72 0x16d41b3831b065a 0xcc08080df095a) (w 0xd5431380de86ab 0xd6606f84ad074e 0xb4401983f90961 0x37c01182db05b2)))) (q (q (q (w 0x1f12011c35906aa 0x37e39087c316de 0x8e01985b30045 0xb3c4354355894a) (w 0xb3e011836d03ba 0xd6601985b313b5 0x2b94167c2cf10a5 0x18ea045c8fb0116)) (q (w 0x8c0198359071e 0xe4404586f2874f 0x22e011803306b2 0x22c41e83bb074d) (w 0xcc1ac838f0706 0xcc52387190046 0x18ea045c5310042 0x16cc04543a7816e))) (q (q (w 0xccc1b5408b8066 0xe541db89b88777 0x22c01184a708a2 0xe5642288570066) (w 0xfce3a589090c75 0xfe643984a111c1 0xe561ca83f30115 0xcc622a83450661)) (q (w 0x1bca1a2c1dd0db5 0x1dfc2258ae5059e 0x11ac4e483970616 0x8c47d8033069a) (w 0x8a167c3950116 0x2bba185c08b0662 0x1bcc3e4873901e6 0xc2c05d80af10a6)))))) (q (q (q (q (q (w 0xb3c4dc83b7072e 0x22c011836d0066 0x8c01983f9072a 0x41c32342cf8116) (w 0xb6c16f83a10066 0x8c1ca8543059e 0x27444e442cf8116 0xc2e01180330712)) (q (w 0xb8c4e183b7089d 0xcc1c4838313a2 0xb3c045830b0046 0x122c01985b3108a) (w 0x211420388da859f 0x238416780330046 0x1572045c3550116 0xb3e16582c9000a))) (q (q (w 0x22e01985b30115 0x1ab2185c0af1455 0xcc2da84af1212 0xcc604588e10046) (w 0x122a026c04d00cd 0x16cc1aa83590662 0x227435640678066 0x22c25789d10663)) (q (w 0x19c0118033071e 0xce04b88d88047 0x19e37f80ef0e41 0x1bea045cbf71041) (w 0x20bc372829316a2 0x269c37740979062 0x1b8a1a6c29301f6 0x3ec376435581f6)))) (q (q (q (w 0xe3e3b6848886b3 0x218a1cac8cb0911 0x3bc39543979206 0x9cc4d343a18e12) (w 0x19a435a85150912 0x290c44c88710d22 0x1c4a1f9c0230a5e 0x14cc17643f981f2)) (q (w 0x5643b5883b07ae 0x2b3c4d388f30b5a 0x110443282930b96 0x232c33c862b063e) (w 0x126433788eb0cda 0xa4c04542ed8046 0xdcc52b86bc87af 0xf5e011882307ae))) (q (q (w 0x303c03e88d101c9 0x3fc1a2440781da 0x8c5d18b7c868b 0xd443b8847e885b) (w 0x2aaa224c519097a 0xb6423c444b8046 0x3f445d444f85ae 0x145c498844088a3)) (q (w 0x185418f81790cc6 0x11be011868d1196 0x18021acc359105d 0x22a4245c02315ca) (w 0x122a250c0cb01fa 0x11ec25088bb1206 0x1146228847a8917 0x122e2d885b50915))))) (q (q (q (q (w 0x309438580f70dc9 0x129607c875a8943 0x292c04e842d0ead 0xb3422c82930916) (w 0x12f41a88c2c8917 0x172c34544a78a32 0x23ac1ed836f06e2 0x12044568a8f0c56)) (q (w 0x12b601185af142a 0x10b2257c29317cd 0xc7c1f945318526 0x2a5a1f9c7350e66) (w 0x8c4fc45cb925a 0x2a3c1a683588c03 0x285447580970dbe 0x29645ed434d8046))) (q (q (w 0x14fc29783a51062 0xa64050842c8c33 0x10b404e89bc8c4f 0x1c62323c4590526) (w 0x3b407c809d117a 0x8c14983d5085a 0x1164323883510ae 0x12b2216c8270916)) (q (w 0x1584418884f0c32 0x8c50a88eb0b5a 0x3e445e87128c33 0x1864297882f07aa) (w 0x23ac14985ad01fe 0x16cc1a68023142a 0x23ac2578b9307e6 0x14c450a8627013a)))) (q (q (q (w 0x8c216848b08b2 0x129c26986be869b 0xd3428c815f0892 0x292c1ea415f885a) (w 0xd3601187f91002 0x3f42568ab7159d 0x8c2d7862b01da 0xafc04780e7069a)) (q (w 0x110c04e88a90882 0x28544888a5f074a 0x158422c82930046 0x57c2d9844f08f6) (w 0x1ad20afc48b085a 0x23121a6c9a708de 0x2bf428883b505ca 0x1aec487868d126a))) (q (q (w 0x269c29783730d6a 0x9a403f43b5863e 0x269c467848880ff 0x57c166875687ab) (w 0xfce0118a7682bf 0x10ea216c4a302bd 0x10b422783eb08a2 0x3e445c445182be)) (q (w 0x8c3fc8705095e 0x12b660188308917 0x12b452884850e29 0x8c50a88eb0b5a) (w 0x20c41a6882e895f 0x11bc5ec8bda869b 0x86a237c56105da 0x1c4c1b981d501f2)))))))) (q (q (q (q (q (q (q (w 0xa4c1a6846f109e 0xf5e1eb8818869b 0x20bc1ea80ff0ed9 0x2f6a04bc831012e) (w 0x29ca176c2ed076a 0x125c33c862b04b6 0xbb4427871306e6 0x166c5bf808f012e)) (q (w 0xf5c149834d0012 0x114421985b10916 0x104c2b08459094e 0x8c216815f08f6) (w 0xbb62d8848a812f 0x104c22c8293095d 0x10cc17685b10866 0x57c209842d08a2))) (q (q (w 0x15cc29442ed88b2 0x21c4ad824f02e2 0x97c0ce879b0092 0x29cc2d6825504b6) (w 0x19bc31585cf11d6 0x3e424c88f50cf2 0x1fe43fd87050526 0x1221a6c0230ac2)) (q (w 0x76c0ec8acf04b6 0x16bc55588cd0c56 0x5c40118293142a 0x1c2c41485610a4e) (w 0x22744b643d58866 0xe5c3b082b087af 0x3b41eb800903aa 0xa4c2d8883107aa)))) (q (q (q (w 0x12145ed43978046 0x104c22c88ad0b62 0x10cc1a683970866 0x114417684590826) (w 0x11e41a88347012e 0x25e0af83eb085a 0x25c3848a511031 0x10cc216841308b2)) (q (w 0x25e011815f08a2 0x20ba0afc31f141d 0x184439342ed87f2 0x3d4395434d8fee) (w 0xac60ea82b0872f 0x2f1424280f50e69 0x2f6a1eac02313f6 0x30dc23c43d786e6))) (q (q (w 0xb4e16982d5173e 0x16d423d4097812e 0x185c259815e87f3 0x180435a83a50d1a) (w 0x1c843e2829f01be 0x27f206fc7b50f86 0x1be2216c02315ca 0x2614335845181de)) (q (w 0x39c14f8c1c88df 0x37c245c903085a 0x12a422c809707f2 0x11ec254846f08f6) (w 0x116404b83f901be 0x12be254847a81bf 0x14460118a3917cd 0x14fc347857f0bdd))))) (q (q (q (q (w 0x146618f8a1517e2 0x37e23d8a4701bd 0x1f140af894b16dd 0x57e3da87c30e42) (w 0x11ba245ca470915 0x57c257848b14b2 0xf943b884230966 0x25c22c83f901be)) (q (w 0xf941c340df88f6 0xe1e04b87c882bf 0xd1c4c281190a4d 0x57c1c3847f06a2) (w 0x2c3423d80df0892 0x291c38440df895e 0x28e4045442381de 0x1cac14f845907f2))) (q (q (w 0x2c4a1fcc02301be 0xd1c4808a690846 0x57c411847f06a2 0xa7c1fc84490b6a) (w 0x25c06f87b90e56 0x37e011847b161a 0x1b620afc0230a31 0x37a1a3c6eb027a)) (q (w 0x1d1206fc47b0b66 0xfe61668119050a 0x113c1f585b10875 0x34404b80fd07f2) (w 0x32e06f85b50196 0xa0c101818112f5 0x16c41c343f9850a 0x1126452875e8847)))) (q (q (q (w 0x37c21180cb144d 0x101e20387ba8197 0x2b451380d10025 0x11ee05689468847) (w 0x285414189110ccd 0x11fe01185110516 0x15cc23f853f10a5 0x2a7223fc3a508b2)) (q (w 0x128c35f82f3154a 0x128c2e5847f108a 0x47223ac47708ea 0x177a23bc0130162) (w 0x11d42db41e383c6 0x25c06f80cb0f92 0x2c3c15689ae88eb 0x1a4c34688c10d32))) (q (q (w 0xe5434c42ad86e6 0x17540bd89af003a 0x145425c867f0bee 0xa7414d82ad141e) (w 0xc7c1da852f06e6 0x1f0c3de87c50f76 0x6d426b87430f6a 0x289c068847682f7)) (q (w 0x11642b085b302f6 0xe560a484ee855b 0x229405881190501 0x47c5c740138026) (w 0xb7c00980cd0546 0xab43b88a6d08f2 0x25c2b0845902f6 0x37c23a85b30196)))))) (q (q (q (q (q (w 0x3e454c86b88163 0x1fe4400879b0e0a 0x2a0407240cd8046 0x10cc1f9417b81f2) (w 0x26bc3508699181e 0xc7c0ea83730a5e 0x1f0c3e287bb0012 0x39a156c0230f6a)) (q (w 0x108c15643b581a2 0x116423a85b30162 0x2c606580df012e 0x1a340e184b30f15) (w 0x1ad40e68149023e 0xa8c045869b17ba 0x14bc009828b0542 0x4e41183731042))) (q (q (w 0x1e0c350847b0c05 0x209c2d988190026 0x1ee441088230a5e 0x25c22c80b10fee) (w 0x1f0a009c0cb01be 0x28dc22c87b50a7e 0x1ac43b88617074a 0x22e06f80970026)) (q (w 0x209c04580cb0b6d 0x1f0c22c815e8117 0x25c21187c50f6a 0x18f2058c0df0196) (w 0x121453888eb09ea 0x14bc40d87d3142a 0x206419a802306e6 0x158422c85b308f2)))) (q (q (q (w 0x208c40f87f70ee2 0x1ac404580b11042 0x289a009c0cb0026 0xfac52f408b8952) (w 0x22c1c340b187ca 0xf1c1f1408b81be 0x11ec21d40cb94be 0xe1c06f80b10196)) (q (w 0x4c04584a7089e 0x2c3a045c5b30027 0x19b42d887c5080e 0x11643da87bb10e2) (w 0x22c00980df012e 0x3445b140138046 0x2b407380eb0232 0x212409e87aa8117))) (q (q (w 0x2b41da8284812f 0x96c5c1408b8116 0x22c00940b181f2 0x22f4387401381be) (w 0x1cd407a88308117 0x37e011869c8197 0x4a0afc16115b9 0x8c1fd401385a6)) (q (w 0xab6011849c8387 0x1112169c0230931 0x8c22143358046 0xed60118440870f) (w 0x125a1f2c0230935 0x8c1ff43eb8046 0xfee011840087e7 0x111a1fec02307f9))))) (q (q (q (q (w 0x8c1af43ff8046 0x1006011892086bf 0x27ea203c0230ba1 0x8c47a44238046) (w 0x110e011847c8883 0x21c2222c0231499 0x8c2d744478046 0x11d601188d4889f)) (q (w 0x226223bc0231429 0x8c52144798046 0x6e011801a88fb 0x2a2a13dc02304f5) (w 0x8c173447f8046 0x12160118a8885cf 0x1902245c0230ce9 0x8c02044978046))) (q (q (w 0x2601180088083 0x21da007c023001d 0x8c47c44998046 0x127601186a88937) (w 0x21f2251c02314e1 0x8c56d44a78046 0x12be01188d28953 0x2a3a277c0230e39)) (q (w 0x8c51d44f58046 0x146601186648a23 0x2df2294c0230f0d 0x8c2c045318046) (w 0x160601186a28ae7 0x1e322d7c0230ed1 0x8c48f45cb8046 0x167e011859e8ba3)))) (q (q (q (w 0x186a2f7c0230f01 0x8c0cd46018046 0xcde01183368337 0x2f22123c023048d) (w 0x8c58946038046 0x18660118bb28c23 0x202230dc0231809 0x8c51a46418046)) (q (w 0x198e011888a8c8f 0x362332c02316e5 0x8c0f740d98046 0x7be33484788047) (w 0xb4333c1c70011 0xfce32f83f28ceb 0x1a360718589179d 0x14a2349c1c90011))) (q (q (w 0x67c54845298142 0x215234dc5530aa2 0x25fc3e3469d8b62 0x1a8e2d988328d43) (w 0x106e20d841d0c71 0x2220ec8c30559 0xad45c881cd1216 0xf941a085508d53)) (q (w 0x1aee1bc866d0d32 0x1af61b7845d07c9 0x93c206822b07cd 0x684283422b8b3a) (w 0x18a446082d28343 0x55e0ab81bc87cf 0x256a0dec5b110b1 0x3fc07245078e92))))))) (q (q (q (q (q (q (w 0x57454846bf815a 0x2e0ab800a8df7 0x55e07280ab0c69 0xf7238ec0750c69) (w 0x23ac23b40c7818e 0x1b8622386e087bb 0x1d26076889d0c69 0xcba20ec3730839)) (q (w 0x7342e8474b86d2 0x1da60bc827a8ec3 0x2dc23bfc29f1721 0x14c22b4781840e) (w 0x61c4e34783817a 0x1e2e0a684f08f0f 0x14f6291853d0625 0x37a0d5c1ab038d))) (q (q (w 0xeb41ff478d875a 0x20864588b549013 0x9ae136826b137d 0x1eba136c4fd1749) (w 0x30a27ec71900de 0x1400340c3974a 0x21962238aa290c7 0xfea1c3c3ad070d)) (q (w 0x1c6c396486b875a 0x3dc33248718f76 0x21f6352847490ef 0x11f2443c18715e1) (w 0x118c313488b926a 0x2266231859e8c4f 0x113a458c1831265 0x273423e48b993da)))) (q (q (q (w 0x230e22f82d2917b 0x28f2462c69108f9 0x25fa467c52f088e 0x264c45f41ad835a) (w 0x235622f8b0e91a7 0xd9c1b4832714fd 0x164108438d871a 0x23661c083e48423)) (q (w 0x7e2022c04503f1 0xdcc15641f98432 0x23760ee892891b7 0x22f246fc64f08f1) (w 0x117c27a48bd863e 0xa8c150897891c3 0x23ce1ee85ac8547 0x23d620a84170c71))) (q (q (w 0xab234fc8df0d3d 0x11a427a48f98832 0x240607984ee91f7 0xbac1f9c3f308f1) (w 0x242e0ee844a9207 0x23ca487c77708ad 0xc440e148f38526 0x2f0c116824e9233)) (q (w 0x26240a3883d16ce 0x247c3f58c1a923f 0x2486128891f874e 0x24840fd891f15b9) (w 0x7ee48f8253107a 0x7ec124883d15b9 0x247c4f28aae923f 0x27da48fc1fb0fd6))))) (q (q (q (q (w 0x2ad40a684c30d62 0x1fac5cd4921830e 0x11e20fdc91f03f6 0x24a60e1891f8cbe) (w 0x20b228bc8c50a2d 0x20cc00184b5023e 0x2ccc259808d00c2 0x269c289857f08b2)) (q (w 0xa2c0d28171119e 0x20ac14182890ebe 0x20c4029804f00a2 0x11dc475847d0d22) (w 0x1862d884ad105e 0x231612d80750e15 0x15fc04688331702 0x20c40358293119e))) (q (q (w 0x16c4417844f0c1e 0x1b94084870a925b 0xacc0ee8b3304b6 0xa2c07682b5134e) (w 0x24b43dd828300c2 0x14c0278051105e 0x113c31585b11062 0x1842030c47711d6)) (q (w 0x7dc14580091496 0x20c402780510506 0x292c15941098b62 0x18ac149804f118a) (w 0x42608487bb089e 0x424462c0810f41 0x42403088c48213 0x29742274061906a)))) (q (q (q (w 0x21c414888b48213 0x22d60f9827a90e3 0x23cc2d483df0b09 0x231622386b50526) (w 0x2dc496cb6301d5 0x7340ea86929263 0x252e0f0897a9267 0x12624bcc3730b5d)) (q (w 0xdcc4c1c41901f2 0x26e62d987d8936f 0x2bdc236811b136e 0x16c43f549b7840e) (w 0x26de103811b136e 0xb144db836b0f99 0x26de103811b058e 0x1b3a495c92b1059))) (q (q (w 0x2ce41fe49c98832 0x273623a88e70846 0x21aa4edc1d5135d 0xe4c01d486b85d6) (w 0x27b640988308077 0x1fda4fcc46109e9 0x2d4441849fb88be 0xf744d349fd8dbe)) (q (w 0x269e0c3852287bb 0x281e4f683731645 0x1bea50ac3630f99 0x254c4df4a35860e) (w 0x53455e4a3982c2 0x28f64e88b4e9477 0x942444c88906d5 0x2dc4c04a43936e)))))) (q (q (q (q (q (w 0xf1c0428410949b 0x29344b94a5185ea 0x94a4c0c5b11302 0x8240468b971472) (w 0x15c57689e3034a 0x2da40928a4d9742 0x1f3440282630b2a 0x2d8a52bc1610ffa)) (q (w 0x1d3a52cc781034a 0x292c2fc4a5d8f02 0x9f4490800903aa 0x20041458a5d02e2) (w 0x82452b824f026e 0x2d8c3a749819302 0x82452b824f1302 0x29743e689e49303))) (q (q (w 0x23ba4c0c98113be 0x69451c88ef96ca 0x8b40b0820913c6 0x245427483ba845b) (w 0x2d942b8898913ae 0x8b405e8161045e 0x165436282dd04a6 0x93c267811d149a)) (q (w 0x13a449d43bb8412 0x197456680bd13ae 0x8bc5b283bb15da 0x584267811d149a) (w 0x2e341048253049e 0x27da05ec209049e 0xeee08c811d0592 0x21ba2b8c89316c6)))) (q (q (q (w 0x16ea2cac9f7171a 0x52c0c5865d8a3e 0x1e045f48ab51242 0x29341198a5916ca) (w 0x15c42ca84cf023a 0x12f432e46c5817a 0x1b141248add0316 0x29343c08a590466)) (q (w 0x16542678be9023a 0x2f64c080bd0ae2 0x93c129822d15d9 0x7942ef422d8412) (w 0x936521824c8493 0x26fa2cac4d31801 0xe244d445df91de 0x1b160558c108713))) (q (q (w 0x269a3c0c85b11a5 0x3b423741ad835a 0x4d609a8b5488df 0x8a2f9c1110be5) (w 0xaa43c9402381ea 0x21604285068f27 0x39a283c1870a79 0x2bc4a2453d820a)) (q (w 0x21843bd836690df 0xa5e14b84248ef7 0x2d72212c09d04f1 0x122a430c3ff0ace) (w 0x1cb2245c3730a5e 0x189e3dd88190c4e 0x224e24c88fb0e51 0x234e24c8b3f0845))))) (q (q (q (q (w 0xf9420c845f0e11 0x303c3dd48ef855a 0x25162a08b369243 0x1b8a06ac0d501ad) (w 0x22f206bc6db0436 0x20643fc882f095a 0x260606c88568dc7 0x35e37286df01ad)) (q (w 0x302236fc1dd0ba1 0x7944a549a98526 0x14842ca852a83cb 0xb4c1eb83ea8b2b) (w 0x1cb407986e487af 0xd144be494b976a 0x278e1b987c4868b 0x2b8c027811d0af9))) (q (q (w 0x28e61e1840d08a6 0xd7c19c82bf092d 0x125e4d085d08673 0xb4c15683710a19) (w 0x740c985f29487 0x1720c9c27704ea 0x183c227405d860a 0xf1c5288b28949b)) (q (w 0x7bc2444a518416 0x29660bc824694af 0x154252ec25b0e11 0x260441a4a5f83aa) (w 0xa441234981900a 0x1bca538c0a114d3 0x16fa53bc83501f6 0x95c12c85eb0e0e)))) (q (q (q (w 0x29fe0388b948e0f 0x1032544c4bd1841 0x2e22213c3b9084e 0xee416a8775121a) (w 0x1c644b28a72921b 0x188c11b88aa94e7 0x5e422385810c02 0x3d43854a8b8526)) (q (w 0x3bc3964a8f8dea 0x1f02548ca8f01f2 0x46254bc7c3096a 0x28644898a9980ea) (w 0x2a8e45281f69537 0x2a96076897d1295 0x166627585990dad 0xc5e4b1831705c5))) (q (q (w 0x2ce1df84730165 0xefe04e81eb0ed1 0x1cc2239c88b0aa5 0x15a440546d7853e) (w 0x1334263881b107e 0x2024200872a8ad3 0x202e4d088648ed3 0x160240dc3290b2d)) (q (w 0x172c418488b8526 0x6e424d49638f76 0x15c029822c8373 0x27de10489f70b1a) (w 0x2aae029804f1339 0x166e5bd859b0d29 0x26a400481cd12a9 0x1a561598ba9056e))))))))) (q (q (q (q (q (q (q (q (w 0x25564db8c1d01d5 0x93c557c0810cd5 0x1524479495592aa 0x1cb4559c44b09ea) (w 0x1c842d887350b66 0x3b41e9495592aa 0x22cc2d98b3312aa 0x1c9401a49559552)) (q (w 0x3e4236495592aa 0x2740d780ea956f 0x188c302861504f2 0x40c37a825b0566) (w 0x4dc0b8866b113a 0x2436881c9038e 0x1cd40e681d503ba 0xa4c4aa871f0b62))) (q (q (w 0x227433541af8896 0x6be0d7861581da 0x3b407c88ed151d 0xacc59983e68da3) (w 0x3ac5b180530516 0x1cb43688c1d0e52 0x255438f86f504b6 0x264c60e896f0b66)) (q (w 0x245a0d7c1af0e42 0x21921f3c1f71576 0x2556004872983aa 0x19aa55dc91f07f5) (w 0x75433341af835e 0x217c3934abd839a 0x18a44608b0f07ca 0x16cc3968695159b)))) (q (q (q (w 0x6bc12a85b10e6a 0x2b6c406894a95b7 0x57c5e0480d8b66 0x254a0afc1af0e5e) (w 0x6bc406815f183a 0x230442f83e4901b 0x2e0c44a87270c52 0x6bc12a85b30e5a)) (q (w 0x16c439a880d0012 0x19ac2d9872d0da2 0x1cb456682b2901b 0x9542d887350b66) (w 0x185440689a9035e 0x2c24501866a901b 0x203422c85b30e5a 0x217e4d488b8901b))) (q (q (w 0x2b3639581ef0e79 0x1ac4db82410e3d 0x2ec43f81eb01d6 0x1814465873d0e56) (w 0x9542d9872d0c46 0x1cae406831b035e 0x2ea434a815f0011 0x6bc12a85b10e56)) (q (w 0x254c05d8acc8d2b 0x6bc2d9872d0d2a 0x19aa34ac80d0636 0x1b462d9872d0da2) (w 0x2744a989b502bd 0x25540d786d10d2a 0x6bc12a85b10e6a 0x40c073415f8da2))))) (q (q (q (q (w 0x6bc12a88b88d2b 0x57e30a815f1352 0x30841e489ef0c2d 0xc640b78508835f) (w 0x57e0af873882df 0x225218cc0ed10c9 0x6c4291441d883a 0x6b60d68b528363)) (q (w 0x157230ac0830ced 0x19da30bc14f0812 0x164c56c46d18156 0x2da45b2816c8e57) (w 0x203626789b282db 0x20b24aac5cb0c75 0x5344f049b397ca 0x2b360808b46936f))) (q (q (w 0x2b6e4178a570ff1 0x158c355c6ab1189 0xcfc289849b0baa 0x173c23e86910a5e) (w 0x231614988cf089e 0x153a355c5d50d55 0x126c46285631762 0x1a4449a833f0a26)) (q (w 0xf7c22785cf08fa 0x23cc19d8293119e 0xc1c0ba45138a5e 0x153c12c833b0a26) (w 0x11f449a88ab0b5e 0x233c1ef844f0c56 0x5d629788f30526 0x75446283f50011)))) (q (q (q (w 0x1fc43b98175039a 0xc1e3e488531086 0x2b3c1208ae10a31 0x18ac183825703da) (w 0x1f24149844f0c1e 0x39c07685d0860f 0x9cc04e83f5039a 0x6b2139c9670f92)) (q (w 0x29d408e41ad830e 0x2794129433b830e 0x144e476863487eb 0x2afa2b1c95f0c69) (w 0x2dd401a4635816a 0x93409b860102e2 0x1e4414581d50fde 0x9342e587c6849b))) (q (q (w 0x184425782550f5a 0x6f442a81d50e52 0x216438b80f90f22 0x116c1b88638849b) (w 0x1af420d84230932 0x219238bc4791182 0x216212fc1d104be 0x93435148c58b66)) (q (w 0x1c740ab424d90b2 0x158a0abc24d0206 0x289a2b1c24d0206 0xa7c3e3873701fa) (w 0x1742351c24d0526 0x174238ec6f103a6 0x74c476c7490d46 0x55e3c881570de2)))))) (q (q (q (q (q (w 0x1d243c885630e39 0x177402e45638d46 0x11e432388fb1172 0x1f1c050871d88d2) (w 0x74c37881030a26 0x1cdc2b1882511da 0x1fb43b786a302ae 0x1d244198791107e)) (q (w 0x17420abc24d118a 0x96c45c424d8b4a 0x158e1b988fa8a27 0x2bca351c22711d1) (w 0x3d44fc46f180f6 0x23b63a488e08f23 0x21a446782211171 0xc2428689678baa))) (q (q (w 0x56c3f684f50932 0x111c34c89af0946 0x1dbc41f874910a2 0x48414a87c693f3) (w 0x151c2d4819912fe 0x55c41f876f02b6 0x1d24126855082b7 0x1a2a0ccc4470d32)) (q (w 0x6640ad85a3143e 0xf6422386b50c46 0x2b5c23389f90932 0x20fc3a484f50fda) (w 0x85c0be86a082b7 0x23343a481b51172 0x17540ab850b08ee 0x154c2d2819d02fb)))) (q (q (q (w 0x14342fa815b0a9a 0x20fc3f6876f15ae 0x1d2427a84470d32 0x12fc425415b93f2) (w 0x12ec00d84dd1006 0x6663f7867f0c8a 0x6740cc85f702f9 0x20542a685530b4a)) (q (w 0x56c20b83010612 0x26c441f876f08ce 0x231c223869908ea 0x13d424c841308fa) (w 0x23b44fc850b0e92 0x221c56787c682b7 0x1a720bec74902ae 0x1a720adc85902b6))) (q (q (w 0x21642e885a50aa2 0x1d2427a815b039a 0x6b20adc4470d32 0x18f429788510676) (w 0x20fc3f688550d76 0x174414586b502ae 0x111c3118ad30f8e 0x56c24783050e92)) (q (w 0x21420ccc8590b62 0xc6c48b82851772 0x11642d28b6d016a 0x6644568423104a) (w 0xa7c56987370f8e 0x1a44223862302ae 0x1d242e8828b08fa 0xdcc1b488028333))))) (q (q (q (q (w 0x534341421786da 0x95c35587c6849b 0x5340be81ad0f5a 0x138428a884b10a2) (w 0xc6c09b86c302e2 0xb941b381c9038e 0x15242a582171006 0x7340de885506e6)) (q (w 0x55c41f876f0332 0x111c31184751362 0x56c1b6847d0d22 0x2b4c17d873c82af) (w 0x5f61788a9482b7 0x20ca0a0c3830281 0x13ea0abc157118a 0x2bf20ccc4470d32))) (q (q (w 0x2a0445341bd91be 0x3ac05b86f8842f 0x240437a42959502 0x2a0437f80e90202) (w 0x85c36781dd052a 0x146214ac5b50e2a 0x28440ab42fb8532 0xe0e05581188677)) (q (w 0x117622d845d0ea5 0x2a3c07380ab0df1 0x2bfc37c44dd81da 0x194c0db827489f7) (w 0x2b040ab454b83e6 0xb2c1638b0a8a9b 0x1c5403787aa8b47 0xfec1d688268beb)))) (q (q (q (w 0x15f62be81568d07 0xb1416389d30f99 0x1a864ae82748d3b 0xe9425985670af9) (w 0xa144c48b588acf 0x143c361c98b10ea 0x18de31b81568e6f 0x146406f86b50ac9)) (q (w 0x1bc26e4565888e 0x29f42c58ad88e93 0x7cc12b81928b17 0x7845b0476f82b2) (w 0x1eb6483815683c3 0x84a1e1c3c302ad 0x7fc0ab42138ac2 0x80e101815683ff))) (q (q (w 0x55a102c20502ad 0x15dc0ab45898b12 0x15d62ba81568aef 0x55a2bcc57902ad) (w 0x12f40ab457b8af6 0x1f1e4528156897b 0x55a04dc5610135 0xef40ab43b98772)) (q (w 0xf061e08156877b 0x55a1e8c56107a1 0xf1c0ab43c98792 0x8261048156878f) (w 0x55a2c3c58702ad 0x82c0ab420d841a 0x1fb644f81568417 0x55a260c5610981))))))) (q (q (q (q (q (q (w 0x277c0ab47ef93de 0x205653e81569007 0x55a412c86d02ad 0x1dc40ab48339356) (w 0x1dd63ba81568ee3 0x55a41fca8502ad 0x3840ab40e381c6 0x212e564815681c3)) (q (w 0x2b1a0a8c56102a1 0x284c0ab48518ac2 0x2166536815690ab 0x55a3c7c5610f1d) (w 0x163c0ab486d94ca 0x221e59d81568b1f 0x55a44fcb6b02ad 0x2ad40ab48a5943a))) (q (q (w 0x237e5cf8156918b 0x55a476cba102ad 0x14c40ab455d8aba 0x24064f581568a63) (w 0x55a483cb8702ad 0x2efc0ab49ab971a 0x236046815693a7 0x55a4efca7b02ad)) (q (w 0x167c0ab458d8b1a 0x87e10f81568b3f 0x55a2a2c54502ad 0x15845ff49eb97be) (w 0x1fd62b087f493df 0x55a4fcca4502ad 0x1e740ab49d793ae 0x28462b08c148f3b)))) (q (q (q (w 0xbe21f1c3e302ad 0x30840ab42f98ac2 0x4e00981569427 0x55a1fcc3f902ad) (w 0xb340ab42cf859e 0x11262248156859b 0xf3215cc2b902ad 0x158411543cd8ac2)) (q (w 0x28765e981568457 0x55a346c68d02ad 0x2ab40ab4915922a 0x29165768156943f) (w 0x55a05ec0bd02ad 0x177c0ab48999132 0xeee1dd81568bbf 0x55a116c22d02ad))) (q (q (w 0x158455045718ae2 0x189e313815694cb 0x55a478c8f102ad 0x28e40ab46cd8d9a) (w 0x294652881569473 0x55a536ca8902ad 0x15842b44317862e 0x185e30b81568ad3)) (q (w 0x55a53acaa302ad 0x109c0ab490d921a 0x8462b08210884f 0x55a2b0c59b02ad) (w 0x6bc0ab459b93ee 0x1cae3958156835f 0x55a4fbcb4902ad 0x65c44841578b16))))) (q (q (q (q (w 0xfa4344812109f2 0x297c2a983410612 0x1fc43b989350bfa 0x1f120cbc1d51086) (w 0xc6407443419136 0x3ac55482550102 0x21c439643198102 0x2be4055817104aa)) (q (w 0x3b404e80b71552 0x73407480eb038e 0x189a18cc0810632 0x23343dd80c105ce) (w 0x206423b88eb1222 0xc7c43040c18e5a 0x21b408c82848b17 0x21862318a568c4f))) (q (q (w 0x49409380ad054d 0x46408d8281016e 0x156c2cc4871816e 0x71c4e38ba510e6) (w 0x21c416280b7023a 0x11122ccc0b7160a 0x1a442c5489b84b6 0x11e423e84450cd2)) (q (w 0x15f40358a8104b6 0x16640b8827f11fe 0x19ec47e874f013a 0x47405d8c1914c6) (w 0x2c1452988710592 0x2694278458b816e 0x1ac540863104b6 0x145c16288ff096a)))) (q (q (q (w 0xc7c53281710232 0x172408e82350b16 0x166660c874f08ea 0x16643ab8b0314c9) (w 0x115a2ccc2350b16 0x226c54048718786 0x7ac08d88ff00d6 0x15f416481189137)) (q (w 0x162c2cc889b0512 0x299453a4599823a 0x166433d81870b46 0x1a22ccc2350b16) (w 0x2441f780cf0462 0x166202dc40d00b6 0x1672034c58b12de 0xf1c02d40918826))) (q (q (w 0x20c4c2820d10da 0x33e582874080b7 0x1a62c58069093d 0x8c605c83c50715) (w 0xb4a14aca470529 0x90a17ec44105fa 0x7cc222438b949a 0x11f425a81b287df)) (q (w 0x154451a854e8367 0x12d61be85e2893f 0x2bec2c5c0f909b9 0x1eec06c87b48b33) (w 0x41457245e38f8a 0x1df648f877c90db 0x2af244dc2931171 0xa4c225824702e2)))))) (q (q (q (q (q (w 0x6660cc87a8930b 0x9d20aec15d1755 0x8dc2b5427384e6 0x1c8407a87ba946b) (w 0x1ce40508826949b 0x904006823e94a7 0x1bcc0798738801b 0x284c028890694af)) (q (w 0x12a22a6c84b0a9a 0x3a1d4c3a907be 0x2cb409a400f875a 0x5c4549823e9097) (w 0x17244c688b50556 0x7cc23b88cd08ea 0x252c27a86e29427 0x30a53ac93713fa))) (q (q (w 0x108a061c2db09a2 0x209a16dc4f5140e 0x49a503c06f0efa 0x223c04d4a7b8fe6) (w 0x1c07d875a94fb 0x2a2608e89e0950b 0x178a547c4cf0185 0x1fe2549c7bb0f6e)) (q (w 0x27243724a959646 0x1b9412d86649393 0x2a86250870b0f42 0x27bc2b4856d001d) (w 0xdd41bf837b08b6 0x1264211865f0d4a 0x2a4a22dc47908ea 0xb6c371456d9242)))) (q (q (q (w 0x201c41a42db926e 0x19ec18f874e900f 0x27405b88fd1012 0x29740cc41ef83de) (w 0x282c49b8865090e 0xc6c2e8828b16f2 0x41c55f803706ce 0x156c07681cd03d2)) (q (w 0x227410080eb00d6 0x5ac17280b71326 0x25b427984d11096 0x27440e484ed09e2) (w 0xa2c50540378136 0x197c31186830566 0x2b94121860d0c0a 0x8044c9806b01da))) (q (q (w 0x2d6408c80eb01ce 0x27443d787370a1e 0x167420983f282d7 0x66643f89530466) (w 0xa8c37481dd1785 0x17440cc80ff0542 0x16c449880ed0516 0xa2405b8149037e)) (q (w 0x2274075806b15c6 0x139c17289d1016e 0x4dc172816b1832 0x18201bc0370292) (w 0x2cc07580ed1126 0x22743bb898708d6 0x25b449d80b71326 0x134418a836d05c6))))) (q (q (q (q (w 0xdc27583691112 0x21d201bc9d10136 0x15644b68b65016e 0xdc0c3897f1716) (w 0x93408c403793a2 0x1864e8891d13ca 0xde03080370041 0x29ea030c1ef01d5)) (q (w 0x22e4059cae51326 0x71c13e80e701da 0x2cc370416b8516 0x6fe3bb83cc8333) (w 0x2dc4b685a303dd 0x5ac0e6819883d3 0x1d840e4416b8516 0x3b40b58b590292))) (q (q (w 0xdc14581e901ce 0x26c276416b8042 0x6665c58149165a 0x6645b280c30269) (w 0x292c45c40c3806e 0x45a0ccc0b303de 0x8062d1888f1262 0x8401b81990185)) (q (w 0x1d02061c16b0402 0x1ac49881370716 0x80401080610166 0x6664c986768167) (w 0x66458f8ab907e5 0x666100809b0042 0x7ac5058ab90d05 0x239c57287af088a)))) (q (q (q (w 0x39a126c02108ea 0x664126810503de 0x666100809b0042 0x1da44a8831f104d) (w 0x2ec05680ed10a6 0x244407580e9013a 0x1ac0cc424d88ee 0x7341008021049a)) (q (w 0x2d62059c0b30392 0x26c06180b31632 0x2ce01b816b0402 0x30e04d803713c1) (w 0x24c414182a50e81 0x40c16d416b826e 0x5c42d982a114ea 0x11d42e4887502d6))) (q (q (w 0x16c4076802103de 0x7bc26180e708ae 0x4d4061806100d6 0x2a3c010809b023e) (w 0x7a443a4061806e 0x61c4478b8b16d2 0x840598a8f00c2 0x29f44db4061806e)) (q (w 0x2401b8061029a 0x30e231838680c3 0x6ca0b5c0690011 0x16cc42241998a5e) (w 0x7a60358a4e8367 0x7be41c89a70011 0x11ba100c06b1481 0x16c45ac424d946e)))))))) (q (q (q (q (q (q (q (w 0x9f609681330262 0xa8e387847b0e5d 0x4cc47887511081 0x1e945a5870e854b) (w 0x1cbc0f9809d01f2 0x180c2c08a590ba2 0xb6e00481b31056 0x3b407a897d0e5d)) (q (w 0x166218ac1b31056 0x2acc04e872f128e 0x131422f85650046 0x6cc41587db0eba) (w 0x4b409887bf0526 0x8e13e883d0266 0x20ac07680f90115 0x96c3d2408b8366))) (q (q (w 0x10cc109824f0e1e 0x114c2ce83c5080a 0x2acc567845904aa 0x20ac26884d50116) (w 0x1efc22386230266 0x9f40d985b7107a 0x1c3c07c89848117 0x14643d281eb00fe)) (q (w 0x16dc045809d0c32 0x1efc14981b31056 0x8c40e827d107a 0x259c512850c8047) (w 0x1f6c3ae84c50a5e 0x20f40ed81b31056 0x1e243fe407f84fa 0x1fc41c8a230b2a)))) (q (q (q (w 0x2acc569845f103a 0x6cc41582df099e 0x20f423c864f0f7e 0x1fe099812d04fa) (w 0x207422f876d0ac9 0x1c3c07682930c92 0x1fc07a872f01f2 0x188c34c80230b82)) (q (w 0x20ac41b87bf088e 0x4cc098812d0366 0x22e26c849a8047 0x133c09887bf04fa) (w 0x2f5c45b87a503e6 0x8c3df84d1099e 0x95404882ac8427 0x5d411f8315096a))) (q (q (w 0x13b43d2813703e6 0x131426a84cf116e 0x8c3ed875d09a2 0x119442284791182) (w 0x113c30788cf0b06 0x20e41ee845f103a 0x20f43df82930426 0x8e0d9882b04fa)) (q (w 0x8c00481d505b5 0x9f441e82131072 0x1fa011c7bf0526 0x2445b88371586) (w 0x23c42e081eb0b02 0x2074397889f054a 0x117c23486230d32 0x135426783dd088e))))) (q (q (q (q (w 0x20f40d9882b09a2 0x4cc096829304fa 0x1fe01187bf0262 0x20e447881eb0115) (w 0x9f4267802300fe 0xa8a011c7bf0262 0x6cc41580f901ea 0x1a4011407f8046)) (q (w 0x104c2ce88448117 0x20ac26884d50846 0x1fc39482550366 0x9f441e808b0012) (w 0x153c1be815c8123 0x1d7426285a514be 0x7540d9882b0fb6 0x1a6403f87290c22))) (q (q (w 0x20f40458009088e 0x126203fc09104fa 0x88425a85d511ea 0x1d7426288b90ba2) (w 0x1fc2e0883d0fb6 0x4c4096846708ca 0x9f40d9882b0266 0x269c41c88cf062a)) (q (w 0x9f441e84d3099e 0x20ac22f881d0046 0x3b401f407f8366 0x20f403f80090c22) (w 0x117c40e802304fa 0x6cc41584690e5e 0x9402680da807f 0x255c31a896901fa)))) (q (q (q (w 0xb8416f81310266 0x1cbc01f828b016a 0x116422f8469103a 0x9601181b31056) (w 0xa7c1ee861103dd 0x134c267872f01ea 0x9f441e81b31056 0x13d201fc0250046)) (q (w 0x28a437480fb0702 0x20f40118025007e 0x8e0d9882b04fa 0x82012c7290f89) (w 0x268415a403f87f6 0x1b9459583e4809b 0x22e33483fe80ff 0x2aea048c5b50d59))) (q (q (w 0x14c33b40b585ca 0x260c3ad40db8b66 0x2bdc06d805308da 0x2d41b4412d86da) (w 0x4b457b83a500d6 0x14c1fb8088825b 0x2b440104131825a 0x22206dc0db0262)) (q (w 0xcca098c12d00a6 0xb241118385076e 0x4c420483690046 0x4c450083608267) (w 0xc6c1d28133065a 0xf8400440db81b6 0x2a0460c87410c62 0xb24035863b097e)))))) (q (q (q (q (q (w 0x36c202812d00a6 0xb7419383ca81b7 0x14c06d80888263 0x118446c40db825a) (w 0x1eac36c879f0e3e 0x49c50e412d8f42 0xcb41e881250246 0x36c03e80530592)) (q (w 0x4c419941338046 0x4cc02980db00fa 0x1c0e984ee8263 0x253407387450206) (w 0x306422680090232 0x14c09882c915c6 0x1cec335413381b6 0x36c098844d0266))) (q (q (w 0x102401f40db80a6 0xfe1d2806b05ca 0x8206dc0db06d5 0x36c17284091576) (w 0x1d5a06dc3a500d6 0xdac18d844d07fe 0x39c02983a5013a 0x11e432f8669007e)) (q (w 0x39a01fc0db01da 0x281c04740db889a 0x8c17141318e32 0x57601184308267) (w 0x3720d9c0231385 0x8c40a40dd8046 0xe011800283df 0x10da109c023085d)))) (q (q (q (w 0x8c24842218046 0xa8e0118aea84fb 0x100a152c02312f5 0x8c11142ad8046) (w 0xb6e01189ba8447 0x26fa16fc023120d 0x8c1a942e18046 0xc5601189f085c7)) (q (w 0x2082193c02307f1 0x8c13543338046 0x4d6011813484d7 0x1a321a9c0231439) (w 0x8c5e643618046 0xf160118b68870b 0x7921e6c0230ef5 0x8c1c641e58046))) (q (q (w 0xf460118b3c871b 0x5b218bc023062d 0x8c0ab416d8046 0x8c6011823082af) (w 0x212a1f0c0230a99 0x130c07540238046 0xfe62bf857887e7 0x22e42e883df0c65)) (q (w 0x2fb21efc8cf07ba 0x1fc2201c6b7007e 0x84c20144058b62 0xafc32d83fe885f) (w 0x6543ef44318582 0x11ae25e84da886f 0x84a236c1710691 0x11be20182f51112))))) (q (q (q (q (w 0xaea243cab10575 0x11e433484310106 0x10c2243c4870fa6 0x11e455d866900d6) (w 0x10c63e982c1057a 0x2aea248c4870f9e 0xb0415e80eb00d6 0x1c6a25ac4870f9e)) (q (w 0x138c074823b01da 0x2aec4d8862b00d6 0x1c8c3d88475089e 0x124425a80af0176) (w 0x1f8416082c3057a 0x1f9211dc4870f9e 0x2b8c48a4487941e 0x15ba248c0eb007e))) (q (q (w 0xffc3e944b590fa 0x1ac075809d0172 0x197c16082bf0cc6 0x9f225fc4790cd2) (w 0x8ee11d84bf0106 0xaea0a0c1410365 0x16cc3f8423b8476 0x1f2c42e87d704fb)) (q (w 0x1fa415f82bd0476 0x8ee23c864f080a 0x1e5c25e879d0575 0xaf449444bf8476) (w 0x27ac3f244c38582 0x2fd4507814b078a 0x9a40ff820b04a2 0x10643f887010c16)))) (q (q (q (w 0x1a44473806b0386 0xaf423e84751576 0x1f5c16082c3057e 0x7fe11d879704fa) (w 0x106412882690e01 0x138c0e187f1026e 0x2aec34288e700d6 0x7fc3f0847d08ea)) (q (w 0x1e5c16082c3057a 0x1f3c13e87d70476 0xf0c61a41ff8fd2 0x7fc11d879704a3) (w 0x12fc24344c586ae 0x192c34782c3098a 0xafc13e87d710ba 0x267215fc2bd0fd2))) (q (q (w 0xf0c11d8797183e 0x121e15f87cb03fe 0x1f2c2438a510575 0x8ec3cb81ff057e) (w 0x21c60f82de83ff 0x121e03d886e857f 0x1f3c218840503fd 0x1e5c2b082ba83ff)) (q (w 0x7fe3f881ff0476 0x1e5c45480ab0575 0x2d1c15d44058476 0x25ca15dc23b0f2e) (w 0x10640e144318156 0x3f423c87010cbe 0x1f3c16082bd0576 0x12d20e1c7d7080a))))))) (q (q (q (q (q (q (w 0x7ac0ff82c10586 0x1c0403d860b03ff 0x1e5c26184190fe2 0xa7c45c42bb8476) (w 0x7fc1278255057b 0x3d415d87cf010e 0x8ec3cb81c30e46 0x155c29041c38fae)) (q (w 0x9f40e141ff865a 0xb5c3a588548387 0x16d42d98509163a 0x8ee19d882502ca) (w 0xcba13ec3c10d99 0xd2410f813305e2 0xaee11d82c5097a 0x15040948117165d))) (q (q (w 0x1eb42da82c5097a 0x16cc25e823b0692 0x71c0948b148583 0x82c2da854116ee) (w 0xb641a487ad0582 0x16cc25e82bb0eea 0xbc41948132838f 0xf1c09342bb858a)) (q (w 0x7bc35982f70b1e 0xaec59b82d70b66 0x20fc11d82c5097a 0xb840118a208583) (w 0x82c1028b170312 0x16d43e380910b66 0x12f416082d90eea 0x8e0e3823b058a)))) (q (q (q (w 0xb74160c5b510a9 0xb0e0e380230a3a 0xbdc16cc3c70231 0x8ec16285b303de) (w 0xb02194c2c3038e 0x71c011851d05ae 0xb041e683288583 0x71c011851d0586)) (q (w 0x332011c23b058a 0x7ec3e240cd93f6 0x26d443a8134838f 0x1b7211dc1871716) (w 0x1112160c7d901f6 0x2362161c70b00de 0x3aa194c0fb0686 0x8642e3433b8156))) (q (q (w 0x111445c825f039e 0x3e412d84af0e2e 0x12f42c742198386 0xf36077871a8687) (w 0x2a1a202c0f7127d 0x12d647f8133062e 0xb6647f82d90819 0x12f41e3890d03dd)) (q (w 0x12d41dc840c897f 0x4621dcc8ff062e 0xee41a488ff097e 0xf1c39544b5897a) (w 0x23fc25a811905b2 0xb6625e83b90692 0x111c3118b9110ad 0x1f2451b87388773))))) (q (q (q (q (w 0x65a25ac5cb0efe 0x26041b98b0f07b2 0x23c12c84b5106a 0x230423e8729043a) (w 0xee4223862308f2 0xbc2dc4197900a 0x215a1ecc1c30062 0x3fc4a74197832e)) (q (w 0x6fe0df8456896b 0xd7a25fc99f01d5 0x19821dac3b5091e 0x221421083ff1506) (w 0x2edc3b143ff8386 0x203a210c10f022a 0xdd44e444c39366 0x2eba262c89311a6))) (q (q (w 0xc7c50041fd83fa 0x13464508008899f 0x2762269c3411171 0x7cc17d44d5836a) (w 0x10ce219890085f7 0xad415981590091 0x1d7a024c62b0b9e 0x20c16f415983f6)) (q (w 0xfe42d341fb8172 0x19bc47580eb00a2 0x114c22c881305a6 0x7ec3e283c90172) (w 0x16cc05c883112d6 0x2e44b58bda83f7 0x215c0fd85b31062 0x1f1c506857c83f7)))) (q (q (q (w 0xfe61e481fb000a 0x8cc0d283950bbd 0x282c3af894d0b6e 0x15e41f8813305e2) (w 0x1ac422b89f508a6 0x1f1c1e4857d07f2 0xe2405c800503f6 0x15e41f8813308ae)) (q (w 0x27d4229857d0d62 0x7ec00287c707f2 0x27020fdc0b90792 0xf5a1c4c00515c6) (w 0xe56083883113da 0x8f6253823d07f5 0x213c2f7831b0545 0x1442484c11826))) (q (q (w 0x2e4144817103f6 0x566103815887af 0x2d5c3d581f30935 0x26740fd800917aa) (w 0xfc63e280b90eee 0x1ac36381370211 0x2e43bb899d01d6 0x7ec3e281f307e2)) (q (w 0x4245ab87aa8213 0x22e4076889c8213 0x1e603c82da87e3 0x1c5403c803707ad) (w 0xa2c0d283f104b6 0x27d40fd82830512 0x26740ac87ab130e 0xe2408480b90eee)))))) (q (q (q (q (w 0x4241c4875e806f 0x2e43bb899d006e 0x13441ca80e6806f 0x19b422c81b51002) (w 0x23dc03a8083088e 0x1e605c803712d2 0x1e400481f708ad 0xe243bb80b9006e)) (q (w 0x266c12d8714806f 0x2e0203ccb570f56 0x1f1405c807912e2 0x7ec01b84750b92) (w 0x17201bcb570f56 0x187c41840798bb6 0x2ac01b8075112e 0x4145ce410992d6))) (q (q (w 0x1ad418d80c6820b 0x111c24e817117aa 0xdc04e8823048e 0x31e00487c50532) (w 0x14a40ad817113e5 0xf941b683670636 0x31c50c82fd0082 0x208c41d876b0682)) (q (w 0xdc1d387c5013a 0x1d405580cb0e6a 0x25ac08481051062 0x180c03c87908083) (w 0x32c1ea844709a6 0x41441880410682 0x2ac3e287350212 0x1dac4b5809d074e)))) (q (q (q (w 0x70c01b88231076 0x1e60a689f68083 0xb4a063c08305b1 0x1012065c89701e2) (w 0x15841f640f184b6 0xb34419820b0af2 0x220c28c4109878e 0x1cd41a080a1079a)) (q (w 0xcec223862304e2 0xdc41180410e2a 0x56e12d83cc82b3 0x1eac22386230e6a) (w 0xcec020871502b2 0x7ee4a1800882b3 0x1bbc4ac80f1056e 0x90c39a8137157e))) (w 0x3c638a825b02b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,98967590600851),(3,9799073808),(4,1425454),(5,411078048925822023393198867443441444667426),(6,767611684168065468537604784168),(7,6937391256114866212516770131591240),(9,995415378846400626),(13,827043686533867342118183862342),(16,1753174),(17,1058472921126355058),(18,8855274856800871374880),(25,85772108693537),(26,106664977424530),(27,131956093378672),(29,8892262985417624748168),(31,14161666199),(32,131951664193648),(34,2312442300355490579888528234397719),(35,129206509478033),(36,8782565638935489725668479102959648),(37,12215083062),(38,11806997166751857737760),(45,968376734557823090),(46,25942769225122153660669548427196984680334556897306),(48,8523359635189950996526),(49,65288783476248604570755208),(50,73752592536779443454320793),(51,837755302798901281),(52,14429937839),(60,1040432130981781618),(63,106393737249296278226206736),(66,8486470661088258408595),(69,1932094273424539674),(70,134150553231474),(71,1490998),(72,129207717347474),(74,1117024664486953106),(75,8855473083357954695207),(77,15705333875),(82,122407096840672632358789126),(88,34155733486838173957218329),(89,614088082847680097930114859123),(90,109407246106646),(94,102816619053134),(95,8486511180284925698087),(96,1008926175781945440),(97,12765664862997775097882),(99,1058472920454684786),(100,129204025663563),(101,871582331249567652529100824664),(102,39881383673102817684724572557071204399),(103,14429601846),(105,465519862336850895076083253388),(106,66497783078335928956305556),(107,4868332967908058817414852222648336),(108,508960090113040416),(109,120410684874912),(110,9150666051479267770566),(111,50583642456090),(112,990912325082046578),(113,9003029041347177382002),(120,6491138668534122930094730864156694),(130,15100747923),(132,118209782112370),(134,1196067),(139,13020487826),(140,13020520594),(141,13020586130),(142,1859730),(143,1121523315976298665),(144,14905419600110310195234),(145,13020504210),(146,13020536978),(147,13020602514),(150,7140002459412134470337658932871200),(152,74961444416261848979669079),(153,116561924391106),(154,98967791960232),(160,71032693914591963844755650),(161,87971467567251),(162,1085494518957334697),(167,1040455772025569454),(168,69520097640890996886749299),(169,126456052383911),(171,9150643533480057020530),(172,1080946383806922811),(174,977399330331181209),(175,1277980),(181,14429937710),(182,9187564043223227007144),(183,136355549880457),(186,2292177234606626555610944911048738),(189,968361891150438433),(190,1085494517682487497),(191,747805852612901954708832616486),(196,102266259734699),(197,128654538801323),(198,128655344107691),(199,128655344124075),(201,52174349017582079009859655311515041832),(203,9150666037732418379808),(204,517976086736068650),(205,53332219985949),(208,8855486620552029077654),(209,128654740144299),(213,851278747609153692),(214,1080993118353318063),(215,1117016967099867250),(216,1080993118353334442),(217,1013429227600052418),(220,32438948864047),(222,481935193277063238),(223,8634062632476034154611),(224,1085468127255675049),(225,67),(226,96218676338727),(227,1080964527627829306),(240,1085496714558021798),(241,127005338443921),(242,1085466478256726191),(244,270359),(247,9150643533480191475826),(251,1058448728716075162),(252,2312442301262406305528384630046738),(253,11140472878),(254,6863017558367844589683),(255,1085496717980950735),(256,10335035415),(257,102816485367922),(258,99517816004722),(260,102816619585650),(261,100617327632498),(262,102816350888050),(263,837769598330101906),(264,950359589014364275),(265,1121515618656944322),(267,123709487718424),(268,2028481148238765635688335702958102),(269,3579078221850168655904),(271,1058472919582457970),(272,1121515617918664857),(273,1085484072456282306),(274,11031603344631304355874),(276,103916131229862),(277,616564265231618840321659682931),(278,842273745968218226),(280,1040451924875460755),(285,129205167055002),(286,6936868843000473018281953585455155),(291,32989308600346),(292,132506654728361),(293,824256598410469415),(294,1013428126208950305),(296,8486488680436113793138),(303,25841274978329),(309,1121498023584948377),(310,136905372786883),(313,777501306705948848661551530011),(317,32438948806682),(318,1121520566324584562),(330,15101255704),(331,1711431637256331309),(337,986402131405193370),(338,98968060395688),(342,119311441748175),(344,1441214007192518703),(348,120960977100914),(349,8671010162719537586375),(350,3758358557),(351,120410953146482),(352,123158389719073),(353,67705454141011038229159986),(358,118761685409906),(359,107214867447922),(361,1585320401323098144),(364,1058472920454709362),(367,986406526230118514),(368,98967590625448),(369,986399382491603098),(371,114860719424482289627127837),(374,1053965468308422689),(379,117661570236615),(380,69521278376644494559953011),(381,517946396431851546),(385,108816532138533191453835302),(387,1117021362931507255),(389,15101288605),(390,74961665925842512922214550),(391,1008919575893114927),(392,2028466291749516060052333485178886),(393,8855495625550381531290),(394,8670956116774760267930),(395,8671010165468115255410),(396,1008906933590188128),(401,15100682267),(402,12987016787981838319633),(403,6936818041063652671602),(404,4169401060403506970641),(407,119860593524939),(408,131957167505568),(409,8892389096105144869032),(410,1558296054712582170),(411,436899196801646618),(412,55497419007054343473973257905663180870),(415,1414162722278776874),(417,9150643533478043730034),(418,8080511660134721077297),(419,8486322008206566809616),(420,129207784546474),(422,856720401243413320762238025787),(423,2029358041783033077782),(425,8043744285425212391538),(426,981863890114265121),(428,1053965467771551777),(431,1504246261309063238),(432,616562451916671906465533198450),(433,13960339651),(449,106664104796315),(450,98967926169768),(451,12765664863547799822362),(453,30790016876566),(454,8523382166934332653713),(455,12765867533777435844687),(459,981870487184031777),(460,12618090910408166268998),(461,1085496717980590253),(463,1008923428546789520),(464,981870490875019297),(465,8855446083207043825808),(467,131953945960560),(468,517967839459205205),(471,1085496717980852429),(473,1058466873409659027),(474,7018540696129529434651006299881542),(476,1117024653010133024),(477,842273747109036146),(478,120410819158130),(479,806229552631603247),(480,117112149532786),(481,120410953375858),(482,98967590600871),(484,120410684416114),(485,981902380739747986),(487,111829881547431942942285874),(488,1058466322848432282),(489,100616052621459),(492,1751943688910815250),(494,62129588371516),(495,34458555305117729574633504),(496,8338914727845095194738),(497,136352462159986),(498,1585320401323032608),(499,8670811983992618975386),(500,14942313105852063088706),(501,1585320401323098192),(503,517946396499173398),(505,14161338522),(506,873798944970596518),(509,1540278906820018198),(510,1540279456911474710),(511,31606088075224252808746638118886206336143609446406),(512,3221487645),(513,127008090284239),(515,3984911101120263831612),(525,123314123386405014953541657),(526,34155733468823775514845216),(527,247614909629780805311978291224),(528,1612415116274950179),(529,53332488683552),(530,1414215499172503594),(531,968391028141899890),(534,1116992773347049504),(535,9187518998432672481474),(536,12282208403),(537,9187464955233519714418),(539,2150183024433192946639856491315210),(540,1117015867454570701),(544,3579082729847909646368),(545,12987016787981636993041),(546,30790016974870),(547,413),(548,8633950027639795433586),(549,3959816224),(551,432),(552,83572681875485),(555,1053962723422486682),(557,36225803605551179217215329625262260241),(558,117269494288334069109948482),(565,8855495628301308387442),(566,129207784546347),(567,1121523315238363330),(569,62129386946608),(570,420),(571,416),(572,428),(573,118210050629785),(574,424),(575,846853145309220565352855535686),(576,63778184716348),(577,871584748658485019619367772192),(578,1504253408134668358),(579,120408805449881),(580,12765628834750780792858),(581,34156102444237646553415709),(584,8671010159969885700210),(587,1080959577744703520),(588,53332220182560),(589,3959832618),(591,7464206541237453734074509424951330),(592,123155504037921),(593,62129588469840),(594,123155100475417),(596,63779392733266),(598,1080992568462647392),(599,53330005327897),(602,86321730314385),(603,194620672491619),(604,194621209362531),(605,194621209395299),(606,129208120270962),(607,120409006719034),(608,15436898419),(609,8486511197880870289497),(610,37222724827711275799777736282075684896),(615,481938492550168655),(618,1035928531555762223),(621,1080993118353580239),(622,123155503128600),(631,32438814507037),(634,53332488618016),(636,1621353597059530792),(637,968361891352215576),(638,1116992773347270679),(643,8670987630975357657242),(646,15052993577442286829634),(647,16644530331),(648,7785513052),(649,32989040082969),(651,58830449360938),(652,32989308665882),(664,6567554351181762887706),(668,277331515939561726010775109666),(669,1085496717511073962),(670,15100756121),(671,481935743771099215),(672,131957301805228),(674,9187537021625127215218),(677,6369444173129812637842476311650351),(686,8338874179505261527154),(689,508960089508675613),(691,97863179329587),(692,1666451723256750181),(694,72543814282106354799935546),(696,846779546565009522),(697,62129588420650),(698,134155586912370),(699,134155586650226),(700,134154512908402),(701,1099002567986659442),(702,124258908258418),(704,481918149437308975),(706,1675403390463148084),(707,136905641074802),(708,136905640812658),(709,123155503652897),(710,8338910223695174844530),(711,1117016964482875506),(715,1058470170803519662),(717,8338910223695779127410),(719,126037084249176273226006554),(721,129205704024239),(727,62129588273200),(732,14351864145614343323654),(733,126458200187082),(734,113811803005103),(735,14315123789751604543522),(737,14942159955973048975366),(738,15089733908562725388294),(739,15089887040847405711394),(740,3449143),(741,62126366777376),(742,2842939),(743,3547451),(744,4026925088),(745,12349530259),(746,15089945614031377539106),(748,3350811),(750,3514653),(752,14499591230488700059682),(753,72543814246066556087255072),(754,14794739135668052885538),(755,129206173704365),(756,3187043),(757,14315123789751940145186),(758,10884029392041627942946),(759,517972787932512298),(760,3186987),(761,262473513392659557448776220682),(762,8855256894083166822423),(763,3350827),(764,2213825487468602114080),(765,2548015),(766,3481903),(767,3547439),(768,26391433527334),(769,53330273763357),(770,3383607),(771,14429716627),(772,1053968771273375951),(773,1121496924475826326),(775,3547447),(776,62126433886240),(777,3350841),(778,16644759703),(779,4685796232327918672648607372558450),(780,517946946456313882),(781,846820508149126327687409426454),(782,129361814882669232803545114),(783,15100747926),(784,1196133),(787,873801694353506418),(789,3547457),(790,3187015),(791,12618009843415447429145),(792,15436234854),(795,842266599142613106),(796,15052993570294320398402),(797,16107323504),(798,7707597932361278720592461202784322),(799,15100993689),(800,106394622693045905440645152),(801,1049465722005741770),(803,53332219789341),(804,14698127513),(806,12282232985),(807,3514703),(808,3187027),(809,11437499272096421175334),(810,15100780694),(811,3383639),(812,1121523865060548665),(814,8671005667366717218987),(815,3514711),(818,30789479956497),(819,11812552750),(820,3514715),(821,10470178844),(826,96768432398353),(827,2031762),(829,15704670314),(832,614085967264501865862002835606),(834,3481959),(837,35365286459720864111280180),(839,3416427),(840,3481963),(841,11812519982),(842,10336018577),(843,108211921663782136115421222),(845,61146779970955291979548794257175543842),(846,132506252238926),(847,3948067152569081397327),(848,427411269541433626037819477481425268195334),(849,8523229028602338467990),(850,3449203),(852,11806956639300933353504),(853,282284485096417928274269052962),(854,131957167505554),(855,100949475365906288218857546),(856,15705358563),(860,11806425144171730042905),(861,15200626076826045120544),(862,12986944727088460570656),(863,102814874517649),(864,109962371203209),(865,1116995523670524058),(866,100615851237521),(867,128655344132262),(868,118211795427475),(869,4243215057748501389391),(872,16644284571),(874,1441184319505956881),(875,126454307012669),(879,62126433763345),(880,4026990640),(881,72544183262030423676157994),(888,1040432681274695833),(892,10201743384),(893,31738066224965565326655522),(899,7870322672225898957079418149060642),(907,1010189298781438891347935494169),(909,1441184320109936669),(910,2028481140682278259793357674094618),(916,62126165450784),(926,1558298803491651610),(928,12215009334),(930,12483444794),(932,8264825939997686505495),(935,13825622094),(937,14315123807345938333762),(938,123708951314577),(939,14630928474),(941,15033581664),(943,1053945129088696474),(946,1080993118353596618),(950,1310747),(951,52174531574135881641439197620817240110),(952,124259646742642),(954,124259109585010),(956,1121523315976560841),(958,517963990832963606),(959,1441214006319906845),(960,102814606041174),(961,8634062628076712550547),(962,1657439569421631536),(963,1058472368820109487),(965,1040455772025577647),(966,517964540790104090),(967,121510196109427),(968,53332421509149),(969,4237277715955412646778460564567175162835099682),(982,1062978720179241074),(987,7896044216647773003834),(995,106665178718322),(1014,103366643572850),(1015,1017933926604423282),(1018,6863017558368448749683),(1025,842273746773524594),(1027,136354476015709),(1028,12765664862997775466522),(1029,1080959577744670752),(1030,8523418198480667705551),(1032,8634085150470546735193),(1035,14698602679),(1037,8670987641972487307438),(1042,1058473471284658290),(1049,101167351881842),(1064,6863013045421294633075),(1068,1121520564580032626),(1069,14429659281),(1071,102265050824736),(1072,481935193209544730),(1073,13087408144),(1074,3758489632),(1075,120410617757883),(1076,1842027227269890082),(1077,103367400792108542871592982),(1078,1117016414861140025),(1079,120407060586646),(1080,8634062633025789968498),(1081,14497276099),(1082,102816485294234),(1083,30789479899153),(1084,87971266240659),(1085,594245071879327059109264850984),(1087,842272098311438490),(1088,15839617219),(1091,71032952232058840738758770),(1093,58827831918639),(1094,15235211415),(1096,11142297321521979711530),(1098,1441214006924009504),(1100,126037084249175721389563930),(1101,3959881760),(1102,1310867),(1104,1080977169931173935),(1105,120960977617043),(1106,1099002566443196530),(1107,15100723345),(1108,14429905050),(1109,175925820325936),(1110,53332421574688),(1111,132502896615594),(1112,129204361732241),(1113,116010826260627),(1114,517946396431958042),(1116,4026990624),(1117,14429716633),(1118,486447589735653418),(1119,14362493014),(1120,3514721),(1121,1585320401255989280),(1122,842274297670320242),(1123,3481935),(1124,8523413693780991590574),(1125,3383643),(1126,3416379),(1127,63779258589244),(1128,102265118744634),(1129,7600761199081552543776),(1130,12987016787981838704672),(1131,123155772080189),(1133,12987016787981637378080),(1134,1657386792460754961),(1135,16644595826),(1136,53332421509152),(1137,34154183771167204275593238),(1138,1085496717980573866),(1139,3449175),(1140,1040432131183337622),(1142,1098993770350174322),(1143,106393515591103980252037152),(1145,7248511035),(1146,123314123386405015691821122),(1147,14698373270),(1148,12986944724889504055321),(1149,53331682918429),(1150,12550627418),(1153,463919145969901590),(1154,12282183766),(1156,120410952958099),(1157,62126366654481),(1159,1053962723153625235),(1161,132502896590993),(1162,1058472920119394418),(1163,1058449279075868826),(1164,465522895143708307142464802077541291606022),(1165,1085494517078286505),(1166,127005875364010),(1167,343),(1168,1008908581313396769),(1169,84672664223889),(1170,128653330300989),(1171,15503745190),(1173,8634112177563386011744),(1174,103366643630227),(1175,8670987641972487217325),(1177,11140997169),(1178,3481969),(1179,123159933321309),(1180,131957301846188),(1182,94909827478771122207686703),(1184,120410080493651),(1186,72544220164525770350887084),(1187,118208037339289),(1188,8486484158686758821927),(1189,123155772473377),(1190,120409074057386),(1192,113260167282749),(1194,1080944178877554720),(1195,14698373280),(1197,1035946125889749142),(1198,2028404386284037923462673126735878),(1199,120407261913235),(1200,123160000421984),(1201,8855446063958139985952),(1202,136349642858551),(1203,1012669108237898796818969673760),(1204,120960977617083),(1206,13020553362),(1207,14429667475),(1208,1261591),(1209,12282183827),(1210,13208332681418425950255),(1211,129207314800711),(1212,508965588275159088),(1214,14698152093),(1220,12685009069),(1221,11745444009),(1222,11585073225236054728730),(1223,8486488680436113793171),(1224,13355960682153647882282),(1225,12550611091),(1226,100616455323795),(1227,968389381022212249),(1228,14698438810),(1229,14698094739),(1230,1058466323049865370),(1231,120409006759994),(1233,131951059410991),(1234,1396207697464320022),(1236,12483526717),(1237,1017916332539568242),(1238,136352462463122),(1239,1657386792460615728),(1240,3449191),(1241,8486511163792654278743),(1242,102816082665626),(1243,8523413693231168676015),(1244,16711704672),(1246,15101304986),(1248,14698070163),(1250,136351858401432),(1251,126456052441258),(1253,16644792503),(1254,66194370657973198062354454),(1255,123709756686490),(1256,1695939),(1257,1017933924859535474),(1258,1035928531287408787),(1259,8486344547653704138866),(1261,1657386792460615727),(1262,113259496734767),(1263,1121520564311597170),(1264,1040455773099507878),(1265,8855274878243026100282),(1266,106664910217367),(1267,927843787483856943),(1268,15100756113),(1269,1058472919582482546),(1270,8855446079355061403737),(1275,100616455217266),(1276,9150580471538589524082),(1277,981897974974750798),(1278,1080987069696835665),(1279,128657693171867),(1280,53332421525578),(1281,120960977551507),(1282,127007620407462),(1284,175925618802717),(1285,120409141239986),(1287,1630365194696540234),(1288,7785363769252576936051),(1289,6456878372194774949914),(1290,13960241230),(1291,13960339531),(1292,10268885137),(1293,132502896558225),(1295,1058473471284396146),(1298,13577312604388663763017),(1299,12550668445),(1300,12550643857),(1301,15100780698),(1302,13577312604388730871887),(1303,14698127505),(1304,1085494518957400233),(1305,1310743),(1306,111829918476946136319320103),(1307,15101026461),(1308,8117553799512282644594),(1309,1040433780786323629),(1310,113811735830679),(1311,108202661326189092844003375),(1312,10335993889),(1313,1010265461218782103974638534688),(1314,846779546565034098),(1315,15101255833),(1316,279807395206457740615961870370),(1317,1261601),(1318,1008908581581832225),(1319,1228833),(1321,1117012564824776731),(1322,8670987648019868508330),(1323,136349912006689),(1324,481918149437284378),(1325,10738647067),(1328,136349911621725),(1329,8670987648019868377263),(1330,6899902032168378056819),(1331,13577312604388260962351),(1332,32438411829274),(1333,128108541165735),(1334,1058472916428152946),(1335,1117024664486862994),(1336,50031738830877),(1337,11807033183451094679607),(1339,136354475409441),(1340,1657421977235578960),(1343,11437373171306787553299),(1344,14429642776),(1346,123155101384737),(1348,1040449175492542610),(1349,481917599413043247),(1350,1085496717980950733),(1352,123155772538913),(1354,8265105228602035347534),(1355,8634112156672665083962),(1356,106664104763543),(1357,1085474174569488529),(1358,127008761258150),(1359,136355885252797),(1360,8264961083726608728111),(1362,123160000331809),(1363,70726329902555008782991400),(1365,1058466322848080019),(1367,100615784161308),(1369,508960090381312032),(1371,100615448174625),(1373,47834259308566),(1374,11409432625),(1375,10537353361),(1378,8560329705972183711912),(1381,1585320400987529296),(1382,123707340333203),(1383,175925820325920),(1384,123159731953760),(1385,175925820260384),(1386,1008926173768597597),(1387,14942313113000029519938),(1389,70730425516595134570651674),(1391,1657386792527921199),(1393,13020586135),(1394,136351656902713),(1395,130306826453197),(1396,873801694353506455),(1399,4169446089802912104465),(1401,1040432681274695830),(1402,100617059377297),(1404,123155704971322),(1407,118208238690451),(1408,14429937811),(1410,14429905042),(1411,13020586138),(1413,1058470170803527855),(1415,12987016787981905813536),(1416,106664910217370),(1421,11807033179050565034016),(1423,1117015867252736089),(1424,120409543729307),(1425,7896134288640320413774),(1426,100615381467222),(1427,8634085116382599127127),(1432,11208376398),(1434,8855364996965891448886),(1435,8707921672962785788108),(1436,120406858768467),(1440,108202698242195238399959087),(1442,119860794867915),(1443,100616052646035),(1445,100615851294873),(1446,8707921672960638042284),(1447,106664910250135),(1449,1080993118353195178),(1453,13087727702),(1455,132503701938349),(1457,103366643605651),(1463,1711429987989159965),(1468,131951865233469),(1471,1040449723772100783),(1472,11437499272096421175318),(1473,34155733486838174024327200),(1474,1117019163639275559),(1480,1441214007192444960),(1484,968380583989420183),(1486,10738671763),(1490,15571148995),(1491,12282175521),(1492,11806997156850347401248),(1493,247617327739620402908436430882),(1494,127006680727726),(1498,85771571437601),(1501,84122707042331),(1502,1080992567254687822),(1507,111829881506892948957519927),(1509,1053962166686457949),(1512,1117021362930966571),(1514,8855491099955487432747),(1517,1080947480969617441),(1520,927827291655610446),(1521,1080949679992873053),(1527,8670987648569691291822),(1529,8670987649120252543122),(1532,120408805474451),(1533,136353267449903),(1534,10537345171),(1539,106665178751155),(1542,1360149213027319846),(1547,16644964449),(1548,13892968594),(1550,12550627356),(1551,120410953146523),(1553,118209782194321),(1555,102814739865633),(1556,85771705655329),(1557,109412029908202684592807978),(1559,16644497562),(1560,11807033179050497925152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32e41889ed0195 0x13c035804101e1 0x113c30784470c46 0x3c60ac80810f56) (w 0x5660788b010f89 0xdc4118bdb1159 0x1040ac89ed1062 0xf4c083804c82b3)) (q (w 0x144c31187ab038e 0x10438a8b79088e 0x56407887c5016e 0x3c43e280b71496) (w 0x3c43e28159146e 0x1dc105860a809b 0x60e1800080ef 0x1712078c1c30b85))) (q (q (w 0x70c1f441598386 0x71e0e1875282b7 0x16e214cc1c30c71 0x70c31e42db8386) (w 0xcee0e1868a85fb 0x2b5a1a0c1c31491 0x70c28643898386 0xf1e0e1895c872b)) (q (w 0x2921e6c1c30f25 0x70c20d40a58386 0xf560e1841e87a7 0x1721ebc1c311e9) (w 0x70c521405d8386 0x5d60e1817487d3 0x1c721f6c1c30e2d 0x70c5d543f18386)))) (q (q (q (w 0x10160e186a087f3 0x18ea0e1c1c308b9 0x13431d441b806e 0xed41ad88e0883f) (w 0x11764568822876b 0x2ca24ec48d0b15 0x4a40a940b380d2 0x17440ee86f282a7)) (q (w 0x1e5457786d8894f 0x2fca268c7ab0f52 0xece501811d0766 0x74e00381d30569) (w 0x93a269c6c70011 0xff226cc2090ae2 0x7413b44e3923e 0x2ce416944e784ea))) (q (q (w 0x18a432b88c107fa 0xb1406e43fd8c46 0x227460c40dd85a2 0x142603a8a1889d7) (w 0x12d2286c4bd0ab9 0xb3c08c44b580ea 0x14a64b882448a3b 0x22d423a809d0b92)) (q (w 0x4dc3a281f302e2 0x47408c82c509e2 0x155e2cb818e8a9b 0x9e613c85cd070d) (w 0x155a069cb4b01a5 0x4742a687990f16 0x153608c82c7058a 0x1e2c0c789eb0311))))) (q (q (q (q (w 0xb1408e854d0a3a 0x116a0c7c119058e 0x1be43ad86dd0832 0x1d5c07e810101fe) (w 0xa7c0e9445b81da 0x28520e9c0ed020e 0x2b543c8853f06da 0x19ac0e9851d8eb6)) (q (w 0x8d406784d708b6 0xb244338757075a 0x2d6c2238623058e 0x474162878b0012) (w 0x19ac28e875683a7 0x14fc34e87ea88b7 0x19ac22d846316de 0x2b4069445b8eae))) (q (q (w 0x111c35a81d308b6 0x219c5ad8757075a 0x19ec09782c70592 0xeec0c281a7034a) (w 0x2e92069c119031e 0x75430041a78aaa 0x5c40d3863b03a7 0x4dc16385210012)) (q (w 0xb143c5818b09e2 0x34e0698119023a 0x13c40c081650789 0x596162814f174a) (w 0xb240b282030af9 0x6d40348060834f 0x69c0b2814f025e 0x63c08c82c5023a)))) (q (q (q (w 0x16c43f940d381a6 0x4f40e9800882cb 0x1d040b2863b0012 0x464069863102e2) (w 0x41c56a878c834f 0x3ac35f80e9013a 0xbac1d68abb00d6 0x219c0678757117e)) (q (w 0x8d44e8874f13ba 0xb2408e8557034e 0x18c40048119058e 0x157c3f541a781a6) (w 0x1a7c35784f306da 0x10ea0e9c31f1682 0x1e0443985750b26 0x4743ad81d3117e))) (q (q (w 0x219c3ab82d505a2 0x1fca0e9c2c70592 0x1a140e982c58b66 0x277423c847d0c9e) (w 0x19ec0c581a30352 0x155c1dd87410012 0x69c08e8119058e 0x62e1ab80d30c62)) (q (w 0x41c073827f0af9 0x155c1ab82c913ba 0x240d3811d058e 0x9fc29441a38232) (w 0x15fc2e4857b03d6 0x1d5c22f851108ea 0x14b40d1875b10ce 0x4f4164818b0a42)))))) (q (q (q (q (q (w 0xb1c2ab83bb0e82 0x18c40d3811d0232 0x1f320c5c00901a6 0x4640c581a393a2) (w 0x68e0d181188317 0x69e13d81eb0af9 0x54e0c681530d8d 0xb2408e82350ab9)) (q (w 0x674024418d8232 0x117c149844b11e6 0x1d143108171031a 0x157a0c6c757089e) (w 0x1b740f38a1b14d6 0x14b41b683750fd6 0x22f434f864f0d5e 0x19ec45f8479063e))) (q (q (w 0x6341dd85a300d2 0x34c31881a302e2 0x1a60c581190eae 0x6363ec82c50231) (w 0x1d6a034c11900d2 0x19ac0358655076a 0xbac36583ad10d6 0x193c58288bf14e2)) (q (w 0x67623c86690cbe 0x251c0ac83ed0df1 0x21ac12288bf027e 0x19ac515875b12e2) (w 0x27400b80a30142 0x6743a088b503e6 0x30ac3f381870e8a 0x11d432f86910b92)))) (q (q (q (w 0x5c4034847908fa 0x18c40d18621021a 0x4640c5875701a6 0x234445a82ce802f) (w 0x1d04525809d015a 0x1a600b811902e2 0x28ac1af84950eb5 0x1d140d3809d087e)) (q (w 0x2aec32783ad0776 0x22fc175890308f2 0x4740b88069160a 0x34c31881a30592) (w 0x1a600b81190eae 0x1a408c8c290319 0x5c0768a33002e 0xa7c1f885d0802f))) (q (q (w 0x2bc534866a80d3 0x1d140b88999013a 0x5c16382c910ce 0x20c11840178232) (w 0x34e00280168147 0x236c10e83090df5 0x188c33682b5056e 0x6363518af28317)) (q (w 0x154c2a8819f0315 0x8bc11385788317 0x67e57f875a833b 0x15ac16d84cd0b7d) (w 0x4440f9817302ee 0x6a64cc8ae2834f 0x91c0b98177078d 0x5de22785cf04ee))))) (q (q (q (q (w 0x90a0e9c46302bd 0x12f456242278bf6 0x8c61798132845f 0x163a13bc3890241) (w 0x39213dc11d0236 0x59c1c242c58f1e 0x1a0b3c1c90396 0x19ac07980ef042e)) (q (w 0x3b448489cf015e 0x19ac17d808e8393 0x2740578c1f133e 0x7241e180ed1212) (w 0x1d6a0e4c0ed01ce 0x724076890902f6 0x2bc614896082f7 0x3b448481c902f6))) (q (q (w 0x3b445d8a9082f7 0x724076819e8393 0x293c03e849c842f 0x5a400a4217842e) (w 0xca00ac039007a 0x3dc14a4039948e 0xe40768aff000e 0x103201cc217000f)) (q (w 0x16cc0098615058a 0x22009c0ed0962 0x10ac30a403d9226 0x52009c013114e) (w 0x3b421481b30696 0x27fc4de4015858e 0x54258889d0122 0x3b40098755058e)))) (q (q (q (w 0x24cc2d7401390b6 0x18ec49c85250cf6 0x47400b8117024a 0x3b4303839d06da) (w 0xe445a284ab10e6 0xe410b817b0026 0x186415583ee8027 0xe650d8008802b)) (q (w 0x932048c1e70011 0x1e003801310b6 0x3e40cf40f78392 0x1c07b847b09ba) (w 0x2532003c0ed0026 0x96c1c540138352 0x1ac540813d01ef 0x232400480e90c62))) (q (q (w 0x5a608e87411832 0x1ac54082190ead 0x43431080e912fa 0x1d040b4874f15fe) (w 0x2407f8aff1846 0x183c0e2824282d3 0x113c12d84af00d6 0x5a442d84fb01d2)) (q (w 0x2bfc0cf8741002e 0x90a07fcc2301fe 0x5a60358a8104b6 0x1042045c31f0115) (w 0x19ea0bdc40f055a 0x19ea0cfc92300ea 0x3d4399819f0156 0x67e24682ed06b2))))))) (q (q (q (q (q (q (w 0x7600e801f0a2d 0x130a00fc1810011 0x26d4004418185d6 0x6ce14985128353) (w 0x28fc12281eb0acd 0x1b2c3d341c5827a 0x2a0e4c79b0f3e 0x8ec004400b851e)) (q (w 0x85e14986a883cf 0xbfc007862d0385 0x108c24c865f0732 0x28ec004400f88f2) (w 0x8ee41980348387 0xdc423f8651038d 0x239c463848508ca 0x11d423e84230932))) (q (q (w 0x1df430d87f6838f 0x72423a806f11ce 0x93645780088393 0x59a14acb0b0011) (w 0x59e0a68af3031a 0xab60f983ad0f71 0x112c56782a90edd 0x11dc46684470c46)) (q (w 0xf7a162c5cb0553 0x20c441782d18526 0xbda16ac7591052 0x9a437842ed85ae) (w 0x1ea424587aa85e7 0xbee3cd87950e3e 0x1e543d482d10f55 0x5d217fc7a30e7e)))) (q (q (q (w 0x17b400641758d56 0xc260e78048801b 0xd2e25d81590cfd 0xcd21acc1cd0ccd) (w 0x217a1adc4f506b6 0xa4c4c6435f84aa 0x13fc41243898f5e 0x82c3ba813305e2)) (q (w 0x12f41d788df07c6 0x55c0a283528717 0xbc409983918782 0xf8c1d7839b06d2) (w 0xe4411142f1897a 0x12f41cd83e305e2 0x1dd410280d48447 0x29b402f82bb0ee2))) (q (q (w 0x88c1f1814f0b2e 0x17e1c98363097a 0x50206ac4030041 0x220a0c40305ea) (w 0x132c2a7416782ce 0x119c1f242058992 0xf4c1f4422386de 0x88c12e85c70577)) (q (w 0x1ebc162885684bb 0x172c40042f19086 0xef4536850c85eb 0x28421b1c4bd0fde) (w 0xf5c1f443698812 0x13242658a2c86df 0x5340fe80348723 0x16ac19e833a83fb))))) (q (q (q (q (w 0x1ad414984f511e6 0xa5c2e3433d888e 0x30343b542978676 0xa4c184433b821e) (w 0xc1c42b43098896 0xe6656d8818860f 0x256c617805705f1 0xca60ee8328873b)) (q (w 0x11e4334846106b5 0x22c457a835286b7 0x104c22c8a38875f 0x16a21dac8db161e) (w 0xf121ddc4cd0996 0x3242d643c1833a 0x76c15b40c9866a 0xf1e47087b88787))) (q (q (w 0xf0a1e9c9e30f69 0x13cc32c43c384b2 0xa4c25188cf159e 0x22c457a813487cb) (w 0xfbe1e983c687d3 0x1742133c2670fe9 0x62e22386990316 0x44408a85730ecd)) (q (w 0x103c1db823087e3 0x5760ae8231881a 0x15f218bc439062d 0x3721dbc03f15c6) (w 0x67c41740dd8596 0xd8c5468132833f 0x131c26f4409897a 0xde417e440f8992)))) (q (q (q (w 0x45608a834a8823 0xf1c1b68a170e79 0xeb4500434b8f72 0xd1c1928096878f) (w 0x1b6c19287c4868f 0x257c33b43258f72 0xeca215cb1f0853 0xe4419c43a38746)) (q (w 0x10541b98b0f05d6 0xed40108339882e 0x1cc0e28aba8767 0x28fc0178a7f022a) (w 0x183c285813d05d6 0x45623a89b1089e 0x14aa0e3c8ad038d 0x1400b82c70596))) (q (q (w 0x104c201884c876b 0x1c841c088fa8873 0x15ba21dc7c50db6 0x131454a443f896e) (w 0xdd447d445b91a6 0xdd636d87210f6a 0x1ab221cc439163d 0xb9c413446392be)) (q (w 0x51c00442e78f92 0x60e0c18008828f 0x6220c3c1870011 0x72c0044189836a) (w 0x5360a680088397 0x220a4c1490011 0x24bc00441df83be 0x11fe4c4800888f7)))))) (q (q (q (q (q (w 0x2b12242c98b0011 0x246c004448b836a 0x128e4e38008892b 0x542255c1b50b2d) (w 0x25b40044151836a 0x53e0da814e8963 0x22262ca630011 0x2d3c004439b8736)) (q (w 0x14462de800889f7 0x2228ec91d0011 0x514004452596fe 0x14a60da8b4c828b) (w 0x275a2a2c5450011 0x6d44ea454d836a 0x15560da8bee8aa3 0x220e0c1c10011))) (q (q (w 0x47c0044327864e 0x155e0da875e823f 0x22224c1b50891 0x6d404243338666) (w 0x4d609a8008810b 0x222acc9170011 0x7dc00441ab8356 0x141e283800883ef)) (q (w 0x222adc8e90011 0x28f400442498492 0x125e0da84968abb 0x23220f2c1e50011) (w 0x6d44054561836a 0x159e0da86168acb 0x222b8c9b70011 0x6b400445739536)))) (q (q (q (w 0x15d60da881a835b 0x221f3c3e70011 0x784004457b8d86 0x163e509800883c3) (w 0x220f1c1e30011 0xc64004459396be 0x165660c80088633 0x22059c0b30011)) (q (w 0x1e400445978f0e 0xbce179800880f3 0x220a9c1530011 0x6d4117418d831a) (w 0x13ae2758008845f 0x220dac1b51759 0xfa400443af875e 0x99e133800887d3))) (q (q (w 0x82004c1fd0011 0x25dc4ba41fd800e 0xcd656a83348b33 0x168e2598bc70979) (w 0x12ac0a782ed065d 0x104c20c80d4829f 0xbb60d3827481ab 0x13aa197c76d0c31)) (q (w 0x50c25845a581fa 0x3e426e8573176a 0x5c41ac45a781da 0x16b608184628b53) (w 0x16e64e880af07a1 0x10922dec0ff0dd5 0x10961e884a302e2 0x169c069803d0581))))) (q (q (q (q (w 0x1cc52d817681a7 0x183c09e824300d6 0x5de37081d1089e 0x15cc3ad81431295) (w 0x39a160c7d901da 0x19da1c1c03d0706 0x104c1548021059a 0x16dc06988430a16)) (q (w 0x9da166c7c9106a 0x126421181d706fe 0x216c37982cd0896 0x226c4b2825904ae) (w 0x1f2442187730042 0x9de2db883501a6 0x201c53080e10ced 0x142c154833d08b2))) (q (q (w 0x105420b8843106a 0x192441340e1906a 0xb3632388ad0e72 0x226c4b2825701c2) (w 0x20d42db80d304ee 0x7cc0dc40e18f92 0x178434383030976 0x95c38381cf0bd2)) (q (w 0x1dcc45c844b04b2 0x113c2ff82931086 0x19da0dcc4751362 0x29dc07a8739096a) (w 0x111c3118a730372 0x213414980e1170a 0x16dc2a187c9106a 0x19da070c50b046a)))) (q (q (q (w 0x129c21688a700ea 0x6e61498857046a 0x229c4f4804f0ced 0x295a027c1dd0de6) (w 0x1d445380e50156 0x13c45589650cee 0x188c42b81b901da 0x16d43e480e1088e)) (q (w 0x286437f404f81c2 0x4dc121806b00de 0x7340ee86930db6 0x386227860f10ca) (w 0x1f044488019086d 0x131c2b540198e86 0x1db42c741b9899a 0xf0c12b801884ef))) (q (q (w 0x1f1401281d50c22 0x17fc22386230f7a 0x3fc36d4019889e 0x2194390802103ba) (w 0x111c3118a0901c2 0xc0e08184ea804b 0x1c8219ec5a50876 0xfbc2b1846301fa)) (q (w 0x96c37f833d0f6a 0x1ecc3dd87c5004a 0x1a940dc82a8867b 0x7cc28582a988ea) (w 0x2eea216c33d06ff 0x125c30c871500d6 0x25c14981b3048a 0x640f982350b96)))))))) (q (q (q (q (q (q (q (w 0x10b4227860f0a16 0x1b6c4688abe885b 0x10de3dd8a4d01f6 0xcba13bc0ed04ed) (w 0xcbe07684370526 0xec421f442d885a 0x171c2df82db0cfe 0x13c2d9842c8877)) (q (w 0xaa60f982a8885b 0x29fc03984e705b5 0x36216dc707048a 0x10943a243b38766) (w 0x16e41e889a90172 0x1ed2212c44f0b9e 0x1eec3e087c50766 0x111c34c866d0a16))) (q (q (w 0xece21e84790c9e 0x137c37585ad0e21 0x17542a3867f0976 0x26c428581dd0d56) (w 0x1ad414983bb08ea 0x274034443d888e 0x8dc21e841a887f 0x96412b81930226)) (q (w 0x6cc2258acf0776 0x142c21283b30526 0x188c11a842d059e 0x113c2e784470d6a) (w 0x96c18186fe8767 0x1eec3e28025064a 0xc0e1d984470cda 0x3ac0b4865d076d)))) (q (q (q (w 0x5c409b8247013a 0x112c0e686670d26 0x10b416783030526 0x5a6227860f046a) (w 0x1ab2181c3ef0f75 0x238440f43ef97fa 0x19fc25d84df105a 0x1aac2ea85490a8e)) (q (w 0xeec22584751362 0x107c22386b50526 0x95c0c98113046e 0x112c56783bb04b2) (w 0xecc0b483030526 0x113c31186b50b9e 0x5a6216850b088e 0x12cc2e585991091))) (q (q (w 0x6423a89b10aaa 0x10ca1d9c50b02d2 0x1c5408a802100fa 0x172c0d988491002) (w 0x5a400c842d0766 0xf3208ac50b009e 0x22b422f83db060a 0x20ec411848111c2)) (q (w 0xa4c2258acf0ed6 0x111c35a86230b96 0x106e29c88f28767 0x258c00c81150765) (w 0x13c2d9850b02d2 0x118c4be8a908033 0xfbc26e411581da 0x5a607a80f902be))))) (q (q (q (q (w 0x22ac12181371265 0xfbc26e874904b6 0x4540b488310182 0x10b411a82cf086e) (w 0x111c311801903fa 0x13c2d9844f0c1e 0xc6c29684068033 0x62060c52b0a46)) (q (w 0xdd200cc04f0b62 0x18c2027c86f1432 0x175a0a1c0fd0286 0x1c403980a90002) (w 0x173c222851909ce 0x1cc0104001889e 0xdd625a87448153 0xbc21d9c0b907a1))) (q (q (w 0xbc628587c9046a 0xa340aa810f0019 0x22e44328653051e 0x1a940dc844f0c1e) (w 0x10da006c1f308ea 0x556178810f84ee 0x91455d80110149 0x12dc33e81e9002a)) (q (w 0x1dcc41383ad178e 0x7f426b850b0616 0x11d4352844f0c1e 0xc8c1c4401183e6) (w 0x113c2e7801114ae 0x5541788019046a 0x21e433b40118f92 0x1f22052c0fd0da2)))) (q (q (q (w 0x12820aac50b0552 0x3b406982c10706 0x252c2b98a9083d3 0x556008815503d2) (w 0xed40aa85b50021 0x1f242e588568023 0x2740dd88b482ab 0x183c03586531482)) (q (w 0x6ee0f9844f088a 0x183c2e7854b1155 0x15ba0f4c2930c56 0x4ec25b80f10762) (w 0x4842df82450bd2 0x139c04e81730402 0x173c352851904ea 0xaac12c82570c1e))) (q (q (w 0x7cc0dd844f08ea 0x7f43e487731086 0x6426b850b05e2 0x4862da80f18022) (w 0x1f4529853b02b9 0x2a40d3415d81fe 0x19fc021815d096e 0x5c40db85c7048a)) (q (w 0x29cc0e781d104ae 0x2b4c567849b0de6 0x20d41c486d50526 0x173c35281b90ee6) (w 0x113c23a86230c1e 0x8d43e481f3088e 0x4400c84d70a16 0xb8a021c12101e2)))))) (q (q (q (q (q (w 0x4ec12240a9815e 0x5cc21d40f180e6 0x96412b84e70243 0x1dcc0dd82930936) (w 0x173c35280f10372 0x142c22784750c1e 0x135c3e481f303fa 0x4602180110032)) (q (w 0x42021c1e9089d 0x31c2b34011876a 0x87a0aec4bd05b2 0xfcc4f041b794aa) (w 0x29b4001849102ae 0xe6c0a283e3018e 0x6bc0114145897a 0x12f40a285b7012a))) (q (q (w 0x8d41678155028b 0x27320aac0190022 0x2bc0abc0eb00d6 0x8061078342835f) (w 0x13fc1e4848b0256 0x12f41b1840903de 0xf3210fc2cf028a 0x22e435a8417082a)) (q (w 0x111c45688e10896 0x210c41a82458526 0x209c40387c90ee6 0x5740108155043e) (w 0x6400882cf028a 0xfcc54e4155846a 0x12ac226832b0266 0x554011836303de)))) (q (q (q (w 0x6416784bd028a 0x122a0aac011046a 0x12f40b78a1f02c6 0x18c03a820082c7) (w 0x1ce437082550132 0x3e407a829309ba 0x1f2442b883503aa 0xc5c0a280ed02c6)) (q (w 0x641678155000e 0x38a031c011046a 0x15fc02f8b3705ba 0x23cc24087390a5a) (w 0x201c07a8293093a 0x1f2441a8a77104e 0x12f411a8063043e 0x1c07680190022))) (q (q (w 0x36c255405f82aa 0x17c011836303de 0xb3c0aa80ed028a 0x6411a8011097a) (w 0x15ac15684a88023 0x1ab202fc4750d4a 0xed410982310106 0x88c2ea83d680c7)) (q (w 0x178c3da83d30316 0x1d0c3de87c50f76 0xaa404cc4470cda 0x85426d84d70a16) (w 0x16c45a9811f05c2 0x45400880210032 0x15042948063076a 0x18e00c80110b62))))) (q (q (q (q (w 0xd243b28a03031d 0x640318a8d0656 0x15bc04e894080c7 0x11d435281f3116a) (w 0x1bfc12d802481b7 0x147c5cc80db0f8a 0x1c25983b502e2 0x1674272840a81c7)) (q (w 0x15bc12a857f074a 0x12cc0f98b810ad6 0x11d4352844f0c1e 0xf4c55e818a823f) (w 0x1d0c3e287bb0f6a 0x18c26b80e3023e 0x8c4035842f000e 0x641da80110426))) (q (q (w 0xf4c0ea818a81c7 0x5163a187c50f6a 0x1ac0718963023e 0x1c21782130462) (w 0x641da801109ae 0x2aac25f40e380c6 0x149c0b886ad01b6 0x36a08fc3b5065a)) (q (w 0x36e25981710a3e 0x1f1404c825701c1 0x454154801909ae 0x12cc1da850b023e) (w 0xcb40c485268133 0x16b4552818a81c3 0x15b43da83d303aa 0xed43a187c50f76)))) (q (q (q (w 0x126c0e881a6823f 0x111c311858315a6 0x15ac227860f01e2 0x1a940f9856f0762) (w 0x964176415588ea 0x173c0dd82ab04ae 0x7cc23a86a5089e 0x3c42b783b102aa)) (q (w 0x264070811f03e6 0x113c23a860f0d4a 0x6403184b309ae 0x150407180998042) (w 0xe8a070c0110b62 0x38e070832b008e 0x1ed42b180a90e41 0x1c06d87c50f76))) (q (q (w 0x18c29380e30132 0x266070832b05ae 0x1a942b781f3133d 0xd441d2845508ea) (w 0x18c259809915ce 0x442d880e10656 0x1eec1e387b880c7 0x2a613b837e8133)) (q (w 0x17c2bf86430b39 0x1bfc259822104d6 0xc6c31785210a4e 0x1eec3dc8099075a) (w 0x18c23c865f0152 0xed421780210a82 0xc0a02fc0110032 0x17c03180a986fe))))))) (q (q (q (q (q (q (w 0x168c0b4881881b7 0x7f44408019166e 0x150403184750d4a 0x17e02f80db086e) (w 0x1bfc15a85a51351 0x77433c825b0c56 0x1b6c22f83250652 0x36e3e287bb0f72)) (q (w 0x18c02f804706fe 0x12842d2894a81c3 0x11e02f804701c2 0xd5455f809d0a31) (w 0x38640c83970526 0x3842d1846d0935 0x7cc0fe84750d4a 0x17c02380a9086e))) (q (q (w 0x1b6a023c0630032 0x26a41c086ff06ea 0x1ca430888e104b6 0x208a02fc7c50f72) (w 0x11d435281b9058a 0x13435640e183e6 0x17c11a81b50b96 0x2d202fc01912c6)) (q (w 0xc6c072836b00d6 0xeb43c68099013a 0x3b43dd87b908be 0x44409040b583fa) (w 0x95c12c827509ce 0x3c40dc80430556 0x11d430785cf0d4a 0x10e0f981fd089e)))) (q (q (q (w 0x135c285805f016a 0x95c20d405f8032 0x117c3b5817303a2 0x1af424d844b03d2) (w 0x7cc17a80e10b96 0x113c28589630606 0x2d602f84470cda 0x1a240bf813909f1)) (q (w 0x105c1eb815b0bee 0xfac239831d0a6e 0x75422f8a671596 0x1ee43da83d30132) (w 0x15a402187c50f76 0x1a9405a800703fa 0x11d433686990bfe 0x11c02f8447089e))) (q (q (w 0x18c00c84d70a16 0x199a023c0110b62 0x11c0c1832d0bce 0x36c0ef866680c7) (w 0xdfc03180470306 0x5fc2d08a3480c7 0x17fc35285f1093e 0x113c23a85bf0d32)) (q (w 0x184412b8259088e 0x1ef43e2872903aa 0x6426b850b0e86 0x4942e5803681b7) (w 0x17c2aa84b301b6 0x6411a8063036a 0x442d880470322 0x62c1a28720806f))))) (q (q (q (q (w 0x1eec3da83d30ac6 0x6a031c7430f8a 0x6e32282990602 0x6cc24b85ad0e29) (w 0xed4149837f0b96 0x6401b84d700c6 0x18c05a80a880c7 0xde00885b1006e)) (q (w 0x442d883b50229 0x43c01b4063806e 0x2a42d8805e8153 0x15ba02fc0630022) (w 0x176425980a703ea 0xe1c27983d70916 0xfac2a9831d0642 0x75407a845f075a))) (q (q (w 0x1ee43da83d30132 0x10c2b487c50f76 0x19b434c86690d4a 0x2a4223847908ea) (w 0x6426b850b046a 0x7f400380470252 0x16c402f8063006e 0xde00885b30022)) (q (w 0x9f41b0847b0265 0x151435683b705b2 0x10e25e877909b6 0x1a6420a8341093d) (w 0xa6c14e825906fa 0x1ca44708447115a 0x1f143dc81d50c22 0x11e00c84d70e86)))) (q (q (q (w 0x1dac411845f0489 0x1ad414985cb0776 0x844b18047088e 0x12f426d804302ba) (w 0x8d400c8011059e 0xf242be4047806e 0x9640c986ad03d6 0x112c1dd8acf04ae)) (q (w 0x188c25e850b0526 0x113c2e784470d6a 0x14b40c187ac80bf 0x13413e86ab06c2) (w 0x64c3568113018e 0xeec567825704b2 0x173c02f82930896 0x111c22786230d6a))) (q (q (w 0xcf425e85450a16 0x8d400c8011059e 0x171c1b7405f806e 0x1dac0e781d104ae) (w 0x172c2258acf0776 0x51417a82230526 0x111c311866d0d6a 0x17c0ae802112c6)) (q (w 0x6401b84d7008e 0x11e00885b3046a 0x17e13e85750265 0xb74031c5410a51) (w 0x163410783cb025e 0x1de4021805f0a1a 0x17e16784bd09b6 0xb3c2588a6d01cd)))))) (q (q (q (q (q (w 0x3b401b82350032 0x4a40314099808e 0xcac0998503045e 0xb3c25e83630956) (w 0x18c25e814e80c7 0x11c003805f0132 0xdc11a80190022 0x128a008c0110b62)) (q (w 0x66008823502a6 0x39c04e806b0029 0x186200ac0ed01d2 0x4422785cf04e6) (w 0xd943da403783e6 0xb9418d835d06da 0x1f144ba8a0f13b6 0x1a643e08a970f86))) (q (q (w 0x1a3c23a89b1088e 0x11e00c801108ee 0x6400885cb109d 0x7cc445405f808e) (w 0x4f416d81fc80c7 0x211c02f81e90526 0x7cc0dc80630ece 0x173c3528019008e)) (q (w 0x113c23a85ff0c1e 0x29439c40198022 0x3401b89650522 0x2864372400d89ae) (w 0x267c1a58302808f 0x1bfc08180e7013a 0x9446e825b0db6 0x19a422386990f76)))) (q (q (q (w 0x1f1400887c308f2 0x17e2d987c8804b 0x16a424d4025804a 0x18e01281f30896) (w 0x54031805f065d 0x44419d401580c6 0x14bc14e849e80c7 0x225430882570133)) (q (w 0x1d0c3e187c503aa 0x1a64311801909ae 0x2960088015088e 0x7cc0dc82c5109d) (w 0xc1a053c4750d4a 0x222c05340a98b66 0x4400a80a503e6 0x13b425a8116814b))) (q (q (w 0x248452680fb0db6 0x29400c809b0f76 0x7542a784f30f66 0x111c34c87c30a5e) (w 0x17c3e28011002a 0x294445819e8033 0x640f980150022 0x6600880a8802b)) (q (w 0xf6c2c24015802a 0x29e4068402814b 0x95c14e8699093d 0x7543948611088e) (w 0xfe417e84228153 0xdf41bc82590d6a 0x16bc3948611088e 0x1eec05ac52f03aa))))) (q (q (q (q (w 0x1f0c3de8743002a 0x17c01287c50022 0x1ac4d284d2804b 0x9402f843681b7) (w 0x4406d80e8804b 0xef4032405f81da 0xe342c38471086a 0x4fc17484e080cb)) (q (w 0x10145538547108e 0x1aac16884650be6 0x173c1f88ab303b2 0x112c23a89b1089e) (w 0x95c35a82930776 0x111c3118acf04b2 0x211c11b869681b7 0xb4427385470cfe))) (q (q (w 0xfc406d86ab0baa 0x11d44d8844f0b9e 0x1ad414983bb0896 0x111c3118acf04ae) (w 0xdec1ed887a81b7 0x23ec2d581d7060a 0x1cd45f186ef0c8e 0x1ad427585a50206)) (q (w 0x96412b844b0526 0x1c542238623159e 0x5401280db0366 0x27f447040e18022) (w 0x38e1f0885b1046 0xf5c20b8415052d 0x8417581c701e3 0x384400822301c6)))) (q (q (q (w 0x1dac424884f0e2a 0xeec12b825901b6 0x1ad414981b3159e 0x1ac422386230cda) (w 0x440128015046a 0x19400d8bbc81b7 0x1ccc38986ed0932 0x119c2a487e71796)) (q (w 0xb44234846508be 0x2acc36f86ab0baa 0x11e4327844b07e2 0xa4c22386b50776) (w 0x1340c786668037 0x95c00d844b039a 0x16dc06d82931172 0x4401281b3002a))) (q (q (w 0x44012801505aa 0x1c5404e86948037 0xa4c0d98247092e 0x6c01285cb17aa) (w 0x7b4000401b8022 0x117c2d782af0d56 0xfc429783dd0926 0x1ad414983bb01ea)) (q (w 0x67c20f81fd088e 0x77403580468003 0x7b445584450586 0x20c4256817504ae) (w 0x188c00087591052 0x940fe819f088e 0x600d8011002a 0x200ac13b0485))))))))) (q (q (q (q (q (q (q (q (w 0x3bc39a40018032 0x1cc00a40198e2a 0x17ac0f883d8802b 0x6e12b85d10b02) (w 0x6ec0f982ab0b01 0x1f241498036804b 0x11e00085b1006f 0x1f22032c5b50001)) (q (w 0x11206dc0010b62 0x8fc121829b03a2 0x111c31182b310ca 0x82022c44f0c1e) (w 0x209c23383e101e2 0x1a9c05284810b56 0xb3437981d70bca 0x29cc12b82590ae6))) (q (q (w 0x2b3c3f98773106a 0x214c14983bb0896 0x11c3588001046a 0x4422386b50c46) (w 0x16d400085b101b6 0x10ac4e640e18002 0x1c6411c809d0206 0x126c58d8a59106a)) (q (w 0x8414981b3159e 0x5e402386b107c2 0x44223862310a6 0x11e07080db046a) (w 0x209c07f82450041 0x20d43b9893d100e 0x11c14983bb1636 0x173c22386b50c46)))) (q (q (q (w 0x38406d8011089e 0x42da80010b62 0x29da06dc437008f 0x17c4b287f30ae6) (w 0x113c307805f8002 0x3b40bb40e1808e 0x2a2c157884d03fa 0x36c07082930776)) (q (w 0x440cf84470d6a 0x19400085b1008e 0x209c3248a60808f 0x111c35a84810b56) (w 0x1a9c0eb85e480cb 0x1fcc2b980a50de6 0x95c12c82cd00ca 0x2b3c41a877314e6))) (q (q (w 0x188c14983bb0896 0x3400084470d6a 0x42da80470f92 0xd9c18d8516801b) (w 0x20142f483930972 0xcfc58d801b0bd6 0x1dcc149844b159e 0x1f240bc80371086)) (q (w 0x113c2e7804709ae 0x4223862310a6 0x17a006c00d0022 0x113c006860f0b6a) (w 0x54202401b8002 0x29642f484b9003a 0x17ac15781cf03a2 0x2a2c149833f004a))))) (q (q (q (q (w 0x1f24421877317a2 0x183c02384d7033e 0x7f4008844f0b9e 0x42da801b001a) (w 0x2aca000c0010b62 0x1eac3d0879f08be 0x1652006c0010f2a 0x23a008c0eb0156)) (q (w 0x15740b340158002 0x130426d800c8037 0x98c1f4810a801b 0x3a4008851104d2) (w 0x362db800d0aba 0x199c1b381cd0f09 0x66450781710636 0x1f143e08a970a5e))) (q (q (w 0x1a3c22386990f86 0x2f2c559401d88ee 0x16a41234025909e 0x4404e89a90ba2) (w 0x12c201bc0871152 0x11e4e884fb1382 0x3400e80370c11 0x1042006c015008e)) (q (w 0x117c47088ad144a 0x1f043dd87b90a5e 0x1a643de87c30f8a 0x42a00ec4470d6a) (w 0x22740088263075e 0x157403b85110212 0x4602389d10d5a 0xde30481090b29)))) (q (q (q (w 0x3400a80470022 0x98c004400d8b6e 0x99c28e8693070a 0x54008c14d124e) (w 0x134202fc5b7001a 0x43d586d90702 0x1e6402182fe80cb 0x42db800d00be)) (q (w 0x249c02184d280ef 0x3402f8077029a 0x1574074400d8b6e 0x17e04780ed0087) (w 0x57a006c001001a 0x173c33486b505ce 0x1de2278479088e 0x342ae8655008e))) (q (q (w 0x29600685b3002a 0x15c4e281610781 0x16cc1f1851113ee 0x1574075861f014a) (w 0x36006801513a2 0x30201bc047006d 0x7fc00640a582e2 0x9c048803a8183)) (q (w 0x94c36089c50216 0x165402a86c90156 0x4cc07580430a22 0x27442ae817b05de) (w 0xeb40528278804f 0x2ac4d48937104e 0x1574075809d0b2a 0x130406087c90042)))))) (q (q (q (q (q (w 0x265c340403b802a 0x1444177805705ba 0xec0bd80cf004e 0x1574075800d0002) (w 0x9e00685b5002a 0x2cc428880ab06bd 0x11c30488a909a6 0x16c400a8357004e)) (q (w 0x51c1994027801a 0x144402b89f7033a 0x27442ae80eb07c6 0x9c2d8800d006e) (w 0x52006c015001a 0x402f800d0036 0x135402a8150801b 0x1d1200dc0871152))) (q (q (w 0x25ca013c00d12aa 0x209c33b8809013a 0x6c01085bb0636 0x11e433484c10aaa) (w 0x47200dc00d002a 0xde00685550766 0x26b4040820b09a9 0x6c1da8015001a)) (q (w 0xee2e587aa8037 0x13bc39c86d11455 0x20d43e4885703aa 0x3032021cc17001a) (w 0x1352023c7290496 0x15e04388a9077e 0x3b407480810cf5 0x296468806680bf)))) (q (q (q (w 0xa4455786d101cd 0x39c04e80a514b2 0x17c07680e90c9a 0x6c00a8043001a) (w 0x1e4402e82d28037 0x180c38d84610142 0x11e446085dd0522 0x1ce4021c4470c46)) (q (w 0x1dcc41386d100bb 0x20d402fcc2f1086 0x543e489d1006e 0x28600d85b5006f) (w 0x122052c9cb00bd 0x14542f782930a66 0x5e402b85bb0636 0x113c417882d1052))) (q (q (w 0x42da84770d1e 0x2843e480a50036 0x1ce2024c00d002a 0x3d453b86770d8a) (w 0x2045274057891a 0x15c2da80a18eb6 0x400d8049011e 0x17fc146800a8037)) (q (w 0x75422786110e52 0x26742748a108017 0x26b40be80b9062a 0x155419682cb111a) (w 0x2d2a024c01b001a 0x19a430e40578da2 0x2ae1c5801a814b 0x241205cc9cb0029))))) (q (q (q (q (w 0x1b4402b8439001e 0x1dcc41380430e72 0xd5c05c87c91086 0x20d400a801b09ae) (w 0xf244fc82b8801f 0x2f44184844e8087 0x3400087c91086 0x30a007c00f006e)) (q (w 0x2b3439c8a53014a 0x12441386770102 0x172c14988570156 0x3c00681410042) (w 0x1ebc00d87f30f92 0x16d442b40378002 0x1dcc01b8bd10016 0x3400087c91086))) (q (q (w 0x2e007801b09ae 0x252007c64d1521 0x3b40074037968e 0x26b41c98a148093) (w 0x1245a38a8514de 0x1c62052c0ed06ae 0xdc39c80ef0c9a 0x2c04780ed01ba)) (q (w 0x2942da801b0002 0x400d800b011e 0x6e08d858c8017 0x1e5201bc21d0131) (w 0xee00680010076 0x3439482550ba5 0x16c401d8027009a 0x2adc074400d8016)))) (q (q (q (w 0x16cc013c0ed0142 0x3401dc001011e 0x3fc17d400b8016 0x36005800100ca) (w 0x774611881700fd 0x95445c88651352 0x126433684130456 0x99c0d08087088e)) (q (w 0x4400a8087182e 0x1c9a008c015182e 0x1fec61188a9087e 0x441b989fd0e9a) (w 0x2f82008c0150016 0x19659189fb090e 0xce439881431365 0x13d403288e111f6))) (q (q (w 0x111c34c866d0932 0x2f8203fc4790c9e 0x27f455989fb145e 0x266005837307a6) (w 0x1fc17982170f6d 0x111c31180990932 0x44050c0210016 0x29600a8c170a16)) (q (w 0x2c24c806509e9 0x19600880150132 0x25e41ca81db12cd 0x2c3c1c8841700fe) (w 0x1941b9842101b2 0x11d433686991362 0x440108571088e 0x5400580a50136))))))) (q (q (q (q (q (q (w 0x53440b82f88023 0x196005808710a2 0x2b3c052c2550069 0x188c02687eb0157) (w 0x4405cc7c5088e 0x1f640554011802a 0x1eec22386230632 0x400880ab8f42)) (q (w 0x22a402a80348023 0x443948255049e 0x541fb8b5b010e 0xe941a687b480ab) (w 0x232c460840d161e 0x110431186290826 0x2c49b89a91722 0xbd43da40c183aa))) (q (q (w 0x33e00880c38016 0xf5c27b861304c1 0x36423988f90316 0x184410e86bb06e6) (w 0x111c34c82050e52 0x18c06780d983aa 0x11e422788c10bfe 0x4400080550042)) (q (w 0x460088963083e 0x4400a81091609 0x305c28580a080ab 0x1bfa050c055002a) (w 0x23e420983e5009e 0x188c336849900fe 0x2c01084470132 0x13e02a8015182e)))) (q (q (q (w 0x188c24c841307c9 0x111c04c801d004a 0x13c0508011182e 0x104c1f287b6803b) (w 0x264311849900fe 0x305c0058021088e 0x5400e807b00aa 0x70c4ef8134803b)) (q (w 0x53426984bd0a8a 0x4400a8c17003a 0x960058250803b 0x2c3da821b0fed) (w 0x308c4fe80d7005a 0x754012804f8182 0x740088015010e 0x18c06c40258016))) (q (q (w 0x11e422788c10bfe 0x8406180558002 0x32012c01d004a 0x4400e802502ba) (w 0x2c2e587b4801b 0x21c15f804e804b 0x2c00e81d5001a 0x9400e400d8022)) (q (w 0x74006802100aa 0x3405c87aa801b 0x4055400d8002 0x344b14011801a) (w 0x263c032400d8022 0x242c37940118016 0x20433b401d8f92 0x54006801d114e))))) (q (q (q (q (w 0x3600685b3083e 0x229a00ecacd1359 0x2fe44d6402589f6 0x279a02ac107009f) (w 0x15444d6407f8016 0x28660b88348133 0x3b4055c64d0941 0x2e6000800d011e)) (q (w 0x404780250141 0x23c07680988183 0x2660608001001a 0x2e9c00ec01d0065) (w 0x3404780990142 0x1b144d640338002 0x23c076800f0133 0x8a050c001001a))) (q (q (w 0x28402a809900ee 0xce000808f0066 0x214c0af817914e1 0x26431f80670742) (w 0x28402a8033004a 0x96000800d011e 0x40068ba7011d 0x7401280b88067)) (q (w 0x940068001011e 0x76006803b0066 0x3e44dc40258fe6 0x23c012864d0e06) (w 0x7400680ed0002 0x97200ec5b5001b 0x962258acf039e 0x3aa019c2230575)))) (q (q (q (w 0x1a4c590803b89f6 0x1f2202ac00d0122 0x15441a805f80be 0x120c41a4055802a) (w 0x19e00584470cda 0x1ec008886f0042 0xe740104077802a 0x1dc02b800b00ce)) (q (w 0x116a02bc01500f6 0x8458f8835035e 0x15c00a800b0022 0x19b432088348023) (w 0x4402bc4470016 0x43d7401180aa 0x19e081842880ab 0x201438c825f0049))) (q (q (w 0x19c3e488430ee6 0x111c31184791182 0x30c43e440258016 0x111c3118835004a) (w 0x2c5fd40118022 0x20d402f8054804b 0x24c13740118022 0xe40a687ae80ab)) (q (w 0xbda01cc00d0002 0x157c1cf8a05061a 0x14041328a310a36 0xc0f281c1092a) (w 0x2040c6855b1422 0x2c0f08009135a 0x2652001c14d001a 0xda4206818d00aa)))))) (q (q (q (q (q (w 0x15c404380650a4a 0xc04d8a3109e2 0x2c01c8015029a 0x13a001c00d0022) (w 0x28c58240098206 0x2c7c32388348073 0x2404c815f0072 0xc01280150022)) (q (w 0x1dcc02e88268013 0x2643e480119086 0x9641a8009002a 0xe600a84311359) (w 0xc01c801100fd 0x9418780250012 0x342da800b0006 0x2625284dc8007))) (q (q (w 0xc0478431174e 0x23a005c01d0002 0x2c00180010092 0x21ac3884003803a) (w 0xa005c7050e12 0xb7a001c00d0b62 0x55c0104011810e 0x20d400180af0022)) (q (w 0x2d2c0018011163e 0x22e2008c015015e 0xc00a8043014a 0x15a008c0111352) (w 0x4600a80110132 0x22e412a80030475 0x16d400a80111352 0x2640554003801a)))) (q (q (q (w 0xc000808f01da 0xc04780ed001e 0x16c400685b50002 0x5940064001801a) (w 0xe13880018002 0x2f4006c5970001 0xd5c19682950982 0x13040d6400f8002)) (q (w 0x79c00040118002 0x734200815e802b 0x215c0cc884c803b 0xa241088456804b) (w 0x201cc00110ea 0xa8400040438406 0x13e0c280008093 0x202ac1870001))) (q (q (w 0x2ec00040578f8e 0x17e13f800080bb 0x2032c0ad0001 0xa040004067816e) (w 0x1fe142800080ef 0x2048c2870001 0xa2400040938506 0x28610480008137)) (q (w 0x200fc01f0001 0x81c00040a3841a 0x2ae47e8000814b 0x2056c8030001) (w 0x18dc00040af946e 0x2e61898000816f 0x2be205dc8590001 0x264c00040c18006))))) (q (q (q (q (w 0x33e26280008187 0x206bc1a90001 0x2d8c00040d995d2 0x376452800081b7) (w 0x5fa070c8c50001 0x23b400040e38006 0x3c64d5800081df 0x207ac9d30001)) (q (w 0x143c00040fb8a9a 0x42e60e80008213 0x2087c3270001 0xe9c000411190fe) (w 0x47e5138000822b 0x2090c5570001 0x156400041298892 0x4e60fb80008267))) (q (q (w 0x209dc9690001 0x1e0c000413f8a0e 0x50e4ab80008283 0x20a2c7810001) (w 0x219c0004147948a 0x2f605e8000829f 0x20a8c92d0001 0x29940004153845a)) (q (w 0x55e505800082ab 0x20adc3e70001 0x15ec000415d8b36 0x58e43a800082c3) (w 0x20b2c94d0001 0x23dc0004167984e 0x5be2c9800082d3 0x20b9c6270001)))) (q (q (q (w 0x16c00041759452 0x5ae0b5800080b7 0x2059c0b30001 0x301c000406180c2) (w 0x5e626c800082ef 0x20bdc7ed0001 0xc0fc40018026 0xe00180448027)) (q (w 0x35c022c4850269 0x1a439a40d782c6 0x4d63b5883b1062 0x214a0bec1fb0ba1) (w 0x58c022417f8bde 0x49c153404582de 0x23843cf418380ee 0x1543714185966a))) (q (q (w 0x1304067418782e2 0x63614f815e8313 0x228c07280d102b5 0x5540b1821100a2) (w 0x15409f81390266 0x5fc426405180ba 0xc6c2db804502e2 0x1304028805d0546)) (q (w 0x5ac028805d037e 0x3430440458982 0x214a028c16b008a 0x201441383ad099e) (w 0x3460b5800d0042 0xbac1e783ad0479 0x20b440c882f0ff2 0x239c35280d10f42)))))))) (q (q (q (q (q (q (w 0x34010805108ea 0x3aa006c16b008a 0xa2c0b08a731532 0x111c311800d02e6) (w 0x3641a808f0212 0x39c022c1670181 0x21843a7405181da 0x19c04e810b0156)) (q (w 0x340848c2e81a3 0x20444c884c2801b 0x8423e89cd0d22 0x2b8c0b8899b0afa) (w 0x1ac40b584a30b2a 0xa8c18d806b001e 0x3e02e80eb007e 0x462072c05d0029))) (q (q (w 0x39402e8039121e 0x3f40d54133801e 0x50408c808902ca 0x5cc0b5816901ce) (w 0x3c072813300ba 0x27340c08b22801f 0x1c2a072c0211576 0x36403a828b0a26)) (q (w 0x36602e80eb0eb6 0x1e82099c28b07bd 0x1822007c00f01b2 0x72206cc16b002a) (w 0x4640aa41398832 0x1ac0058075027f 0x197c010813901d6 0x3c06c816b08f2)))) (q (q (q (w 0x5ac03a801a8017 0x28c029857c80eb 0x2c07580750112 0x3c00a86b102d6) (w 0x15400e86668017 0xe1a00ec00b00ca 0x19404e80ab15aa 0x3c010805380ce)) (q (w 0x5ac23c86690016 0x5ac00e86b10036 0x2e0058067001e 0x5ac01089370f19) (w 0x19404e800b1032 0x2af200ec00f01b2 0x11dc2cf85d100be 0x20c449b829f013a))) (q (q (w 0x194396801d0b62 0x2c40c800d01b2 0xea41ff401d801e 0x1cc0378071060a) (w 0x2aec0de853f0cd2 0x1b2c41784791256 0x20a43d08189075a 0x1fe417588190eb2)) (q (w 0x4cc4174055905a 0x1d64414801500fe 0x1542d881871062 0x74006816b0042) (w 0x32200ac00f0016 0x19449b839911ae 0x19a435a8015013a 0x16c40c38479088e))))) (q (q (q (q (w 0x3c0058819003a 0xec005c051001a 0x3e2e98034801b 0x46412a835910c9) (w 0x2c0068067001e 0x214a005c00b004e 0x42006c5b5004a 0x1fa007c00b0b6a)) (q (w 0x114a008c28b02e2 0x17407589bd007e 0xe40b8800c802b 0x2c02e800f002a) (w 0x1940e9878c801b 0x282439c400f813a 0x3c073810110da 0x342238623104e))) (q (q (w 0x360b580210016 0x57a007c4fd0041 0x50c080886d057a 0x19c08e40158016) (w 0x24c14582b2803b 0x3c3d7824103d6 0x18ac307853d15ca 0x3e005816b089e)) (q (w 0x494093812306a5 0x9e033816b004b 0x360078015001a 0x474067400f9496) (w 0x11e41d6808a802b 0x9c055867b0e9e 0x5404e816b0042 0x3c02e84eb00ce)))) (q (q (q (w 0x2c2d9800d01da 0x5dc04d8b110017 0x17c1fa400d8016 0x2c0068067022e) (w 0x3403381170396 0x36145817c8017 0xb82007c1490395 0x3c15240158492)) (q (w 0x3e00582a700ee 0x15c08880af0b6d 0x9e005801f0166 0x18401cc47f00fd) (w 0xee005802702d6 0x9c01d80b70129 0xfc07540278016 0x292c25388568077))) (q (q (w 0x43c2db828b13d2 0x9c095812f0166 0x19c09240278016 0x9c0338094807f) (w 0xfc01c40278016 0x2c0b58061003e 0x2ff4250800c8073 0x52408c8173054e)) (q (w 0x9c2d982e103c6 0x3600f800b0072 0x1624075808d0961 0x3601c8027001a) (w 0x3405b811b0135 0x19c08c400d8072 0x49c0074027801a 0x194033803f004e)))))) (q (q (q (q (q (w 0x5bc030400d801a 0x3e006816b0016 0x34005801f0029 0x9ec03380b6802b) (w 0x3400785b1002a 0x20d42b98482802b 0x230414588b915ca 0x8cc2bc803b08f2)) (q (w 0x43c02485b50086 0x540b580210256 0x292c006800f0b62 0x5403383e2802b) (w 0x36006800f0b62 0x2f403c83571511 0x5ac006814d0072 0xd1c05f400b8016))) (q (q (w 0x894071400d9292 0x225412c8c0d032a 0xfea007c1d50c22 0x1a6401b4015838a) (w 0x7e22387290c22 0x21a415940278ffe 0xcc0e781d104ba 0x20ea019c6230cda)) (q (w 0xde26484cb15be 0x5c408c80db008d 0x2c308828b00ee 0x230c413403982ee) (w 0x1e44085403b906a 0x54201fc0c10156 0x1dfc33540478516 0x75420040498c76)))) (q (q (q (w 0x134145861080ab 0x2c583813f0126 0x11e023861080bf 0x1d3c31d88d50eb5) (w 0x2c3c46b40618eae 0x4d4460861112a2 0x194038c93708f2 0x17c04e805d00e7)) (q (w 0x9545d4405f8016 0x2940408431049e 0x17fc01c863a80eb 0x17c227862b00ea) (w 0x1dfc37a405f8016 0x1d65d4825b0e2a 0x1e60d1811b0121 0x1e2024c1750091))) (q (q (w 0x18ac02484970516 0x17c1ab800b089e 0x134023800a8093 0x12bc1ea40478092) (w 0xdf43c684230756 0x2b5406f833703aa 0x2ac08a803f0c42 0x19404e80c10096)) (q (w 0x2c023805d00ce 0x11e43348052807f 0x2a023c1fd00ba 0x17fc01c4049832e) (w 0xe620f803f089e 0x39a01fc0671359 0xe601c80ed008e 0x3fc46b40478b62))))) (q (q (q (w 0xa2c02c81568097 0x18ac22c82b30276 0x2c7c572844f0846 0x4fc061804712de) (w 0x25bc58f80210262 0x20d409f80c3008e 0x71437e4047808e 0x273454a84c30832)) (q (w 0x113c307802101ca 0x26b2026c4751362 0x11c01c85b112e6 0x188408680688073) (w 0x19c04e810b0182 0x561758014808f 0xe602880470071 0x57a023c1190135))) (w 0x27a44d184011456 0x292c00580390b6a 0x73 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,120407933010071),(1,2312442299751138332531257260654624),(3,1761313),(4,123155504054305),(5,1589294),(6,58490900162361300769442754117562064928),(7,435611610307816872533463741180366018592800),(8,10335264811),(9,282280554353289553171869614098),(10,7261949482789720653150694150627350),(11,1400978),(12,1080949682677350433),(13,8338910223696248586354),(14,1859739),(15,34156102466738601454747680),(16,1753174),(17,1058472921126355058),(18,981902379531255922),(19,4746593912706594347088388542447648),(25,8356600374031711222641873496834073),(26,106664977424530),(27,202326246465583),(28,13020381299),(29,12987624843759044984864),(30,132502560841774),(31,136352462463131),(32,131951664193648),(33,12148170866),(34,15033655329),(35,106664574533778),(36,9150666037733224792096),(37,1008924523762548797),(38,2564890627223740152493432255866177485713702934),(39,15772000427),(40,1835041),(42,62125561348125),(43,13020586098),(45,118207835955314),(46,1794203),(48,106394327572168925082959904),(49,166042362306595),(50,1286299),(51,1269907),(56,594278926746589194611027345434),(57,594278926746589194061271531546),(58,96722920708970823006150688),(59,12617924778),(66,8486470661088258187311),(71,1490998),(75,8855473083357954695207),(76,1116999372497985681),(77,11946770586),(80,12282388594),(83,1040456322922479823),(84,34156139360230597164548128),(86,100616455241842),(87,1843357),(88,34155733486838173957218329),(90,2312474501607624384657589761490976),(92,1080993118353178778),(93,136904365744242),(94,12281856078),(95,8486511180284925698087),(99,1058472920454684786),(101,871582331471207838678326116464),(102,39881383673102817684724572557071204399),(104,13825695851),(105,1085490662008537121),(106,1040445319886348313),(107,11409768494),(110,134155586691186),(112,101167352037490),(119,134154512949362),(120,124257230577778),(122,124259511984242),(123,30239120105494),(125,1035928529676419119),(127,123159732002961),(130,15100747923),(132,2031771),(133,1269788),(136,98967993155738),(139,13020487826),(140,13020520594),(141,13020586130),(143,1310877),(144,128654807089199),(146,13020536978),(147,13020602514),(148,1053948975768289327),(150,7140002459412134470337658932871200),(161,1794208),(162,10268844118),(163,103366375194738),(167,14698561738),(169,100615649935474),(171,14698381490),(172,1841990940500246534),(174,1017933376915955826),(175,1277980),(178,14698299562),(180,1794198),(181,1761326),(182,9187564043223227007144),(186,1286289),(188,103366442541170),(189,12617670770),(193,7158138435902387749010),(194,72543592885135473153327136),(197,279805280065924796874930536480),(198,1278013),(203,9150666037732418379808),(205,53332219985949),(216,1080993118353334442),(219,71032915316054894205812850),(229,11409866798),(254,704545),(268,2028481148238765635688335702958102),(275,1364621477110136854),(276,103916131229862),(294,132502762373166),(303,25841274978329),(310,136905372786883),(344,1441214007192518703),(350,3758358557),(367,986406526230118514),(368,98967590625448),(389,15101288605),(392,2028466291749516060052333485178886),(408,131957167505568),(410,856722215074864627413668151322),(423,2029358041783033077782),(429,3579078221298600747034),(455,12765867533777435844687),(464,981870490875019297),(474,1925315),(476,1117024653010133024),(481,1441214006856851488),(482,98967590600871),(488,1058466322848432282),(491,15052993577442018517068),(497,136352462159986),(502,123314123386406114666217497),(510,794823699591872109683300106262),(519,196819494412326),(526,34155733468823775514845216),(527,1966192),(531,968391028141899890),(545,12987016787981636993041),(546,30790016974870),(547,413),(551,432),(552,83572681875485),(558,8855419001678512980000),(565,8855495628301308387442),(567,1121523315238363330),(570,420),(572,428),(574,424),(578,11409891374),(580,12765628834750780792858),(587,1080943079433035808),(599,53330005327897),(606,129208120270962),(625,48384350765078),(638,1116992773347270679),(644,10268860561),(649,32989040082969),(664,6567554351181762887706),(671,481935743771099215),(688,8523413693780991590447),(690,1080943079164600352),(699,134155586650226),(709,123155503652897),(734,8486511198430961647632),(740,3449143),(744,4026925088),(762,8855256894083166822423),(764,2213825487468602114080),(766,3481903),(767,3547439),(768,26391433527334),(770,3383607),(773,1121496924475826326),(775,3547447),(776,62126433886240),(789,3547457),(797,16107323504),(800,106394622693045905440645152),(815,3514711),(818,30789479956497),(820,3514715),(826,96768432398353),(829,15704670314),(842,10336018577),(845,61146779970955291979548794257175543842),(847,3948067152569081397327),(856,15705358563),(860,11806425144171730042905),(862,12986944727088460570656),(875,126454307012669),(916,62126165450784),(928,12215009334),(939,14630928474),(954,124259109585010),(1028,12765664862997775466522),(1069,14429659281),(1073,13087408144),(1074,3758489632),(1076,1842027227269890082),(1080,8634062633025789968498),(1083,30789479899153),(1091,71032952232058840738758770),(1094,15235211415),(1098,1441214006924009504),(1100,126037084249175721389563930),(1104,1080977169931173935),(1110,53332421574688),(1113,116010826260627),(1116,4026990624),(1120,3514721),(1131,123155772080189),(1137,34154183771167204275593238),(1138,1085496717980573866),(1139,3449175),(1143,106393515591103980252037152),(1148,12986944724889504055321),(1162,1058472920119394418),(1164,465522895143708307142464802077541291606022),(1170,128653330300989),(1178,3481969),(1179,123159933321309),(1186,72544220164525770350887084),(1189,123155772473377),(1192,113260167282749),(1208,1261591),(1233,131951059410991),(1239,1657386792460615728),(1240,3449191),(1254,66194370657973198062354454),(1256,1695939),(1262,113259496734767),(1266,106664910217367),(1268,15100756113),(1270,8855446079355061403737),(1295,1058473471284396146),(1317,1261601),(1340,1657421977235578960),(1344,14429642776),(1352,123155772538913),(1354,8265105228602035347534),(1356,106664104763543),(1359,136355885252797),(1360,8264961083726608728111),(1375,10537353361),(1384,123159731953760),(1386,1008926173768597597),(1394,136351656902713),(1415,12987016787981905813536),(1421,11807033179050565034016),(1423,1117015867252736089),(1426,100615381467222),(1427,8634085116382599127127),(1443,100616052646035),(1468,131951865233469),(1473,34155733486838174024327200),(1474,1117019163639275559),(1486,10738671763),(1492,11806997156850347401248),(1533,136353267449903),(1542,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577099 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x46c09281190305 0xe601c806700ca 0x42a029cb790771 0x19ea02cc06708a2) (w 0xca02fc06701a2 0x1a61a782430c0a 0x2c12d80150e21 0x564d888e70b92)) (q (w 0x1e643281cf0005 0x2a7c0d888e502d9 0x5e408c814b0466 0x3c43ba88b301c2) (w 0x28425e891501ba 0x12bc3cd407f8072 0xa040c7f90e0a 0x12ba044c513053a))) (q (q (w 0x2a42045c4470066 0x292a046c0ed023e 0x27940a9409180ca 0xe4050805d02ca) (w 0xb7c00b80008127 0x2c2000c05d00b6 0x1d5c540874108be 0x1ca02dc08315a2)) (q (w 0x16c0758073813a 0x420f80070016 0x107c0ea80810072 0x3d400b40018016) (w 0x16e01c84bd0172 0xa2c2c586110015 0x89c606408182ae 0x1c2c3d080bf04b6)))) (q (q (q (w 0x2c0b281710102 0x174026800a8103 0x1c2c47187a0809b 0x2040f58a4b009a) (w 0x136035805d0016 0x25c525825b00d1 0x20c438a883b0ed6 0x2c035804d0f56)) (q (w 0x1ae2026c16900ba 0x200403780f907fa 0x1fe4382879b152a 0x2c02e805b009a) (w 0x221a02dc0010042 0x251417082d70a0a 0x6dc25e80bb009e 0x5444a404f897a))) (q (q (w 0x23bc22786710c56 0x162c1b9800b030a 0x1e8405f80f6802b 0x25c400580150e16) (w 0x17d410c8822802b 0x20c438a883b0ed6 0x5600580150f56 0x1a63fc8a950199)) (q (w 0x2740328a9100e1 0x16c0278069002a 0x2c01c80010042 0x174438404f8b6e) (w 0x24d44d787a880b7 0x23e420e867304b6 0x1a61b981d50832 0xdcc03486f70315))))) (q (q (q (q (w 0x7c417406983aa 0x9a038c1d50eb2 0x75403880690e9a 0x20ec3b5808a804f) (w 0x20043d588310e2a 0x134039801480d3 0x234034802709ae 0x4010800b009e)) (q (w 0x1fe405a87fe8003 0x23c00087fb0e9a 0x2c01c808d00d2 0x1744e64001809e) (w 0x9e2de86d6802b 0x1b4089840f0025 0x9c09e8243047e 0x21dc12f8513039e))) (q (q (w 0xe4005825b095e 0x26c4227860f000e 0xcc2e8401388ea 0x96c0444027888e) (w 0x20a438587a1017e 0xce01c800b0eb2 0xf8a000c5b10001 0xa026c039018e)) (q (w 0x1bdc388829d027a 0x13400988b90e1a 0xe404780070016 0xc02680328007) (w 0x3fc0c64003800e 0x111c33680070c82 0x4c0258aa08027 0x1c01c88b900b6)))) (q (q (q (w 0x2c0008ae50006 0x111c336803a8007 0x7ac27e8444800f 0x8445c828b02ae) (w 0xc046800115ca 0x2c7c0468007011e 0x16cc000c0010006 0x42da80488007)) (q (w 0x3b40a140078006 0x183c5c282428027 0x2c0fe806f089e 0x4c0118ae50e32) (w 0xc0008039000e 0xc5fd4007811e 0x4005805d13d2 0x25441c789248027))) (q (q (w 0x14c03289e88047 0x4005872917f6 0x62019c00315ca 0x31401140198122) (w 0xac405783a102be 0x11e431186690032 0x401980ed088e 0x2b94009800b000e)) (q (w 0x600085b50006 0x235c44c40038126 0x2e0c003c72d1032 0x95415b89370c4a) (w 0x93c0ea809d00ca 0x2c043841f02a6 0x4e01c80bd0142 0x23040658b0f000d)))))) (q (q (q (q (q (w 0x24dc5d486250c52 0x93c04e806504aa 0x2f4050800b02a6 0x400180130072) (w 0x4009815d111a 0xe04680030072 0xe4005808701f5 0x66c2988818800f)) (q (w 0x95449b815f053e 0x54c127809d00ca 0x1c58f815d111a 0x28403f85b10126) (w 0x19c08b40078072 0x2c0438121015a 0x138a009c0390142 0x1ac11980ef074a))) (q (q (w 0x2840a381530222 0x95403380348033 0xe40af82bd0032 0x9a00cc0130042) (w 0x1b9436786e70da6 0x2640a3828b005a 0x16c458f801900ca 0x2c05e80070026)) (q (w 0xe01c80010006 0x3b45488b470011 0x2c92001c0010006 0x2c1fb8087010a) (w 0x41c39488a0800f 0x2234127825501d2 0x1fc049800702ba 0x1e01c800b0142)))) (q (q (q (w 0xa9c2fc81370451 0x694145830b1346 0x5940ab89e902e2 0x2c01c80a100ba) (w 0xa2c4f484968013 0x740058039028e 0x1c009800902ba 0x600180010072)) (q (w 0x39a001c5b50005 0x4003c0ed00b2 0x1bdc00f40018006 0x27b40ea807101aa) (w 0xe01084d7164e 0x4dc2bb8591143d 0x754471834f03d6 0x2601c84bd0016))) (q (q (w 0x4e4f6845d1061 0xf5a004c06f0011 0x22b429a825910d2 0x1c2405487290c22) (w 0x2438686f70e16 0x135c005846b0026 0x2601c80210b62 0x1ca441880150025)) (q (w 0x4e005825b00de 0x1c5438981d5003d 0x2400180130dee 0x842d885b309ae) (w 0x2f4047800b08de 0xe01c800106ae 0x26145817b07c5 0x2f457280391172))))) (q (q (q (q (w 0x4001803906ae 0x4e02e83d08007 0x96c12b800f0e29 0x19455f8565001a) (w 0x17fc03a803700c6 0x113c311866d0d32 0x2f4047850b088e 0xc005803906ae)) (q (w 0x16c42d980010026 0x2c02e8128801f 0x3e00780138072 0x268c24b80110c01) (w 0x19455f85b3001a 0x16c41ab80bd00ea 0x111c33686230072 0xc0058001001e))) (q (q (w 0xe41ab80bd011e 0x2e1403c400d8002 0xe400588430ee6 0xd5c05e800d15ca) (w 0xe00180390002 0x1b6414f81750e3d 0x2b9400186651172 0xd5c05e800b001a)) (q (w 0x600380390002 0x154001c0410c75 0x2c19880fd02be 0x3600980078002) (w 0x3e003805f01cd 0x2e74007846f0049 0x3600680390002 0x3407e805502bd)))) (q (q (q (w 0x47a006c0010016 0x34001400f81fa 0x29c2b040038002 0x2c03e8427032e) (w 0x3600180010072 0x4081810901cd 0x110c20b869a8023 0xf0c12b86f30702)) (q (w 0x19b431181d50e52 0x4442b84470d32 0x17f4031808f106a 0x34010847d0772) (w 0xe005800309ae 0x111c31180091635 0x16c400880390016 0x252a001c0510006))) (q (q (w 0x1a540004009823e 0xe402e8024801b 0x3e00780008023 0x40758a990135) (w 0x5602e803900ae 0x142400a885b0035 0x1c35880010072 0x2d409640038006)) (q (w 0x19b424b8039124a 0x11f449a8037088e 0x15439640158016 0x3c5bc800b002a) (w 0x11f424b85fd00c6 0x4c0058003000e 0x1140064003800e 0xc07680090006))))))) (q (q (q (q (w 0x1e42d80008007 0x1c0088057008d 0x1e00085090072 0x2c6c007829f0e71) (w 0x2c2d8844f0c56 0x252a001c0070006 0xe00380030122 0x26c03b8065054d)) (q (w 0x15c08c8125024e 0x400181050072 0x54c305803e8007 0xe400180a100f6) (w 0xe16480018002 0x2002c0050001 0x1d1c0004007858e 0x2e3ee80008013))) (q (q (w 0x2006c005002d 0x2304030400f876a 0xc002814f08f2 0x19419a4011800e) (w 0x4407680e7013a 0x1f3400787e7063e 0x53c23c86690faa 0x1c0018001000a)) (q (w 0x3c02f89e88023 0xddc53c86748027 0x24d4008801310c6 0x1f3400787e708fa) (w 0x1400680010c76 0xd6c04f81588023 0x3fc381872507da 0x1f340fe87d1028a)))) (q (q (q (w 0x243ec814f0faa 0x1c00180010016 0x2464247853e8027 0xbac34f83710622) (w 0x1af43f9826d0fc6 0x230432f814f0faa 0x4400787e708f2 0x2400587d90f9a)) (q (w 0x2600380030002 0x2740328ad50911 0x4c00480ed01ce 0x1f544ee802f0062) (w 0x1f9c23c8669029e 0x400287cd001e 0x442da80070006 0xa40698008800b))) (q (q (w 0xf443187d90056 0x44002816b0fa2 0x2600680010f9a 0x1dc04e88090085) (w 0x3cc2e8828b01ae 0x72c0e683c50e4a 0x19d41268485015e 0x1f4423c86690012)) (q (w 0x1401e816b10c6 0x1f9c0a787d5063e 0x343e68011001e 0xe00180070002) (w 0x189d10001 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h7 h31 h32 h55 h59 h60 h61 h62 h67 h69 h79 h95 h96 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4110,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1267,(R Z2196 u59 59),Z3553⟩,⟨(R u79 Z550 79),(R (R Z1495 u95 95) u125 125),(R u63 Z2385 63),Z3786⟩,⟨(R u79 Z807 79),(R u34 Z1801 34),Z2680,Z3926⟩,⟨Z1051,Z2031,(R u62 Z2971 62),Z4023⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4128,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1303 18),(R Z2249 u60 60),Z3613⟩,⟨Z628,Z1532,Z2472,Z3831⟩,⟨(R u18 (R Z900 u2 2) 18),Z1867,(R (R Z2747 u119 119) u125 125),Z3945⟩,⟨(R u18 Z1095 18),Z2060,(R u62 Z3195 62),Z4041⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4148,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1364 u31 31) u59 59),(R Z2297 u61 61),Z3661⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),Z2538,Z3880⟩,⟨Z938,(R u34 Z1922 34),(R Z2805 u126 126),Z3984⟩,⟨(R (R Z1176 u71 71) u95 95),Z2100,Z3324,Z4059⟩⟩,⟨⟨Z491,(R Z1418 u60 60),Z2333,Z3725⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),(R u98 Z1742 98),(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨(R u82 Z998 82),Z1985,Z2912,Z4004⟩,⟨Z1212,(R u34 Z2137 34),Z3488,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1274,Z2211,Z3575⟩,⟨(R Z562 u67 67),(R (R Z1499 u95 95) u125 125),(R u63 Z2396 63),Z3799⟩,⟨Z814,(R u34 Z1813 34),Z2699,Z3930⟩,⟨(R Z1070 u69 69),Z2042,Z2995,Z4027⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4133,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u82 Z1319 82),Z2254,Z3618⟩,⟨(R Z640 u15 15),(R u32 Z1617 32),(R u128 Z2477 128),Z3848⟩,⟨(R u82 Z906 82),Z1881,(R Z2751 u125 125),Z3950⟩,⟨(R u82 Z1109 82),Z2067,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4045⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4154,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1375,Z2309,Z3680⟩,⟨Z695,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2557 18) 34),Z3884⟩,⟨Z950,(R u98 Z1937 98),Z2875,Z3991⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2109,Z3333,(R Z4063 u60 60)⟩⟩,⟨⟨(R Z511 u66 66),Z1430,(R u62 Z2345 62),Z3739⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),Z1756,Z2636,Z3911⟩,⟨(R u82 Z1008 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z4008⟩,⟨(R Z1234 u96 96),(R u98 Z2152 98),Z3495,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1285,(R (R Z2222 u111 111) u123 123),Z3582⟩,⟨Z604,(R u32 Z1503 32),Z2448,Z3806⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3934⟩,⟨Z1076,Z2046,(R u128 Z3108 128),Z4031⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4137,(R u7 Z319 7),(R u7 Z319 7)⟩,(R u82 Z1331 82),Z2258,Z3633⟩,⟨Z650,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2483 u111 111),Z3866⟩,⟨(R u82 Z912 82),(R Z1901 u69 69),Z2757,Z3955⟩,⟨(R u82 Z1120 82),Z2080,(R u128 (R u127 Z3295 127) 128),Z4051⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4159,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1392 u95 95) u123 123),(R Z2324 u111 111),Z3697⟩,⟨Z713,(R u98 Z1730 98),(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨(R Z966 u67 67),(R u98 Z1948 98),(R (R Z2883 u55 55) u64 64),Z3995⟩,⟨(R u32 Z1187 32),Z2116,Z3341,Z4082⟩⟩,⟨⟨Z528,Z1447,Z2362,Z3760⟩,⟨Z790,Z1778,(R (R Z2646 u119 119) u123 123),Z3915⟩,⟨Z1023,Z2016,Z2946,Z4012⟩,⟨Z1247,(R u98 Z2160 98),Z3517,(R Z4099 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4124,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z1293 18),Z2230,Z3593⟩,⟨Z616,(R u62 Z1510 62),(R Z2458 u64 64),Z3826⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),Z2732,(R Z3938 u60 60)⟩,⟨(R u18 Z1087 18),Z2054,(R u128 Z3114 128),Z4037⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4144,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1344,Z2270,Z3641⟩,⟨(R u79 Z657 79),(R (R u32 Z1632 32) u64 64),Z2512,Z3875⟩,⟨Z922,(R u34 Z1910 34),Z2776,(R Z3959 u60 60)⟩,⟨(R u7 Z1132 7),Z2093,Z3317,Z4055⟩⟩,⟨⟨⟨(R u65 Z452 65),(R Z4165 u60 60),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1399 32),Z2329,Z3718⟩,⟨Z721,(R u98 Z1736 98),Z2597,Z3901⟩,⟨(R u18 Z981 18),Z1959,(R u128 Z2900 128),Z3999⟩,⟨(R u32 Z1197 32),(R u34 Z2128 34),Z3449,Z4086⟩⟩,⟨⟨Z542,(R (R Z1471 u31 31) u61 61),(R Z2376 u126 126),Z3764⟩,⟨(R u32 Z796 32),(R Z1795 u67 67),(R Z2671 u60 60),Z3921⟩,⟨Z1038,Z2025,(R (R Z2961 u123 123) u125 125),Z4018⟩,⟨Z1260,Z2172,Z3536,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4111,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1268,Z2198,Z3559⟩,⟨(R u79 Z551 79),(R (R Z1496 u95 95) u125 125),(R u63 Z2388 63),Z3787⟩,⟨(R u79 Z808 79),(R u34 Z1802 34),Z2681,Z3927⟩,⟨Z1053,Z2039,(R u62 Z2972 62),Z4024⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4129,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u18 Z1306 18),Z2250,Z3614⟩,⟨Z637,Z1534,(R u128 Z2473 128),Z3835⟩,⟨(R u82 Z901 82),Z1874,(R (R Z2748 u119 119) u125 125),Z3947⟩,⟨(R u82 Z1103 82),Z2063,(R u62 Z3196 62),Z4042⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z4149 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1366 u31 31) u59 59),(R Z2299 u61 61),Z3665⟩,⟨Z685,(R u34 (R u1 Z1669 1) 34),Z2539,Z3881⟩,⟨Z940,Z1929,Z2859,Z3985⟩,⟨(R (R Z1177 u95 95) u119 119),Z2102,Z3325,Z4060⟩⟩,⟨⟨Z497,Z1424,(R u62 Z2339 62),Z3726⟩,⟨(R (R u79 (R Z772 u71 71) 79) u111 111),(R u98 (R Z1745 u66 66) 98),(R (R Z2620 u55 55) u59 59),Z3908⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),Z2921,Z4005⟩,⟨Z1214,(R u98 Z2145 98),Z3489,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1277,(R (R Z2217 u111 111) u123 123),Z3577⟩,⟨Z565,Z1500,(R u63 Z2399 63),Z3800⟩,⟨(R Z829 u96 96),(R u98 Z1826 98),Z2700,Z3931⟩,⟨(R Z1072 u69 69),Z2043,Z3001,Z4028⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4134,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u82 Z1323 82),Z2255,Z3619⟩,⟨(R u79 Z645 79),(R u32 Z1618 32),(R u128 Z2478 128),Z3849⟩,⟨(R u82 Z907 82),Z1886,(R (R Z2752 u119 119) u125 125),Z3951⟩,⟨(R u82 Z1113 82),Z2070,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4046⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4155,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1388 u95 95),Z2311,Z3682⟩,⟨Z701,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2560 18) 34),Z3885⟩,⟨Z952,(R u98 Z1938 98),Z2878,Z3992⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2112,Z3335,Z4079⟩⟩,⟨⟨Z512,Z1436,Z2356,Z3756⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1763,(R (R Z2641 u119 119) u123 123),Z3912⟩,⟨(R u82 Z1009 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z4009⟩,⟨Z1235,(R u98 Z2154 98),Z3496,Z4096⟩⟩⟩,⟨⟨⟨⟨Z185,Z4120,Z185,Z185⟩,Z1286,Z2223,Z3587⟩,⟨Z610,(R u62 (R u32 Z1504 32) 62),Z2450,Z3808⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61),Z3935⟩,⟨(R u18 Z1077 18),Z2047,(R u128 Z3109 128),(R Z4032 u60 60)⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u15 15),Z4138,(R (R u7 Z322 7) u15 15),(R (R u7 Z322 7) u15 15)⟩,(R u82 Z1332 82),Z2259,Z3635⟩,⟨Z651,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2488,Z3868⟩,⟨(R u82 Z914 82),(R Z1903 u69 69),(R u62 Z2762 62),Z3956⟩,⟨(R u82 Z1121 82),Z2086,(R u128 (R u127 Z3296 127) 128),Z4052⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z4160 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3703⟩,⟨Z718,(R u98 Z1731 98),(R u98 (R u82 Z2586 82) 98),Z3898⟩,⟨(R Z967 u67 67),(R u98 Z1950 98),(R (R Z2884 u55 55) u64 64),Z3996⟩,⟨(R u32 Z1190 32),Z2117,Z3384,Z4083⟩⟩,⟨⟨Z532,Z1455,Z2364,Z3761⟩,⟨(R u32 Z791 32),Z1780,Z2647,(R Z3916 u60 60)⟩,⟨Z1025,Z2019,Z2958,(R Z4013 u60 60)⟩,⟨Z1248,(R u98 Z2161 98),Z3521,(R Z4100 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4125,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1297 18),Z2236,Z3594⟩,⟨Z617,(R u62 (R u32 Z1513 32) 62),(R Z2459 u64 64),Z3827⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z2733,Z3942⟩,⟨(R u18 Z1088 18),Z2055,(R u128 Z3116 128),Z4038⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4145,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1349,Z2275,Z3642⟩,⟨(R u79 Z660 79),Z1659,Z2513,Z3877⟩,⟨Z934,(R u34 Z1916 34),Z2782,Z3981⟩,⟨(R u7 Z1141 7),Z2094,Z3318,Z4056⟩⟩,⟨⟨Z455,(R u32 Z1400 32),Z2330,Z3719⟩,⟨Z722,(R u98 Z1737 98),Z2598,Z3902⟩,⟨(R u18 Z983 18),(R u7 Z1962 7),(R u128 Z2903 128),Z4000⟩,⟨(R u32 Z1200 32),(R u34 Z2131 34),Z3451,Z4088⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z1473 u31 31) u61 61),(R Z2378 u126 126),Z3765⟩,⟨(R u32 Z797 32),(R Z1796 u67 67),(R Z2673 u60 60),Z3922⟩,⟨Z1044,Z2026,(R Z2963 u125 125),Z4020⟩,⟨Z1262,(R Z2191 u59 59),Z3539,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z4112 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1271,Z2200,Z3572⟩,⟨Z554,(R (R Z1497 u95 95) u125 125),(R u63 Z2390 63),Z3789⟩,⟨(R u79 Z810 79),(R u34 Z1810 34),Z2682,Z3928⟩,⟨Z1058,Z2040,(R Z2989 u60 60),Z4025⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4130,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u18 Z1308 18),Z2252,Z3615⟩,⟨Z638,(R (R Z1548 u96 96) u126 126),(R u128 Z2475 128),Z3837⟩,⟨(R u82 Z902 82),Z1877,(R Z2749 u119 119),Z3948⟩,⟨(R u82 Z1107 82),Z2064,(R u62 Z3197 62),Z4043⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z4150 u60 60),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3670⟩,⟨Z687,(R u98 (R u65 Z1689 65) 98),Z2541,Z3882⟩,⟨Z941,(R u98 Z1932 98),Z2871,Z3986⟩,⟨(R (R Z1178 u71 71) u119 119),Z2103,Z3327,Z4061⟩⟩,⟨⟨Z498,Z1428,(R u62 Z2341 62),Z3733⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1746,Z2623,Z3909⟩,⟨(R u82 Z1000 82),(R (R Z2006 u71 71) u111 111),Z2922,Z4006⟩,⟨Z1215,(R u98 Z2148 98),Z3491,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1280,(R (R Z2219 u111 111) u123 123),Z3578⟩,⟨Z568,(R u32 Z1501 32),Z2435,Z3801⟩,⟨Z830,(R u98 Z1827 98),Z2706,Z3932⟩,⟨(R Z1074 u69 69),Z2044,(R Z3016 u126 126),Z4029⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4135,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u82 Z1325 82),Z2256,Z3620⟩,⟨(R u79 Z647 79),(R u32 Z1620 32),(R u128 Z2480 128),Z3854⟩,⟨(R u82 Z909 82),Z1892,Z2753,Z3952⟩,⟨(R u82 Z1115 82),Z2076,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4047⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4156 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1389 u95 95) u123 123),Z2320,Z3684⟩,⟨Z707,(R u34 Z1720 34),(R u34 (R u18 Z2561 18) 34),Z3886⟩,⟨Z961,(R u98 Z1942 98),(R (R Z2880 u55 55) u64 64),Z3993⟩,⟨Z1182,Z2114,Z3337,Z4080⟩⟩,⟨⟨Z515,Z1440,Z2357,Z3758⟩,⟨Z777,Z1769,(R (R Z2642 u119 119) u123 123),Z3913⟩,⟨(R u82 Z1010 82),Z2011,(R (R Z2935 u59 59) u61 61),Z4010⟩,⟨Z1236,(R u98 Z2157 98),Z3498,Z4097⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4121,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1288,Z2224,Z3589⟩,⟨Z613,(R u62 Z1507 62),Z2453,Z3813⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61),Z3936⟩,⟨(R u18 Z1081 18),Z2051,(R u128 Z3110 128),Z4034⟩⟩,⟨⟨⟨Z353,(R Z4139 u60 60),Z353,Z353⟩,Z1341,Z2265,Z3637⟩,⟨Z654,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2499,Z3873⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,(R u62 Z2767 62),Z3957⟩,⟨Z1129,Z2089,(R u128 (R u127 Z3298 127) 128),Z4053⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4162,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1394,(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z719,(R u98 Z1732 98),(R u98 (R u82 Z2587 82) 98),Z3899⟩,⟨(R u18 Z971 18),Z1955,(R u128 Z2896 128),Z3997⟩,⟨(R u32 Z1191 32),(R u34 Z2119 34),Z3417,Z4084⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z1469 u31 31) u61 61),Z2368,Z3762⟩,⟨(R u32 Z793 32),Z1789,Z2653,Z3918⟩,⟨Z1032,Z2020,(R (R Z2959 u123 123) u125 125),(R Z4014 u60 60)⟩,⟨Z1251,Z2166,Z3524,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4126,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1299 18),Z2241,Z3595⟩,⟨Z618,(R u62 (R u32 Z1515 32) 62),(R Z2460 u64 64),Z3829⟩,⟨(R u82 (R u65 Z866 65) 82),Z1854,Z2736,Z3943⟩,⟨(R u18 Z1089 18),Z2057,(R Z3121 u123 123),Z4039⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4146,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1355,Z2276,Z3644⟩,⟨Z663,(R u34 (R u1 Z1663 1) 34),Z2525,Z3878⟩,⟨Z935,(R u34 Z1917 34),Z2783,Z3982⟩,⟨(R (R Z1151 u31 31) u55 55),Z2096,Z3319,Z4057⟩⟩,⟨⟨(R Z483 u2 2),(R u32 Z1406 32),Z2331,Z3721⟩,⟨Z723,(R u98 Z1739 98),(R (R Z2615 u55 55) u59 59),Z3905⟩,⟨(R u18 Z985 18),(R u7 Z1971 7),(R u128 Z2905 128),Z4002⟩,⟨(R u32 Z1202 32),(R u34 Z2132 34),Z3456,Z4089⟩⟩,⟨⟨(R u79 Z545 79),Z1481,(R Z2379 u126 126),Z3773⟩,⟨(R u79 Z804 79),Z1799,Z2678,Z3923⟩,⟨Z1046,Z2028,(R (R Z2964 u123 123) u125 125),Z4021⟩,⟨Z1264,(R Z2193 u59 59),Z3540,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4114,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1273,Z2205,Z3574⟩,⟨(R u79 Z557 79),(R Z1498 u125 125),(R u63 Z2394 63),Z3794⟩,⟨(R u79 Z812 79),(R u34 Z1811 34),Z2696,Z3929⟩,⟨Z1064,Z2041,Z2994,Z4026⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4131 u60 60),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1316 82),Z2253,Z3617⟩,⟨(R Z639 u15 15),(R (R Z1552 u96 96) u126 126),Z2476,Z3847⟩,⟨(R u82 Z903 82),Z1880,(R (R Z2750 u119 119) u125 125),Z3949⟩,⟨(R u82 Z1108 82),Z2065,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4044⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4153,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1369,(R Z2302 u61 61),Z3671⟩,⟨Z694,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2551 18) 34),Z3883⟩,⟨Z948,(R u98 Z1936 98),Z2872,Z3990⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2106,Z3328,Z4062⟩⟩,⟨⟨(R Z509 u66 66),Z1429,(R u62 Z2343 62),Z3735⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),Z1751,Z2630,Z3910⟩,⟨(R u82 Z1007 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2932,Z4007⟩,⟨Z1218,(R u98 Z2151 98),Z3493,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1282,(R (R Z2221 u111 111) u123 123),Z3579⟩,⟨Z581,(R u32 Z1502 32),Z2446,Z3803⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2719,Z3933⟩,⟨(R Z1075 u69 69),Z2045,(R Z3017 u126 126),Z4030⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4136,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u82 Z1329 82),Z2257,Z3632⟩,⟨(R u79 Z648 79),(R u32 Z1623 32),(R u128 Z2481 128),Z3861⟩,⟨(R u82 Z910 82),(R Z1900 u69 69),(R u62 Z2755 62),Z3954⟩,⟨(R u82 Z1119 82),Z2077,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4048 u60 60)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4158,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3686⟩,⟨Z709,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R Z964 u67 67),(R u98 Z1943 98),(R (R Z2881 u55 55) u64 64),Z3994⟩,⟨(R u32 Z1184 32),Z2115,Z3339,Z4081⟩⟩,⟨⟨Z522,(R Z1446 u96 96),Z2359,Z3759⟩,⟨(R u32 Z789 32),Z1777,(R (R Z2645 u119 119) u123 123),Z3914⟩,⟨(R u82 Z1012 82),Z2013,(R (R Z2938 u59 59) u61 61),Z4011⟩,⟨Z1242,(R u98 Z2158 98),Z3505,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4122 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1290 18),Z2228,Z3591⟩,⟨Z614,(R u62 Z1509 62),(R Z2456 u64 64),Z3823⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),(R (R Z2726 u55 55) u61 61),Z3937⟩,⟨(R u18 Z1083 18),Z2052,Z3111,Z4036⟩⟩,⟨⟨⟨Z399,Z4142,Z399,Z399⟩,Z1343,Z2269,Z3639⟩,⟨(R u79 Z656 79),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2511,Z3874⟩,⟨Z917,(R u34 Z1906 34),(R u62 Z2768 62),Z3958⟩,⟨Z1130,Z2091,(R u128 (R (R Z3316 u96 96) u126 126) 128),Z4054⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z4163 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1395 32),(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨Z720,(R u98 Z1735 98),Z2594,Z3900⟩,⟨(R u18 Z972 18),Z1958,(R u128 Z2899 128),Z3998⟩,⟨(R u32 Z1196 32),(R u34 Z2125 34),Z3446,Z4085⟩⟩,⟨⟨Z541,(R (R Z1470 u31 31) u61 61),Z2370,Z3763⟩,⟨(R u32 Z794 32),(R Z1794 u67 67),Z2654,Z3920⟩,⟨Z1037,Z2021,(R (R Z2960 u123 123) u125 125),Z4017⟩,⟨Z1259,Z2170,Z3525,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z4127,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1302 18),(R Z2247 u60 60),Z3596⟩,⟨Z625,(R u62 (R u32 Z1516 32) 62),(R Z2461 u64 64),Z3830⟩,⟨(R u18 Z891 18),Z1866,Z2745,Z3944⟩,⟨(R u18 Z1094 18),Z2059,(R u62 Z3194 62),Z4040⟩⟩,⟨⟨⟨Z405,Z4147,Z405,Z405⟩,(R (R Z1363 u31 31) u59 59),Z2294,Z3649⟩,⟨(R Z669 u69 69),(R u34 (R u1 Z1666 1) 34),Z2537,Z3879⟩,⟨Z937,(R u34 Z1918 34),Z2789,Z3983⟩,⟨Z1156,Z2097,Z3323,Z4058⟩⟩,⟨⟨Z486,(R u32 Z1411 32),(R u62 Z2332 62),Z3722⟩,⟨(R u79 Z751 79),(R u98 Z1740 98),(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),(R Z2908 u119 119),Z4003⟩,⟨Z1211,(R u34 Z2134 34),Z3458,Z4090⟩⟩,⟨⟨Z548,Z1490,(R Z2380 u126 126),Z3774⟩,⟨(R u79 Z805 79),(R u34 Z1800 34),Z2679,Z3924⟩,⟨Z1048,Z2029,Z2965,Z4022⟩,⟨Z1265,(R Z2195 u59 59),Z3543,Z4109⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
