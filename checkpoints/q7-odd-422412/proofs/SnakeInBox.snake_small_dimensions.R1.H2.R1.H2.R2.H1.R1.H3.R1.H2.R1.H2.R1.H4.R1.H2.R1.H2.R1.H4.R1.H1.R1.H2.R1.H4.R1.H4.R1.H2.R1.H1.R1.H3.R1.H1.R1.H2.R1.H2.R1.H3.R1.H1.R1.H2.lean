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
private def s2577099 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119856968712216) (lf 155655) (lf 155655)) (lf 97318524510375) (lf 62127843385361) (lf 132507057873101)) (node (node (lf 86321931657363) (lf 126455514972206) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 52232775721043) (lf 3187075)) (node (node (lf 10738679958) (lf 131955757547606) (lf 10738679958) (lf 10738679958)) (lf 103916399665309) (lf 120960977551514) (lf 3227973)) (node (lf 1035923583082487970) (lf 14564270217) (lf 8929278099347788546210) (lf 3342701))) (node (node (node (lf 109961364504713) (lf 117658213859356) (lf 109961364504713) (lf 109961364504713)) (lf 3288670225) (lf 132506252353681) (lf 16175145137)) (node (node (lf 118209782161559) (lf 133053121708086) (lf 118209782161559) (lf 118209782161559)) (lf 828762948696850582) (lf 118211661586583) (lf 3490077)) (node (node (lf 10805813401) (lf 15436914790) (lf 10805813401) (lf 10805813401)) (lf 680003) (lf 105180088500219139439820828) (lf 3490127)) (node (lf 11879653513) (lf 981897982156300482) (lf 1612345848116068390) (lf 3449251))) (node (node (node (lf 5301985297) (lf 1597475) (lf 5301985297) (lf 5301985297)) (lf 92484965266054652776169490) (lf 118211795902611) (lf 134156727763122)) (node (node (lf 7969822190145161576584) (lf 14362894422) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 466969) (lf 53332287234073) (lf 3408175)) (node (lf 1368227) (lf 1026937276964864194) (lf 6376087639) (lf 3473755)) (node (lf 90068884532266470469812234) (lf 14027432077) (lf 108807456308923179341512744) (lf 3473791))) (node (node (node (lf 3422740499) (lf 15704342563) (lf 3422740499) (lf 3422740499)) (lf 1482805) (lf 6241853525) (lf 206715971502136)) (node (node (lf 120409073868947) (lf 16241942642) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 52233044189259) (lf 3359035)) (node (lf 1368103) (lf 1035945575462789314) (lf 15101305041) (lf 3424615)) (node (lf 7315365933) (lf 13960339658) (lf 130307900334251) (lf 9664503824)))) (node (node (node (node (lf 1597587) (lf 126454038577176) (lf 1597587) (lf 1597587)) (lf 11812593834) (lf 132505178595533) (lf 1974385)) (node (node (lf 954862087519248530) (lf 102266795671606) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772796967) (lf 52232775720983) (lf 3326211)) (node (node (lf 1261718) (lf 15369715802) (lf 1261718) (lf 1261718)) (lf 4094107697) (lf 53332555817045) (lf 3162439)) (node (lf 3825541159) (lf 58829174317131) (lf 893029) (lf 3441009))) (node (node (node (lf 352267) (lf 15369207836) (lf 352267) (lf 352267)) (lf 132503030849709) (lf 1728595) (lf 64329148555315)) (node (node (lf 14429905047) (lf 117660227125306) (lf 14429905047) (lf 14429905047)) (lf 100617260679318) (lf 118761685827734) (lf 3195173)) (node (node (lf 15100813465) (lf 16108003440) (lf 15100813465) (lf 15100813465)) (lf 1728707) (lf 121510733455517) (lf 3195219)) (node (lf 15637749897) (lf 5436448843) (lf 127558852821190) (lf 3187075))) (node (node (node (lf 5436088337) (lf 13825761358) (lf 5436088337) (lf 5436088337)) (lf 100617462112403) (lf 133605361377491) (lf 958579)) (node (node (lf 50031738707987) (lf 15033983072) (lf 50031738707987) (lf 50031738707987)) (lf 101717040857240) (lf 119311441764505) (lf 3244337)) (node (lf 434221) (lf 56630687948871) (lf 1843297) (lf 3318163)) (node (lf 129205167055019) (lf 1695823) (lf 1080992018976014504) (lf 85771570872336))) (node (node (node (lf 5570453523) (lf 16241279011) (lf 5570453523) (lf 5570453523)) (lf 4094107701) (lf 7852433429) (lf 7852630077)) (node (node (lf 51129505521691) (lf 13825253454) (lf 51129505521691) (lf 51129505521691)) (lf 103366643761306) (lf 50033349713947) (lf 3506491)) (node (lf 30239724199943) (lf 7047028807) (lf 123709622460577) (lf 3211625)) (node (lf 11611234445) (lf 53331750412365) (lf 129758144512170) (lf 131951059927056)))) (node (node (node (node (lf 319495) (lf 10469269532) (lf 319495) (lf 319495)) (lf 3288719405) (lf 132506252353743) (lf 1657386792527921232)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501828646) (lf 12617996333166656897094) (lf 3482023)) (node (node (lf 2214830097) (lf 133055537627226) (lf 2214830097) (lf 2214830097)) (lf 175925887434800) (lf 6241869909) (lf 3162443)) (node (lf 7046832169) (lf 58829174300683) (lf 1941733) (lf 3539313))) (node (node (node (lf 5033517067) (lf 133051376877596) (lf 5033517067) (lf 5033517067)) (lf 132503030800529) (lf 63228026216531) (lf 1666395641519816754)) (node (node (lf 48930482233367) (lf 15369453626) (lf 48930482233367) (lf 48930482233367)) (lf 3825655849) (lf 6510288983) (lf 3326245)) (node (node (lf 123705863938193) (lf 131956831289446) (lf 123705863938193) (lf 123705863938193)) (lf 1646787) (lf 1008927827197329612) (lf 3359063)) (node (lf 58827026571307) (lf 5436448781) (lf 1908841) (lf 3416479))) (node (node (node (lf 792721505079361672) (lf 14631067738) (lf 792721505079361672) (lf 792721505079361672)) (lf 133602810945683) (lf 8043744303020015894674) (lf 958517)) (node (node (lf 12550643867) (lf 1876163) (lf 12550643867) (lf 12550643867)) (lf 33539064487979) (lf 123709622493337) (lf 3391797)) (node (lf 1482915) (lf 98531217785703672605851654) (lf 53332287299617) (lf 3490145)) (node (lf 1053944579064422562) (lf 52232238784583) (lf 59930564976683) (lf 100065222246416))) (node (node (node (lf 12013723795) (lf 11677491246) (lf 12013723795) (lf 12013723795)) (lf 7852171285) (lf 14295916693) (lf 208914994790460)) (node (node (lf 121508719763613) (lf 131955220676686) (lf 121508719763613) (lf 121508719763613)) (lf 4094124061) (lf 12765570287405265141786) (lf 3408193)) (node (lf 88858040197222780681601030) (lf 14027399367) (lf 1859683) (lf 3359083)) (node (lf 15906250925) (lf 62128917192783) (lf 1941613) (lf 10939990040)))) (node (node (node (node (lf 4765048839) (lf 102265050841116) (lf 4765048839) (lf 4765048839)) (lf 7583703087) (lf 123709085556881) (lf 16175177961)) (node (node (lf 100615582834835) (lf 15369420854) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957927) (lf 12617996332616565440534) (lf 3277077)) (node (node (lf 53328528744465) (lf 128657893703776) (lf 53328528744465) (lf 53328528744465)) (lf 1441184869865881632) (lf 6510321741) (lf 3342667)) (node (lf 12416524455) (lf 120410416455883) (lf 57731273482279) (lf 3252619))) (node (node (node (lf 3154255883) (lf 12215148598) (lf 3154255883) (lf 3154255883)) (lf 63225610018867) (lf 102158438002440724053245970) (lf 134706483585203)) (node (node (lf 119309428072601) (lf 133053390143546) (lf 119309428072601) (lf 119309428072601)) (lf 3825655833) (lf 6510288981) (lf 3162411)) (node (node (lf 319523) (lf 133057014022256) (lf 319523) (lf 319523)) (lf 1876169) (lf 1008927826794610844) (lf 3539287)) (node (lf 58827026554891) (lf 15906480331) (lf 7047274569) (lf 3359103))) (node (node (node (lf 936845490254913672) (lf 1335397) (lf 936845490254913672) (lf 936845490254913672)) (lf 133603213598867) (lf 1744981) (lf 7852597305)) (node (node (lf 120409073885339) (lf 15705071722) (lf 120409073885339) (lf 120409073885339)) (lf 1414163272303001626) (lf 1008925627905540248) (lf 3424567)) (node (lf 1482925) (lf 127008023060679) (lf 12986944728738332016672) (lf 3309923)) (node (lf 7315234859) (lf 12322848423588720623686) (lf 1630362445917274154) (lf 113259361976336))) (node (node (node (lf 14161436819) (lf 119858445107246) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 14832803989) (lf 3129438)) (node (node (lf 8117414157133615939724) (lf 14362124374) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4094124061) (lf 120410684874907) (lf 3522881)) (node (lf 127005338443943) (lf 14564335817) (lf 106994141370980030466244642) (lf 3506539)) (node (lf 26941189349415) (lf 53331750395921) (lf 7584194637) (lf 10201096216))))) (node (node (node (node (node (lf 548875) (lf 123155503644696) (lf 548875) (lf 548875)) (lf 96768768688294) (lf 62128917192721) (lf 132507057873069)) (node (node (lf 117108525670547) (lf 128654538260526) (lf 117108525670547) (lf 117108525670547)) (lf 12685058197) (lf 48934106587207) (lf 3227907)) (node (node (lf 10738679958) (lf 133055269191766) (lf 10738679958) (lf 10738679958)) (lf 103916399599773) (lf 990912328639266970) (lf 3260741)) (node (lf 1035927981128999074) (lf 15638012041) (lf 1876069) (lf 3285391))) (node (node (node (lf 109962438246537) (lf 119857237147676) (lf 109962438246537) (lf 109962438246537)) (lf 7583703081) (lf 8265082710607389065360) (lf 16174948529)) (node (node (lf 12282159251) (lf 12482797626) (lf 12282159251) (lf 12282159251)) (lf 101167352135846) (lf 118761685926086) (lf 3522845)) (node (node (lf 10805813393) (lf 15704342629) (lf 10805813393) (lf 10805813393)) (lf 811075) (lf 123709890978005) (lf 3244369)) (node (lf 15637815465) (lf 1053955576194228418) (lf 1612345298024710182) (lf 3473785))) (node (node (node (lf 5301985291) (lf 1335363) (lf 5301985291) (lf 5301985291)) (lf 92487031301390908245950482) (lf 133605361361107) (lf 1099011914909499570)) (node (node (lf 1269787) (lf 14630469699) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 6510288921) (lf 3440943)) (node (lf 1400995) (lf 1630279) (lf 6376087631) (lf 3490139)) (node (lf 102816082665643) (lf 15906611405) (lf 132506789404873) (lf 3506559))) (node (node (node (lf 5570224147) (lf 15704809578) (lf 5570224147) (lf 5570224147)) (lf 3825639475) (lf 7852466261) (lf 206715971371064)) (node (node (lf 981886983818403986) (lf 117661569302606) (lf 981886983818403986) (lf 981886983818403986)) (lf 102816351084699) (lf 51133398278219) (lf 3391803)) (node (lf 30239724216359) (lf 1646665) (lf 123709890896033) (lf 3457383)) (node (lf 7315234829) (lf 13960339654) (lf 130307900137643) (lf 15369109520)))) (node (node (node (node (lf 13020446866) (lf 128653061865496) (lf 13020446866) (lf 13020446866)) (lf 11812593830) (lf 114912858316945) (lf 62129722695761)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 31339772796951) (lf 48934106488855) (lf 3350935)) (node (node (lf 1318945) (lf 126458467762266) (lf 1318945) (lf 1318945)) (lf 4094107681) (lf 53332555817037) (lf 3211591)) (node (lf 2751782921) (lf 58829979623499) (lf 958565) (lf 3457393))) (node (node (node (lf 614411) (lf 126454307012636) (lf 614411) (lf 614411)) (lf 132503030849705) (lf 50033618231379) (lf 64329148424243)) (node (node (lf 963870386017198226) (lf 119859250413626) (lf 963870386017198226) (lf 963870386017198226)) (lf 1515577) (lf 118211594469526) (lf 3227941)) (node (node (lf 15100813457) (lf 16241279077) (lf 15100813457) (lf 15100813457)) (lf 1859779) (lf 121510733389981) (lf 3277139)) (node (lf 8560118009301034123400) (lf 6241755211) (lf 127558852821158) (lf 3219847))) (node (node (node (lf 114909770817673) (lf 14362001443) (lf 114909770817673) (lf 114909770817673)) (lf 133602945179827) (lf 120410953375891) (lf 7852679221)) (node (node (lf 50031738707979) (lf 827459) (lf 50031738707979) (lf 50031738707979)) (lf 101717040758936) (lf 123709622509769) (lf 3162419)) (node (lf 10773348927599370633250) (lf 47834057990151) (lf 53332555800657) (lf 3375457)) (node (lf 837765199746654370) (lf 44535523139655) (lf 1925227) (lf 9663963152))) (node (node (node (lf 10134659219) (lf 16241680498) (lf 10134659219) (lf 10134659219)) (lf 3825639445) (lf 14564368595) (lf 7852499005)) (node (node (lf 85837127663781805736280084) (lf 15369617486) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 102816283967642) (lf 12765570287955625001034) (lf 3522875)) (node (lf 56628540203047) (lf 5973352521) (lf 15101272225) (lf 3228009)) (node (lf 15906218155) (lf 62127843434573) (lf 1062978719843958954) (lf 133050571571216)))) (node (node (node (node (lf 581639) (lf 10940022812) (lf 581639) (lf 581639)) (lf 3288719401) (lf 123709085573265) (lf 1657386792527921200)) (node (node (lf 47832446984211) (lf 119858981978166) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501828630) (lf 12617996333166656897046) (lf 3514795)) (node (node (lf 53328528777233) (lf 15033213024) (lf 53328528777233) (lf 53328528777233)) (lf 175925887434784) (lf 6241869901) (lf 3244363)) (node (lf 7046897705) (lf 99739700883462732043010058) (lf 2007269) (lf 3359091))) (node (node (node (lf 112710479126669) (lf 11677319203) (lf 112710479126669) (lf 112710479126669)) (lf 1080961229026328744) (lf 50033618214931) (lf 1666395641519685682)) (node (node (lf 48930482233365) (lf 126456320278586) (lf 48930482233365) (lf 48930482233365)) (lf 3825655833) (lf 53332287348761) (lf 3162407)) (node (node (lf 123705863905425) (lf 133056342933606) (lf 123705863905425) (lf 123705863905425)) (lf 1745091) (lf 1008927827197329564) (lf 3408215)) (node (lf 58827831877675) (lf 7315628109) (lf 7584161895) (lf 3441021))) (node (node (node (lf 936836693155217544) (lf 15033172003) (lf 936836693155217544) (lf 936836693155217544)) (lf 102816619585683) (lf 8929188018558074372242) (lf 134706483601589)) (node (node (lf 14698127515) (lf 15435874371) (lf 14698127515) (lf 14698127515)) (lf 33539064487963) (lf 123709622395033) (lf 3522869)) (node (lf 1417385) (lf 98531217821732469624815622) (lf 12986944728738600517712) (lf 3514795)) (node (lf 1417261) (lf 5436465223) (lf 58830516477995) (lf 102264245534736))) (node (node (node (lf 14161207443) (lf 13087653934) (lf 14161207443) (lf 14161207443)) (lf 93091568025198314593337364) (lf 14832836821) (lf 208914994659388)) (node (node (lf 6936696433977169445004) (lf 133054732320846) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 499771) (lf 121510733439179) (lf 3440961)) (node (lf 88859811084653856798556166) (lf 14564270279) (lf 63229100089443) (lf 3391851)) (node (lf 15906349229) (lf 53331750412305) (lf 7584194667) (lf 95667712540696)))) (node (node (node (node (lf 1122313) (lf 10469531676) (lf 1122313) (lf 1122313)) (lf 62125695688721) (lf 132505178579089) (lf 16175177937)) (node (node (lf 118207768879251) (lf 126456051843126) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957911) (lf 119311441748167) (lf 3522841)) (node (node (lf 6509830169) (lf 131956428636256) (lf 6509830169) (lf 6509830169)) (lf 1597507) (lf 6510321693) (lf 3359055)) (node (lf 11342766217) (lf 129206509478091) (lf 57731273252903) (lf 3375481))) (node (node (node (lf 5301739531) (lf 12482723875) (lf 5301739531) (lf 5301739531)) (lf 63225878454323) (lf 102158438020455122562727954) (lf 133605898215603)) (node (node (lf 6789122479188201341064) (lf 13825065027) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 466997) (lf 53332287332377) (lf 3244331)) (node (lf 352291) (lf 1745101) (lf 6510338139) (lf 3359067)) (node (lf 58827831861259) (lf 13758980237) (lf 7047274537) (lf 3383707))) (node (node (node (lf 1204243) (lf 1876131) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 5973385299) (lf 7852466233)) (node (node (lf 12550627475) (lf 16107044931) (lf 12550627475) (lf 12550627475)) (lf 1414163272302936090) (lf 1008925627771322520) (lf 3473719)) (node (lf 1876141) (lf 127008023109831) (lf 12986944727638820388896) (lf 3342691)) (node (lf 4094042157) (lf 114912858300615) (lf 13355929156955920744490) (lf 117657408552976))) (node (node (node (lf 7748434236364146507923) (lf 123156980039726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 16443416725) (lf 1974497)) (node (node (lf 8117414155484147122316) (lf 15369683030) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 499765) (lf 120960977617098) (lf 3547567)) (node (lf 127005875314855) (lf 15638077641) (lf 133606435250403) (lf 3539307)) (node (lf 3288719403) (lf 62127843418129) (lf 7584194605) (lf 13087473688))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201374744) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96768768688294) (lf 101553310987325458780586000) (lf 130307900154029)) (node (node (lf 117108525703317) (lf 131953073193006) (lf 117108525703317) (lf 117108525703317)) (lf 16443220149) (lf 48934106587159) (lf 3285391)) (node (node (lf 1310874) (lf 123159932829786) (lf 1310874) (lf 1310874)) (lf 103916332548268) (lf 120410617757850) (lf 3293509)) (node (lf 1384489) (lf 1663051) (lf 827491) (lf 3375473))) (node (node (node (lf 109962438312073) (lf 123155772080156) (lf 109962438312073) (lf 109962438312073)) (lf 7583703057) (lf 8855378520966094717072) (lf 1085497268139327664)) (node (node (lf 14429642899) (lf 13087752250) (lf 14429642899) (lf 14429642899)) (lf 101167352135830) (lf 972895731106496662) (lf 3244321)) (node (node (lf 15100813469) (lf 15705350250) (lf 15100813469) (lf 15100813469)) (lf 1630403) (lf 123709890977997) (lf 3293521)) (node (lf 12416524425) (lf 1053962173263995074) (lf 128108608413863) (lf 3506553))) (node (node (node (lf 5301985287) (lf 1597603) (lf 5301985287) (lf 5301985287)) (lf 92487031319405306755432466) (lf 120410819158163) (lf 133605831098546)) (node (node (lf 50029725442067) (lf 14631329882) (lf 50029725442067) (lf 50029725442067)) (lf 101717107875993) (lf 5973286937) (lf 3457327)) (node (lf 1466531) (lf 47834058006599) (lf 6376054863) (lf 3244381)) (node (lf 129204361732267) (lf 15906480269) (lf 132506789404841) (lf 3539327))) (node (node (node (lf 3422773267) (lf 16107044899) (lf 3422773267) (lf 3422773267)) (lf 4094074931) (lf 5973385237) (lf 206715166064696)) (node (node (lf 1286173) (lf 119860592590926) (lf 1286173) (lf 1286173)) (lf 103366643826858) (lf 51133398278171) (lf 3440955)) (node (lf 56628003282983) (lf 5436416071) (lf 15101304993) (lf 3506535)) (node (lf 11879686315) (lf 13893189830) (lf 129207851638955) (lf 126453501706256)))) (node (node (node (node (lf 73735) (lf 131951596797976) (lf 73735) (lf 73735)) (lf 11745444006) (lf 123709085573321) (lf 62129722695729)) (node (node (lf 30238247673875) (lf 13087719478) (lf 30238247673875) (lf 30238247673875)) (lf 31339772698647) (lf 52232641470487) (lf 3416479)) (node (node (lf 2214830105) (lf 128657491050586) (lf 2214830105) (lf 2214830105)) (lf 4094042145) (lf 6510321755) (lf 3293511)) (node (lf 7046766631) (lf 58829979639883) (lf 1876195) (lf 3482023))) (node (node (node (lf 2885902347) (lf 128653330300956) (lf 2885902347) (lf 2885902347)) (lf 132503030849681) (lf 63227757764691) (lf 63228563054643)) (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (lf 3825655861) (lf 1777753) (lf 3260709)) (node (node (lf 88521223381137) (lf 16242221170) (lf 88521223381137) (lf 88521223381137)) (lf 630857) (lf 123709890928797) (lf 3293523)) (node (lf 1400875) (lf 6241787981) (lf 127558852591782) (lf 3375485))) (node (node (node (lf 114910844559497) (lf 14362632278) (lf 114910844559497) (lf 114910844559497)) (lf 102816485367955) (lf 133605092909203) (lf 7852679253)) (node (node (lf 10404224881745549475850) (lf 1876035) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 101716906541208) (lf 123709622509721) (lf 3277107)) (node (lf 1384611) (lf 56630151012359) (lf 53332555800609) (lf 3408225)) (node (lf 1053937981860438178) (lf 52232238784587) (lf 59930565173323) (lf 10939924496))) (node (node (node (lf 10403094675) (lf 100067235512366) (lf 10403094675) (lf 10403094675)) (lf 7852204085) (lf 14832804051) (lf 7315628093)) (node (node (lf 85837127663781805736280076) (lf 126457662455886) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1548349) (lf 12765570287955625000986) (lf 3350935)) (node (lf 56628003266567) (lf 7047094345) (lf 15101206689) (lf 3309929)) (node (lf 12685025453) (lf 53331750412361) (lf 129758144315562) (lf 85772107743256)))) (node (node (node (node (lf 2617434119) (lf 95667980976156) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 132505178595473) (lf 1657386792527724592)) (node (node (lf 47832446984199) (lf 123157516910646) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501730326) (lf 12617969311018801217558) (lf 3547567)) (node (node (lf 6509830173) (lf 15369764960) (lf 6509830173) (lf 6509830173)) (lf 175925887369248) (lf 6241869853) (lf 3260747)) (node (lf 89464347826477860678582280) (lf 99740291179273090748661770) (lf 1892455) (lf 3391859))) (node (node (node (lf 94568470151309) (lf 11678277678) (lf 94568470151309) (lf 94568470151309)) (lf 1466419) (lf 63228026183699) (lf 1666395090623021106)) (node (node (lf 48932092846101) (lf 128655343566906) (lf 48932092846101) (lf 48932092846101)) (lf 466999) (lf 5973401673) (lf 3260711)) (node (node (lf 1008894837687255184) (lf 131957099724906) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1679561) (lf 1008927827197264028) (lf 3424599)) (node (lf 32438747488267) (lf 14027432139) (lf 62129454243913) (lf 3473789))) (node (node (node (lf 936845489248239752) (lf 15033720928) (lf 936845489248239752) (lf 936845489248239752)) (lf 133603213631667) (lf 8929206032956583854226) (lf 134705476960436)) (node (node (lf 102814874558611) (lf 15436636262) (lf 102814874558611) (lf 102814874558611)) (lf 33539064422427) (lf 1008925627905638600) (lf 3359031)) (node (lf 1482921) (lf 118211393167559) (lf 12986944728738600517664) (lf 3539297)) (node (lf 3288703019) (lf 5302214727) (lf 1630362445917470794) (lf 9664225296))) (node (node (node (lf 12013756563) (lf 113261375242286) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 16443449557) (lf 208914457788476)) (node (node (lf 8117288054694580748428) (lf 119861129461846) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4094124085) (lf 121510733439131) (lf 3473729)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 106993846205060452603936802) (lf 3441003)) (node (lf 15906218125) (lf 62127843434513) (lf 7315742797) (lf 100065759117336)))) (node (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (lf 3288702993) (lf 132506252353737) (lf 16175177905)) (node (node (lf 12282175639) (lf 128655075131446) (lf 12282175639) (lf 12282175639)) (lf 101717107859607) (lf 119311441748119) (lf 3244315)) (node (node (lf 6509830161) (lf 133055940280416) (lf 6509830161) (lf 6509830161)) (lf 581699) (lf 6241820701) (lf 3408207)) (node (lf 15637749927) (lf 129207314784459) (lf 1612345848116297798) (lf 3408249))) (node (node (node (lf 3154255879) (lf 12483584058) (lf 3154255879) (lf 3154255879)) (lf 32439284424723) (lf 120410953392339) (lf 134156727894226)) (node (node (lf 7969714099905612644488) (lf 13826023502) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825541145) (lf 5973385241) (lf 3326251)) (node (lf 417827) (lf 1876173) (lf 6510338135) (lf 3391835)) (node (lf 90067113590792198824411146) (lf 14832771277) (lf 7584161865) (lf 3408255))) (node (node (node (lf 1543675923) (lf 15435874339) (lf 1543675923) (lf 1543675923)) (lf 8929043885775664726162) (lf 6241820755) (lf 7047159865)) (node (node (lf 14698111123) (lf 16107724912) (lf 14698111123) (lf 14698111123)) (lf 1414162721943142426) (lf 1794139) (lf 3506487)) (node (lf 1876149) (lf 963883583378350274) (lf 123709890961617) (lf 3359079)) (node (lf 3288702989) (lf 114363102478534) (lf 1630361895557480490) (lf 119856431841296))) (node (node (node (lf 29139004497941) (lf 11677769774) (lf 29139004497941) (lf 29139004497941)) (lf 12685090997) (lf 9003002018649834406036) (lf 1966304)) (node (node (lf 10805797015) (lf 126458199326806) (lf 10805797015) (lf 10805797015)) (lf 499757) (lf 990912328639266970) (lf 3178821)) (node (lf 127005875364007) (lf 14027399305) (lf 8634112179769926238370) (lf 3244397)) (node (lf 3154468903) (lf 62128917192777) (lf 7315497005) (lf 113259898847256))))) (node (node (node (node (node (lf 1335443) (lf 15369175064) (lf 1335443) (lf 1335443)) (lf 96768768688294) (lf 123709085573325) (lf 1080994217999302828)) (node (node (lf 954862087250813074) (lf 133052584837166) (lf 954862087250813074) (lf 954862087250813074)) (lf 1499191) (lf 52232775721031) (lf 3293443)) (node (node (lf 1310870) (lf 14630559834) (lf 1310870) (lf 1310870)) (lf 103915929829532) (lf 1810525) (lf 3342661)) (node (lf 3288670247) (lf 50033081294923) (lf 860261) (lf 3408241))) (node (node (node (lf 221195) (lf 10469810204) (lf 221195) (lf 221195)) (lf 91882494582086001678942224) (lf 8855446076609772716176) (lf 1990771)) (node (node (lf 118209782145171) (lf 113262180548666) (lf 118209782145171) (lf 118209782145171)) (lf 101167352037526) (lf 118761685926038) (lf 3178789)) (node (node (lf 10805780625) (lf 16107044965) (lf 10805780625) (lf 10805780625)) (lf 1663171) (lf 123709890977949) (lf 3162451)) (node (lf 15637881001) (lf 1679437) (lf 127008828350631) (lf 3539321))) (node (node (node (lf 1187857) (lf 13825064995) (lf 1187857) (lf 1187857)) (lf 102816619602099) (lf 133604958691475) (lf 2007157)) (node (node (lf 50031738724379) (lf 15033172035) (lf 50031738724379) (lf 50031738724379)) (lf 101717040857256) (lf 123709622509781) (lf 3522863)) (node (lf 1859747) (lf 56630151028807) (lf 12913153249393756520526) (lf 3211615)) (node (lf 129205167038635) (lf 8707854109071898132620) (lf 1049465172316979368) (lf 83572547584016))) (node (node (node (lf 5570256915) (lf 16107462768) (lf 5570256915) (lf 5570256915)) (lf 7852171315) (lf 7852499029) (lf 7852630109)) (node (node (lf 33537319477275) (lf 123159127523406) (lf 33537319477275) (lf 33537319477275)) (lf 103366643826842) (lf 52232909905995) (lf 3473723)) (node (lf 56628540153895) (lf 5973286983) (lf 15101272273) (lf 3539303)) (node (lf 12684992683) (lf 1712209) (lf 129758144512202) (lf 128652524994576)))) (node (node (node (node (lf 188423) (lf 133051108442136) (lf 188423) (lf 188423)) (lf 1450033) (lf 132505178595529) (lf 62129454063665)) (node (node (lf 30238247673863) (lf 113261912113206) (lf 30238247673863) (lf 30238247673863)) (lf 30239992635415) (lf 47834326425623) (lf 3449251)) (node (node (lf 53328528777241) (lf 131956025983066) (lf 53328528777241) (lf 53328528777241)) (lf 3825606689) (lf 53332555816989) (lf 3424585)) (node (lf 3825606697) (lf 50033081278475) (lf 1908965) (lf 3506545))) (node (node (node (lf 5033385995) (lf 131951865233436) (lf 5033385995) (lf 5033385995)) (lf 132503030833297) (lf 63228026200147) (lf 1666395641519816786)) (node (node (lf 31338296188951) (lf 12483076154) (lf 31338296188951) (lf 31338296188951)) (lf 3825655861) (lf 5973401685) (lf 3309861)) (node (node (lf 123705863938201) (lf 128658296356966) (lf 123705863938201) (lf 123705863938201)) (lf 11953940565911115726914) (lf 123709890863261) (lf 3342675)) (node (lf 32438747504683) (lf 7315529805) (lf 127008761233574) (lf 3391869))) (node (node (node (lf 114910844690577) (lf 14630469667) (lf 114910844690577) (lf 114910844690577)) (lf 133603213615283) (lf 133605361344659) (lf 958549)) (node (node (lf 10537361555) (lf 1597541) (lf 10537361555) (lf 10537361555)) (lf 1531963) (lf 119311441666201) (lf 3326259)) (node (lf 1417379) (lf 98530627489893313900199942) (lf 53332555735073) (lf 3440993)) (node (lf 1053944578930204834) (lf 5436465227) (lf 59930565173291) (lf 95667175669776))) (node (node (node (lf 10403111059) (lf 102266258800686) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 16443416787) (lf 208914994790492)) (node (node (lf 121506840682651) (lf 128656685744206) (lf 121506840682651) (lf 121506840682651)) (lf 4094124085) (lf 12765570287955624935450) (lf 3375425)) (node (lf 56628540137479) (lf 99135754527527676485877768) (lf 1013430876934635680) (lf 3342697)) (node (lf 11879686285) (lf 62127843434569) (lf 129207784521898) (lf 10200834072)))) (node (node (node (node (lf 4764917767) (lf 100066027552796) (lf 4764917767) (lf 4764917767)) (lf 3288719377) (lf 132506252353741) (lf 1657386792259289136)) (node (node (lf 10268893331) (lf 12214640694) (lf 10268893331) (lf 10268893331)) (lf 1396146124410372118) (lf 12617996333166656798742) (lf 3383707)) (node (node (lf 2214797329) (lf 126458870415456) (lf 2214797329) (lf 2214797329)) (lf 175925618933792) (lf 6510321749) (lf 3293515)) (node (lf 11879653543) (lf 99740291233316286277107722) (lf 57731273482311) (lf 3424627))) (node (node (node (lf 112161730035853) (lf 12214255651) (lf 112161730035853) (lf 112161730035853)) (lf 32439284441139) (lf 102157552558725185994768402) (lf 134706483716275)) (node (node (lf 84628054252200188107210760) (lf 131953878499386) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825655849) (lf 5973401625) (lf 3424553)) (node (node (lf 1335331) (lf 133056611369066) (lf 1335331) (lf 1335331)) (lf 1745097) (lf 995415378645057692) (lf 3490135)) (node (lf 58827831894059) (lf 14832738507) (lf 62129454243881) (lf 3539325))) (node (node (node (lf 936845490254913676) (lf 1876003) (lf 936845490254913676) (lf 936845490254913676)) (lf 133602945163411) (lf 8929206034056095482002) (lf 7852597337)) (node (node (lf 120407060603027) (lf 15704342595) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272303001642) (lf 977398781112287384) (lf 3408183)) (node (lf 1876137) (lf 127007486189767) (lf 12986944728738600452128) (lf 3162467)) (node (lf 4094009387) (lf 6375989323) (lf 1630362445917470762) (lf 13087408144))) (node (node (node (lf 14161240211) (lf 117659421818926) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 16443482325) (lf 1711431637323710524)) (node (node (lf 8117414157133615939732) (lf 123159664394326) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124077) (lf 121510733373595) (lf 3506497)) (node (lf 100617059377319) (lf 13490512009) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 1433647) (lf 62128917192781) (lf 7315742765) (lf 102264782405656)))) (node (node (node (node (lf 110511187435657) (lf 113260167282716) (lf 110511187435657) (lf 110511187435657)) (lf 7583703085) (lf 123709085524113) (lf 16175145169)) (node (node (lf 14429659287) (lf 131953610063926) (lf 14429659287) (lf 14429659287)) (lf 100617327796375) (lf 119311441649815) (lf 3375389)) (node (node (lf 10625756950164750401552) (lf 15435874405) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 614467) (lf 6241755165) (lf 3457359)) (node (lf 12416589993) (lf 129207314800843) (lf 1612345848116297766) (lf 3424633))) (node (node (node (lf 5301739527) (lf 548899) (lf 5301739527) (lf 5301739527)) (lf 63225878470707) (lf 133605092925651) (lf 134156727894194)) (node (node (lf 7969822190145161576596) (lf 14362001475) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 466985) (lf 6510288969) (lf 3359023)) (node (lf 811043) (lf 1876181) (lf 6510338127) (lf 3440987)) (node (lf 90068884478223274941366282) (lf 15906513101) (lf 7584161833) (lf 3441023))) (node (node (node (lf 5570207763) (lf 15436374118) (lf 5570207763) (lf 5570207763)) (lf 8929061900174174208146) (lf 5704933397) (lf 206715971502168)) (node (node (lf 14698373275) (lf 16241279043) (lf 14698373275) (lf 14698373275)) (lf 103916399648939) (lf 52233044189267) (lf 3522871)) (node (lf 1026919682631073954) (lf 1035941177416278210) (lf 15101305049) (lf 3408231)) (node (lf 7315267629) (lf 114363102478534) (lf 130307900334283) (lf 123154966773776))) (node (node (node (lf 10182981059645284720658) (lf 15369355310) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12416622741) (lf 1761367) (lf 3162371)) (node (node (lf 10738679958) (lf 128657222615126) (lf 10738679958) (lf 10738679958)) (lf 499741) (lf 120960977617050) (lf 3195205)) (node (lf 819750800968704162) (lf 15638143177) (lf 8929260084949279064226) (lf 3309933)) (node (lf 1360113478899417126) (lf 53331750363153) (lf 110016382146554406048989228) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3a49dc4490945 0xf6249ec2250432 0x129a49fc3f10a7e 0x167a31cc2a50c72) (w 0xd024a0c139027e 0xdc41f0494386f2 0x24f430b494587ca 0x25263dd875c928f)) (q (w 0x20224a5c5b3122d 0x1eec377494d8986 0x102e20583e0929f 0x1d8c33086910f45) (w 0x1be634a86f892a3 0xb9a4a6c94d122d 0x1e843cf49538186 0x1e224abc6f312ab))) (q (q (w 0xc5a4acc79f0f42 0x15ec2d4495b844a 0x133e267834092bb 0x1d3a4afc7bb0d7d) (w 0x15644b0c79f0f42 0x197a4b2c66312c7 0x1ee433c49678b66 0x1eec3cd49698d2e)) (q (w 0x25b63dd874a92d7 0x19e43a587bb0f71 0x1e6a4b8c55912df 0x259c2ce89739292) (w 0x1eec37049758b66 0x1aba4bcc74b12ef 0x25ee0a587050e92 0x25a43cd497d865e)))) (q (q (q (w 0xc5a4c0c66312ff 0x1d8a4c1c66312ae 0x261e2d189858d22 0x1afa4c4c97f12cd) (w 0x25ac36a46bf929e 0x262e1cf84fa92d7 0xa924c6c97f0cc1 0x6742e4498f8556)) (q (w 0x264e22484fa9323 0xf8c4a1c3b51285 0x265e3dd8784932b 0x19e430b89998f72) (w 0x95c152499b8b66 0x169c154499d8132 0x19124cfc2570c8a 0x72410649a180ea))) (q (q (w 0x26960b581fe9347 0xb924d3c2550549 0x86418b49a984aa 0x243c287882e9357) (w 0x26be3e18678935b 0x12424d8c2f1105d 0x1bc08249b38686 0x36c17349b5820e)) (q (w 0x14f447a49b784b2 0x37427f49b98a76 0x23dc2a089049377 0x26541f249b99372) (w 0x251e2d98946932b 0x15644dec65d0c2d 0x1bbc3a58785062e 0x51412c800a937f))))) (q (q (q (q (w 0x23d41ad890a9383 0x271620983e29387 0x1b2a4e3c12b020d 0x90c35386cb8f52) (w 0x2a408449c98296 0x273615a82909397 0x10fc25384750c79 0xdd42d285c6939f)) (q (w 0x274617983108b4b 0x27424e9c2810ca9 0x1afe10c81ff0d7e 0x275632882f50ce1) (w 0x85610a85bf0c25 0x18444ebc9970eb9 0x276e4ac861293b3 0x10241a049dd8cca))) (q (q (w 0x8224efc37106be 0x278e0e289e18452 0x1bba4a9c2ed12a5 0x1e6438049e592ee) (w 0x1484197874513cf 0x1d160be85aa8a43 0x27a63d787b10e99 0x22424f5c09f020d)) (q (w 0x27b6081809d013e 0x27be460884d0015 0x1bdc4f8c7530ea1 0x27d63c6871e93e7) (w 0x1b62390c7530e41 0x1ec437846d98d1e 0x27e618a89f78f5e 0x1cea4fdc0d70015)))) (q (q (q (w 0x27fe3a589fd8f76 0x1b8a500c6930dd1 0x28043a14a038f62 0x20f44fd88aa9403) (w 0x214400549fb914a 0x36406a8851918a 0x27f43d649fb93f6 0x2154464800a940b)) (q (w 0x229441e800a940f 0x1ab2504c0cf107b 0x1fc0a586990f06 0x1494206834080ff) (w 0x282e3df86788d33 0x23d2267c4c9099d 0x1b12506c5430a8a 0x151447b46c58d22))) (q (q (w 0x14f443d4a0f8a7e 0x101c1a04a1190ee 0x22442a088929427 0x216e42d800a942b) (w 0x3740054a178682 0xc9c19484fa9433 0x28763dd86d49437 0x1bba50fc9570cc5)) (q (w 0x288e14a8a21943a 0x1cd2349c6930db9 0x1eec39846dd8f42 0x2a513c79b144b) (w 0x1f0241cc88d1072 0x1a543634a298f1a 0x28ae15a88908d8f 0x1d2a516c17d0551)))))) (q (q (q (q (q (w 0x1ec43d74a2f944a 0x28ce15a88949463 0x1ab412286850d99 0x23ec426815e848b) (w 0x1ab637e832e8d0b 0x1a2e0a5868b0d61 0x1ac6197826b12f5 0x36c426c0970205)) (q (w 0x28d62c9863e92f7 0x14ec4284a378b1a 0x27cc18a4a39940e 0x28f606f81089477) (w 0x28fe456853d1151 0xaa2520c44b094d 0x2142521c141028a 0x12aa522c0df01b6))) (q (q (w 0x2a523c3250652 0x7242f64a4981b6 0x293603a800a9497 0x1b5a527c0a9020d) (w 0x1e6c3314a519406 0x29562bd85e894a7 0x82a52bc0dd0205 0x1eec38d4a5982fa)) (q (w 0x1cf252ec74b14b7 0x15ec3224a5f8f62 0x298e1ad83e294c3 0x1682532c35507c5) (w 0x16b2347c68f0ec2 0xd82533c1790b8a 0x101c1f04a69864a 0x29b60be820c94d7)))) (q (q (q (w 0x1ee2537c4311215 0x29c633c8315129e 0xbc44154a7385fe 0xbc445c4a759166) (w 0xbfc40a4a779062 0xc9419585ae94f3 0x29f62d985a094f7 0x2a53fc9d70c2d)) (q (w 0x2a540c83510e6 0x2a521ca471486 0x2462424c8bd1092 0x164c31e4a838ae6) (w 0x11042534a858b1a 0x602544c4c9150f 0x1d4c3e141818282 0x26412982a48f87))) (q (q (w 0x2a36348878a9517 0x2412547c4b110ed 0x181a548c8250a2a 0x109a549c591077e) (w 0x1dc2213c3370676 0x2a563cd87718f76 0x2a5e30889590cc9 0xb2616581550591)) (q (w 0x82a165c217062d 0x1e843cb4a99841e 0x2a6e3dd87928f2f 0x4840814a9d8dde) (w 0xb1a550c09f153f 0x1292551c15302b2 0xc4a252c3250652 0x2a9e3398aa593ee))))) (q (q (q (q (w 0x1dc43d64aa985fe 0x1e12556c5d51557 0x10f41a04aaf9536 0x2ace11a82e49563) (w 0x25dc3cd4ab5835a 0x2ae6052800a956f 0x2a5e2f985b3152d 0x2aee13a827d05cd)) (q (w 0x19bc55eca310f39 0x70c1044abf8cc2 0x2b0e06f81049583 0xb62562c6ef0625) (w 0x2b261898ac793ca 0x2b2e47385431209 0x1a9c566c7a90cfd 0x6e4567c14b000a))) (q (q (w 0x16c433041b98362 0x2b4e261866295a3 0x1e5256ac2ed05cd 0x12241494ad78f62) (w 0x1a343cd86d70cc6 0x12263c987950d2e 0x1204149896b0cc5 0x12262448633091a)) (q (w 0x12363ca87b10ebd 0x12150c2350541 0x29a233fc6810cfe 0x28c005468186e2) (w 0x1e4e51887868d1b 0xa5a3cac6490c65 0x247411f82d714a2 0x2b6606e8a0694a3)))) (q (q (q (w 0x25ae14a896b0cc9 0x1a061f2868107c1 0xb6a56dc1e5039d 0x2b7618989e593ca) (w 0x13fa56fc2b510d9 0x14fc4724ae181be 0xd02565cacb0a76 0x8fc16e4ae3881e)) (q (w 0x1a5634a86ea95cb 0x179a573c2b30ffd 0xae45694ae9873e 0x2bae052810895a7) (w 0x422576c08b0211 0x5ac2d14aef8146 0x51c2c6857e95e3 0x2bce4bb87ac8aff))) (q (q (w 0x209417c867305b2 0x8fc50380cf1522 0x21544648a49115a 0x6b416d48558186) (w 0x1b8634b820d0dc2 0x238a244c6490911 0xe7c57ac8e70a7a 0xc5a57bca0f1372)) (q (w 0x16cc3324af9856a 0x265e4cb871a95f7 0x832348c6910de9 0x7241044afd835a) (w 0x1a46348878a95ff 0x41a3c5c615062e 0x1cc0844b019572 0x2c1611f86349607))))))) (q (q (q (q (q (q (w 0x2bd2583ca190a09 0x1cc0814a0f941e 0xc4c510829295eb 0x2c2607084fe9443) (w 0x8223bbc78d0eed 0x8220f6c1e703da 0x8fc16c4b0b832e 0x1dce3d88772961b)) (q (w 0x2c3e503853f1091 0x1f6a588c0970015 0xb0410b87ff024e 0x2c5634a82d69627) (w 0x36c455853b1159 0x14ec4854b1781ba 0xca42824b19922e 0x1ea43934b1b864e))) (q (q (w 0x10dc58ec6fd0e4f 0x1ea43884b1f865e 0xcbc1c986fd0e23 0x1a6629186989643) (w 0x20f2591c39f0a09 0xdd40d54b2581ba 0x85c3f441ab86ee 0x7dc10c8b27910a)) (q (w 0x2c9e49e8b269653 0x19d2595c1610529 0x6b41754b2d8be6 0x2cc649e8612965f) (w 0xf8a599c56d07c5 0x131c1a04b3586ae 0x2cde25584a706aa 0x2ce626583550951)))) (q (q (q (w 0x185259dc4490a09 0x1e843b04b3d8be6 0x2d061ad83e4967f 0xd025a1c5250a01) (w 0x149427d4b458a4a 0x2d262398340968f 0x4225a5c5650209 0x3740844b4d8942)) (q (w 0x131c2658340969f 0x294e3248a5296a3 0xb325a9c56b0205 0x11b41a04b5582a6) (w 0x2d162918b4496af 0x198a5acc7b10e65 0xf6c2514b5b896e 0x185c4eb85a096bb))) (q (q (w 0x2ab6556867493af 0xf8a5afc7770bb1 0x2d2c27f4b6186e6 0x2d960bf85aa96c7) (w 0xf92509c40d1425 0x104c1ef4b67864a 0x2da620883dc87bf 0x2dae428854113dd)) (q (w 0xa945b6c1990301 0x2a5b8c2a916df 0x2d9a3f8c7fb0fe2 0x150c4844b67864e) (w 0x1eb433a4b7391d6 0x2b3437e46978d2e 0x2b3a566c32f000a 0x167a11ec237047a))))) (q (q (q (q (w 0x29fe2d9816b14fe 0x2a5bac2850ca9 0x150c424414d829a 0x10741a04b7790a2) (w 0x224c2a1888e96f3 0x1ff42a1880096f7 0x2dfe12a82a896fb 0x2834472854111c5)) (q (w 0x23ec2a288ea9703 0x2e1606e81049707 0x2e1e424854513dd 0x25f25c4c25505d5) (w 0x2bea5c5c6510c9e 0x151445e4ab7956e 0x151447f4b8d9182 0x15143ec4b8f91de))) (q (q (w 0x151443b4b918fb6 0x15144784b9390ea 0x15044554b959202 0x15044854b979152) (w 0x150443c4b9991fa 0x15044004b9b90ee 0xacc3f94b9d8ffe 0x5ac4044b9f90da)) (q (w 0xa4c14b8b9f0566 0x24042a0890e973f 0x2e8e09581049743 0x21ea2bec58d0af9) (w 0x15525d2c8750a7e 0xcec29a4a3b9476 0x100c2ac45338a66 0x2ea63a9878e974f)))) (q (q (q (w 0x18f25d5c449094d 0x110c27f8bad88ee 0x2b1e5638314975f 0xf725d8c12912f5) (w 0x21d45098bb3873e 0x21cc2bd88810692 0x52a5dac34310fe 0x11d432a4245848a)) (q (w 0x2c9a5dbc641094e 0x13fa5dcc20f0412 0x19125ddc505076e 0x9241524bbd84aa) (w 0x2f063248980977f 0x1ef25e1c96f0aa9 0x19e42758bc594be 0x2f2629d850d178f))) (q (q (w 0xe1e1c3838f1599 0x2f2e1bd83710b59 0xc4a5e6c3a309f5 0x287c1894bcf85fe) (w 0x2f4606f82e6943f 0x1a5e27586970e75 0x18f42d886470cbd 0x17941754bd38b52)) (q (w 0x17525eac0df0a0a 0xddc0124bd78be6 0x1c8a5edc1a517b3 0x1544202832f13ce) (w 0x2b32391c36b08b6 0xd024f3c4330856 0x2de25eec4d309a2 0xc2c3314b79882e)))))) (q (q (q (q (q (w 0x258c3324bdf8aaa 0x26d24b1c5b30986 0xd6c2554be18246 0x2f9628684ee97c7) (w 0x19e2585cb0b0419 0xe141f04be78f7a 0x13b44ff855497d3 0x2fae160866493ff)) (q (w 0x49c0834bed8fe6 0x2ea65d4875097df 0x102a5f8cb1117dd 0x88c3094bf38732) (w 0x1abc0a585b717eb 0xbf419787050e92 0x19bc33a846304de 0x18fa2dbc7850f5a))) (q (q (w 0x9b41894bf784aa 0x2fe617d867105f6 0x2fee2da83fd0c21 0x42c5fec0d10209) (w 0x2fd62df8bf497ff 0x48c600c0d30209 0x301604f8bee9807 0x194c0af86030b91)) (q (w 0x302609380fe980f 0x29762ac8a5d07b1 0x16aa349c6930e6d 0x1562605c17b0b8a) (w 0x14345e14c0d87da 0x3fe04580fe981f 0x30463ac85790b39 0x1f0e33c87c30e6d)))) (q (q (q (w 0x1ef2609c51b1785 0x19e460ac7af0f62 0xcba60cc66f182f 0x2fc3f947078e0e) (w 0xaac057810b1837 0x1ccc3318555092e 0x1ebc3d8879d0e9a 0x11d423d850d0cde)) (q (w 0x14342aa40af8c8e 0x1ebc5ac84968e9b 0x1434057866f0116 0x1eb43384b598c8e) (w 0x307e05484a6983b 0x22143f982c112c5 0x42c1f3861b0992 0x2a408383e1094e))) (q (q (w 0x1d8a4b1c8810a76 0x1d8e2ce86791452 0x2cda514c8850b66 0x3086439887f0152) (w 0x21ea611c0a10fe5 0x258e19d8c2112c6 0x129c610c0710015 0x309e04f87f2984b)) (q (w 0x1ec43ce8ad395a6 0x17c4286866f0f5e 0x1982614c64710da 0x1d743dd879b15be) (w 0x7ac2f785710b3a 0x19ec44286070b66 0x129c1a18c2910f6 0x21fc32384750946))))) (q (q (q (q (w 0x1992614c8810676 0x22142d9859d12e6 0x25b436a4c2b9102 0x42236ac2930aaa) (w 0x27dc33a496d9492 0xbcc08d83131493 0x20d4286896d10de 0x25b615c85f110e6)) (q (w 0x1fcc4b6849f07c9 0x19e24b6c86d0992 0x30be3c68c2d8f82 0x30aa514ca291101) (w 0x1fcc1f082b90c36 0x128c1a1886d013e 0x130c6134c31894e 0x25b42538c311867))) (q (q (w 0x258c614863d0ae2 0x27642ce496d90f2 0x104444285b313b3 0x128c1a183e107ce) (w 0x15c44b6887b16a2 0x21fc4b18c290c7a 0x220419d85f110e6 0xbcc437496390f2)) (q (w 0x258c1b083e492db 0x46c607436190e6 0x21ec3f9854312c7 0x128c2568b510992) (w 0x132619d887310fe 0x1cda614c10b0205 0x30c5f24c318ea6 0x2541f68103070e)))) (q (q (q (w 0x125c2a9808b0126 0x42c39b87430ea2 0x21b44d78c0f0ea6 0x150c43e883310e2) (w 0x19d261ac3490a1a 0xbcc61bc679182a 0x143461a825510de 0xd245ac84590c82)) (q (w 0x21dc54785f10a86 0x30e628a8814986b 0x15c461dc67b1451 0x1d8a61fc63d187b) (w 0x16cc0f585ef0ae2 0xcec43f88850c0e 0x310643a85430cf6 0x4cc2b785070b6d))) (q (q (w 0xf9c1fa83eb0f9e 0x1d743dd87850c22 0x20cc43885b30b3a 0x31023aec4ad10fa) (w 0x21dc61a887b0692 0x21d4439835f0992 0xd86440887906c2 0x19e416e86950f89)) (q (w 0x20d44398a1885bb 0xd861b085050993 0x2bc2cd848f052d 0x1c432f84eb10da) (w 0x1e7436b873b04ae 0x1eb43d887bb0016 0x20d4286866f0f5e 0x191c1c285f110e6)))))))) (q (q (q (q (q (q (q (w 0x177c31e8645046a 0x123e4c48884815f 0x2bc43d88810cf6 0x18f443c88810c8e) (w 0x1eb433740af8bbe 0x20543dc85150f76 0x7cc0fa80fb0cf2 0x19ec005860700ea)) (q (w 0x17c4439887f106a 0x2866094856e8b37 0x2bc547859b10f5 0x191419d88791736) (w 0x18f423b847b0c8e 0x13fa057c8770bbe 0x11dc61280af149a 0x20d431e864508ea))) (q (q (w 0x2be1b085df10e6 0xd864b389590c21 0x1d542cdc6f9179d 0x30d6085810492b3) (w 0x1f14620c6fb0dbd 0x1842621c6790526 0x42c0834c4587ce 0x312608d8bc2988f)) (q (w 0x3062625c7b117cd 0x2632626c6470a1a 0x30543384c4f95be 0xf8443a4c158cf2) (w 0x18445d4855298a3 0x3156172886e98a7 0x181c0af8c0b04b5 0x315e2bd81eb1382)))) (q (q (q (w 0x16ac0bd8ad310d9 0x2214301815f0b8a 0x1ec43ce871d127e 0x20d4286866f0f5e) (w 0x5fa569c5f110fe 0x15ec60385ab053e 0x54c33d860698b3 0xe14569887b18b2)) (q (w 0x1c443a8c570bde 0x128c253834306b6 0x20d443f833b10e6 0x191423a86530c8e) (w 0x2b4e057857b0c7a 0x5fc62bc2570015 0x15ec0a98c070b56 0x31666208296980f))) (q (q (w 0x19ec43d8a8f16b1 0x57c2e285a90686 0x21dc5cd8c070c0e 0x17c4439887915a6) (w 0x194c41a887f0676 0x2bc2bd863d0c8a 0x29365268bae95a7 0x2bc2bd864515a6)) (q (w 0x128a057c873106a 0x2fec2db4ad386be 0x1eec3a587850aa6 0x20cc43886790f72) (w 0x2d66440888510fa 0x2d625fdc4ad0945 0x2d661f0887507e2 0x21fc603c27b0ca9))))) (q (q (q (q (w 0xd24253887698b7 0x1d84332859d095a 0x22c3dd87a10f36 0x19e462187b90f7e) (w 0x31762d9886d15be 0x30c40a812301f1 0x19d416c893d0a2a 0x1e143d686eb0c26)) (q (w 0x1ee43e287bb0df6 0x21bc18282f30cf2 0x16cc62e824b04aa 0x8d462d863d0ae2) (w 0x150c4408885078a 0xefc30283e110ea 0xd041dc86010786 0x17c4057887f10e6))) (q (q (w 0x16cc3238c4e8497 0xc140c082a2860b 0x19044e9865502aa 0xf8443a85430496) (w 0x220444283bf0772 0x21cc05783410c02 0x5540c0424b90fe 0x13ec43c43058546)) (q (w 0xd041e183b90496 0x92e43f8873015e 0x19142f789c10395 0xee4302824b0af6) (w 0x21fc41a80af0682 0x17c45ac40af90e6 0xbcc62a424b910a 0x143412543c585da)))) (q (q (q (w 0x92e29d83a7077e 0x17bc31d83c5186d 0x92c303850d03d6 0x14ec05785f110fe) (w 0x3dc40a424b90f6 0x42c17680c301ce 0x1d3433a84ed01cf 0x1e843a587ad0e7e)) (q (w 0x124439887350f76 0x186c1f088750692 0x11c42368877151e 0x18041a0850d087e) (w 0x17c4439887f0496 0x14ec44080af0852 0x10a45e4424b90f6 0x21ec12580af070a))) (q (q (w 0x113c41a800a8497 0x2bc125887910e6 0x1d3606988148497 0xae44bfc97f0cc9) (w 0x266433c4b5990da 0x313e2b581069333 0x4cc3f94c55893a 0x317649e82c118b7)) (q (w 0x1e143cd86130cca 0x16dc0988c3898bf 0x1844309836b127a 0x1ee43dd878518be) (w 0x150c62a856f0cf2 0x112443c83e110ea 0x16cc43e883310e2 0x30e61d38881110a)))))) (q (q (q (q (q (w 0xcbc3ab87a90df9 0xfbc327857918ab 0x1d9430889670b3a 0x1eec3a987850f36) (w 0x16cc24887310e6e 0x15e44ec47378692 0x1f3c3a483f50eb2 0xcbc3f981330e0a)) (q (w 0x12d425784b70ade 0x2e4c1a48737095a 0x30e443b83e110ea 0xe9c1dc83c3077e) (w 0x189c43e883310e2 0x2bc21485f10b96 0x220444285b30496 0x145409288148e6f))) (q (q (w 0x2e6c1f08385178e 0x21e42b78429087e 0xd04235846d0886 0x1cdc12580af10e6) (w 0x289462f49d990fe 0xe1434b4c398922 0x205453c85ef0a2a 0x1fcc3ae812f0ae2)) (q (w 0xd2461c84b5096e 0x181c0f589d910ea 0x21dc44285b30ade 0x110c43c843f1736) (w 0x21cc1a0846b08da 0x2204125873710fe 0x1d762f880af0852 0xf9c4ecc9990c21)))) (q (q (q (w 0x1d742f888850b66 0xd04221843f1736 0x2bc439887f0e6e 0x92e125867b1102) (w 0x1f3a39bc5b30b39 0x1cc152475d8266 0x31861c285ee9873 0x42c08d89eb0fe5)) (q (w 0x18140e585ee98c7 0x2a302c3410772 0xcba632c879089e 0x1d2c2a947018e02) (w 0x319e1f087bb07ce 0x16c4634c35d0b51 0x16a44c885ae98d7 0x1b8e62586e29323))) (q (q (w 0x11340054c4b85b6 0x2bc636c873106a 0x31c614282e698df 0x1dc03c863f0caa) (w 0x21cc41a84510c0a 0x15ec63784dd015e 0x2a125c24b10fe 0x21cc41a824b088e)) (q (w 0x21cc41a8c65015e 0xf9c5f440af815e 0x19e463387b88497 0x21cc41a8ab88c0b) (w 0x319608e87ce9573 0x2eea633c96f0aa5 0xe6c1f04c6f8992 0x31d61a08a1318e7))))) (q (q (q (q (w 0xe1c08180c309dd 0x2d1e1ce8b4698ef 0x1d246084c7990f2 0x144f386870b6a) (w 0x125c1c78433001e 0x1c6c398893f0922 0x1d2c3a987bb0eca 0xd2429e85530ea2)) (q (w 0x191c339438f87e2 0x125c51785528b6b 0x12ac04f84da945f 0x1d842ce83430946) (w 0x15c433c87bf0f42 0x21cc1a0839b0bce 0x136a608c0af10fe 0x31ee25184ab0142))) (q (q (w 0x21ec2d9853b1821 0x19040ac86549823 0x2c07080750396 0x17b460888791776) (w 0xd0405788350736 0xcba608c87f10e6 0x1d241a38c7d8e0a 0x52c2b886af0b3a)) (q (w 0x193c328818f0c7a 0x259c33286170c8e 0x1d4c3d287650f1e 0x314c2a985fb0ea2) (w 0x13ea3c7c3f10b66 0x141c2868879073a 0x2e9456984ad0f1e 0x21c443d8c1110ea)))) (q (q (q (w 0xe9c440887d1066 0x221443f88730682 0x304616087f28f4b 0x1912535c39b14d5) (w 0x30aa603c63d180e 0x21fc60385710582 0x12ac0548b589857 0x16cc2a18c2b0686)) (q (w 0x1fcc63c8881110a 0x21d456984ad099a 0x21cc1a087a514d6 0xf9c63347a590fe) (w 0x21d41cd860496b3 0x21c4547850d0f1e 0x22041d3887d1066 0x1d8a302c8770a82))) (q (q (w 0x21ec63a88750692 0x21cc1a085410c0a 0x15c444088850b66 0x1e9443b887f180e) (w 0x2e4c547878e8c0b 0x14941f0887b10ea 0xe7427d8507077a 0x21c43d2860510f2)) (q (w 0xe9c440887d1066 0x221443f88730682 0xb0408683128c0b 0x1e3e20483e08ec7) (w 0x26c3f947a58736 0x30ae25684c3094e 0x21fc43987a50681 0x42c58047a58c0a))))))) (q (q (q (q (q (q (w 0x2f0c580c873106a 0x21cc56984ad18f3 0x5463b4c7f90f6 0xfb4219842b0116) (w 0x154c24884970b46 0x1d2c39e87350ec2 0x42c3dd87b10f42 0x2f0c3dc87bd0f7e)) (q (w 0x21f441988710cf2 0x21dc54783490a76 0x14343d2887518fe 0x15c4440887b0a76) (w 0x181433d887f180e 0x10cc21583868c0b 0xf6424885b9002a 0x1c6c398859d0b46))) (q (q (w 0x1d2c3a987bb0eca 0xd242a98a2f0ea2 0x72c0ac8bb68e37 0x2c070807500de) (w 0x2bc2f68bbb106a 0x21fc4398341073a 0xcba3d2c60510f2 0x2c7621d8a2f963a)) (q (w 0x125c2dc805d08be 0x1cc42ce80eb0922 0x1bec3dd87650d46 0x1d443aa874b0ea6) (w 0x2a3c43a85550692 0x1e9443b83e11726 0x205443d82ff022a 0x141c29583bd0a4a)))) (q (q (q (w 0x21c45dd84fb0186 0x15c41d3862710fa 0x181443c839d0bce 0x2bc43f88730682) (w 0xa4c436405d9102 0x18163a9874288bf 0x1cc617182dd10dd 0x17b428281ad0186)) (q (w 0x30bc38f4743846a 0x1cee4a7873a8ea3 0xe3e28685f9071d 0x2b4a247c48f1101) (w 0x2e945c987a5898e 0x122c332494f90e6 0x2e964368adf0526 0x2054092868d0205))) (q (q (w 0xbcc16c80c3018e 0x1bac5d2825510de 0x1eec37d879b0dbe 0x16cc33c87b90f8a) (w 0x20d433d8c3b110a 0x1b7e11a888110e6 0xf9c16b89790aa5 0x1bae2f683e1035a)) (q (w 0x21cc41a8b11020d 0x4224bcc7f30242 0x2c46346810701de 0x1b524acc9590aa9) (w 0x2b7c4bc80910236 0x20d429a8b1110da 0x21ec11a887710e6 0x205408a8c0e8a6b))))) (q (q (q (q (w 0x258e4b187f28dab 0x14d423e86d5010a 0x1b7c43d850d151e 0x21dc26e805d0676) (w 0x11f631e85710c82 0x41a29ac3a10bcd 0x25e604e86d58252 0x2c462fc85130cdd)) (q (w 0x1ea43d686fd065e 0x12d43dc87570f76 0x1b7c24786790af2 0x189c43e883310e2) (w 0x1bf633d88850b96 0xa8a5d2c09d020d 0x167c1558adf02c2 0x1e843cd87610cc2))) (q (q (w 0x19e43dc87bf0f76 0x16cc37e86450ae2 0x220422c867b110a 0x197a5dbc05d0c8e) (w 0x18943d885b10f3a 0x57c33982310f5e 0x1dfc2ff81d303c2 0xcbc3e787050e92)) (q (w 0xf9c1f683e907e6 0xe3c2b888850e36 0x20cc43888750a6a 0x21cc43f887d106a) (w 0xe3e28684dd0b96 0x15545f280e70ce5 0x14343a7873f0f66 0x42409080e281cf)))) (q (q (q (w 0x95c3f9868d017e 0xaac56f82c1177a 0x39c3d0879f0cc6 0x20d431b85e7070a) (w 0x18de32384dd10e6 0x1d3c073824b0aa5 0x1fca346c50d0497 0x2b7c16082a5013a)) (q (w 0x1e843cf86630556 0x31341c786370d1a 0x11dc5db887b151e 0x11f4323865308f6) (w 0x116419d80af0c4e 0xe3e43b888100ba 0x303a23ec0c30211 0x13645f887cf023a))) (q (q (w 0x21cc41a86df10f6 0xb6226cc4ad10ee 0x15c426c46378dc6 0xe3c23a863d0c82) (w 0x15c4514438f80ba 0xd0c612864509b3 0x20d433d84c70946 0x3092346c05d10e6)) (q (w 0x1b7e3208873106a 0x1b7c25684cf12c5 0x17419d887310fe 0x1b8e1c7868d10f6) (w 0x1c1656f82c11845 0x198c3cf87a10495 0x2b4c2538c330e0a 0x191c23a847b08ee)))))) (q (q (q (q (q (w 0x1a3443d850d0dc6 0x92e1c7805d10e6 0x262c43a8349187d 0x2c721c7c8810a46) (w 0xf6403185b907d2 0x1c7c24b84910b3a 0x1e843c687350ec2 0x19e41a487bf0f82)) (q (w 0x21c43a183850d1b 0x21e422c862710fa 0xb8c375886e8dc7 0x14a42f6850514f2) (w 0x21d44c5839f0a0e 0xe3c43d8a8f0dc6 0x18f43208571046a 0x21e4440805d015e))) (q (q (w 0x15ba375c8770496 0x1c6e1f383f50eba 0x1f3a38fc75107b1 0xf9c1fa856f0256) (w 0xd2433d88850e3e 0x21c4346471f9102 0x17422c862710fa 0x1a361258881070a)) (q (w 0x17a411a81ad0e61 0x2a3c34685710c8a 0x30c43a871f10f6 0x13ec27f898b070a) (w 0x17405786eb08ee 0x1a3643b824b10f2 0x15c443d86e310e9 0x18f4320838f1316)))) (q (q (q (w 0x1a34256847508e6 0x17444080af10ee 0x2b4a1c7c24b10f2 0x131c291868d9316) (w 0x3644b683128dc7 0x146c3dd88150dde 0x46c33c8bc30f72 0x133c27f87f30582)) (q (w 0x21fc56984ad08e6 0x1b7a375c33b10e6 0x21ec375898b08e6 0x92c43c838f0dc6) (w 0x1a3236fc87300ba 0xe3c36f847508ee 0x174439824b10f2 0x262c291887a8497))) (q (q (w 0xe3e43b8b9b0a7a 0x21fc41a8c21166d 0x253c1c7833b10e6 0x21e41cf8b068d1b) (w 0x21cc41a887b0a76 0x15c44a8859c8dbf 0x19142d983430c8e 0x221425187050c82)) (q (w 0x19ec2638b370d1a 0x92c4a7838f0dbe 0x17419d887310fe 0x30c276405d9102) (w 0x19e45e284ec8497 0x1b7e1a483d88d1b 0x2d92371c349127d 0x72c12b81530b92))))) (q (q (q (q (w 0x1bae32289c10016 0xb7e16f81e70395 0x21fc41a867b0dd5 0x17452a857b10e6) (w 0x16c432f46eb815e 0x1c7e4398c69151e 0x191443988351499 0x1cc619d88730742)) (q (w 0x1e7c3318c5715bd 0x20d454780e70f42 0x18f4323864510e6 0xd6c25140e78a76) (w 0xe7c43c80e70e6b 0x11d423d84770e62 0x15ec2f383850c7a 0x1bac43d805d015e))) (q (q (w 0x1742bd887f180e 0x39e1608a1e80bb 0x199c07b81311661 0x145406186fd102a) (w 0x1e1439e84eb09e2 0x1ee43de87bb0f62 0xb7c44285b30cf2 0x17a42f383850cf6)) (q (w 0x10a405788350c76 0x11c422c88791102 0x21fc439834108da 0xd2461d447b80ba) (w 0x104c4a346eb9102 0xd0c3c283e307ce 0x19e43dc8a290f76 0x1bac43a867b110a)))) (q (q (q (w 0x15c45cd888110ee 0xd04237847b0c7e 0x21dc02e887310fe 0xcac2bf447b9736) (w 0x1bae0cd80248aff 0x97a2bec1470af9 0x5040bf425f828a 0x1146194845082ff)) (q (w 0xd722c0c1470b01 0x51412e435d864a 0x1156194845484bb 0x73a0e5c1430395) (w 0x50c0e641cf8286 0xe8619383a0839b 0x115a229c32908a5 0x5040c144578652))) (q (q (w 0x16962c785a48307 0x96a1afc32506bd 0x164c4e9425b828a 0x19562c986548dfb) (w 0xe920e8c14303a1 0xc9c1d143a5864e 0x1cc619389428747 0x181a2e4c58f0b91)) (q (w 0x163c2e346078b22 0x1cf60a18ada8b8f 0xb7a39fc47716e9 0x4ec0df42df828a) (w 0x17062c385c0837f 0xe5a1a9c31d06a5 0xc7c1ca4397863e 0xe4e18f8392872b))))))))) (q (q (q (q (q (q (q (q (w 0x90a0e0c13b0381 0x4f41204243827a 0x5c609c81708483 0x10ea2ffc5890bfd) (w 0xc8421b443b8642 0x10e61908438886f 0x5d20dec13b0379 0x4e40b941758272)) (q (w 0xd4618e835082e7 0x15da1a7c31d069d 0x4fc2ba4577827e 0x15e609f85788aeb) (w 0x2f923a1c09b1511 0xc944ef47518a76 0x1d8609e89c88ebb 0x1c8a0a1c1430015))) (q (q (w 0x291c59b47238642 0x6e609d81b88f1b 0x29721c3c31f070d 0x14ec607479d8a7e) (w 0x1ebe19089e68f3f 0x123dcc53b13fd 0x1a2400246878d0e 0x1634180048d13)) (q (w 0x52a341c6a70295 0x1aac0a546a78d52 0x52e357814a8d53 0x9ca0cac6b70329) (w 0x1b4c13946ab8da2 0x1abe37f832e84e7 0xdba197c703065d 0x1d1c2a3436f8e1e)))) (q (q (q (w 0x19e63e286788a8f 0x652355c7b10d55 0x1e841b741958f42 0x1a863a986a086df) (w 0x1a8a34dc6fb0d35 0x1bec13946a38df6 0x1ade3d4875684e7 0x1aca368c7a90e11)) (q (w 0x1ea435c46b38f52 0x1b4e3d587288d73 0x1aba353c7ab0d4d 0x1e643b546af8f56) (w 0x163cc80048df7 0x1c02354c7990d51 0x1e0c35a46ff8f32 0x1c063c187148d6b))) (q (q (w 0x1c32197c783065d 0x1d2438b47038e92 0x1c363a487248e13 0x1a1a387c7490e59) (w 0x1d2463e46878e92 0x1af637686bc8e2b 0x1a22367c6ed0d9d 0x50400546898dda)) (q (w 0x5460a8800a8283 0x2a0a3c1470015 0x5140054137826e 0x53e0a7800a828b) (w 0x2a376c8430015 0x217c005471790b2 0x1ca6435800a8e4b 0x2a396c8670015))))) (q (q (q (q (w 0x218c00547479026 0x2e3e6800a8e93 0x57a003c00702bd 0xc8c2bb415f908a) (w 0x15d619185748aef 0x15da2bcc3230af1 0x16142ba45778b0a 0x15e62c285788aeb)) (q (w 0x15f23a9c8d110b5 0x16342c047578656 0x16960ce85a48b03 0x51a39fc5930e7d) (w 0x210409b41478656 0x1bb618d86ec826f 0x57a38bc8cf0e2d 0x2354392415f91a2))) (q (q (w 0x1ca647087288e4b 0x1d1a396c8dd0e59 0x23643a44747903a 0x2e3eb800a8e93) (w 0xd0421f844308f5 0x11ee43f887300ba 0x1dae25a84af0e29 0x1b743ac87838922)) (q (w 0x19ec5148a0b0af2 0x172c313887110fa 0x17423d83a70852 0x21dc63a88750692) (w 0x220443f88731736 0x21d23ccc47b0676 0x251a3d0c54314d6 0x21a3d4c3e70832)))) (q (q (q (w 0x205409780fb04f2 0xb7c2b785150186 0xeec1db84eb09e2 0x18ec2f385e9070a) (w 0x3ee3d0833b0852 0x13b440a80c5070d 0x21f4283852f09d6 0x19ac2db42799066)) (q (w 0x15bc08583130cd2 0x1994330846304f2 0xd1c1a684a90e0a 0x18fc2b88a290686) (w 0x20cc438887d01f6 0x25a42d983a70852 0x19e437c8be714be 0x2a343d48a0b12aa))) (q (q (w 0x221422687a1185a 0x13345f642799102 0xd0c1ee42df895a 0x15c41cd8a29069b) (w 0x3ec13c863f10ea 0x16cc505895505be 0x22146168a8d0f52 0x1e844408be714be)) (q (w 0x18e456f40fb889a 0x191c37e86610e0a 0x282c4aa82df01f6 0x220433d88850b66) (w 0x1743d080af0676 0x3ee43c879908f6 0x2e4c1ce8c3d0bcd 0x21dc63a85e7176a)))))) (q (q (q (q (q (w 0x21cc07d8449073a 0xcec02e80af10fe 0x111c0a140fb88f6 0x1e40a242798682) (w 0x16ac03b814085bf 0xa142e481cb05ce 0x18fc32a815502b2 0x9e419d867b05be)) (q (w 0x295402e887f10e6 0x3ee07d80af0af6 0x1b7a13cc1290fe5 0x17cc3084447871a) (w 0x3ec44185b308f7 0x111c43a4639910a 0x198236fc3e70822 0x1e6c30986710612))) (q (q (w 0x2f9c4b48a8d1462 0x31045cf4799985a 0x27c330886d0f4e 0x273c04587050152) (w 0x16cc2f987991736 0x18f444282350c8e 0x22042be867b0c8a 0x220c439887f0682)) (q (w 0x1b7c31c47a181f6 0x220c61689f5151a 0xd0421f887701f6 0xf9c440887310fe) (w 0x12dc62d893c8c73 0x15bc5468c5f0c26 0x16cc31c8c2d12d2 0x2e6c33d88850be6)))) (q (q (q (w 0x11b421f846b10ee 0x220c44088790f42 0x21cc43f834101f6 0xb6457986708c73) (w 0x17cc06f886f05e6 0x8d4323867b110a 0x2ebc322863d0186 0x21fc1a086390886)) (q (w 0x3ec44188730afa 0x1b7e17883128c73 0x25f23d0c2c1179d 0xb0418b47ab86d6) (w 0x1eee55e89668f63 0x1ef62dc85bb12f9 0x7323dfc07316e1 0xbac17387c183ce))) (q (q (w 0x1bba3e6c0770f8b 0x254c276481392d2 0x2f9c3d68a5f0ce6 0x266430a483592d2) (w 0x211616a85d89087 0x2b7c3828161054d 0xd9433285a10556 0x1a2c228870706d6)) (q (w 0x18fc10f822300f2 0x194432786110c26 0x1e143cd89850c8e 0x21f44b48c2d0f32) (w 0x21662d9883310e2 0x17cc42c8c6d1735 0x21fc33d8885180e 0x220c44088730afa))))) (q (q (q (q (w 0x18e41d3833b01f6 0x1ea45c9899890b3 0x88c0a5485b880e 0x1944309876b043e) (w 0x25a43cc878518be 0x217e419887110fa 0x1242431c39907c1 0x217c618856f095a)) (q (w 0x21d45c98349135e 0x16cc43b885b10c6 0x22142f984290892 0x2164292867b180e) (w 0x21fc31c833b074e 0x220c44088730afa 0x30c082463981f6 0x216e06880f690b3))) (q (q (w 0x1912433c46d1759 0x21d2237c63f08de 0x1ddc616486b8e6a 0x250e441888517ae) (w 0x150c21f8bcd10f1 0x254643988751726 0x258e221843f1735 0xe3433a8aab17ad)) (q (w 0x219c43c8a790ae2 0x17cc28385230a5a 0x191c2d8879892db 0x250c2b8863d18d2) (w 0x221444185f310e6 0x273e33d89429393 0x21b42d8829f0b55 0x8d40458c430f32)))) (q (q (q (w 0x15c4237863d0c8e 0x27242538705139e 0x17cc5e68879071a 0x19ec442887512da) (w 0x18e4439887f0682 0x250a14fc0fb1106 0xd744c849cf8ae2 0x10fc43c838d139e)) (q (w 0x19ec43a887f0886 0x274e07d88830c72 0x21e4263838d1391 0x25b44e98bcd053e) (w 0x18e407d888310ea 0x2214439887f0682 0x29e461b429f8cf6 0x274e283852d1393))) (q (q (w 0x104c4efc93d0c29 0x1e145f489e787ce 0x19ec44285f312d2 0x293617e868a93ff) (w 0x191c3cc86710b7e 0x15dc31e8bf90eb6 0x189c419887d0ae2 0x29764b487ad0dde)) (q (w 0x42c52e89ff1285 0x25a43c289e70ade 0x22142f989d30b2a 0x250a4e9c67b1106) (w 0x11d431e857117d2 0x274e33d89d30ace 0xf1433886590625 0x175c1c581ad10be))))))) (q (q (q (q (q (q (w 0x17cc2b8863b139e 0x25a43d686ef110a 0x42c4418c2d0eee 0x24f453c83148717) (w 0x1fcc099812f10bf 0x26441a18491096e 0x279c2b7810b0716 0x282c37787850dba)) (q (w 0x11ac43c887712d2 0x10a4221846d087e 0xd0431c829f13a6 0x220c2f9887310fe) (w 0xa7e33d888501f6 0x220c43a896d12a1 0x148c39a8b9a8717 0x26ec540495188e6))) (q (q (w 0x131c39a496d9736 0x258c1c5895112da 0x3ec33d8885053e 0x21cc43f83410c72) (w 0xf641a18990853f 0x26bc4a187210ae2 0x28c0a3438b90fe 0x16fc2de897c92a3)) (q (w 0x274e546861492c7 0x17541a185711321 0x1e1452d877107b2 0xf9c20c893d0c2a) (w 0x1dc42b885d493ff 0x19d421487ad180e 0x141c2978a790d2e 0x1e2a52ec33b10fe)))) (q (q (q (w 0x1f3c49e82c107ea 0x42c09781310fe6 0x1be449e83148f17 0x145433a87b70256) (w 0x42c3c5881514f2 0x17cc4ff8a5d0ade 0x21fc1c6867b110a 0x3ec441829f0c72)) (q (w 0x141c29789c88f17 0x29e428a8c369393 0x204c18b49ff902a 0x1fcc49e82c114bb) (w 0x27fc535c12f0262 0x17cc4e4856f0216 0x21d4203867b110a 0x3ec441829f0f16))) (q (q (w 0x27262b88c6a8f17 0x21a4ffc07908a1 0x3d407c806b0506 0x1e4c338406b8206) (w 0x145417f8c3681eb 0xe141c68c508507 0x264421489b28f27 0x2f5c544c571180e)) (q (w 0x26bc3b98c310f26 0x221443f887717ce 0x2b6e55c8b528f27 0x2b6e56d80cf1501) (w 0x1e4a579ca6310e9 0x159c141881515b6 0x12b414f833b0c72 0x220c44285f30f16))))) (q (q (q (q (w 0x255c332428381f6 0x10a4320478b862e 0x2b6e0b085ac8f27 0x3fa141c67b0505) (w 0x17cc61b4b078186 0xa9258ec883110a 0x263a598c2570146 0x17cc4214b37846a)) (q (w 0x105c442893d1087 0x3ec44183e70832 0xc41c94417853e 0xfbc2ea8b658bae) (w 0x1d6c38c87070aee 0x196410f86110d16 0xc5415f82bb0a3a 0x29e45e786750ce2))) (q (q (w 0x20cc438887d102a 0x2e2c3384b758be6 0x18541e28223043e 0x17542eb83cb035a) (w 0x21d42b8863b068a 0x12441a183dd1322 0x21f443f84fb0852 0x22142f9883310e2)) (q (w 0xe1454489429717 0x1dcc43b887f1716 0x25a43c28be71462 0x2a2644189af1862) (w 0x1fcc085812f16e9 0x2a2425684b70ade 0x1dcc51886ef0f0a 0x189c43b8be712d2)))) (q (q (q (w 0xe9c19d86390b2a 0xa7c14188790a4a 0x220c33d8885082e 0x364437441781f6) (w 0x2f3c189881505e6 0x2a24086874c9513 0xe144e7474d8582 0x105c22484fb180e)) (q (w 0xcec07d887f0cf6 0xa7c14188790a4a 0xa0e21484fe81f7 0xed427d44178186) (w 0x21d42038a629513 0x2dd643c8b9b0a86 0x101c27d84491725 0x2e4a5c5c525076a))) (q (q (w 0x11246374b9f90c6 0x3ec5ba8b8b173e 0xe1a07dc639053e 0x150c27684ef086a) (w 0x18e61a183d8853f 0x2fa3afca310ebd 0x305c3394b75813a 0x141c5cfca791717)) (q (w 0xd0444386490a5a 0x2eb607d887310fe 0x253c5cd8ab90f19 0xd04291846d175a) (w 0xc4a4a7c87310fe 0x28142764bb78df2 0xd0c0458498940b 0x30c2b889910206)))))) (q (q (q (q (q (w 0x21fc21884ed0c5e 0x2e6c2a1886a978b 0x11cc4a78bad10f2 0x21fc1a0852308da) (w 0xe3434b486b90e6 0x18143b246978be6 0x253e40983128ecb 0xbe40638a050ce5)) (q (w 0x27f454d8bc4940b 0x19ba5d6c7ad144a 0x28c4275862f0b9a 0x1edc37c8318978b) (w 0x18444cb83d897cb 0x2b5c11a8632932f 0x265a41acbe7106a 0x17c430381eb18c2))) (q (q (w 0x15fc2d983490a6a 0x21d444288731102 0x1d641a18782932f 0x18bc2b885751322) (w 0x2f9c4d78ad71862 0x2eb433947838b2a 0x2eb6324851505fe 0x25a43c187ad1621)) (q (w 0x21c443e887f132e 0x10c42e5888509ba 0xf9c07d88870c92 0x1ed45468946932f) (w 0xbfc5d686731102 0x2c4632488850a2a 0xbb43f9808501ed 0x3de18b83150582)))) (q (q (q (w 0xe142b885f10bcd 0x28c4275862f0cde 0x1bbc37889fd1536 0xbcc068886e975b) (w 0x2b7a07bc31501ee 0x21bc4e882ab16ea 0x45c3f9808517fa 0x15bc20987cf01ee)) (q (w 0x24f458888151026 0x15bc1f389970826 0x21ac439887f0682 0x21607d8887110a) (w 0x24f418c82c104f1 0x29e428a812b175a 0x2140858125102a 0x3ec44384310c92))) (q (q (w 0x27e43394085910a 0x3de324851505fe 0x10a427186390945 0x7ac1e2867084f3) (w 0x15c429a85f10c0e 0x21cc319862f046a 0x258c33043c589ba 0x1c1417d82fd0bf2)) (q (w 0x9e425386730cde 0x2b5c39083c50852 0x2f9c4d7879b0f5a 0x21c443e887512d2) (w 0x21fc1a084591066 0x221c324888510e6 0x21ac2b783e701f6 0x265e08880f68c73))))) (q (q (q (q (w 0x17bc4fcc1eb0c0d 0x15fc5bac5e71623 0x2eb6251873507b6 0xaac38282c11835) (w 0xbb442d886e97db 0x2fb4409831113a2 0x265c40a8bad08e2 0x18e420987cf127a)) (q (w 0x21cc43f83410ade 0x21443b888510d6 0x1fca042c0fb110e 0x1edc09986f90f42) (w 0xbfc07b8673127a 0x3de08586490a2a 0x42c07b8a6b1029 0x221407d8887010a))) (q (q (w 0x3de6348880810b 0x21d41c5c38d0715 0x1e142d989e71102 0x15bc1f389690f32) (w 0x3ec443864910d6 0x21444188850be6 0x14544fb867688e3 0x205453c893d0632)) (q (w 0x1fcc092812b0582 0x17cc238810b0252 0x221c04288830c92 0x41a042c88501f6) (w 0x18e624984718116 0x18e233bc2c11781 0x1924331879b144a 0x13443f984ad0582)))) (q (q (q (w 0x21426388770862 0x221c439887f0682 0x216042856b01f6 0x1e8631789c90cbd) (w 0x7842ff87150efd 0x1a9c3b485c08eff 0x21633d80848d4f 0x2f5a42dc39f0a01)) (q (w 0x19242b98967152a 0x27de409874c9393 0x129c535c06f1501 0xa8c0378140952b) (w 0x2f041558adf054a 0x18bc3188483046a 0xd2444089910ae2 0x13fc1c283d90686))) (q (q (w 0x192443f887309f6 0x26bc3908a0b0f2e 0x2fb604e82a4975b 0x2eb45f8c4451501) (w 0x21cc43f834110ea 0x15cc4404bad87ce 0x220c2c089431322 0x13ec4c5838507b6)) (q (w 0x2fc4443887f10e6 0x21cc43f8341175a 0x21ac2b780fb110e 0x13fa5d6c08510f2) (w 0x10f4535c4a714d6 0x2f3c62e8a7297f3 0x25a43778125102a 0xf82607c10b110a)))))))) (q (q (q (q (q (q (q (w 0x17cc60a4c1b89f2 0x303c5d64c159106 0x21fc1a08bf910ee 0x21443c886b10e6) (w 0x27dc27f4bad8cf6 0x2eb423584d10fe6 0x21fc1a0808510f2 0x129a042c86b10e6)) (q (w 0x27aa55ccb9b1572 0x11045404bad8252 0x1fca55ccb9b1572 0x2a343a689e71432) (w 0x19c43db87b50df2 0x34c4418a790be6 0x2fc45c984ff071e 0x19ec5fc88850c92))) (q (q (w 0x25b21c7c8871572 0x2141c784c708d6 0x21cc43f834101f6 0x1454502408590d6) (w 0x17ec2fc897c871f 0xb041798a1e90d7 0x279e17f80e692db 0x2dd2502c43110ed)) (q (w 0x1a4430b4a19873e 0xc525bac3171573 0x1e43df4ab99572 0x24f43d887f28f7f) (w 0xf623d8c10b025e 0x4c43d84bf194b6 0x2fe611a82e68f63 0x282c3cb89550f41)))) (q (q (q (w 0x28ea3d0c873091e 0xe345e34c0f822a 0x13ac1e58552978f 0x1b7452f89f10922) (w 0x30865058be7135e 0x319a1a9c01306a5 0x64c2e04c2387e2 0x30be4c0865f184b)) (q (w 0x402619c09f094d 0x10a46194c378186 0x13aa61ecbc71877 0xe142754c3f8852) (w 0x1742bd84290bce 0xf643858352989b 0x314625f854b0d5e 0x306262bc11b0625))) (q (q (w 0x63c3304c5d8c92 0x19ba62fc5bf0c2e 0x2c045474c618be6 0x31ae1f88c230aae) (w 0x2c0443b84310c71 0x99418946398ab2 0x52c32582bb0c66 0x1c544df821f0446)) (q (w 0x2a3c25f854d04f2 0x142c2848639095a 0x1c844b483f118d6 0x1be44d789f11862) (w 0x20cc50587970cf2 0x26fa13cc87d10e2 0x20543f9812d127a 0x155c2ac850f0986))))) (q (q (q (q (w 0x26bc4f882790216 0x115213cc3f112d2 0x18e625484a300e6 0x1dfa3bec77d0bfd) (w 0x155c337867307d2 0x21c443e8b010c92 0x12fc5478be71462 0x170c2d449bf8972)) (q (w 0x30f44df4c6b86b2 0x12b454784c30fe6 0x9e64d789f104f2 0x26fe3248bdf0ce5) (w 0x27c44aa8a3104f2 0x14344d78a0b17ce 0x25bc580855684f3 0x2c06547888507e2))) (q (q (w 0x10e25efc57b18d5 0x27c254443980ce 0x31be17e814a98d7 0x13aa63acbdf015d) (w 0xf6221cc7510872 0xf2c2ce435386a6 0x1cac3ac84390af2 0x195c1f4832f0e2a)) (q (w 0x28c44f8866f0aae 0x2f9c4d78b3f14be 0x17c463a88811416 0x220c443887110fa) (w 0x12e426187f3187a 0x31d625684bf0962 0x1974312820f062d 0x31de1e5859d0b62)))) (q (q (q (w 0x31342ab888107ce 0x1be459f8a5f13e2 0x282c5f389af1792 0x15e402e84290cf2) (w 0xd041d387150eb2 0x21fc439805d087e 0x220c443887110fa 0x12e426187f3187a)) (q (w 0x313663a84ad097e 0xcbc3958c770871 0x27c42ab83e707d2 0x26bc37c8b3f14be) (w 0x15c433c8a0b17ce 0xcd45ef85351102 0x30f44418c75189a 0xf24438887d10e6))) (q (q (w 0x12fc256888709ba 0x130c3f984b90962 0x9e45478b0118c6 0x301a580cc790873) (w 0x9c2774c3d8af6 0x168c00a83870cfe 0x1ab43ac8579092e 0x27c42a983e90e2a)) (q (w 0x26bc36e8b3f14be 0x10ac2198a0b17ce 0x2204626c3491842 0x2bc19b8363187a) (w 0x21c443e887f0b96 0x10a413c88871066 0x10e458088771842 0xd2c007849698eb)))))) (q (q (q (q (q (w 0xfb41f487af18ef 0x13bc2ec8553005a 0x1b7452f877313e2 0xe345058be7135e) (w 0x21f42f88c751106 0x2c0443b8c211066 0x15ec44047af8872 0xcd41b18535189a)) (q (w 0x21f443985cb00ba 0x13741e4883310e2 0x31366108429110e 0x1ab463b80270cfd) (w 0x13bc2a983ed07d2 0x26bc36e8a5f13e2 0x220c1c68a0b17ce 0x10cc21587af189a))) (q (q (w 0x21f458088771842 0x10e413c883310e2 0x10ce2bd85e684f3 0x12a213cc50d04f1) (w 0x318c2ac443986b2 0x2c0605084a88f5f 0x62c006828d02e1 0x16e41b785a10cca)) (q (w 0x21f435a832f07da 0x364aa8b3f10e2 0x16e4134871518dd 0x2f0432f86710326) (w 0x34395843b0c92 0x21c443e85f10a32 0x2f9c51889551066 0x124424b806308ba)))) (q (q (q (w 0x5c61a48a0b0dba 0x62e1d683ab07b1 0xf64015800f0d11 0xaec637831486df) (w 0xf9c2a78625041e 0x16e438a870706de 0x2f0432f81930b62 0x34395843b0c92)) (q (w 0x117403181710316 0x25543908491092e 0x282c4d786f90dba 0x21c443e83490cf2) (w 0x2a3c43b82791066 0x125c031843a801b 0x34c08041718922 0x10ec1b7872e8203))) (q (q (w 0x18e248849700c6 0x15ec44183d50ba9 0x282c4aa842917a6 0xd0c4438be70ee6) (w 0x2bc2e1895c86df 0xfb41a280628d6b 0x282c4aa8c2e80c7 0x22c085810097a7)) (q (w 0x199c1b784930203 0x20541e9855917a6 0x1c9c28d857702e2 0x1c5435687690eb2) (w 0x2204304887d0d5e 0x1c84031887913e2 0x20cc50586dd135e 0x2f4a031c51910e2))))) (q (q (q (q (w 0x125a1b7c6af0ed2 0xfb41a285590202 0x1464324881506de 0x21c443e80630a36) (w 0x2a3c43b827910f2 0x282c36e800d0c12 0x3628b89af13e2 0xcba031ca2f02e1)) (q (w 0x10a4395805d06c6 0x21c443e849102e2 0x110c02e4101910e 0xd1643f88730682) (w 0x1da432f8c250cc5 0x76c33843d38d5e 0x98c0a585fb0c2a 0x1c543ac85750c62))) (q (q (w 0x2f0462f865f0b7a 0x282c4aa87970c92 0x30b45468be71462 0x1844333865e8ed3) (w 0x4041a1895c9843 0x21f42e58769110e 0x282c36e883310e2 0xc3c5e04c259102)) (q (w 0x52c4ea81bc985f 0x250c2eb839103aa 0x17cc30a8c2f0aee 0x20cc43e8c251106) (w 0x2a345f38a310ee6 0x16cc3ac8885185a 0x16f437f87150d76 0x145c61085b10b7e)))) (q (q (q (w 0x2554438887d0a32 0x15646168a8d1416 0x22141f889af13e2 0x308606b8a808723) (w 0x21dc547800d0721 0xa94436400d84f2 0x22c31982350516 0x1a421b43918556)) (q (w 0x2a6c612c6310c5e 0xe742678a94989b 0x21fc43984fb09fe 0x18041ce85e6952b) (w 0x31d62258a8098df 0xfb43d74c7789f6 0x21c443e864906de 0x165430489af13e2))) (q (q (w 0x112461084fe8f5f 0x3428387af110e 0x145c28c827910f2 0xc523d7c51b102a) (w 0x52c17e867103be 0x20cc43e854f0576 0xf6401583968a9f 0x30942cb8573072f)) (q (w 0x1ab438987270a9e 0x16ec2dc86ff0e2a 0x21f45e086490cbe 0x1e5c33c86f910e2) (w 0x2f9c5188a0b12aa 0x145c28c89af0e42 0x112406984fe8a9f 0x308628d88150a0e))))))) (q (q (q (q (q (w 0xfb41f8854f06dd 0x145c28c887110fa 0x153c440436f8c92 0x3084443847f0f5e) (w 0x153e13c8879001a 0x1da42f98c2f0c29 0x15642a7888512ce 0x3084443864906de)) (q (w 0x21c443e85190a2e 0x11fc13c88791066 0x27c45058955001a 0xdbe6168a8d135e) (w 0x21f4628838518ed 0x141c25c847f10e2 0x220c63a8a948a9f 0x130c3f9854f0ae6))) (q (q (w 0x309428c88790a0e 0x282c4d787970e42 0x146432486ad0e4e 0x12fc23f887110fa) (w 0xd0c254454f8972 0xecc1d585d48f5f 0x9e42a7800c952b 0x1124535454f86de)) (q (w 0x29ac2a7888694d7 0x141c006836f095a 0x26fa006c27910f2 0x26bc4aa8a3113e2) (w 0x341b7ca0b17ce 0xe461c884928a9f 0x1a9a01dc03b0d11 0x784134819306c6)))) (q (q (q (w 0x19cc32f86630e3e 0x2204419887d0cde 0x10cc1ce834483c3 0xd164ae86b50b86) (w 0x7841a1864f0201 0x21dc43c857b068a 0x4064428881110e 0x1dbc2fb82690d15)) (q (w 0x19bc339865f0326 0x282c4aa898117a6 0xc420f0cbe71462 0x52c15f86650322) (w 0xf2c2ea86690bee 0x1d64393857702e2 0x194432787150d5a 0x21f4080888303c2))) (q (q (w 0x9e41e4883310e2 0x1be42a78c2310ee 0x282c4aa86dd0cf2 0xfb45f38a310ee6) (w 0x26bc4f8855307d2 0xc2c3394101801a 0x7865f38a311302 0xd240f0864f00c5)) (q (w 0x9e4438887d0202 0x1b745e1854f10ee 0x154c1f483ed1416 0x18e00689af13e2) (w 0x31e2080c3590945 0x1552006c063001a 0xd16339806393d2 0x21fc61e833700b9))))) (q (q (w 0x31d46158a808797 0x1ad65178c248a9f 0x9e4547854f10f1 0x1924630400d801a) (w 0x153e06f810284f3 0x2bc0f583350c0d 0x2be2bd84330bde 0x1c7e1a185b112b9)) (w 0x28be2d783750b55 0x535c2f1181d 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(3,1026919682631073939),(5,9799073808),(6,783679667785293870),(29,123615579938415747535085574),(46,8966176081197418266670),(49,14056855885013754511392),(53,66498742218954119836795020),(63,2028448950009426134912252296470546),(66,1013422079767593006),(87,73451099037217022530666542),(115,522465939313393689),(122,202867680837692),(123,4706078641630076839007635664322606),(125,1094498417932353582),(127,10738679831),(128,1040450275608510665),(155,1196067),(160,13020487826),(161,13020520594),(162,13020586130),(163,1859730),(165,14905419600110310195234),(166,13020504210),(167,13020536978),(168,13020602514),(175,107214464712872),(184,6937420966373282454330931436748870),(185,10847144907794660253702),(186,10847144912192706764806),(191,100067236446375),(192,126455515512999),(193,126456052383911),(197,12322848430735546228806),(202,127243279689435022388150280),(213,7416487435123968778406),(220,2170465435547780508135207559380998),(222,10994520702001000833034),(223,10994736874783114616842),(224,10994736881380184383498),(229,102266259734699),(230,128654538801323),(231,128655344107691),(232,128655344124075),(240,522469239996219425),(246,12685009069),(266,1657386792527454249),(286,16616688732438838669006218255830958086),(288,11289668611578937106450),(289,11289920813158069854226),(290,2312442300355490579888528234397714),(293,12765845008632473411666),(301,837769598330101906),(302,1089971177462849682),(303,1089973376486105234),(313,130870499888155476302905364),(316,1711431087903563868),(321,120960977158227),(335,470969905499487010437540806338517494087686),(336,828762947891413043),(356,12416630936),(357,1441182670238515217),(366,423370803921633306),(367,14161559731),(386,8486331036855292018862),(407,14794739153262386675778),(418,35062427860563494133268512),(422,114363102478407),(423,12027664488512367419398),(424,12027736546106405347334),(425,6775131975356348764950071230414920),(430,117661570236615),(431,126457663258823),(432,35063018219430845698736208),(439,517967289770541144),(451,2028466290842674116885172300431366),(453,326709956848709480765593259389326444847150),(455,4280068013498871275549),(456,503674731069235238963951616912489894584366),(457,12175256455500821782538),(458,12175328513094859710474),(459,6775141880085588885621298107613254),(464,119860593524939),(465,128656686547147),(466,128657491853515),(482,4237645245505468135715004418252464897626095662),(485,8966176092742961446958),(489,62476068838734469718318642029392363586),(495,1013423729169449105),(517,113813212446865),(523,120960976576539),(531,1080987070167130256),(537,1094504467595583690),(539,12470404365078758055954),(540,1040450275608436886),(541,12470512453668838203410),(547,826976288808761382545797021775),(552,981902380739747986),(553,1089988771796639890),(554,1089990970819895442),(555,1089990970954113170),(559,93698466418633716160380950),(567,133605831123122),(568,1310743),(573,1657386792460812368),(574,1228827),(580,4243179026750311424050),(582,3039591),(583,72544035462841770021945390),(594,118761685803158),(612,120408201453614),(615,8412692696941886718105),(620,72544035701564436109639726),(656,2028478672963555933725056765018140),(665,123160135155868),(666,71335294344911141176180930),(675,14462679751585358856270),(679,120409073909910),(698,194620672491619),(699,194621209362531),(700,194621209395299),(702,128658297348290),(703,16242229475),(704,133056612294850),(717,238048025772061),(722,15637995687),(730,208923651702844),(731,560804118221902332793359405582657866186786),(736,13282160193960348811304),(739,128108541313192),(740,131957033337000),(767,13429734148749316948012),(770,3514715),(771,131957301805228),(795,423371354281492506),(796,8929206035155875692742),(810,16443408564),(827,63228227551257),(828,3539038),(831,14351864145614343323654),(832,126458200187082),(833,14315123789751604543522),(834,963869287847886934),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,423388948615282714),(839,1896072624640409638),(840,3023169),(841,2810167),(842,3547451),(843,279806791112572900514021892156),(844,68917073748282960456048834),(845,3547417),(848,3514653),(849,3547421),(851,2271889873848535090615370251567138),(852,14647165183078376472610),(853,126034796609696959604080660),(854,14315123807345938333762),(855,14499591248083033849922),(856,16617053857906804222971012032785301525),(857,3186983),(858,503637179181652529255754080857739783372866),(859,3187043),(860,3186987),(862,3350827),(863,4169229903825853562918),(866,3481903),(867,3547439),(869,3186995),(871,3350835),(872,3187015),(873,3219795),(874,15100747926),(876,3449143),(878,3449175),(879,1441184320109936669),(880,15237798826082371592218),(881,100949475365906288218857546),(885,109962371203209),(886,1196099),(892,3547457),(893,3252585),(894,16443408569),(895,14647165200672710262850),(896,3285323),(897,3318087),(898,968369587530178606),(899,15052993570294320398402),(900,3318091),(902,3318097),(903,3318099),(904,3187019),(906,14942313105852063088706),(907,1196133),(909,4564086919727325827949584343228462),(911,1094503917570302023),(912,3514703),(913,247614909519086831170618662928),(914,15436234854),(915,3187027),(916,16241541234),(918,16107323504),(920,1026940026280878283),(922,1040450275608510671),(923,1612350795918622790),(925,2842945),(926,128655344148651),(927,16443482301),(929,118211795427475),(930,1044962122311065775),(931,10470178844),(932,15704670314),(934,11806902591160421040153),(936,1558298803491651610),(937,1876114),(939,15705358563),(942,8892366596800853450951),(943,3121511),(944,282280554095039643588122443794),(945,175925887213593),(946,2941275),(948,1282446674159699092369917893200828206747762722),(949,14942313108601580388418),(952,3383659),(953,3416427),(955,3481963),(958,14610325769466728251436),(959,2271899778577775247328590166507581),(961,21925100606404725744862893714478371964594766315586),(965,468422743516643360),(966,68917073721256414755258518),(967,132505044361418),(969,134156727500883),(970,203417369329714),(971,3449203),(972,522479686430556254),(974,29319698112943136233275424),(975,53332421574688),(976,326706633271659778384951375243563212881966),(978,569520428081687583222958457026),(980,111229477380744087111344231),(981,16617155289764583561958767352223170594),(983,118761685434439),(984,96722367387718359660240942),(988,29319845736440270149648410),(989,1715935237286715480),(990,2129908054257763068531062230843426),(991,1035943925054292115),(992,128655545450667),(993,2809950),(994,1053945129088696474),(998,8634026588833729331347),(1016,10201743384),(1033,2629726),(1050,56521562229574654902362194),(1052,12215009334),(1054,12483444794),(1057,508965588073840688),(1058,109411771653769707727052827),(1060,13825622094),(1062,87971266240659),(1064,14630928474),(1066,67707889376957092783194167),(1068,1310747),(1069,1058466873409659034),(1071,96720485738748699191132192),(1073,120410483581133),(1075,133605831188693),(1077,2292182186367447838471540521107490),(1181,1094495120471548102),(1182,95667176218673),(1183,12322934001327489499206),(1184,196819561537571),(1185,72544183036784464093593646),(1186,13893189833),(1187,13577587343757813801040),(1188,3383655),(1189,1035951067181686880),(1190,1035951069798907993),(1191,51681073496096),(1192,15235211415),(1193,102816283074587),(1194,3449209),(1195,3088705),(1196,29319919527920162870394909),(1197,1441214006923886609),(1198,1094503917638443206),(1199,3383599),(1200,3088737),(1201,2292172282847133573443739837628450),(1202,35062427860561294573109280),(1203,1693417239149863000),(1204,3383390),(1205,3837319114888812216342),(1206,522465939246284825),(1207,2891870),(1208,436900846807679008),(1209,3088743),(1210,4280153588489935061062),(1211,3383611),(1212,15100993689),(1213,102815075868819),(1214,2028448957264014187371642338213922),(1215,57180913598520),(1216,63777983365176),(1217,522465939045089312),(1218,3481959),(1219,1914086473058533414),(1220,522479686094930008),(1221,1058466873409683663),(1222,63778654502968),(1223,100617260548153),(1224,8855477612254001168582),(1225,1094495670428688586),(1226,8412692695292820635842),(1227,517963988148133905),(1228,3022942),(1229,508963389050585136),(1230,1094475876802961555),(1231,73450766883216111613165715),(1232,1094498968359100563),(1233,129205167055014),(1234,11142297321521979711530),(1235,1094477526137757846),(1236,1094478076094898346),(1237,1441214006924009504),(1238,8855419025868775497821),(1239,3506270),(1240,1080949679992578107),(1241,12618469214426132832338),(1242,1310867),(1243,133603280773267),(1244,123159933796447),(1245,120960977617043),(1246,13577312593941759467568),(1247,940948081870958579247051669592),(1248,133603683426483),(1249,8043712770668483002454),(1250,123708951281809),(1251,15100723345),(1252,4243260102541874757706),(1253,14429905050),(1254,170427993702438),(1255,72544183275517025786085422),(1256,175925820325936),(1257,1914091971287842864),(1258,208914457518133),(1259,34155991790795352554471462),(1260,508966138500857936),(1261,1697919189174255664),(1262,4169450606598625361968),(1263,13577587343757813842000),(1264,132502896615594),(1265,132506923163821),(1266,1445688469694529562),(1267,522465937434320921),(1268,3121505),(1269,14429716633),(1270,720660613042978870),(1271,14362493014),(1272,3514721),(1273,2892097),(1274,3481935),(1275,8080457615838405836825),(1276,131957301805227),(1277,86322065391674),(1278,3383643),(1279,981902380739748019),(1280,2842939),(1281,3416379),(1282,7895990153110876741678),(1283,15033581664),(1284,102265118744634),(1285,3440734),(1286,119861129502799),(1287,123159665295455),(1288,1008923975952883758),(1289,8412728724089973891266),(1290,981902378725531702),(1291,954875284611940498),(1292,8855495625552529318092),(1293,14765744323),(1294,3383607),(1295,522465939313590304),(1296,2213861520664204410902),(1297,1445686270402805782),(1298,3383639),(1299,3088727),(1300,72544035462831874417147950),(1301,117659958689849),(1302,1040432131183337622),(1303,127008761258150),(1304,3416445),(1305,123157516910649),(1306,133606032556210),(1307,16309330098),(1308,123159933239391),(1309,29319919527920163138961440),(1310,14698373270),(1311,1008923976758190138),(1312,986407080079573139),(1313,118209782136978),(1314,12550627418),(1315,14430003350),(1316,176478864769084),(1317,1062978718233223343),(1318,15089887045795744907298),(1319,14429905056),(1320,4908897750237737638740952361517078),(1321,226507113562168),(1322,1094504467595583658),(1323,120407261888659),(1324,127005875372207),(1325,3383631),(1326,51680804995104),(1327,3416411),(1328,1094503917571162290),(1329,127008023118031),(1330,118211460325577),(1331,1085494517078286505),(1332,126458200129735),(1333,29319919527920163071852573),(1334,127005875364010),(1335,8486484121853924925523),(1336,51681073430560),(1337,51680267993117),(1338,1035930179346415677),(1339,1089973374874959933),(1340,95667981099054),(1341,15503745190),(1342,1612350795918393382),(1343,34155954874789205991882799),(1344,11678138414),(1345,8634085096041432768608),(1346,16309330130),(1347,972895731307430035),(1348,990912328639324365),(1349,842274297670213779),(1350,3481969),(1351,963865984279191598),(1352,1008926173768187997),(1353,131957301846188),(1354,1630361895557636173),(1355,4169446102449242374200),(1356,11745411121),(1357,3383667),(1358,3039553),(1359,86321998798998),(1360,118208037339289),(1361,12416630957),(1362,209460992081952),(1363,522468138336845856),(1364,522468138068213789),(1365,3121515),(1366,3984978658963636174908),(1367,3039601),(1368,68916852360328079795093698),(1369,103366643761203),(1370,103366642786347),(1371,1418696011941609528),(1372,4169432579004097232928),(1373,102816753819802),(1374,3121529),(1375,522476937382953016),(1376,102816149790893),(1377,14698373280),(1378,226503422312480),(1379,2213875028714173235226),(1380,2213875032012842336282),(1381,123159933730911),(1382,2028448957264014187361744988487686),(1383,2028404384168011861222355525255174),(1384,206723823337528),(1385,69521204589670402503540930),(1386,102816283836477),(1387,3416435),(1388,123160000421984),(1389,127558852591655),(1390,2213875032012305465370),(1391,100067235536942),(1392,120960977617083),(1393,72846193301957053192437954),(1394,11585073224686030372890),(1395,963853888912826423),(1396,1062978719844098255),(1397,14429667475),(1398,1261591),(1399,12282183827),(1400,13208332681418425950255),(1401,8523364150334584373294),(1402,116009215410323),(1403,1058469072097337439),(1404,175925551824928),(1405,1693415589211209784),(1406,11745411115),(1407,129205167063215),(1408,972895730301067417),(1409,14161232019),(1410,13651108582383788974135),(1411,10737639447),(1412,990912328639144083),(1413,11745444009),(1414,11585073225236054728730),(1415,123159127933023),(1416,8855504637700056121546),(1417,7895931590370520342575),(1418,1950091627960090666),(1419,1008891538547925050),(1420,1035951074228093023),(1421,14698438810),(1422,72544183036782264936005678),(1423,2028463815567242959403672777801746),(1424,2028463814962558657141726528421898),(1425,1058466323049865370),(1426,120409006759994),(1427,131953073455153),(1428,131951059410991),(1429,1396207697464320022),(1430,1711429987989159996),(1431,102816283836459),(1432,133603012305043),(1433,123708951281825),(1434,127007553347785),(1435,100615380738099),(1436,1013428127551529110),(1437,1094495120404332698),(1438,1657386792460615728),(1439,3449191),(1440,127008023109834),(1441,1013430326440575130),(1442,8412728729038447247554),(1443,1058469622188753101),(1444,8412710712439907877058),(1445,15101304986),(1446,118211661586586),(1447,14698070163),(1448,8412728726839155589314),(1449,123709622010006),(1450,101716906582168),(1451,8412710709141372993730),(1452,941305654743367768),(1453,1693417237404647449),(1454,7969961829225159319755),(1455,1914089222441615402),(1456,119310971953353),(1457,123709756686490),(1458,7343049349592778218679346689310795),(1459,1695939),(1460,1085491219147604166),(1461,119861129920607),(1462,126456253759655),(1463,8486326530506415726742),(1464,1035928531555958934),(1465,125908712800351),(1466,4169432579003828797472),(1467,119860593049695),(1468,8892357587952331268290),(1469,981897980679020598),(1470,981897978665754648),(1471,1094477526070509718),(1472,119861130412127),(1473,125908444364895),(1474,14698152083),(1475,117661569794143),(1476,1094477526070542490),(1477,63777983397948),(1478,117661570195551),(1479,1053959974374162527),(1480,963883579619401744),(1481,963883581632667694),(1482,1080981572138434655),(1483,981902378993967162),(1484,1035947775424774239),(1485,981902378188660782),(1486,981902376712265752),(1487,6420169562970777157678),(1488,1080983771698561119),(1489,15100756113),(1490,12282232985),(1491,106389641527148872540094481),(1492,3023201),(1493,1094495120471548054),(1494,15101255833),(1495,1094498968963555482),(1496,123707608735891),(1497,1058466322915647686),(1498,40380067300316465775547497824484122670),(1499,238048294404128),(1500,131952805019697),(1501,120410617782426),(1502,1094498968359362743),(1503,828762948898046099),(1504,63228227551288),(1505,436900847076180000),(1506,69293514628531661270652851772896010322),(1507,3948026620722459328591),(1508,53332421525578),(1509,127007620407462),(1510,70730278001252019864174786),(1511,175925618802717),(1512,120409141239986),(1514,8670992152169519997106),(1515,1630365194696540234),(1516,109412682498185),(1517,109413823348873),(1518,8412728726838417309849),(1519,8966203116541158547657),(1520,10537296017),(1521,1040449725517127830),(1522,1715904447135481888),(1523,3407966),(1524,13960339531),(1525,206715166064665),(1526,101167352135833),(1527,10268885137),(1528,15237433987234829779014),(1529,120410416455825),(1530,202317723697193),(1531,1099011914909311159),(1532,103366643630131),(1533,118211594469465),(1534,12550668445),(1535,12550643745),(1536,14698152093),(1537,14698127505),(1538,14429659281),(1539,1094500068944937170),(1540,84672664223889),(1541,1085494518957400233),(1542,106389051217824415813804064),(1544,95667712630830),(1545,436900846807285789),(1546,70728580436873143134945326),(1547,3121246),(1548,63778922938460),(1549,986404330831208603),(1550,226507180834876),(1551,118761685926071),(1553,4169401061505434845263),(1554,916177787583101432530488442964),(1555,968369587530088472),(1556,10335993889),(1558,3473502),(1560,3514711),(1561,118761685926041),(1562,1261601),(1563,10738647067),(1564,950360688727310483),(1565,118761685459027),(1566,8966176092744169717970),(1567,12766097210211606159434),(1568,3547447),(1569,423369154989801494),(1570,1657439569421631592),(1571,1228833),(1572,436900847076179993),(1573,423371354281426970),(1574,1022640630961644136171813126228),(1575,15101272214),(1577,279807093712985205293582057552),(1578,13097638698481107927106),(1579,1441205211099496473),(1580,1950088878576943126),(1581,8301818548024877891608),(1582,63229167124572),(1583,13873608931871713525801),(1585,968369583906209825),(1586,783705506509602849),(1587,436900847076180048),(1588,70126220951341723301773506),(1589,118761685827737),(1590,1094492921112412206),(1591,1085496717980950733),(1592,1103484725191131290),(1593,129206576603341),(1594,986406530055520302),(1597,67707778953249512037597367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec21983b70a69 0xba413b825c97a7 0x1bbc18b4c0f85d6 0x30ae04d8a809843) (w 0x30be280807708a5 0xcec292839d168e 0x318603a82a498a3 0x2b7c5408c7780de)) (q (w 0x13fc32489810556 0x17e417b867095bf 0x1d643ad876b0d16 0x18bc31985750476) (w 0xf6462f83490906 0x12b425b87f30e36 0x1924419887110fa 0x1c845468adf05ef))) (q (q (w 0x30b43cb89551462 0x22145058be7135e 0x21dc27d83850cf6 0x2b7e006887b0b96) (w 0x149c40a82f91715 0x3443d86490a0e 0x3433d887a98f3 0xbdc1c8898098fb)) (q (w 0x25545188721151a 0x26bc61686dd0f2e 0x31f44428a0b17ce 0x114c03b8501070a) (w 0xcdc63c8adf0852 0x3443d8c51010a 0x172c443864910ee 0x22043d4856e85ef)))) (q (q (q (w 0x2a343d08783095a 0x31f44428125185a 0x21f443f8085074e 0x3443d83c910e2) (w 0x21e421885cb0c92 0x28c41e2439190ee 0x19ec5058be70f2e 0x19241e48391066a)) (q (w 0x21ec43b88790862 0xe3c1c8c815001a 0x21dc43c84310c92 0x13b41698672874f) (w 0x1e5c52f8a310c66 0x141c169ca0b17ce 0xbdc43c8431074e 0xbde443864910ee))) (q (q (w 0x17cc1d3c2f30ce1 0x221c3248c7d110a 0xbdc4418be71462 0x1c7c24842f790de) (w 0x12bc22e848f0cbe 0x19c433985f90a42 0x3ec1b1887110fa 0x220238fc88510f6)) (q (w 0x1e0e1a485b10b52 0x62c3088343176a 0x21f4333852107d6 0x3ec1b1833710e2) (w 0x27423d0c4dd10f6 0x198256fc223057e 0xaec1888c798c1a 0x17e428e87070d16))))) (q (q (q (q (w 0x19c4339871f0bf6 0xd8c419887110fa 0x1c7e442887b01f6 0x87c4e886590c25) (w 0x1e8428f87070d16 0x1944327886b0cea 0x2a341798adf0e3e 0x1b744aa8a310e42)) (q (w 0x2f9c4d78c2d0df2 0x31f444286791416 0x21dc419887110fa 0x21ec26e80fb06c6) (w 0xd0c3c1471f801a 0x2a540c586110ae2 0x3a418a478387d6 0x1a2c0d9821f05b6))) (q (q (w 0x119c3c185210e0e 0xbcc56f8b1d0ce2 0x31f444285f313aa 0x1dcc5188721151a) (w 0x26bc61686f90d2a 0x1c7c441867917ce 0x21dc419887110fa 0x21ec26e80fb06c6)) (q (w 0x3a643782f7001a 0x1c7e44083491451 0x301a3c1c2f314e1 0xe1461f47a18852) (w 0xf2e05783cb187f 0x184c0e981870d15 0x14d42f8860713aa 0x15c42bc85a10eb6)))) (q (q (q (w 0x220438f83490b66 0x21f443985cb0796 0x21bc43b83c91066 0xbdc07d83350c4e) (w 0x3a443c800d10f6 0x28c452f8a0b167e 0x22146168a8d17ce 0x21142774c7f98fa)) (q (w 0x220c58e838d0be6 0x3a443c886f18fe 0x22145f3877314be 0xe84057484598fa) (w 0xf242e585790e3e 0x31f419a862710ee 0x21f428887150eb2 0x21e4422851310e2))) (q (q (w 0xbdc07d836301d2 0x52a63fc00d10f6 0x17cc4ea85d90366 0x2b7c63f8883071a) (w 0x19e437c886f1066 0x22145f38a310ee6 0x21f4288871518fa 0x21e4422851310e2)) (q (w 0xbdc07d836301d2 0x1e82074c00d10f6 0xd2424842f78ae2 0x211632d86728f43) (w 0x3da3e6c0790f99 0x17cc3cc85b10b66 0x192443988830b02 0x14541c840f7910e)))))) (q (q (q (q (q (w 0x21e421888350a0e 0xf2404280f718a2 0x31f444280e910ee 0x3443d88870c92) (w 0xe466088bc081ef 0xf62608c4ad09a6 0x13ec3b483850906 0x15c43178429085a)) (q (w 0x18542d485f30bf2 0xdc44a3893d1102 0x21f41f3841f06f6 0x3443d883310e2) (w 0x1c84505879710ee 0x19246168a8d135e 0x205449e8a728907 0x1da6085812f0266))) (q (q (w 0x15ba33bc4b70ced 0x1fcc3b48c110906 0x3443d88770cee 0x149c53c86728907) (w 0x2f9c51884830a0e 0x221c3248c7d110a 0x120e07b800d10f6 0x15bc2f9841f13bd)) (q (w 0xf1428388830e36 0x120c43c8431106a 0x304433b87f30ed2 0x221c32480f7066a) (w 0x21dc006887b0792 0x28c4505879701d2 0x22146168a8d17ce 0x29e43b140f798fa)))) (q (q (q (w 0x44442f43c5902a 0x316a241c7cf102a 0x15da1e2c483078a 0xe3434189430d6e) (w 0xf2c33a888305fa 0x1944327888110d6 0x19944c085b30b7e 0x12b426987f30582)) (q (w 0x2554419887110fa 0x2f9c5188a5f1416 0x3ec1b18627110a 0x220a241c00d10f6) (w 0x273c2d446778be6 0x16cc1c2888112ba 0xb043a686650a02 0x134c1b9837f0fe6))) (q (q (w 0x1c6e07d8885095a 0x220430a895d0ced 0xdec1b88947127a 0x19de07d83e7083e) (w 0x1c54188821f0295 0x144433585bf0ca2 0x120c33289810a26 0x1c6c3f988790582)) (q (w 0x21f42b784ad09a6 0x19e437c883310e2 0xd8c4428a0b12aa 0x120e006887b01f6) (w 0xafc38dc2230621 0x19cc328864f10d6 0xbdc5eb474d8cea 0x2f9c3b9838d178e))))) (q (q (q (q (w 0x14d40e3860685ef 0x1c7c1d085710bde 0x21e417b88830796 0x141c3a68a790a4e) (w 0x21c443e887f10e6 0x1be443b83c91066 0x2f9c5188a5f0cf2 0xcd40748c7d110a)) (q (w 0x3dc07d8363066e 0xf12074c00d10f6 0x3a424183c58f62 0x3443d80f70cee) (w 0x30b454686790df2 0x20d2074cc7d110a 0x30f207bc6490862 0x2be43f80af09e6))) (q (q (w 0x120e1bf837b0add 0x1c7e1f585f90c21 0x13342f383bf0add 0x27dc31787f30ae2) (w 0xe745a385010852 0x1d8e50587970c92 0x10a42d485710c5d 0xdc44a384a31102)) (q (w 0x120c2b783e7083e 0xf143b1808516a2 0x30b437c8797151a 0x19ec44286791416) (w 0x21ec074887f10e6 0x1d8e4438649001a 0xe4625684cd0721 0x1c0c280838506a5)))) (q (q (q (w 0xf9c437814b01b2 0xbec2d985bf0b7a 0x15bc1798a7905fa 0x17cc1e286710f32) (w 0x1c841c8867b110a 0x2f9c4d786f91462 0x21f43b188830cf2 0x21ec074847f1066)) (q (w 0xd4e4438649001a 0xd4c2838527173d 0x221c324800d10f6 0x13a4271829e86a7) (w 0x16f4317803f085e 0xd0c30b857107b2 0x18e43e7893d0bce 0xcec20c83bf076a))) (q (q (w 0x21e4443883310fa 0xdc431c429f87ce 0xe2c441442f866e 0x2143d4829f1102) (w 0xf142b783e7085e 0x1e5c52f8721151a 0x26bc61683910df2 0x221433c8a0b17ce)) (q (w 0x3443d80e918fa 0xd4c43c88870c92 0xcdc1ac8638853f 0xe2c2bf85348717) (w 0x29e42f8852f010a 0x9e4339866f1106 0x22145f383911462 0xd4c14f850718fa))))))) (q (q (q (q (q (q (w 0xf2443988870c92 0xa7e006887b01d2 0xf121a9c9990ced 0xd4c271c56f1026) (w 0x3ec265867b110a 0x3443d80e9053e 0xd0c1ac84d886a7 0x21fc224893b180e)) (q (w 0x3ec265867b066e 0x14d663684a689b3 0x199433086690b6d 0x16cc38f85350e0a) (w 0x220c3a683cb1102 0x255452f8a31151a 0x30b44b482f70df2 0x21fc33c8a0b17ce))) (q (q (w 0xd8c419887110fa 0x136443c83370a0e 0x3ec265867b110a 0x21ec074829f06a6) (w 0xe8c280400d801a 0xa7e12a82a281d3 0xb5a17bc5190e0d 0x14a41a04353835a)) (q (w 0xf0c4fc43cb8a56 0x6fa26cc5e70bde 0x13fa295c6a90d76 0x155a29ac0d318ea) (w 0x199c2ea45b792de 0x1aee09181048cef 0x10a41c286770c5d 0x205406984ff0a02)))) (q (q (q (w 0x5fc2d546778a36 0xa9c13a825e8e07 0x11ac39847638552 0x1da630085e68e63) (w 0xc4a3d4cc2f09f5 0x35c27f483585e6 0x24f6179831490bf 0x6f24a1c03700a9)) (q (w 0x18ba0dec6830d72 0xaa24a3ca0b0f2e 0xcec042499984a6 0x42c58349cf866e) (w 0x1f0c21887a093bf 0x27de22786448f43 0x27e61f885f318a5 0x15da5cfcba90aad))) (q (q (w 0xef41a04ba998aa 0x30be12a82e69823 0x15e223dc3f108f5 0x27fc31f4c5198aa) (w 0x1adc34149ff8c7a 0xe141a64c538af2 0x27f424884eb069b 0xcec3d44c5b944a)) (q (w 0xf8263aca1909b2 0x2c1c2764c7d873e 0x42c61886050926 0x31fe1ad85a8960f) (w 0x2f0a640c46b1315 0x1ea2583c9af160e 0x10c458347a98732 0x2a1e0528a86960f))))) (q (q (q (q (w 0x25f2641c1eb0395 0x2f845404c85830e 0x47440a87cf17c3 0xf9c2db4c87822a) (w 0x31d61cf8c749913 0xd42579c00d15e5 0x5e2498491002e 0xd4619b83550c71)) (q (w 0x12a231cc4731901 0x309e25684c3184e 0xd6c57983e718ce 0x319e006887515e7) (w 0x6242d04c8190f6 0x309c134834310d6 0x198433784bf0972 0x21f4324848f0ce6))) (q (q (w 0x22042d9883310e2 0x25a43d6879b110a 0x32044438a0b167e 0xe6c3b4418990f6) (w 0xd043a18a808ed3 0x130c1a887f30ed2 0x319c2bf8bc3095a 0x21fc439818918c6)) (q (w 0x62643d800d10ea 0x16cc3088c63173d 0xf9c2f88881110a 0x15fc2f38c7d0c36) (w 0x21ec0c4839f1902 0x14020c4c00d10ea 0x2e7e1cf898b1836 0x21e24f4c9e90ce5)))) (q (q (q (w 0x21d44438b0718fa 0x2c1e5ac8877001a 0x1d2c3cd87ad137d 0x6245478b06937f) (w 0x1924339418990f6 0x187c1bd8990960f 0x21fc1ad8c7f14c6 0x2d666438bc28c3f)) (q (w 0x2d624b0c9610aa9 0x3443a861f151e 0x624439858110f6 0x2d66357870a8c3f) (w 0x18bc2148c2b094d 0x12b426187f30c92 0xdbe505879706de 0x25a41b78a8f137d))) (q (q (w 0x220c30f88810ae6 0x626443887b0312 0xdbe10f82230d15 0x187e2dd81670b3d) (w 0x316a315c62b0525 0x98c3b049bf8862 0x309e1aa805c9837 0x4545f0cbe11029)) (q (w 0x154c20187cf0aaa 0x25be43d896f110a 0x13ba615c09d17dd 0x2f5a62dc9af0c0a) (w 0x29c2534b6596ca 0x309c2514c67889a 0x21d443b8c6d184f 0x25bc2568189001a)))))) (q (q (q (q (q (w 0x21d45798a8e9903 0x12c46404af3801a 0xd3a640c87b12de 0x1c2c0c385a10026) (w 0x194438a86af0296 0x184c33783f703b6 0x1e143d68b3f0c22 0x17cc4b48a0b163a)) (q (w 0x21c443e8c811106 0x12e425884bf1066 0x2bcc44085b3001a 0x4e442887b12de) (w 0xd04205c39b0815 0x1c2e24d83dc8d5f 0xf844b7c40915c5 0x21cc3c7834095c7))) (q (q (w 0x1e3e613843f10fe 0x172579c44d094d 0x21fc4398341087e 0x309e1b9899480bb) (w 0x135619a833b09a9 0x21ea640c5f10c49 0x21ea645c4ad1786 0x25ba643cc8b190e)) (q (w 0x21cc39a8a63087e 0xe6c02e4c8b90fe 0x103c532405d8f1e 0x8d422f405d80ba) (w 0x191404580a10e0a 0x130c3f98c6d094e 0x1b64439857d0aaa 0x1744b4874b1416)))) (q (q (q (w 0x318c00688751916 0x117e323864080bb 0x2f0a382c25905d5 0x2a0202ec05d151e) (w 0x321c02e810b136a 0x4e009818910f6 0x21ba02ec3b716ad 0x18fa07bc0f705a6)) (q (w 0x12c42ac4189846a 0x2054283853485a7 0x4c28688790a36 0xdb41e9453590f6) (w 0x1d2c3cd85590cbe 0x1e3e22284fe87a7 0x2e9a547c23f1441 0x22144b4874b0962))) (q (q (w 0x2e9e090810496af 0x30c409180ff0925 0x34c5ab89af0f9e 0x2bb424940ff90f2) (w 0x19241e98a2516af 0x1824438887d0b2a 0x10a429a887701fe 0x21e428380d309fe)) (q (w 0x146428d8815110e 0x21ec009850d0a2e 0x1dcc56b867681ff 0xe7c441857317ce) (w 0x146c40a80d30a02 0x4c28688790a0e 0xf4e006887510f6 0xf4c44084b101fd))))) (q (q (q (q (w 0x21ec443853510ee 0x2a04227885e81ff 0x146c43c881501fe 0x4c283887b0a1a) (w 0x12a4039873481ff 0x1bc5f143d386b6 0xdfc4c8453580ee 0xefc1a046778b52)) (q (w 0x19943078316877f 0x27c44aa86ef0ab2 0x217e4d78a0b12d2 0x13c2631c4310925) (w 0xf8c1c2835b140a 0x124443b4a0587c2 0x28141a1835b09ca 0x13963028c3107c6))) (q (q (w 0x2f82502c4cf18d5 0x21ec00988790a1e 0x4e43d80ff18ca 0x20525f0c4310921) (w 0x3fc00981151806 0x3fc43d8c6510f6 0x1eb413c88828027 0x21dc04289bf0736)) (q (w 0x27141f0835b06e6 0x21cc43f89cf1426 0x123c256867b110a 0x15bc256867b0c92) (w 0x21cc43f89cf1426 0x4c00688750262 0x3ec1b989c481ff 0x284c2b780ff110e)))) (q (q (q (w 0x4c4439887f139e 0x21e4009800d10ea 0x123c27289ae81ff 0xdcc07d88870c92) (w 0x21d44e78a13138a 0x19ec439887f001a 0x287a272c4ad0026 0x139407f49bf8c92)) (q (w 0x273c509856f10f2 0x21d4098887310fe 0x21207fc013001a 0x3fc4e28bf306e6) (w 0x21fc4e78a130ade 0x3443a813110e6 0x10ac43540ff8026 0x184c27581850576))) (q (q (w 0x1e143028233062e 0x26bc10781ef0dde 0x16402985b312d2 0xddc1c2888110ee) (w 0x27141f0835706aa 0x284c419887110fa 0x21fc0068875139e 0x4c33d888510e6)) (q (w 0x2704173423386c6 0xbb4179886f01aa 0x4c4119442b90e6 0x21e429780850a0e) (w 0x8ce00980ff0a4e 0x17e43348723091d 0x185c309874d09d6 0x1bbc3c287ad0c0a)))))))) (q (q (q (q (q (q (q (w 0x16cc4b489af041e 0xddc1c2888100b2 0x21f44e283e106ae 0x273c509883310e2) (w 0x21cc43f800d10ea 0x4c33d8885008e 0x21443c823306c6 0x3fc283852f0a4e)) (q (w 0x40a07fc0130262 0xe4400942338146 0xf741cd85808723 0x2f82272c3351322) (w 0x189c27283430f86 0x45c160898289cb 0x21dc2728bdd0fe6 0x284c256848f0722))) (q (q (w 0x21fc0068875139e 0x4c324867b10e6 0x273c50983e2891f 0x21fc00688750026) (w 0x192407b44e590e6 0x2141a888770862 0x123c2b785070a5e 0x21d44e78a130c4e)) (q (w 0x1f3c439887f001a 0x21e4009867b164e 0x273c5098b6081ef 0x21cc43f800d10ea) (w 0x123e009835181f6 0x1eb4228842b0e99 0x15c44b48c070dde 0x13941a183571452)))) (q (q (q (w 0x123c2b7850714ca 0x3dc44380fb06c6 0x284c419887110fa 0x21fc0068875139e) (w 0x3fc33d888510e6 0x204c3d840f78026 0x19ec44280f70857 0x26cc43b40f78026)) (q (w 0xe442d484ad08ba 0x22042b783ad0a42 0x16f43d8861504f2 0x1eb461885b10b66) (w 0x26bc3cc86ef0f0a 0x189c324858112d2 0x284c2a4887110fa 0x21fc0068875139e))) (q (q (w 0x220c2f980e510e6 0xe46009867b110a 0x25a408b82c11841 0x123e00984d30fe6) (w 0x3ec247842b0add 0x149c5cf8391110e 0x221459380f709ba 0x284c07f87cf0cf6)) (q (w 0x3443a8013139e 0xb6a07bc87310fe 0x14545c540ff9402 0x3dc53c881510f2) (w 0x305444243918c92 0x2141ab857e8857 0xe7c29283dd09b2 0x19241c8842b173e))))) (q (q (q (q (w 0x284c313867b14f2 0x3443a8013139e 0x21607b887310fe 0x28642b88bb51451) (w 0xd4444340af815e 0x138a1a8c013010a 0x21d44e78a130a6e 0xcd4439887f001a)) (q (w 0x2214042888701f6 0xd4407b80130cf6 0x10ae1aa893a8723 0x273c50980af173d) (w 0x19ec19a887310fe 0xd441c8842b10ee 0x214443801301f6 0x15ba042c00d10ea))) (q (q (w 0x19e428386f9078a 0x284c1a88085163a 0x21fc0068875139e 0x29e433d888510e6) (w 0xa8a006c0f70026 0x1b3c3834013846a 0x1c2c27d40858482 0x1944327886a815f)) (q (w 0xd4606384ec81ef 0x1fa1c8c0730281 0x2d4232826b00be 0x3ac276818f03ba) (w 0x27f4189831501da 0x1d543a586f90d46 0x99c553405f85e2 0x1b34218824304c6)))) (q (q (q (w 0x116c619832f1122 0x13b403483a90852 0x25dc4fe82d909de 0xdac25688971116) (w 0xec423286b080ff 0x3b4075818f03ba 0x1a7c1898315016b 0x222c063807f0dde)) (q (w 0x1fe1b58897106e 0x12a20eec0cf1071 0x146c4ac4243899a 0x9ae32088a084cf) (w 0x146c51d43c58c8e 0xf14553442b85fe 0x11960e482ea878b 0x2742247c57b0bdd))) (q (q (w 0x1bc41c44e39026 0x148617c867489cb 0xb6c351c1ad0411 0xc4a366c86d0d63) (w 0x1fd408586f90582 0x205c44482f1024e 0x1f4427281070246 0x1c2e27c83e48d9f)) (q (w 0x1552391c0dd1071 0x36c36787550986 0x224c29d85151072 0x271c44a810b0e46) (w 0x48c40b81270fea 0x13963e884e5020e 0x1b3e29d87231125 0x83c10b86950d99)))))) (q (q (q (q (q (w 0xbc42aa8a6b0eaa 0x1fc02f85568d9b 0x222428a82f10d9a 0x36c40b81351126) (w 0x225c41b80cf01ba 0x152427280470186 0x20e2023c8390d9e 0x21aa023c047136a)) (q (w 0x226a03fc5bd0b7e 0xb041e246cd95f6 0x1dc09487f5132e 0xbfc41c89b500ea) (w 0x8940ee88170a2a 0x2254272867b113e 0x11e3918893008e 0x11c0ee8111102d))) (q (q (w 0x1924135404789ca 0x29441c41dd8c8e 0xf1629e889104d7 0x1cc03881dd0cc5) (w 0x42444880ab096e 0xb0418c86f312aa 0x227c11281290fea 0x42c09587d10cf6)) (q (w 0x414092881705fe 0x11c084826b008e 0x14344dd889283bb 0x1cc0ee88950a0e) (w 0x2242135c0470212 0x25c05287f50966 0x11c1e281088633 0x2f0a1e2c1dd112a)))) (q (q (q (w 0x42c084831904d6 0x22541e28047020a 0x1a4459e404783ba 0x11e023883883bb) (w 0xc4a135c0650ec1 0x19ca18cc2bb05f6 0x9b617d831304da 0xf1610882130d05)) (q (w 0xbcc272c9e51279 0x14bc29683408d9f 0x844109814a8e47 0x1f0e06f85048f63) (w 0x1f3e174827705d5 0x1fce44c80071071 0x1902419c6490c5d 0x143c3dc486d80ea))) (q (q (w 0x11d4235863c90df 0x21d6116820890e7 0x21ca43ec1c905d1 0x25c08448818af6) (w 0x832442c0dd1107 0x1d8244dcb0b0306 0x1cf4106476180d2 0x19244f4473d8416)) (q (w 0x140403b84fa92b3 0x265e116820a9307 0x4124d9c1790b55 0x273e06889c5824a) (w 0x20e24f4c3b50749 0xee41d04a0181b6 0xb9a514c5ef0bd2 0x6845ec4a6b84b2))))) (q (q (q (q (w 0x1e2a53cc05300ae 0x2c7610c878b8b66 0x16cc33289730b41 0x6740c149738582) (w 0x10cc2bd8b1096c3 0x2e7e32b866e9623 0xb925dac041111d 0x2cf25eec2e900ea)) (q (w 0x5841064bf3841e 0x58410782069807 0x30560aa8654840f 0x18c2632cb3f0b3d) (w 0x2abc3084c6b847e 0x31b624d8994955f 0x18ba643c40f07b9 0x1aa4389448d891a))) (q (q (w 0x128c1c884a89917 0x16c40b0896a991b 0x13fa4b5c5a90b5e 0x25245294c8f88e6) (w 0xaa415581610b46 0xbe44124a53854a 0x324628385290ce6 0xd02649c77717ad)) (q (w 0x2945a74c8f991e 0x6b417884e4992b 0x42c105820d041e 0x2c3e64a8b0e89cb) (w 0x288264bcacb141e 0x9dc1834a218566 0x32661788a2084ef 0x281a64dc2f3154d)))) (q (q (q (w 0x32765658a0f192a 0x246a64fc097140d 0x176409a85f3045a 0x141427f838501e2) (w 0x32840398a069943 0x246414a81610416 0x119450e8771035a 0x8d437782eb05ce)) (q (w 0x42c1598a210626 0x42464f88030116 0x281a64fc8ad01be 0x327c0238ca18146) (w 0x327e45680df0212 0x281a651c0a5140d 0x328c0848ca5962e 0x327e64f89b9194f))) (q (q (w 0xb9c654c0710289 0x26e406f81091957 0x232464f82ed194e 0x288c18b4c9f915a) (w 0x327c6528104994f 0x14042368c10993f 0xf841b88c118a0a 0x188c2134ca587ca)) (q (w 0x2942027c3e3009e 0x11dc412864105f2 0x8240d684ff0796 0x232448a8337009e) (w 0x41403980710116 0x584051889500de 0x281c0528af70e7a 0x13e64e8c9f059e))))))) (q (q (q (q (q (q (w 0x226c0c18153039d 0xbcc55641cf8e7a 0x15c427f85070be6 0xdec207891b0b52) (w 0x24541f1804f0682 0xe1403780731192 0x2bdc0e789190732 0xb3c50380a3014a)) (q (w 0x3242027cc9d193e 0x1b5c51889bb0c92 0x2ebc48e823f052e 0x13c1ab85a70682) (w 0xe6439e8161039e 0x22c464891515ee 0x28c44a8073014a 0x327c1678a0700de))) (q (q (w 0x1bc0398505193a 0x9ec12d404f940e 0x422213c6450c7a 0x2682027c04f15b2) (w 0x4242be8141089a 0x15f6464804f1372 0x294a311c53501c5 0x12ac2538343095a)) (q (w 0x15cc071807500ee 0x2c640e7857d123a 0x42464f82cf0c46 0x327402789b91232) (w 0x15f40678a068afb 0x27a41f1457d8212 0x15f439e462387ca 0x246a2becc9f059e)))) (q (q (q (w 0x4d411686d792e6 0xd0c25680b91006 0x226c15284ab094e 0x33c03a80771632) (w 0x327446481410a6a 0x41c084804f1372 0x12a24d0c20902c2 0x1b5a398c3e30e62)) (q (w 0x1d0c4018135082a 0x1b5e256834302c2 0x1f7c112894b13ad 0x1d741a0891b0816) (w 0x15f408383e70dae 0x14d458c80cf02c2 0x12ac1aa8343094e 0x232448a814100ee))) (q (q (w 0x13c4dc8c9d0212 0x1bac02a81348817 0xf841cd84cf006e 0x12ac25383550816) (w 0x33c03b8201038a 0x42446481411342 0x13c4dc857d020e 0x2092205c915193a)) (q (w 0x102c50380cf09ca 0x327c08481070186 0x15f637788348817 0xacc36bca230625) (w 0x328c205475d85e2 0x2b2a027c04f1372 0x29452b440b961e 0x129c1b9835e9343))))) (q (q (q (q (w 0x27a622589d78956 0x1912511c4490c89 0x9ee224863d04f6 0x112413d825b0c89) (w 0x29465dd8c8e84f7 0x294e11281dd1279 0xc5c52bc20f0411 0x2b2e0be82a6955b)) (q (w 0x2a4587c0a313dd 0x424027853d191f 0x1b5e15a86d69923 0xbb417982e71151) (w 0x23fc31485dc993b 0x6b40e483850ce6 0x2c2417585050a0e 0x1bc445487711462))) (q (q (w 0x2884189823f0dde 0x4140858ae7193a 0x1c464888910116 0x27bc04b87ff00e6) (w 0x13c29e89030212 0x2b9c64e8aa68c53 0x190427f86470a0e 0x1c403980970c52)) (q (w 0x13c29e889113de 0x3244082810b0212 0x50c0a0820c8c53 0x2d9c3148c9515cf) (w 0x3745734629992e 0x18a664b8b670c52 0x4d44b9822d121d 0x82415280b91002)))) (q (q (q (w 0x14d458c80751136 0x129c25684ab0686 0x41c272816100ee 0x33c4118a451156) (w 0x18a429e88f510a2 0x424061804f0a76 0x5644a14c91992e 0x136c16681350676)) (q (w 0xa940bb80b917b6 0xae455b8ae49287 0x18944008911121e 0x17942f184cf0c8a) (w 0x224c0e78b610736 0x32440d682011286 0x30c0838b6709ca 0x2c6403a8a451156))) (q (q (w 0xf6c06788230a6a 0x129c25684ab06aa 0x424484885100ee 0x14ec31488f5192e) (w 0x243a100c04f0a7a 0x41c09a8973082a 0xf944e1834307c2 0x129c25680cf0402)) (q (w 0x23d464b810900ee 0x13c29d88010a7a 0x16cc30844cf8c52 0x17c430d8a8d121e) (w 0x15fc57285e70dce 0x291445580c31222 0x11d432a494387ce 0x60c0aa89430c82)))))) (q (q (q (q (q (w 0xf845228893039e 0x1dc03a83e506b6 0x2e4267494390a2 0x5840d68943054a) (w 0x208c25384e51922 0x2144067807500ee 0x291445580c3020e 0xf944e188f50212)) (q (w 0x14ec314853d0402 0x329a100cc97009e 0x29442844cf8566 0x18a447a820109cb) (w 0x13e027853d0a76 0x8064dc84e5020d 0x16a42d7819d02fd 0x18a60db81fe82ff))) (q (q (w 0x281a4a1c10d0eb9 0x41a100c2010a76 0x26e41008973814a 0x270e08b895a8403) (w 0x85c48d84150fbd 0x2b640824ab78432 0x2444a14ae58402 0x17bc64185e69287)) (q (w 0x320e052810297b7 0x1ffc648c0a50fe1 0x32b61ad85ae993f 0x28fc0db82f115b9) (w 0x27ba56ec0c301be 0x1d72657cae50a7a 0x37c3a3883d021e 0x1c940b581051802)))) (q (q (q (w 0x51c41c85af021f 0xd6c0874cb18282 0x27c64f808b1962 0x2a0405488390a7a) (w 0x41c6578c9716ce 0x2e145728201009e 0xd6c0bf410f8402 0x1d241cf85ee8403)) (q (w 0x1b9c4c285a30ae6 0x8fc0a382f105b2 0x1c2c2554ae582d6 0xd6c57287248e17) (w 0x9ec394870b0686 0x20f40a18a431072 0x3742648747028e 0x291c06180df01a6))) (q (q (w 0x66412f82a48e17 0x2b963b1818102aa 0x28e25c2c61b0bd9 0x13c08780fd0e16) (w 0x168c3af8672992f 0x191432085710c8e 0x247432488548ebf 0xd0c28a82f90ebe)) (q (w 0x241408780fd0956 0x2254027887b02d6 0x13c5b88b19104a 0x25f242ac10f01fa) (w 0xec40f1836d0326 0x19cc33a827108d2 0x3ac076855b0522 0x27c436c87ad0b42))))) (q (q (q (q (w 0x1b944bb89850d42 0x8fc16c86e70dd2 0x146c17c875f1222 0x241c08780c30216) (w 0x21e40b588c3109e 0x208c449804f0a76 0xd0c25688550a76 0x2c645b884ab094e)) (q (w 0x2c5c067807500ee 0x13c3858c970a6a 0x18ba075c10f01fa 0x86c3e940ed8ae6) (w 0x78e11f86328327 0x422138c5f10bd9 0x2d641a743b181d6 0x8642674469863a))) (q (q (w 0x272c023453582d6 0x1b9656b86328ab7 0x7fa10dc21b14fd 0x8fc14846e78d8e) (w 0x163c63f89208dd3 0x51c0bf470b8b1a 0x29451c475f86b6 0x2d043988be290ab)) (q (w 0x11ac636473186b6 0xc8c2c28ace90f7 0xec642a83b09473 0xbcc36b816b1501) (w 0x50c39282eb107a 0x3254045875f1952 0x272c0238b1b0212 0x43c08580eb0762)))) (q (q (q (w 0x1043ef40eb809e 0x1f7c09388028763 0x102a3afc2170582 0x7cc30340eb81d6) (w 0x1ebe25687ae8817 0x1e5242ac6490cc1 0xd645284a7f846a 0x294652384ab094e)) (q (w 0x24f2567c4db094d 0x13c5084b17842e 0x3745814a1181d6 0x283c57b8ca49607) (w 0x37c46088fb1633 0x4225f1c0eb1372 0x100c59e4b0f961e 0x3ac58c89b88807))) (q (q (w 0x31b611f84889633 0x4a64bc6090cf9 0x1a540ff82d702c2 0x32a415140138d8e) (w 0x19c2658c2a7195f 0x11b42294cb3957a 0x37c3e082ea996b 0x240429e891a8f83)) (q (w 0x32a264bcc9701d6 0x245a65bc1091192 0x4d265cc4cf02d6 0x43c20784150796) (w 0x325c07589b9141e 0x32e2207c8c9122a 0x1f7c1e5821706ae 0x283c087810b026a))))))))) (q (q (q (q (q (q (q (q (w 0x245450880eb1372 0x247265cc8031192 0xbfc23b89bf0c82 0x32e409188250a72) (w 0x1cc27f840f07c6 0x42c40184b7140e 0xe64084808b021e 0x24544648ca5196e)) (q (w 0x14f451988951372 0x281a207c0eb141e 0x14e607589b9110a 0x42429c8ca1081d) (w 0x2e141f0440f8a7a 0x3ac5078c9715ee 0x2b743af86ce8a73 0x2844087810b036e))) (q (q (w 0x209406f8a3f0186 0x1d7e07589b901a6 0xf840d68ab70d9d 0x1d7c48c8af70a72) (w 0x103c06180df147e 0x2844087810b0a7a 0x103e0758a0f1372 0x105436782170fb5)) (q (w 0x2bdc29c83e1035a 0x325c2078a110216 0x28fc08780c3141e 0x14e607589b901be) (w 0x6dc56e8b130d9d 0x28fc410853911fe 0x42c06180df01a6 0x103c4dc8a11021e)))) (q (q (q (w 0x1cc320453981d6 0x32a432389030ebf 0x146c55389bf13de 0x1ffc41082c10986) (w 0x42c09381230212 0x8dc3414ab79182 0x17dc448867f02c6 0xb5c2ec8b0f00ca)) (q (w 0x25dc3b8838503fe 0xf43778ca512be 0x85c58b86cf0072 0xbcc0db8ab70fb6) (w 0x22fc42588fb0216 0xb9a367c8c111f2 0x287414982350f82 0x224451583170dde))) (q (q (w 0x42c0848b0f0116 0xbfc41047c1842e 0x1f0255bc123156e 0x1f6c508804f17c6) (w 0x26e447b8539156e 0x13e075840f021e 0x28fc3678b1911fd 0x26e4507810f009e)) (q (w 0x230447d88f71422 0x13e29c80eb081e 0x3ae11b82f505ad 0x2e7410b8091099d) (w 0x42c09581290fba 0x2142087c541009e 0x2142207c107012e 0x1504083810500de))))) (q (q (q (q (w 0x2daa087c10f0a73 0x1b3e082810700de 0xe42fa87010725 0x10ec2eb85dd0e56) (w 0x15c448684950372 0x16b42d5857b0686 0x194432785b11222 0x12dc3318665137e)) (q (w 0x28942a088c3120e 0x1bcc4aa86ef0ee2 0x283417f8217062e 0x21420dcc2b30122) (w 0x1f745ce81b900b6 0x49409581291046 0x58c5cc86cf0216 0x43c0b0816b02d2))) (q (q (w 0x422087c541009e 0x28c0dcc2a500ea 0x17d6599804e892b 0x43c449849510a1) (w 0x38c082410f8a82 0x1b3e0518b6a892b 0x19244884701820e 0x150420782c88f83)) (q (w 0x3262207c701021e 0x95c3e04701847e 0xb2436782a916d6 0x1a0c0d78b969373) (w 0x984084867f01b6 0xb3402d8039007a 0x5840cc8b6b03fe 0x19ec5d089b90b7e)))) (q (q (q (w 0x12dc36786650cc6 0x1bcc4af89550592 0x2e7410b83170dde 0x42c09581290fba) (w 0x13c08782ab081e 0x1504461884f120e 0xf633d804e8073 0x2442087c41307c1)) (q (w 0x12dc4df8a1f08be 0xacc164c54105fe 0x2dac6548a1500e6 0x208c08588c50d9e) (w 0x14e40948b9d024a 0x1bba207c541009e 0x250c18981610dc2 0x2e5a22fc2b305e2))) (q (q (w 0x208c085845f148a 0x14e40948b9d024a 0x103c08480c3009e 0xe601c8b9b0a82) (w 0xb2222fca450211 0x38c03a8077131e 0x42401c889308be 0x494411810b081e)) (q (w 0x13c29c8129173a 0x12dc3c540398a82 0xee42f740e38582 0x1043f442c98bd2) (w 0xfd430b43b991e2 0x117e17f8824881f 0x40a29cc39d1685 0x146c2aa467f81a2)))))) (q (q (q (q (q (w 0x1b8630185e88d9f 0xb242f4840b05d1 0x1e2e58a86788817 0x2ec4458494385e6) (w 0x37c17549b9800e 0x283e06e884c941b 0x57c0a181410409 0x285625887b89423)) (q (w 0x1152508c0071421 0x2cb251fc4f508da 0xbfc088851517ca 0x2b766598660956f) (w 0x2bde31f846f0df9 0x25c589c0db0211 0x2c5e03a82a8962b 0x2c6661980b9020d))) (q (q (w 0xba24b0c9610cc5 0x1e42824b3383da 0x2dae517835c9687 0x2e161c183770b59) (w 0x16aa5cbc57b0b5d 0x9f41724b998af6 0x2e861a185ae9737 0x2cca50ac4311429)) (q (w 0x9d45cd4b338386 0x22b406d8a069737 0x2f962dc8c5097c7 0x1fb258cc09d1631) (w 0x130c4004c978986 0x32ce02088a69943 0x32de456850f1031 0x1a2c65cc75b0aed)))) (q (q (q (w 0x32f60678c829977 0xe8a641c0db1905 0x2baa65fc5051776 0x32540a14cc181b6) (w 0x290a661c0df1636 0x11041a04cc58152 0x332606f82e8998f 0x2c4e0548b131989)) (q (w 0x1f42665ca9b0c65 0x146c4114bb5976a 0x19244794ccd8a1a 0x33463248936999f) (w 0x28a2669c6490fd5 0x7242f74a298392 0x1e4e323879299ab 0x14da57acaf5197d))) (q (q (w 0x2a4266bc335066e 0x107c1a04a91999a 0x71437044198832 0x9a41d687aa883f) (w 0x19bc30881db031e 0x108a134c6130ce2 0xfc42ab44238676 0x1eae2d986128dc3)) (q (w 0xea46424cd98432 0x336e1c684ee990b 0x167266ec0d909fd 0x17cc4ec448d891a) (w 0x337e0db85d693b3 0x33861bf837312b9 0x1c0a671c1611399 0x54c0e28ce58b92))))) (q (q (q (q (w 0x33a657b82a499cf 0x2972365c6cb0d05 0x30b2675c11b0566 0x316a4c3c573130e) (w 0x12dc3fb4c5b818e 0x33be25b87f499db 0x1fc2678c37b0b91 0x12dc4014cf3896e)) (q (w 0x130c3ff4cf58962 0x2c5c1194cf791ee 0xcec2124b178146 0x3740a04cf9866e) (w 0x33de67a8cf699f7 0x33f63fe84b311c5 0x129a67fca4313dd 0x322c1ca4d0180ee))) (q (q (w 0xa8c038825e872b 0x6b4101425f854e 0x9ce11d82729917 0x340e0d1819d0415) (w 0x2512682c0a515cd 0x2122683c335074a 0x2a42684c14116ce 0x8a685c50709fe)) (q (w 0x7843cf4d0d86ee 0xcac2c041e18a1a 0xe623f80388b03 0x28fa1c8c3290721) (w 0xca402e4a3f80ee 0x343e003814480bb 0xb7a631c54118c5 0x150c22342df8652)))) (q (q (q (w 0x10be1bc842e888f 0x41a587c9cb161d 0x4fc51c4d118246 0x301e5428c069473) (w 0x30423d0c5430f41 0x4343804c119636 0x32660868c988e03 0x10aa43dc32910f5)) (q (w 0x37457a442b822a 0x27e629f89f895eb 0x1fa435c58910d5 0x162407b407f8b0e) (w 0x1ef62c387bc81ef 0x343a689c3a10bcd 0x15045f04d0f82be 0x1b8629f86e08a83))) (q (q (w 0x2f1a5f0c53f1845 0x89455b4bc78a86 0x17e063805e956f 0xe92611c2f114e1) (w 0x195431f4d1589ee 0xe7c0874d1788de 0x346e28384fe9a33 0x329268ec5730b3d)) (q (w 0xfcc40f4d1f873e 0xd242d04d218f92 0x34960b0820a9a47 0xe82693c0770211) (w 0x143450a4d29876a 0x34ae1af84a8942b 0xaa2696c0cf0465 0x29a2697c0a304ae))))))) (q (q (q (q (q (q (w 0x1722311c6231a0e 0x8ca683c5ab145e 0x40a630c0a318c2 0x72c2f44d31813a) (w 0x34d60a08cb09a67 0x181a69bc0a315cd 0x24ca69cc5e90592 0x16cc4974d3b8b66)) (q (w 0x34fe0038ae69a7b 0x16ba6a0c0a3169d 0x34dc0dc4b6b96d6 0x291a0dccb671a6a) (w 0x240a6a1c9ef191e 0xe342ee4d458c92 0x7160e282049a8f 0x169610585a507c5))) (q (q (w 0xb9a50aca150e51 0x2841524d4980de 0x353612a8af69a97 0x2d426a7c4310c5d) (w 0x12f42344d518a5e 0x3556324892c9aa7 0x355400386490e51 0x163400381469aaf)) (q (w 0x356e1238d0e9ab3 0x35760af80070281 0x357e3f583f511e5 0x22426b0c6491271) (w 0x16cc3304cef99de 0x3845a182e69ac7 0x3596224863c9687 0x356a6b3c2ff1659)))) (q (q (q (w 0xc0e17582e90606 0xbda6b4c36f0e0d 0xdcc5a442f78d16 0x2d2625384ab148e) (w 0x35ae69c81f10bd1 0x175a6b6c1a31a0d 0x29c1524d6f8be6 0x35ce0be82a29ae3)) (q (w 0x356a68dc4291a35 0x35d615282a702f6 0x19ca6bbcc17160d 0x18143d684ed0f26) (w 0x15523c9c9af12d2 0x12d432f495992b2 0x2b2a6bcc86b00fe 0x8fc1494d7b8152))) (q (q (w 0x69c6578d749afb 0x5ee0bd85ab14f6 0x2d2a53dcc7117ed 0x13de1f0804f09ee) (w 0xedc02e8c9f1691 0x327c59c4c71900e 0x2e7401c83e118e2 0x2ae25cec04f09ee)) (q (w 0x2ae608882ff044a 0x2e7602785611739 0x2d322b0c561009d 0x15143ff8b7d09ea) (w 0x12a25a6cb9d0ffa 0x14945a88b4d193e 0x1fec027880716fa 0x2e743fe85450ffe))))) (q (q (q (q (w 0x2d3464f84a6969b 0x151429287ff16a2 0x13c5ce87fd16fa 0x1fc25a6c7fb100e) (w 0x1f343204b9d8146 0x249400387488f9b 0x327e003814298e3 0xa8a6bac0411091)) (q (w 0x32cc3e942498492 0x322e0b08c8a9967 0x22b43fb84c31785 0x143c4284d7f809e) (w 0x281a6c0c747140e 0x44c0054d83800e 0x24546c141138e8e 0x248400387249b07))) (q (q (w 0x361e00387289b0b 0x19e26c4c3850bb1 0x2d2427f46e78dce 0x24ea5a4c4491776) (w 0x24ea1bac37506fe 0x19021bcc37106f2 0xdd41a084771952 0x13fc5dd8b1b1692)) (q (w 0x32a425343758892 0xec61d888e686ff 0x190449dc4750df9 0x36360d681fe9b17) (w 0x86418a4d8f85d2 0x364e20a86249b23 0x18762f4861d1ad5 0x191c34585fb0ce1)))) (q (q (q (w 0x15c42bc863f0eb6 0xb6401681be9b2b 0x32a43af41bf85ae 0x365e0518d348ebf) (w 0x41a0f1c43103c5 0x29244e84d99812e 0x337e2f98cde9493 0x301a52ec2b514b9)) (q (w 0x366e19583290666 0x367603c8071094d 0x13ba5aac15916a9 0x58468340ff81fe) (w 0x6b40e581ff02a6 0x12402b87da9b3f 0x24026d0c10b07ce 0x238a6d1c67b19b2))) (q (q (w 0xe144b483d70d02 0x13c4b443d78b2a 0x369e1f088e29b4b 0xac68b82611471) (w 0x3c11a82130422 0xa544e681ff00c2 0x15c44488a2b02d6 0x2bdc1828d16801f)) (q (w 0x9544a188a88057 0x3104007802b046a 0x368c02786790d8e 0x174c2b883d70f0a) (w 0x15cc481859503ee 0x17342f388fe801f 0xc161c285710be2 0x1e9c1ebcc411399)))))) (q (q (q (q (q (w 0x345c33085cd846a 0x1d6c34582610ca2 0x174e2b886270af2 0x23e42e98d451319) (w 0x344a2e9c03d1096 0x189420d89ef141e 0x17c460c441b9b26 0x23fc2b8803d0836)) (q (w 0x1ef440983188837 0x263625c85190a9a 0x1bbc47183e717e1 0xc145e78d930c4a) (w 0x4b460c88210be2 0x33dc4c6841b0216 0xf442588bf0cae 0x165c2d8867b11ee))) (q (q (w 0x345c2e68662860b 0x1d6c34582610ca2 0xc145e089030af2 0x2244515816b0ba6) (w 0xf42b8884b11f2 0x19a432d894e8837 0x22a412a802a8b2f 0x15e41d78c5c8057)) (q (w 0x1a0c0a586b70e2a 0x19e437c83190aae 0x12fc25c89af13e2 0x174e0858ba48b9b) (w 0x174c18c82f70b99 0x22fc25c84bf19ee 0x19ec47b884b11f2 0x263601e86790df2)))) (q (q (q (w 0x312457bc5d30ffd 0x19ec47b803d1786 0x197c324857897e3 0x312634187bd0d6e) (w 0x312415d86511301 0x26345f885190a2e 0x1f6c20d8a0b12aa 0x22fc1098211042e)) (q (w 0x23dc01e884b11f2 0x364a20dc20f0cf6 0x8241f085a50bc6 0x318469a45a5882a) (w 0x35145fb88a8931b 0xc4c33082f30c8e 0x19e450586f912aa 0xb0c4c64bf1807a))) (q (q (w 0x18fc6a24c5d9182 0x273433082350c8e 0x19e45058c4112aa 0x42c5f84da9807a) (w 0x28446d4889118ba 0x6142dd8187057e 0x284620f820f11f6 0x314e324865118a5)) (q (w 0x31761798aff1151 0x19cc33a81df18a5 0x36b60ef86709b57 0xc64189814b0cb6) (w 0x36ac28c854d0e2a 0x19e45f386f91462 0x22fc50884bf0972 0x23dc01e884b11f2))))) (q (q (q (q (w 0x83c20d887718ba 0x19ec67b857111fe 0x1be462b4daf9202 0x284433287ff0f4e) (w 0x19ec47b85bb057e 0x1c52508c20f18ba 0xb0462b4db18a2e 0x19945e08be498af)) (q (w 0x15e41f68c5497cb 0x19c42d2864911c6 0x25c410e81df0fb6 0x2f9415d830f1892) (w 0x25546d585190a2e 0x28445f38a0b1462 0xf442588f9117e 0x21dc62e867b11ee))) (q (q (w 0x15c447f820f0836 0x19d220dc9011b5e 0x1d6438a85190bfa 0x12e43248c530af2) (w 0x153433945a5897e 0x1e0a2d2c3150b4a 0x7243ed88a9023a 0x26322fec61d045a)) (q (w 0xc541558a2b0216 0x317433c86f90622 0x15c42fe803d1182 0x19ec47b803d11fe) (w 0x35122fec41b1202 0x19840d682ed1352 0x224445481ff0622 0x138c36286f912aa)))) (q (q (q (w 0x30b433c8a0b1b52 0x5942dd82bf007a 0x21dc20d89010ae2 0xc1433044e38bfa) (w 0x173408e830b0fb6 0x314c0a587150a32 0x25542d282fb05fa 0x2f9c50586f91462)) (q (w 0x212c47c88bf0cf2 0x12e4271841b007a 0x240433d88f7097e 0x284617d8a4c860b) (w 0x198428c830b0b99 0x314c0a585990e2a 0x6b417d82fd03fe 0x12fc182861d0b4a))) (q (q (w 0x212c47c88bf0972 0x19ec47b88ff0ae2 0x30b436284e30836 0x2f9c51886790df2) (w 0x240401e8a0b12aa 0x28aa182c5fd10ee 0xc4418a8c5715ee 0x363a2d2c67b11ee)) (q (w 0x197c47a859901b2 0xbf44548c5303c2 0x20842d282ed05e6 0x1be44aa83050856) (w 0x30b433c8a0b0d8a 0x23e42fe887709c6 0x19ec47b803d1096 0x31420f0c41b1202)))))))) (q (q (q (q (q (q (w 0x1924327836b0bf2 0x2a3433086170c26 0xc4437986f512aa 0x11841b5886a860b) (w 0x2a3433986710c2e 0x106e37886f51462 0x106c215c5d30629 0xb0432d82bb0ffe)) (q (w 0x22fc18282bf1456 0xc4220dc84b11f2 0x314a271c66512ae 0x2a344b386130bf6) (w 0x16cc37986f512aa 0x28ac16087ff0856 0x23e420d84e3057e 0x106e0f085b31096))) (q (q (w 0x10ae0e4861d0411 0x106c2e6c2f31152 0x27ba2fec8ff0ae2 0x27ba4abc10b136a) (w 0x2f963ff8a4d9516 0x31261558a2b0582 0x2a3466c86690cc2 0x16cc37986f512aa)) (q (w 0xc5a628c2f31152 0x208417988a917fe 0x31246288bff85fe 0x78420d82f31152) (w 0x138a20dc5fd10ee 0x276c3304305860a 0x17f64ab831289c7 0x314c33087a70df2)))) (q (q (q (w 0x26324edc84b11f2 0x230433e81338266 0xb043ff8a2b0556 0x88c11287db13b6) (w 0x78430485b3043e 0x23fc2b885cd0836 0x78420d821910ee 0xa601481c083c3)) (q (w 0x106e3238bf71a89 0xc424edcbfd1041 0x30c4f64bff97fe 0x18fc11a82d918a3) (w 0x24f4338810b0c8e 0x2744d34c5585e6 0x1ffc62a8d8f9152 0xaac15a8a2b0582))) (q (q (w 0x1be434a8a3117fe 0x36ae30987910f0e 0x36be28384ad0add 0xd4e104869506a5) (w 0x36ce1d68b2d0f6e 0xdac57d83530f4d 0x52c11a8db30e2a 0x191c328864f0c7e)) (q (w 0x2b7442588f9117e 0x17cc2d988a905e6 0x18fc12c89ee86a7 0x1c526d9cadd0c8e) (w 0x176433283a906d6 0x1e643bb89550c9e 0x36d62f98c2d1416 0x82431f82e30209))))) (q (q (q (q (w 0xf3408788e29b6f 0x1e6c3b885d9070a 0x36d46db86470cc2 0x52c41081ad0262) (w 0x36cc17d82ff0412 0x212c47c88bf06a6 0xb5a098c5f30b66 0x27321a9c2f30d46)) (q (w 0x22a420d88911a4a 0x191c31f823506a6 0x310434a89550cc2 0x4c430887910f12) (w 0x1ffa098c5f30b66 0xaac51582c10266 0x87c11187db0262 0x23046d5820f044a))) (q (q (w 0x182433e85f30b66 0x28ac0db802a8263 0x1be43b88bff0bb2 0x336400787910f0a) (w 0x15c409888770432 0x17cc2b989030b2a 0xa44448402b83c2 0xf840d68d888267)) (q (w 0x4544ed43538412 0x22a418b89db8216 0xbcc2d24bff93a2 0x28ac16087ff1b1e) (w 0x19ec47b8bff0556 0x17f617985fc8b4b 0x17642db8c851b51 0x12fc2cb866b1122)))) (q (q (q (w 0x19943308bf10972 0x23dc42588f9117e 0x255461687770cf6 0xc4c0ed83191416) (w 0x165e01e86790df2 0x17c43368c890c49 0x14643de4bf1807a 0x32164b885b70972)) (q (w 0x32141f383f31b4d 0x89c5f885d9070a 0x16c42dd86a90d92 0x76c10481ad0b2e) (w 0x7dc4ab83190626 0x1ddc42588f9117e 0x19e437c820f185a 0x240433d88f7007a))) (q (q (w 0x22440b58da88b2f 0x282c4aa86610836 0x276c1894c85807a 0x26a411a81329913) (w 0x3c2ec81ad05ca 0x3224176830d17e2 0x21dc64285b10b32 0x23dc2fe88a90b2e)) (q (w 0x310461687770cf6 0x19e437c85a5041e 0x240c0158901007a 0x3e2b881e10ae6) (w 0x77c4a1826b05b5 0xffc11341338b9e 0x52c3648715036e 0x8d44a181d50d52)))))) (q (q (q (q (q (w 0x196c28c863f0ab2 0x19c433a86470c9e 0x19e434a85710266 0x2f9c51889af13e2) (w 0xaec18482bf056a 0xe445de4133861e 0x22a4113c29f134e 0x3c1558a2b0266)) (q (w 0x23dc33c86f90b4a 0xac480867b007a 0x15c442588f9117e 0x3e0f085731206) (w 0xae14f8391134d 0x24f2014c02903fd 0x145c383413392ae 0xafc33041e18a32))) (q (q (w 0xc36323818884d7 0xb5c0e981ad1a71 0x32bc5654597837e 0x27441558a2b02fa) (w 0x169600788fd1182 0x5f42fecc8f0551 0x3c47e823f1122 0x16fc135465b846a)) (q (w 0x345c32382611b2a 0x8d432d89030c7e 0x25dc51889550b2e 0x169437786f10de6) (w 0x15c442588f903ee 0x15d43ad86bd11fe 0xbcc33d8901001e 0x367c2f4426b9152)))) (q (q (q (w 0xeb438a45978cf6 0x184c30a864f0b7a 0x165c2f886710cea 0x1bd44af8a31151a) (w 0x34e22cbc6ef0de2 0xaec34581d30396 0x21dc2cb89d115be 0x22fc45482f304d6)) (q (w 0x23f42b8884b11f2 0x15d43ad875911fe 0x9ae33d8901001e 0x16c40bd8a2b0cc1) (w 0x7fc0b085ab1a0e 0x23ec2f481ad038e 0x19ec00788fd0ae2 0x1bcc4aa86ef12be))) (q (q (w 0x854508867082f7 0x212c47c817b0be2 0x240400785750eb6 0x19ec135842b10ee) (w 0x1bc4518857111fe 0xc120bdc6f5151a 0x314c2d582fd0b62 0x8d4148816302c2)) (q (w 0x106c31f88911456 0x23e445f86471a8a 0x21dc00788fd1096 0x15c447f826b0856) (w 0x5ec182c67b1202 0x19820bdc6ef143a 0x1b0c4aa86d9060a 0x16fc68381610052))))) (q (q (q (w 0xbec17e868b030a 0x21dc0bd8c490622 0x23e413582cf0856 0x23fc47e85711096) (w 0x3c2ba875b0d7a 0x89a014c67b1202 0x143447a417b9a9a 0x9ae25f8c0c844f)) (q (w 0x204a182c5191b61 0x283c4f745a5809e 0x196e339850d11ea 0x4ca35ecd2d13dd) (w 0x82a099c0290b4a 0x1b263a2817d0c42 0x96c0d681591a71 0x18f411a807905ae))) (q (q (w 0x1af44484c0d8c7e 0x4ce09988a88d7b 0x321637780291b49 0xac415e8be51121) (w 0xc5417d82fd0d16 0x212c47c8bff0556 0x4cc64282b193b6 0x15d43ad802911ee)) (w 0x29801e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(3,1026919682631073939),(5,9799073808),(6,11677712430),(7,117654657196118),(9,1072111691360620170398830813226),(11,6937391252185562137352696987500616),(20,963828601018040368),(21,1094490720478625975),(28,14630510679),(29,123615579938415747535085574),(30,1974367),(35,1490998),(39,1835103),(46,1026942225236975816),(47,58654213787730314096133783631901753373),(49,14056855885013754511392),(53,66498742218954119836795020),(63,34156176267245487659581474),(66,16617053857906804222975521130776256530),(87,66499000730108219992170698),(90,212523165492200682788326650029407069528578917757329434),(113,4169428079251955122201),(115,522465939313393689),(116,8634067138824441004186),(117,1414162722278776874),(118,13651113095330943262802),(122,202867680837692),(123,35365249678820507950317602),(125,1094498417932353582),(127,232760536037143348928926007322),(128,1040450275608510665),(135,123708951314577),(137,702641815883096097),(152,601707171297497695761411661910),(155,1196067),(160,13020487826),(161,13020520594),(162,13020586130),(163,1859730),(165,14905419600110310195234),(166,13020504210),(167,13020536978),(168,13020602514),(175,107214464712872),(184,6937420966373282454330931436748870),(185,10847144907794660253702),(186,10847144912192706764806),(189,133605830910135),(191,1040455772025569454),(192,126455515512999),(193,126456052383911),(196,134156727894067),(197,12322848430735546228806),(201,6862837375892594237487),(202,127243279689435022388150280),(213,7416487435123968778406),(220,113811803005103),(222,2028384577127457100133599765872650),(223,777516413555760094553181634604),(224,10994736881380184383498),(226,1058442681200779430),(229,102266259734699),(230,128654538801323),(231,1053968769125630127),(232,128655344124075),(238,1445717609974202416),(240,15052993577442286829634),(241,111829918476942290041921591),(246,12685009069),(256,8523413693780991590574),(259,96218676338727),(266,1657386792527454249),(269,34155954874789205991874577),(275,981902373021261910),(281,100616052621459),(286,16616688732438838669006218255830958086),(288,11289668611578937106450),(289,1013428126947156118),(290,2312442300355490579888528234397714),(292,828762948898177171),(293,12765845008632473411666),(301,837769598330101906),(302,1089971177462849682),(303,8929061902373466046630),(307,3579091737046895820829),(308,4237642502641024136902981601790237691821367330),(309,12986944728737727979552),(310,1711543786435682336),(312,129206173646957),(313,1072091137112929527678898708500),(315,103915862720668),(316,1711431087903563868),(317,73450582456316567458594962),(321,120960977158227),(335,1094477526137757862),(336,828762947891413043),(344,123624471935676138331488304),(356,129207784546474),(357,1441182670238515217),(361,12986944728738264907808),(366,423370803921633306),(367,1728691),(379,16617317571325240029249762260622311458),(385,68915671624569631903293594),(386,14942313113000029519938),(390,133605830336563),(396,21475270688),(407,14794739153262386675778),(418,35062427860563494133268512),(422,114363101438023),(423,12027664488512367419398),(424,104575551798932480008347677),(425,109415461453000495118254187),(430,117661570236615),(431,126457663258823),(432,35063018219430845698736208),(439,15089945614031377539106),(442,8966167083895043580058),(444,1094495120404390089),(447,972895731106463923),(451,2028466290842674116885172300431366),(453,8929264583050610270409),(455,4280068013498871275549),(456,14161338519),(457,12175256455500821782538),(458,17614299378252118969355661541422415882),(459,6775141880085588885621298107613254),(464,119860593524939),(465,128656686547147),(466,128657491853515),(467,208914994790459),(472,1008919575893114927),(476,1080977169931173935),(479,8744783628215627874498),(482,14315123789751940145186),(485,8412710713539151020189),(489,1040450275608486035),(491,238047958810662),(495,1013423729169449105),(513,13577312603838504894481),(517,8855495625550381531290),(519,13577312602188029493265),(523,120960976576539),(524,8412728724089973784721),(525,8338892194453593694294),(527,1085496717980590253),(529,8265100726655300206736),(531,8966135548799832473746),(533,129207784399023),(535,1089990971021205705),(537,1094504467595583690),(539,12470404365078758055954),(540,1040450275608436886),(541,12470512453668838203410),(547,100949254004974105169363023),(552,981902380739747986),(553,1089988771796639890),(554,1089990970819895442),(555,1089990970954113170),(559,123155772080189),(562,1058448728716075162),(564,247614002861602096447494873094),(567,133605831123122),(568,1310743),(573,13577312603838975057999),(574,1228827),(577,1049462423001047200),(580,4243179026750311424050),(582,35063091988392191936053318),(583,1094503917571096746),(586,981886984086847634),(594,118761685803158),(612,120408201453614),(615,2029358041783033077782),(618,123159866687693),(620,1080993118353596618),(625,4280153591239116521520),(626,119861197070426),(635,995415928132460639),(656,1711427238203187229),(661,2150183021712667094620374800023562),(665,123160135155868),(666,34155954681116278529400854),(668,1058469622188712090),(672,12618090910408166268998),(675,14462679751585358856270),(679,120409073909910),(685,14429667382),(688,14832771167),(698,194620672491619),(699,194621209362531),(700,194621209395299),(702,226503355203616),(703,16242229475),(704,16242262243),(715,303086303514186999648150598260673964664578575077605423),(717,238048025772061),(722,2629856),(730,208923651702844),(731,436900847076114464),(736,13282160193960348811304),(739,128108541313192),(740,131957033337000),(742,8670987645818763919421),(745,12282175521),(762,113812742348895),(766,100617260679254),(767,13429734148749316948012),(770,3514715),(771,131957301805228),(782,129207784317098),(783,1612345298024587305),(785,1053968771273375951),(788,11142315338119512449062),(789,93696068076206599713513494),(795,423371354281492506),(796,1058466323519676623),(810,16443408564),(813,940899113291885609692410069052),(827,8855477612254001307846),(828,3539038),(831,102815075901590),(832,126458200187082),(833,14315123789751604543522),(834,963869287847886934),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,423388948615282714),(839,1896072624640409638),(840,3023169),(841,2810167),(842,3547451),(843,279806791112572900514021892156),(844,68917073748282960456048834),(845,3547417),(848,3514653),(849,11812593707),(851,2271889873848535090615370251567138),(852,14647165183078376472610),(853,126034796609696959604080660),(854,14315123807345938333762),(855,71032804572534009448906897),(856,11585348008035310067738),(857,3186983),(858,503637179181652529255754080857739783372866),(859,3187043),(860,3186987),(861,10537353361),(862,963858291724304438),(863,4169229903825853562918),(866,3481903),(867,3547439),(868,1085494518957400239),(869,11326751249810657181730),(870,113647513365766309310562358),(871,12986944728738331623453),(872,3187015),(873,3219795),(874,15100747926),(875,270246216762392598),(876,3449143),(878,3449175),(879,1441184320109936669),(880,12987016787981905813536),(881,100949475365906288218857546),(882,1878064824006098994),(883,423364756406353958),(884,11437499272096421175334),(885,109962371203209),(886,1196099),(892,3547457),(893,3252585),(894,16443408569),(895,14647165200672710262850),(896,4243016879569727856662),(897,8560329705972183711912),(898,1094477525197996179),(899,15052993570294320398402),(900,3318091),(901,125908511481958),(902,3318097),(903,3318099),(904,3187019),(906,14942313105852063088706),(907,1196133),(909,1441214007192518697),(911,1657386792259280973),(912,3514703),(913,8412728729037172129949),(914,15436234854),(915,3187027),(916,16241541234),(918,16107323504),(920,1040456872678252694),(922,1040450275608510671),(923,1612350795918622790),(925,2842945),(926,128655344132262),(927,16443482301),(929,118211795427475),(930,1044962122311065775),(931,10470178844),(932,15704670314),(934,7708107965168621571774659590324258),(936,1558298803491651610),(937,1876114),(939,15705358563),(942,17833685152318268350078998),(943,1099011912761532563),(944,282280555164959807612756787240),(945,8929061901822569136274),(946,2941275),(948,1085496717980852429),(949,14942313108601580388418),(952,3383659),(953,3416427),(955,3481963),(958,14610325769466728251436),(959,2271899778577775247328590166507581),(961,51681006321696),(965,423371354281492522),(966,68917073721256414755258518),(967,990912328840200339),(969,73448811005867911578877978),(970,203417369329714),(971,3449203),(972,522479686430556254),(974,29319698112943136233275424),(975,53332421574688),(976,4243215057748501389391),(978,569520428081687583222958457026),(980,73148129640483477639520461),(981,1657386792527913008),(983,118207567044679),(984,14905419600110645796898),(988,29319845736440270149648410),(989,1715935237286715480),(990,259998541189180248672323338274),(991,1035943925054292115),(992,133055537651802),(993,120410617757883),(994,1053945129088696474),(998,73753441168057331587858579),(999,102816485294234),(1016,10201743384),(1017,819754099772031030),(1033,2629726),(1049,203417369460818),(1050,175925820325920),(1052,12215009334),(1054,12483444794),(1057,508965588073840688),(1058,1711418441908846649),(1060,13825622094),(1062,87971266240659),(1064,14630928474),(1066,206715904393272),(1068,1310747),(1069,1058466873409659034),(1071,4169401061505166147616),(1073,120410483581133),(1075,133605831188693),(1077,279807395206457740615961870370),(1078,1099011913835307155),(1079,29319808829438021958082586),(1081,133605831155925),(1082,132502896590993),(1085,1026940026482221263),(1086,1058449279075868826),(1088,1094503917571219669),(1089,10336018579),(1090,14698094739),(1101,126456052441258),(1181,16443449529),(1182,175925820260384),(1183,12322934001327489499206),(1184,196819561537571),(1185,51681006338090),(1186,13893189833),(1187,522480785271013458),(1188,3383655),(1189,1035951067181686880),(1190,1035951069798907993),(1191,51681073496096),(1192,15235211415),(1193,102816283074587),(1194,3449209),(1195,14362001441),(1196,34760196405659836839591968),(1197,1441214006923886609),(1198,1094503917638443206),(1199,3383599),(1200,35062427860563494133235744),(1201,2292172282847133573443739837628450),(1202,35062427860561294573109280),(1203,1693417239149863000),(1204,3383390),(1205,69823804902827260046139414),(1206,522465939246284825),(1207,8892357580805304344770),(1208,436900846807679008),(1209,14429716627),(1210,4280153588489935061062),(1211,3383611),(1212,15100993689),(1213,102815075868819),(1214,2028448957264014187371642338213922),(1215,57180913598520),(1216,63777983365176),(1217,120960977551507),(1218,3481959),(1219,4243233078744483151910),(1220,522479686094930008),(1221,1058466873409683663),(1222,106664977424544),(1223,100617260548153),(1224,8855477612254001168582),(1225,1094495670428688586),(1226,8412692695292820635842),(1227,132502896558225),(1228,842273746773524627),(1229,508963389050585136),(1230,1094475876802961555),(1231,73450766883216111613165715),(1232,120410952958099),(1233,129205167055014),(1234,11142297321521979711530),(1235,1094477526137757846),(1236,1094478076094898346),(1237,1441214006924009504),(1238,8855419025868775497821),(1239,3506270),(1240,1080949679992578107),(1241,1044962122311000233),(1242,1310867),(1243,133603280773267),(1244,68008718955900931669123130),(1245,120960977617043),(1246,13577312593941759467568),(1247,517962339686219808),(1248,133603683426483),(1249,1441214006923829265),(1250,15100780698),(1251,15100723345),(1252,4243260102541874757706),(1253,14429905050),(1254,170427993702438),(1255,15101026461),(1256,175925820325936),(1257,1914091971287842864),(1258,208914457518133),(1259,1035946125889749142),(1260,508965588745044048),(1261,963873131104747553),(1262,4169450606598625361968),(1263,2214813719),(1264,132502896615594),(1265,132506923163821),(1266,1445688469694529562),(1267,522465937434320921),(1268,8486488680436113522835),(1269,14429716633),(1270,720660613042978870),(1271,14362493014),(1272,3514721),(1273,2892097),(1274,3481935),(1275,1094498968963268755),(1276,34156102475772741764710479),(1277,86322065391674),(1278,3383643),(1279,9003105606939157643476),(1280,102816552280118),(1281,3416379),(1282,8412683683694915371161),(1283,15033581664),(1284,102265118744634),(1285,3440734),(1286,120409074057386),(1287,120407261913235),(1288,1842027227269890082),(1289,8412728724089973891266),(1290,73145398972853785731530778),(1291,954875284611940498),(1292,8855495625552529318092),(1293,14765744323),(1294,3383607),(1295,522465939313590304),(1296,2213857014314589954070),(1297,1094498968963571890),(1298,3383639),(1299,3088727),(1300,8670987648019868377263),(1301,117659958689849),(1302,1040432131183337622),(1303,127008761258150),(1304,3416445),(1305,123157516910649),(1306,133606032556210),(1307,16309330098),(1308,29922832695026112912244742),(1309,29319919527920163138961440),(1310,14698373270),(1311,133055739748507),(1312,986407080079573139),(1313,118209782136978),(1314,12550627418),(1315,14430003350),(1316,3984911084076289949744),(1317,1062978718233223343),(1318,7896048737845358305366),(1319,14429905056),(1320,69823878784448976383066262),(1321,4169446089802912104465),(1322,1094504467595583658),(1323,11745443889),(1324,127005875372207),(1325,3383631),(1326,51680737886240),(1327,3416411),(1328,1094503917571162290),(1329,127008023118031),(1330,118211460325577),(1331,1085494517078286505),(1332,126458200129735),(1333,1094478076094660755),(1334,127005875364010),(1335,8486484121853924925523),(1336,51681073430560),(1337,51680267993117),(1338,1035930179346415677),(1339,1089973374874959933),(1340,7674741838960152158348),(1341,73450582312183786861117594),(1342,1612350795918393382),(1343,203421664567378),(1344,11678138414),(1345,8634085096041432768608),(1346,16309330130),(1347,118761685950611),(1348,990912328639324365),(1349,842274297670213779),(1350,3481969),(1351,34758831188952601950683158),(1352,123159933321309),(1353,131957301846188),(1354,1630361895557636173),(1355,4169446102449242374200),(1356,11745411121),(1357,3383667),(1358,3039553),(1359,86321998798998),(1360,118208037339289),(1361,12416630957),(1362,209460992081952),(1363,522468138336845856),(1364,522468138068213789),(1365,3121515),(1366,1441248099434954784),(1367,1670897591410032720),(1368,68916852360328079795093698),(1369,103366643761203),(1370,103366642786347),(1371,4169446095850024706065),(1372,508963937866457105),(1373,102816753819802),(1374,3121529),(1375,522476937382953016),(1376,102816149790893),(1377,14698373280),(1378,226503422312480),(1379,2213875028714173235226),(1380,2213875032012842336282),(1381,1040432681274695830),(1382,2028448957264014187361744988487686),(1383,67707778953249512037220502),(1384,206723823337528),(1385,69521204589670402503540930),(1386,102816283836477),(1387,3416435),(1388,123160000421984),(1389,127558852591655),(1390,522476937382690872),(1391,175929444229161),(1392,120960977617083),(1393,8892357580805170086082),(1394,73148498426729119146492050),(1395,13020553362),(1396,1062978719844098255),(1397,14429667475),(1398,1261591),(1399,12282183827),(1400,13208332681418425950255),(1401,1094493471136465043),(1402,1053962723153674387),(1403,963870931342860312),(1404,175925551824928),(1405,1693415589211209784),(1406,11745411115),(1407,129205167063215),(1408,972895730301067417),(1409,14698569875),(1410,13651108582383788974135),(1411,208914927550524),(1412,990912328639144083),(1413,11745444009),(1414,11585073225236054728730),(1415,12282183766),(1416,8966198612941531087050),(1417,14429937847),(1418,12550611091),(1419,100616455323795),(1420,968389381022212249),(1421,14698438810),(1422,4169428079802247929888),(1423,2028463815567242959403672777801746),(1424,2028463814962558657141726528421898),(1425,1058466323049865370),(1426,120409006759994),(1427,131953073455153),(1428,131951059410991),(1429,1396207697464320022),(1430,1711429987989159996),(1431,102816283836459),(1432,133603012305043),(1433,102816082665626),(1434,127007553347785),(1435,100615380738099),(1436,1013428127551529110),(1437,1094495120404332698),(1438,1657386792460615728),(1439,3449191),(1440,127008023109834),(1441,986399381686542483),(1442,8412728729038447247554),(1443,1058469622188753101),(1444,8966144560948835467414),(1445,15101304986),(1446,121506236194840),(1447,14698070163),(1448,8412728726839155589314),(1449,123709622010006),(1450,12416557208),(1451,12618266552442901160018),(1452,12064621030353373036610),(1453,1693417237404647449),(1454,7969961829225159319755),(1455,1914089222441615402),(1456,128108541165735),(1457,123709756686490),(1458,7343049351103972427222576074965068),(1459,1695939),(1460,1085491219147604166),(1461,1040455773099507878),(1462,126456253759655),(1463,8486326530506415726742),(1464,1035928531555958934),(1465,125908712800351),(1466,4169432579003828797472),(1467,119860593049695),(1468,8892357587952331268290),(1469,981897980679020598),(1470,981897978665754648),(1471,1094477526070509718),(1472,119861130412127),(1473,125908444364895),(1474,127007083249801),(1475,117661569794143),(1476,1094477526070542490),(1477,63777983397948),(1478,117661570195551),(1479,1053959974374162527),(1480,963883579619401744),(1481,963883581632667694),(1482,1080981572138434655),(1483,1094503917571063974),(1484,1094503917638443174),(1485,102816753819818),(1486,100615515725848),(1487,1711427239075872857),(1488,127008760971335),(1489,15100756113),(1490,12282232985),(1491,10537353369),(1492,282281160255261593010564563010),(1493,1094495120471548054),(1494,15101255833),(1495,1094498968963555482),(1496,123707608735891),(1497,1058466322915647686),(1498,927841588460568623),(1499,238048294404128),(1500,131952805019697),(1501,120410617782426),(1502,1094498968359362743),(1503,828762948898046099),(1504,63228227551288),(1505,436900847076180000),(1506,69293514628531661270652851772896010322),(1507,481935743771099215),(1508,53332421525578),(1509,127007620407462),(1510,70730278001252019864174786),(1511,175925618802717),(1512,120409141239986),(1513,601710194387062244390360170690),(1514,8670992152169519997106),(1515,1630365194696540234),(1516,109412682498185),(1517,1058470170803519662),(1518,103366643761299),(1519,8966203116541158547657),(1520,508960090381549647),(1521,123155704971322),(1523,3407966),(1524,13960339531),(1525,206715166064665),(1526,101167352135833),(1527,10268885137),(1528,72846340713725073318977568),(1529,1657421977235578960),(1530,202317723697193),(1531,1099011914909311159),(1532,103366643630131),(1533,118211594469465),(1534,12550668445),(1535,11806880030826456088624),(1536,14698152093),(1537,11745443879),(1538,14429659281),(1539,133605831114962),(1540,84672664223889),(1541,1085494518957400233),(1542,52177148344212642331917192022844735547),(1543,8929066404872709161106),(1544,8412701700842472407194),(1545,436900846807285789),(1546,16443408553),(1547,3121246),(1548,63778922938460),(1549,282280554205729115229634494482),(1550,226507180834876),(1551,118761685926071),(1552,226503153811488),(1553,423370803787333661),(1554,916177787583101432530488442964),(1555,8412692695292820660418),(1556,10335993889),(1557,12282175633),(1558,3473502),(1559,1094478076094898330),(1560,3514711),(1561,118761685926041),(1562,1261601),(1563,10738647067),(1564,950360688727310483),(1565,118761685459027),(1566,8966176092744169717970),(1567,12766097270135124099163),(1568,3547447),(1569,423369154989801494),(1570,1657439569421631592),(1571,1228833),(1572,117660294234169),(1573,423371354281426970),(1574,1022640630961644136171813126228),(1575,15101272214),(1576,720660058790608923),(1577,35364991383885921300840482),(1578,517282373208936183814916761860882982944816),(1579,175928370495513),(1580,1950088878576943126),(1581,3468402267055859392541),(1582,8670933581732514545725),(1583,13873608931871713525801),(1584,101167351988371),(1585,12618090910408166268950),(1586,1896072624640639014),(1587,1094493471136735379),(1588,70126220951341723301773506),(1589,13651113095330338922551),(1590,4243179026750512758839),(1591,1085496717980950733),(1592,1053941280395296874),(1593,129206576603341),(1594,73148867582310617599099087),(1595,101167351947411),(1596,13872474023116080087089),(1597,67707778953249512037597367),(1598,129207314809039),(1599,1044962122311327951),(1600,1085495067505197165),(1601,118210050654355),(1603,1085481323207401670),(1605,96768767647783),(1606,972895730301157543),(1607,12282159190),(1608,118207701770264),(1609,1914091971220881482),(1610,14698602643),(1611,702645111263797276),(1612,2176963526166969524246),(1613,522468138269736992),(1614,963868187127627837),(1615,8412589094906856038568),(1616,981868288160776281),(1617,123159731953760),(1618,8412701699742960730266),(1619,2066283060625804623894),(1620,13020586135),(1621,873801694353506455),(1622,1040455773166624934),(1624,106664977424550),(1625,927843787483856943),(1626,1089992620221554834),(1627,8264979100320718872634),(1628,224308023312483),(1629,282281160255261575416230772770),(1630,118208238690451),(1631,1053962723422486682),(1632,14429937811),(1633,120410953179307),(1634,14429905042),(1635,68916704768357243050016915),(1636,120409141239978),(1637,1860050425496617010),(1638,119857237205085),(1639,133054732345422),(1640,133056611393642),(1641,133050571595792),(1642,1058470170803527855),(1643,121510666248348),(1645,104576031423286146071388186),(1646,990912328639144093),(1647,13355951674954057474095),(1648,1094503917571219657),(1649,170435509936178),(1650,72544072590563283458965672),(1651,594282251772298576948570202283),(1652,1094498966547349654),(1653,436900844592824345),(1654,837753099548024890),(1655,963870386016690230),(1656,131957033410728),(1657,83572682334295),(1658,123155503587415),(1659,123159664853081),(1660,1080981022584717456),(1661,120409543729307),(1662,7896134288640320413774),(1663,100615381467222),(1664,972895727415115923),(1665,15637799081),(1666,118210520539287),(1667,1080990919329906854),(1668,11208376398),(1669,1008921775722152029),(1670,109412682432649),(1671,1026919683100868776),(1672,10537320593),(1673,8707921672962785788108),(1674,1053963822531436699),(1675,133605830852786),(1676,1058469622188728465),(1677,120406858768467),(1678,13208386729564038815782),(1679,8670996655768946098330),(1680,7600761199081552486428),(1681,13208337187767973437478),(1683,14161199251),(1684,119860794867915),(1685,8486475169637231820950),(1686,100616052646035),(1687,133602945056915),(1688,100616052621465),(1689,8707921672960638042284),(1690,106664977424530),(1691,106664910250135),(1692,1080993118353195178),(1693,1089997561312190569),(1694,1053968764226060393),(1695,8412589094907057373352),(1696,14698340499),(1697,107214665826390),(1698,133055269216342),(1699,13355924648408021327914),(1700,846779546229465235),(1701,968375087236792473),(1702,1094498966815842487),(1703,13651113095330339184727),(1704,68917073748281861346967709),(1705,2028461339686942996186841982640134),(1706,16242221173),(1707,1089970077414260853),(1708,124806650757288),(1709,8412557571359201657000),(1710,1026919682631073959),(1711,8929151952371149840465),(1712,133057014046832),(1713,1693417239149862968),(1714,1099011914909573335),(1715,1711429987989159965),(1716,2292159898610742275262896285294626),(1717,1080993118353236138),(1718,8855486621102523162790),(1719,1630365194696540202),(1720,968375087236792467),(1721,1040432681274720431),(1722,113259495940113),(1723,63228227584060),(1724,62476068841212464937440357968072998946),(1725,1040449723772100783),(1726,11437499272096421175318),(1727,8264979098121628237856),(1728,1008926173768597597),(1729,1008905284121591904),(1730,1035926881885814886),(1731,8929251051358054056050),(1733,1094494020557021362),(1734,1360181098931675174),(1735,73450139576815217069965370),(1736,1441214007192444960),(1737,8892393620597305114769),(1739,106664977424535),(1740,10738671763),(1741,1990851),(1742,118761685672083),(1744,7895999174053691269153),(1745,111229477403208754169298991),(1746,3383520),(1749,601707171297218469835534155824),(1750,1711431634102132781),(1751,1013424276105830489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x314c15d8c7913a9 0x240410f822306de 0x212c47c85a50cf6 0xa400785750eb6) (w 0x1bcc4aa86f11462 0x10ac10c88768267 0x12fc2e045a59202 0xf44094be58cc2)) (q (w 0x23fc01485a518f3 0x4ce09988a90ae2 0x255c1898a591455 0xbcc10788fd10ee) (w 0x321600780290266 0x315c3ff8c170cb5 0x19ec01e810b11ee 0xf144808c530632))) (q (q (w 0x321410c82130422 0x1adc42588f905e6 0x4cc014800f0aea 0xc4c0be8a2a8cb7) (w 0x21dc0e48c5d040a 0x23dc4ed8319078a 0x196c45485a50cf6 0x15c442588f90266)) (q (w 0x15d435b88ff11fa 0xa6014820f001e 0x23f2099c62704bd 0x208212fc00f14b2) (w 0x19245d445a58d7a 0x184c1b683ad08ce 0x17cc59e8b2d0ce2 0xdbc3248cb88cb7)))) (q (q (q (w 0x17cc32d89d50ce2 0xbcc4b4803d1202 0x3c42588f9117e 0x1bd454686f11462) (w 0x25a235ec0290dde 0x196c5d4c901007a 0x28c400788f9117e 0x1bbc37a8a8d0de2)) (q (w 0x194465d4c538052 0x88c3388c5d8c92 0x2ea4642c5f3043e 0x3c42588f918a6) (w 0xa437786f11462 0x27ec5fc86329753 0xeb4383851108ba 0x1d6c2bb82790c92))) (q (q (w 0x184c2de85bf0d16 0x1c1a319c5f3167a 0x19841d584610b7a 0x9e432485d90cc6) (w 0x1d6c1048577035a 0xc2410c836f10ee 0x24042f98633041e 0xbfc17e882118f2)) (q (w 0x22a45d482ed05f6 0x28c44aa8a8d0d7a 0x1bcc37a87711536 0x23e445f86ef0de2) (w 0x18ce014800f1096 0x35143c8869518a9 0x23e445f86710cb6 0x17cc179800f0ae2))))) (q (q (q (q (w 0xa416087ff056a 0x21da32dc63313a2 0x16ac3a281610c52 0x1b1c54686130b62) (w 0x28ac32d87b70f6a 0x3c47e857113a2 0x18a601485f30c66 0x15dc11b836f0eb5)) (q (w 0x224451586e9139a 0x3104105816102fa 0x86443b8c850f6e 0x23e44808629041e) (w 0xa400788fd1096 0x169211bc8a905e6 0x24f415a810b022a 0x28ac18945a593a2))) (q (q (w 0xf1443b895704be 0x192432885770d6e 0x83c007884b11f2 0xaac6b98a2a84bf) (w 0x197a314c9570626 0x8fc4f6465b86da 0x208410b87db025a 0x98434546bd8a36)) (q (w 0x240c2bb8d170eb6 0x18a443b82130d7a 0x1a5411a82db0186 0x173c0ef86791286) (w 0x212c47c86710ce6 0xa400788fd0ae2 0x1ffc2d2825f007a 0x8dc33d88f718ae)))) (q (q (q (w 0x305c31988a905e6 0xc4211bc237007a 0x169631982371892 0x58414a808b138d) (w 0x28ac56e85b10b56 0x1edc6208a591122 0x321443b87db18ba 0x8641128223043e)) (q (w 0x19f42f985a5041e 0x15c442588f91202 0x1696014800f11fa 0xc1425f865b0ab1) (w 0x1d2c3cd87ad0ce6 0x296443b87b112d2 0xc4c107825f1456 0x23dc4ed83150632))) (q (q (w 0x22fc2d2867b007a 0x3c47e884b11f2 0x35b212fc2370c66 0x169652c874502fa) (w 0xbfc41089cf0cf9 0x1b22314c23704be 0x196e00788fd0ae2 0x460ff801102e9)) (q (w 0xba460c80d9044d 0x1b1c00881ad0b9e 0x1acc32d88770cf2 0xad415f841b0d06) (w 0xf447b8bff1456 0x212c47c86290cf6 0xbf417f88210ae2 0x8dc12f82ed05f6)))))) (q (q (q (q (q (w 0x4600780290c66 0xb9a014c5c51365 0x1a144f780d5049a 0x15c410481c30052) (w 0x2f920bac00f11fa 0x1a2c3cd89810ede 0x21dc109896918ba 0x19ec01e88f702ea)) (q (w 0x83c18486290c12 0xbfc17e88210022 0x8dc12f82ed05f6 0x3e007884b11f2) (w 0x18fc31e807913dd 0x5d60b089a28023 0x1a2a113cb9f0aa5 0x32c211bc2b7055e))) (q (q (w 0x9362d58d07034e 0x17f20dec0310379 0xb5c2cf823502c2 0x6b400789771292) (w 0xb0457b425f8bd2 0x97c377893d0622 0x17342d288fd0b66 0x97e304842b1152)) (q (w 0x36ac3098d4501e9 0x16cc2e6825f0be2 0x3d630485a511fa 0xe1428384fb11e9) (w 0x2f5c13c842909ce 0x1dc454d8a3101da 0x35143c287870f32 0x17cc09886131206)))) (q (q (q (w 0x16cc00780f511fe 0x3d630485a511fa 0x22a43238c0d1a89 0x17a40d680ea8263) (w 0x16fc2f8846110d6 0x19c433986630b7a 0x28c44aa81310cc2 0x1bbc37886f312ee)) (q (w 0x10ac2e688a90622 0x2244304884b117e 0x6cc32789628263 0x2a5433889d50c26) (w 0x1dc45188a8d0bae 0x292437786f10dea 0x97e2f982f313a2 0x193c1e685bd1641))) (q (q (w 0x184c01884e10756 0x175c5968671167a 0x25a45188a8d17ae 0x1bbc37886f50ee2) (w 0xba2018c5f30622 0x1dc42eb81ad01a2 0x2f5c0de85d68757 0x3544f741bd8be6)) (q (w 0x3104148823505ce 0x16ac0b081bd0ef6 0x16c42d985bf11fa 0x20841d587850c26) (w 0xbb417d82ff05fa 0x17cc12f88a90062 0x23e445f813111fe 0x22440fb800f1096))))) (q (q (q (q (w 0x3da07ac0f51456 0x594330866506ce 0x93447e85b30e6e 0x22fc18886f312aa) (w 0x182400788c11096 0xaac658413182c2 0x6b40ff81610262 0x257c46085f10bd2)) (q (w 0x165c0a541319292 0x1bc451882cf13aa 0x6f637a8a8d042a 0x6f44548bdd13dd) (w 0x17a469c81d303e6 0x9340b081ff035a 0x1bd45468da311fa 0x230442588f9117e))) (q (q (w 0x18520dec8770c12 0x31546a241d39b42 0xc4416087ff0ce2 0x34e40fa81d283e7) (w 0x2a340d6861d0bd2 0x7cc3db87b50026 0x4c44bb82870c12 0x4e18882ab062a)) (q (w 0x240c318823517d9 0x4c454841b02f6 0xc4415582c10ffe 0x257c54d8131037a) (w 0x32c2009c877001e 0x21dc46081ff02c2 0xb6a098c5e9035a 0x4c43608a0318a2)))) (q (q (q (w 0x17a452681ad1152 0x19c2098c10b050e 0x6f6309817b8cb2 0xb043ff81310be2) (w 0x1eb418a83110556 0x4e00986ef0f0a 0x4c617f89cf1041 0x7ce17981d39152)) (q (w 0x3d4304867d0026 0x5846c68d388027 0x7d638185ab02a6 0x199430b836b01ed) (w 0x23f40fa85b10cc2 0x6b40ff816b02c6 0x212c45f85f10bd2 0x255444888770c12))) (q (q (w 0x93637a8a8d0de6 0x184c47e85b103e9 0x1bd4546824d1b46 0x216a0fac8770c12) (w 0x27440e9424d81b2 0x257c0fa842b8622 0x1984334861283eb 0x7d4377842a89cf)) (q (w 0x23fc0098a2b0cfa 0x1012009c0f50c12 0xea41e685bd0092 0x1c3418a8b3d0c26) (w 0x1ed40a586f9151a 0x19c415d82bf0f6e 0x212c47c88bf0062 0x7d62a485f3001e))))))) (q (q (q (q (q (q (w 0xbb417f83ab1041 0x6c420d81f50757 0x2f5c66f85d71152 0x17cc007877112d2) (w 0x17cc0bd80308363 0x954129845282f7 0x23d44fd8c9d19ba 0xeb438a84590a22)) (q (w 0x208420d866f0a0e 0xbfc17e814b1152 0x16f40bd82fb05e6 0x1eb459e8613042a) (w 0x22fc33e81b10f0a 0x1824007884b11f2 0x4c2f980f510ee 0x97c0e9803081eb))) (q (q (w 0x23e445f8a2b0cfa 0x4c304800f1096 0x66c02c401381ea 0x213207ac703032e) (w 0x5ac2cf4197819e 0x1fa0d8c8fd0b66 0x74e338866108ba 0x1bcc5188955160e)) (q (w 0xa8c15583110de2 0x18bc31882350476 0x15ec0be89031a8a 0xbcc007884b117e) (w 0xf441f188e283eb 0x1ffa151c34307ce 0xb041538405813a 0x1be420dc3110556)))) (q (q (q (w 0x58415186170f22 0x23f42d987370b3e 0x3c179896903ea 0x268a0faca9b1292) (w 0x5d42cf442b82fa 0x3c21588fd0b66 0x23fc0fa88a91292 0x934410417590ee)) (q (w 0x141c286851b11ea 0x240c6a28c6a83eb 0x1cdc1518616849b 0x9342bd88fd0b66) (w 0x28ac4e886f5151a 0x2524009800f12d2 0x19ca215c8911536 0x1bcc518895503a6))) (q (q (w 0xb9417683110de2 0x18bc31882350472 0x212c45f89031a8a 0x4c418841d3801e) (w 0xa8c30b87910df2 0x15ec47e85b30e6e 0x2524007896903a6 0x28ac6d281c91536)) (q (w 0x2244009842b1152 0x23fc009887702ea 0x238c1f7832e82eb 0x1fc4c5872b0c2e) (w 0x137c22e88f5086e 0x19c433985f90a0e 0x1bc437a8a31151a 0x10a442588f9117e))))) (q (q (q (q (w 0xb0420282a483a7 0x74c151c3110556 0x18c403482350476 0x3c4818d450c5e) (w 0x10ae17989691536 0x11a432f84610ce5 0x17e41b283d101ee 0x25545468da30c2e)) (q (w 0x1bc437986f51462 0x16cc42588f9117e 0x59420d83d1809e 0x1cdc2cf801902c2) (w 0x10ac2bd88fd0b66 0x25a44a4800f05e6 0x137c22e8b1e8837 0x90636582408857))) (q (q (w 0x17ec2158b0705f6 0x185462f85bd0bf2 0x1bc451880690c2e 0x1bd454686f312aa) (w 0xaec15f886a886f 0x1984309845b06d6 0xeb421544598cbe 0x11642de860b0cde)) (q (w 0x28c44aa8a8d086e 0x1a437886f30dea 0x4c6098804e886f 0x18c411a84370545) (w 0x22fc4818d450c5e 0xa1c007884b11f2 0xc42151c8a90262 0x59414f83d10556)))) (q (q (q (w 0x1cdc2cf801902c2 0xa8c2bd88fd0b66 0x25a420d88a90262 0x6654d8949001e) (w 0x8e409881d30621 0x18bc31888a900d2 0x3c4818d45049a 0x5942bd81b082cb)) (q (w 0x252400789691456 0x4c00c88911536 0xe5a00cc8ff02ea 0x7d40f088e306ce) (w 0x15642ab850d0a32 0x1c6447f88f9117e 0x5d62ef83e082cb 0xaac4d38d49028d))) (q (q (w 0x95418a831705da 0xc41d588a88363 0x212c47c88bf04be 0x363a018c5f3001e) (w 0x1ffc536887719be 0xc41558a2b0582 0x3c2f985d7035a 0x172c3ab85810ee2)) (q (w 0x2c2200cc0130032 0x26d40a34031889e 0x1bbc009893d0216 0x116c4a341d38032) (w 0x7843268bc303eb 0x5941fb83fd0e0e 0x30b44ed82b113ea 0x23e445f804f11ee)))))) (q (q (q (q (q (w 0x7d403f4165801e 0xc4433182fb0262 0x7d6007884b117e 0x1ffc5158a8b028d) (w 0x7d4126c2ab0582 0x1e1437786150c2e 0x74c45480190f36 0x4c2bd8d451206)) (q (w 0x15bc2838c1883eb 0x4c4085860b095a 0xc4418b86610cc6 0x35140fa824d07ce) (w 0x4c2bd890302ca 0x643cd874b0dde 0x4c647f81d31152 0x28ac1608405134d))) (q (q (w 0x1bbc2bf83110556 0x139a0b2c0190026 0x16cc3cd81650616 0x59647e80190f0a) (w 0x59418b81b11455 0x74c45481310afe 0x4e00c86ef0026 0x17cc30981f302f5)) (q (w 0x3c47c88bf0cfa 0x643d687850c12 0x1a5435840138026 0x4c60618ba28033) (w 0x19f44f7812b1369 0x4c11287db0c12 0xb9c06a88208027 0x175a0b2c2ed05fe)))) (q (q (q (w 0x110c571417b8eee 0x255c01e87828363 0x19e20e9c0131202 0x1be40098901007a) (w 0xbf4034824083e7 0xc5418c8631057e 0x29743778ad717fe 0x23e44a3896917ce)) (q (w 0x1a601e800f1096 0x27ba0e9c1d31151 0xc5412a816582ca 0x25a452e86ef1122) (w 0x23dc0e989db007a 0x7d600989010cf6 0x74c4ed82cf00d1 0x3514481867b11ee))) (q (q (w 0x1a6009890103ea 0x23d41cf81b11315 0x230447d85070a1a 0x32020d8c67b11ee) (w 0x19644b8867107ce 0x5842cf85b10cba 0x28ac52c88fd0416 0x1bbc3d689850626)) (q (w 0xf40078969185a 0x22a41798069041e 0x240433d88f712ae 0x6c42da41d38026) (w 0x1eb44228bc283eb 0x5b41a7424192d2 0x17fc2cf859d065a 0x364c36887810b62))))) (q (q (q (q (w 0x19442f883c50d16 0x23f40d886730cea 0x83c007884b11f2 0x85c3ed82110426) (w 0x5b61e488ff1202 0x5b42bd81f50021 0x25a43d6887705e6 0x1a40e98c2d130a)) (q (w 0x4c48088a9007a 0x784120401191fe 0xc64189826b0d16 0xe4a0b6c9690e96) (w 0x6dc2ee82db005e 0x1c4428685190022 0x5b41e2824111c6 0x1ddc4ab83190626))) (q (q (w 0x7cc33c8c2d0d2a 0x3c42588f9117e 0xbcc33d88f7007a 0x21dc10882131152) (w 0x4c480806903a6 0x8ec39383c48023 0x143428b8631184a 0x35145f38d7715ae)) (q (w 0x74c43b80111206 0x212c47c88a905e6 0x19ec47b803d001e 0x4603480131202) (w 0x59646089c102c9 0x6c64b482411589 0x5b64b486ef02d9 0xaac515802b19b9)))) (q (q (q (w 0x146c18988f51042 0x6c437785070a1a 0x444ed803d12d2 0x4c480867b11ee) (w 0xac0b280108057 0x19a45688bf08057 0x59601e89690f36 0x10a447a8cdd1041)) (q (w 0x6c6283850d0a36 0x35da0e9ca9b0d69 0xf400789470362 0x351433d88f70022) (w 0x4c480802b1206 0x19840c8814a801f 0x12fc3cd8c19060a 0xc244c0896902ca))) (q (q (w 0x351400782fb05fa 0x83c00889db0056 0x212c47c88bf00d2 0x240433d88f7007a) (w 0x1aa43be400f8026 0x17cc0bd8c2c8023 0xae10789d08027 0x103a034c01f0681)) (q (w 0x11bc2284165844a 0x6b452b417b8c8a 0x19d42e884ee8363 0x5e60bc820a83e7) (w 0x1ea20fac40710c5 0xd42120c33b0a4a 0x494083424d8a1e 0xa7e10c89d084bf)))))))) (q (q (q (q (q (q (q (w 0x1e2a151c4bf0aa5 0x1bbc18842b1836e 0x15d43258630869f 0x17ba1a8c7590296) (w 0x1e412d439389f2 0xf1618287b08757 0xb6c16b80651835 0xf462b9863480cb)) (q (w 0x2f0a1fbc09913dd 0x1dcc2ee43fd8a0e 0x1e0a202c57317ce 0x95c4fb440f8432) (w 0x10de32488308837 0x198a22cc2b5102d 0x11a63cd83130cd6 0x15522cbc21715f1))) (q (q (w 0x79c18345b58962 0x12622e6c2e705d6 0xc5a2e7c31d0642 0x143433945d18442) (w 0x146c69082d28bfb 0xe0c01142d38b6a 0x17fe1f988e48b6b 0x182e2aa85590a1a)) (q (w 0x1fd230ec50d1715 0x29c2314c2b50582 0x57c64f46338432 0x8bc1188d0e8c9b) (w 0x8c6542892c845f 0x1f4232dc92d1b0d 0xc4c10b865d856a 0x14343ee46b1862a)))) (q (q (q (w 0x1af617f882e8d6b 0xc844618bc711ad 0x1b261558d4a8d83 0x5c2365c2350c6d) (w 0x161c32f470d86ca 0x22405f47118b16 0x19cc1d7877e8113 0xc942d440bf8cde)) (q (w 0x26ac35e47198656 0x1c005476f8626 0x1df610c8a5c8ef7 0x3323bfc23f0c6d) (w 0x1603380050d3a 0x19e08a811d0f91 0x2732066c3ed0545 0x5ac69142a3956a))) (q (q (w 0xad425886648d3b 0x1e1e1a485a28f03 0x1e2e47785f311e1 0x1d1a3c8c2b50fe5) (w 0x1c39647a9800e 0x1f6e08a881e8f6b 0x1fce11f84310c69 0x25f2422c1151845)) (q (w 0x216e483884f1186 0x218e195832717b5 0x344a343c0cb0d0d 0x32434348778af6) (w 0x23ee0cd80c08d0f 0x34724abc1e50c99 0x358c45b496382d6 0x343c0bd49779166))))) (q (q (q (q (w 0x22dc0db893482f7 0x140e1c2850292fb 0x20320c9c193116d 0x35640bd498b8236) (w 0x24a43da417b800e 0x269e1a489308f6b 0x1f1a4eac4c30ff9 0x155c4ea83f30986)) (q (w 0x1f8c3bd49d58aaa 0x123c0f584328ef7 0x27b626187f693b7 0x19d24fbc50d13a9) (w 0x351433949fb8f16 0x3e423c80869457 0xfc44b8408781e6 0x1ad4650860a81e7))) (q (q (w 0x12a207cc9d513ee 0xe0426d44798cee 0x27de05381468c17 0x292647983f30fd5) (w 0x11e2526cbc11271 0x1cd223cc35b0e16 0xd6c38586770722 0x11e252bcd070b2a)) (q (w 0x163c2d444798b2a 0x2b161ad84a8956b 0x129c255837309b5 0x2b8e2d9897e95a3) (w 0xd6c5a083271329 0x2be665b88aa95ef 0x2f6a584c099177d 0x17cc3d54b1f873e)))) (q (q (q (w 0x2d062f98cd09643 0x1ea25c5c5f31831 0xc9c69a47a99052 0x34825d4c3e1173f) (w 0x12cc4804bbf8a36 0x2cb44874be5901a 0x1fb4259882097db 0x2fe606e823297e3)) (q (w 0x14402b837d0049 0x1c94571872c80a3 0x30361db8d1497ff 0x2e7260dc09f1921) (w 0x163c1ba4b9d813a 0x3126090819686eb 0x3522126c53b0499 0x91c53d4c5180e2))) (q (q (w 0x9ae29f826a94f7 0x1f32629c13f18b9 0x162400847cd84b2 0x10ae190842a8023) (w 0xb4a11ec13d0479 0x15ec31e42d38a7a 0x18f60048d428a7b 0x3323afc0090ebd)) (q (w 0x150c66d40cd8a7e 0x314e2c58c528a7f 0x99a29dc53b0c39 0xcdc2114267822a) (w 0x187605181428847 0xcec0744c558212 0x317665f845308da 0xc7446f8541117d)))))) (q (q (q (q (q (w 0x31ae0f5864c98bf 0x732437c0c710dd 0x2b5c5e241e583ca 0x33b44544ad794be) (w 0x22ac28a8818978b 0x24745488d7698f3 0x318c1a4890a990b 0x173c45f4c89892e)) (q (w 0x327612981449923 0x22a645484b11159 0x327e4bf8bc11a75 0x32be47e84b71011) (w 0x10da658c2690cc1 0x32de33a86710a36 0x2062526cc9f1499 0x1c5264fc8ad1826))) (q (q (w 0xccc63d4cb98802 0x5dc1014c7b864a 0x19842d98d849977 0x32e2668c7b51aae) (w 0x325c4124cb987f6 0x9a6435826899b3 0x32b423c819d14ad 0x4041a0447998fe)) (q (w 0x295e28a88e48203 0x360a66dc867180d 0x246a66fc6850962 0x1aaa480c9010962) (w 0x94c6b84ced80fa 0x348e0e1864c9a2b 0x31ee198832918f5 0x2902692c1431a71)))) (q (q (q (w 0xb0458e4a41814e 0x2c76392872d0fe2 0x7fa6a1c2c10fe1 0x46c3fb4d498432) (w 0x1d5c53d8d169a97 0x9545b78b7e9adb 0x2dfe1798c5696df 0x20326b9c1230465)) (q (w 0x2c5a5bfc8b716fe 0x2dc25b6cc6116da 0x1232630c253014e 0x19242b983430852) (w 0x1ec45384d838b66 0x2f0c0f083051422 0x36260688d309b0f 0x363643088d710d5))) (q (q (w 0x34d26c7c0a119fd 0x35366cd81471a9a 0x18e28680630bf9 0x17f61cf84d91305) (w 0x365615480790ec5 0x19f26cfc39f0d01 0x2d9c5734da18a92 0xb9c12981429b47)) (q (w 0x2841fb4da585d2 0x36c068874687ef 0x1efe3df84fe9b4f 0x206040812d0175) (w 0x12b425884a7001d 0x3746478a42825b 0x1bc1fb87f09b53 0x1bc04e87f087ef))))) (q (q (q (q (w 0x1fc26d5c11b188e 0x94c1754d8f9b1e 0x2b41664db18392 0x363c69a814d02a2) (w 0x1d526d9c47f18f6 0x369200cc20f0032 0x484698475585da 0x36de1a488f29b6b)) (q (w 0x34aa6dcc8130595 0x11ae22a833708d6 0x18c421a83af0109 0x351417d8ad71832) (w 0x282c3cb8be71456 0x23e445f89690f5a 0x31846d940859206 0x15cc04285b6886b))) (q (q (w 0x23f448188ff0a1a 0x1e7c25884b9097e 0xf42515c287010b 0xb3c51543d18862) (w 0x16da515c549086a 0x23e46a2850d017e 0x12c425c84bf117e 0x172c4b487ad0f3e)) (q (w 0x10d46d086091456 0xc9c0a24a2b8a92 0x36c40e482eb0bde 0xb3c2bf808515af) (w 0xc4a042ca2b050e 0x345415588130eaa 0x15240428c7b1b66 0xbac0e48d6c810b)))) (q (q (q (w 0x12c4031475584aa 0x35343af800f0c8e 0xbb43aa8b6f086a 0x1524042825505ce) (w 0xafc2dc8d8680c7 0x19245e083190cbe 0x25a43778a0b12aa 0x18c5778850810b)) (q (w 0x125c6db893280c7 0x11ac4eb443598c6 0x174615f85d088d7 0x4ec09e82dd1075) (w 0x204e258879e8eab 0x345a515c4b1161d 0x2c3e0a38151028a 0x15f2630c813001d))) (q (q (w 0x2bbc6d9457d92d2 0x1ef268ac54918c2 0xc6432f867103be 0x145c32482f30f06) (w 0x25a43d6879b0dde 0x34ae4b88bc3075a 0x22ac485884f1186 0x8ac65d4d6d9222)) (q (w 0x35dc25f83c49977 0xbcc04287830632 0x216a6d8c9690dde 0x12e425f8519057e) (w 0x35dc189867103be 0xbcc3c18d2b0632 0x1bbc42788c30c92 0x244448589690f5a))))))) (q (q (q (q (q (q (w 0x36de0318d151156 0x1ec46c3870f0e19 0x1e0c28b83190426 0x1bbc25889711786) (w 0x145e4d78c3112d2 0x2142386c3650b41 0x315c1558801133a 0xbcc4b486ef0626)) (q (w 0x34546db8d879156 0x2c6c6d2406380c6 0x237c434816c9a2b 0x1ca20b6c649199e) (w 0x1c9409b86ed010a 0x19c42d88c809b6f 0x94c5974c818cbe 0x199c49b87290bb2))) (q (q (w 0x1dcc1078c810c92 0x29c41f3879b0f5a 0x2f0c4b8896917ce 0xbb46d08501070a) (w 0xff40318b1b1b4a 0x2cbe38b8db687fb 0x19241a285070f7d 0x32041cf816c868b)) (q (w 0x83c10882130a02 0x141c1f3879b0f5a 0x2f0c4b8896914e2 0x3459783451256) (w 0xff456b8d1505da 0x5b6031857f1b42 0xbb433983c514e1 0x22fc47c8d450632)))) (q (q (q (w 0x12fc2588d151096 0x272c4b487ad0dde 0xd16006806302da 0x15cc2838283128d) (w 0x240c6a288ff1aee 0x29046d9428391fa 0x15246d282ed0506 0x12c425680631636)) (q (w 0x2b5c1a2416d82da 0x2120b6c57f02da 0xf12042c795027a 0x2174459893d0632) (w 0x22e443485168507 0xc741b28283010a 0x25c45e1800f0922 0x1e5c4d78c310dde))) (q (q (w 0x25a43cd87111416 0x2142258b2e810b 0x2f0c28384ff0852 0x18c0b6800d09ba) (w 0x1bb46d88728810b 0x1c9441e8717026e 0x12b4258800f1482 0x18c0b6800d010a)) (q (w 0x1a2c6d68a70810b 0x4fc19181e11422 0x13fc1b68429128e 0xaec15f865f0e22) (w 0x2f043cd87ad0a0e 0x19244b48bc312e2 0xd1603c8c388507 0x52c0b0870d0609))))) (q (q (q (q (w 0x17640d681b3040a 0xafc3338659070a 0xc641898c810a02 0x2cfc3b9850707ce) (w 0x83c377879b0f5a 0x282c5f38bc312e2 0x24dc179878312d2 0x24cc49588df10d2)) (q (w 0x1f4a1e2c2831172 0x1a404043fd87e6 0x1ca45248073088a 0x140440782ab073e) (w 0x20c462b831309fe 0x25c460986ef0a0e 0x24b458d89691786 0x31bc14188b905e6))) (q (q (w 0x5b404283c50afe 0x1a65158da100c6 0x3c4d78c3116ad 0x10a4224800f0962) (w 0x206031806909fe 0x12c40078449183d 0x18c0348bc3095a 0x1bf2031c0810a0e)) (q (w 0x95c598864108ee 0x214450a89ee80d3 0x36ca040c0c301b6 0x18c2a4808101b6) (w 0x2043cf8d6c8103 0xfdc03b812c810b 0x12c4261800f1b1e 0x20b2042c063010a)))) (q (q (q (w 0xbcc62581b71826 0x1d1a0b6c549193e 0xa0e06e80d31826 0x1bb439281371a55) (w 0x312a1e2c83d0e52 0x327c1798a710362 0x35c0b6800d0a92 0x5b606f80c3078a)) (q (w 0x5b42588da9001d 0x25620b6c063010a 0x27bc17f851b0962 0x3843a38db30e52) (w 0x18c2a4808101b2 0xafc0088cb68103 0x18dc18981d504c6 0xeb41798c4b14e2))) (q (q (w 0x25c464f86ef0f5a 0x15243aa89691786 0x30c1e280d70b96 0x4b40a1839281af) (w 0x3c1fb8c7b1482 0x35c25684b10986 0x15240b68081010a 0x15fc0318da10c12)) (q (w 0x2162ff87dc8103 0x114206bc47f1b51 0x2ef423780771b66 0x204031854904aa) (w 0x31846c3416d8eae 0x15246d9816d0102 0x1d403b864482db 0x204031816d0363)))))) (q (q (q (q (q (w 0x12c4141416d8eae 0x35c0b68063001e 0x26020b6c06302da 0x191c037812d131e) (w 0x98e03a80770c82 0x31f2141c123149d 0x218c58743938c36 0x98c040816d1a9a)) (q (w 0x1892131c08100c6 0x180c4b283c587ce 0xcdc6ac85c70452 0xaac14086fd02ee) (w 0xa94154812d0c8e 0x1bc03b81b10c82 0x98c6cd8b0f00ea 0x3684031808102da))) (q (q (w 0x47408d87c680c7 0x5b661a80628103 0x18a131c1151b4d 0x1d1a031c16d1b56) (w 0x15cc6a3416d822a 0x1116433853087ef 0x145e1cf8c111765 0x120624084870919)) (q (w 0x82c106819f1a45 0x123606f89ca890f 0x20622e3c2ff137d 0xbcc56345ff85fe) (w 0x16746a986648c37 0x1bbc379894912aa 0x2dd44ad83fb0802 0x100616085b3044a)))) (q (q (q (w 0x23b232cc039001d 0x23c2386c90b0a86 0x1f723aac90f0a86 0x150c3e047bf8a86) (w 0x2a743ca47c1999e 0x218e55488189097 0x18fc50986fd1751 0x2d9c3ab804f08de)) (q (w 0x28c5b381450146 0x1d1a47fc0a30ea6 0x34c005861b0222 0xc9c58d83df0186) (w 0x1cb40a28219064a 0x8d40278a81107a 0x23fc6d18b6f16e2 0x106c5c387570836))) (q (q (w 0x13fa1efcd9f0eae 0x113c06e82330aca 0xf7e1ef8b87009e 0x2e7c27d8523180d) (w 0x191420d804f0536 0x291c0a2429b8892 0x1124322841b0536 0x186e64d88628537)) (q (w 0x1d5c5a38b51183d 0x2a14027829b0656 0xc4214dc3df0892 0x1be43c2879b09ce) (w 0x2dd21efc7671292 0x1962431c5b30582 0x1bf247fc29b0152 0x113432246fd898e))))) (q (q (q (q (w 0xe432c8cff04ae 0x190247fc8ff0536 0x11346338b310dfa 0x23fc0a3804f04ae) (w 0x32c214dc29b0cb2 0x1dc44aa87850f5a 0x27245eb84bd0eea 0x1bf62b985f30b66)) (q (w 0x2ce40048cc70f19 0xd0c2148bfa8eeb 0x255439b80ed0cbe 0x1eb43d989491536) (w 0x13ea3c6c5b30ae6 0x1e3413c47b396ba 0x24b44928d5511ff 0x19ba4c7c9211252))) (q (q (w 0x17cc4968d550f1a 0x285621e8ad28f1b 0x186a47fc64911fd 0x2a34622461b8582) (w 0x259c1c287a307c2 0x16cc2f984ad1392 0x27241a689748f47 0x24b44928d550ae6)) (q (w 0xc9419383dc92cf 0x35542f9836092eb 0x128a1b0c5b3124a 0x3b2515c329064a) (w 0x1e3a076c5f3155e 0x38c3fe478f81ba 0x29262a287fc9483 0x2a4540c0d70211)))) (q (q (q (w 0x1ca432487a2953b 0x1e8e39687490e4a 0x34d4154809d0599 0x5440a68141028a) (w 0x286c597cd41155f 0x15cc24087ba9673 0x19242f9866f0b66 0x27bc3a487250e52)) (q (w 0x15fc63a8d410e5a 0x2a7459c85070536 0x151452088ec8537 0xa6c6a08b868f77) (w 0x129a14dc659153a 0x13c5778077189e 0x29060548a430152 0x1ebc57d429b8536))) (q (q (w 0x1bbc4a485b30b42 0xa6a2d0c6f312aa 0x287a14dc04f0cf6 0x19244f347af85fe) (w 0x151447987fd103e 0x42c0948125001e 0x12dc00749e7809e 0x4a40078a4913ce)) (q (w 0x29c4f449e7809e 0x229c2a188aa93d3 0x19de55a86769487 0x2abc19883251321) (w 0x2fe4524c1470ea6 0x19ec14d804f0aca 0xa6e32c804f1672 0x1d64389857716c9))))))))) (q (q (q (q (q (q (q (q (w 0x2cf428f8cb90dfe 0x1dc45188a8d13f6 0x1bc437a85bd0c9e 0x26fc4ee8a1f0dde) (w 0x12dc17f822512b6 0x1ff440f8b910582 0x42c09481250256 0x2e545c084dd009e)) (q (w 0x1e2c5c788bb11d2 0x51c65646598a8a 0xf4e1ad83d3191a 0x1bfe2a183f50fb9) (w 0x208a389c7bf0fb1 0xa6a3dfc81f0a86 0x2a94338429b9482 0x1e6c2148cca91d3))) (q (q (w 0x12b45a88663168e 0x10a43ca49dd809e 0x22c37784a71536 0x15bc0858a8f0626) (w 0x13c11f82f313ba 0x2f324eec2b50c92 0x212c4e84a419512 0x2d42425c2b5047e)) (q (w 0x24a2544c3270732 0x329a1b0c92106c2 0x1d22547c2b502d6 0x1c9439687291b06) (w 0xf764c184fb07ba 0x9e2552c2251095 0x24b44928cd1157a 0x5740ab815b1252)))) (q (q (q (w 0x301c02e84d884f3 0xf7c2cf4ab590ce 0xad42d9816b0432 0x24cc2e3882a957b) (w 0x291c07e84fc8b8f 0x294a27ec329064e 0x22743e8888907ea 0x287a3e8c89f111e)) (q (w 0x4940858d610d7a 0x35d40054b39809e 0x132606e84c916af 0x2dda3d7c7c10f5d) (w 0x1bfc52b4b5d8012 0x363252bc6150cea 0x193c3288a570be6 0x2d96389822505fe))) (q (q (w 0x203435e810d137d 0x8944e94b6f9272 0x333c66986f507ea 0x1f1a4e9ca1f0626) (w 0x5042d54b758222 0x2bec33285c70b62 0x2e3e18986f312aa 0x2e3a5cfcc1b020d)) (q (w 0x12b45b782ff021a 0x27225b7c04f099a 0x341c6c28a97079a 0x5043a4814f02a2) (w 0x2124394814d0e5a 0x160457a8a1b095a 0x11240a38c06879b 0x13c2638af5079a))))) (q (q (q (q (w 0x2a5e08687ae879b 0xcc5bb80cf00d5 0x2a5c5c7c7bf0067 0x1e9c37c89c30e26) (w 0x131c25687c10cc6 0x2dcc5a884cd16fa 0x2d4a5d4c04f16ba 0x1efc5bb80a5019e)) (q (w 0x198c2df85bd16ca 0x28c44aa8a8d0cca 0x270c37886f30dea 0x13345be84ad0e26) (w 0x2d96027867b0eaa 0x294226886d16a5 0x43450f864716ee 0x13345be84ad05fe))) (q (q (w 0x15ac33d87551752 0x2d445b28b8f009e 0xad41e68b7316ba 0xa6c33d80470ad6) (w 0xf3602784c7099a 0x17b41e381e90069 0x51c5b78746806b 0x14e422480d3173e)) (q (w 0x268450d804f168e 0x16340ad8d24878f 0x18a450d83c716a2 0x268414d867b099a) (w 0xf1e1e6804f0ad6 0x1ebc61e849b12b9 0xae45b984c7095a 0x2dec02784cd16fa)))) (q (q (q (w 0x2bec2d8870d0536 0x2f3c37989550cca 0x2df415c84ad021a 0xa6c5bd804f099a) (w 0x30f42268b7690db 0x131c2568afb0e1a 0x13345be82b916e6 0x2d1e14d8b7b009e)) (q (w 0x1be44e180330e25 0x21b43df8b470f4e 0x19ec2b587551752 0x2df45ae8b510572) (w 0xf341e38b7b16e6 0x13c26384cd0536 0xbfc0868a1e8067 0x24321e3cd551052))) (q (q (w 0x1e2c2f983cd8a86 0xf34477486d8eaa 0x13c2af8032879b 0xa6c15a80468067) (w 0x287c5a089d291df 0x13c095810b05fe 0xbaa5a9cb39168f 0x33ec11a88b71986)) (q (w 0x16ac0c689cd0dd2 0x30942b989310b82 0x1ab438a87270eda 0x198447483b30b62) (w 0x249c49a8d61160e 0x137423f893911b6 0x309449b4b658b02 0x1adc39385f30aea)))))) (q (q (q (q (q (w 0x195c2d986ad11d2 0x357c30846b78b0e 0x18463308b410c92 0x17e435bc8d70d6d) (w 0x184432b88e90be6 0x28c44aa8a8d16ca 0x1bcc37a8a1d1536 0x2f3c17f86ef0de2)) (q (w 0x12f426284dd08fe 0x13c095810b16a6 0xbfc32488e88e4f 0x20344078b418be6) (w 0x4a408587271016 0xfd40ee4727809e 0x1fb441682251386 0x2d96417881f0f92))) (q (q (w 0x2eac5b7c0fd09fd 0x4ac5b287270892 0x19ec02381250252 0x23bc14d804f0ade) (w 0x40a393c0331456 0x27c61984f589ea 0x2a9c085810d100e 0x20a46b282ff1aaa)) (q (w 0x149c1a0858d0b26 0x1c9c28385250a46 0xcc51588ef009e 0x14e455884fe8e4f) (w 0x24e44ee88b701be 0x2ac650d804f1252 0x195c667816519a5 0x4ac08589d311d2)))) (q (q (q (w 0xe7401a49d3809e 0x2dbe5b784a6806b 0x274c2f88035142d 0xbfc5e786f5151a) (w 0x4940858a1b11de 0x2dbc21e844b0256 0xa6c0238ab10ade 0xcc393804f0cf6)) (q (w 0x14e406f8818806b 0x20a4418834113ba 0xa6c0238a1b006a 0x15bc5b7843d024a) (w 0x11240198727009e 0xcc027856f16de 0x27764d08752806b 0x355417f8aa70216))) (q (q (w 0x1c0460d4ab19052 0x20f43a388390116 0x12944708b1b148a 0xa6c55883410012) (w 0x30f456944a589ba 0x12942248d9b150a 0x141c29285230a4e 0x23bc393804f006a)) (q (w 0x8e467640358066 0x230c427891110d6 0x12f426285150b7e 0x1f043d786730cc2) (w 0x25543788a3105fe 0x2dec15a8bcf0de6 0x15ec0c442398536 0x1c3432a86ab0313))))) (q (q (q (q (w 0x1fc2d9826100fa 0x199c461884f0cc2 0x1c3203ec5150a3a 0x65430f81611732) (w 0x61400e85790b92 0x131465c886b0eb2 0x211c03f86651572 0xa6c5bd82b51176)) (q (w 0x17cc2c48955044a 0x193c313886d0eaa 0x213c03f41858ca2 0x6142a181651186) (w 0x6163aa864f0ca2 0x16cc19d88770e19 0x614339866100fa 0x295c2f8886d0472))) (q (q (w 0x25245188955151a 0x1bbc37886f30dea 0x1c4c17f8bcf044a 0x4ac3aa87bf16fa) (w 0x19ec08581250252 0x2dec15a804f0ade 0x1f601a80330536 0x4445be8c050e25)) (q (w 0x1edc37c8bcf021a 0x19ec3aa82ff165a 0xa6c5bd82b5079a 0x1f439187bf0a0e) (w 0xd45b98b5d009e 0xf0c5258494830b 0x17455e834101f6 0x2b4c386844d087e)))) (q (q (q (w 0x2ad43aa85710af6 0xa6c5bd867b0aca 0x2d7403e87230066 0x614027803516e6) (w 0x30cc51f810280bb 0x42c0868b7d013e 0xbfc02e87c1154e 0x1f428387230f7e)) (q (w 0x2dec5b98b5d056a 0xa6c0278033006a 0xd611280e28067 0x4ac32c87fd1722) (w 0x2e54027810b0252 0x2bd45c3405d8a8a 0x13c33d8b8100ba 0x38e019807d801e))) (q (q (w 0x28843dd86470311 0x24425b8225143e 0x207c3fe8b9105fe 0x42c09281290256) (w 0x61615a8545009e 0x2e0426b8a0f170d 0x24464c88a68313 0x19043fe80df046a)) (q (w 0x110c268847509fe 0x2e0c5c68b450312 0x6262a28b81009e 0x15bc0c48c01103d) (w 0x11c5ca8545030a 0xa6c071867b001e 0x13c5c18b8d168a 0x1ff2071c0331702))))))) (q (q (q (q (q (q (w 0x4a450f8189896e 0xb9c17681050216 0x1224453823501be 0xad44798ccf18da) (w 0x38c00780470a8a 0xa6c02780331702 0x38e55b87e48067 0x8e608681170f91)) (q (w 0x986547808b0b41 0x42c0948629179d 0x2442244c29b009e 0x334c6b08937156e) (w 0x2afa24ac4370c92 0x20b441585f30b66 0x125455382ff0d7a 0x5bc04784ce894b))) (q (q (w 0x201c3f182250802 0x13c08581290256 0x100614d88990b06 0x191c31f8d9d0e59) (w 0x1af44878515154e 0x494085867b105e 0x1d5c14d8047056a 0x133e027856b14c6)) (q (w 0x38e48580e31055 0x2d9c0278ae701f5 0x2ca413089aa89a3 0xa6c023867b02d6) (w 0x2945794261809e 0x984071892e89af 0x4ac092810b099e 0x298c14d8047056a)))) (q (q (q (w 0x15ac26b84d1009e 0x1292130c033009e 0x20bc48784a58a2a 0x1be44ad87c8899f) (w 0x198456e87a705fe 0x38c2d985f3092a 0x38e027867b099e 0x38c41684a51219)) (q (w 0x298c130804f0cf6 0x42c092812b056a 0x13c14d80470066 0x98626b8b0e81c7) (w 0x30341f0449596ce 0xcc071856f020a 0x2dd43f644a5809e 0x1fa408b880c899f))) (q (q (w 0x41c24f899489a3 0x1294292c04f098e 0x1296071803316ce 0x125624a849b1509) (w 0x12544c78daf12cd 0x1c2c4948a6307c6 0x13c33d80e3094a 0x344401b40e38066)) (q (w 0x4ac1f1849f14f2 0x1dd224ac04f099a 0x349224dc04f014a 0x31cc24d449f829e) (w 0xf4c130857f093e 0x12960278b670cf6 0x127c0528d27094d 0x2d9c1e982610afe))))) (q (q (q (q (w 0x14922d0c04f0cf6 0x38c2d0856b16ce 0x270a292c04f0066 0x2bec3f187a70df2) (w 0x201c3858929092a 0xad4292815b067a 0x11c2d084ad099a 0xa6c02780e30cf6)) (q (w 0xe6450b40e38066 0x984225843d07ba 0x2d142b78b6f07a6 0x19ec0718b67094a) (w 0x31321eec033009e 0x35543cd84610ae6 0x33443c68967125a 0x1e446b28c7118fe))) (q (q (w 0x163c38589291432 0x55c2c9815b067a 0x1b4c14d815d0b1a 0x15241e484dd0a8e) (w 0x2ba24ac47f009e 0x12545a283dd1512 0x13c5b380e30cf6 0x59c0ca40af8066)) (q (w 0x37c213401d803a 0x38e14d8443175e 0x6560a0814d1a0d 0x1d2439689c90e51) (w 0x38c0ca872519e6 0xe641a0878f028e 0x4a41f08385073e 0x13c4ba8b450cf6)))) (q (q (q (w 0xcc057800f0072 0x6560a3819487bb 0xd0224ac44f1375 0x31f40fa875701c6) (w 0x2d1433d8495032a 0x3c01c804f12ea 0x1e8a071c033015e 0xd0431c878f032a)) (q (w 0xf742b780e30482 0x25d4027867b168a 0x2bc00780390066 0x2d2c1c884fe81c7) (w 0x19ec6838cfb0212 0xe40198975009e 0x55c2c680af001e 0x2a1413c41f581c6))) (q (q (w 0x1d4a120c50709e6 0x15cc2404279892a 0x9e44968d5512ce 0x24841f085b30482) (w 0x28643c8892503ea 0x55c0ad833d1252 0xe4071815d0b1a 0xcc057867b001e)) (q (w 0x2442019c29b009e 0x2dda057c8f30a86 0x132c1c580e389ae 0x7d60198b81009e) (w 0x198452b801d01ed 0x255454688bb108e 0x1bcc37a86ff1462 0xbfc55c82250de2)))))) (q (q (q (q (q (w 0x1efc5be8713179e 0x42c09281290256 0x16cc14d8b7b009e 0x132c1988260803b) (w 0x13644364241809e 0x9043e0857f157e 0x742b785070742 0x1d540fa870d0b66)) (q (w 0x23bc1b183350cf6 0x13c0198b810996 0xcc532800e803b 0x19ca00ec01d0072) (w 0x218a0fac6bd1ac2 0x3f40744279844a 0x3a60278565066a 0x3a40848ae70991))) (q (q (w 0x2dbc225812b0662 0x3a602784cb0aca 0x3a407ec147093d 0x19ec2b28b6f0896) (w 0xcc265801d0662 0x1c043a340e9809e 0x37c41e82410e52 0x22c04f8b4d1696)) (q (w 0x13c293829b008e 0x13d425342419342 0x132c074856f0482 0x3a600e8033009e) (w 0x17601e805d001d 0x3c02381851729 0x207a0c2c29b007a 0x172120c8210a8a)))) (q (q (q (w 0x3a44f380e9030a 0x329c56d87ba80bb 0x1ff40488117044a 0x7bc01b41858a8a) (w 0x414069805300b2 0xdcc15a81851722 0x11c5ca84d30702 0x19ec2b78483001e)) (q (w 0x19d403f8664830b 0x1bc43798a3112aa 0x287c5e7864f0ca2 0x21220f7c4b7021a) (w 0x211c0f78b4d141e 0x2e542a282b51176 0xbfc33d800f008e 0x13c28385270482))) (q (q (w 0x74074805d0536 0xcd414d804f030a 0x174074801d0066 0x240c2a288f280bb) (w 0x6163dd88fc81d3 0x7be0198a6500b9 0x1af441080351055 0x13c092810b05fe)) (q (w 0x4ac09282ff0f92 0xc3450f4373809e 0x24425b83731442 0x3c027867b0216) (w 0x7bc3f8829b008e 0x51c14d81290c52 0x742b28495032a 0x13c33d80330662))))) (q (q (q (q (w 0x17459a8032861b 0x2ce401a8cd28717 0x12dc1b98a1f0b8e 0x13c09581250216) (w 0xdce17f88e8806b 0x203c4068b410fd9 0x49408580351016 0xc341c5804f0252)) (q (w 0x19ec00783e1073e 0x18a40f7805d003a 0xd614d804f0252 0x7602e84f70039) (w 0xcc40278c270add 0x1740198339066e 0x223a00ec01d006a 0xce14d88910a8a))) (q (q (w 0xd63fe85450ffd 0x206445a8d67116d 0x7be5d6804e80bb 0x9e600e83e704f1) (w 0x270a186c5610039 0x741f3822503ba 0xe2e5d68b7c83bb 0x2dda1b9c10d06e5)) (q (w 0x7743898419150e 0x2dcc5c0801d009e 0x13c15c856716ba 0xe2c14d8b7b003a) (w 0xf43aa8b81009e 0x2945bb438b879a 0x9e449743cd9702 0xa6c056862903ba)))) (q (q (q (w 0xf765a88260815b 0x2d9c027801d080e 0x772241c38b0903 0x249449487e30572) (w 0x104414d84831132 0x74027838b0826 0x4a401180c08907 0x201c16384cd013e)) (q (w 0xa6c240815d02ae 0x74027840d0826 0x1cb2240c38b0906 0x74027838b0822) (w 0x2b608b80ac8907 0x1f9447f84e10df9 0x1f743f087eb19a6 0x2b43e587d50fce))) (q (q (w 0x12042c084790826 0x74027838b0822 0x24a424d8482815b 0xe2c2088407015a) (w 0x2d42056c01d009e 0x101c1f384ad06c2 0x13c208858108f2 0xad455b4361803a)) (q (w 0x202c3fa87c7101a 0x49409487ed1002 0xe2c20984110536 0x3b224fc01d009e) (w 0x16cc32488ff09be 0x2024400880b101e 0x10442c0847907ce 0x1204056801d009e)))))))) (q (q (q (q (q (q (w 0x126c2418bad0716 0x13c1c5801d080e 0x8c04f80c081db 0x55c40382c708f3) (w 0x2b424f80ed02ba 0x104c14d848106c2 0x2d9c00e804f081a 0x2b601c800f0716)) (q (w 0x86a076c0db0e59 0x290210dc01d07ce 0x13f41b0cb79087a 0x13c056801d0ac6) (w 0x13f42b482608717 0x2b400e804f0ac6 0x234047803a84c3 0x1db42e0818d0dae))) (q (q (w 0x198428f87150e0e 0x35840fa84c5097a 0x1bcc518895516a6 0x1af440684890de2) (w 0x219446d8927105e 0x42c1c588f1113e 0xa6c0948629024a 0xee02782610b2a)) (q (w 0x4ac01d83610fd1 0x2b400e856309fa 0x28545bc403b809e 0x158c27e8569083a) (w 0x74a047c01d009e 0x12f455486ef0a3e 0x35842448573098a 0x203449c893116a6)))) (q (q (q (w 0x23c46d8927105e 0x11fc05684dd0076 0x4a431481250216 0xee130829b009e) (w 0x13f401d83611269 0x13c056801d0ac6 0x33ec57686d68077 0x24842e085ab031a)) (q (w 0x1cac3308c250ae6 0xcbc54d89550eda 0x1bbc37984c50e2a 0x12241e3851d0a3e) (w 0x20a44038aa905fe 0x2264492892d1aaa 0xec2c1858f119a 0x13f431482610b02))) (q (q (w 0x42c2b181250252 0x137400e829b009e 0x290201dc47f015a 0xde42248d9b168a) (w 0x23e056801d009e 0xf601e89a10e59 0x636515855d1435 0xee01d803d0159)) (q (w 0x22e201ec67b1251 0x74e3f5893714a6 0x17e42f9851d0d6d 0x2d1c4e98b070b7a) (w 0x42c05684dd0c22 0x4a40928b6505fe 0x74c304804f0256 0x2a6c085801d07ce))))) (q (q (q (q (w 0x25543788a310dde 0x122437a8a8d0de6 0x49414d862916ca 0x1824027812b0252) (w 0x14041da83a283a7 0x158c0e980df03eb 0x11fc056801d009e 0x77440741d38076)) (q (w 0x2aa2130c7eb126e 0x8e45b282610c92 0xdc45028b4d0c52 0x148c2938b450832) (w 0xa6c0278507077a 0xec30480ad003a 0x2eb4130432f811e 0xa6c02788a1056a))) (q (q (w 0x77442587f684c3 0x34c3e441dd844a 0x7743e38373020a 0xa6c02385f30c92) (w 0x22d20eec04f175a 0xa6c44e87e7154a 0x77647780ad03ba 0x7d605681f50039)) (q (w 0x9840fa80df03b9 0x2904214843d0832 0x2b400e804f065e 0x63401d808f03a6) (w 0x23e056801d009e 0x1094027812b13b9 0x18240478339067a 0xee056801d0076)))) (q (q (q (w 0x13c2068b671689 0x10f43d9408f803a 0x101c5b3834116a2 0x23c00e804f081a) (w 0x73a047c03b015a 0x86c43f810501be 0x31fc49085730802 0x24a43f18d650cb6)) (q (w 0x56c2c78899124a 0x5742c681570b26 0xf242088413011e 0x7414d804f0076) (w 0xd0201dc47f015a 0x229a047c92911ba 0xec03e418d98da 0x23c3c7872c80fb))) (q (q (w 0x2b41868407081a 0x74027807d0822 0x73e63688b4811f 0x1e3c2218147084d) (w 0x286c00e829b1426 0x1a4418841d3809e 0xad411282f3167a 0x22640eec01d07ce)) (q (w 0x74c49287e31162 0x104c18680ad0536 0x23c00e804f00fa 0x2c0ee883c83a7) (w 0x742098a130f1e 0x22c20fac04f1436 0x104c0fa87e303ba 0x24da0eec01d009e)))))) (w 0x2b415a81dd039e 0x3c047807d061a 0x74c14d80470076 0x77))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,205517995937372217347250667526),(3,1026919682631073939),(5,9799073808),(6,11677712430),(7,1753174),(8,277331515939561726010775109666),(9,508965588342390826),(11,6937391252185562137352696987500616),(12,13024189478963041935386),(14,1704031),(20,1085494518957334697),(21,175933739196472),(24,1094495670428459155),(25,117661569376310),(26,963883580156272664),(28,14630510679),(29,15704997983),(30,15369773168),(35,1490998),(39,1835103),(40,6494010606654292369548),(46,114856808354489730037678138),(47,58654213787730314096133783631901753373),(49,126456118911070),(50,52174511276858908223245567086349860904),(51,85771571437601),(52,1094496219580260499),(53,66498742218954119836795020),(62,15705161823),(63,34156176267245487659581474),(64,83572548182049),(66,8043708236831950323793),(67,465519862336850895076083253388),(68,4381525416582647063610353536647314),(86,15705260127),(87,1089990970416447583),(90,212523165492200682788326650029407069528578917757329434),(95,63140682836628136580608174587552268354),(102,1585320401323024457),(107,120410953146523),(113,8966099523303294746719),(115,522465939313393689),(116,1089988771393192031),(117,1414162722278776874),(118,131953945960560),(121,4169401061505166336032),(122,4706091024657320857554778139656337),(123,35365249678820507950317602),(124,871575681714819895502048051232),(125,1094498417932353582),(126,131957167505554),(127,232760536037143348928926007322),(128,571997214891525551191091675330),(135,123708951314577),(137,702641815883096097),(150,115458788040793),(152,15100682267),(153,6863017558368784269427),(155,1196067),(160,13020487826),(161,13020520594),(162,13020586130),(163,1859730),(165,14905419600110310195234),(166,13020504210),(167,13020536978),(168,13020602514),(175,107214464712872),(178,1657386792259280913),(182,85771705655329),(184,6937420966373282454330931436748870),(185,10847144907794660253702),(186,1067482319538487503),(188,127005405601961),(189,73450656238788712510881960),(191,1040455772025569454),(192,126455515512999),(193,126456052383911),(194,4665484109441986369580174183628832),(196,927825092095434830),(197,12322848430735546228806),(198,510087515479367780266850844727),(201,8855274904080005603375),(202,131956899070098),(203,87971467567251),(213,7416487435123968778406),(216,133605830647955),(220,113811803005103),(222,114861530175994157374840880),(223,777516413555760094553181634604),(224,10994736881380184383498),(226,1058442681200779430),(229,102266259734699),(230,128654538801323),(232,128655344124075),(240,15052993577442286829634),(241,111829918476942290041921591),(242,128654740144299),(246,12685009069),(247,14429659231),(249,7708172336237054321208571025776666),(256,8523413693780991590574),(259,96218676338727),(266,1657386792527454249),(275,940940819313984747505468538960),(279,8892357563211104788625),(280,15369650290),(281,100616052621459),(283,15089887043596923011106),(284,85771570913305),(286,2028404386284037923462673126735878),(288,963883580424708124),(289,1013428126947156118),(290,2312442300355490579888528234397714),(292,828762948898177171),(293,12765845008632473411666),(294,12765583798204147130397),(301,837769598330101906),(302,1089971177462849682),(303,15100780694),(305,102814739865633),(307,436900846807482397),(308,284383374390356128959444418741978210379772631227629602),(309,1585320400450560032),(310,1711543786435682336),(312,129206173646957),(313,1072091137112929527678898708500),(315,103915862720668),(316,4169428083648927834129),(317,73450582456316567458594962),(321,118209782194321),(333,1499231),(335,1441214007125409839),(336,828762947891413043),(337,11437828105237896192038),(344,3948026603128125538351),(356,129207784546474),(357,1441182670238515217),(361,106393072887286448926679072),(366,423370803921633306),(367,1728691),(379,16617317571325240029249762260622311458),(385,68915671624569631903293594),(386,14942313113000029519938),(390,1810527),(396,21475270688),(418,116010826260627),(422,114363101438023),(423,226503422312496),(424,67133518563449852033142546417290903586),(425,109415461453000495118254187),(430,117661570236615),(431,126457663258823),(439,15089945614031377539106),(441,522476934161211417),(442,1094502817254269082),(444,1094495120404390089),(447,972895731106463923),(451,2028466290842674116885172300431366),(455,4280068013498871275549),(456,14161338519),(457,1085497818096558287),(458,17614299378252118969355661541422415882),(459,6775141880085588885621298107613254),(464,119860593524939),(466,128657491853515),(467,208914994790459),(469,950361788171845811),(472,1008919575893114927),(476,1080977169931173935),(479,8744783628215627874498),(482,1085497268139065425),(485,8412710713539151020189),(486,119860593090655),(488,111829881547431942942285874),(489,1040450275608486082),(491,238047958810662),(494,8966144564247370760386),(495,1616854395612758064),(507,109412029908202684592807978),(510,6862837367098044964922),(513,13577312603838504894481),(514,4243233078744483184682),(517,8855495625550381531290),(519,508958438899179552),(523,120960976576539),(524,8412728724089973784721),(525,1094498968963309715),(527,1085496717980590253),(529,1008923428546789520),(531,8966135548799832473746),(533,247616723276773655335487995922),(535,1089990971021205705),(537,1094504467595583690),(538,6937183316948720518830955654995990),(539,133051376902172),(540,1040450275608436886),(541,12470512453668838203410),(546,8966135556498762973388),(547,100949254004974105169363023),(552,981902380739747986),(553,1089988771796639890),(554,1089990970819895442),(555,1089990970954113170),(556,100066027577372),(559,123155772080189),(562,1058448728716075162),(564,15201558319750625820704),(565,73148498570861901555875986),(567,133605831123122),(568,1310743),(572,534855084113614949259534344336),(573,13577312603838975057999),(574,1228827),(579,8412557572458780418214),(580,175932665749533),(582,120410953179319),(583,1094503917571096746),(586,133605428519059),(615,702645114417455128),(616,1080947483117223969),(618,123159866687693),(619,133605160050835),(625,4280153591239116521520),(626,119861197070426),(627,113652604356377329243979824),(641,990912328638873675),(651,71032804604059206840533146),(656,1711427238203187229),(661,2150183021712667094620374800023562),(665,123160135155868),(666,34155954681116278529400854),(668,1058469622188712090),(669,63778184716348),(670,1099011915513651410),(671,12765628834750780792858),(672,12618090910408166268998),(679,120409073909910),(685,14429667382),(698,194620672491619),(699,194621209362531),(700,194621209395299),(702,51681006387232),(703,16242229475),(704,16242262243),(715,1441182120482701329),(717,238048025772061),(722,1080990919330029743),(730,128104380104841),(731,436900847076114464),(736,13282160193960348811304),(740,131957033337000),(742,842272098311438490),(743,1540282755446235158),(744,175924612169745),(745,12282175521),(762,113812742348895),(766,8855495625552529318035),(767,102265050865722),(770,3514715),(771,131957301805228),(773,1008925627770929289),(781,6862891420739671687193),(782,106664910217367),(783,1612345298024587305),(785,1053968771273375951),(788,12215058489),(789,93696068076206599713513494),(793,508958438966288416),(795,423371354281492506),(798,13087727702),(806,1026919682631098536),(814,100065222270992),(827,1080990919330308294),(828,3539038),(831,102815075901590),(832,126458200187082),(833,14315123789751604543522),(834,963869287847886934),(835,122407096840672632358789126),(836,15089733908562725388294),(837,15089887040847405711394),(838,423388948615282714),(839,1896072624640409638),(841,2810167),(842,3547451),(843,279806791112572900514021892156),(844,68917073748282960456048834),(845,3547417),(846,108202698242195238399959087),(848,3514653),(849,11812593707),(851,2271889873848535090615370251567138),(852,14647165183078376472610),(854,14315123807345938333762),(855,71032804572534009448906897),(856,11806735941475158581280),(857,3186983),(858,981863890114289680),(860,3186987),(861,10537353361),(862,131951865233469),(863,4169229903825853562918),(864,1053962165746786371),(866,3481903),(867,3547439),(868,968374537145229369),(869,806196014372839450),(870,113647513365766309310562358),(871,12986944728738331623453),(872,3187015),(874,15100747926),(876,3449143),(878,3449175),(879,1441184320109936669),(880,12987016787981905813536),(881,100949475365906288218857546),(882,1878064824006098994),(883,423364756406353958),(884,11437499272096421175334),(885,109962371203209),(886,1196099),(892,3547457),(893,3252585),(896,4243016879569727856662),(897,8560329705972183711912),(898,1094477525197996179),(899,15052993570294320398402),(900,3318091),(903,3318099),(904,25233760344),(905,981897978128883728),(906,14942313105852063088706),(907,1196133),(908,15571148995),(909,1441214007192518697),(911,1657386792259280973),(912,3514703),(913,8412728729037172129949),(914,15436234854),(916,16241541234),(918,16107323504),(920,1040456872678252694),(922,1040450275608510671),(923,1612350795918622790),(925,2842945),(926,128655344132262),(927,16443482301),(929,118211795427475),(930,1044962122311065775),(931,10470178844),(932,15704670314),(934,7708107965168621571774659590324258),(936,1558298803491651610),(937,1876114),(938,1080983771161690207),(939,15705358563),(942,17833685152318268350078998),(943,134156727279763),(944,282280555164959807612756787240),(945,8929061901822569136274),(946,2941275),(948,1085496717980852429),(949,14942313108601580388418),(951,11806997156850347401248),(952,3383659),(953,3416427),(955,3481963),(957,810742502202146832),(958,508958438630744096),(959,4243174508307478405146),(960,1693410641006223415),(961,51681006321696),(963,13208332681419566997542),(965,1080992567254687822),(968,819754099772031033),(969,73448811005867911578877978),(970,203417369329714),(971,3449203),(972,522479686430556254),(974,29319698112943136233275424),(975,53332421574688),(976,4243215057748501389391),(978,569520428081687583222958457026),(980,810742502202245148),(981,1657386792527913008),(984,14905419600110645796898),(986,1080962878159519856),(988,29319845736440270149648410),(990,259998541189180248672323338274),(991,981897978934190108),(992,1089990970416472159),(993,120410617757883),(994,1053945129088696474),(998,9003105611335123452051),(999,102816485294234),(1000,594281948618326315722548363296),(1005,927827291655487521),(1016,10201743384),(1017,111829881506892948957519927),(1033,53332421566496),(1049,203417369460818),(1050,175925820325920),(1052,12215009334),(1054,12483444794),(1057,508965588073840688),(1058,436900844861259805),(1060,13825622094),(1062,87971266240659),(1064,14630928474),(1066,206715904393272),(1068,1310747),(1069,539769061058762446553242501160),(1071,4169401061505166147616),(1075,133605831188693),(1077,279807395206457740615961870370),(1079,29319808829438023770046493),(1081,133605831155925),(1082,132502896590993),(1085,1026940026482221263),(1086,1058449279075868826),(1088,1094503917571219669),(1089,10336018579),(1090,14698094739),(1101,126456052441258),(1108,1008923976758140986),(1149,65288783422209257534333078),(1152,1080987070233444441),(1181,16443449529),(1182,175925820260384),(1183,12322934001327489499206),(1184,196819561537571),(1185,51681006338090),(1186,13893189833),(1187,522480785271013458),(1189,1035951067181686880),(1190,1035951069798907993),(1191,51681073496096),(1192,15235211415),(1193,102816283074587),(1194,3449209),(1195,1026919682966642856),(1196,34760196405659836839591968),(1198,1094503917638443206),(1199,3383599),(1200,35062427860563494133235744),(1201,108203104088588605979025455),(1202,35062427860561294573109280),(1204,3383390),(1205,69823804902827260046139414),(1206,522465939246284825),(1207,8892357580805304344770),(1208,436900846807679008),(1209,14429716627),(1210,13960339651),(1211,113647882516860699668856888),(1212,15100993689),(1213,102815075868819),(1214,8855491099955487432747),(1215,57180913598520),(1216,63777983365176),(1217,120960977551507),(1218,3481959),(1219,4243233078744483151910),(1220,522479686094930008),(1221,1080947480969617441),(1222,106664977424544),(1224,8855477612254001168582),(1225,1094495670428688586),(1227,132502896558225),(1228,842273746773524627),(1229,508963389050585136),(1230,1094475876802961555),(1231,73450766883216111613165715),(1232,120410952958099),(1233,129205167055014),(1234,11142297321521979711530),(1235,8855473044873370263623),(1236,1094478076094898346),(1237,1441214006924009504),(1238,8855419025868775497821),(1239,3506270),(1240,1080949679992578107),(1241,1044962122311000233),(1242,1310867),(1243,133603280773267),(1244,68008718955900931669123130),(1245,120960977617043),(1246,13577312593941759467568),(1247,517962339686219808),(1248,133603683426483),(1250,15100780698),(1251,15100723345),(1253,14429905050),(1254,170427993702438),(1255,15101026461),(1256,175925820325936),(1258,871572052945076637018148798496),(1259,1035946125889749142),(1260,508965588745044048),(1261,1094503917571096749),(1263,2214813719),(1264,132502896615594),(1265,132506923163821),(1266,1445688469694529562),(1268,8486488680436113793171),(1269,14429716633),(1270,837753100084912186),(1271,14362493014),(1272,3514721),(1273,2892097),(1274,3481935),(1275,124808999657623),(1276,34156102475772741764710479),(1277,114856808354500720858873916),(1278,3383643),(1279,9003105606939157643476),(1280,102816552280118),(1281,3416379),(1283,15033581664),(1284,102265118744634),(1285,3440734),(1286,120409074057386),(1287,120407261913235),(1288,1842027227269890082),(1291,954875284611940498),(1292,8855495625552529318092),(1293,14765744323),(1294,3383607),(1295,522465939313590304),(1297,1094498968963571890),(1298,3383639),(1299,3088727),(1300,8670987648019868377263),(1301,14497276099),(1302,1040432131183337622),(1303,127008761258150),(1304,3416445),(1305,123157516910649),(1306,133606032556210),(1307,16309330098),(1308,29922832695026112912244742),(1309,29319919527920163138961440),(1310,14698373270),(1311,133055739748507),(1313,981897980947456058),(1314,12550627418),(1315,14430003350),(1316,131956898979986),(1317,1062978718233223343),(1318,8929305122036138049592),(1319,14429905056),(1320,69823878784448976383066262),(1322,1094504467595583658),(1324,127005875372207),(1325,3383631),(1326,51680737886240),(1327,3416411),(1328,1094503917571162290),(1329,127008023118031),(1331,1085494517078286505),(1332,126458200129735),(1333,1094478076094660755),(1334,127005875364010),(1335,8486484121853924925523),(1336,51681073430560),(1337,51680267993117),(1338,1035930179346415677),(1339,1089973374874959933),(1341,8966135536155247419546),(1342,1612350795918393382),(1343,203421664567378),(1344,120410953146518),(1345,8634085096041432768608),(1346,16309330130),(1349,842274297670213779),(1350,3481969),(1352,123159933321309),(1353,131957301846188),(1354,1630361895557636173),(1355,599228873071779499056403030041),(1356,11745411121),(1357,3383667),(1358,14698602679),(1359,86321998798998),(1360,118208037339289),(1361,12416630957),(1363,522468138336845856),(1365,3121515),(1366,1441248099434954784),(1367,13020618898),(1369,103366643761203),(1373,102816753819802),(1376,102816149790893),(1377,14698373280),(1378,1040450275608486038),(1379,2213875028714173235226),(1380,2213875032012842336282),(1381,1040432681274695830),(1382,2028448957264014187361744988487686),(1383,67707778953249512037220502),(1384,8265109735504090431638),(1385,69521204589670402503540930),(1386,102816283836477),(1387,8670987630975894544538),(1388,123160000421984),(1391,175929444229161),(1392,120960977617083),(1393,508963389050650680),(1394,73148498426729119146492050),(1395,13020553362),(1396,1062978719844098255),(1397,14429667475),(1398,1261591),(1399,12282183827),(1400,13208332681418425950255),(1401,1094493471136465043),(1403,8523422702080295076047),(1404,8265123232005697019962),(1405,1693415589211209784),(1406,11745411115),(1407,129205167063215),(1408,972895730301067417),(1409,14698569875),(1410,13651108582383788974135),(1411,208914927550524),(1412,828762948898070675),(1413,11745444009),(1414,11585073225236054728730),(1415,16309043346),(1416,8966198612941531087050),(1417,14429937847),(1418,12550611091),(1419,100616455323795),(1420,968389381022212249),(1421,14698438810),(1422,72544035363779070491222048),(1423,8670987648569691291822),(1424,1657386792460804144),(1425,1058466323049865370),(1426,120409006759994),(1427,131953073455153),(1428,131951059410991),(1429,1396207697464320022),(1430,1711429987989159996),(1431,14698430647),(1432,133603012305043),(1433,102816082665626),(1434,127007553347785),(1435,100615380738099),(1437,1094495120404332698),(1439,3449191),(1441,986399381686542483),(1444,8966144560948835467414),(1445,15101304986),(1447,14698070163),(1448,8412728726839155589314),(1450,12416557208),(1451,113259496734767),(1452,12064621030353373036610),(1453,1693417237404647449),(1454,119860593451103),(1455,1914089222441615402),(1456,128108541165735),(1457,123709756686490),(1459,1695939),(1460,1085491219147604166),(1461,1040455773099507878),(1462,1035928531287408787),(1464,1035928531555958934),(1465,125908712800351),(1467,119860593049695),(1468,8892357587952331268290),(1469,981897980679020598),(1470,981897978665754648),(1471,11806997173349464801377),(1472,119861130412127),(1473,125908444364895),(1474,127007083249801),(1475,117661569794143),(1476,1094477526070542490),(1477,522479686363365468),(1480,963883579619401744),(1481,963883581632667694),(1482,1080981572138434655),(1483,1094503917571063974),(1484,1094503917638443174),(1485,102816753819818),(1486,12282159128),(1488,127008760971335),(1489,15100756113),(1490,12282232985),(1491,10537353369),(1493,1094495120471548054),(1494,15101255833),(1495,1094498968963555482),(1496,123707608735891),(1498,927841588460568623),(1499,238048294404128),(1500,131952805019697),(1501,120410617782426),(1502,1094498968359362743),(1503,7600761199081552584785),(1504,63228227551288),(1505,436900847076180000),(1506,963872585039945786),(1507,481935743771099215),(1508,53332421525578),(1509,127007620407462),(1511,175925618802717),(1512,120409141239986),(1513,601710194387062244390360170690),(1514,8670992152169519997106),(1515,1630365194696540234),(1516,109412682498185),(1517,1058470170803519662),(1518,103366643761299),(1519,8966203116541158547657),(1520,508960090381549647),(1521,123155704971322),(1522,8855401009271242760281),(1523,3407966),(1524,13960339531),(1525,206715166064665),(1526,114856808282388700995469372),(1527,10268885137),(1528,7895909108658951888924),(1529,1657421977235578960),(1530,202317723697193),(1531,1099011914909311159),(1532,120408805474451),(1534,12550668445),(1535,8855473063565537771576),(1536,14698152093),(1537,11745443879),(1538,14429659281),(1539,133605831114962),(1540,84672664223889),(1541,1085494518957400233),(1542,128657693171867),(1543,8929066404872709161106),(1545,436900846807285789),(1546,16443408553),(1547,3121246),(1548,63778922938460),(1549,14429642776),(1550,226507180834876),(1552,226503153811488),(1553,423370803787333661),(1556,10335993889),(1557,12282175633),(1558,3473502),(1559,1094478076094898330),(1560,3514711),(1561,118761685926041),(1562,1261601),(1563,10738647067),(1565,118761685459027),(1566,8966176092744169717970),(1567,12766097270135124099163),(1568,3547447),(1569,423369154989801494),(1571,1228833),(1572,10537345171),(1573,423371354281426970),(1576,103366643605651),(1577,526977238139502632),(1578,106664910217370),(1580,1950088878576943126),(1581,3468402267055859392541),(1582,73148646149317541103878290),(1583,12618662935181008764995),(1585,12618090910408166268950),(1586,1896072624640639014),(1587,1094493471136735379),(1588,70126220951341723301773506),(1589,1067478468093370536),(1591,1085496717980950733),(1595,101167351947411),(1596,981886983817895994),(1598,129207314809039),(1601,118210050654355),(1602,73148277209900574065803324),(1603,1085481323207401670),(1604,6937153602757642903437406078885910),(1605,96768767647783),(1606,972895730301157543),(1607,12282159190),(1608,1540348726613663766),(1609,1914091971220881482),(1610,14698602643),(1611,702645111263797276),(1612,2176963526166969524246),(1614,106665178751155),(1616,981868288160776281),(1617,123159731953760),(1618,8412701699742960730266),(1620,13020586135),(1621,873801694353506455),(1622,1040455773166624934),(1623,1035945572240769113),(1625,927843787483856943),(1626,1089992620221554834),(1629,1085468127255675049),(1630,118208238690451),(1631,1053962723422486682),(1632,14429937811),(1633,120410953179307),(1634,14429905042),(1636,120409141239978),(1638,119857237205085),(1639,133054732345422),(1642,1058470170803527855),(1643,121510666248348),(1644,1008892088639234076),(1645,133605831188690),(1646,990912328639144093),(1647,8265105214309727010905),(1648,1094503917571219657),(1649,170435509936178),(1650,72544072590563283458965672),(1651,594282251772298576948570202283),(1652,1094498966547349654),(1653,436900844592824345),(1655,963870386016690230),(1656,131957033410728),(1657,83572682334295),(1658,123155503587415),(1659,123159664853081),(1660,1080981022584717456),(1661,120409543729307),(1662,7896134288640320413774),(1664,972895727415115923),(1665,15637799081),(1666,118210520539287),(1667,1080990919329906854),(1668,11208376398),(1669,1008921775722152029),(1670,109412682432649),(1671,1026919683100868776),(1673,8707921672962785788108),(1675,133605830852786),(1676,1058469622188728465),(1677,120406858768467),(1678,13208386729564038815782),(1679,8670996655768946098330),(1680,7600761199081552486428),(1683,14161199251),(1684,119860794867915),(1686,100616052646035),(1687,133602945056915),(1688,100616052621465),(1689,8707921672960638042284),(1690,106664977424530),(1691,106664910250135),(1692,1080993118353195178),(1693,1089997561312190569),(1694,1053968764226060393),(1695,8412589094907057373352),(1696,14698340499),(1697,10201743417),(1699,13355924648408021327914),(1700,1360149213027319846),(1701,837753100084658209),(1702,133603213631634),(1703,13651113095330339184727),(1704,68917073748281861346967709),(1706,16242221173),(1707,1089970077414260853),(1708,124806650757288),(1709,8412557571359201657000),(1710,1026919682631073959),(1713,1693417239149862968),(1714,1099011914909573335),(1715,1711429987989159965),(1716,2292159898610742275262896285294626),(1717,1080993118353236138),(1719,1630365194696540202),(1720,968375087236792467),(1721,824245053807550609),(1723,63228227584060),(1724,62476068841212464937440357968072998946),(1725,1040449723772100783),(1726,11437499272096421175318),(1727,8264979098121628237856),(1728,1008926173768597597),(1730,1035926881885814886),(1732,842273746370928793),(1733,1094494020557021362),(1736,1441214007192444960),(1737,8892393620597305114769),(1738,8929174493463661822102),(1739,106664977424535),(1740,10738671763),(1741,1990851),(1742,118761685672083),(1744,1966177),(1745,13892968594),(1746,873801694353744026),(1747,12550627356),(1754,100615851294873),(1756,423369154452783121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577099 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14041ed85f50209 0xc34056803b01be 0x109a01dc01d00fa 0x1f619583290012) (w 0x3a42a282b90319 0x2e02047c033001e 0x13c00e856701c6 0x2a6c2158794815b)) (q (w 0x23426285890a3e 0x2a5c1b9861b0dde 0x1efc0868bcf0e02 0x8fc3e082b90072) (w 0x290c14d8b7b015e 0x106408b8712811b 0x13c25684c7137e 0x2d745b98b81003a))) (q (q (w 0x38e14d8b7b0572 0xf0456380c300d5 0x33e42128117044a 0x1d545be801d0e26) (w 0x1ae02781250cf6 0x33c6ce808300f5 0x106407e83cd0882 0x19ec071842f00d6)) (q (w 0x7402782f3011a 0x2d745b98b810076 0x2df405680af047e 0x290c14d8b7b061a) (w 0xe7454283dc80d7 0x286c02789930892 0x2bec476407b8076 0x19ec31f8b950af6)))) (q (q (q (w 0x1bcc11a864712aa 0x4345e78c9912da 0x2442a2803b009e 0x20e25b80330572) (w 0x13c046c0d31389 0x2bc0418240815f 0x1ec0078545114e 0x1ec01a830d00d6)) (q (w 0x3f2041c06b061a 0x13c33d856d1342 0x2be01d8a1b003a 0x20c186806b011e) (w 0x20c05780348107 0x2b0a035c30d00d6 0x20e00e804f0ac6 0x8944ae82790309))) (q (q (w 0x2e441bd8371022e 0x2de420c8341172a 0x13fc5c180350886 0x2c6c29c808300f6) (w 0x7402780ad01be 0x2dda03dc03b00d6 0x13c5c0856d1906 0x2e4a047c06b003a)) (q (w 0x8d417581c90082 0x12dc54d88e30f2a 0xbfc2448a1f0dde 0x49409582411722) (w 0xae401d804f0216 0x3a456186490066 0x13fc21480af006a 0x1ec04780df0106))))) (q (q (q (q (w 0x26d407e403380d6 0x104401d856d16ce 0xce019801d009e 0x2e0201ac98301f9) (w 0xca035c03303de 0x283c5c3807b83de 0x1ac019804f0252 0x1ae03d800e8067)) (q (w 0xcac2c686990069 0x1ac01c839f1432 0x13c01984070822 0x133a00ec03b003a) (w 0x43440c40338472 0x2fb448640358fee 0xee15a83128073 0x1f9a027c2f30fa2))) (q (q (w 0x434411406b823a 0xb54596407b9002 0x18143d685d90a7e 0x30b44d789690eee) (w 0x202a041c01d0be6 0xbcc01c408f8236 0x27c5048102815b 0x1e4a057c10b1a96)) (q (w 0x14da071c01d0d96 0x2f4c2bd83c310ce 0x61600e878281d3 0x63619a83370a61) (w 0x24620e7c12113d5 0x18a42be406b80d6 0x4844e581d3803a 0x293c0e941dd81de)))) (q (q (q (w 0x74e29981dd13d6 0x74a0e7c1cf0a65 0x27c31441d38cf6 0x45c3ef41dd8206) (w 0x281a040c0811006 0x38c42841ef8236 0xbcc0e98c350186 0x11120e9c4d70a0e)) (q (w 0x7d65e9857b0786 0x27ea10dc57119b5 0xbcc071423985e6 0x20e1c680828483) (w 0x1e0c5938d7b009d 0x19e437c88350556 0x772027c01d059e 0x20d4027812b149e))) (q (q (w 0x90406186790df2 0x13e00e850703a6 0x20e41780831059 0x9040618c35009d) (w 0x2a14080404f8a0e 0x77600e86968203 0xbcc39183630e99 0x24944308923126a)) (q (w 0x8e4041831f071a 0x297c51880c709d6 0x19e45f382410df2 0x301c214801d0a0e) (w 0x74c027875710ce 0x20e1608834809f 0x13c056cc170159 0x13e00e81d30a0e)))))) (q (q (q (q (q (w 0x218449a80cd0e99 0x90633a85891232 0x10a448d8c3316fd 0x19d41208bc70be6) (w 0x27c411c86c105e6 0x2f9c4d786f91462 0x141c00e82cf0cf2 0x74c283804f015a)) (q (w 0x31c071404f803a 0x195c4ec40ad85f2 0x741f88be11716 0x30f461f8b108473) (w 0x30c5a54241803a 0x98628382f301c6 0xb3c48d8aa116fd 0xa6e423839484f3))) (q (q (w 0x245c42e80cd01ed 0x22540b78a7c85ab 0x52c06683470d0e 0xb542d9894101ee) (w 0x10a4275831f0536 0x32c06189cb15a6 0x17e42fd86510b12 0x30c13c8adf003a)) (q (w 0x1be407186750ce6 0x2f9c5188a5f0cf2 0x282c59f89af13e2 0x6340fa82f3003a) (w 0x74c28382610a66 0xa52066c04f0b96 0xe5a071c2b702ce 0x52c4858709068e)))) (q (q (q (w 0x17c42fd865117a6 0x19d4339832d07de 0x28c43908adf0e9a 0x19e45f389af0df2) (w 0x241c46185cb0a0e 0x7417988e5109e 0x3340e9804f121e 0x136a066c55f009f)) (q (w 0x3340c68473039e 0x42c527404f809e 0x23941f8890e819b 0x74e1c68bd681ef) (w 0x2462130c5b302c9 0x864188408f811e 0xa6e1ac817e84f3 0x1f6c5f08115105d))) (q (q (w 0x262a16ac01d1786 0x366c027430d87e2 0xcb633d8532809f 0x1dc4603857103a5) (w 0x1740ee87ad0852 0x22d440c88b705fe 0x18a44a7405d914e 0x4343f8432f803a)) (q (w 0xd866418747068f 0xcbc08282ff1b4d 0xcb402e832f949e 0x14cc2b28507009e) (w 0x174299856506c2 0x176283804f065a 0x27ea1b8c5650a65 0x1721b9c01d182e))))) (q (q (q (q (w 0x359a02ec533175a 0x206445b81d31556 0xcba1bdc8a7116a 0x30cc1b0432f975a) (w 0x15c41bd8371065e 0x1742368867098e 0x14cc0278507065a 0x19e415a859a80bb)) (q (w 0x2064527801d1112 0x27c1af8242865f 0x14cc66b832f006a 0x11b43d24243809e) (w 0x3a41b88242865f 0x50c2f6424380ba 0x14dc1e183b71906 0x174074832f0486))) (q (q (w 0x1761b88cd70a66 0x90e0868bad1001 0x141c1968c170071 0x7402e882305fe) (w 0x3ec12186328073 0x14dc1e183b71496 0x3a433d832f121e 0x22ac41182ff0072)) (q (w 0x14cc66b804f00ba 0xba441e4039803a 0x136a02ec4d70286 0x48402e818d08e6) (w 0x19ec07780f1009e 0x70c687405d8072 0xfc00240e9849e 0x27f4275853f004e)))) (q (q (q (w 0xe341f985570e96 0x26d40a14005803a 0x39400287d310ea 0x22b428388a31076) (w 0x1f4a002c8b50cf6 0x352c08e803f980a 0x17445388ad000a 0x1602780390cf6)) (q (w 0x39617480e905cd 0x5f415480a71a99 0x2ff400240e984aa 0x22aa002c03900ba) (w 0xe4027800517fa 0x12b461d400580ba 0x22d46bf8bc3178e 0x141c00e88ad114e))) (q (q (w 0x2ff2077c04f0cf6 0x3be01c80ef00ba 0x26a461780d50285 0x1bbc136885a81ab) (w 0x12e425f83e91462 0x2f9c4b482130422 0x224c52e8bc30b6e 0x21e44558b13003a)) (q (w 0x3bc472867b120a 0x16002804f0a0e 0x19ec5fe80af1159 0xe402e8005009e) (w 0x1760688aa0800b 0x74c3378bf518a5 0x27f454687770f5a 0x77427582fd0e82))))))) (q (q (q (q (q (q (w 0x3be00e85f3071a 0x14b42978d510201 0x1eb4113847a81f7 0x1de43b889f10f0a) (w 0x77600e83f10be6 0x22b40ee821b03a5 0x22dc077842901f6 0x141c45888a7116a)) (q (w 0x297c12541dd8b2a 0xdcc1768be705ce 0x254c3a6421b803a 0x297c51886ef09da) (w 0x248c49a8be712d2 0x86c5e388d710c2 0x163431d872306c6 0x89e00e84290a0e))) (q (q (w 0x8d451786d919c5 0x223c10d87231416 0x86e00e850711d6 0x1c8c1ac8c8d145d) (w 0x3bc49442438abe 0x86c12180ef924a 0x157c0808429044e 0x14b42ca850701d2)) (q (w 0x89c07d40e98a5e 0xa6c39141018b1a 0x86c077810101d2 0x301c21485950a0e) (w 0x352074c52d0202 0x4040748bf70e7e 0xe400281dd0cfa 0x306c08140d5809e)))) (q (q (q (w 0x113442840e98236 0x2412077c90901f6 0x243428380ef0472 0xe406a88e5121e) (w 0x2f1c45a40d5800a 0x10a44e78507114e 0x3543ab8867180e 0x19f2077c039009e)) (q (w 0x3282077c0ef000a 0x273c48289f900ba 0x2434487890b0b66 0x141c07788e51156) (w 0x3540028039009e 0x2bc0e78d7e800b 0x13c45680390a0e 0x1c1a06ac67b015f))) (q (q (w 0x16cc3d5836f0e3e 0x22cc137864f0cd2 0x1e6c120874d12ee 0x297c51886ef0f0a) (w 0x222415a8be712d2 0x228c457883b1162 0x3f2077c01d116e 0x1c8c1b180ef18ce)) (q (w 0x141c296852f1aa2 0x35400288b10072 0x2be057804f114e 0xe406ac56517f9) (w 0x11b42398ad281df 0xe406a80ae81f7 0x2b4c2268b0e81ab 0x40402e84da8203))))) (q (q (q (q (w 0x634057803901f6 0x2be00280d503ea 0x4240a180f118a1 0x22aa06ac0d1020a) (w 0x3be057804f01de 0xf0c1db80d50bd9 0x6340fa80fb0a62 0x22ac002803901de)) (q (w 0x246a002c0af009e 0x1a3201cc82f022a 0x366c002404f803a 0x2be00e8960800b) (w 0x156206ac01d0921 0x742aa40ef803a 0x40600e84ee81f7 0x155a0c6c01d09d5))) (q (q (w 0x742a941cf803a 0x7d600e849683bb 0x124a10dc01d0931 0x742784227803a) (w 0x90600e83d88473 0x2f0a121c01d14e5 0x7451d424b803a 0xa6e00e8bc084db)) (q (w 0x25a2196c01d1885 0x741c7432f803a 0xdc600e898086b3 0x19e21b9c01d0f31) (w 0x74505437b803a 0xe3e00e8be68717 0x30b21cac01d135d 0x7416e4397803a)))) (q (q (q (w 0x5c600e817085bb 0x17a0c5c01d0315 0x74006405f803a 0x5e00e8016801b) (w 0x250a1d1c01d12e1 0x7462d43b5803a 0xef600e89d8876f 0x251a1e0c01d130d)) (q (w 0x744b243c3803a 0xf3600e8cea878f 0x16da1ecc01d1845 0x744c443db803a) (w 0x100600e8c1887bb 0x18da203c01d1aed 0x7407f4411803a 0x106600e8a5c81ff))) (q (q (w 0x7ca009c01d0025 0x7415841f3803a 0x107600e88428563 0x29c2207c01d081d) (w 0x742024425803a 0x10ae00e86e6880b 0x312a133c01d04cd 0x742e7442f803a)) (q (w 0x111600e89d48883 0x1df2236c01d1089 0x743194473803a 0x120600e877e88f7) (w 0x2b8a241c01d1499 0x746424489803a 0x124e00e8c888923 0x1b3a24bc01d17fd)))))) (q (q (q (q (q (w 0x7407c4499803a 0x126e00e897e81f3 0x324224fc01d1825 0x744ac44a5803a) (w 0x18e00e80628993 0x10d2267c01d1b71 0x740794435803a 0x134e00e885e81e7)) (q (w 0x8e200ec01d1335 0x18141ca44d98186 0x1386104800c89bf 0x30c40fa44eb8082) (w 0x13be105800c89db 0x2bca07fc0c701fd 0x130438344f18136 0x27cc07744bb8976))) (q (q (w 0x83c52c800c8983 0x73a279c3151b22 0xc0a27ac3e90a16 0x48c081430381b2) (w 0x33c39444f781a2 0x25c39444fd8206 0xe544f881dc8a3b 0x1eb43a645238962)) (q (w 0xbcc1bd832f0df2 0x9c613885208a4b 0xe3a290c67b1271 0xbcc217452d9462) (w 0xd3e197834e8a5f 0x14c608589b50e51 0xe82260c3f10981 0xe04012453387c6)))) (q (q (q (w 0x14e60db82dc8a6f 0x36422a1c06f0e51 0x49433f454585fe 0xa9412981408a8f) (w 0x72444d4553854e 0x155e0be85ae8aab 0x16ac68186211a0d 0x15763248b5a8ab3)) (q (w 0x102e2f486030815 0x8e2027c431009d 0x278c69f455f8862 0x158e38c8c688ac3) (w 0x30822b2c0090015 0x10c410d4569865e 0x22b436f88248ad7 0x15f63cb838a8adb))) (q (q (w 0x18522cdc1c91559 0x2a344de45a1844a 0x2b22dbc3970ad2 0x89420c40ad8a2a) (w 0x171e372838e8b7f 0xe5a2e7cbb706f5 0x143407d45ed96be 0x180e3bb83968beb)) (q (w 0x18462f9832f1839 0x27ba0f8c1f115fd 0x1434370461b962a 0x97603c825c8c67) (w 0xa5417d80610489 0x1be462083130522 0x15a41bd8223043e 0x100e11284028c6f))))) (q (q (q (q (w 0x338a0c8c1910d4d 0x1c841ca4639846a 0x17b61c685ec8cab 0xf6a32bc1cd05c9) (w 0xe3411c46598a1a 0x224c447889d0862 0x199e29686748cb7 0x1c1a223c655088d)) (q (w 0x11921f5c3ef07d6 0x146c1ed46559952 0x19e608883d88ceb 0xe521acc64906b1) (w 0x19fe1a484ed89da 0x199a343c2250309 0x1924200466785e6 0x1ed413e82a48d1b))) (q (q (w 0x7b40bb89291ab6 0x7b446e8da483db 0xa9e15381ed81da 0xa9c12381ed090d) (w 0x7b60f682a91252 0x7b414e8929090d 0xa7430e8b9a853b 0x365a14ec1ed11ba)) (q (w 0x7b614e81ed11ba 0x35414ecc310729 0x121e30185dc854f 0xdea1d9c3b30021) (w 0x1924318460398b2 0x15b417889e48d23 0x1a6611f82dc8d2f 0x7d410d845b0875)))) (q (q (q (w 0x116e63e88a68877 0x36c353cc510211 0xb0c12382a48d57 0x83c10c84ee8d6f) (w 0x1b2e632838a8d83 0x814367c2291a1d 0xe8a102c2471976 0x22f2123c4b30236)) (q (w 0x2a0c48b46d387ca 0x1b8625987c68daf 0x1b741258d1b044d 0xd242b546e58716) (w 0x15620a80548ad7 0xf6a373cbe51235 0x143447246f18a1e 0x1bf62968b2c8deb))) (q (q (w 0x22f237fc1c90bd1 0x2aec326470192ea 0x2440fa47098332 0x1c365b38d368e17) (w 0x353457780db1a99 0x46608c83a28e27 0x28d2391c985072d 0x2e240f387091ab2)) (q (w 0x9f613e819904aa 0x50c0a383291779 0xaa413e8c2e8e4f 0x5e213ec255054a) (w 0x12c407d41798456 0x1cfe2c88c6a8e57 0x2c22206c40d1669 0x33c6b942c38586)))))))) (q (q (q (q (q (q (q (w 0x1db65158c8c8eab 0x1bfa30dcc050c35 0x42c1b041f183e2 0x57e0af8d3e86c3) (w 0x64209dc13b0a55 0x72420541918b0e 0x14ae09481048817 0x2ba3bac0d3153d)) (q (w 0xae405747798962 0xd6c57b876c8efb 0xefc1f0476d995a 0x18b46a343bf928a) (w 0x191c1b8462d8472 0xe8c33a8bf08eff 0x126624c87468f07 0x1e361d18bbf0495))) (q (q (w 0x1fda3c7c4b30f39 0x8942db47938582 0x1e6615a88888b6f 0xe523cec2b5113d) (w 0xad441a47a393e2 0x6ae0d5835e8f4b 0x6422ffc2f30bfd 0x8ac36747af8f7a)) (q (w 0x140465a85048d9f 0x179c39f85ee8a03 0x1ece4d388f08e7f 0xc3607d830d03b9) (w 0x19c41281110fbd 0x1ede1f888b68f6b 0x32a403781470c89 0x1eee22484a709fe)))) (q (q (q (w 0x3ec07783ed03c1 0xb40ea813a83c3 0x2d209dc2d905ae 0x31041bd40b586d6) (w 0x1b3667786cc8f7f 0x1cda3e0c4df0a7d 0x2f23e5c3490ae6 0x10ba13fc0c104fe)) (q (w 0xd2c21d47d1836e 0x10ee1fa85a08697 0x243447a87cb1215 0x1f6e178842e8b43) (w 0x143c04247e1818e 0x21612583a31a42 0x1fb23ffc0910cfd 0xebc2ea48438582))) (q (q (w 0x1bc51643a98752 0x15ec0d843af84ae 0x11bc439837e8bab 0x27421bfc43f0666) (w 0xac421586ef0512 0xa2617981b7065e 0x21163f681151005 0x211408d810d1049)) (q (w 0x212e25883a2908f 0x2fbc43a80970285 0xbac0e3870890b7 0x217e4e084648e13) (w 0x8dc24d848b0529 0x26142cf85790eb6 0x8de1bd8c41072e 0xd022bcc1a90b69))))) (q (q (q (q (w 0x148a2dac88119c2 0xfcc08c45238a1a 0x30c11a85388233 0x24ac6a788f88a73) (w 0x21862c58585120e 0x24da431c4b101a9 0x15a2433c9331642 0x83c215486d964e)) (q (w 0x246a43bc1ad10e7 0x39a43cc8ad081e 0x2b7c6bc40e799ee 0x83c560487f8ce2) (w 0x1dbc18b85ff001a 0x28c3a3476f8626 0x224608d8b9c9103 0x42c08d8d311089))) (q (q (w 0x23a61f1881e91c7 0x9de232827710f9 0x86a477c2190ad1 0x112468548f5853a) (w 0x86427048f9999a 0x173a47ec41d041e 0xaac2e748ff8bfe 0x113c5d78c069207)) (q (w 0xd1422c49238362 0x6c4084492d8556 0x11642e7492f80e6 0x1c40d88c290bfe) (w 0x24bc322825904ae 0x69c683492f8e8e 0x11d430541a78b56 0x167223ac09b0ebe)))) (q (q (q (w 0x20ac2d983430e46 0x128c23a84aa8c17 0xe0c0d485c888eb 0x12ac04d85369287) (w 0x66c0318182928b 0x8c3a186ae8307 0xd7e1bb8bd906be 0xd7e1af89450945)) (q (w 0x364a23ac44d08e9 0x5d6497841502ea 0x25bc1a086010c49 0x6ac0ba80210e86) (w 0x6840d4847506ee 0x1d1c226835f034a 0x36842a4881d1052 0x860c1892f0eae))) (q (q (w 0x1d461488f90495 0x11641b886470c82 0x1524253899f095a 0x33643bf4175889a) (w 0x29c04d875f08b2 0x843a3847502ea 0x294441140218a92 0x1ddc32081d300ea)) (q (w 0x11641b883970c8e 0x294253899f095a 0x15ec1ad882d103e 0x20bc49785711052) (w 0x24bc2b8860b089a 0x84412867b105e 0x1d7c60a853682eb 0x128c25584cd098e)))))) (q (q (q (q (q (w 0x20943a3844d02ea 0x30c61440218042 0x17fc0db883505b6 0x191c3af87cd1032) (w 0xe3c1b886ef1406 0x1d1c4168815065e 0x208433d88250962 0x34342d641758042)) (q (w 0x265c10585790456 0x696497857b02ea 0x8c243804d17d1 0x82c10681a1035a) (w 0x191c1768610809b 0x6dc40c87cd17ba 0x20544168747035a 0xd740268d6f0353))) (q (q (w 0x16b41cb83770eee 0x15c40d2882f1286 0x24bc2bd882d0042 0x33643ff881e809b) (w 0x12c09383e30fda 0x82c40a404b938e 0x1f2401184cf0342 0x20844da810b0096)) (q (w 0x840268a691056 0x8e3a38d2f102e 0x1e9c34d8c35016d 0x191c3f684b716b6) (w 0x22c037875f012e 0x84410801b0046 0x19ec412401b8e8e 0x358c331882f0962)))) (q (q (q (w 0x369c17540239042 0x5ac439404b84b2 0x7242f088150c4a 0xdf433e804b035a) (w 0x24bc3ab882b0706 0x209403188170e8e 0x1fb2025c01b170a 0x173c0488067003e)) (q (w 0x12c2ff88e90cfe 0x20942588063102e 0x2e14415837d06ee 0x7e01088210036) (w 0x173c283810b0add 0x209c40c85ff0a4a 0x19ec417881b1022 0x12dc5d887ec8097))) (q (q (w 0x19ec417804b0912 0x7c1b1837d0702 0x208400d8b851056 0x1b2a00dc7470042) (w 0x24bc2b8801f8b66 0x12e33d882f02c2 0x175c0d680db05d5 0x9642b883970eee)) (q (w 0x15ec41685f30e8e 0x24bc00d804b1056 0x6a2025c67b105e 0x20540c086bf0af6) (w 0x6c0cd8161125e 0x12c40c867b105e 0xa5404a823c809b 0x1bbc36c8adf0522))))) (q (q (q (q (w 0xcbc1c581b30376 0x5f441688170026 0x15c440d88270af6 0x4e0b08821125e) (w 0x134009801f1055 0x19ec417804b1032 0x584010892f0ae2 0x349c32040138036)) (q (w 0x191c148875f046a 0x5841c583710db2 0x205c01088210962 0x4c412818302fa) (w 0x352200fc7470036 0xe5c41786c50352 0x15ec00f881502ea 0x58400988250306))) (q (q (w 0x1162009c92f0036 0x4c1558843133a 0x6b447e40138e8e 0xdc4230866e8037) (w 0xc4450887070c9e 0x7e19787ad0dde 0x210c22c899d0e8d 0x16f400f40218556)) (q (w 0x7e19787850c26 0x193c328836b1ad1 0x7c30783730936 0x2044413801b0752) (w 0xe5c3bb85d71036 0x1e140108bf50be6 0x24bc2b885f3065e 0x16cc36086128037)))) (q (q (q (w 0x21ac334871a8097 0x118c1b386510096 0x206c40884891ac6 0xcbc3cd87850dde) (w 0x1cdc2cf81610042 0x20ac2d9838b167e 0x15c400d882d0af6 0x13c4007401b925e)) (q (w 0x12e25684b1192e 0x238c41086470ef1 0x1cc4fb875f1a16 0x95c4978a2d075e) (w 0x209403180210e8e 0x13600d882f0cf6 0x1f3403b8c2911fd 0x22041b886470c82))) (q (q (w 0x12c2bd8021009a 0x24bc3a3806304ae 0x6c417867b104a 0x2ec6c580bc8043) (w 0x1fb403a806d00ee 0x42c08d8c290e8e 0x20bc33d88250026 0xc42ff40138036)) (q (w 0x2bc50f85071522 0x12c03b86410c8e 0x8422c867b104a 0x20b2018c01b105e) (w 0xe142f281ad0bb6 0xbb43b884fb05ca 0x1e6c2838a910cda 0x15c433180af143e))))))) (q (q (q (q (q (q (w 0x116433d8825125e 0x191c00d882f0042 0x2a443dc404d8c82 0x19ec06f88251046) (w 0x10a4061801b105e 0x4c018874680db 0x173c56a88fe8063 0x4c0108459015f)) (q (w 0x17fc56440318062 0x92c54880df1032 0x8422c81090186 0x18ec09682350026) (w 0x19ec412892f0062 0x32a2009c01b105e 0x11a2018c013103a 0x2de39c8a250df2))) (q (q (w 0x17fc173806d0099 0x2082026c03105da 0x2a4405b8449044e 0x10a4009808b0cf6) (w 0x13450f86470c82 0x6c417802108b2 0x1bdc4f880fb0062 0x19ec412804d0626)) (q (w 0x6c417802108b2 0x1d1c04b87ec8043 0x20bc33d88250236 0x1d1a009c0130036) (w 0x209400980210096 0x4e00d882f0cf6 0x17fa00dc09b0e8d 0x2a9c010c2ed05ce)))) (q (q (q (w 0x1dc21b8a91125a 0x1d1c6ce80130896 0x3c00d812d0a92 0xc625684b1192e) (w 0xaac2538077015d 0x12e6ce8d71014e 0xbb40108c511a01 0x12c22c88ff0b9e)) (q (w 0x23fa010c7471b3a 0x12dc3f684591762 0xc441280211042 0x21ac338404b895a) (w 0x204440c85ff15be 0x13600984371036 0x664155876f0f51 0xc6402689991516))) (q (q (w 0x26419786ef0f5a 0x12d4417804b0586 0x208425b87ed095e 0xc4412867b0042) (w 0x101a010c747095a 0x19ec41285ff0a9a 0xc601080131062 0x1fc40b86c90cc1)) (q (w 0x8d411f823b08c2 0x17fc3ca84070ce2 0x6c2538429086e 0x1e6c256881b1022) (w 0xe2c3cb832f0f5a 0x20bc00988311032 0x1c541a8401b8062 0xaec11d85f90046))))) (q (q (q (q (w 0x2b7c30886710292 0x12bc21b85ff009a 0x20bc00d8821096a 0x1e6c3d687970062) (w 0x209c197838b0dde 0x20c440c881b1022 0x9cc026401b8026 0xcbc1bd86ef0f5a)) (q (w 0x4c21b88311032 0x131433d882f0bfe 0x1fb466c84bd0166 0x6e010801b1086) (w 0x1fb425b8361001d 0x183433840238042 0x25ec3a340318622 0x6c01180210216))) (q (q (w 0x94c0e182ea8037 0xb143a38da70f52 0x220435b881d0aa6 0x266438487c48043) (w 0x8e06d82531516 0x15a2025c8810211 0x8c3a3404d8216 0x8644088290042)) (q (w 0x20c2011c4c11355 0x210c00d80130536 0x31dc3a340218042 0x23fa025c04b0556) (w 0x2204010804b188e 0x8422c829a8043 0x4e00d80131062 0x6e421855d0fd9)))) (q (q (q (w 0x29f2010c1f11a71 0x38c0b3849b0916 0xdec62085b3056e 0x5fc25084268097) (w 0x1fe11287e680db 0x26e3a58a5b0481 0x41a053c40f0e59 0x2daa057c1231a0a)) (q (w 0x49469640b382fa 0x2ee0948d30816f 0x18da05ec67b1159 0x22840b082b5106a) (w 0x34ec44387450b56 0x10741de82190b62 0x172c2c0892b10d2 0x23ca071c37b0df2))) (q (q (w 0xdcc1a9864f07d6 0x864307836f110e 0x24ac46f8869041e 0x82096c3e70be6) (w 0x36c39440218392 0x59e30e82a88293 0x1ca20bac97b0e51 0x23bc4434181941e)) (q (w 0x1eba0c1c2c10236 0x9bc0ed846706da 0x173c2b483710936 0x1e8c07d80ef075a) (w 0xb0408d88df10d2 0x60e40781830986 0xe8c28483ed0e0d 0x27c427a84bb0496)))))) (q (q (q (q (q (w 0xaf42b441a5872a 0x1be41bd41a98426 0x6ee33d891c8357 0x23bc49c41838306) (w 0xb0429888870306 0x23bc2904183901e 0x14820e9c531110e 0x36220edc8870432)) (q (w 0xbfc45c8831025e 0x22840ed8425127a 0xcbc3778183056a 0x13f2097c53103a6) (w 0x74e0c181270a3a 0x6060c181270301 0x22e4418812117f9 0x76e0c182f305fe))) (q (q (w 0x7c63f582170849 0x9ce29881db0849 0x221c0e987eb042e 0x221c0c081f083a7) (w 0x2d20c0c1db0a62 0x127c33a85cf0d42 0x31c0f8c51b072a 0x1fac09381751172)) (q (w 0x6044888273042e 0x21a40ed81d31062 0x2474443892b11be 0x4be0c1812f0a62) (w 0x173a0bacc490e51 0x203c45081818566 0xbb4298851d0146 0x2384394806f1956)))) (q (q (q (w 0x74e15a82948307 0x6120edc2b90529 0x9ce0c188b90a62 0x203a0e9c08b03a5) (w 0x74c45080990106 0x83c10581610e52 0xcbc377853104e6 0x60c45c837b1882)) (q (w 0x29644504099825e 0x9ce25b870a83a7 0x1bc215bc2751459 0x20d445c42bd822a) (w 0xad4298812f0b36 0xd4615a85ce8587 0x5d440743539422 0xe8c33a88310986))) (q (q (w 0x2b2c03141758a62 0xaac09784191142 0x24f445c81830ad2 0xd6e298832f0dde) (w 0x92a1afc17d1331 0x52c18287150972 0x174410e83ff07f2 0xd8e19786ef0632)) (q (w 0x13da1b5c17d00c5 0xa5441888b90116 0x228415a8bcf106a 0x1b64105816106d6) (w 0x1bbc097820f0716 0xd6c1b187eb065e 0x237c495853102ea 0x1cec3a8417590d2))))) (q (q (q (q (w 0x524084435b927a 0xd8e1ab8c868293 0x5220ddc1750375 0x30c29741498306) (w 0x203a1bec10906ef 0x271409488310eba 0xdf40458543020a 0x14c40d681491172)) (q (w 0x8240b08175123a 0x74c097820b025e 0x26344504149825e 0x15a447082ab056a) (w 0x74e0a4820f0a62 0xad40c18acb1141 0x10942b48a770556 0x14c409781d3024a))) (q (q (w 0x5241078175123a 0x19ec07189388293 0x5d60ba891d0a62 0x10646b186510259) (w 0x1e6c3bb80e3056a 0x6ec49c832f072e 0x24dc0a489330a62 0xcbc37782c281c7)) (q (w 0x4b40ba40e381c6 0x1ae411a81bf025b 0x87c1558683054a 0xbcc0c2883515be) (w 0x4bc0fb892b10d2 0xe5c3bb837b0d2a 0x1bbc29883190132 0x22840dd8939065e)))) (q (q (q (w 0x4b4433409981c6 0x26445c8021126e 0x15fc298812f0632 0x1ddc19787850dde) (w 0x5240dd8939072e 0x38e17c84068133 0x271a096c6490c21 0x36c3f8412f9836)) (q (w 0x2620a4cc1b0212 0x19e43f640ad815a 0x306c3fb8107024a 0x4bc3e382250292) (w 0x1f1a0a4c67b101a 0xbe42084175844a 0x1ba464582d68307 0x6ee11f8c410d2a))) (q (q (w 0x50a0dfcb970131 0x142c35641d3819e 0x26c0ee42c38a12 0x41406787f08137) (w 0x1fc20eec10b108a 0x7e416b437d997a 0x2620fcc23f0dd2 0x105c2e343819446)) (q (w 0x1eea1c1c23f0d32 0xc9c66a43a98b6a 0x24444f43ad8656 0x2d0c28043af901a) (w 0x12dc40043bd81be 0xfae0fa821b0862 0x22f21f6c6450131 0x105e192832716d2))))))))) (q (q (q (q (q (q (q (q (w 0x26221bc23d05ad 0xc3c24d44598e0a 0x1e142de83ef0c2e 0x21ac0de43ef865e) (w 0xdbc18882bb057e 0x41a544618e0e 0xd2e69e89348003 0x10c4231c6490785)) (q (w 0x144c2fc840088d3 0x30f4329853c88eb 0x8fc156813a8917 0x8a40e2413b831e) (w 0xab652a8098838b 0x262224c4490131 0x94404c424f849e 0x128e31f809884a3))) (q (q (w 0x26225dc6410131 0x15ec04c44bd8c86 0x13164e080988983 0x1152278c6270b01) (w 0x10fc04c44558c4e 0x110e2218098887f 0x115a229c62708a5 0x113c04c44578c4e)) (q (w 0x11362268098889f 0x26212ac2550131 0x95c04c425984b2 0x13d64db809884af) (w 0x15fa27dcb3b0131 0x2ebc04c44fd8c4e 0x142e60380988a03 0x26228ecc3d0131)))) (q (q (q (w 0x257404c452197be 0x14be59880988a4b 0x262237c46f0131 0x27fc04c44338866) (w 0x9ee13d80988a63 0x1d8a29bc62715c9 0x2c4404c45438c4e 0x154e3138a3e8a9b)) (q (w 0x2622b8ca6b0131 0x359404c45799a2e 0x15fe3138d548af7 0x2622c0c6271aad) (w 0x366c04c459b97ee 0x109e21380988b3f 0x2622d6ca7b0131 0xdd404c45bd9756))) (q (q (w 0xde61bc809886eb 0x2622e8cb490131 0x33a404c448f891e 0x18064ed80988bb7) (w 0x1242241c6270905 0x14f404c44918c4e 0x182e3138c5e8a7b 0x10d2034c0690131)) (q (w 0x106c04c44358c4e 0x18363138d948837 0x11aa307cb0f0131 0x6c404c446b8c4e) (w 0x1600280988363 0x262072c0e50131 0x135c04c407d80fa 0x18463138cce89af))))) (q (q (q (q (w 0x26224ac4950131 0x189c62e46379712 0x5ee0bd80988c77 0x26231fca610131) (w 0x1c4c04c46419732 0x191639380988c87 0x303a13ec27d0131 0x28dc04c46538c4e)) (q (w 0x17562ea80988cd3 0x21822dac5b50131 0x1b404c466d8c4e 0x19be42f809880db) (w 0x9721bfc37f0131 0x248c04c425d8c4e 0x1a6e69780988ceb 0xef21d4c3a90131))) (q (q (w 0x122c04c43bd8c4e 0x122e4d888b68133 0x41a0b2c94b02c9 0x31dc15580a3009a) (w 0x2092026c0a30212 0x33c0d682ab0d2e 0x30c06d8c7717c6 0x41c08482090216)) (q (w 0x136051804d041e 0xba2313c38d0c59 0x1f02174c5710286 0x137c11c45718a2a) (w 0x54406883068c5b 0x51417280db029e 0x19da34bc0db0286 0x226c38c8a2b0c42)))) (q (q (q (w 0xc9406d81470412 0x188606d8cc50d2e 0x189a33bc2b30659 0xe5c19686050eee) (w 0x22c60d82b3072a 0x6b41718a4707da 0x291442480c30c42 0x37c6d18a290e92)) (q (w 0x280434b8329028e 0x16ba310c0db198a 0x306c39282b31656 0xc9452385730116) (w 0x194c0d68143090e 0x51c1438621071a 0x368c424838b0db2 0x214466186528c4f))) (q (q (w 0x189e14386210c4e 0x291c04586771835 0x50a33bc235028a 0x19dc17583ed0652) (w 0x189e0a386210c4e 0x7241d686530cdd 0xa1c31086270e92 0x20e2313c62115d6)) (q (w 0x189c2ad466f998a 0x7cc16d455b8c42 0x7ce063851505f2 0xb6e06e844b14a1) (w 0x4a310c1491089 0x188604f8621021a 0xc9451584ad12d5 0xacc08b800b015e)))))) (q (q (q (q (q (w 0x2943108c1b028e 0x2be08581070116 0x3ea310cbad0291 0xa5200cc26d0032) (w 0xf5c1bd426d8f7e 0x189e2d98d1c87af 0x92a33bc11b03b9 0x229a34bc8ad15f2)) (q (w 0x3ce45b88ad01e6 0x18a2356c51b01c5 0xa7463146af8252 0x1afe17985ce8d6f) (w 0x902362c4c10041 0x45445643c5878a 0x4343fd46c99032 0x22a434b46cb903a))) (q (q (w 0x201c08688288de3 0x1dec08887a88def 0x6c403885d08e0b 0xf0a0d8c27b0702) (w 0x5a13dc42d08ce 0x340c0af40178862 0x6b46018290885b 0x1b6458686990616)) (q (w 0x8fc1c78a030716 0x1c2615c829a88cf 0xdec377802b0375 0x20e2015c2f3065e) (w 0x268c27841bb856a 0x2c08e8a068e17 0x1c6e67e88e68e27 0x19e2370c6e10fbd)))) (q (q (q (w 0xb042674727842e 0x19b45ac80168e53 0xffc1fc85090c16 0x92c618879707e6) (w 0xfe61ca838b0746 0x157c3a4838d1091 0xffe06180db148a 0xd7c0a144df89be)) (q (w 0xd7e5b38a6d0c3a 0x142627885590415 0xbb450e86ef0075 0x58402386a7052a) (w 0x42c58a86290a12 0x2d9c32a808b136a 0x368c1af80db0212 0x142626f810886bf))) (q (q (w 0x6ea2acc4310b8d 0x173c305c629162a 0x82417081050216 0x182c1a742e185da) (w 0x1a9e581863a8cab 0xbb4170820f0ca9 0x268c355814085c3 0x9b441c4655875a)) (q (w 0x182c04586ab02c2 0x142632a800f0a12 0x6ec50384b10535 0x2e8427641bb962a) (w 0x3c0dd8cf709db 0xfaa0ddc65509e2 0xcb411a8bd11742 0x1b7431484ed19de))))) (q (q (q (q (w 0x412276c00f0716 0x6ec276812909be 0x6ee32a84f1001e 0x37c08584190cb5) (w 0x297c08481070186 0x22c0dd44df871e 0x83c32a800f09be 0xd7c17085090416)) (q (w 0x5f438580b28377 0xb86006835f0376 0x12bc25a82af04d1 0x215c2c183dd1ac6) (w 0x28c44aa85b3119a 0x12c1cb8a8d071e 0x32025c38b167e 0xabe45882698ab6))) (q (q (w 0x15cc218857f0785 0x1d1449286851b0a 0x55c0ae86ff0ab6 0x24242c8858f02b6) (w 0x137e2c685930b36 0x6b415481610855 0x16442c685e90c3a 0xbb409644ed91a2)) (q (w 0x8d427689250cae 0x160449482190b8e 0x242434284310cf6 0x342c685930b36) (w 0x5740ad815709be 0xbfc4e7801289db 0x142406684248a13 0x13b433d89290432)))) (q (q (q (w 0x311a066c4df001a 0x163429844df8116 0x21fa276c33f0b26 0x28c437785110476) (w 0xcbc20385c712aa 0x233442b838b071e 0x19ec2c089290862 0xbcc484868509da)) (q (w 0x5740ab80cd1162 0x34b469a450982b6 0x109441482ab0216 0x1f8c1128679069e) (w 0x2a417988d1138e 0x1894210877a8b8f 0x55c0ae820f042e 0x182e2c8858f02b6))) (q (q (w 0x171e45885c70079 0x24a2066c0cd0a12 0x1e42284c2190c16 0x182e0ad815702ba) (w 0x12046be89df0b9d 0xdec620860b05e6 0x285a30ec0cd1132 0x5742ae88071372)) (q (w 0xcf40ad81570672 0x182c16788d1067e 0x13b4066838b12aa 0x55c0ae815b0d0a) (w 0x192c0ea8a388abb 0x32c0c382d7012a 0x78c3f9834f0192 0x1204374823f1afa))))))) (q (q (q (q (q (q (w 0x13b42ae88b105e6 0x55c30589090d0a 0x1a54620815b02ba 0x22641c5879706f6) (w 0x187445840cb819a 0x7562668c32830f 0x7540f1c9cf06c1 0x10640858c8308aa)) (q (w 0x61c2ad800d0a12 0x32c0668899067e 0x151c6548668830f 0x74c10441d591a2) (w 0x83c284800d1746 0x75445882f3069e 0x61c066860b11a2 0xce4266847883ab))) (q (q (w 0x89449442d782ae 0x201c08b85690cf6 0x4940ea87e305ae 0x5740ab82c70c16) (w 0xaba0eac0cb019a 0x1f8c38285970dbe 0x20a40ad815d02ae 0x1be43058bce855f)) (q (w 0x75441480cd06f6 0x27c26b808885af 0x4ac16b86f7099a 0x32c0c381d5055e) (w 0x182c19f837b0df2 0x22640ae8157058e 0x1afc4584089819a 0x142420c40cb856a)))) (q (q (q (w 0x336065855b001a 0x22642e3848d0111 0x273c41440cd819a 0x32c0c3c5cf05fe) (w 0x114a065c2870c16 0x33720eac33f068a 0x75457042af8a4e 0xb1e2c685930b36)) (q (w 0xabc41485090485 0x166c0c382ab03aa 0x32c44c858d0b26 0xf216bc089019a) (w 0x3437f89250dfa 0xbfc163850705ae 0xaac0ea82af1052 0x164c2c6859b030e))) (q (q (w 0x226406680890b22 0x346447541878196 0x189c53e89250692 0x24a40b082250ef6) (w 0xaac59f867b0266 0x36142e7838b084a 0x2242c7858d0e8a 0x22c417980cb1132)) (q (w 0x5740ad80cd0d0a 0xf2065c18702ae 0xbcc065800d08f6 0x22c2065c1871162) (w 0x1042066c187030a 0x24a4112877b0262 0x19a411a80cd0cf6 0x61c45882f30196))))) (q (q (q (q (w 0x32e0ad815d02ae 0x106c33488d10289 0x35e2066c0890b1a 0xdcc15f82bb095e) (w 0x233442b866107ba 0x4c62d9838b12aa 0x24a4098857f0199 0x5740ad86850cf6)) (q (w 0x22c2a740cd82ae 0x113c11a825b065a 0x22640ae86690462 0x19ec02589288263) (w 0x226430581310b02 0x224065810b019a 0x55c0ae815b0d0a 0x1ba40dd88b08097))) (q (q (w 0x182c2d5813102c2 0x12c49087451132 0x42c044858f0b1a 0x12e1c586d90196) (w 0x226406580af1241 0x2bc6b1803c815f 0x16041c589550c16 0x5742c685930af6)) (q (w 0x12c0ab808902b6 0xf42ad85c6807b 0x2b0c458403d8096 0x42c305834f05e6) (w 0x3428480890196 0x2fe450b403d807a 0x234419f833d0672 0xf4065810b0112)))) (q (q (q (w 0x16442c68ae8807b 0x36140b583d68097 0x163c2c6800d0e06 0x22640ad815d02ae) (w 0x2443ba88068113 0x20a43df82930116 0x24543c88cdf04ce 0x1a143348235007a)) (q (w 0x55c0ae815b0af6 0x16342c9859b1132 0x24940a185e8815f 0xe2c3cb86310ae6) (w 0x160446885910b1a 0x8d40ab815b02ba 0xa6469a40cb84a6 0x94c06589210b56))) (q (q (w 0x2bc468858f0b1a 0x2840fa86848197 0xb0415288070116 0x5740ab829b0556) (w 0x3361c586dd02b6 0x574066848d19bd 0x4c601e815b02ae 0x4c41a185a900c5)) (q (w 0xf448a858f0b1a 0x337a065c0af0196 0x5740ab829b0ab6 0x1e44057803d02b6) (w 0x56c065815702ba 0xe141e288ea8263 0x17a439f804b10ee 0x12a41a183c1124a)))))) (q (q (q (q (q (w 0x12b466f82950116 0xa6c0b586d913ea 0x1c0c6c2838b072e 0x16343c88131001a) (w 0x226401e85910b1e 0x56c0ab80af0196 0x174414404b82ba 0x130c66f82ff100e)) (q (w 0x5740ab829b080e 0xf448a850d02b6 0x1d4a057c04b1212 0x1e4416088071516) (w 0xaac0ad815d02ae 0x156c04440af815e 0x19a42cd8531046a 0x164c2c6804b015e))) (q (q (w 0x2bf41da404b867e 0x96c1b5804b1162 0x19a4118823500f2 0x12c01e891502ba) (w 0x226031889880f3 0x101c28385950706 0x2454179853b1212 0x8fc04440af807a)) (q (w 0x17a449285730c62 0xe2c3cb80af035a 0x16442c680790b02 0x12c458803d122a) (w 0x16540ae815b02ae 0x2424214850280f3 0x14ec28383c3090e 0x128c2c084070ae6)))) (q (q (q (w 0x6dc3e882350186 0x3469989250562 0x16442c9858d00f2 0x22c4179803d122a) (w 0x5740ad81570096 0x12e425f82f680f3 0x128c06684070476 0x10ac11a82130422)) (q (w 0x160c2c9858d0562 0xf448a88cd10ae 0x1c0c49281b705e6 0x22c42c8800d1a66) (w 0x5840ad81570096 0x24842d483430b56 0x2262c6858f00f2 0x57433483ab0461))) (q (q (w 0x1d1444c87910056 0x163403c89210112 0x55c02588b10b1e 0x19f2015c15d02b6) (w 0x3a015c02b007a 0x2c9c18a403d8436 0x1e630282388097 0x23d2044c67b01f9)) (q (w 0xf7c4b140af8686 0x1e442bc8d850b66 0x51c0ca800d0432 0x53465481510e92) (w 0xca46d1814f0e5a 0x11c33d808900e6 0x2aba065c0730652 0x32e06580730652))))) (q (q (q (q (w 0x1cc5ce8247140d 0x3361f38c8f0196 0x10a404580af07c5 0x2aa057c0cd191e) (w 0x336057807308fe 0x32c0668ca3001d 0x2bc03980aa8197 0x102421e83a4819b)) (q (w 0xf8c015832912de 0x1392098c0cd0942 0x4c41cf80cd1792 0x32e06583850852) (w 0x20e439285350019 0x1cb41e98c1b1b46 0x2bc03983290116 0x1142065c0cb093a))) (q (q (w 0x2aa066c33b0732 0x2ae05780730196 0x53c0a6815102f5 0x1cc194839f08ae) (w 0x2be01580ab013e 0x2ac04f80cd0749 0xf62057c0af00e6 0x20f4093800b042e)) (q (w 0x340a18a0d020a 0xca46548da309f2 0x32e0558073015e 0x13e40658ba70e8d) (w 0x2ae03980ab015e 0xf2057c23f0f29 0x10a404583430942 0x2ae05583e4807b)))) (q (q (q (w 0xd0c25088f5001d 0x2ae214808b0156 0xe1427c823910a1 0x1cc21480c307ca) (w 0x30c4302803d020a 0x1ce055810b072a 0xf02055c4f90209 0x20e4392874902d6)) (q (w 0x33601583408197 0x2642098c02b16a1 0xac28e41578056 0x1e015800682b7) (w 0x1cc20aec02b0795 0xac65241878056 0x8c6015887a83ab 0x1742123c02b1ab5))) (q (q (w 0xac32642538056 0xa9601585168533 0x8ba072c02b01c9 0xac2b0422f8056) (w 0x57e015815e855f 0xc0a0bdc02b02f5 0xac4ab42c78056 0xbde0158d5c85af)) (q (w 0x1db2102c02b0409 0xac1df43038056 0xcf601586ce8673 0x16d219fc02b1a3d) (w 0xac1d443418056 0x266015809886c3 0x6c216dc02b05b5 0xac21641b18056)))))))) (q (q (q (q (q (q (q (w 0x76e04881da8057 0x20ca1c1c3910211 0x121a1c8c3210646 0xc8c18f800d036e) (w 0x121a1d2c8a30733 0xea6191831f0d46 0xeae39a80731589 0xefe0c380a51b45)) (q (w 0x1c8412080490831 0x1f5418f831d072a 0xea61d4820f045a 0xad420c84df0529) (w 0x121c62081fb03fa 0x34191831f06f6 0x22fa0fdc8bb0752 0x96437643a98756))) (q (q (w 0xf0e5e488c684b3 0x28341e2c67b1186 0xc8c18f8487035a 0xea212cc2590642) (w 0x1e6c33184ad0962 0xad432483911536 0x9640fd867b118e 0x230c258886e84b3)) (q (w 0x4a467d881b118e 0x1fe439e810b0242 0x22c0488109020e 0x228c2e583210636) (w 0x230a1c8c259074a 0x30c39e823919f6 0xea6190831b063e 0x48415a86df1035)))) (q (q (q (w 0xf2e082810b1146 0x1fe439e82b31655 0x310452f83a90796 0x110439c87330df2) (w 0x9641d285cb0722 0xe441df88be8723 0x7ee0fd8259074a 0x96619083231609)) (q (w 0x15ec066847706c1 0xd86260852118de 0x191c32086390945 0x1e6c3c086630b62) (w 0x35439c8a251882 0x19ec46382b50962 0x235c2608321063a 0xf1206ac8bf03f6))) (q (q (w 0xc6c18f80d506c2 0x118c0fd88d70642 0x118a06ac3210646 0x230a0fdc3210646) (w 0x27c2de83619792 0x1fe42568321063e 0xe4633d88c70986 0x26c11783f30fa9)) (q (w 0x22ec17587cf0c4a 0xde428585e50bbe 0x14a41ba84fb1646 0x337406c850702ba) (w 0x112418d831f063a 0x34c55087f88137 0x228c17985cf0236 0xc7c5e488c30136))))) (q (q (q (q (w 0xe44133881b0642 0x6c204dc67b118e 0x2f244618381098a 0xc6c18f809b0eae) (w 0x26e33d88c70642 0x26c45f84b1054d 0x19ec46382b503f6 0x3541438321063a)) (q (w 0xc7c23e82388137 0xc7457840d58642 0x2acc4e640d98646 0x8be649839682bb) (w 0x26c46d8323063e 0x269417682a284cf 0x1be43638c4104f2 0xc740b587370ece))) (q (q (w 0x26c46d82190646 0x9bc27142a3856a 0x58c32086830b62 0x236c41f88cb02c2) (w 0x3d432041638136 0xf9c02485b10faa 0x1b6c54686150c26 0x236c10c828702ba)) (q (w 0x17c408584c10136 0x21c415188d3055a 0x7042f886b902c6 0xc0d681d7055a) (w 0x26c46d8219059e 0x235c15188d3056a 0x23ea001c2ed10e2 0x190438187f90332)))) (q (q (q (w 0x198c2d884ad0162 0x8d425186470cc2 0xa1c14a82910116 0x1b644aa810b0982) (w 0x19042d884e681eb 0x25543c280f502c2 0x26c46d86c312be 0xa4c05887f882bb)) (q (w 0x128c01e82350182 0x199432384ad0a7a 0x255436c86dd0cc2 0x1f5201ec10b0982) (w 0x185c1f3804900b2 0x250c0d1803d0f12 0x190468381a70b62 0x5740ff8161037e))) (q (q (w 0x26c46d82190006 0xa8c46984c1056a 0xe08588d710e2 0x69c2d889430079) (w 0x3d40b081bf0c82 0x86400183110de6 0x130415a809b11b6 0x235c43882a311a6)) (q (w 0x21c404d88db08e6 0x234c39180d88007 0x99c0fd8002807b 0x12615a834e8007) (w 0x231c0618ba30fa9 0x181449f82390082 0x230c1cb839513ea 0x166190831f063a)))))) (q (q (q (q (q (w 0x1640d884c10079 0x26c46d8871050e 0x16600183a511ae 0x164058c57d04b1) (w 0x228a02cc0031146 0x1f5207ac0030162 0x24fc02088c7138e 0xe5c47a89f50116)) (q (w 0x21c4190831f063a 0x16445f809b11b6 0xeac263830280b3 0x22ec438803d0982) (w 0xe9446b80f500b2 0x30dc11c403d8006 0x234c2608b1f1186 0xe544c2860501b2))) (q (q (w 0x2443fc8129072e 0xf445f84a50116 0xe9407a829d11ae 0xc4388321063e) (w 0xd8201ec0591176 0x36446984c1163e 0xc8418f838b167e 0x3d402c88bb10e2)) (q (w 0xe00183a511ae 0x166190831d10c5 0xe01e8003118d 0x1bb201ecc950dd9) (w 0xe5430280d5014a 0x35201ec03d1186 0xe5447a86050116 0x3564618321063a)))) (q (q (q (w 0x23d206cc03d117e 0xc8418e81090116 0x1b7a07ac03d117e 0x168c083828d0216) (w 0x23d459f86f90116 0x206c451838b06f6 0x36407a80d301be 0x234c1908323063a)) (q (w 0x235a01ec03d117e 0x32a431f40d997ae 0x235a07ac10900e6 0x8e4461415d845e) (w 0x22c08480c301ba 0x30c4190831f094a 0x61a0b1c3950c0a 0x1bb401e8163014a))) (q (q (w 0x1ddc19180d882c7 0xc7c04d88db072e 0x83c176804881b3 0x3640e48aff05ca) (w 0x1e5c4518635046a 0xc84191838b0162 0x271440d40498006 0x8e4058c0c3018e)) (q (w 0x1fe206cc321063e 0x129404580910daa 0x36446181b1117e 0x13041ca86051862) (w 0xf402486c51146 0x231c143809b0006 0xc740b188bb127e 0x1c8404d88db063e))))) (q (q (q (q (w 0xc8c18f815d072a 0x1bb2001c09b11b6 0xc44584c10836 0x95406f87c4807b) (w 0xc44583991146 0x57201ec03d11ae 0x19ec46d85a50982 0x222c191831f007a)) (q (w 0x1c8c39b403d8006 0xc8c18e867b11b6 0x16201ec03d11a6 0xf4463838b0dba) (w 0x35c129403d917e 0xf4001888b0152 0xc7c33d83c2807b 0x12601e88c30642))) (q (q (w 0x231c1f886770f1d 0x12446d831f063a 0x136413e40598ff2 0x23d41c7808b14be) (w 0x222c190831f063a 0x26e01e88c30006 0x2f5c46984c111ad 0x1d044c287770e6e)) (q (w 0x9f42ed80c30472 0xc84191831f063a 0x222c12a804911b6 0x2a401e88c30006) (w 0xc445809b117e 0x22fc01e80d48137 0x8e43b2873681ab 0x272c0c380c311a6)))) (q (q (q (w 0xc8c18f831d0152 0x236c001888b0642 0x22ec01e88c30092 0x36d402c40d581aa) (w 0x30c40d89cb117e 0x1c7452f8239049a 0xc7c18e88c7127e 0x230c04d88a30642)) (q (w 0x12446d80d5007a 0x230a001c0031116 0x26c451803d0162 0xc8418f862d0006) (w 0x2bba001c03d1186 0x2a40c3403d819e 0x16617f85ce8093 0x26e1cf83930bcd))) (q (q (w 0x502001c1fb0005 0x2c61d68ad701c2 0x33c419a85330a99 0x14940ce867b0b92) (w 0xd5c1d040d5837e 0x1304164848f019a 0x341a06cc0d5064a 0x130430381530282)) (q (w 0xb24156867b064a 0x33920aec4c101aa 0x181c6b5820902a6 0xab40ae82570cf6) (w 0x36423783370592 0xe6c06640d98982 0x5420aec32506ae 0xb7c1ae8579089a))))))) (q (q (q (w 0x574689833502b6 0x10cc06a83250982 0xa6401589b282bb 0x95c1288ce70396) (w 0x11bc33d84c50112 0xc94260815d066e 0x1532015c0d901aa 0x178c19d815d8cf6)) (q (w 0x50a0b1c0d90056 0xc940ad835d089a 0x61e0b180d901aa 0xac2f1833502b9) (w 0xce40c3415d81b2 0xac2f1816302ba 0xae06a832501b2 0x1f5a06ac1ed116d))) (q (w 0x42206cc8c9023a 0x994345415d819e 0xcb42e781a90422 0x46c15983cd034a) (w 0x1638006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,67),(2,995415378846400626),(3,98967590600851),(5,9799073808),(6,1425454),(7,1753174),(8,277331515939561726010775109666),(9,1277980),(11,6937391256114866212516770131591240),(12,433308333595606010291254722586),(13,13872654188542054555676),(14,62129319837744),(15,2292179710487074092778715779235874),(16,1080993118353318063),(17,34155733468823775514845216),(20,1085494518957334697),(21,1058472921126355058),(24,114859759302076631938990136),(25,85772108693537),(26,837755302798901281),(28,1080987066341130273),(29,175925887426592),(30,12282208403),(31,968376184734171152),(35,1490998),(36,127008023109815),(37,11806997166751857737760),(38,1008906933590188128),(39,517964540790104090),(40,6494010606654292369548),(42,8892262985417624748168),(44,3758358557),(46,118210050629785),(47,7159938205905548295119050396401693),(49,15436537953),(50,52174511276858908223245567086349860904),(51,85771571437601),(52,995410978651922546),(53,1053965467771551777),(54,4685796232327918672648607372558450),(57,14161666199),(60,1932094273424539674),(61,981870490875019297),(62,107214867447922),(63,1053921485226065969),(64,123155504037921),(65,175925820129305),(66,65894057930196371574030368),(67,465519862336850895076083253388),(68,129207717347474),(70,15101288605),(71,1053965468308422689),(76,1058472920119418994),(77,1085496717980950735),(83,1080944178877554720),(85,120410684874912),(86,62678270173213),(87,1666395089549090871),(88,71032730817071915745009831),(89,8523413693231168676015),(90,25942769225122153660669548427196984680334556897306),(91,123707340333203),(93,123707340308633),(94,132503634182202),(95,63140682836628136580608174587552268354),(101,70730646769465117362405423),(102,116561924391106),(106,1080964527627829306),(107,120410953146523),(108,123158389719073),(113,63228093095965),(114,6936818041063652671602),(115,67707741789493700533157913),(116,968361891150438433),(117,1414162722278776874),(118,131953945960560),(119,1585320401054597152),(121,72543814246066556087255072),(122,8671010159969885700210),(123,8855419053355559501905),(124,106393515834328600525152288),(125,1585320401323098144),(126,131957167505554),(127,27808651491857247890653213),(128,1558296054712582170),(135,123708951314577),(137,702641815883096097),(140,436897547668365329),(150,63229502775356),(151,123709487718424),(152,1013429227600052418),(153,6863017558368784269427),(155,1196067),(157,52174531574135881641439197620817240110),(160,13020487826),(161,13020520594),(162,13020586130),(163,1859730),(164,123709487775768),(165,14905419600110310195234),(166,13020504210),(167,13020536978),(168,13020602514),(171,1080990919330169030),(173,1058472920253874290),(174,10537320595),(175,98967791960232),(177,2028481148238765635688335702958102),(178,111229661915688235847770129),(179,873798944970596518),(182,85771705655329),(184,846853145309220565352855535686),(185,10847144907794660253702),(186,684626315781218328),(188,132506654728361),(189,8043744285425212391538),(191,1040455772025569454),(192,32989040082969),(193,32438948700186),(194,3959816224),(196,927825092095434830),(197,1504253408134668358),(198,1558296054712647754),(200,277330306866150144393750085666),(201,8855274904080005603375),(202,131956899070098),(203,87971467567251),(210,1010189298781438891347935494169),(211,1080990919330046118),(213,321),(220,113811803005103),(221,8523359635190622576755),(222,114861530175994157374840880),(226,1085496714558021798),(229,102266259734699),(230,128654538801323),(231,1585320401323032608),(232,128655344124075),(233,106664104796315),(234,986402131405193370),(237,1396163716931960857),(238,123155503128600),(240,1010265461218782103974638534688),(241,1013428126208950305),(242,128654740144299),(246,1080966727188471920),(247,123155100475417),(248,2028481140682278259793357674094618),(249,114860719424477891580616733),(250,1540279456911376406),(252,6369444173129812637842476311650351),(256,8523413693780991590574),(258,72844680538322124993282214),(259,96218676338727),(266,1657386792527454249),(269,1540278906820018198),(275,1540279456911474710),(280,119311441748175),(281,100616052621459),(283,155186373696517734128836852479946268131362),(284,1558295504352788506),(286,2028404386284037923462673126735878),(288,1504246261309063238),(289,3221487645),(290,2312442300355490579888528234397714),(291,842273747646120104),(292,828762948898177171),(293,53332488683552),(295,102816485367922),(297,986406526230118514),(298,102816619585650),(299,100617327632498),(301,837769598330101906),(302,950359589014364275),(303,15100780694),(304,1657386792192172049),(305,102814739865633),(308,14429937710),(309,1585320400450560032),(310,30790016876566),(312,114856623742925004478046237),(313,1540278906014588953),(315,8670811983992618975386),(316,1441214007192518703),(317,517967839459205205),(318,842273745968218226),(319,7969808679346279465096),(321,118209782194321),(324,481917599413043247),(332,98967590625448),(333,7718240312),(335,1441214007125409839),(336,828762947891413043),(338,8670956116774760267930),(343,8892389096105144869032),(344,481918149437308975),(347,8523229028602338467990),(350,53332421509149),(353,117269494288334069109948482),(355,8080516178031825715357),(356,129207784546474),(357,1441182670238515217),(361,106393072887286448926679072),(362,8855364982672240377944),(363,98967926169768),(365,1040451924875460755),(366,32438948806682),(368,1040449174217056302),(372,873801694353506418),(379,98967590600871),(386,14942313113000029519938),(390,106394327247843223807918159),(396,21475270688),(406,30790016974870),(407,413),(414,1085466478256726191),(415,1058466322848432282),(416,8671010165468115255410),(418,116010826260627),(419,83572681875485),(421,1080992568865276009),(422,114363101438023),(423,4026990640),(424,4026982432),(425,15089887042496404668448),(428,517963990430081053),(429,29319808766374983864942618),(430,117661570236615),(431,1040445325926850675),(433,1085494517682487497),(437,100617059360865),(439,15089945614031377539106),(440,7785349176),(441,63779258597480),(443,10402357290),(445,432),(446,968361891352215576),(447,124259244089458),(449,14161338522),(451,2028466290842674116885172300431366),(453,420),(455,416),(458,428),(459,424),(465,53332220182560),(467,208914994790459),(469,127008090284239),(470,129205704024239),(471,8855256894083166822423),(472,1008919575893114927),(473,277331515939638287204440408098),(474,3959832618),(475,414381198463688733),(476,1080977169931173935),(478,8080637785668333297779),(480,517972787932479526),(483,4280081522648351703072),(486,53330005327897),(488,111829881547431942942285874),(492,32438814507037),(493,53332488618016),(494,63779258556504),(501,103371201042077302919839766),(502,124258908258418),(503,508955141706686497),(507,109412029908202684592807978),(508,36225803605551179217215329625262260241),(510,6862837367098044964922),(511,104580717400736257660575831),(512,7785513052),(513,1657386792460754961),(514,517972787932512298),(515,7718273084),(517,8670987630975357657242),(518,127008694198473),(519,62126366777376),(520,32989308665882),(523,132506252238926),(524,3691380768),(525,1017933924591100018),(526,62129588273200),(527,1085496717980590253),(529,1008923428546789520),(530,4026925088),(531,8338874179505261527154),(533,26391433527334),(535,32989308600346),(538,846820507706404471567714803734),(539,427411269541433626037819477481425268195334),(540,1040450275608436886),(541,1657386792527716369),(543,118211795902578),(545,120410819158130),(546,106393072869272050417238048),(547,3948067152569081397327),(548,120410953375858),(550,118211661160562),(551,120410684416114),(556,842266599142613106),(557,8670956117323575574586),(559,123155772080189),(560,4237642536536338009605250217652873556979515426),(562,1058448728716075162),(563,6456878372194774949914),(564,63228496011351),(565,69521278376644494559953011),(566,53330273763357),(567,124259109585010),(568,1310743),(569,62126098341920),(570,63779258458189),(576,517946946456313882),(577,1080990362124353592),(579,58830449360938),(580,62129319903288),(581,1080966175620202557),(584,8265123215510271164476),(585,846820508149126327687409426454),(586,120960977100914),(587,1080990364204728376),(588,12987210469704253243424),(589,6980042808),(591,53332219789341),(593,134155586650226),(605,134154512908402),(606,1099002567986659442),(608,129208120270962),(610,106665178718322),(612,4243188036700492759072),(615,30789479956497),(616,1080947483117223969),(617,508960090112852000),(618,123159866687693),(619,118761685409906),(624,11812552750),(629,96768432398353),(631,11812519982),(632,15705333875),(633,11806956639300933353504),(634,103366643572850),(635,102814874517649),(638,15436898419),(640,1017933926604423282),(657,53332421566544),(658,1058473471284658290),(661,15100756121),(662,381),(663,101167351881842),(667,69520097640890996886749299),(668,806229552631603247),(670,1099007517198532722),(671,12765628834750780792858),(672,12618090910408166268998),(673,6863013045421294633075),(674,1441214006319906845),(681,121510196109427),(682,1058472368820109487),(683,1040455772025577647),(684,522480784801194034),(685,14429937839),(687,12765664862997775466522),(689,8560329705974331457736),(690,13087408144),(692,3758489632),(693,103367400792108542871592982),(694,96722330548270654896406560),(696,481935193209544730),(698,194620672491619),(699,194621209362531),(700,124256894992498),(719,1597554),(720,7261682063566961941832633420562511),(726,8338770595064497520754),(731,508955691529273361),(735,62126098219025),(736,13282160193960348811304),(742,842272098311438490),(743,4026990624),(745,12282175521),(746,1058472916428152946),(758,486447589735653418),(762,1585320401255989280),(766,8855495625552529318035),(767,12483526717),(768,1058472919582482546),(769,30239925518358),(770,3514715),(774,7785363769252576936051),(775,13020315762),(776,113257550340174),(781,102814606041174),(783,1612345298024587305),(784,15101255704),(785,1053968771273375951),(788,12215058489),(789,93696068076206599713513494),(793,12987016787981838704672),(795,842273747041992818),(797,70730241085243671794827379),(798,13087727702),(800,1058473471284396146),(801,12550856818),(802,842273747109036146),(809,6899902032168378056819),(812,53332421509152),(814,100065222270992),(819,7248511035),(822,1666451723256750181),(823,14429601846),(826,124259511984242),(827,123155503652897),(831,463919145969901590),(832,126458200187082),(833,14315123789751604543522),(835,62126366654481),(836,15089733908562725388294),(837,15089887040847405711394),(838,7718404188),(839,1896072624640409638),(840,203417369460786),(841,2810167),(842,3547451),(843,67707889516590669651984416),(844,517946396431958042),(845,100616455217266),(846,108202698242195238399959087),(848,3514653),(851,70730241085246424063623283),(852,14647165183078376472610),(854,63228428640285),(855,123707273257017),(856,11806735941475158581280),(857,3186983),(858,981863890114289680),(859,517963990832963606),(861,10537353361),(862,131951865233469),(863,3959881760),(864,11140997169),(867,3547439),(868,1008908581581832225),(869,107212853936161),(870,931000430673260010152024014902),(872,3187015),(873,111063963557966),(874,15100747926),(875,8634112177563386011744),(876,3449143),(878,3449175),(879,1441184320109936669),(880,8264825971336050040848),(881,100949475365906288218857546),(882,66194370657973198062354454),(883,8855446079355061403737),(884,11437499272096421175334),(885,109962371203209),(888,67707889642707956456177696),(890,981897974974750798),(892,3547457),(893,3252585),(896,13960241230),(897,8560329705972183711912),(899,15052993570294320398402),(900,63227824627737),(902,113811735830679),(903,3318099),(904,25233760344),(905,123155101384737),(906,14942313105852063088706),(907,1196133),(908,15571148995),(909,8265105228602035347534),(911,1657386792259280973),(912,3514703),(914,15436234854),(915,32438747373585),(916,25840670941201),(917,1585320401323089952),(918,16107323504),(923,1612350795918622790),(926,128655344132262),(929,118211795427475),(931,10470178844),(932,15704670314),(934,7708107965168621571774659590324258),(936,1558298803491651610),(938,100615851237521),(939,15705358563),(944,282280555164959807612756787240),(948,1085496717980852429),(949,14942313108601580388418),(953,3416427),(954,120407060586646),(955,3481963),(956,4280081524847844720672),(958,35062427851554093640450073),(960,1693410641006223415),(961,7895909108658951815200),(963,13208332681419566997542),(965,1080992567254687822),(966,7600761199081552543776),(969,102264782405689),(970,203417369329714),(971,3449203),(972,102266795671609),(974,131953610063929),(975,53332421574688),(976,4243215057748501389391),(978,175925820317728),(981,1657386792527913008),(984,14905419600110645796898),(985,8855473096552094556231),(986,123155772473377),(987,8855274878243026100282),(990,259998541189180248672323338274),(993,120410617757883),(994,1053945129088696474),(997,108203104115611853010952271),(999,102816485294234),(1000,481918149437284378),(1005,32438411829274),(1008,50031738830877),(1016,10201743384),(1033,53332421566496),(1050,175925820325920),(1052,12215009334),(1054,12483444794),(1057,85772107980828),(1059,123155772538913),(1060,13825622094),(1061,53332153073696),(1062,87971266240659),(1064,14630928474),(1066,206715904393272),(1068,1310747),(1069,1085474174569488529),(1078,1080959577744670752),(1082,132502896590993),(1084,8855446063958139985952),(1086,1058449279075868826),(1089,10336018579),(1090,14698094739),(1096,100615448174625),(1108,1008923976758140986),(1143,62126165450784),(1146,47834259308566),(1151,102265050824736),(1152,1080987070233444441),(1153,12415631392),(1181,16443449529),(1182,175925820260384),(1184,196819561537571),(1185,16108036233),(1189,1035951067181686880),(1190,1035951069798907993),(1192,15235211415),(1194,3449209),(1209,14429716627),(1210,13960339651),(1211,113647882516860699668856888),(1212,15100993689),(1214,8855491099955487432747),(1218,3481959),(1221,1080947480969617441),(1222,106664977424544),(1227,132502896558225),(1232,120410952958099),(1234,11142297321521979711530),(1238,8855419025868775497821),(1242,1310867),(1245,120960977617043),(1247,517962339686219808),(1250,15100780698),(1251,15100723345),(1253,14429905050),(1254,170427993702438),(1255,15101026461),(1256,175925820325936),(1259,1035946125889749142),(1264,132502896615594),(1268,8486488680436113793171),(1269,14429716633),(1270,837753100084912186),(1271,14362493014),(1272,3514721),(1274,3481935),(1281,3416379),(1283,15033581664),(1284,102265118744634),(1287,120407261913235),(1288,1842027227269890082),(1299,3088727),(1300,8670987648019868377263),(1301,14497276099),(1302,1040432131183337622),(1303,127008761258150),(1305,123157516910649),(1310,14698373270),(1314,12550627418),(1315,14430003350),(1316,131956898979986),(1319,14429905056),(1329,127008023118031),(1331,1085494517078286505),(1335,8486484121853924925523),(1338,1035930179346415677),(1342,1612350795918393382),(1343,203421664567378),(1344,120410953146518),(1350,3481969),(1352,123159933321309),(1353,131957301846188),(1354,1630361895557636173),(1356,11745411121),(1358,14698602679),(1360,118208037339289),(1361,12416630957),(1363,522468138336845856),(1367,13020618898),(1377,14698373280),(1381,1040432681274695830),(1382,2028448957264014187361744988487686),(1383,67707778953249512037220502),(1384,8265109735504090431638),(1388,123160000421984),(1391,175929444229161),(1392,120960977617083),(1395,13020553362),(1397,14429667475),(1398,1261591),(1399,12282183827),(1405,1693415589211209784),(1408,972895730301067417),(1409,14698569875),(1411,208914927550524),(1413,11745444009),(1418,12550611091),(1419,100616455323795),(1420,968389381022212249),(1421,14698438810),(1422,72544035363779070491222048),(1423,8670987648569691291822),(1425,1058466323049865370),(1426,120409006759994),(1428,131951059410991),(1429,1396207697464320022),(1431,14698430647),(1433,102816082665626),(1435,100615380738099),(1439,3449191),(1445,15101304986),(1447,14698070163),(1450,12416557208),(1451,113259496734767),(1456,128108541165735),(1457,123709756686490),(1459,1695939),(1461,1040455773099507878),(1462,1035928531287408787),(1464,1035928531555958934),(1486,12282159128),(1489,15100756113),(1490,12282232985),(1494,15101255833),(1498,927841588460568623),(1500,131952805019697),(1501,120410617782426),(1506,963872585039945786),(1507,481935743771099215),(1508,53332421525578),(1509,127007620407462),(1511,175925618802717),(1514,8670992152169519997106),(1517,1058470170803519662),(1521,123155704971322),(1524,13960339531),(1525,206715166064665),(1527,10268885137),(1529,1657421977235578960),(1532,120408805474451),(1536,14698152093),(1538,14429659281),(1540,84672664223889),(1541,1085494518957400233),(1542,128657693171867),(1549,14429642776),(1556,10335993889),(1557,12282175633),(1560,3514711),(1562,1261601),(1563,10738647067),(1568,3547447),(1571,1228833),(1572,10537345171),(1578,106664910217370),(1585,12618090910408166268950),(1591,1085496717980950733),(1596,981886983817895994),(1598,129207314809039),(1614,106665178751155),(1616,981868288160776281),(1620,13020586135),(1623,1035945572240769113),(1625,927843787483856943),(1629,1085468127255675049),(1630,118208238690451),(1631,1053962723422486682),(1632,14429937811),(1634,14429905042),(1636,120409141239978),(1644,1008892088639234076),(1657,83572682334295),(1658,123155503587415),(1659,123159664853081),(1661,120409543729307),(1668,11208376398),(1676,1058469622188728465),(1684,119860794867915),(1686,100616052646035),(1690,106664977424530),(1691,106664910250135),(1696,14698340499),(1697,10201743417),(1708,124806650757288),(1713,1693417239149862968),(1715,1711429987989159965),(1725,1040449723772100783),(1726,11437499272096421175318),(1727,8264979098121628237856),(1728,1008926173768597597),(1740,10738671763),(1744,1966177),(1745,13892968594),(1746,873801694353744026),(1747,12550627356),(1754,100615851294873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577099 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7a0c3c4c10af1 0x45c16541a3821a 0x3341a084388353 0xdfc0ad41b1948e) (w 0x22da0dfc4c1089a 0x129a0e0c89f0f4a 0x291c1a081b1087e 0x291c0df81428363)) (q (w 0x6c626081b10592 0x16e42ce83670cbd 0x7ee3538cbe83af 0x8260c6854b0481) (w 0x8be11a86470945 0x8e4013818b1599 0x12d42578387031a 0x21720c5c0030862))) (q (q (w 0x4e609c813f0f0e 0x1e0c3c683f30dc1 0x146c17c84c8827f 0x4ce1248132831b) (w 0x32124c38d1791 0x122c2e7424d8772 0x9660fb8b7084a3 0x1920c1c23f0305)) (q (w 0x1a5418a8313031e 0x283c40640658df2 0x996085882f021a 0x149c48d884d1315) (w 0x113c27f810b04ca 0x1c425d426581ba 0x99455386470212 0x13fc283879d05e6)))) (q (q (q (w 0x99645b844f01ba 0xbcc323852d0ce5 0x22dc22782570976 0x99406e84ff0a0e) (w 0x2f541f64265889e 0x113c1328009098a 0x32fc206867c84cf 0x1d5c25d8477019a)) (q (w 0x99c5dd84ff07da 0x113c1328009098a 0x32a45a7426581ba 0x1b9c18642678012) (w 0x86a137c12b1236 0x75210dc3c1051e 0x17f449a8405070a 0x994004893109fa))) (q (q (w 0x75606e82eb035a 0x350444f823f0769 0x2c8c132800d12fa 0xa3645b80dd1606) (w 0x22c39e81610c05 0x3745818b230212 0x99445b823f051a 0xa346a0889e851b)) (q (w 0x9941af81d4851b 0x1f120eac267051a 0x2c8c0ea828d04ce 0x4120eac0dd1606) (w 0x7dc478824d04de 0x294197874b0a0e 0x7545708a3d012e 0x119465f424d81ba))))) (q (q (q (q (w 0x3740ea824d001a 0x20320eac2671606 0x350444f88850566 0x9345768d7c849b) (w 0xe2c36c88b701ba 0x350444f826503aa 0x93634f80b483ab 0x25c4d686d51235)) (q (w 0x99644180cf03aa 0x9c2133c1291b31 0x6b44be87ad070a 0x243c217832f076e) (w 0x22dc17c81d50186 0x6b45dc426f801a 0xf841c280ff06b6 0x6402f81cf07ce))) (q (q (w 0x2194245826f17de 0x22dc061890f124e 0xe441781d501da 0x99c48d8097019e) (w 0xaf202fc88304ca 0xcbc128846d049a 0x17c245803905aa 0x20bc13282671236)) (q (w 0x30c07680cf116e 0x243c49388651106 0x6a201cc00303aa 0x24ec25d405f8566) (w 0x113426b852f04ae 0x3fe59b841081db 0x20bc24580c70346 0x57419786ef059e)))) (q (q (q (w 0x7544878039101a 0x93615981a28353 0x227c19786ef105e 0x57401c880d0352) (w 0x6a654c800c82bb 0x1fa4268805f062e 0xa5441781610d76 0xe440682b3049a)) (q (w 0xcbc377806f0116 0x28c44f837b1882 0x330445b405f82ba 0x262c3cf406f80be) (w 0x1b9c48d81d5121e 0x12a037c03900de 0x227c06a82330256 0x1af419781810dde))) (q (q (w 0x22dc06d8039101a 0x36c61a806f00be 0x1bc4e7805f116e 0x1daa01cc05f116e) (w 0xc344404b8006 0x1be001871480bf 0x1d3206ac0030e0d 0xc3de415d8006)) (q (w 0x75600183048303 0x2fa119c0030479 0xc05a40bf8006 0x78600181e0816b) (w 0x7a0d2c0030349 0xc0f8401f8006 0x8f6001843683e3 0x1182126c0030585)))))) (q (q (q (q (q (w 0xe439640038006 0x8241e7865884cb 0x9be2a486768413 0x6120ddc55b0375) (w 0x89432e4271842e 0x2a9a146c4250626 0x85c18a428f8a36 0x1cf4006429d8016)) (q (w 0xad431586628547 0xab615c87fc854f 0x55a161c54903b9 0x368a0abc331064a) (w 0x25c5f742c9936a 0xb5626084268597 0xa5a16fc07d0285 0x30c36c82f995da))) (q (q (w 0x8fc0d686990716 0xc942d78161107a 0x742181c1470286 0x36d4043430597b6) (w 0x22342ab8304810f 0xc9c19281470606 0x18040e543038286 0xc0c16f855703a2)) (q (w 0x50c1938325028e 0x1f5c25983f88397 0x49409187f1140e 0x74608588510242) (w 0x42c09582ff0539 0x2f1c1f38700853b 0xc0e5038d81057a 0x16540e88747053a)))) (q (q (q (w 0x214421882870cde 0x1bbc19383290f86 0x155c006863d065e 0x21420e8c147064a) (w 0x237214ec7470606 0x14546b38bc7082e 0xa764288747053a 0x74414e80d1010d)) (q (w 0x2144218832f0f5a 0xc9c19487c30c7a 0x7a40f3874902b2 0x50c0e58645038e) (w 0x56630c8718810f 0x1cb40e3c2190855 0x179c00681ad02b2 0x7342d78161064e))) (q (q (w 0x50c0a383250aae 0x67417b4087810e 0x5fc38c85af0386 0x93c1f64159864a) (w 0xb820acc32902b2 0x5640bf81f70ab6 0x72c0a18325028e 0xf543694087810e)) (q (w 0x1d240658573090e 0x50c1938325035a 0x32e00680870e4a 0x19ec503850d0d19) (w 0x17c419487c310a2 0x56619381470bce 0x340b581c70019 0x20e406581590e5a))))) (q (q (q (q (w 0xc140438725035a 0x32e0a38143064e 0x30c0958d81009d 0x22c08484f7020e) (w 0x27bc1a4843111ea 0x2d5c3e1866f10a2 0x32c1438b671092 0xc9c1948147060a)) (q (w 0x21c392800d0286 0xf9c31288dc8197 0x1a7422386e30b62 0x136c5154159871a) (w 0x281c0ac89ef0c36 0x1f0c42883330662 0x186a0acc3270652 0x1cb402885b30d3a))) (q (q (w 0x26140ac867b0256 0x2d5c1ca83970e42 0x7940a981e903d6 0x20e40068749039a) (w 0x50c19383050c8a 0x21c39280cb028e 0xb8c1f640518792 0x2d5c0958153820a)) (q (w 0xc9c18283c90652 0x50c00680cb028e 0x8d417182f882b3 0xe2c32386d9097a) (w 0x1f0c428850d0802 0x179c2f88159140e 0x20e40b5832900a2 0x50c19383050c8a)))) (q (q (q (w 0x21c39280cb028e 0x2d9c45e4051801a 0x1460a180510197 0xfb2065c0cb0285) (w 0x109a0acc2dd046a 0x50c1948147050e 0x199c0ef8064833b 0x67428682f3030a)) (q (w 0xdec41e8717035a 0x2d84312419d90a2 0x23743eb822d132e 0x1b8c2f883e707e6) (w 0xe342f684470e42 0x156c3a489ef072a 0x6b40ce8645075a 0x214404387250196))) (q (q (w 0x54a0cec0510286 0xd2413987fb0252 0x19142ad883913de 0xe546188329028e) (w 0x1c94065814300a2 0x71e16f8153810e 0x1f843a383771389 0x6744648153107a)) (q (w 0x54e0a18851035a 0x22c12f8209140d 0x1e84218856b0e8e 0x33144f787e10692) (w 0xe543028c310e42 0x17c0d287f0833b 0xa5c4f7816f1542 0x27145038aed0ad6))))))) (q (q (q (q (q (q (w 0x9c06480c70e8e 0x20e434c823f0186 0x23640e4883d033a 0x30c43bb86d907ee) (w 0x54c1ca83970716 0x32c38b8137035a 0x14442880870e4a 0x1a6403e40278286)) (q (w 0x30d406180d11412 0x9c0a181ad1072 0x9042a88a068193 0x56406184e9138a) (w 0x1c842188645107a 0xd2433f839511ea 0x6b40648cc513de 0x1c940658329028e))) (q (q (w 0x9c0a18851010e 0x1b2c4bc88c8810f 0xeb41ff40c982da 0x22940e389ef1746) (w 0x1f844648bad0fae 0x6b40b686cb0222 0x18143a388510792 0x50c02880c9072a)) (q (w 0x11c401380870196 0x1092013c0270216 0x1d1a028c2ff03e2 0x2c6c06180d30fb6) (w 0xca43e1883d035a 0x9e0a18027064e 0x21e40687b304e5 0x9a064c0a505b5)))) (q (q (q (w 0x166431840cb8012 0x56615b8aca82a7 0x5be4f6877d0fed 0x12ea0cec1910cc1) (w 0x281a0e3c28104ea 0xae424441cb997a 0x6bc0da8232839b 0xdec34a82d9085e)) (q (w 0x6d628a8012835f 0x7460a381450af1 0xb5a0efc5530205 0x67e105820d033e) (w 0x444086812f0015 0x26845b180d30e8e 0x60c023412f8216 0x34c06b8b250e8e))) (q (q (w 0x112408589a10186 0x35e0858105025e 0x42c4d080e9140d 0x5b456c40e981ae) (w 0x268406b80e901a6 0x27ac42340d78216 0x12b41d540e98216 0x3a408581ca825f)) (q (w 0x311c04f826e8307 0x684012409f8306 0xca012c05300ae 0x45c3104053975a) (w 0x14c0858cbd0016 0x129a02bc09f00a7 0xbcc203411783be 0x1408b80a5107a))))) (q (q (q (q (w 0x16085856f0a0e 0x109a08bc8750019 0x12740a386290536 0x271c25680a50152) (w 0x92002cc05000a 0x42c26581310776 0x30345a54025864e 0x942b789b50112)) (q (w 0x42c002810f064e 0x1b0420e4005980a 0x1cb454985eb0e92 0x51c0138141029e) (w 0x42c4b9842107ce 0x104c69485671456 0x15c04f80d7000a 0xbcc10c834e800b))) (q (q (w 0x15e4cb800c804b 0xe9a04fc2030019 0x8b400640d78c92 0xc60188660821f) (w 0x14c0028c0503c5 0x72a074c0e900a7 0x3a402e81dd0236 0x16085800500a6)) (q (w 0x306c0b582b304d9 0x3408387250116 0x51c41c8da30402 0x306c0b1885080a7) (w 0x1c5c0838c010116 0x14c4248cbd026e 0x48c65e82831072 0x81c14a4053801a)))) (q (q (q (w 0xacc1e6808b1882 0x30141be810706f6 0x72c41c802700a6 0x14e1418123197a) (w 0x12aa02ec38d00f1 0xe2a03cc4a90462 0x1d22074c2370d1e 0x1d2204bcc09012e)) (q (w 0x4544168097019e 0x1ae2a4808f00d6 0x23e22580a5094d 0xb6016802f090d) (w 0x32017c2290019 0x2ccc00640978386 0x45617989be814b 0x92c1b8866b0b9d))) (q (q (w 0xa9c11341238582 0x4c64aa86d90dba 0xd9400b86d10499 0x92c1d18c310a82) (w 0x14bc69a4017872a 0x1adc24988e482c7 0x6864f0800c8307 0x5f45658159033d)) (q (w 0x4ee184813a833f 0x70e45588a90f3d 0x1bbc0c2813b1069 0x4ee1c78a03065e) (w 0xd620e5c8a901e5 0x84403241df8862 0xf6c1e7810083c7 0x79e16081a283cb)))))) (q (q (q (q (q (w 0x6720f4c2ab11fd 0xb044df419d85fa 0x3a0f5c8011942 0x1e6414d412f825e) (w 0xd5c2e1852483e3 0x183c12b846f019a 0x80626087690b3e 0x80e45688a90be9)) (q (w 0x81e25683ab1151 0x12b425883ab001d 0x1e6426988ac8413 0x32113c2070417) (w 0x81c3cf419f833e 0x89e11388b6840f 0x73e1f48519039d 0x1e6c25f82fb0339))) (q (q (w 0x20ec19781f10b9e 0x22b420c86490f32 0x28cc2e7419d9112 0x110c2ea82d48453) (w 0x7c2116c4c10a02 0x155c00641f19152 0x8ce250860c8463 0x9ac06a84b903c1)) (q (w 0x4cc69a40d5839e 0x64424d413382fa 0x413c8172839f 0xdbc341872f0d66) (w 0x1bbc1a7821f0446 0x61ca8c31065e 0x5ce0c282f303c5 0xdec45b892712fa)))) (q (q (q (w 0x12e425f80be83c3 0x1eb428686590f3e 0x17dc2eb40bf865e 0x58415041e38366) (w 0xd0c2148a7d0f2a 0x3c0508b01094e 0x17e42fd814b0096 0xaac3cc8793057e)) (q (w 0x1e5c33083730632 0x12b4377879b167e 0xf74197838b0b66 0x22bc41d88b3116e) (w 0x143c0f240a18c92 0x19c20f2c3950c0a 0xbda111c58b0b12 0x12d41f74237838e))) (q (q (w 0xc2120c005001e 0x22aa018c2bb0ca2 0x1edc453424d8cb2 0x6ae0d584f284af) (w 0x3da136c2570499 0xd02077c0ef0bea 0xcac0ab40f789aa 0x1ae035891882af)) (q (w 0x13041168c6f0199 0x8ec17a82b084df 0xab40c48afa8477 0x229a139c8f111da) (w 0x9d645988ab0ad6 0x22cc45b81cd0fed 0x22b410388aa839b 0x92c395812e840f))))) (q (q (q (q (w 0x1d42097c39513e2 0x22ac12683e717d2 0x2fe32480be8497 0x3a2126cc4910a1) (w 0x3a63d589a503b2 0x21420ecc2031155 0x27b407942039026 0x3be25880ee81e7)) (q (w 0x1a5a140c6f50e55 0xcac2f7429793da 0xa760048027064e 0xa8625683ab1299) (w 0x4fe3c6813f0e35 0x7ce3e481f30fb9 0x1f2466c8119103d 0x146c22241198fda))) (q (q (w 0xa8467b41198232 0x1ba40a986608543 0x7320a9c23f0c92 0x283c07e41cd978a) (w 0x64c2d980e8854f 0x1b1c457883b116e 0x5ac197878506f6 0x24c04a818a81d3)) (q (w 0x229c13a87a10692 0x181461887211156 0x29bc0574093872a 0x16cc04340af9166) (w 0xa6c1458c628327 0x15642ba87590096 0x22ac324846908ea 0x12e1ca8c31116e)))) (q (q (q (w 0x320bbc1770019 0x8ac00641c98392 0x836106800c8457 0x320bec17d0019) (w 0x7dc38142759616 0xab6533800c8517 0x14da158c1f717b5 0x2b9c00642b783ee)) (q (w 0x5fe0fb817e8573 0x3216aca290019 0x34dc00642d7883e 0x6e60dc800c85b3) (w 0x3216dcd7b0019 0x7dc5b640298052 0xb7e0fb8b1e85bb 0x3217accbb0019))) (q (q (w 0xabc00640e581ca 0x57e0af800c855f 0x3217cc87d0019 0x102c00642fb88ca) (w 0xc0e516800c85ff 0x320f6c1ed0019 0x814006417982f2 0xc16386800c840b)) (q (w 0x21b2184c33d0019 0x7dc036430d83ee 0x2ce059800c80db 0x320fbc85b0019) (w 0x9dc00640218042 0x7160e2800c84ef 0x32188c36b0019 0x64006431788ce)))))))) (q (q (q (q (q (q (q (w 0x136026800c8033 0x3218dcda30019 0x2c400641bb8376 0xc762aa800c8163) (w 0x320acc1590019 0x4cc00642c98592 0x4ce002800e801b 0x3f2080cd810201)) (q (w 0x312441e40fd9b32 0xc862598708863f 0x1202191c8590fa1 0x5840d4433390b2) (w 0xdec62086e90ad2 0x65c15c41a9856a 0x46c0ee81f700ce 0xbb421240678216))) (q (q (w 0xcde069833e866b 0x422001c6510005 0x58414a808b03a6 0x31042ff84e109de) (w 0x10641bd85cf041e 0xcda19ccb67056a 0x14c0ec433796ce 0x10543a585ff18fa)) (q (w 0x133c3e9832f0b9e 0xad433e83390d7e 0x126c02988a88673 0xd4c11085bb0fa6) (w 0x173c3a585ff01aa 0x22cc4538419065e 0x88615a883b115e 0x88419ec2b50d7d)))) (q (q (q (w 0x1afc45642218672 0x362110c2b50442 0x19e03380cb022e 0x91417e8211069d) (w 0x19444e6829500c2 0xa6c1b88c410b76 0x22cc0b5837b0936 0x18615a883b115e)) (q (w 0x22c04a8c37035d 0xdec620816b052a 0xad406cc34f0426 0x1c3c2918170835f) (w 0x6443d8836906da 0x194410881af10ba 0xd3c61885870c9e 0xe5424d829b06e2))) (q (q (w 0x5c617982b50962 0x12c4085860900c2 0x19f411080670266 0x281c0cb87b480c3) (w 0x646464810b03ee 0x91608b81d30209 0x42c0c88081108e 0x245c17981af1192)) (q (w 0x4cc03088ad1226 0x18633e82210216 0xa420d7c1610419 0x4a41534221845e) (w 0x1f4c5048ba2845f 0x8942ff883505fb 0x70415a84190b9e 0xcbc3778061050e))))) (q (q (q (q (w 0x32ba19cc0610cf6 0x1e6c620879702a6 0xcbc1bd838b0906 0xa1c1538629039a) (w 0xcfe19c80050216 0xd0619c810b0591 0x1e6c0a9883b0125 0x1e5c1bd8c41065e)) (q (w 0x1e5c33680af0716 0x1419f83410716 0x24e15a83390266 0x2be19b8d190065) (w 0x162c179871f0005 0x64c2448d63095e 0x1e6c3c286ef056a 0x30c4043832f0f5a))) (q (q (w 0xe2c59f8139072a 0x76c01880008007 0x247c40482f30122 0x21c12081390006) (w 0x31046188b3f04e6 0xe2c377879b0f5a 0x2bc197837b072a 0x18426e82a7039a)) (q (w 0xce409980050216 0xa000c093056a 0x73413980870482 0x4cc002810b01fa) (w 0x30c4197879b0672 0x1ba001c341072a 0x5740a585110a26 0x27440188241043e)))) (q (q (q (w 0x242c47682f315be 0x22cc42e891f1262 0x1bbc3cd87ad0006 0xce40008341065e) (w 0x18433d829d056a 0xe32489768003 0x8fc6be84850f29 0xcbc3cd84830006)) (q (w 0xe2c3cb837b1882 0xd3c16881fe8007 0xa443638b2901d2 0x271c1bd8c4102d6) (w 0x1840b582950116 0xad4001837b1882 0xce409980010b96 0x22cc14f89308007))) (q (q (w 0xcbc37782b50006 0x6030867b0002 0x22c0488bef0fed 0x13bc3e98161052a) (w 0x31042b4820f044a 0x1614318400386f6 0x216418b40318b16 0x89402987d280c3)) (q (w 0xc2b48819001e 0x21e19786ef179e 0xe2c3cb80310275 0x1f4c50486ba8063) (w 0x24e45686c9023a 0xcca030c10b00c1 0x8fc01840af85e6 0x3a613688ac8063)))))) (q (q (q (q (q (w 0x274414a81610d81 0x4840cb872481fb 0x40d48226823b 0x16dc01f4139850e) (w 0x22dc10580f30396 0x65201fc8ad04ae 0x8942b440f3997a 0xa1c0d4803e8277)) (q (w 0xbf42ff403f8272 0x22dc20c85cf044a 0x3ca09cc2870f32 0xd42079c157024a) (w 0xfc00080f30bfe 0xfc001800e807f 0xc445b82870f32 0x18404940038b96))) (q (q (w 0x234025403f8006 0xfc09985950b96 0x1860008003115e 0x1f4c5d18b250095) (w 0x22bc03088190222 0xc09985950b96 0x2ba01fc03f0002 0xe01f80030216)) (q (w 0x22aa01fca091541 0x14341f383f308b6 0xfc4f6816f078e 0x1e6445680530fa6) (w 0x1aec1fe403f850e 0x22ac63e80d3114e 0x1de41e3850d07ce 0x22b401f800f1152)))) (q (q (q (w 0x206201fc2870f32 0x192401f85ff051e 0xc414388ad0f32 0x91404040318b96) (w 0xfe08580670322 0xfc3da81f7108d 0xa018c0030062 0xe14e80310cf6)) (q (w 0x702018c473116d 0xa1c239832f0dde 0x7f434c403f8006 0x22c3748c290186) (w 0x8fc1bd832d1882 0x17fc600804a80c3 0x42ca85cb069e 0xad401f81330216))) (q (q (w 0xc45b8219115e 0x1a540fc89d08097 0x2be17986f91882 0xc15a80610095) (w 0x12e33d803f807e 0x42ca82870339 0x12c01f833d0c12 0x3ce00281f08097)) (q (w 0xa1c07982b500c1 0xdea001c04b0006 0x19ec001404b815e 0x6fc0364003807e) (w 0x5fa01fc4c10362 0x18604581f50686 0x240410882ef039d 0x23bc20c85cf10ca))))) (q (q (q (q (w 0xdb424d406d856a 0x1b448d89011096 0x1b615a800f11de 0x3d404c838316d5) (w 0x183c0df85d5000e 0xa626082d70052 0x19f40ca86750055 0x229a014c4c10052)) (q (w 0x12c403688b70046 0x8e15a8879001e 0x8c16f806d040d 0xa401f84c10b2a) (w 0x4001828700fa 0x42404586e48047 0x61a04cc0d300db 0x113c145815504b6))) (q (q (w 0x8b4137815b0b86 0x2be03e80290982 0x1d2c2e782f303b1 0xa401f832f056a) (w 0xc01180af00fa 0x28ba011c2870002 0x13e41ce80cd0706 0xac116815b0562)) (q (w 0x1f426080290046 0x8e00182870002 0xdec1b88c410441 0x5842d88640807f) (w 0xfe260803f0936 0x250c320819b0515 0x66417b40f38982 0x3d6060827f1546)))) (q (q (q (w 0x22c03086930529 0x3d6143816101ea 0x3043c08a2700c1 0x3d432081a70b62) (w 0x130408d84b103ba 0xa1c07981330216 0x9448d4061856a 0x3dc15a8061115a)) (q (w 0x1f40148023000a 0x1614380010006 0x9609984b1007d 0x1aa42e086510cc1) (w 0x84c08f86a50df6 0xd3c3cd82170422 0x12d4179832f015a 0x18242ca8133096e))) (q (q (w 0xfc4898853115a 0xa415a8025120a 0x14057807d0046 0x1614380010006) (w 0x8b40ad80ab0561 0x42c01480050056 0xc260807d0046 0x1f92000c001050e)) (q (w 0x92c07440038d0e 0x49c08280c3164a 0x100c15987d30fee 0xcbc3c288ad010e) (w 0x445a83950c0a 0x160188139116e 0x8e0458b2b0545 0x229c21d87d3138e))))))) (q (q (q (q (q (q (w 0x17cc14387990592 0x1e146208001116a 0x22dc049832f06f6 0x1f4a002c0050216) (w 0x17fc50483fb0d76 0x1e6410a834f003e 0xcbc2f9841d0f0a 0x22d445b80050432)) (q (w 0x4143883b115e 0x41a00fc33d000b 0x8e08580010046 0x3f2012c1690529) (w 0x1415a810b08e2 0xdec620832f0dde 0x92002c265003e 0x19ec002401f812a))) (q (q (w 0x35fc3358370804b 0xec2ff831f13da 0xcbc37782870f32 0xa619e8025115a) (w 0xad401140318126 0x8e014837b1882 0xfe099810b01b1 0xc3c01f8171122d)) (q (w 0x8c17982230512 0x1eb400286090062 0x1ac099810b065e 0x9601280290002) (w 0x15dc016801f0479 0x88c09e868b0eb6 0x3ac10882130fa2 0x12c14482f3076a)))) (q (q (q (w 0x165415a8031036e 0x310419787ad004a 0x8c099837b0d2a 0x19ec014800100d6) (w 0x160238001800a 0x61200fc305033d 0x2d3c15c402380fe 0xc6a012cb6705b2)) (q (w 0x41a014c62301da 0x11c085802d860a 0x1f4c3c9813a8063 0x79c009403f916e) (w 0x79c411404b8292 0x1a041c2855f1002 0x1be4302804b001e 0x97c012837b072a))) (q (q (w 0x271c01f81090186 0x1433e83050daa 0x2d540cc82368097 0x183c0dc869b00ee) (w 0xc1408486d50096 0xc433e800516ce 0x94014404b8002 0x1400f804a8053)) (q (w 0x152030c09b0097 0x2d5409a8037021e 0x1d0c06782a90dd6 0xb40dc831b00ea) (w 0x1e41aa80cd0212 0x22b2016cb67060a 0x77c41240378386 0x33c0318055920a))))) (q (q (q (q (w 0x3c18281090636 0x1427e8061006e 0xcec58c8ace80c3 0xb40dc835500ee) (w 0x403080790cde 0x1418281090096 0x7a2016c04b0cf6 0xa8c68481b9019e)) (q (w 0xb401286231396 0xaba016c0050792 0x1dc34d81c702ee 0xc14084860f0372) (w 0xb4025802916ce 0x7c0024029800a 0x7e00080310052 0x7c014cda110f1))) (q (q (w 0x96403a82b6805b 0x20f2018c0a91396 0x210a025c01f014e 0x97c36a88ef0a8a) (w 0x1bbc02580a30072 0x14016801f065e 0xb7414e8aae805b 0x7c002802d0216)) (q (w 0x12e207889e8073 0x6dc20283e70699 0x246410c801d0e6e 0x22b448d89170dae) (w 0x7c1c58b3f0072 0xc341ec8842803b 0x1b54095803f1652 0x2c72030c10704be)))) (q (q (q (w 0x184051809d19e6 0xc46d0801d001e 0x96200ec01f000a 0xc605489cb0a72) (w 0x23bc030809d0f25 0x782030c8b7115a 0x36840308001081e 0x1400f801d0072)) (q (w 0x41c0518748803b 0x282401a40618216 0x2e7425b849680eb 0x30c03a87d10616) (w 0x41c5d281050146 0x7c03081330216 0x7601c8005003a 0x31c15e80b501f5))) (q (q (w 0xbc423686df0a1e 0x1bbc1ca89f10d42 0x18c05e4039865e 0xeca03ac005003a) (w 0x35c20382bf0422 0xbcc41a893d0632 0x214c2e5860900f3 0xaac2978a0680fb)) (q (w 0x1bbc00f807d106a 0x74031832f0f5a 0x7433d800500ea 0xbcc2fb806480fb) (w 0x1a041c285d9080a 0x245c48981b70062 0xe3c3b9837b1232 0x18c00e80010cf6)))))) (q (q (q (q (q (w 0x7c002807d00ea 0x281c0518c468063 0x11c031867b00cb 0x76000801d0062) (w 0xa9459185a70c19 0x2544557836301ba 0x7c16f839f0656 0x12400e4031803a)) (q (w 0x208c090898c8093 0x45440981eb0556 0xdc00782f3031a 0x7410480310092) (w 0x80a03ac67d000a 0x3c01880750012 0x1d633e80050092 0x200a03ec1211749))) (q (q (w 0xbcc324807d01ce 0xdc007807500aa 0x1433e80310092 0xc4100801c8063) (w 0x2cba018c67d000a 0x8241d183e712ea 0x7aa01bc005003a 0x3c00b82f3049a)) (q (w 0x1c44548820714c6 0xcbc1d1879b07ce 0x16541e48209025e 0x281a00bc037003a) (w 0x45201bcad915de 0x1f415088030582 0xdc48287e1104a 0x5c4568919036e)))) (q (q (q (w 0x740188595003e 0x1a424a4017800a 0x1265578037889e 0x15600b80050b3e) (w 0x1d5415584cf0d69 0xf9c4ba8aaf0a5e 0x82409783a31522 0x5c002801d003e)) (q (w 0x6dc0b9405580aa 0x22b4489891906f6 0xc400f80550002 0x2cdc14d4017802e) (w 0x1fb2018c6490ab2 0xb202ac80103be 0x211a00bc0170cf6 0x2fe40a3402d974a))) (q (q (w 0x11c085801f05be 0x652034c001002e 0x42c01640759a5a 0x2abc20a870080ff) (w 0x1fc69687131492 0x101a043c10b0792 0x152049c5ff18f2 0x4cc049810d174a)) (q (w 0x1d4034802b0026 0x11c043810b02ae 0x19ec00e8001002e 0x5c0008047010e) (w 0x17cc0de4069803a 0x22d445b821904f2 0x2541918060812b 0x1bbc3c287ad0bfe))))) (q (q (q (q (w 0x1d4034801f065e 0x42c000804702ae 0x21c33d801d002e 0x400e8017008e) (w 0x40258888802f 0x1944488106803b 0x2a74235401f8216 0x5c054854302fa)) (q (w 0x1861558d348097 0x2fac4014065906a 0x252c3ef8c2b19ea 0x2324032406982ca) (w 0x22b419786ef009a 0xa40008da1112a 0x20940f388028053 0x1f7c0078283180a))) (q (q (w 0x1be43cd816500d2 0xe5c1bd832f151a 0x239c4568001112a 0x27a4025404d802e) (w 0x79c0ba4065802e 0x8bc2ff8013084a 0xa7419786ef0052 0x1d60508029011a)) (q (w 0x1f2c308878b06e5 0x8c1cb89850b66 0x5c05080750006 0xe0028065001e) (w 0x1c944248cf30cfd 0x271c615808b0146 0x5c032800f0006 0x1f22001c0050052)))) (q (q (q (w 0xfc2b481a3044a 0x2dc15580bb0292 0x271c235834500ee 0x1401480a913ae) (w 0x5c001837b0df2 0x22cc13087d2807f 0x2a03ac017114e 0x29f400a818b00b6)) (q (w 0x1f741a4856b0f42 0x27d40c282250fb2 0x25041ca86051862 0x5c1cb89850b66) (w 0x474404400b938e 0x15a421282c114ea 0x1d400587e5044a 0x2e1cb8a8d138e))) (q (q (w 0x5647281890869 0x541a48caf0925 0x2c045809d07d6 0x1e5c01f800f0cda) (w 0xc1ca838b1862 0x99400280170052 0x31c07f86de8007 0x2e3ee87c905e2)) (q (w 0x2aba00ac29d0091 0x1400a87570836 0x56001859f0006 0x58a01fc0b70111) (w 0xfc2ff85cf0556 0x2aba01fc029053a 0x1e4c3324049816e 0x271c61580a9178a))))))))) (q (q (q (q (q (q (q (w 0x16e45980750b66 0x8c18a822503e5 0xdec34a86f90bfe 0xe54302832f0f5a) (w 0x1d616c89c68047 0xe5c546805b0046 0x5401f832f0f36 0xa400280030092)) (q (w 0x10440d987608047 0x31c3f082bb0472 0x24d418a818f071a 0x249c45b88f1121e) (w 0x8c245882f04a2 0xdec37c80010092 0x5c01f83950c0a 0xa40018015000a))) (q (q (w 0xd240d78a7c8007 0x18f446e88bd11aa 0xe5c4c280030196 0x74001c005002e) (w 0x765fc8aae802b 0x5c65940238256 0x2aba02dc003007f 0x54095807785ba)) (q (w 0x16a00ac0290006 0x541dc8003081e 0x237200ac003002e 0xc00a88a5081e) (w 0x1242ff81aa8007 0x99401480050006 0x5c0008bb4802b 0xc0ab80148053)))) (q (q (q (w 0x566d0804c8007 0x42c026cba50101 0x16e0008003008e 0x402380750029) (w 0x11c08580768103 0x1de04080010006 0x20640582c113a1 0x174c019c0490065)) (q (w 0xc0238077002a 0x1d5455740158002 0x11c085802d0093 0x15203bc0010006) (w 0x4c086809312f2 0x8c02481330056 0xc023801500ee 0x6dc3f040158002))) (q (q (w 0xd403d80810026 0xcbc377821912f2 0x8c00a80750092 0x4001804700ee) (w 0xc2e98046802b 0x5402d40238002 0xc00080470066 0x561328023002a)) (q (w 0xbcc37782790461 0x33cc6a1832f092e 0x2374192832b0046 0x5445281330012) (w 0xe0018001008e 0xbcc58381d50f61 0x1eb413581850632 0xe5419789f10dde))))) (q (q (q (q (w 0x8e33d8002802b 0x422015c1d30d75 0x43c2778cfb05b2 0x18c24840338006) (w 0xac2ff8033006b 0xce0018117000a 0xafc10e80110ce1 0x38c28f86490632)) (q (w 0x20942b687df062a 0x1eb416988ad10a6 0x5c19786ef0e96 0x3c2ff80030c12) (w 0x1404e80650eea 0x34b40318a068023 0x17fc01a40558242 0x14008803580aa))) (q (q (w 0xbcc32480e68023 0x4fa02ac8ad1006 0x3c67b80550132 0x44002801700ca) (w 0x20c401405b8b96 0x1d2c07c8075915a 0xcbc03bc0170dde 0x172c008805b00f7)) (q (w 0x18c00240118066 0x9ec0c0859c80b7 0xd2458381e3152a 0x1b5c48c82f30632) (w 0x22b442988e7122e 0x14032800f00b6 0x261419787ad0dde 0x16e00b83970eee)))) (q (q (q (w 0xcbc02d803500ed 0x4601980050022 0x225c44a8015111d 0x5c0008889106e) (w 0x22b44298078802b 0x1eb437780030c12 0x542e58063065e 0x117403740338022)) (q (w 0x19cc31781d70f62 0x8ec324818505e6 0x24640db85dd0712 0x214c47389170dae) (w 0x1eb43cd88ad1226 0xe5c3bb8985065e 0xd600b838b0f2e 0x16e3ec8727103d))) (q (q (w 0x5401980630069 0x1ca43ec40118022 0x179417a40158ffa 0x18340598d590a0a) (w 0x28c06480dd02b2 0xc00b81c5155e 0x2e4166403382fa 0x56458b808f006b)) (q (w 0x2cc054804b05b6 0x5f401984f11816 0xc0088017000a 0x143c06380188067) (w 0x1fd440b84c305e2 0x5f444488951126 0x45c0fb802b00ae 0xd7200cc0030002)))))) (q (q (q (q (q (w 0x18942118bcb15a2 0x17141628c0b0bc2 0x1c18482f5055a 0x28c0ac83030c1a) (w 0x5c0e2800d155e 0x2c5a003c17d0006 0x8cc2538159006a 0x2cc054804b05b6)) (q (w 0x1c2788c0b0b5e 0xcc00c800502fa 0x1e0018011002e 0x3312006c1270039) (w 0x127c02a40198192 0x124009801919ee 0x360028011001a 0x1dd41698a81001d))) (q (q (w 0xcbc3a58017013a 0xfcc09187c68023 0x272c0078cf71096 0x4400a811901a6) (w 0xa400b832f0e96 0x1f7a008c007001a 0x3400888ad04e2 0x49c527400d800e)) (q (w 0xe2008c6f1052e 0x328466c87ef100a 0x1ab400940158986 0x3400280490022) (w 0x209417884908023 0x340248011115a 0xf45574011800a 0x1040054019800a)))) (q (q (q (w 0xcbc3778015013a 0x5c042803f00b6 0x1400680070032 0x1c00883b10022) (w 0x1f843e44007802e 0x1a005c0410fba 0x772003c0030cf6 0x11c01e85d303de)) (q (w 0x360118001000e 0x1c000807f008d 0x60a003c023001a 0x94a006c3951862) (w 0x1b400740118152 0x1d400380d30022 0x4467b832f0dde 0x140698db5000e))) (q (q (w 0xdc03085ce8023 0x442ff8007000a 0x12403e807a8023 0x58a008c0050022) (w 0x17fc2e782ab000e 0xc33d80050022 0x42c024804c800b 0xb40028001008e)) (q (w 0x400280470216 0x2322002c0030cf6 0x4002888d00c6 0x1dd40b68498800f) (w 0xb046a1874b173a 0x16c4258849b065e 0x331400780070ac6 0x223400483310656))))) (q (q (q (q (w 0x1446480170002 0xca4018853c8023 0x126c1608b9d118a 0xcbc3cd865f0c8e) (w 0xcac2b185b10022 0x232425880170662 0x24662800f000e 0x560008005111a)) (q (w 0x6dc09081270015 0x2e7400a88d9020e 0x12c424d82c11a86 0x1c11885630b62) (w 0x23240088cc5001e 0x2419283310656 0x22f44528001111a 0xc33d8017000a))) (q (q (w 0x2001c2cf0003 0x13f40104005863a 0xad442a40078002 0xcbc3cd889d0696) (w 0x4612780008017 0x200ac3010001 0x131400040178392 0x7607080008033)) (q (w 0x2010c0df0001 0x344000402385c6 0xae06d80008053 0x2016c2e50001) (w 0xbac000403185ce 0xd612a80008067 0x201bc0970001 0x273c0004039948a)))) (q (q (q (w 0xfe22c8000807b 0x2f8a020ccc90001 0x2c5400040038006 0x12e16a80008093) (w 0x2026c0a50001 0x16b40004055848e 0x16e6d2800080af 0x2030cda70001)) (q (w 0x1734000406581ca 0x1d631b800080df 0x203bc2f90001 0xbfc000407985f6) (w 0x1f6163800080f7 0x203fcac30001 0x7b400040818c36 0x2163e180008107))) (q (q (w 0x2043c6430001 0x9f40004089840a 0x23e3298000811b 0x2049c2770001) (w 0xef400040958f9e 0x2661318000812f 0x204dc2e90001 0x6ec00040a184d2)) (q (w 0x29617080008147 0x2053c0b10001 0x13d400040a9993a 0x13413a815e8003) (w 0x13f4053404d812a 0x5c03c80750112 0xb40a8830680eb 0x138401780550113))))))) (q (q (q (q (q (q (w 0xbd403e8075003a 0x27a40a1401d802e 0xbb4481834480eb 0x32fc03a863b00b6) (w 0x1b5c348405b803a 0xcc04f8311046a 0x741c5879700b6 0xd402b857880b7)) (q (w 0x15419a8030806b 0x16c107802f0456 0x7600e8757006a 0x4b4017c03b113d) (w 0x23942d0890e806b 0x35430f8a1080ab 0x242c486803b0ae6 0x224c472884f120e))) (q (q (w 0xcbc3a5837b0df2 0x24a02bc397130a 0x1c44dd810301e2 0x1dc047809504ba) (w 0x8400b807b00f2 0x1cac098874e802f 0x11c27f85070962 0x3c084808b00e6)) (q (w 0x840fd80a10042 0x16e27e80a1002e 0x1041c281ad0809 0x246411482ed012e) (w 0x28400b805b122e 0x5e0108c3509fa 0x28400b80050c45 0x10c412480be8083)))) (q (q (q (w 0xa04077860900ae 0x19b4197874b001e 0x284002838b0f2e 0xf44218821a80af) (w 0x246402dc8e70692 0x15c44a8917120a 0x1041c586dd0f2e 0x28400b8005001e)) (q (w 0x15e05086228083 0x366408180290225 0x34161808b17de 0x15c00780470642) (w 0x12c405080050216 0x5c0508041001e 0x245c02d8904801b 0xe2c36e8797001a))) (q (q (w 0x104035804700ae 0x2840078017000a 0x3c258806c801b 0x26a00bc0210142) (w 0x106006822905da 0x8461a8021002e 0x15e0028056802f 0xac0148d810e55)) (q (w 0x26c176803a80b7 0x16c19786ef001a 0xcbc3a5800f008e 0x102006c0a1002e) (w 0x34114845f0052 0x41404c8002801b 0x15c442440178216 0xac06180610072))))) (q (q (q (q (w 0x3600b800c8077 0x23dc3c2879b00d1 0x3684473832f0142 0x84012801d0106) (w 0x33dc35b401d801a 0xc084808b013a 0x21c031890511ee 0x7c006801d0142)) (q (w 0x50c047400d801a 0xbb453f8030803b 0xcbc377800b006a 0x10a433d838b0f2e) (w 0x3433d80068017 0x2d2c03984fe800f 0x32fa00fc0210212 0x84003801f0016))) (q (q (w 0x6d40274007801a 0x6a005c0c30052 0x4a409286af179e 0x15c02a800b020a) (w 0xe5c377879b130a 0x1c002867b065e 0x16050800f001a 0xebc04885bf0f8d)) (q (w 0x1e6c00783af0d9a 0x1640094007865e 0x3403f81250d5e 0x6e366889e8017) (w 0x8d401882ed0625 0x18a4003801b0526 0x1be4620879b0a56 0x2e8c050837b065e)))) (q (q (q (w 0x1e006867b001a 0x53c0a8814d02f5 0x14006c02b0142 0x30d4002c0070016) (w 0x2e0a3804a800f 0x21241ca843100b9 0x3c00680390e92 0xac00580c30142)) (q (w 0x42c00380210592 0xcc62a8005800a 0x59a003c0050152 0x1c01581410046) (w 0xac0a0820d000a 0x5e414c4005800e 0x1bc01e867c800f 0x2e00280a30032))) (q (q (w 0x3600280a10149 0xba00cc0730211 0xcbc3778c35051a 0x19433e82ed1746) (w 0x1400581550146 0x2c01581948017 0xdc003400b800a 0xfa002c00b000a)) (q (w 0x3400281d10056 0x28cc0fb82d2800b 0x27c417685cf0c52 0xa1425d8019072a) (w 0x19400a867b0022 0x14050800f02aa 0x1661a800b001a 0x34002802b0c1d)))))) (q (q (q (q (q (w 0x140068086800b 0x1cb43198a06800b 0x2aba003c8511092 0x33dc14d400b8056) (w 0x74024862915d6 0x345778aae801b 0x1c5c09b8050801b 0xac06180610006)) (q (w 0x4a001c017001a 0x2e8c5948243138a 0x30d400280030cf6 0x53c0a180888007) (w 0xc0158029028a 0xac1a380608007 0xac01d8748801b 0x42c0068104801f))) (q (q (w 0xbb4000860e801b 0x18a400185cf0003 0x360068003010e 0x3400182cb0c1d) (w 0x1bbc00086b08027 0x4c0018005065e 0xc3074001802e 0x6006800104ce)) (q (w 0x404e800b0119 0xca4000c00d0006 0x1600480008007 0x2004c3270001) (w 0x233c000400b9082 0x4e0028026801b 0x1a00ac29d0001 0x14042839513e2)))) (q (q (q (w 0x402003c0090006 0x42c08280c30052 0x5446c838d000e 0xe5430288c5117a) (w 0xc0008005010a 0x3c5d140078012 0x2fcc275400f802a 0x1c007856507ea)) (q (w 0x5446c8397151a 0x4c000872d117a 0x1e7c4624007800a 0x446484b1010a) (w 0x17a007c0090006 0x20740d281e5018a 0x230404080530ff6 0x21446288bd0266))) (q (q (w 0x4006800b1192 0x14fa005c0090006 0x41406180291b02 0x114005800f0216) (w 0x2144628b570086 0x5446c83950c0a 0xc0008005117a 0x16003867b0012)) (q (w 0x23044648067001d 0x400380050142 0x30c2af80108017 0x1094176804d005a) (w 0x83c17b881d0222 0x68413a803d041a 0xe54302800b09d6 0x45c05085651182))))) (q (w 0x214462838d000a 0x22f4003801511b2 0xc00480010026 0xc5b380008007) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h7 h31 h32 h55 h59 h60 h61 h62 h67 h69 h79 h95 h96 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3930,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1156,Z2030,Z2782⟩,⟨⟨Z486,Z4028,Z486,Z486⟩,(R u82 Z1329 82),Z2171,Z3318⟩,⟨⟨(R (R u79 (R Z772 u71 71) 79) u111 111),Z4120,(R (R u79 (R Z772 u71 71) 79) u111 111),(R (R u79 (R Z772 u71 71) 79) u111 111)⟩,Z1532,(R (R Z2326 u111 111) u125 125),Z3635⟩,⟨(R Z966 u67 67),(R u98 Z1840 98),Z2539,Z3817⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3950,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1199 32),Z2057,(R u128 Z2903 128)⟩,⟨⟨Z548,Z4047,Z548,Z548⟩,(R Z1388 u95 95),Z2211,Z3456⟩,⟨⟨(R u79 Z804 79),Z4142,(R u79 Z804 79),(R u79 Z804 79)⟩,(R u34 (R u1 Z1668 1) 34),Z2351,Z3686⟩,⟨(R u82 Z1008 82),(R Z1900 u69 69),(R (R Z2619 u55 55) u59 59),Z3861⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3990,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1256,Z2094,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z616,Z4082,Z616,Z616⟩,(R u60 (R u32 Z1413 32) 60),Z2241,Z3538⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R Z1745 u66 66) 98),(R u63 Z2394 63),Z3738⟩,⟨Z1048,(R u98 Z1944 98),Z2670,Z3884⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4007,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1288,(R u34 Z2128 34),(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨Z663,Z4098,Z663,Z663⟩,Z1481,Z2278,Z3589⟩,⟨Z917,(R Z1796 u67 67),(R u128 Z2475 128),Z3787⟩,⟨(R u18 Z1094 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2733,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3934,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2040,Z2859⟩,⟨⟨(R Z510 u66 66),Z4034,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1343,Z2177,Z3327⟩,⟨⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z4126,(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,(R u32 Z1617 32),Z2330,Z3642⟩,⟨(R u18 Z972 18),Z1855,(R u34 (R u18 Z2560 18) 34),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3954,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1212,Z2064,Z2921⟩,⟨⟨(R u79 Z557 79),Z4054,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨⟨(R u79 Z810 79),Z4146,(R u79 Z810 79),(R u79 Z810 79)⟩,(R u98 (R u65 Z1694 65) 98),Z2362,Z3699⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),(R (R Z2641 u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨(R u7 Z362 7),Z3994,(R u7 Z362 7),(R u7 Z362 7)⟩,Z1264,Z2102,(R u62 (R u60 Z2966 60) 62)⟩,⟨⟨Z637,Z4086,Z637,Z637⟩,(R (R Z1443 u96 96) u124 124),Z2253,Z3547⟩,⟨(R u18 Z894 18),Z1763,Z2435,Z3756⟩,⟨Z1064,Z1958,(R Z2699 u124 124),Z3896⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4011,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1299 18),(R u34 Z2137 34),(R u62 Z3195 62)⟩,⟨⟨Z675,Z4106,Z675,Z675⟩,(R (R Z1497 u95 95) u125 125),Z2294,Z3595⟩,⟨Z934,(R u34 Z1802 34),Z2479,Z3794⟩,⟨(R u82 Z1108 82),Z2013,(R (R Z2748 u119 119) u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3941,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 Z1184 32),Z2045,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z522,Z4039,Z522,Z522⟩,(R (R Z1363 u31 31) u59 59),(R Z2191 u59 59),Z3335⟩,⟨⟨(R u32 Z791 32),Z4130,(R u32 Z791 32),(R u32 Z791 32)⟩,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u62 Z2335 62),Z3661⟩,⟨(R u18 Z983 18),Z1868,(R u98 (R u82 Z2586 82) 98),Z3832⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3958,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1227,Z2076,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z572,Z4058,Z572,Z572⟩,(R u32 Z1399 32),(R u60 Z2229 60),Z3496⟩,⟨⟨Z818,Z4154,Z818,Z818⟩,(R u98 Z1730 98),(R Z2376 u126 126),Z3716⟩,⟨Z1027,(R u34 Z1918 34),Z2647,Z3875⟩⟩,⟨⟨⟨(R Z400 u71 71),Z3998,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1271,Z2112,(R u62 (R u60 Z2978 60) 62)⟩,⟨⟨(R u79 Z647 79),Z4090,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1452,Z2262,Z3564⟩,⟨(R u82 Z903 82),Z1769,Z2453,Z3762⟩,⟨(R Z1075 u69 69),Z1963,Z2710,Z3901⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4020,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1308 18),(R u98 Z2152 98),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z713,Z4110,Z713,Z713⟩,(R u32 Z1503 32),(R Z2302 u61 61),Z3615⟩,⟨Z938,(R u98 Z1826 98),Z2488,Z3801⟩,⟨(R u82 Z1115 82),Z2019,Z2753,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3945,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1191 32),Z2052,(R u128 Z2896 128)⟩,⟨⟨Z541,Z4043,Z541,Z541⟩,Z1369,(R Z2196 u59 59),Z3417⟩,⟨⟨Z795,Z4136,Z795,Z795⟩,(R (R u32 Z1632 32) u64 64),(R u62 Z2343 62),Z3670⟩,⟨(R u82 Z998 82),Z1880,Z2598,Z3854⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3984,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1239,Z2088,Z2948⟩,⟨⟨Z610,Z4062,Z610,Z610⟩,(R u60 Z1404 60),(R u60 Z2235 60),Z3517⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4162,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u98 Z1737 98),(R Z2381 u126 126),Z3724⟩,⟨Z1039,(R u98 Z1937 98),(R u60 Z2655 60),Z3880⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4003,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1280,Z2117,(R u60 Z3086 60)⟩,⟨⟨Z654,Z4094,Z654,Z654⟩,(R (R Z1470 u31 31) u61 61),(R Z2274 u124 124),Z3575⟩,⟨(R u82 Z910 82),Z1780,(R Z2460 u64 64),Z3773⟩,⟨(R u18 Z1083 18),(R Z1979 u55 55),(R (R Z2724 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨(R u65 Z452 65),Z4024,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),(R u98 Z2161 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z721,Z4116,Z721,Z721⟩,(R u62 Z1510 62),Z2320,Z3619⟩,⟨Z950,(R u98 Z1836 98),Z2513,Z3808⟩,⟨Z1130,Z2026,(R u62 Z2767 62),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3931,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1176 u71 71) u95 95),Z2031,Z2783⟩,⟨⟨Z492,Z4029,Z492,Z492⟩,(R u82 Z1331 82),Z2172,Z3321⟩,⟨⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z4121,(R (R (R u79 Z773 79) u95 95) u111 111),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,Z1534,(R Z2327 u125 125),Z3637⟩,⟨(R Z967 u67 67),(R u98 Z1841 98),Z2541,Z3823⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3951,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1200 32),Z2059,(R u128 Z2905 128)⟩,⟨⟨(R u79 Z550 79),Z4051,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2217 u111 111) u123 123),Z3458⟩,⟨⟨(R u79 Z805 79),Z4143,(R u79 Z805 79),(R u79 Z805 79)⟩,(R u34 (R u1 Z1669 1) 34),Z2356,Z3691⟩,⟨(R u82 Z1009 82),(R Z1901 u69 69),(R (R Z2620 u55 55) u59 59),Z3862⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3991,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1259,Z2096,(R Z2963 u125 125)⟩,⟨⟨Z618,Z4083,Z618,Z618⟩,Z1423,(R u60 Z2242 60),Z3539⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R u63 Z2396 63),Z3739⟩,⟨Z1051,(R u98 Z1948 98),Z2679,Z3885⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4008,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1290 18),(R u34 Z2131 34),(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4103,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1490,Z2281,Z3591⟩,⟨Z922,Z1799,Z2476,Z3789⟩,⟨(R u18 Z1095 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2736,Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3935,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2041,Z2871⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,Z1344,Z2179,Z3328⟩,⟨⟨Z777,Z4127,Z777,Z777⟩,(R u32 Z1618 32),Z2331,Z3644⟩,⟨(R u18 Z973 18),Z1860,(R u34 (R u18 Z2561 18) 34),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3955,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1215,Z2065,Z2922⟩,⟨⟨(R Z562 u67 67),Z4055,(R Z562 u67 67),(R Z562 u67 67)⟩,Z1394,(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨⟨(R u79 Z812 79),Z4147,(R u79 Z812 79),(R u79 Z812 79)⟩,(R u98 (R u65 Z1695 65) 98),Z2364,Z3703⟩,⟨Z1021,(R u34 Z1910 34),(R (R Z2642 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨Z397,Z3995,Z397,Z397⟩,Z1265,Z2103,(R u60 Z2969 60)⟩,⟨⟨Z638,Z4087,Z638,Z638⟩,(R (R Z1445 u96 96) u124 124),Z2254,Z3553⟩,⟨(R u18 (R Z900 u2 2) 18),Z1764,Z2446,Z3758⟩,⟨(R Z1070 u69 69),Z1959,Z2700,Z3898⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4012,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1302 18),(R u98 Z2145 98),(R u62 Z3196 62)⟩,⟨⟨Z694,Z4107,Z694,Z694⟩,(R (R Z1499 u95 95) u125 125),(R Z2297 u61 61),Z3596⟩,⟨Z935,(R u34 Z1810 34),(R u128 Z2480 128),Z3795⟩,⟨(R u82 Z1109 82),Z2014,(R Z2749 u119 119),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3942,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 Z1187 32),Z2046,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z528,Z4040,Z528,Z528⟩,(R (R Z1364 u31 31) u59 59),(R Z2193 u59 59),Z3337⟩,⟨⟨Z792,Z4133,Z792,Z792⟩,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u62 Z2337 62),Z3665⟩,⟨(R u18 Z985 18),Z1874,(R u98 (R u82 Z2587 82) 98),Z3833⟩⟩,⟨⟨⟨Z288,Z3981,Z288,Z288⟩,(R Z1230 u96 96),Z2077,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z578,Z4059,Z578,Z578⟩,(R u32 Z1400 32),Z2230,Z3498⟩,⟨⟨Z821,Z4155,Z821,Z821⟩,(R u98 Z1732 98),(R Z2378 u126 126),Z3718⟩,⟨Z1032,(R u34 Z1922 34),(R u60 Z2652 60),Z3876⟩⟩,⟨⟨⟨(R Z401 u71 71),Z3999,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1273,Z2114,Z3001⟩,⟨⟨(R u79 Z648 79),Z4091,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1453,Z2267,Z3570⟩,⟨(R u82 Z906 82),Z1770,(R Z2456 u64 64),Z3763⟩,⟨Z1076,(R u7 Z1965 7),Z2719,Z3902⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4021,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1311,(R u98 Z2154 98),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z718,Z4111,Z718,Z718⟩,(R u62 (R u32 Z1504 32) 62),Z2307,Z3616⟩,⟨Z940,(R u98 Z1827 98),Z2499,Z3803⟩,⟨(R u82 Z1120 82),Z2020,(R u62 Z2755 62),Z3922⟩⟩⟩,⟨⟨⟨⟨Z141,Z3947,Z141,Z141⟩,Z1192,Z2053,(R u128 Z2899 128)⟩,⟨⟨Z542,Z4044,Z542,Z542⟩,Z1370,Z2198,Z3439⟩,⟨⟨(R u32 Z796 32),Z4137,(R u32 Z796 32),(R u32 Z796 32)⟩,Z1659,(R u62 Z2345 62),Z3680⟩,⟨(R u82 Z999 82),Z1881,Z2604,Z3858⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3985,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1242,Z2089,Z2958⟩,⟨⟨Z612,Z4079,Z612,Z612⟩,(R u60 (R u32 Z1407 32) 60),Z2236,Z3521⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R u63 Z2385 63),Z3733⟩,⟨Z1043,(R u98 Z1938 98),(R u60 Z2656 60),Z3881⟩⟩,⟨⟨⟨Z406,Z4004,Z406,Z406⟩,Z1282,(R u34 Z2119 34),(R u60 Z3087 60)⟩,⟨⟨(R u79 Z656 79),Z4095,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R Z1471 u31 31) u61 61),(R Z2275 u124 124),Z3577⟩,⟨(R u82 Z912 82),Z1789,(R Z2461 u64 64),Z3774⟩,⟨(R u18 Z1087 18),Z1985,(R Z2725 u61 61),Z3907⟩⟩,⟨⟨⟨Z455,Z4025,Z455,Z455⟩,(R u82 Z1323 82),(R u98 Z2163 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z722,Z4117,Z722,Z722⟩,(R u62 (R u32 Z1513 32) 62),(R (R Z2323 u111 111) u125 125),Z3620⟩,⟨Z952,(R u98 Z1837 98),Z2525,Z3809⟩,⟨(R u7 Z1132 7),Z2027,(R u62 Z2768 62),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3932,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1177 u95 95) u119 119),Z2033,Z2789⟩,⟨⟨Z498,Z4030,Z498,Z498⟩,(R u82 Z1332 82),Z2174,Z3324⟩,⟨⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),Z4124,(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111)⟩,(R (R Z1548 u96 96) u126 126),(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨Z970,Z1852,(R u34 (R u18 Z2551 18) 34),Z3826⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3952,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u32 Z1202 32),Z2060,(R Z2908 u119 119)⟩,⟨⟨(R u79 Z551 79),Z4052,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1390 u95 95) u123 123),(R Z2218 u111 111),Z3471⟩,⟨⟨(R u79 Z807 79),Z4144,(R u79 Z807 79),(R u79 Z807 79)⟩,(R u98 (R u65 Z1689 65) 98),Z2357,Z3694⟩,⟨(R u82 Z1010 82),(R Z1903 u69 69),Z2630,Z3863⟩⟩,⟨⟨⟨(R u7 Z319 7),Z3992,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1260,Z2097,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z625,Z4084,Z625,Z625⟩,Z1428,(R u60 Z2243 60),Z3540⟩,⟨(R u82 (R u65 Z864 65) 82),Z1751,(R u63 Z2399 63),Z3745⟩,⟨Z1053,(R u98 Z1950 98),Z2680,Z3886⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4009,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1293 18),(R u34 Z2132 34),(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨Z671,Z4104,Z671,Z671⟩,(R (R Z1495 u95 95) u125 125),Z2283,Z3593⟩,⟨Z924,(R u34 Z1800 34),(R u128 Z2477 128),Z3791⟩,⟨(R u82 Z1103 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2745,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3936,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2042,Z2872⟩,⟨⟨Z515,Z4037,Z515,Z515⟩,Z1349,Z2183,Z3331⟩,⟨⟨(R u32 Z789 32),Z4128,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u32 Z1620 32),(R u62 Z2332 62),Z3649⟩,⟨(R u18 Z974 18),Z1866,(R u98 (R u82 Z2577 82) 98),Z3830⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3956,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1218,Z2067,Z2932⟩,⟨⟨Z565,Z4056,Z565,Z565⟩,(R u32 Z1395 32),Z2223,Z3493⟩,⟨⟨Z814,Z4148,Z814,Z814⟩,(R u34 Z1719 34),Z2368,Z3704⟩,⟨Z1023,(R u34 Z1916 34),(R (R Z2645 u119 119) u123 123),Z3873⟩⟩,⟨⟨⟨Z398,Z3996,Z398,Z398⟩,Z1267,Z2106,(R u62 Z2971 62)⟩,⟨⟨(R Z639 u15 15),Z4088,(R Z639 u15 15),(R Z639 u15 15)⟩,(R (R Z1446 u96 96) u124 124),Z2256,Z3559⟩,⟨(R u82 Z901 82),Z1765,Z2448,Z3759⟩,⟨(R Z1072 u69 69),Z1960,Z2706,Z3899⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4017,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1303 18),(R u98 Z2148 98),(R u62 Z3197 62)⟩,⟨⟨Z695,Z4108,Z695,Z695⟩,Z1500,(R Z2299 u61 61),Z3613⟩,⟨Z936,(R u34 Z1811 34),(R u128 Z2481 128),Z3799⟩,⟨(R u82 Z1113 82),Z2016,(R (R Z2750 u119 119) u125 125),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3943,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,Z2047,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z532,Z4041,Z532,Z532⟩,(R (R Z1366 u31 31) u59 59),(R Z2194 u59 59),Z3339⟩,⟨⟨(R u32 Z793 32),Z4134,(R u32 Z793 32),(R u32 Z793 32)⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u62 Z2339 62),Z3666⟩,⟨Z995,Z1875,Z2594,Z3835⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3982,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1235,Z2083,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z581,Z4060,Z581,Z581⟩,(R u60 (R u32 Z1401 32) 60),(R u60 Z2231 60),Z3503⟩,⟨⟨(R Z829 u96 96),Z4158,(R Z829 u96 96),(R Z829 u96 96)⟩,(R u98 Z1735 98),(R Z2379 u126 126),Z3719⟩,⟨Z1037,(R u98 Z1932 98),Z2653,Z3877⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4000,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1274,Z2115,(R (R Z3017 u124 124) u126 126)⟩,⟨⟨Z650,Z4092,Z650,Z650⟩,Z1455,(R Z2270 u124 124),Z3572⟩,⟨(R u82 Z907 82),Z1777,(R Z2458 u64 64),Z3764⟩,⟨(R u18 Z1077 18),(R u7 Z1971 7),(R (R Z2721 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4022,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),(R u98 Z2157 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z719,Z4114,Z719,Z719⟩,(R u62 Z1507 62),Z2309,Z3617⟩,⟨Z941,(R u98 Z1828 98),Z2511,Z3805⟩,⟨(R u82 Z1121 82),Z2021,(R u62 Z2761 62),Z3923⟩⟩⟩,⟨⟨⟨⟨Z158,Z3948,Z158,Z158⟩,(R u32 Z1196 32),Z2054,(R u128 Z2900 128)⟩,⟨⟨(R u79 Z544 79),Z4045,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1375,Z2200,Z3445⟩,⟨⟨(R u32 Z797 32),Z4138,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u34 (R u1 Z1663 1) 34),(R u62 Z2348 62),Z3682⟩,⟨(R u82 Z1000 82),Z1886,(R (R Z2615 u55 55) u59 59),Z3859⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3986,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1247,Z2091,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z613,Z4080,Z613,Z613⟩,(R u32 Z1411 32),(R u60 Z2239 60),Z3525⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),(R u63 Z2388 63),Z3735⟩,⟨Z1044,(R u98 Z1942 98),(R u60 Z2664 60),Z3882⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4005,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1285,(R u34 Z2122 34),(R u60 Z3091 60)⟩,⟨⟨(R u79 Z657 79),Z4096,(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R Z1473 u31 31) u61 61),Z2276,Z3578⟩,⟨(R u82 Z914 82),(R Z1794 u67 67),Z2472,Z3784⟩,⟨(R u18 Z1088 18),(R (R Z2005 u111 111) u119 119),(R (R Z2726 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨Z471,Z4026,Z471,Z471⟩,(R u82 Z1325 82),Z2166,(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128)⟩,⟨⟨(R u79 Z751 79),Z4118,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u62 (R u32 Z1515 32) 62),(R Z2324 u111 111),Z3632⟩,⟨Z961,(R u98 Z1838 98),Z2537,Z3813⟩,⟨(R u7 Z1141 7),Z2028,(R u62 Z2773 62),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3933,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1178 u71 71) u119 119),Z2039,(R Z2805 u126 126)⟩,⟨⟨(R Z509 u66 66),Z4031,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1341,Z2175,Z3325⟩,⟨⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),Z4125,(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111)⟩,(R (R Z1552 u96 96) u126 126),Z2329,Z3641⟩,⟨(R u18 Z971 18),Z1854,(R u34 (R u18 Z2557 18) 34),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3953,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1205,Z2063,Z2912⟩,⟨⟨Z554,Z4053,Z554,Z554⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨⟨(R u79 Z808 79),Z4145,(R u79 Z808 79),(R u79 Z808 79)⟩,(R u98 (R u65 Z1692 65) 98),Z2359,Z3697⟩,⟨(R u82 Z1011 82),Z1905,Z2636,Z3864⟩⟩,⟨⟨⟨Z353,Z3993,Z353,Z353⟩,Z1262,Z2100,Z2965⟩,⟨⟨Z628,Z4085,Z628,Z628⟩,(R (R Z1442 u96 96) u124 124),Z2250,Z3543⟩,⟨(R u82 (R u65 Z866 65) 82),Z1752,(R Z2404 u15 15),Z3752⟩,⟨Z1058,Z1955,(R Z2697 u124 124),Z3895⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4010,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1297 18),(R u34 Z2134 34),(R u62 Z3194 62)⟩,⟨⟨Z674,Z4105,Z674,Z674⟩,(R (R Z1496 u95 95) u125 125),Z2287,Z3594⟩,⟨Z926,(R u34 Z1801 34),(R u128 Z2478 128),Z3792⟩,⟨(R u82 Z1107 82),Z2011,(R (R Z2747 u119 119) u125 125),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3937,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1182,Z2043,Z2878⟩,⟨⟨Z520,Z4038,Z520,Z520⟩,Z1355,Z2185,Z3333⟩,⟨⟨Z790,Z4129,Z790,Z790⟩,(R u32 Z1623 32),Z2333,Z3654⟩,⟨(R u18 Z981 18),Z1867,(R u98 (R u82 Z2583 82) 98),Z3831⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3957,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1224,Z2070,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z571,Z4057,Z571,Z571⟩,(R u60 Z1398 60),(R u60 Z2226 60),Z3495⟩,⟨⟨Z816,Z4153,Z816,Z816⟩,(R u34 (R Z1729 u2 2) 34),Z2370,Z3706⟩,⟨Z1025,(R u34 Z1917 34),(R (R Z2646 u119 119) u123 123),Z3874⟩⟩,⟨⟨⟨Z399,Z3997,Z399,Z399⟩,Z1268,Z2109,(R u62 (R u60 Z2977 60) 62)⟩,⟨⟨(R u79 Z645 79),Z4089,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1447,Z2258,Z3561⟩,⟨(R u82 Z902 82),Z1768,Z2450,Z3760⟩,⟨(R Z1074 u69 69),(R u7 Z1962 7),Z2707,Z3900⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4018,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),(R u98 Z2151 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z701,Z4109,Z701,Z701⟩,(R u32 Z1501 32),(R Z2300 u61 61),Z3614⟩,⟨Z937,Z1824,(R Z2483 u111 111),Z3800⟩,⟨(R u82 Z1114 82),Z2017,(R (R Z2752 u119 119) u125 125),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3944,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1190 32),Z2051,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u79 Z539 79),Z4042,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1367 u31 31) u59 59),(R Z2195 u59 59),Z3341⟩,⟨⟨(R u32 Z794 32),Z4135,(R u32 Z794 32),(R u32 Z794 32)⟩,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u62 Z2341 62),Z3668⟩,⟨(R u82 Z997 82),Z1877,Z2597,Z3837⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3983,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1236,Z2086,Z2947⟩,⟨⟨Z590,Z4061,Z590,Z590⟩,(R u60 Z1403 60),(R u60 Z2233 60),Z3510⟩,⟨⟨Z830,Z4159,Z830,Z830⟩,(R u98 Z1736 98),(R Z2380 u126 126),Z3722⟩,⟨Z1038,(R u98 Z1936 98),Z2654,Z3879⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4002,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1277,Z2116,(R u60 Z3085 60)⟩,⟨⟨Z651,Z4093,Z651,Z651⟩,(R (R Z1469 u31 31) u61 61),(R Z2273 u124 124),Z3574⟩,⟨(R u82 Z909 82),Z1778,(R Z2459 u64 64),Z3765⟩,⟨(R u18 Z1081 18),(R u7 Z1973 7),(R (R Z2722 u55 55) u61 61),Z3905⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4023,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),(R u98 Z2160 98),(R (R u62 Z3203 62) u64 64)⟩,⟨⟨Z720,Z4115,Z720,Z720⟩,(R u62 Z1509 62),Z2311,Z3618⟩,⟨Z948,(R u98 Z1829 98),Z2512,Z3806⟩,⟨Z1129,Z2025,(R u62 Z2762 62),Z3924⟩⟩⟩,⟨⟨⟨⟨Z185,Z3949,Z185,Z185⟩,(R u32 Z1197 32),Z2055,(R u128 Z2902 128)⟩,⟨⟨(R u79 Z545 79),Z4046,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1381,Z2205,Z3451⟩,⟨⟨(R Z799 u15 15),Z4141,(R Z799 u15 15),(R Z799 u15 15)⟩,(R u34 (R u1 Z1666 1) 34),(R u62 Z2349 62),Z3684⟩,⟨(R u82 Z1007 82),Z1892,(R (R Z2616 u55 55) u59 59),Z3860⟩⟩,⟨⟨⟨(R u7 Z307 7),Z3989,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1248,Z2093,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z614,Z4081,Z614,Z614⟩,(R u60 (R u32 Z1412 32) 60),(R u60 Z2240 60),Z3536⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),(R u63 Z2390 63),Z3737⟩,⟨Z1046,(R u98 Z1943 98),(R u60 Z2665 60),Z3883⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4006,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1286,(R u34 Z2126 34),(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨(R u79 Z660 79),Z4097,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1478,Z2277,Z3579⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1795 u67 67),(R u128 Z2473 128),Z3786⟩,⟨(R u18 Z1089 18),(R (R Z2006 u71 71) u111 111),Z2732,Z3909⟩⟩,⟨⟨⟨(R Z483 u2 2),Z4027,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1328 82),Z2170,Z3317⟩,⟨⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z4119,(R (R u79 (R Z771 u71 71) 79) u95 95),(R (R u79 (R Z771 u71 71) 79) u95 95)⟩,(R u62 (R u32 Z1516 32) 62),(R (R Z2325 u111 111) u125 125),Z3633⟩,⟨(R Z964 u67 67),(R u98 Z1839 98),Z2538,Z3816⟩,⟨(R (R Z1151 u31 31) u55 55),Z2029,Z2776,Z3929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
