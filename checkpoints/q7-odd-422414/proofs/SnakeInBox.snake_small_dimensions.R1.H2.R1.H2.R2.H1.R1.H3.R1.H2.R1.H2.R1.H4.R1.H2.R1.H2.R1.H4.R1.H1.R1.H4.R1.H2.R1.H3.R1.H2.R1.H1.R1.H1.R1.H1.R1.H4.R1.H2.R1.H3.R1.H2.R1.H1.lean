import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2399753 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 172626681348122) (lf 1892455) (lf 113259361976336)) (node (lf 14026940559) (lf 1053955576194228362) (lf 132507057856721) (lf 14026940559)) (node (lf 12081004712) (lf 63227757748243) (lf 1056865) (lf 12081004712)) (node (lf 96768768655502) (lf 123709622509769) (lf 3408215) (lf 96768768655502))) (node (node (lf 1140924423) (lf 56630687948871) (lf 62129454243881) (lf 126456051843126)) (node (lf 7748434236364146507923) (lf 1695823) (lf 1666395090623021106) (lf 7748434236364146507923)) (node (lf 127005338427527) (lf 1089990970954113170) (lf 3514795) (lf 127005338427527)) (node (lf 1080961229026295952) (lf 14698569883) (lf 3539297) (lf 1080961229026295952))) (node (node (lf 13624270987) (lf 1035945575462789254) (lf 59930565173291) (lf 123159664394326)) (node (lf 963870385950048390) (lf 113813011087502) (lf 134706483601589) (lf 963870385950048390)) (node (lf 15637881001) (lf 52232775720983) (lf 3326259) (lf 15637881001)) (node (lf 12416622771) (lf 123709890977949) (lf 3285391) (lf 12416622771))) (node (node (lf 11745239183) (lf 58829979639883) (lf 62129722712141) (lf 11745239183)) (node (lf 10537361549) (lf 132506252353743) (lf 136904768684216) (lf 10537361549)) (node (lf 11879686315) (lf 118761685827734) (lf 3293509) (lf 11879686315)) (node (lf 101167352135830) (lf 12987084341976450695256) (lf 3449251) (lf 101167352135830)))) (node (node (node (lf 9799024774) (lf 4094009373) (lf 1612345848116297766) (lf 128652524994576)) (node (lf 14027202705) (lf 5436448843) (lf 132506990739664) (lf 14027202705)) (node (lf 56628540153895) (lf 120410953392339) (lf 3162371) (lf 56628540153895)) (node (lf 62125695688745) (lf 136904298930377) (lf 3539287) (lf 62125695688745))) (node (node (lf 900812294115631238) (lf 118211393167559) (lf 13282160193960348811304) (lf 1687630)) (node (lf 116560313417877) (lf 12322785372643846045710) (lf 16309313715) (lf 116560313417877)) (node (lf 1035927981128999046) (lf 14564368595) (lf 3522845) (lf 1035927981128999046)) (node (lf 7717953587) (lf 53332555817045) (lf 3408231) (lf 7717953587))) (node (node (lf 7453250302387237781643) (lf 14027399367) (lf 1630362445917274154) (lf 126458870415456)) (node (lf 1946378259) (lf 44535523123217) (lf 2039929) (lf 1946378259)) (node (lf 7181017131) (lf 103366625961301253300994070) (lf 3473719) (lf 7181017131)) (node (lf 12416622741) (lf 123709890863261) (lf 3457393) (lf 12416622741))) (node (node (lf 13892706443) (lf 12175328513094859710474) (lf 132507057627309) (lf 13892706443)) (node (lf 1269903) (lf 132505178579089) (lf 16242262234) (lf 1269903)) (node (lf 15906250925) (lf 53332287348809) (lf 3162443) (lf 15906250925)) (node (lf 66524279136309) (lf 15101305049) (lf 3391869) (lf 66524279136309)))) (node (node (node (lf 9597689991) (lf 630857) (lf 127008828350631) (lf 117658213859356)) (node (lf 5570256915) (lf 14027432139) (lf 132506722107568) (lf 5570256915)) (node (lf 56628540137479) (lf 120410819158163) (lf 3260675) (lf 56628540137479)) (node (lf 132503030849709) (lf 12765570287955625001034) (lf 3473755) (lf 132503030849709))) (node (node (lf 2885902347) (lf 118210990497927) (lf 136904835915977) (lf 1884262)) (node (lf 5838921751) (lf 114912858300615) (lf 8121131123) (lf 5838921751)) (node (lf 7046832169) (lf 16443449557) (lf 3309861) (lf 7046832169)) (node (lf 100617462112403) (lf 6241869853) (lf 3539303) (lf 100617462112403))) (node (node (lf 774704907479523466) (lf 15638077641) (lf 15906726091) (lf 131957099724906)) (node (lf 10537361555) (lf 62127843418129) (lf 13872528070709319761976) (lf 10537361555)) (node (lf 96218878664843) (lf 12617996332616565440534) (lf 3391803) (lf 96218878664843)) (node (lf 1396146674501828630) (lf 995415378645057692) (lf 3424627) (lf 1396146674501828630))) (node (node (lf 113811198697607) (lf 129207314784459) (lf 131957301805228) (lf 113811198697607)) (node (lf 1843357) (lf 8265082710607389065360) (lf 1711438234930479196) (lf 1843357)) (node (lf 1360113478899417102) (lf 8120901719) (lf 3408207) (lf 1360113478899417102)) (node (lf 136901614297269) (lf 1859683) (lf 3383707) (lf 136901614297269)))) (node (node (node (lf 11208417415) (lf 1745101) (lf 127008761233574) (lf 1425454)) (node (lf 14161207443) (lf 15906513101) (lf 64329148424243) (lf 14161207443)) (node (lf 100616656707719) (lf 133605092909203) (lf 3350935) (lf 100616656707719)) (node (lf 132503030833297) (lf 14832853203) (lf 3375457) (lf 132503030833297))) (node (node (lf 11476770955) (lf 127008023044231) (lf 1080992019110232232) (lf 2031736)) (node (lf 12282159239) (lf 114363102478534) (lf 8121131061) (lf 12282159239)) (node (lf 15637749927) (lf 16443416725) (lf 3408175) (lf 15637749927)) (node (lf 100067639189650) (lf 6241820701) (lf 3391851) (lf 100067639189650))) (node (node (lf 43433863553039) (lf 1663051) (lf 15772246187) (lf 43433863553039)) (node (lf 14698111115) (lf 123709085573325) (lf 136904835801273) (lf 14698111115)) (node (lf 128654404575370) (lf 118211661586583) (lf 3522875) (lf 128654404575370)) (node (lf 101717107957911) (lf 6376087639) (lf 3342709) (lf 101717107957911))) (node (node (lf 10035389090457605750792) (lf 129206509461643) (lf 13577380161132188991568) (lf 10035389090457605750792)) (node (lf 160532187676712) (lf 63227757764691) (lf 1056863) (lf 160532187676712)) (node (lf 97318524510351) (lf 6510288969) (lf 3539279) (lf 97318524510351)) (node (lf 3422904347) (lf 133606435250403) (lf 3506559) (lf 3422904347))))) (node (node (node (node (lf 1138823) (lf 1548349) (lf 57731273482279) (lf 119856431841296)) (node (lf 11879456909) (lf 1053962173263995018) (lf 132507057856689) (lf 11879456909)) (node (lf 1368103) (lf 63228026183699) (lf 8658034801) (lf 1368103)) (node (lf 96218677297294) (lf 136904298930391) (lf 3424599) (lf 96218677297294))) (node (node (lf 4899086345) (lf 56630151012359) (lf 66527500755017) (lf 128655075131446)) (node (lf 99516339626131) (lf 52232104534087) (lf 16443662563) (lf 99516339626131)) (node (lf 127005875298439) (lf 1744981) (lf 3547567) (lf 127005875298439)) (node (lf 1080961228892078224) (lf 14698504347) (lf 3260771) (lf 1080961228892078224))) (node (node (lf 11476885643) (lf 5436416071) (lf 59930564976683) (lf 136353804124246)) (node (lf 5972877333) (lf 1712209) (lf 136905641074869) (lf 5972877333)) (node (lf 8560118009301034123400) (lf 52232641470535) (lf 3359031) (lf 8560118009301034123400)) (node (lf 12685058227) (lf 121510733455517) (lf 3375473) (lf 12685058227))) (node (node (lf 13892722831) (lf 50033081278475) (lf 7315742765) (lf 13892722831)) (node (lf 14832345243) (lf 123709085573265) (lf 1990891) (lf 14832345243)) (node (lf 15906218155) (lf 118211594469526) (lf 3342661) (lf 15906218155)) (node (lf 101167352037526) (lf 12987084341976450695248) (lf 3187075) (lf 101167352037526)))) (node (node (node (lf 2617368583) (lf 499757) (lf 1612345848116068390) (lf 131951059927056)) (node (lf 1204243) (lf 6241755211) (lf 132506990739632) (lf 1204243)) (node (lf 30239724199943) (lf 133605092925651) (lf 3187075) (lf 30239724199943)) (node (lf 62125695688721) (lf 1794139) (lf 3359067) (lf 62125695688721))) (node (node (lf 109962438246537) (lf 127007486189767) (lf 13282196226605859799080) (lf 1753174)) (node (lf 1237015) (lf 12322848423588720623630) (lf 16309182643) (lf 1237015)) (node (lf 1035927981531652230) (lf 14832804051) (lf 3178789) (lf 1035927981531652230)) (node (lf 3691405331) (lf 53332555817037) (lf 3424615) (lf 3691405331))) (node (node (lf 1155085) (lf 14564270279) (lf 1630361895557480490) (lf 136354475212896)) (node (lf 1946378251) (lf 62128917192783) (lf 13872528070710125199448) (lf 1946378251)) (node (lf 3154468875) (lf 12617996333166656897046) (lf 3506487) (lf 3154468875)) (node (lf 16443187381) (lf 1008927827197329612) (lf 3482023) (lf 16443187381))) (node (node (lf 113811198697611) (lf 120410416455883) (lf 131957302050988) (lf 113811198697611)) (node (lf 1237135) (lf 132506252353737) (lf 7852630077) (lf 1237135)) (node (lf 15906349229) (lf 66526963769431) (lf 3244363) (lf 15906349229)) (node (lf 66524279136297) (lf 15101305041) (lf 3416479) (lf 66524279136297)))) (node (node (node (lf 10134610055) (lf 178126521466952) (lf 127558852821190) (lf 119857237147676)) (node (lf 12013707411) (lf 14832738507) (lf 1085497268139327664) (lf 12013707411)) (node (lf 10846928735012546469894) (lf 133604958691475) (lf 3285391) (lf 10846928735012546469894)) (node (lf 97318524493969) (lf 12765570287955625000986) (lf 3490139) (lf 97318524493969))) (node (node (lf 5033385995) (lf 127008023109831) (lf 136904835915945) (lf 1917034)) (node (lf 12282159251) (lf 114912858300559) (lf 66528306159669) (lf 12282159251)) (node (lf 7046897705) (lf 14564368533) (lf 3326245) (lf 7046897705)) (node (lf 133602945179827) (lf 6510321749) (lf 3211625) (lf 133602945179827))) (node (node (lf 918828891648401546) (lf 14027399305) (lf 15906726059) (lf 918828891648401546)) (node (lf 10537361547) (lf 62128917192777) (lf 136905641238745) (lf 10537361547)) (node (lf 129204361732267) (lf 119311441748167) (lf 3440955) (lf 129204361732267)) (node (lf 1396146674501730326) (lf 6510338139) (lf 3473779) (lf 1396146674501730326))) (node (node (lf 13892968591) (lf 120410282221707) (lf 1974385) (lf 13892968591)) (node (lf 1843345) (lf 8855446076609772716176) (lf 1711438234930479164) (lf 1843345)) (node (lf 1360113478899384334) (lf 66526963769429) (lf 3440975) (lf 1360113478899384334)) (node (lf 136901614297257) (lf 63229100089443) (lf 3408255) (lf 136901614297257)))) (node (node (node (lf 13355901063) (lf 14228750536) (lf 1908841) (lf 1490998)) (node (lf 12013756563) (lf 14027432077) (lf 1666395641519816786) (lf 12013756563)) (node (lf 127005875314855) (lf 981902380739747986) (lf 3416479) (lf 127005875314855)) (node (lf 132503030800529) (lf 14832853195) (lf 3440993) (lf 132503030800529))) (node (node (lf 13624254603) (lf 1035945575865450695) (lf 1117020816129196200) (lf 119860592590926)) (node (lf 14429642887) (lf 936862535504150670) (lf 13724918087124272185396) (lf 14429642887)) (node (lf 12416589993) (lf 9003002018649834406036) (lf 3440943) (lf 12416589993)) (node (lf 133052988022930) (lf 6241755165) (lf 3441003) (lf 133052988022930))) (node (node (lf 96216999387275) (lf 50033081294923) (lf 1062978719843958954) (lf 96216999387275)) (node (lf 981870491076804746) (lf 132505178595533) (lf 136905574121688) (lf 981870491076804746)) (node (lf 1417261) (lf 118761685926086) (lf 3350935) (lf 1417261)) (node (lf 101717107859607) (lf 6376087631) (lf 3375481) (lf 101717107859607))) (node (node (lf 9731956873) (lf 129207314768011) (lf 13577380161132188991536) (lf 9731956873)) (node (lf 1417385) (lf 63228026200147) (lf 25636634718) (lf 1417385)) (node (lf 97318524477583) (lf 8120967257) (lf 3162451) (lf 97318524477583)) (node (lf 172627352502314) (lf 15705358563) (lf 3539327) (lf 172627352502314))))) (node (node (node (node (lf 1204359) (lf 4094074909) (lf 57731273252903) (lf 123154966773776)) (node (lf 14026940557) (lf 1053962173398212746) (lf 132507057660081) (lf 14026940557)) (node (lf 30239724216359) (lf 12470404365078758055954) (lf 8658034785) (lf 30239724216359)) (node (lf 1450033) (lf 136903762043081) (lf 3473751) (lf 1450033))) (node (node (lf 92368641532038) (lf 56630687883271) (lf 66527500754985) (lf 131953610063926)) (node (lf 98966516703378) (lf 12322848423588720623686) (lf 16443662547) (lf 98966516703378)) (node (lf 819750800968704134) (lf 7852466261) (lf 3383707) (lf 819750800968704134)) (node (lf 1466419) (lf 990912328639266970) (lf 3342691) (lf 1466419))) (node (node (lf 13624369291) (lf 7047028807) (lf 1630362445917470794) (lf 123159932829786)) (node (lf 5973155863) (lf 53331750412365) (lf 134706416484532) (lf 5973155863)) (node (lf 1400875) (lf 52232641470487) (lf 3408183) (lf 1400875)) (node (lf 16443154611) (lf 121510733389981) (lf 3408241) (lf 16443154611))) (node (node (lf 113811198713999) (lf 58829174300683) (lf 132507057873101) (lf 113811198713999)) (node (lf 8117414155484147122316) (lf 132505178595473) (lf 1990875) (lf 8117414155484147122316)) (node (lf 12685025453) (lf 1777753) (lf 3162439) (lf 12685025453)) (node (lf 100617260679318) (lf 12987084341976450662480) (lf 3219847) (lf 100617260679318)))) (node (node (node (lf 4764852231) (lf 499741) (lf 1612345298024710182) (lf 1277980)) (node (lf 1812127763) (lf 7315529805) (lf 1085497268139327664) (lf 1812127763)) (node (lf 56628540203047) (lf 118211795902611) (lf 3227907) (lf 56628540203047)) (node (lf 62125695639569) (lf 52233044189267) (lf 3391835) (lf 62125695639569))) (node (node (lf 1138699) (lf 113812943986823) (lf 136905372803303) (lf 1785946)) (node (lf 5838659603) (lf 12322848423588720590862) (lf 1099011914909499570) (lf 5838659603)) (node (lf 3825541159) (lf 16443416787) (lf 3195173) (lf 3825541159)) (node (lf 7717969971) (lf 6510321755) (lf 3457383) (lf 7717969971))) (node (node (lf 112709673787531) (lf 15638012103) (lf 15906726115) (lf 128658296356966)) (node (lf 6107144219) (lf 53331750412305) (lf 13872528070710125199416) (lf 6107144219)) (node (lf 7181033515) (lf 12617969311018801217558) (lf 3522871) (lf 7181033515)) (node (lf 1499191) (lf 1008927827197329564) (lf 3359091) (lf 1499191))) (node (node (lf 11745222791) (lf 129206509478091) (lf 1080994218401956012) (lf 11745222791)) (node (lf 10335993998) (lf 132505178546321) (lf 7852499005) (lf 10335993998)) (node (lf 1433647) (lf 6510288983) (lf 3342667) (lf 1433647)) (node (lf 8120639543) (lf 15101272273) (lf 3441021) (lf 8120639543)))) (node (node (node (lf 11208351879) (lf 1679561) (lf 127558852821158) (lf 123155772080156)) (node (lf 10403111059) (lf 15906480331) (lf 1990771) (lf 10403111059)) (node (lf 100617059377319) (lf 133605361377491) (lf 3293443) (lf 100617059377319)) (node (lf 132503030849705) (lf 12765570287955624935450) (lf 3539291) (lf 132503030849705))) (node (node (lf 9597722763) (lf 118211393151111) (lf 136905372803273) (lf 1966192)) (node (lf 14429642899) (lf 114912858267791) (lf 7852679253) (lf 14429642899)) (node (lf 11879653543) (lf 16443482325) (lf 3326247) (lf 11879653543)) (node (lf 133602810945683) (lf 6510321741) (lf 3342697) (lf 133602810945683))) (node (node (lf 1171471) (lf 15638143177) (lf 130307900137643) (lf 1171471)) (node (lf 14698127515) (lf 62127843385361) (lf 136905641238713) (lf 14698127515)) (node (lf 129204361715851) (lf 119311441748119) (lf 3473723) (lf 129204361715851)) (node (lf 1396146124410372118) (lf 6510338135) (lf 3539315) (lf 1396146124410372118))) (node (node (lf 7600842263877932630150) (lf 129207314800843) (lf 62129722695729) (lf 7600842263877932630150)) (node (lf 15100780689) (lf 1728595) (lf 1711438234930348092) (lf 15100780689)) (node (lf 1360112928808026126) (lf 6510288981) (lf 3457359) (lf 1360112928808026126)) (node (lf 101717040857256) (lf 194620672491619) (lf 3441023) (lf 101717040857256)))) (node (node (node (lf 13356032135) (lf 1630279) (lf 66528037642343) (lf 119858981978166)) (node (lf 14161240211) (lf 15906611405) (lf 1666395641519816754) (lf 14161240211)) (node (lf 100617059360903) (lf 1089988771796639890) (lf 3449251) (lf 100617059360903)) (node (lf 797232803100295312) (lf 14698569931) (lf 3490145) (lf 797232803100295312))) (node (node (lf 10403045515) (lf 963883583378350214) (lf 1117024664621220008) (lf 131955220676686)) (node (lf 14429905047) (lf 114363102478478) (lf 136905641320661) (lf 14429905047)) (node (lf 11879653513) (lf 1761367) (lf 3457327) (lf 11879653513)) (node (lf 1482805) (lf 123709890978005) (lf 3457387) (lf 1482805))) (node (node (lf 113809185431691) (lf 58829174317131) (lf 1941613) (lf 113809185431691)) (node (lf 10478164998020038606868) (lf 123709085573321) (lf 136905574121656) (lf 10478164998020038606868)) (node (lf 7315234859) (lf 972895731106496662) (lf 3547567) (lf 7315234859)) (node (lf 100617327796375) (lf 6376054863) (lf 3408249) (lf 100617327796375))) (node (node (lf 114908697059465) (lf 1053962173398221003) (lf 13577380161132188794928) (lf 114908697059465)) (node (lf 1482921) (lf 63228026216531) (lf 1056889) (lf 1482921)) (node (lf 96768768688294) (lf 123709622509781) (lf 3277139) (lf 96768768688294)) (node (lf 172627352502298) (lf 16242229475) (lf 85771570872336) (lf 172627352502298))))) (node (node (node (node (lf 1204363) (lf 499765) (lf 1612345848116297798) (lf 126453501706256)) (node (lf 11879456905) (lf 1679437) (lf 132506789224625) (lf 11879456905)) (node (lf 56628003282983) (lf 12470512451469814947858) (lf 8657969249) (lf 56628003282983)) (node (lf 62125695688749) (lf 136904298930389) (lf 3490135) (lf 62125695688749))) (node (node (lf 109960827576454) (lf 12027736546106405347334) (lf 66528037642281) (lf 136351656640566)) (node (lf 116560313360530) (lf 100948774286038799349235726) (lf 134706483716307) (lf 116560313360530)) (node (lf 1035923583082487942) (lf 7852499029) (lf 3522833) (lf 1035923583082487942)) (node (lf 3691421747) (lf 1810525) (lf 3359079) (lf 3691421747))) (node (node (lf 13624500363) (lf 7047094345) (lf 1630362445917470762) (lf 136354072559706)) (node (lf 1269787) (lf 53331750412361) (lf 136355885252788) (lf 1269787)) (node (lf 3154485291) (lf 12617996333166656897094) (lf 3424567) (lf 3154485291)) (node (lf 12685090997) (lf 123709890928797) (lf 3441009) (lf 12685090997))) (node (node (lf 11745222795) (lf 12175256455500821782538) (lf 132507057873069) (lf 11745222795)) (node (lf 1269911) (lf 132506252353741) (lf 1925339) (lf 1269911)) (node (lf 11879686285) (lf 53332287348821) (lf 3342663) (lf 11879686285)) (node (lf 1515577) (lf 12987084341976316444752) (lf 3375485) (lf 1515577)))) (node (node (node (lf 4764917767) (lf 12685050028) (lf 128108608413863) (lf 113260167282716)) (node (lf 5570224147) (lf 7315628109) (lf 132506990543024) (lf 5570224147)) (node (lf 56628003266567) (lf 133605361361107) (lf 3252619) (lf 56628003266567)) (node (lf 97318524526737) (lf 51133398278171) (lf 3440987) (lf 97318524526737))) (node (node (lf 5033287691) (lf 127008023060679) (lf 132506789404873) (lf 1835104)) (node (lf 5838659591) (lf 12322848423038629232654) (lf 2007157) (lf 5838659591)) (node (lf 7046766631) (lf 14832836821) (lf 3260709) (lf 7046766631)) (node (lf 11289920813158069854226) (lf 53332555816989) (lf 3506535) (lf 11289920813158069854226))) (node (node (lf 95118293049483) (lf 14564335817) (lf 130307900334251) (lf 136354877866086)) (node (lf 6107127819) (lf 62127843434513) (lf 13872528070710125068344) (lf 6107127819)) (node (lf 7181000715) (lf 12617996333166656798742) (lf 3359035) (lf 7181000715)) (node (lf 1396146674501828646) (lf 1008927827197264028) (lf 3391859) (lf 1396146674501828646))) (node (node (lf 13892706439) (lf 113813212455051) (lf 130307833036972) (lf 13892706439)) (node (lf 1286289) (lf 132506252353681) (lf 7315628093) (lf 1286289)) (node (lf 1360113478899417126) (lf 5973401673) (lf 3359055) (lf 1360113478899417126)) (node (lf 8120639541) (lf 123709823844560) (lf 3359103) (lf 8120639541)))) (node (node (node (lf 13355835527) (lf 1745097) (lf 127558852591782) (lf 136349911810076)) (node (lf 12013723795) (lf 14832771277) (lf 64329148555315) (lf 12013723795)) (node (lf 127005338443943) (lf 120410953375891) (lf 3326211) (lf 127005338443943)) (node (lf 132503030849681) (lf 12765570287405265141786) (lf 3318163) (lf 132503030849681))) (node (node (lf 10403029131) (lf 127007486173319) (lf 136905372803241) (lf 1982578)) (node (lf 118209782145171) (lf 113813078204559) (lf 7852679221) (lf 118209782145171)) (node (lf 12416524455) (lf 14832803989) (lf 3359023) (lf 12416524455)) (node (lf 133602945163411) (lf 6510321693) (lf 3359083) (lf 133602945163411))) (node (node (lf 43431850270727) (lf 8560262142083443769480) (lf 15772442795) (lf 43431850270727)) (node (lf 14698111123) (lf 62128917192721) (lf 136905641107641) (lf 14698111123)) (node (lf 128654538801323) (lf 119311441649815) (lf 3506491) (lf 128654538801323)) (node (lf 101717107957927) (lf 6510338127) (lf 3277173) (lf 101717107957927))) (node (node (lf 44533509398543) (lf 120410416439435) (lf 62129454063665) (lf 44533509398543)) (node (lf 15033663632) (lf 50033618231379) (lf 1711438234393477180) (lf 15033663632)) (node (lf 97318524510375) (lf 66526963769417) (lf 3490127) (lf 97318524510375)) (node (lf 136351858458792) (lf 194621209362531) (lf 3473791) (lf 136351858458792)))) (node (node (node (lf 7305658333200028598407) (lf 56630687899719) (lf 62129454243913) (lf 123157516910646)) (node (lf 14161436819) (lf 8707854109071898132620) (lf 1666395641519685682) (lf 14161436819)) (node (lf 127005875364007) (lf 1089990970819895442) (lf 3482023) (lf 127005875364007)) (node (lf 1080961229026328720) (lf 120410684874907) (lf 3514795) (lf 1080961229026328720))) (node (node (lf 11476787339) (lf 1035941177416278150) (lf 1925227) (lf 119861129461846)) (node (lf 118209782145159) (lf 114363102445710) (lf 136905641320629) (lf 118209782145159)) (node (lf 15637815465) (lf 52232775721043) (lf 3522863) (lf 15637815465)) (node (lf 7852171315) (lf 123709890977997) (lf 3539307) (lf 7852171315))) (node (node (lf 113809185431687) (lf 58829979623499) (lf 7584194667) (lf 113809185431687)) (node (lf 10478164998020038606860) (lf 132505178595529) (lf 136905573990584) (lf 10478164998020038606860)) (node (lf 7315365933) (lf 118761685926038) (lf 3178821) (lf 7315365933)) (node (lf 101167352135846) (lf 1843297) (lf 3424633) (lf 101167352135846))) (node (node (lf 11879456911) (lf 981897982156300426) (lf 13577380161131920359472) (lf 11879456911)) (node (lf 1482925) (lf 50033618214931) (lf 1056881) (lf 1482925)) (node (lf 96768768688270) (lf 136903762043093) (lf 3359063) (lf 96768768688270)) (node (lf 172627352436762) (lf 16242262243) (lf 1179664) (lf 172627352436762))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194e2ff818b0c31 0xaf232ac24f0435 0x11fa32bc2c10492 0x178429d46598ca6) (w 0x192232ec5ab0cb7 0x14da324c64f06f6 0x17842cd464f8be2 0x1074265459b8bbe)) (q (w 0x14942f784fa8cbf 0x198e2f885da8cc3 0x199628e85df099d 0x1664333c5f10bdd) (w 0x19ae1f2866989f6 0x16b2336c5f10a9d 0x19c6206866f8a3e 0x13ec333c6670bb5))) (q (q (w 0x150a32fc65f0ce7 0x79c0f046758cc6 0x19e600982be8cef 0xafc33dc2910ca9) (w 0x86c13780088cfb 0x170a33fc229046a 0x17be2f786818be2 0x170a341c10d02dd)) (q (w 0x17e427d464f8c9e 0x1a1e16b83e48d0b 0x196233ec67d0581 0x5340b84659883a) (w 0x1a2e05e80ec8d13 0x13ca263c1cb098d 0x12e627e84b9040e 0x1a3624882990915)))) (q (q (q (w 0x109e0c4842708f5 0x1a3e124824f06c1 0x1a4600e822f024d 0x86a349c6810b4d) (w 0x1a56124823f05b6 0x122a34bc1c10371 0xca433d4699885a 0x1a7608f84148d37)) (q (w 0x186430d8631085a 0x179a34fc6390c6a 0x167c2ce46a18a4a 0x15d62e585748b3b) (w 0x151a2bbc59f0aed 0x17c42c546a38a3a 0x155a352c5990b17 0x17ac2a846a78a42))) (q (q (w 0x1a9e35385928d53 0x158a355c58b0bcd 0x1ab629982130a32 0xae2357c2dd0435) (w 0xefc35746b18466 0x17d62fa84fa8d5f 0x14f2359c2770c51 0xf5431546b58a3e)) (q (w 0xb6410d46b78c5e 0x2235dc6290d73 0x18fc35ec0d701b2 0x74a31fc3db07ba) (w 0x14842a546bf8cea 0x1b062f085828a43 0x17da361c5f10afd 0x14f627d853d0b96))))) (q (q (q (q (w 0x5cc29fc5230a7d 0xd3c36085728d8b 0x47c0f246c7855a 0x1b2e36185988d93) (w 0x86a366c5eb0bd1 0x1cc0bf46cf877a 0x1b4e2af82128da3 0x146607c85190a65)) (q (w 0xb02299c47f0c69 0xc5c1af46d586b2 0x1b6603480088daf 0x1b6e3168629062e) (w 0x18a236ec06701d9 0x1cc07646d98db2 0x7f435485448dbf 0x17c42b746e183aa))) (q (q (w 0x16362f5858c8dc7 0x1b9e1c986e58b02 0x1612374c4fd0c71 0x151a375c40b0cde) (w 0x17842b9465b8cb6 0x9bc16c82bc8ddb 0x1bbe004821b00d6 0x60a378c11f082d)) (q (w 0xbf431b46f3823e 0x1bd627384e30c5a 0x18ac06b83d90c59 0x18a231fc63f0db2) (w 0x1222363c62b0d8e 0xc341af46f788d2 0x17e62cf85f88df3 0x1bee12782550921)))) (q (q (q (w 0x19122e4c51f0b91 0x11c230ac6150762 0x86417944718532 0x12c42674645842e) (w 0x1bfe11b82be8dfb 0x1c06106814d03fd 0x11ea381c55103f5 0x17842e8464f8c9e)) (q (w 0x1c1e14882828e0b 0x1732384c2bf0582 0x148c2ea45f18be2 0x1c3609d819c8e17) (w 0x1732387c5f10b85 0x83424e84f50d42 0xf9a350c4f9035a 0x2d400443e78b36))) (q (q (w 0x6b4370459b8176 0x73a389c20d0e23 0x6b40a681750cb6 0x12841a1840c8e2b) (w 0x1c5e2f185088687 0x1c6607c80010a56 0x173a38dc37b099d 0xd040e8471d8bd6)) (q (w 0x146c2ed8545099e 0x13e42e685cf0a4a 0x74433a84ce8683 0xd0424f8345067e) (w 0x5340ba433f89f2 0x173c2f585a88683 0x142c2848000868b 0x19d612482408a13)))))) (q (q (q (q (q (w 0x2e438fc0b30011 0x17b633285ec8e43 0xafa332c6cd0b89 0x7b419f47238036) (w 0x12c424f433f8962 0xb0433a82bc8e4b 0x1c9e0b081588ceb 0x602394c5eb0a71)) (q (w 0x86a395c1830e4e 0x4340ba472d85be 0x148e29185588e5f 0x13d22acc4b109e9) (w 0x7b438d4731841a 0x3b21f3c37b07ce 0x434206471b8156 0x19b633685e68e67))) (q (q (w 0xb0239ac51f0a91 0x1a042b7473784ea 0x1ce632781708d03 0x16f239dc10d0e29) (w 0x4d40bf45cb8b96 0x16b239fc1290e7b 0x17ac2dc47358e6a 0x146c29c872e8e83)) (q (w 0x1d1629181fa8e87 0x15ea394c7290b71 0xd0a3a3c55f0bc6 0x146c28e85cf0b56) (w 0xd0e0ba85390a76 0x15a23a4c41b080d 0xef4357474b8bc6 0x1d3617083ee8d5f)))) (q (q (q (w 0x74a3a7c0730c31 0x117c27b47518206 0x1d56273862c8ea7 0x136a3abc62b07b2) (w 0x196423f86390836 0xef418883a48eb3 0x1b6416e82d90436 0xb0415c806f0c7e)) (q (w 0x18b41ee86290d6e 0x170a31fc62b07b2 0xdc423e834d0d86 0x136c08f86390ca6) (w 0xbd4188832d0182 0x3b41d283ed0156 0x904207821d09f2 0xb8c161801d042e))) (q (q (w 0x18d422f863f056a 0x1adc1ee862905c2 0xf6431687570c66 0xca41f7475b8c56) (w 0x1af41d286b70eb6 0xf64316863f003a 0x122431a475b8c56 0x99c224845d08be)) (q (w 0x4286850f0ad6 0x7fc1a680cb015e 0x103c2a885b90b06 0x90428d851d050e) (w 0x83429c853b0436 0x18340ba83650496 0xad4078814d07de 0x26407680550e9e))))) (q (q (q (q (w 0xbd43ad831d0116 0x18a435b8103074a 0x8743ab863307ba 0x139431f801d0d7a) (w 0x143631583d90c5a 0xd0c09b81a503c1 0xfcc0958127029a 0x154039874f01d6)) (q (w 0xb7411582bd0c62 0x14341de83bf0436 0x1adc08184e50c6e 0xf6431683dd0c52) (w 0x743ab86330c56 0x7b431c43438c7e 0xe1c19f86388a1b 0xac411583ef0436))) (q (q (w 0x18a41ec862d04d6 0x64076433f87ba 0x4e4209450f80de 0x1adc0958125067e) (w 0x143c3ab83ff0736 0xf7431483430746 0x139431b861b035a 0x15ae31583d90c5a)) (q (w 0x106c24382c30a65 0x4a419f8413057e 0x5140bf8185026a 0x146c2e1855103f6) (w 0x150c2a2820d0a4a 0x2ac07881d50c1a 0x6b42b5807301da 0x1adc08184f90c36)))) (q (q (q (w 0x13941ff86370736 0x18b41d1850f0eae 0xf74314834307b2 0xccc05445338c56) (w 0x6940f080a10392 0x14e428d855103f6 0xfbc3068175041a 0x1d3c15980f1029a)) (q (w 0x14cc05980ed00aa 0xe8c1cd850f0012 0x18cc1a18277073a 0xf64314862d0eae) (w 0x40c31586b707ba 0x9b418c84e88153 0x2dc10d836304d6 0xfbc004837d0702))) (q (q (w 0xd0e15982b70082 0xd7c114837d0435 0x12b4274453386c6 0x86c1d1826d07f6) (w 0x8a41c1837d098e 0x2741b1835f0466 0x78407680450012 0xd0e05480bd0686)) (q (w 0x15ae1af824b047d 0xc5c08f858386c6 0x104079800900ea 0x18b405e86bd01da) (w 0x18fe054862907b6 0x1d5e07682b706c5 0x27c3ab475b862e 0x11407647578136))))))) (q (q (q (q (q (q (w 0xd0c3ab80090db2 0x2a431f82a1017a 0x1af43ad80088687 0x18b43148277017a) (w 0x223adc3d307ae 0xd823aec045013a 0xd823afc3810452 0xca419583ef0562)) (q (w 0x1d863af85330436 0x2f43b082930685 0x2a43ad862f0c7e 0x18fe00a82be8687) (w 0xd841b183290cf6 0xd0c00c80a9003a 0x1d8e1cf80ec8eb7 0x18a23b2c3db0c5a))) (q (q (w 0x741b187650eb6 0x2a41a180150032 0x7400a82c10687 0x112c151840c8eb7) (w 0x146c28e85b90b56 0x5340ba85390a76 0xe8407642a387e6 0x1d6c31483db0c5a)) (q (w 0x5400c801d06c6 0x117c23e475b8152 0xb9c31a86530ecb 0x1a441f7821b0586) (w 0xd7c1b083090732 0x18e2348c0a909f2 0x1a441b283830dfa 0x7ec0d281e103ce)))) (q (q (q (w 0xa8c318811b041a 0x146c2e185db0aa2 0x5d429b85390a4a 0x40c27c8619029a) (w 0x183407980ed00aa 0x2f4273863301e2 0x139431b83d70c5e 0xf6c316875b0d7a)) (q (w 0xfa41af42a38152 0xa8a348c3a50a6f 0x1a4418b800900ce 0x18b405e86bd01da) (w 0x2a41eb83db0c5e 0x16aa151c75b0686 0x197420645e18bc2 0x18c40a683f302ea))) (q (q (w 0x139c10e82330c66 0x1b6c31b861906c6 0x3b4272805500e6 0x1d6c081838b0d7a) (w 0x2a405e82a30c52 0x117432781728cbb 0x18d414f8653083a 0x4d409c868d00a2)) (q (w 0xfa430c812701f6 0x1a4039806301e2 0x40c27c80ed00aa 0x14cc16c875b0686) (w 0x18a41b182330c62 0xd7c1c186390546 0xf4c31780a9017a 0x782327c65d0c5a))))) (q (q (q (q (w 0x26c348c127026e 0x2f431486d900e6 0x8cc16c864f057a 0x1d6c1a183630a66) (w 0x2a405e82a30c52 0x197431683d30c5e 0xc2c35d82bc8c9f 0x3f409b81e10376)) (q (w 0x18a43af8343024e 0x1d6c327809d0db2 0x18bc05480bd0546 0x1b6e32e862d07a6) (w 0x7dc37ec1bb03c1 0x10e40d184db01fe 0xdf4185832d05c2 0x454377817f057a))) (q (q (w 0x18a43af83430db6 0x1b6407980090086 0xa8c3ad864f013a 0xf4c31780a9017a) (w 0xb0236dc65d0c5a 0x1b6436d86ef8466 0x1d6c1a180a9013a 0x1b6e32782a30c52)) (q (w 0x78409b86b1024d 0x1cc186809f0d76 0x193c36d80ed0db2 0x18b41e9862f0ebe) (w 0xd0c05480bd0cba 0xa8e15186290eb6 0xd0e31482dd0d75 0xd4c10d83bf07dd)))) (q (q (q (w 0x193e15c83090452 0x193a32ec35307dd 0xefc10d464f8686 0x1b6e106860c8d77) (w 0x7b420e86bf0999 0x138419d8639095e 0x3f409b8139014a 0x2d411986310252)) (q (w 0x14cc1ad80f10156 0xa8c30d810309f2 0x1cf235fc0a906fa 0xfac35f475b8086) (w 0xa841a182e10c6a 0x741ae46bf85b2 0xd0c1be86bf0032 0xd8a35fc2a10152))) (q (q (w 0x86a3b3c019003a 0x1a3c1af8769865e 0xfcc206476b852e 0x87411985ad0c62) (w 0x1b642a482c10a3e 0x1dac05580b503aa 0x18dc2738633035a 0x1d9c35e84e5074a)) (q (w 0x1afc31783d30c5a 0xa8c30d80a90206 0x8cc09546bf8542 0x1d9c15e82b900e6) (w 0x1afe35f82a30152 0x19c23b5c0730579 0x754318854907e6 0xd6c055821d045e)))))) (q (q (q (q (q (w 0x2a4081838106be 0x6b436782a30c36 0x18dc27383bf0c66 0x1d9c35e84e5074a) (w 0xf5c1ed862f0c5a 0x186c05486bf0c52 0x1c2c25046bf8546 0x18c40ea83f30a9a)) (q (w 0x94434784130156 0x186c05481030492 0x1d7c31446cf8546 0x18b418f83db0132) (w 0xfbc0d686ce8e17 0x18dc1ff870b0732 0xe0417a82a30c36 0xae2367c6330152))) (q (q (w 0x1c2e31483430452 0x18b418a84e70d9d 0x1afc054870b07b6 0x1c5403386188d9f) (w 0x15400a81ed0012 0xd541c180ed0c72 0xa8c30d80a90206 0x7b427086388e17)) (q (w 0x18640928715026e 0x8fc004840f00ce 0x3b41b08055002e 0xa8c30d80a90206) (w 0x51428d87028e2b 0x3ac0ea80490a8a 0x83438a80ab0b36 0xfbc14d80f10c1a)))) (q (q (q (w 0x86c08182a10e16 0xe641d083170d9e 0x186c0d684e70c66 0x1afc18a86370546) (w 0x193c314429b8152 0xa6e35f80a90536 0x1ac43b5806f0255 0xf6c3148343057a)) (q (w 0xa8c054829b0c5a 0x18a403786d88537 0x4a43ad80ec8c9f 0x8cc1ac80090256) (w 0x18a432782c1003a 0xc24186862d07b6 0x1afc15180a90536 0x18a400e82c08537))) (q (q (w 0x18b41eb83170c9e 0x1afc14d862f07a6 0xd6407646cf8152 0x193c36786bd0582) (w 0xf5c3168629062e 0x1afc14d862f07a6 0x14cc317429b8152 0x564316826d07a6)) (q (w 0x166c076875d01ae 0x2a40bf80470012 0x4a407d81350536 0xa8c05482330256) (w 0x1af407646bf803a 0x4aa36cc01d0d9f 0x136c31c47038e7e 0x127c385c4af0962))))) (q (q (q (q (w 0x1444289857d060a 0x15cc15480570002 0x146c28e80c90b9e 0x8342a285470dc2) (w 0x6b430685ff03aa 0x18dc07880f30586 0xc8c1de84e507de 0x1c0c117840f0436)) (q (w 0xd5c016804704e6 0x18b436c80ab0b36 0x18a41eb83db0c5e 0x2a419e81030d7e) (w 0xa6c12c82a30c36 0x15aa19ec01d043a 0x1040048317056e 0x198c2b74511803a))) (q (q (w 0xb3c25882a9099e 0x3cc31a86370bfe 0x7b414a848909ca 0xdf431c867b0436) (w 0x103c1af83650706 0x166c18b8511045e 0xf5c1ed862f0c5a 0xadc02086290012)) (q (w 0x87400e833d00aa 0xa8c30d80a909f2 0xd8a19ec29b04b2 0x2a4288c317016a) (w 0xffc2094513867a 0xc64186821b04da 0x166c09283630272 0x18b41ed862900e6)))) (q (q (q (w 0x2419e82a30a26 0x15ae054829b0082 0x9fc317859b0ebd 0xa6c054838b07a6) (w 0x1444316438b842a 0xcf4054856b0716 0xe2e14d80410012 0x18a41ed85130c59)) (q (w 0x241c5812b00e6 0x4ae14d82a30082 0xd721c5c0d701d9 0xafc1a1830d06fa) (w 0xf6c1e986290c5e 0x2a42cd838b0c5a 0xd76004812b067a 0x18b41c0839d06b5))) (q (q (w 0xcf41eb83db0c5e 0x18ba288c0a90536 0x9dc16e862d07a6 0xa6c2888629057e) (w 0x14461ae812b067a 0xf4c1eb86b30c59 0x15ae07f81a28a27 0x49426f817f03ea)) (q (w 0xffc2098139087a 0x1c0c1ad830b065a 0xd0c17082e306fa 0x2a415082bf04f2) (w 0x11c095833d0546 0xd74289862f0a22 0xdf41ad412b8536 0x18b4139821b0612)))))))) (q (q (q (q (q (q (q (w 0x144419e80a907b6 0xa6c1ae85130c5e 0xa8c09586288547 0xa8e34d83608257) (w 0xcf414d80a90ece 0x11ea1aec12b0032 0x11060b784090882 0x5419e835d057d)) (q (w 0x1d8c3b3433d8256 0x6400a829b0152 0x18a41ed862d0256 0x60c30c40a9867a) (w 0x123c09f843a8257 0x117c31a829b8912 0x147c2de844908ba 0xcf610681ff0aaa))) (q (q (w 0x18aa1aec3a30505 0x36c1ec809d06c6 0xe8c14245118c5a 0x18a41ed862c850b) (w 0x86a138c26d04e2 0xd7c1c0c37d0702 0xf741cf862f0c56 0x114314827f07ae)) (q (w 0x18ac3b0862e84ff 0x9d431683d907a6 0x4aa138c27104fe 0x186a13fc145029a) (w 0xe7e0f381ed03c6 0xa1613880450509 0x8cc1c1827f0679 0x274315862f06be)))) (q (q (q (w 0x36c28883d907a6 0xa44142826b0c5a 0x31c12c80a9042a 0x18341388633008a) (w 0x9c6138804506ba 0x18ba142c23506c5 0x35431683d301e2 0x123a138c0ed04e2)) (q (w 0x6140c5863505c2 0x14ec224816f08ba 0x151c28d851d0b72 0xe2410d433d8a8a) (w 0x106439d863086bb 0x79431b83ff0c36 0xd8c3ab839f0632 0xfbc31983830c72))) (q (q (w 0x154054829304da 0xf6431582b3056e 0x1cc30c82a10c9e 0xf64315876104e2) (w 0x6940f242b38c5a 0x155439781fb0c36 0x16f428d851f0a72 0x18c41f9844b0b72)) (q (w 0x18dc1ff8419041a 0x15412c80a909ca 0x9d43198271056e 0xacc078860d0e9e) (w 0x18cc3a7814d04e2 0xace13882b304ea 0xf4c31683170c9d 0x1adc31783630a23))))) (q (q (q (q (w 0x9c415082b70566 0x15f607d81f68567 0xf6c316839d06c5 0xacc31483dd0c56) (w 0x6b40f2861a8cc7 0x1a6e24f867b834a 0x157c285857b060a 0x13d416483b90426)) (q (w 0x15bc2e685e90552 0x176c2ee85250a36 0x18dc258820d099e 0x1394306839f0bfe) (w 0xa1c31c80f101e6 0xd7c1b283810706 0x5c004808b062e 0x2a427c8663043a))) (q (q (w 0x9c4020805504b2 0xf6c31683d70c5e 0xacc31483dd0c56 0xa1e1c0836084e3) (w 0xfcc29285cd0935 0x106426786310bb6 0x139c31983ff0962 0x18dc05484f9073e)) (q (w 0xe0c31c836505ea 0xace1b1831506c2 0xe9435e806f0581 0xd0c188864e8593) (w 0xc1631482b90582 0x18ac1ee86290592 0xb02159c2710566 0xf5c18b86290c9e)))) (q (q (q (w 0xacc35b862f06c6 0xd0c15c42b384e2 0xb04327830d062b 0xf6431583d30c5e) (w 0x18b41ed862904e2 0xf6431583630566 0x86a159c2b30c5a 0xd8c347856f8656)) (q (w 0x18a415c82b3052e 0xefc143457b84e2 0xf5c1ed862f0c5a 0xc52143c2b30af6) (w 0xf64314862d077a 0xa1c31586b707ba 0x1312143c2710566 0xace26d84e10396))) (q (q (w 0x11ec0b78403088d 0x147c2e185390b7a 0x15442aa85250a36 0x83422f81ff0a9e) (w 0x1af218ac14d09f2 0xa1c13882bd002e 0x19ec0fe45398c5a 0x133c2ed85250a9e)) (q (w 0xe7c31b84b1041a 0xd941c184e50c72 0x153e05484f906be 0x35430680c70cba) (w 0xf7431582870c5a 0x1aea2bdc5390c52 0x8c42bd865d877a 0x18a41ee862b0d7a)))))) (q (q (q (q (q (w 0x8c631682870a72 0x179c29285cd0d35 0x2a427c820d09ea 0x92c1cc835e8a73) (w 0xef41df821b050e 0xe7c1b885ec8af7 0xacc385863909ea 0x2a427c84e50c6e)) (q (w 0xa1c126824b074e 0x86c106857b0c56 0xf0430683bd077e 0x17ac2c0457b8c5a) (w 0x2c40fd834d0aa2 0x83430d814d035a 0x18a430681e50e9e 0xf7407880ed013e))) (q (q (w 0xca41a9862b063a 0xfbc31b863306ca 0xe9427284e705ea 0x2a431682310af6) (w 0x8c6143821d04e2 0x177428d85e90e61 0x18e430684f9099e 0x15443a1861a8af7)) (q (w 0x53425681ff036e 0x18cc1fd80cd041a 0x12bc258863709c6 0x1dac30c83b10af6) (w 0xf6c31486b10c62 0x18e430683d90c56 0x9c41ed80550c9e 0xaf40548639073e)))) (q (q (q (w 0x3c41b283530706 0xf6c314828707de 0x9c411883d90c56 0x62c24786348af7) (w 0x1c2c29c45cd830a 0x14742d5840b0836 0xa742e681730a76 0xcac18c821b0c6e)) (q (w 0x3c41af860d05ea 0x1dac30c821d07d2 0xe9c13886b10c62 0x18c2ff80550ebe) (w 0xf64315857b0c9e 0xa1c11883db0c52 0x79404f85368a73 0x193c29c810d0c36))) (q (q (w 0x18c43b586190152 0x18ac1ed86290d62 0x15ec138823107b2 0xc5632983148a6f) (w 0xf6c31485370579 0x133a118c2710462 0x186229bc4b106e2 0x3ec0cf4315862a)) (q (w 0x13e43ac419f8342 0x106c0a141a18ca6 0x4340e7840b03ce 0x6ec0f2861b035a) (w 0xa1c10e80a901fa 0x12c426641438c6e 0x136c31c841d073e 0x169c2ef81430872))))) (q (q (q (q (w 0x171c292851d0a86 0x13e401381a10b86 0x18c431a82490586 0x60c0cf86190c6e) (w 0xa1c15a80090086 0x8c417082e30152 0xc34185832d01da 0x8cc11a837d0a66)) (q (w 0xb6414382b50686 0xc52013c2310c52 0x18c412080030e56 0x1af20a1c6330152) (w 0x18342738143046e 0x18b407680c701aa 0x18d4013862b07b2 0x18a415a82e305c2))) (q (q (w 0x9e14382310492 0x35430683a10a9d 0x18ac1ed862d018e 0x1ce20a1c02707ba) (w 0x194c20d845f029a 0x19c20a86350c32 0x2411f808105ce 0x5c31983ff0436)) (q (w 0x139c184831700aa 0x50c1d280ed09ca 0xf6c1ee862d0c56 0x2a427c80270542) (w 0xa1c118824904e2 0x3da013c23107d6 0xcbc10d8081878a 0x14441af80630452)))) (q (q (q (w 0x18b411a86bd01da 0x18bc1eb862907a6 0xe9401386b7050e 0x8d435e80ed0a22) (w 0xf4c1eb862d0c52 0xa1c01386b70c5e 0x1b541d2402784e2 0x50e2cd80d900d2)) (q (w 0x12421c80fb02ad 0x214172870b0302 0x183407b86a10112 0x86c31883c307e6) (w 0x92414b83570466 0x139c15e82c10c66 0x139431b8143074e 0x186c034851301b2))) (q (q (w 0xf5c31480bd0b36 0x21601380a90c5e 0x50e31883f30c65 0x139c31983f30d41) (w 0x18341d386370e16 0x8bc31884e50782 0x186c1cc835b049a 0xefc10d8381017a)) (q (w 0x67e0428027077a 0x15c20d0c59b004d 0x7ec15485510bd6 0x17fc0d6820d00b2) (w 0x3c4079861b0c1a 0xb0c10e814d017a 0x18cc1f7835b0c32 0x9ec31483810306))))))) (q (q (q (q (q (q (w 0x9dc13980470082 0x9c05483a504b2 0x139431b819f010a 0x67e0d080d90342) (w 0x7ec08681450255 0x15142a981a183aa 0x173c2e8851b0a3a 0x18340d6820d0942)) (q (w 0x2f407880eb0c36 0xffc20c863107e6 0x2ac05484e70c66 0xbd42728637010a) (w 0x2160cf802706b2 0x117c24d870f08f9 0x18ba0cfc4f90e16 0xcf2118c3d307de))) (q (q (w 0x2ac0f681d3029a 0x74a138c10d004e 0x79c13dc40b0e6a 0x18e426d84df0836) (w 0xcd430c810d04e2 0x9e433f81830c66 0x2a415e8259008e 0x17fc05e861b0156)) (q (w 0x166c05a864f01e6 0x8cc318821d004e 0xf4c31783db0c52 0x8c6042862d0462) (w 0x13c420d84af09b5 0x13e42e185e708f6 0x79c20d84e084e3 0x150c2d381d30816)))) (q (q (q (w 0x1102138c2710a4a 0x147c2e1853b0b5a 0x151c2a485250a3a 0x7b420e81d30a86) (w 0xafa143c10d09f2 0xf6c32786290462 0x9c042862d016a 0xe0413782ba8463)) (q (w 0x18bc314823106ae 0xf6c327859b07a6 0x9c042862d016a 0x137c0a084388463) (w 0xa1c31c82a989b6 0x186432984190c62 0x9e40c1863307fe 0x9c05580a9008e))) (q (q (w 0xb8431a82e305ba 0xd6c185832d0582 0x186c05a864f0b36 0xd0c1be8027017a) (w 0x18bc1ed86290462 0xb96042862d07a6 0x13e423f86930815 0x9c41c6819e862b)) (q (w 0x12f431b83f308be 0x2ac18a841b09b6 0x4fc270419f804e 0x60c0a881a30276) (w 0x4340cf42718302 0x2a413886190ca6 0x62c143419f8c6a 0x177c25784cc850f))))) (q (q (q (q (w 0x3c4052851d0676 0x11fc07e85c707d6 0x60c0a881850346 0x107414386190302) (w 0x13e40cf863903da 0x193c01380ab0152 0xb8c2ff83430586 0xf6c31482e10c6a)) (q (w 0x60a0cfc3d30c5e 0x334389428782aa 0x12f431b80f10c1a 0x106c20e863909b6) (w 0x1864329810d062a 0x18c40cf8633050e 0xb9410e83590466 0xb8c170837d0c6a))) (q (q (w 0x186c11882c30686 0x2f42cd80b50c9e 0xf6c1e986290c5e 0x2ac05480850c5a) (w 0x172c2244085804e 0x2a419f8418833f 0x9d41ff839b0d6e 0x186c2728637035a)) (q (w 0xf7431482770e42 0x9c31583d90c5a 0x15540d04231810a 0x16f428d851f0a8a) (w 0x9c05580a90b72 0x68413f844a8343 0x834118863107e6 0x6b407880eb0c1a)))) (q (q (q (w 0x1adc05484e50c6e 0x186c13a863304b2 0xf7431482770e42 0x9c31583d90c5a) (w 0x99c22441a1810a 0x1864285814d0ad2 0x18e410982710abe 0x13dc1b8836f0776)) (q (w 0x15fc2db85e9069a 0x170c2e285250a36 0x83420d845f08f2 0x183420a802d0c6a) (w 0x90400482c305c2 0x6c15e80f101e6 0x85c1918329043a 0x26418e83050c9e))) (q (q (w 0x2ac05484f905ea 0xf7431486b7004e 0x18cc27283ff0342 0x18ac1ec862d09ce) (w 0x6c35e40a9810a 0xaf2118c3a50592 0x8c41de834301d6 0x18a431681a10152)) (q (w 0x18ac35b83dd07b2 0x1ae2013c027010a 0x1cc160408585ba 0x68617082b88153) (w 0x157a118c69103c9 0x99e10980010e2e 0x6ae0d381ab0e31 0x3e213fc2eb0435)))))) (q (q (q (q (q (w 0x26406042c98d5a 0xc16125823c85cb 0xc561e68219079d 0xcf626d814109bd) (w 0x78219fc41107f9 0x199c26743438362 0xf821a6c4b109f6 0x16342f9437d8cd2)) (q (w 0xefe27d8391071b 0xf061e98501075a 0x96e12d826304cd 0x98e1288249082d) (w 0x11ba1e6c38306bd 0x117c22243cf853a 0x110621684908823 0x13e61a786cb07c9))) (q (q (w 0xbde17f82f704cd 0x9fa17fc38706b9 0x5a41e7427f85ce 0xd8a1aec4910912) (w 0xeb41ca450b8466 0x144e39e81828a23 0x146e022803d0579 0x9a428b855b0ad9)) (q (w 0xb4c23c451d8002 0x14842c342d3883e 0xb1c1f2451f83a2 0x14961d3837c8a43) (w 0x161a29cc135024d 0x13ea29dc4fb0bf2 0xeb41be45438be6 0x17a42f585f28a8f)))) (q (q (q (w 0x13c6278854f89f6 0x3b22a9c5630425 0x120426d455580d2 0x157e2cf85868903) (w 0x13ec10085230bf5 0x15362ae854c8403 0x158e27d81d10bf6 0xd7a2b4c0b103da)) (q (w 0xae22b6c35b0036 0x7f22bdc2bd002e 0x17dc27d457f841a 0x169e2a681d48b0f) (w 0x15b62b6823f06b5 0x16b615c857b0481 0x16de00e801b03c5 0xaa22dcc1f309c1))) (q (q (w 0xe0c1f745bd8706 0x78400c81268b8b 0x17bc27d45c783be 0x173e20e84068b9b) (w 0x7822e8c13b03c5 0x4dc27045dd8132 0x10522efc433082a 0x17b621985e98236)) (q (w 0x104c20a801d0479 0x15442f585428bdf 0x136a2f5c1ff0aa3 0x16641f145f3885a) (w 0x21413685ac8bef 0x158410945f98436 0x1034097842a8ac3 0xe0c2b64663880e))))) (q (q (q (q (w 0x84e3a382128ccf 0x7f22c9c59f0b25 0x1bb42d545518aa2 0x16ae33483e28b3f) (w 0xe3627d838d0725 0xd6a334c2210549 0x10b4244467b8466 0x1a4610e82ac8cff)) (q (w 0x1442143c067050d 0x141c343451187a6 0x109e28184268d0f 0x13e21f3c50507cd) (w 0xf4c2a344f987aa 0x1a6e01386c68d27 0x2138c06704e1 0x145c00045158a2a))) (q (q (w 0x145e29580f88003 0x3e2295c52d01f1 0x14c407c452d8a5e 0x13ee2fd84fa81f3) (w 0x14a2293c55d0a4d 0x178c2b245298aba 0x14ae2f2852a8a5f 0x14b2298c5c10b45)) (q (w 0x165c28a452d8b82 0x15762cb85608a2b 0x150229ac55b0a69 0x156c00045418ab6) (w 0x156e28186588003 0x19a22b0c5010d25 0x117c23c456584c2 0x3ec21d84908b2f)))) (q (q (q (w 0x15fa21dc46f02d2 0x76434b457f819a 0x170600a81e48b47 0xefa2f1c58d0a85) (w 0xa7424743bf84c2 0x108c21282c88bcb 0x1404c8230884b 0x11f62e6847c8bf7)) (q (w 0xa0a32cc26b0b59 0xafc15c86698082 0x12440b4846e8d27 0x178c1ca46a18912) (w 0x1aac1ca45e3819a 0x8341d880cd09ee 0x1ace25e85f28d5b 0xc6a35bc5cd08f1))) (q (q (w 0x40c20b46b98132 0x36a35dc21d0836 0x2cc0f046bf800a 0x10b41ae46c7836e) (w 0x19de0d286768dab 0x1aca23ec45f08f9 0x1c142b946d9870e 0x88c15646e18936)) (q (w 0xc0c12d422380ae 0x13d435583928607 0xafa355c20d019a 0x10602080030482) (w 0x12641c946ed8506 0xd2a24cc4f50afe 0x5400444f58162 0x14ac2d984288e07))))))))) (q (q (q (q (q (q (q (q (w 0x1aae1d886aa8e17 0xd7a387c42d0bdd 0x12bc26f471385ea 0x33424c471583ce) (w 0x27c2fd44998762 0x122238bc31f0bf7 0x84c18347318836 0xc1e09984288427)) (q (w 0xd6a214c3f10941 0x1cd61c8821d05ea 0xd841ad8099063d 0x8bc21784128e73) (w 0x1cee1178412885f 0x133a39ec2950501 0xd82183c4cb060e 0xa2c22244cf843a))) (q (q (w 0x93420a428b851e 0x8e41b0428f8832 0x1d0e04d81e08e7f 0x178a3a3c221068d) (w 0xf0c10d45e384c2 0x2ec39f43c3878a 0x104c00e8124878b 0x7040dd473f882a)) (q (w 0x48c3abc1e503c6 0xe141b047598172 0x154348422f845e 0x86a348c0ed06c2) (w 0xdfc10d475b886a 0x10c4209437f870a 0x1cee218873a8ebb 0x1d7e209824b0bdd)))) (q (q (q (w 0x17cc3b1c3350565 0xa5c32a476d885a 0x10d41594655865e 0x1194244476f842e) (w 0x1dce09d81008ee3 0xace10b82510565 0x1dd62fa87050935 0x17123bbc1f109bd)) (q (w 0xc0a3bcc2910526 0xd942b0430385f6 0x1d1e17e87468ef7 0x1d1a3b8c27f0ee1) (w 0x12fc3bb453b8a76 0x1df605380e48eef 0x1cea2cbc2cb0b2d 0x83424c43f987f2))) (q (q (w 0x1cee232821a8933 0x1dfe15c824b0b59 0x14742b38211044d 0x3c019808d0002) (w 0xd2c1a383910726 0x23626184de8067 0x84611a867906c1 0x9a228ec32d0435)) (q (w 0x49a134c6d30e96 0x13d22b3c437085a 0x3c11344f586da 0xca007c34b068e) (w 0x8a439c403385fa 0x2dc2854227842e 0x1d2e14987688cf3 0xaf23c0c41b082d))))) (q (q (q (q (w 0x2dc1af478384f2 0xa5424447858632 0xb6c21686b10f0f 0x79c3a884168f13) (w 0x9b415c4751843a 0x1cb616d872c8573 0x86c16f84350d41 0x1e3618c835e8f17)) (q (w 0x12423c7c4e50505 0x19a415f47918276 0x10ea334c2330d62 0x1e1c350443b852a) (w 0xa6e21d829a8f0f 0x138c349824d0d41 0x10ee16f821509ca 0x13422b7c2930add))) (q (q (w 0x162c01944d18ce6 0xce1f085990d86 0xade1b182b70749 0xc7a0a7c14f0895) (w 0x26433d46738652 0xaf23c9c23306c2 0x8ac3ae479580c6 0x1e5e09a81248ebb)) (q (w 0x44a3ccc2990435 0x7cc26e41138842 0xbf41a544218866 0x1e6e17e83468867) (w 0xd423cec41d08fd 0x7fa3cfc3910dca 0x4d40ce47a18d4e 0x1e9618e83a48f47)))) (q (q (q (w 0xe4a3d3c4950edd 0xcd410d47a9819a 0x86c14e84888f57 0x1ebe21684128f5b) (w 0x13da3d8c3310989 0x26400447b3841a 0xdec2b047b58032 0xd84194867c8f6f)) (q (w 0x86a3dcc285046a 0xfbc1e3c3c9078e 0x540bd87968793 0x1eee0cb817e8f2f) (w 0x6023dec48502fd 0x6440bf47bf890e 0x1f0e03582c08f83 0x60a3e2c3290635))) (q (q (w 0x1b9a3e3c5130252 0x5f2373c79b05fa 0x1dc417f47c982b2 0x45c20a47cb870e) (w 0x1f3e03982be8f9b 0xe4235cc3290d71 0xd1a352c3e10d4a 0x4a2372c3970dca)) (q (w 0x45c0be47d18272 0x1f4e00380c0822f 0x60a3eac0cd0e01 0x19b43a947d78206) (w 0x136a380c20d0e02 0xd1424d47638ec6 0xd6c3da8360868b 0x1f660d681d08f6b)))))) (q (q (q (q (q (w 0xe2a3edc48702fd 0x19cc1b0438b816a 0x2211ac235050a 0xe8c0544285812e) (w 0x1c1c15f47dd803a 0x10c39547078152 0xa8c15f47df8306 0x1f8623184f28547)) (q (w 0xe923f1c3170b05 0x47c0f142818502 0x1f9e0b1848a8fcb 0x1f1a3f4c0d301ed) (w 0xafc15e8233008e 0x106409c81248fd7 0xfc422541258826 0x1ca639484488273))) (q (q (w 0x434397865b03a9 0x1cbe11984188cb7 0x1bf2092c2330249 0x1d5c09380fd026e) (w 0x43c08387188dfb 0x138c1fe845a820f 0xbce14b82f28fdb 0x5ba3f7c71d093d)) (q (w 0x6b40e747f18a7e 0x1bbc151850a8fe7 0xd4c33e42a38466 0x96422543538652) (w 0x74438a849e8cfb 0x1bf400a875683a3 0x133e1b284ce8e2b 0x1fd600a80170831)))) (q (q (q (w 0x1fde06b809901d9 0x3b23e9c0030fa5 0x2e414247f98e42 0xafa3fdc1e303be) (w 0x1ff616f86a1049a 0x7ea3ffc42d0829 0x36a0d3c1a7040e 0xfcc223480181e2)) (q (w 0x1bec39d4803829a 0x1cee14982828df7 0x902402c24d0481 0x10d424448078496) (w 0x202e11082ac9013 0x5d2406c2cf08fd 0x1584316453d8a7a 0xfbc07183d0901f))) (q (q (w 0x2046165862881c7 0x1d1427d447988f2 0x5f401e87028e8b 0x1b4004470382fe) (w 0x124414c846e9027 0x98431648158916 0x20660338812902f 0x5f40c081511025)) (q (w 0xa3c11e48138322 0x18c4110862a9037 0x4ec09b817c903b 0xc6e195831a903f) (w 0x20860c181530e55 0x18f616682d70c79 0x1242356c2610d59 0x7040f2482384fe))))) (q (q (q (q (w 0x1b409b8128904b 0xfda413c17f02fa 0xa92414c5190b4a 0x1b4076482b84c2) (w 0x1d4076482d8176 0xeb41db8612905f 0x18861f986208c27 0x20c610a821707a1)) (q (w 0x60230ac6130c29 0xbc2419c0130032 0xb2c1f148358432 0x60401f8158906f) (w 0x4ec09b80fb103e 0x20ee13f83ee9073 0x86a41ec2610729 0x167c20342ed85da))) (q (q (w 0xd161a284068b3f 0xc7c39c8005047d 0x13fc22f86b68e73 0x20fe0a684468d6f) (w 0xaf213ac2750579 0x1a4a032c2e300ca 0x1a4e2d682410526 0x161a420c5010c5d)) (q (w 0x1e7a338c3f30ce2 0x47400f479f85fa 0x192a036c06d0172 0x1902421c37106da) (w 0x1f6c21c464186f6 0x1904321425184a2 0x7140ef46419086 0xd6c126856c8c87)))) (q (q (q (w 0x1f6e01f817c849b 0x78c0ef80970375 0x1fae03587ea9087 0x1bea3edc7db0301) (w 0x138440a84dd0662 0x201412882be8df7 0x1ff610a87fc908b 0x211e10a82830cad)) (q (w 0x1ae2424c4371029 0x13fc3b2435586aa 0xb7e16f88088d73 0x1d4a2acc4fd0ab1) (w 0xf64219475389fe 0x1d960a987c08867 0x1d1a2b2c3db0ac9 0x141c41b474787b6))) (q (q (w 0x1d660028758906f 0x14ea2cbc5070b2d 0xc3f5453b87b6 0x1c0627f87008fd7) (w 0x197a424c0fb1091 0x13f41a645038a06 0x85610a8658869b 0x11e232cc3d90dc9)) (q (w 0xf4c01944798a0e 0xb4e28382d28067 0x1e6a1eac3d509e9 0xe1411344f587b2) (w 0x197e1eb8836844f 0x1b9a1dfc3db077d 0x1cc38346e587b2 0x1c1e1ec879e8dcf))))))) (q (q (q (q (q (q (w 0x11b2289c5131089 0x4743ab446d82c6 0x1e7e1f984088f37 0x1f4235fc0030d7d) (w 0x183a41bc01d081e 0x102a2fec5fd059a 0x2cc1a1460f8442 0x13e627c862e8687)) (q (w 0x782422c41b1029 0x1409341c38386 0xd82425c8430376 0x4c0f1484d847e) (w 0x2cc0db81e4909f 0x902429c81910a3 0x1b9e3738855908e 0xa0a42bc0470ce9))) (q (q (w 0x10c381485988b2 0x1054147843c8e07 0x106c10e86f0851f 0xd0e1a18100887b) (w 0x137202bc05700f1 0x87c17b485b885a 0x1fec08e8008843f 0x78242ec34305ef)) (q (w 0x15620e2c4dd038a 0x206c20c485f841a 0x1d0e05987429037 0x218600182790ce9) (w 0xbdc39087430dbd 0x218e05980ec8e87 0x112a432c261072d 0x1304256486784c2)))) (q (q (q (w 0x21a608f828e8983 0x1dfa435c32d0989 0x199435c43ed87da 0x92c3b446658ea6) (w 0x213a125c35f06c6 0x2dc0f04769802a 0x21b608f81de909f 0x21be01f80470579)) (q (w 0x153e27e854f0ab1 0x13a22acc7b109c1 0x1ca434447b1892a 0x10b439f4729829a) (w 0x21c629f86888e7f 0x188a13dc10d04f5 0x2ac1af4873829a 0x21de282866a90eb))) (q (q (w 0x161a3f8c7f109f5 0xcc4263487989fe 0x12ec2a085d8898f 0xa20d7c1bf035e) (w 0x18d2014c25300fa 0x434326407d8ca6 0x6fe0b986890c46 0x1eea129c45f107d)) (q (w 0x3fc2be454180c2 0x13fc167847c8afb 0x19363d083948bb3 0x154a2aec3b30ab9) (w 0x14821d9c3b50766 0xed42ae437786ee 0x7ac0f485188a43 0x15762be815883d3))))) (q (q (q (q (w 0xf8a3d0c5cb088d 0x1ac0bf47bb875a 0x21f6038872a90f7 0x21fe038811d0301) (w 0x2052440c2770579 0x21e2441c69902c6 0x75243cc45f0f42 0xe52442c0ab0206)) (q (w 0x9fa221c4f70886 0xb6410a44f78db2 0x221e00c872a842b 0x1eee27f82d70f75) (w 0x208a444c08507dd 0x6b42a8488b886a 0x82610485168aa3 0xbce32b82f30579))) (q (q (w 0x102420682450855 0x10ae14e821a848b 0x73e0f58105039d 0x5ca0f5c14d0e89) (w 0x1c6a28bc18500aa 0x11a43ad471b818e 0xbb23a2c48f0922 0x7ea174c74505d2)) (q (w 0x20cc14242ed829a 0x47c3f281df0fb6 0x20ce1f984a08eb7 0x17a23e4c7db0f91) (w 0x1d0422545e98282 0x210a446c3f30a86 0x1bec245488f822a 0x22461d686468df7)))) (q (q (q (w 0x1862449c21d082d 0x88439948958302 0x5ac0b286988e67 0x225e038818282d7) (w 0x18f430082cb0c15 0x181e16686068c03 0x224a305c18f02fd 0xb34301463d8206)) (q (w 0x64c08a81808c07 0x11c22a873c9127 0x18a402c85fe88ab 0x226614b82f08e7b) (w 0x138244dc11b1085 0xc11f489d885a 0x183e086860e913f 0x19f23a4c74909c1))) (q (q (w 0xbe4133467d829a 0xd2c10f834e84cf 0x22860b08100843f 0x19423cfc10d0f3d) (w 0xb2c3354651829a 0x229614b83ca9147 0x22027c04f01c9 0xac41d248a7817e)) (q (w 0x226e07e889a8563 0xc12454c23306c1 0x2032182c01b06ae 0x49a2e6c18b0b9a) (w 0x212c2e348ab803a 0x13c622f84f08b8f 0x212e08d813f0829 0x18422fec3b70bf9)))))) (q (q (q (q (q (w 0x12c4281461186da 0x22b603482a28a07 0x1f2014c0110051 0xf74405407d82da) (w 0x202e1ed882a87bb 0xdda0e2c1f10389 0xf4c3dd437787ae 0x70e0e381c287a7)) (q (w 0x87a0e3c2171115 0x14141bb421f87b2 0xf5e1ed883c86ef 0x11f2127c24f0565) (w 0x66417442b389fe 0xba610b88348333 0x124a1ecc1630201 0xf6e0c282c30836))) (q (q (w 0x534328818b0c11 0x109c25c88288317 0xf72213c45f04a6 0x334380447d859e) (w 0x141603588608973 0x77e08f84a903bd 0x18263f681790579 0x223a328c25908b5)) (q (w 0xd9438947bb81fa 0x20ae1d8885e9053 0x1f6a33cc3190cf1 0x6dc4274835822a) (w 0x1b5e05b86d6907b 0x18da42fc2cb07b9 0xdec31886350a06 0xaf40b484708a07)))) (q (q (q (w 0x9e4035817f0fda 0xeb431647ed82aa 0x140c1be888b89ca 0x27c3ab450386f6) (w 0x18407b488f83ca 0x22c624a86fc915f 0x18cc31688650c51 0x140e281863890cb)) (q (w 0x1b7a459c3590749 0x20a41c948b58166 0x20a6342859306fa 0x12b243ac36510e9) (w 0xca442644c7898e 0x20ca18fc31f042e 0x22bc076483385fa 0x18dc3388632909b))) (q (q (w 0x2f437e48af8c62 0xc7c2c148b7800e 0xaf43de845a863f 0x1ef60aa827900d6) (w 0x18b241ac1951069 0x1e1c1d248b98f6e 0x1dd426582f50836 0xfcc2ed83a70586)) (q (w 0x18cc330837d0cd6 0xdec258863109ce 0x27c2ee47758c6e 0x140c3ba88b88bbb) (w 0x1bf62fd86fc8eeb 0x1dd245dc81d0c51 0xc7a3bac8b909ca 0xedc30648bd817a))))) (q (q (q (q (w 0x1dd435e84e8917f 0x151e2a3862c89d3 0x18aa3dec7bd1179 0x1ef42a3836b116e) (w 0x1c2a3836b0c56 0x151e28184e907fa 0xf7c1be80d10c29 0xdec3ba85470012)) (q (w 0x19d2274c4e909ce 0x18da01ec045007a 0x151e31986311006 0x1856315836b101d) (w 0x2f431683ad1051 0x185630a8775018e 0x1852263c4c7109d 0x219a274c4e909ca))) (q (q (w 0x99a30ac62907e6 0x9ac17f42678602 0x1ef608e887c8eeb 0x1a2a3cdc0050f35) (w 0x8d23b3c7670742 0x3642aa4235800a 0x13060d984c09007 0xb64042830b0a65)) (q (w 0xaf422c81588a67 0x1f8e05b87e29053 0x223c1c0690f05 0x103c0f247938f26) (w 0x103e1af83610956 0xa02433c5e91135 0x14204ac007012a 0x2d43c64037806e)))) (q (q (q (w 0x95c09e80248503 0x1a5c256413d8922 0x1a5e25e830b09be 0x21223c6c42d0ebd) (w 0x1cfc2168415026a 0x1acc18586668e7f 0x7d427048498706 0x17cc2ef842d0986)) (q (w 0xa0e14182c08bbf 0x2ec43ec06f01d9 0x18e427e83be9137 0xe9c31686330c52) (w 0x22de1af82f509c6 0x183431987010c69 0x103c41b82710c32 0x8fc45b85f309b6))) (q (q (w 0xc6425280db0006 0x39c418835f06c2 0x138c1d380f101e6 0x9c3304271818e) (w 0x1436286861a881f 0x3b418c80170011 0x9c42cd835f06c2 0x9f6149827c8cc3)) (q (w 0x18cc31484fd0bc5 0x9c31c862d0c1a 0x37a2f1c4e3074e 0x51429480490096) (w 0x9841eb864d0b2a 0x18cc31480cd041a 0x9f41d3862d0c1a 0x9c330827109c6)))))))) (q (q (q (q (q (q (q (w 0x18cc25c86348097 0x8fc2f9862d0c1a 0xd7c1b08619094a 0xe9c02580eb00ce) (w 0x178c418800309c6 0x1ed2025c0f10cc2 0x4c1b040df906e 0x13fc3564017802e)) (q (w 0x18b4319862908be 0x9c601386350c1a 0x18b431c87b70c5d 0xd8400b823e84fb) (w 0x18ca00bc0bd0d16 0x15b417a862d077e 0xd7413e86d5086a 0x18a442084e3074e))) (q (q (w 0xba4452423f8096 0x12c18a80ef047e 0x162c39a880a847f 0x9f601382610dc6) (w 0x17da252c0270d09 0x9c317860104fa 0x18a4077862d0c66 0xc5427183a71082)) (q (w 0xfa4025c04b047e 0x138c319423f8c5e 0x334106864c84fb 0x12e61308315804e) (w 0x9c28083650a49 0xdf2025c23f0096 0x43429e423f804e 0xa5c2f2437d804e)))) (q (q (q (w 0x149621b85b8852f 0x168a29ec3d30bfd 0x13fc31a4097812e 0x168e01385aa8b17) (w 0x186a2d5c2610821 0x158e013850d0ac6 0x2f406d889f06c1 0x1641574017802e)) (q (w 0x18a431985ff04c2 0xcbc2b645b9804e 0x9c2fa45e38656 0xe36013838c8bcb) (w 0x1ce20f0c35503c1 0xd56025856d0bc6 0x15b6415866d0afd 0xf921a3c027068d))) (q (q (w 0x9c1f043e5804e 0x178e013868687c3 0xe4a1cac0270729 0x9c1c84393804e) (w 0xf8e01383e28723 0xd421a7c027069d 0x9c1a54351804e 0xe5e01383968697)) (q (w 0xaaa1a4c0270691 0x9c15642ab804e 0xa9e01382a6855b 0xaba152c0270549) (w 0x9c1a642af804e 0x15a60138568869b 0x13ea2fac0270d55 0x9c2a144fb804e))))) (q (q (q (q (w 0x161e01385868a87 0x1262100c0270401 0x9c1114499804e 0x17de01386908447) (w 0x19aa007c027001d 0x9c3d44601804e 0x198601386b68c9b 0x153a335c0270ce1)) (q (w 0x9c2ec454f804e 0x19b601388768bb3 0x110a338c02710f1 0x9c0f54443804e) (w 0xace01382b283d7 0x1fc2342c0271119 0x9c2f54687804e 0x154601385508bd7))) (q (q (w 0x1732278c02709e1 0x9c26845cd804e 0x13a601384e889a3 0x2192348c027115d) (w 0x9c28146ab804e 0x1ab601388a28a07 0x1562013c0270d49 0xe5a2acc85b085a)) (q (w 0xa5437646a5818e 0x1ade170848f0b5a 0x18621aac65d06a9 0x1bb602a805902fe) (w 0x16bc380c55f069d 0x186c31884070162 0x1dd43bf47359176 0xda39cc38305c2)))) (q (q (q (w 0xa7c041816701c2 0x147c1a54037891e 0x386315861b0162 0x183228fc6eb068d) (w 0x78425646eb81e2 0x16140fc819e83c3 0xbd41a3865901c2 0x4040e081f1095a)) (q (w 0x12240b4813b08ba 0xd940f384d91046 0x38613f83830c56 0x18340fcc3b10629) (w 0x40c0c180f1028a 0x183c20580550c32 0x16142ba866f055e 0x15e218ac0b1069e))) (q (q (w 0x18642dc805910e2 0x1d142ff81850322 0x7840d981010332 0x106c21b83150c36) (w 0x22ec13080e109ba 0xe0c31583650c52 0xfec319827f0c5a 0x16dc15f40e18c62)) (q (w 0x7840db80090ed2 0xc560a686828333 0x225c2c486190a7e 0x874120801d069e) (w 0x6e407f819c8af3 0x196a038c00500e2 0x4040c88619029a 0x6940388009036a)))))) (q (q (q (q (q (w 0x1d3a038c0550c36 0xd2c2c4853f037e 0x1fc03884ad05ea 0x2c42bc82bf00aa) (w 0x10dc26c81990c36 0x1043c381850e4e 0x18c4070877f0d6e 0x18ac1c4836507f6)) (q (w 0x1c6319827f0706 0xaf403f876b0339 0x74c31e834e81c3 0x16fc2dd854d0d82) (w 0x1e3413083f1088a 0x186c05880e10c52 0x1174234810103e2 0x208c3c381e70276))) (q (q (w 0x1c4216885b0cfe 0x18ac27183650c66 0x9fc272862d0706 0x164394407185fe) (w 0x1dfc22e862904c2 0x1e1c24486190bfe 0x40413f81950336 0x20540c2862d0c66)) (q (w 0x9fc37b82fe8333 0x105409a81008337 0x128c0cd88150332 0x12fc1c184e509c6) (w 0xaba038c07109a6 0x20ea0ccc2210b3e 0xe1c1f7407180e2 0x24c052419b80e2)))) (q (q (q (w 0x18ca052c33b095a 0xa920dac5750aca 0x102c2d7857704b6 0x2b41b781e50206) (w 0xd441a380ab015e 0xbd425581b50b0a 0x1ddc27183fb014a 0x12f426d841b0646)) (q (w 0xe1c07886310442 0xd440da8584814b 0x72419d82f509c6 0x29430d81f50162) (w 0x88416184df067a 0x18ac31486d90c62 0x1d3442484bd0336 0x18dc0388387042e))) (q (q (w 0x1c4272862c80e3 0x12f421540718c6e 0xbb2052c4db0912 0x2b6319860d041a) (w 0x12e412c85ad0c51 0xc39d419b83f2 0x1f5a0dac6930b5a 0x19bc157840b00aa)) (q (w 0x9841eb85910aea 0x5140a686191176 0x18cc30680cd0336 0x6d40cdc6290c62) (w 0x138c05286d50836 0x1c41d38637078e 0x138c1ae41b58c5a 0x1c431b81b5086a))))) (q (q (q (q (w 0x18b4271819a836b 0xf1c3bf84890836 0xe243a58637074e 0x1c417f829d0cfe) (w 0x8a409e419b836a 0xe0c1e380f5086a 0x6842b7835a81eb 0x6d61fd8696827b)) (q (w 0xa8415e82810c9d 0x2f427181b48373 0x1de43b083d10502 0x20c4052842d0372) (w 0xe0c025821101ea 0xfac03886370336 0x5a4080404b80e2 0xbac0e388090276))) (q (q (w 0x10d426d84e1097e 0x18dc025865d0712 0x19741f7404b80e2 0x29600a812880e3) (w 0xf4207ac6a70c99 0x21aa0cdc83b052e 0x6d62f9889d0396 0x6e61ba83790aa5)) (q (w 0xab20dfc1cb03e9 0x1a620e3c417043a 0x177c09d83ff089a 0x1dac38b41c983ea) (w 0x2f41af856f0656 0x7c432184de83f3 0x96e0d8884e8453 0x1472140c0b70df1)))) (q (q (q (w 0xa5e27084df086a 0x1eea14ec35709c1 0x190c42d42ed8276 0xc5c285432383e2) (w 0x19fc0b48440867b 0x142fd85828697 0xdd603387c086df 0x1c0a1bcc6cd0a85)) (q (w 0x53410043d1800e 0x12ae2e082308857 0x18e225cc4330c59 0xec437544d389d2) (w 0x14761d6862f09d3 0xd2a2b2c11f0831 0xbf41c6457985c2 0x10b43e585f2871b))) (q (q (w 0x18b417e851e8b23 0xc740c183a50206 0x67400380670072 0x10dc0b3808300a2) (w 0xdc247829f0836 0xd9402584950912 0xb9c1c1862b070e 0x21042c586e905fe)) (q (w 0x13a432686ea806f 0x18a43a385810b1a 0x10b417e86310bf2 0x12c27387cb0c5a) (w 0x18ac1c3838906ca 0x21042c586e90706 0x11043d1841480a3 0xfb43b5842d0af2))))))) (q (q (q (q (q (q (w 0xe0c12c82610c52 0x159c3fd408381e6 0x1e1c137806f09b2 0xb9c3e781a1057e) (w 0x59c3c688ba82cf 0x10cc10e80b10c36 0xffc17f8365068e 0x18ac17e849500a2)) (q (w 0x1ba42c5804b0706 0x20c1c841679082 0x13a40b385810b1a 0xffc31982ff05ce) (w 0x18ac17e849500a2 0x1ba42c5804b0706 0x1fdc18e40839082 0x186c058871082cf))) (q (q (w 0x1cac0048103023a 0xe9406380d901ae 0x217439a41a1841a 0x106c26c84370322) (w 0xa541398787091e 0x1cf430c81670342 0xe1c1b2849500aa 0x183407983830c56)) (q (w 0x20c316865d01e2 0xfcc17f82e70712 0x12c02886330c62 0x59e42086e90b16) (w 0x96414a87310331 0x101c0c288448333 0x16ec29f85e10d12 0xfcc24a85470b7e)))) (q (q (q (w 0x12c02886330c62 0x68642086e90b16 0x2ac05881c50c35 0x16cc097852a84e7) (w 0x101c20682470cc6 0x19bc2e584470292 0x9cc1a7869b0b0a 0x1a340ca8101037a)) (q (w 0x68430c84c908e6 0x66401b845d08d2 0x18c4025863307e6 0xb9c02880f10c52) (w 0x162c1b282ff0c56 0xe24041862d0cba 0x1ba41c188bb02ce 0x1af43d241bd9082))) (q (q (w 0x1cd4015806d0686 0x6f420d84d9086e 0x117423481a10c32 0xfcc0b38199006e) (w 0x125431888bb0476 0x18ac1c383650096 0x3cc02886330706 0x20c316865d01e2)) (q (w 0x1ba417f82e70712 0x1e3431488410b16 0x125402883ff0706 0x2104374858b0096) (w 0x105409a80e0806f 0x1ce421685790882 0x20c316803704d6 0xbfc173805107fe))))) (q (q (q (q (w 0x1ba42c5804b092a 0x1d8c3a640379082 0x162c0258495006e 0x186a028c8410dd2) (w 0x7400d80b10eae 0x8744028707000a 0x197412c862d074e 0x12543a6876d0b5a)) (q (w 0x210417080370096 0x1ba43158051086a 0x15fc30640838b16 0x1bc00480a1034a) (w 0x20c15f80e901d6 0xcdc020856f0792 0x165429182930436 0xb842d682590722))) (q (q (w 0xbf41d384950eda 0x10d432e862d0096 0x1d34374862b00a2 0x14601b858b1082) (w 0x1b0406e80c306a1 0x1b942ca858f0a52 0x1834066864d041a 0x1ba42c5804b05fa)) (q (w 0x8841d3862d1082 0x18a424a876d0c62 0x18ac01b83ef00a2 0x2104374858b0096) (w 0x20c3b7865c8107 0x2104025849507de 0x20e374858b006e 0xfbc041876f078d)))) (q (q (q (w 0xdc420804b092a 0x1d8a041c6e90b16 0x1ba402580c3892a 0x3762c58841006e) (w 0x28403680670011 0x127c07481a50956 0x7c4257886b0672 0x149427084db0052)) (q (w 0xd4405580b10c36 0x15c42b9871d0d82 0x18c411d822107ba 0x18ac374804b092a) (w 0xbac16180510c52 0xdc02a858b04fe 0x5cc30c40299082 0x122c0c2819100db))) (q (q (w 0x40c09b810108ce 0x15d4156821d082e 0x126c2ea85d30a7e 0x130c27085ef07e2) (w 0x12c01485f3095e 0x14431480370dd2 0x20c13f82eb0586 0xa602a88410b16)) (q (w 0x12c01482fd0ea9 0x18ac42086e90b16 0x1354049833a8053 0x78c447875703ca) (w 0x12541f580b10c36 0x9fc01b86e90096 0xd4405588410b16 0x40c273862d05fa)))))) (q (w 0x15cc36085e10816 0x10b4318822107ba 0x12c02a80290836 0x144314862b0dd2) (w 0x21042c580830586 0x53 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(7,846849518089030855946956030024),(11,4665494015986939910300881038573714),(19,38689205310399632647012426),(20,129206978732161),(25,21269980672137193424543189720009203790),(27,1777793),(30,8486466158036507517062),(32,69521130771167260804972683),(37,136905372737650),(39,66497856833785376934101131),(40,14362992769),(43,82209907568657337390530567),(50,1013423729169260689),(54,1360182748199043086),(56,1013430327178821832),(62,131951059410991),(64,1008927827264381072),(65,14363000961),(66,123709286916303),(70,1121515068766748853),(74,579422437386256546727319494803),(75,12416606359),(82,1035927981128999055),(84,113813011087535),(86,1414258936324177967),(97,1121523865396904051),(110,15571067009),(111,8597155634077878247562),(113,68010121106633110146613403),(122,1418684466264162333),(124,222104838832168),(131,31131758528153741401669642),(137,727942899128487870845396770822),(139,1040428282691272873),(146,69823804979453883109982342),(149,93469629595694),(156,1630427866859126826),(158,596755109167340391702982099142),(161,128658296430691),(167,1630361895557480459),(181,1121528813870096557),(197,8855491076861515391019),(205,72846082648518057325363356),(207,1914089222441615402),(211,172627016982570),(213,2029371555880986820614),(215,36272091640008663909163026),(218,9187568552323835429075),(220,224306882355276),(223,134702591033512),(225,103916131229846),(226,1121523862846480534),(227,100953866267494516076961806),(228,5050919227134584060054008252252340),(231,11437526291494759424041),(232,7505259151439076775040469900345366),(239,8966158076143683952815),(240,604188189753717388217981264050),(244,1842038771873669164),(245,576519580202450991),(252,40213812373937936830806578362224017591),(256,70372099964954),(260,1747430194014388253),(264,972895730972352647),(265,34457559077345613054541842),(266,8486515704233438339277),(271,6936839127603273488371326264623110),(273,12322888955985366491143),(275,9187568539678377894089),(276,1121515066753458342),(279,1121523315238314134),(280,8486326530506415587462),(282,8929206034605582499975),(287,70375254491224),(290,891425031574052344718489354278),(293,995413729243398294),(294,8597218685024632193230),(295,136905439715529),(296,70428415436174596618125454),(297,1630365194696540207),(301,968375087236817043),(305,127007620407462),(307,34759827421229969580310534),(308,32039633624114613744893962),(312,1080992568060788892),(314,1058466322915647630),(317,31435871654542306642878486),(318,1990762),(319,132506252378321),(320,972895731307700371),(321,70730204160229230425260170),(322,98416425255046),(323,129204361674891),(325,1630361895557636173),(327,9150666051479267508390),(331,9187564034978970435768),(333,74962293200719307437859016),(334,9187523502031762817175),(337,1040449725315334286),(338,1504246261309063238),(339,12322785372643846045710),(340,9187577558973267247304),(341,1504246261309063182),(342,1504246261309030414),(343,1504245711217672206),(344,66499000698579723998519450),(345,62129588273200),(347,544759813907237043329574289551),(348,1058460275534569670),(356,3099395317540793450536),(361,13577312604388663763017),(367,1121528814205788361),(370,963886330949066886),(372,1008923428546789520),(374,1089971727017304233),(377,72543814313632103021019278),(379,828762948495360138),(383,136904298930380),(385,34759974995184208725999622),(386,119310837670039),(387,7627077366491404415415201427030088),(394,11142315362309238030383),(397,995415378779332754),(399,599232500292500697545736077446),(401,9187564043223428407462),(414,8523382168583599734931),(415,133056142303399),(416,1360145914492403726),(418,35063091988392191936053318),(419,1540279456911474758),(420,12617969311018801217558),(421,1121528813870252205),(422,66528171720760),(423,1540279456911376406),(424,1540278906820018198),(425,977399330801049742),(426,69521536658088626178605256),(430,1085496168627806416),(439,69521167655635012883234963),(442,1085463729074946187),(443,1585333595798102089),(444,3121280),(446,4722830383870988599310),(447,136903762043084),(448,123709622509772),(453,120410952851598),(454,4722884447410435317786),(457,1558296054712647706),(458,1558296054712582170),(459,1558295504352788506),(463,91269532426297),(473,224306882388040),(479,4722848418613416312911),(480,53332421525578),(481,121510733349021),(482,127008090284167),(484,1013428677374443677),(486,1121520016703504534),(487,130307833176236),(488,96768768565387),(489,1585329197751689233),(490,1540284404713799735),(491,12765628834750780792858),(492,130304208887976),(493,1085497259615461425),(494,12322888959833724805134),(496,1585337444088905816),(497,1585337444088905808),(498,1585337444088873040),(499,4464634536726975086647),(508,9187573052624927908041),(519,3383424),(520,1630365194696540234),(528,1121530463137489065),(530,36573880323514957748928556),(531,63145794622822810432672123905678630956),(532,1666456664415027250),(533,576519579531337754),(535,1085494518957662409),(541,133606837706953),(542,1040432130981437511),(544,1121528813870252208),(545,7708172342584394489531290641326106),(554,130305953980587),(566,1080994218401956011),(568,131957301846188),(572,13577731441903123890273),(574,100949475365900790123339790),(576,9187577559523492823249),(588,114860719424489438063583261),(594,3506304),(604,12618554794363924963350),(608,8966135550450710536373),(611,5030639288877022623496438497558675),(615,118207567044679),(616,576527279736946744),(617,9150620989088540393569),(632,576524531562012764),(634,12618090910408166268998),(635,9187573055923462873297),(636,67704568661266704762454038),(637,3539072),(641,1117024664419303521),(642,8671005660219421614219),(644,213856219643910),(645,1040449725517127830),(646,16644489273),(647,113810661916807),(648,1558298803491651610),(649,576949579437753854169768378502),(650,222652312666118),(651,1360184403841900582),(652,224853617901608),(653,114363102093451),(654,761947),(656,222657614946376),(657,3547451),(658,1121528812863414441),(659,3547409),(661,216057524879400),(662,220455571390504),(663,3187015),(664,3285347),(665,8966131047950527881366),(666,3350823),(667,13872528070710057951288),(668,1035925232752582790),(669,38689869442725882091987023),(670,1585346241255710811),(671,3547439),(672,132502896590993),(673,3408000),(678,3547447),(679,66528171753532),(680,576523978249003034),(681,224306009833544),(682,113809789468811),(684,9187568552323835166900),(685,111227595520068409375907920),(686,1117021362864873610),(687,3514711),(688,6510305368),(689,1116992771736354838),(690,1040455772025577647),(692,576527278595825714),(693,1080963428250878096),(694,544998782937743389),(698,3481935),(699,3514703),(700,9187564043226247192749),(701,114363102478471),(702,16644513965),(703,172629432877085),(705,8486470663288824971398),(707,3473536),(709,1966209),(710,3416411),(712,9187577559523358728417),(713,3514715),(715,13577312603838975057999),(717,14429642890),(718,3514721),(721,70375254491216),(723,1950088878576943126),(725,13355951674954057736271),(726,8486466158589753508040),(734,75264635363109005894017224),(738,1121520017039089872),(739,73148498417721920294600872),(740,3481969),(741,3481963),(742,4722875446807444709393),(743,13208413754460270772294),(744,824256049930616982),(748,508965587066945553),(750,116010826260627),(752,3449191),(753,1585329197751664657),(754,3440768),(756,1040455771153162409),(757,70372771053594),(758,1121523315976364201),(759,8560329705974331457736),(760,3383667),(761,1121530463808970968),(762,576524530085412893),(763,100953275899619970961244239),(765,1035943925054292115),(766,7600761199081552584785),(768,70375254458448),(769,8043428987816060264527),(771,8486150848334338334799),(772,584378731421040985658298343599),(773,788225053955334286),(776,963856088674541596),(777,119857237205085),(778,109415387251655096578826282),(784,8486321992267675230262),(799,936862535235461255),(800,136354475982937),(802,1080987070167130256),(804,1117019166458298457),(807,9799065678),(808,1062978719843696715),(809,95667176218673),(810,14832836817),(811,113813011112078),(814,123709890977992),(815,1585329197751697487),(816,62129588469840),(818,4169446096401391386672),(819,75264118786712700272099528),(820,70730683825120790760251596),(821,4722884455657577693222),(822,66526963761232),(823,3481959),(824,62129588420650),(825,1089990971155439762),(826,8486466158039661658246),(827,100615380738099),(828,8966158069548157690003),(829,1040450275608510671),(830,1630414672719790127),(831,1121528814205984976),(832,3023183),(833,11142297321521979711530),(834,4722884455657577725994),(835,576487143736950822),(836,1360145914559586318),(837,118209782169742),(838,132506722082992),(839,118211527385238),(840,8929278100440655380518),(841,4746653366473757432139193024839814),(842,8892366588004559020166),(844,1121528814205984944),(846,1044962122311065775),(847,8338468814851498491950),(848,1085496168627699916),(849,3449143),(850,1558330689328922698),(852,3416379),(853,12766200861180406939674),(854,576522881220673615),(855,1013431426891784399),(856,1040449725382910154),(857,9187573055923462799573),(858,3481903),(859,4888640139939974774716667598012592),(860,1657386792460615728),(861,127000640020519),(862,14698111110),(863,119857237680263),(864,3449175),(865,3383639),(866,1950085030084919310),(867,133603012305043),(868,1040432131183337622),(869,2892119),(871,120406590734470),(872,113811266068650),(873,213310893555784),(874,9187564044875917402320),(875,986407080079843475),(876,9187573055923462873301),(877,1278013),(878,96217603424395),(879,113811198787734),(880,1508769654561849426),(881,3383631),(882,34760011924706101771681818),(883,4746653365566915461932287771361414),(884,2031745),(885,1843228),(886,792726998207307791),(887,1040449725315760270),(888,1044962120432017583),(889,1040432130981970062),(890,15771295827),(893,9187564043773251289260),(894,73148498539319109830754438),(895,1040445877024571527),(896,1932092624492609558),(898,3449203),(900,8634058125027579117706),(901,33853797224871843798024232),(902,833263249520951440),(903,75264524642109967228846280),(905,118761685434451),(906,73148498413213370851410063),(908,1918659564040838266886),(909,9529679895),(910,3416435),(911,100615448510598),(912,12282159242),(913,936862532081139847),(914,1666398390298755122),(917,1053938531213361290),(918,132505379938511),(919,1040455773166624934),(921,108202661326189092844003375),(923,1058466322848465038),(924,75264524637605818181296335),(926,113259361722383),(927,75264524655623515695136942),(928,3416427),(929,932346290217803914),(930,9187564032779745624237),(932,108208048306936699987705926),(934,1085491220020134095),(935,13892706350),(936,93700311349817185785012246),(937,1711429987989159996),(938,1925210),(939,1089971726278901906),(940,133056410607751),(941,1040432681274704047),(942,1121523315976560841),(943,8560329705974532849870),(944,8302003220902328230038),(945,1121529363693281496),(946,1085496714558021774),(947,8080642278821190549639),(949,114363102478511),(950,9187568552323835470040),(951,1121529364297220297),(952,8892389116998885998797),(953,101716906614956),(954,9187491979034602627275),(955,1121529912375042229),(956,1121520016703463627),(957,14563418203),(958,544757697290793402271590924428),(960,127006881923177),(961,129206576603275),(962,1094493471136735379),(963,1085496168627699915),(964,9187564043225576104141),(965,9187564044874642219212),(966,75264524642109967430238414),(967,1094503366003351690),(968,1085495067505270953),(969,8523368657784717525126),(970,114363102478481),(971,100067437764751),(972,130306356682952),(973,1089971726882881671),(974,111225898316026437949849648),(975,108203104088588605979025455),(976,1914089222441812010),(979,1121528812863561843),(981,134705007132872),(982,8892375600151817486536),(983,1121528813870399686),(984,15705260147),(985,1711438234393477149),(988,968387729405624455),(989,1089972277175771305),(990,8634008572235994972295),(991,8892380097151891718286),(992,1085463729074946190),(993,932356186829086859),(994,981904030141407378),(995,8486322025257252274310),(996,1053939081573400742),(997,9187564045425740357849),(998,1044962122311000233),(999,114363102445743),(1000,1049465169229701254),(1001,117659959222411),(1002,1414189112973713437),(1004,1396179110161997846),(1005,96768768655499),(1006,8080606245626125181063),(1007,1053938531213467790),(1008,14020102020550418202669),(1009,69521315270132644193656966),(1010,1040432681274695830),(1011,1085495065357689003),(1012,123155705364619),(1013,7933036814229268979851),(1014,8855495627750747005067),(1015,1878064824006098994),(1017,1396179110161997862),(1018,127008760782983),(1020,100615649869962),(1021,101167352037514),(1022,1085496166949920910),(1023,1121528813870399654),(1024,1013429773328859274),(1025,120410416005259),(1027,1035947225669755014),(1029,12322906976431257542726),(1030,111225898279992691517685777),(1031,14630527064),(1032,113257281757265),(1033,1085463729074913426),(1034,1085496168627437740),(1035,119853948723275),(1036,11745247375),(1037,8523413693231168536710),(1038,126458199138375),(1039,101716571013289),(1040,788225053686874250),(1042,833266548525547670),(1043,8486335539904828006570),(1044,7674777874355515932810),(1045,1711434386572533789),(1046,118209245298823),(1047,62266099870727869073277062),(1049,111829881547431942942285874),(1050,1085468127255666827),(1051,128106460790951),(1052,128655277023401),(1053,1085491220020134100),(1054,1094492919300546707),(1055,1630362445917470767),(1056,1835137),(1057,1089972277175812262),(1059,8634058125027780444298),(1061,1040455771018895529),(1062,1008902534268666006),(1064,133602945056915),(1065,1094475326510383247),(1066,4746653365566915461945481910894726),(1067,69521130766643865874161798),(1068,981896882577301642),(1069,1121530463808970936),(1071,100949475365906288218857486),(1072,8671005660219421343883),(1073,100615649910926),(1075,1089998118584770729),(1076,74962256293718160435437736),(1077,134706416476340),(1078,1040432681274720431),(1079,114363102224523),(1081,1053942371987087403),(1082,118211593576471),(1085,932341891634380939),(1086,113809789468807),(1087,932345739992227975),(1088,986402681496125579),(1089,75264524655624065786445995),(1090,1396207703839662130),(1091,8633864439453518479495),(1092,1013430876934668495),(1093,16308248669),(1095,1089987120582672534),(1096,1117012562409168989),(1097,824254950418817166),(1098,96768164479022),(1099,932341341542989959),(1100,8265136755452319170704),(1101,118211392782471),(1102,1121528813870317752),(1104,98967926169768),(1107,968374535333232778),(1108,1040450275608486038),(1109,1035937327380496551),(1110,1040449725315334283),(1112,69519986919880963575038067),(1113,66499000721093873307435159),(1114,932345739924947091),(1116,14630723681),(1117,126458200178759),(1119,10469777501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2399753,get4 s2399753 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2399753 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b041c9871b06a1 0x24e2b885730b1a 0x16042a6871d03a1 0x2c40d683510b12) (w 0x2104374858b0096 0x1d9408040e1806e 0x137c26185c701d3 0x24a0b3c525113a)) (q (w 0x186439e82ad0a3a 0x14940b381f101d2 0x18a424a80e10c36 0xbbc13f82c300a2) (w 0xbf401b80290106 0x12c31584e70c5a 0x24e42086e90b16 0x17540c2873d0d89))) (q (q (w 0x3a424d848b0c32 0xfc42268103026e 0x227420b84af0986 0x18c421685f30bde) (w 0xbf4049821d0442 0x12c01484e70c5a 0x18a431580370dd2 0x9fc17582ef00a2)) (q (w 0xa6420858b0106 0x87411087af0c61 0x18a431586e90b16 0x19f41d2409380a2) (w 0x69431681e501ce 0xcb424d849d05fa 0x40c06e84db095e 0x1ccc206841b0c36)))) (q (q (q (w 0x18ac01b83f3080e 0x1c743a0863304fe 0xab42b985e10ae2 0x125401483ff0126) (w 0x1cf431486e90096 0x144420858b05de 0x40206ec0830586 0x186c0f280951026)) (q (w 0x10340d281ad0206 0x15cc38e85e1093a 0xfcc04982e70ae2 0x130c25787630c66) (w 0x9fc01b84db065a 0x18c406e86191072 0x125401483ff0e1e 0x210404182eb0096))) (q (q (w 0x2562c586e900a2 0x4040c887e70f81 0x20e404a82ad00aa 0x186404982c30c52) (w 0xffc387863101ba 0xbac02584950052 0xdc26d84c300a2 0x162c041827f0dd2)) (q (w 0x1b8440540959082 0x12bc04a862d05fa 0x18a4315803709b6 0x18c41f980930586) (w 0xbac24a83ff0e1e 0xa431980510106 0x2104374858b0096 0x4740ed86ce812b))))) (q (q (q (q (w 0x60408187f30c36 0x202c156862d00aa 0x16c42d7854d0aee 0x25420d8487080e) (w 0x18a40f380dd0c32 0x18c41f980930586 0xbac24a83ff0e1e 0xa431980510106)) (q (w 0x2104374858b0096 0x35c17b861a812b 0x4041d281ad02a2 0x1cf437682590c32) (w 0x18b415682a5093a 0x16a417e85770e3a 0x130c20383450b5e 0x10dc24384af066a))) (q (q (w 0x138414b84df0836 0x1c3c31883f3012a 0x18a431580370126 0xbac17382c300a2) (w 0x20c17785ff04fe 0x162c025849507fe 0xa431988410dd2 0xc243d8804a8053)) (q (w 0x1ba4014884104fe 0x1dbc333843f0b16 0x162c170804b092a 0xdc37480291082) (w 0x36c3fc80de80a3 0x18640aa818101e2 0x17fc02a873d0dda 0x121c186862905de)))) (q (q (q (w 0x199c196830909b6 0x12543b782e104fe 0x1ba401b80290096 0x14431988410b16) (w 0x55406f81808107 0x1942049c8271032 0x15d40ba82ab028a 0x4343f985490d6a)) (q (w 0x5c30d80930c32 0x18c431482c301e2 0x121c14b81e7061a 0xcb4240830909b6) (w 0xff4173827f0cce 0x12c24a876f05c2 0x162c37480370052 0x20c02886331082))) (q (q (w 0xd7c05e81c8802f 0x17cc0da889d0986 0xa40258495002e 0x162c13f86e9006e) (w 0x1fac30c40179082 0x186c13d800900a3 0x18c432e81f9016a 0x87410887630836)) (q (w 0x1dbc3b68355027a 0x2ac2c5804b092a 0x137c0f3832b06be 0x210400b83ef066a) (w 0x20e01b86e90052 0x1fc07f80730e19 0x1cc0ce409383ea 0x1fc26f84c501fe)))))) (q (q (q (q (q (w 0x1fc0fc809280ff 0x66c10d8779057a 0xd541e4865d0106 0xfbc3b184370eda) (w 0x1254014876f002e 0x1ba401b88410096 0x1cc39540178b16 0xde43781588053)) (q (w 0x564001806b10ad 0x164c1eb404b82ae 0x1fe058861a80d7 0x20e0af815d03fd) (w 0x3b2049c24d09b5 0x1403a82310136 0x186203ac0b3000e 0xbf41c940959072))) (q (q (w 0x37628d855481b7 0x1d5a06fc0691101 0x1792070c0050172 0x104a073c49d0e0a) (w 0x182a09ec5ef0492 0x157c1a8415d82a6 0x59e1bc84f282bf 0x161a0ccc7ef0a85)) (q (w 0x67c2c3419b8aea 0x6861d683e0833f 0x6f626d81bf09c1 0x59a0dfc5cb0b0d) (w 0x5f20b3c45f09fe 0xe52052c17f014a 0x4c438541c9875e 0x74616186008263)))) (q (q (q (w 0x168a0cfc261033d 0x62c0ba41f5875a 0x173c318418b82e6 0xd9c1b4855283f3) (w 0x8ee1b683e48423 0x93628083b70b45 0x17d20e4c0cd0391 0x1c0425242738962)) (q (w 0xd52149c22104f7 0x9214ac5c50706 0xafc09b807b0022 0x8ac2708257082e) (w 0xe4a008c3890862 0x1fd437940258e26 0x60c02d81a280f7 0xd943a4405b8fb6))) (q (q (w 0x6fe0df844a826f 0x802115c5a709f5 0x13fc2524201835a 0x146c021825084af) (w 0x12c289429780e6 0xc14b868b0a0a 0x3f403981f10e86 0x1f443df404b81fe)) (q (w 0xa5e039800310de 0x1f440c084871051 0x20a214fc29700e6 0xe8c42c42ab80e6) (w 0x60441b850f0582 0xa7c15582db090e 0x1f3a14bc073052e 0xa5c0c18251106e))))) (q (q (q (q (w 0x3f4039842d0096 0x644080404b81fe 0x39e1f980e684a3 0x18aa14bc2cb0565) (w 0x5c252429f8972 0xd2a165c7010557 0xb3c15642e789ee 0x7c425f885a85d7)) (q (w 0x12fc0f0877685df 0xafa0f0c1f10366 0x2c41a741d183a2 0x90410b80e2866b) (w 0x55437940e3900e 0x1cc05e87210a0a 0xbfe17f84e0842f 0x1d5a01ec0030079))) (q (q (w 0x22428d433789c6 0x4543e4408987a2 0xa4415f41158202 0x22ac31f42918582) (w 0x9643424127824e 0x18c407386368677 0xf82073c0170c66 0x10dc248434386d6)) (q (w 0xd5608c8126868b 0x421bcc2190ee1 0x143f1401185ba 0xdd60a88374870f) (w 0x14da0d0c5010341 0x13f4139438989fa 0x10602085ac84e7 0x1b9a1c8c01709a5)))) (q (q (q (w 0x13fc278439380e6 0xebe00b8562872b 0x1a421e3c2e30f29 0x3fc2ac43c9802e) (w 0xfae28386ac87a3 0xaf21b7c0b706dd 0xd6a1f6c6570f32 0x82c3f0435b894e)) (q (w 0x18041268610881b 0x10c60cd847c849b 0x10ce30085fd047d 0x45e3e6813f022d) (w 0x1caa225c1350ba1 0xeb431d444d8242 0x9460ca825088cf 0x9a2110c221068d))) (q (q (w 0x87420542698512 0x43402a84770576 0xd1e161837d0d06 0x18ba205c2e110dd) (w 0xe941d386af07c6 0x1664360835105ea 0xb0c00b840f0bca 0x9dc45987c286a3)) (q (w 0x18ac44d838b0012 0xe9c28e862d06da 0x1cc00b86010b46 0x11a630c82c30dbe) (w 0x1cc273850f0e55 0x1cc3ee872a88ef 0xa223bc4e708ee 0x6b4115402989ce))))))) (q (q (q (q (q (q (w 0x2ac00b84e50c6e 0x40c30d86bd0dbe 0x1af400488b50052 0x8ae06c802988ee) (w 0xe9418483510c55 0x11a431786af010a 0x9dc06f87c3043a 0x8ac36f80290156)) (q (w 0x1eac1f7402982da 0xde42c887cb0022 0x1eb2008c42d05c2 0x18d206fc32f0caa) (w 0x6541a2422b9022 0x16e0aa805a868b 0xf841f282c70765 0x1c639c8070858f))) (q (q (w 0x6dc41e84d70959 0x19e41fd84c70f0a 0xd463c281b70632 0x37e21680df0ed9) (w 0x1c221bcc1ad0ad9 0x1e7431c43b38006 0x11a600b86350c62 0x11de2c38575055d)) (q (w 0x111223ec14d0bd5 0x1022144c289051a 0x1102096c133025a 0x188a099c6990532) (w 0x741d9428d8c42 0xece03981830f8e 0x11da204c01709f5 0x1f2222c017103a)))) (q (q (q (w 0x1f0a23bc2e305c2 0x1e4c119848184f2 0x12461bd866c8917 0x126e00e801b0ead) (w 0xb0c0a6833b0af5 0x186427386010c66 0xcee31b80170052 0xcec31686130dc9)) (q (w 0x18dc10e82370c62 0x744315836d018e 0x21f4079862f06da 0x17c00b80b901de) (w 0x21f20e8c62b0012 0x1cac30c842b018e 0x7940d28017087e 0xb8c15f801b04fa))) (q (q (w 0xd5211bc05f0c5e 0xb8c37f8237023a 0x10aa11bc05f0c5e 0x21f40f280c7034a) (w 0x3bc306427d8172 0x8ee00b823a85c7 0x5c19dc40f0b32 0x138c0e843558586)) (q (w 0xd542bd82190f1e 0x2431581d1046e 0x164c0e482e2894f 0x86c135862d094a) (w 0xafc12c822d094e 0x74411b83550af6 0x2402f862b002e 0x18d403e86b880bf))))) (q (q (q (q (w 0xb8419d862e8393 0x18620e8c2c3002e 0x5c13e422d8f7a 0x74403e42378c66) (w 0x48c08c8687024e 0x5b40a682370206 0x241168633002e 0x31c05c887c8247)) (q (w 0x96424d82c0824f 0x138c31b82fd072e 0x49c00b84a50b26 0x5419b41278c5a) (w 0x48c27381270026 0x56315805f0012 0x1c8a02fc003000a 0x1bc3dc41238026))) (q (q (w 0x18d202fc05f017e 0x49e31785ff0bc6 0x1220e8c0030f79 0x146c137804d10de) (w 0x3f42b5404980ba 0x10540a0828e809b 0x8b603182a280bb 0x86c124835b085d)) (q (w 0x17cc10d83f90d42 0x10b4099837f0d66 0x10dc3c884e0846f 0x9f60e088a084d7) (w 0xcde20983050379 0xbdc0f2844b04f9 0x9e1b6802684fb 0x71a13ec17704f9)))) (q (q (q (w 0x20320e3c05502f6 0x8402b433b8d02 0x15e280824c8043 0x74a0fac50103e9) (w 0xdc419a41ed83da 0xcd60e086c8849b 0xd5616080470e11 0x90433a8047108d)) (q (w 0xd6e21688828483 0x116c0b4848508e1 0x5a6054876b067e 0x110421682b50825) (w 0x4fc09a8416856b 0xcfe16c82b8827f 0x1bca0e3c41b038d 0xe5e36480b31032))) (q (q (w 0x1b241cb81550e41 0x18d40cd82ea872f 0x8f42ff8249091a 0x1bc402a8061043a) (w 0x207c314844f0302 0x1b7c2f4844b0282 0x240e0809b03ee 0x1d6414382850ff6)) (q (w 0xe5c08f80170992 0x15d40e3847e8283 0xb3c20785870b86 0x1cc314419b830a) (w 0x18d42ff819b038f 0x20840be8251031e 0x210c0f9810102a6 0x47c00b80070362)))))) (q (q (q (q (q (w 0x8f60a08639072e 0x7c4191805b05ed 0x8f40dd80fd01fe 0xe5c08f81410c72) (w 0x6c440c405b8c32 0x18a20a0c3970202 0x25c04f850b0336 0x210c0dd86350bfe)) (q (w 0x50407f8191031e 0xe5c08f80170de6 0x1d5a04bc4e305da 0x55445081b1114e) (w 0xe5c08f82ed012e 0x115c2f4409789c6 0x5f40e081530202 0x138c02d80970eb6))) (q (q (w 0x16e30c811f072e 0x18643ad81c103ed 0xabc36b8816812f 0x18cc08f86291036) (w 0x18642b2821d00b6 0x13642c3857500e6 0x15434e8017012e 0x1d6c02d83ff0fea)) (q (w 0xfc3fa80090c32 0x16c1ff886702f2 0xc1411440978c32 0x8a204fc565023e) (w 0x1cbc315827b06ca 0x159410e8017013e 0x186408f805b07fe 0x1a2c40d409f8156)))) (q (q (q (w 0xa3c2438141857a 0x10c0238757013e 0x1cac4508003000e 0x47c43380970302) (w 0x186402d83ff0d3a 0x121c01f8140812f 0x1742ae87db008e 0x1b24436801b0d3a)) (q (w 0x16c1ff8565012e 0x1c8202ec619023e 0x47c0f888a10fb6 0x25c43685e90d92) (w 0x27e30c805b07fe 0x27c2ae804300b9 0x186402d809710da 0x17403386f280bb))) (q (q (w 0xffc03d871f0c32 0x1ee30c805d00b6 0x17fc0e3833b05d5 0x404128818f0c6a) (w 0x1ec3f286c90382 0x5f408b8055030a 0x106c10e805d0de6 0x5c1ff869d0aca)) (q (w 0x17602d8619023e 0x17203dc43d069d 0x186408f809790a6 0x212c09d81de813f) (w 0x1bcc0b0805d0346 0x186408f809f0302 0xb0c10e84f8822f 0xdc43b580a90816))))) (q (q (q (q (w 0x2ac00b86ef0c56 0x205c0df4141808e 0x1a2c40d83f109ca 0xc02181410c52) (w 0x16c0a28633002e 0x6cc36482ef0c72 0x58408b81950202 0x47c04f81810de6)) (q (w 0x27c395861900ba 0x16e02d8619023e 0x1740d980bd0d91 0x18640c781930202) (w 0x157c03d409f80b6 0x18ac1b884a509a2 0x79c0f88639013e 0x6cc364886d0156))) (q (q (w 0x5c0c781930202 0x16e02d805d0c32 0x16c08f80970301 0xdc4165405b8c32) (w 0x1ee0b5820e80bb 0x1a2204bc0cd0c19 0x138c31b409f80fa 0x5062728636822f)) (q (w 0x59a0a9c20d0a9d 0xfcc2d541618962 0x15441c7819882f3 0x5f625881ad0a9e) (w 0x66e1d483ab0da5 0x7ea0d8c2e10579 0x18407641ab8356 0x18cc0b086348367)))) (q (q (q (w 0x6ee1bc863882c3 0x18da0e0c1f90c69 0x12b431b41c7897e 0x7e624a83fe83bf) (w 0x18da11ec4a90c6d 0x5c1f242498946 0x9ee00b83e084a3 0x1332142c0170995)) (q (w 0xc2c31b42cb802e 0xc16187863685ef 0xc72185c3130c6d 0x1254190430f892a) (w 0xc6618c86368627 0x13ca18ec01708f5 0x5c1f14321802e 0xcee25e86368647))) (q (q (w 0xff20dbc1b70c6d 0x5c11f438f892a 0xe5e00b8568847f 0x18da1d4c6b30c6d) (w 0x5c20743ab8db2 0xc1e00b830687c3 0x150a1f1c0170bc9 0x5c2c343e5802e)) (q (w 0xefe00b83be87f3 0x12621fec6c70c6d 0x12543ac43ff802e 0x93e24a824e8817) (w 0x89a207c0170a75 0x10ec31b4227892a 0xce00b80328827 0x1802217c4950ead)))))))) (q (q (q (q (q (q (q (w 0x125438a4437802e 0x10f600b866a8877 0x168a225c0171019 0x5c221444f802e) (w 0x7ae00b81ea8887 0x1a1a22bc0170d09 0x5c2a8445b802e 0x11ee00b85cc88e3)) (q (w 0x1eca23fc01709a1 0x12543dd4485802e 0xf2624a83c8890f 0x1bf2246c0170a05) (w 0x12544474499892a 0x8d624a82348937 0xc7a251c5330c6d 0x1254433431f892a))) (q (q (w 0x129e2608636894b 0x6d21bec01706f9 0x125407041b5892a 0xf4624a83d081c3) (w 0xbb21c6c0170719 0x125443542ed892a 0x80600b82008953 0x6fa149c0170525)) (q (w 0x5c0cf41bf802e 0xd0e00b8342833f 0x39a177c2ef0c6d 0xb9c31b40e7892a) (w 0x12ae24a867285cf 0x662219c0170865 0x5c2184199802e 0x103600b840c8863)))) (q (q (q (w 0xd1a0f0c1e10c6d 0x5c2154347802e 0xb1e00b82c68857 0x37a1a8c3510c6d) (w 0x5c23e40df892a 0x12b6445863688fb 0x18da25cc4950f35 0x5c01344bd89ee)) (q (w 0x8de11b8636804f 0x5a225fc8510c6d 0x5c0be4169892a 0x1b6329806c802f) (w 0x18b20bec0730545 0x179a151c6310c2a 0x1ac155449587c2 0x124334406b8762))) (q (q (w 0xacc07782c304e2 0x61431986350346 0x7fa024c0ff01fa 0x3341d8820d0886) (w 0xb343f58628819b 0x147431783230586 0x1aa4066860d01e2 0xf942cc85e70b26)) (q (w 0x17fc0ffc3e10556 0x18cc3168049032e 0xebc21683368093 0x50405581ad03f2) (w 0x3cc31743378052 0xcdc31a81a3052e 0x3fc02480290c52 0x1260c2863301fa))))) (q (q (q (q (w 0x3f60c9818f0201 0x176431a8195066d 0x61431980290c52 0x3fc0ff862c81ff) (w 0x18cc02480fd0bfe 0x18d422f819e8093 0x14340a082370c5a 0x1a8c0ea81d3035a)) (q (w 0x40c377862907c6 0x5fc0c08145008e 0x19c31980ab0092 0x18b4035860c8093) (w 0x31c06c80d30c52 0x18cc02486dd115a 0x2440c844c8093 0x3fe166844e80cf))) (q (q (w 0x3c42ff817f8c5e 0x33430680ef0a3a 0xaac2c983e10bce 0x18ba0c7c3e50d52) (w 0x96416683a507d2 0x17fc10e82af055a 0x6cc02a836306be 0x18b406b838b062e)) (q (w 0xaac2bb8067031e 0x1242cd817d0c52 0x12c408b40498c66 0x19e31c862f07ce) (w 0x105401183030851 0x6140bd80790042 0x19c216837f0d1a 0x149c37185f1054e)))) (q (q (q (w 0xfac2d085990c6a 0x18a4317827b059a 0x17fc28e805502fa 0xd8c10e80ed00c2) (w 0x45c0d6835f06ca 0xe0c0dd860c8043 0xd7c08b802101e2 0x8e07a857e8043)) (q (w 0x8c30680f102fd 0x8417a8319035a 0x3b4030851d0bfe 0x18ba010c17d0c52) (w 0x18e42ce83cd0342 0x15fc1bc83650aae 0x27430681ad06be 0x18b401080d1022e))) (q (q (w 0xaa010c59b09ce 0x105c12a813f010e 0x8e41e28181003e 0x8400488190242) (w 0x834238401f8b36 0x31c06980218c1a 0x15fc3aa40238dba 0x122c314402b8c1a)) (q (w 0x6841918365059a 0x18bc273862d0a3a 0xac07780f10bfe 0x15142ce86a90006) (w 0x8c05581d50a96 0x7c1438103035a 0x18a200fc049022e 0xffc306402381fe)))))) (q (q (q (q (q (w 0x12606986dc8057 0x18641686dd0011 0x1e82033c0470da1 0x18c203cc3f907e6) (w 0xfe42e5844707e6 0xc3a043c14508ba 0xf3c23783a50432 0x10c003816308a6)) (q (w 0x114c043863281eb 0x120c1148868810f 0x604217835707b2 0x47c34e8565094a) (w 0x55c01f800703f2 0x39201fc45302c6 0x5dc1ad40a38146 0x1c9431c40ff8ffe))) (q (q (w 0xf8c382861b035a 0xe9401f82f501fe 0x1ec41e7846b01ea 0x10c04381f908aa) (w 0x564229816302ae 0x18b201fc16308a6 0x18a201fc03f0282 0x51422e8633033e)) (q (w 0x78201fc03f08a6 0xda021c2ef07f6 0x58c229846f05b6 0xa6401b4087807e) (w 0x58c01f808708da 0x6b4073403788a6 0x1e7c30d40878c36 0x10aa07ac6310c66)))) (q (q (q (w 0xd9411f40ff835a 0x4fe2cc82508243 0x6620abc165041d 0x54443d416385fa) (w 0x25e04b862c82cb 0x3a0bbc2c3089d 0x158430f400f85fa 0x5fe161823a82fb)) (q (w 0x4020c7c36d0c09 0x64444e85f30396 0x57c1554193832a 0x5860b0863882bf) (w 0x666387878d0f4d 0x1d4a06dc3b101b5 0x117c03c419f892a 0x6ce05f84b88343))) (q (q (w 0x86a0ddc0bf0469 0xa440fc8263060a 0x4c20c87370246 0x2424087b08397) (w 0x26405d83590612 0x139c44341d3810a 0xc4c03980c10fa6 0x11a20e9c09903a6)) (q (w 0x116438441ff8b86 0x6400d81830152 0xbdc18280c10fa6 0x21404c807303a6) (w 0x1f4c08b828280e7 0xc1417b82d901d6 0x264060801b010a 0x7fa054c08505ee))))) (q (q (q (q (w 0x30409282a907c2 0x22092c1f90132 0x2ec1ac82c104f2 0x2a404c84e70626) (w 0xaa423441d381d6 0xc4c00d80190396 0x2ec1f085c30132 0xb7416181d3024a)) (q (w 0xca423b832d05c2 0x2a40398619010a 0xd6407582be8033 0x6600c812305ca) (w 0x2641f783990635 0x502039c019017a 0x1cc3e28329061e 0x1ce00c80bd0132))) (q (q (w 0x18aa02ec05d0c71 0x139c18940a9817a 0x147433240bb822e 0x18cc078862d0db6) (w 0xacc31a41258c6a 0xb0c30c84770c66 0x61403341cb85c2 0xa402d81250cea)) (q (w 0x2ec0e5800902da 0x1cc16182e101d6 0x26400c80b9017a 0x19e361813e8033) (w 0x1ce12886cb0691 0x2ee05e80990029 0x9dc31683ad004d 0x1ca013c2f504b2)))) (q (q (q (w 0xaf416082c3043a 0x2ec034836d004e 0x9e05482f50156 0x18ba039c0ab02bd) (w 0x18ba013c019004e 0xb0c03340198032 0x9dc1e0862c80cf 0x6412c82f50b36)) (q (w 0xf5403381228153 0x2a431580c106da 0x9c04c82f50c36 0xd6417240198032) (w 0xb02013c0270036 0x6600c802701d6 0x9e08b83fb03bd 0x7ac28482050411))) (q (q (w 0x3fc0d680cb0192 0x7b2033c1050216 0x6445440998162 0x1e241bf80a98cf6) (w 0x2ee19f83808163 0x6fa060c11706a1 0x92a075c43f0286 0x20ba07fc3cb0656)) (q (w 0x344003800501de 0x126c1d241238166 0x10cc166818e824b 0xb3411d413f80ae) (w 0x63e0b6823082bf 0x142a00fc1cd003d 0x68a0e5c0a90956 0x7c414e41d385da))))))) (q (q (q (q (q (q (w 0x6440141df838a 0x3ee07d812883db 0xe92094c4710c35 0x9dc1de81ed83da) (w 0x7fc04282bc83ff 0x195c1e180f704ee 0x21613b81ed04ee 0xe9c15e81770c5d)) (q (w 0x200c1e38019074a 0x364034808504ee 0x36626782ac810b 0xc720f6c72b0c31) (w 0xf8422d85c30806 0x45c00984b883ff 0x6043b981e28027 0x209408e81e2840b))) (q (q (w 0x4c0018821040a 0x1ee2009c0b9023a 0x9940a740bf817e 0x7ec01881fc829f) (w 0x78e0a686328063 0x3ee0ac80fb0e55 0x12720acc45d00f1 0xdfc2f941fd8806)) (q (w 0xf4437d42098266 0xcd43f2420d885a 0xd3443a87d8841f 0xd8425583628433) (w 0x60c09d88a08453 0xd94054413b8302 0x614247807c8303 0x8c62a086188307)))) (q (q (q (w 0x8d630681530c71 0xbdc11bc33b004d 0x107423c862e8473 0x65e0cb86188497) (w 0x18a411580d907d5 0x36615585770c5e 0x9461b0835306c5 0x956081878108fd)) (q (w 0x2e005800d0879 0x66a006c1910c31 0x13d4121800f0a5e 0xaac11f84370abe) (w 0x6461a28618801f 0x180a0cdc4a510d1 0x4ec3f24243881e 0x18aa09dc11f041e))) (q (q (w 0x1541a041818302 0x83e20c82bf0206 0xd941b580a90c55 0x2a411980ba84c7) (w 0xb141da83228177 0x66e0cd861884cb 0x9de37980470e55 0xddc2a98373058d)) (q (w 0x12e430c427984ca 0x524231844684f7 0x7460e886188293 0x6c2141c87f0c31) (w 0xa4617087fd0536 0x40212dc1f104b5 0x123a0aec15d1126 0x12a41af4037806e))))) (q (q (q (q (w 0x4ce099820906fe 0x1e9a104c3a70749 0x7cc2434297870a 0x21419e80088533) (w 0x112c35d82ea8537 0x21cc338417382e6 0xa3614686230c4a 0x7aa104c2f50411)) (q (w 0x113a103c1a9040e 0xd0c0c0429d874e 0x606155859d047e 0x53418a807706f9) (w 0xa9e1b583ea80ef 0xfd42d281e90431 0x127410582f50c56 0x12c400b872502c6))) (q (q (w 0x10242a681ad0802 0x192200bc3e30e0a 0x12120b1c3650152 0x19020f4c45f076e) (w 0x7f4165416382c6 0x45c0d684b10fe6 0x8661ff864683fb 0x18620aac1550c31)) (q (w 0x65430c411d823a 0x6760b6819c832b 0x186208fc11f0c31 0x5b42ad417b82f6) (w 0x5460a88618855b 0x1862157c16d0e19 0x5b42fd4287850e 0xafe0b688b08567)))) (q (q (q (w 0x1862160c16d0875 0x19430c42c59042 0xb1e36f861880cb 0x1862165c7430c31) (w 0xe4c30c42d98f9e 0xb96289861885bb 0x1862176c8970c31 0x5b424c42ef8c12)) (q (w 0xc163f686188607 0x14e2187c8350c31 0x5b439f431382da 0xc6e42686188633) (w 0xdba074c0e90c31 0x5b403a431d82da 0xcae1ba861880eb 0x1862052c0a50c31))) (q (q (w 0x22430c404b8096 0xcb643d86188113 0x186208ac1150c31 0x85c30c433590da) (w 0xa60148618842f 0x186219bc3b30c31 0x5a430c427d84fa 0x1b60b6806c82d3)) (q (w 0x1862030c0610c31 0x3f430c41938326 0x5960b2861881fb 0x186200fc01f0c31) (w 0x1f7c30c40498092 0x48e0b68122867b 0x18620b6c1d30c31 0x3ec30c41d3840a)))))) (q (q (q (q (q (w 0x4e009861881f7 0x18620aec15d0c31 0x9dc30c42058532 0x4ee09d861884ef) (w 0x21820d9c1b30c31 0x82c3a9406980d2 0x87412a420b884e 0xa6601488b884ab)) (q (w 0x18b419fc2c303e9 0xdec0a0880e8687 0xd26273880e868b 0x15341f085db03f9) (w 0x14341f187050812 0x7f631c81cd0c62 0xd4e31682fd07a9 0xd5e30680ef0bfd))) (q (q (w 0x18d431683ff07a6 0x179c2cc84e70c5e 0x164c204852307c2 0x3140ea43598556) (w 0x316407810d0fe6 0x139c31680f10055 0x95c2c983590057 0x148c1f085e70c6a)) (q (w 0x107c164410d8812 0x436086811684af 0xb2611581f50c59 0x6440de804b01d1) (w 0x203c0fa83650586 0x7343a780290c5a 0xd6c27380c486b7 0x434318862f035a)))) (q (q (q (w 0x45c0fe84090a9a 0x9b4177848e818b 0x11c2086c46505b6 0x139c07886db012e) (w 0x31608b80c503fb 0xeb41ff802306ad 0xf842f3862f0c5a 0xaac2c984090a46)) (q (w 0x31608b80c509ce 0x179c29185930055 0xbbe1f084090556 0x18a2062c117018a) (w 0x18e43178635054e 0xd6e1cb8638854f 0x55414381690659 0x5c3aa4045808a))) (q (q (w 0x45c0628639087e 0x35e06b82c6802f 0x18ba0aac2c90c5d 0x5a600f862b06a6) (w 0xb0c1b2826b0379 0x18bc31681f50ac2 0x5c06281cd085a 0x5e0fe835909ce)) (q (w 0x8ea062c3830c55 0x5c08b41fd8456 0x31c06a8020802f 0xb1c44281ec8043) (w 0x9ae00b874f010a 0x197c25082590411 0x18a431981430822 0xf842cc862f0c6a))))) (q (q (q (q (w 0xf943a083e30e0a 0x10242a6802104d6 0x29a104c1ad002e 0x191417980e5009a) (w 0x1440238039112a 0x90407d8103016a 0x3bc055801b03aa 0x31c10186db058e)) (q (w 0x5141aa820103f6 0x15340e6874f066e 0x6b400b84090a46 0x6e10481550412) (w 0x10242a6802104d5 0x63412b4021835a 0xb3c2ec825d0cc2 0x52420884b7096a))) (q (q (w 0x18cc0a180870bfe 0x1d0431886350c52 0x73401080f307ca 0x16f2010c01b002e) (w 0x20cc257862b044e 0x12c431c4039893a 0x18cc0a180870072 0xf8c38286310c5a)) (q (w 0x8400d8017039a 0xe0c049401b835a 0x18b40bc86328073 0x6c31886350c52) (w 0x5c1f287410042 0x4bc08887188037 0x12dc21e84070602 0x22ec0a4814f0942)))) (q (q (q (w 0x18a43198143010e 0x1d042f081cd0c62 0xf8c38281ad07ca 0xc5423a883e8043) (w 0x18d4319814301ea 0x102429f81cd0c62 0xf943a083e30bc2 0x7f200dc01b002e)) (q (w 0x18bc0b4862b0052 0xf842cc801b003e 0xfba028c2ab0abe 0x106c09e875f0186) (w 0x18a42ff82cf0cc2 0xd6c3d8802901e6 0x18d400f86330c56 0x6b400d801703f2))) (q (q (w 0xb5c0e4401b80a2 0x3bc028c6350bfe 0x2b41f085c30c5e 0x18cc0d684090a46) (w 0x2b4078801b002e 0x5c00d84090a46 0xc9425d401b835a 0x18e2049c395047e)) (q (w 0x18a2053c62f0532 0x18e4053841d0b2e 0x18d431986310c5e 0x29e00b83e10b86) (w 0xa405ac263101d 0x396053862f0c72 0x394153801f0c55 0x9641a340a7814e))))))))) (q (q (q (q (q (q (q (q (w 0x117c330824b0892 0x170c3188639083a 0xf8c2f084090a7e 0x53431a83e50e82) (w 0x29c00b83e10c66 0x18e4256820a81cb 0x18d431980e50802 0xf942e185e70e82)) (q (w 0x6c053862f07c2 0x3bc29e40a7802e 0x552072c0290c5a 0x183407280f58282) (w 0xf842cc85e703d2 0x5c31986350036 0x175c04940e58c5e 0x61c07c852d0a42))) (q (q (w 0x7fc16981a70312 0x102433885c30a46 0x132400d863107c2 0x18d422f862f014e) (w 0x5c31980e5029a 0x175c256809281f7 0x148c1fb81a70a62 0x10040a684090ce2)) (q (w 0x29c264801b01f6 0x18bc00b86330c6a 0x334375409381ca 0x6c0a080a78c5a) (w 0xf842f386330126 0xaac2c984090a46 0x954126401b802e 0x18ac286809906e2)))) (q (q (q (w 0xa40534093803e 0x1d3c19e82c68133 0x3c4033860c819b 0x19e204854d0fe6) (w 0x1f6408180ab0199 0x39a072c0170fe6 0x6b407dc6390962 0x53c38c412f802e)) (q (w 0x18a40888109011e 0x52407287f30fb2 0x1452047c0170c66 0x73409480310122) (w 0xa240dc4031835a 0xc4276823f0646 0x14642d982450222 0x23c09680f90a56))) (q (q (w 0x50c25b81490942 0x18cc31780e70c62 0x15341f0859908e6 0x1d042f084090a46) (w 0x1c140d684c907ca 0x5c00d812f07c6 0x7ac275883e8063 0x1d0431980e70286)) (q (w 0xc4047c1ad07ca 0x843154031802e 0x73404384af0072 0x128407d82f50132) (w 0xc43198143035a 0x102429183e10bce 0xf8c38282ab0b26 0x5c0474021802e))))) (q (q (q (q (w 0x343a240218042 0x64401b80a48063 0xe60108140806f 0x8a043c0210689) (w 0x6f408085ff0096 0x64401b800d032e 0x203c22783650586 0x21c31c8141095a)) (q (w 0x6c01081cd0c5e 0x18cc01c80a68043 0xf842f384090a46 0x8400b82ab0b26) (w 0x1f5403b83568043 0x18bc01c862d03ea 0x8431986310a46 0xde00b84090a7e))) (q (q (w 0x1b6c025c09708f9 0x18cc01b80f10072 0x18e2010c021002e 0x10242a680210126) (w 0xde0e682ab0abe 0x19b41428247060d 0x16d413c862904c6 0x12c40e7840d0a32)) (q (w 0x100400d8473035a 0x179c2ed85990042 0x5340d3854d07c2 0x60201cc4090a46) (w 0xf5a03bc021095a 0xdac1df82130122 0x18b440783ad06e6 0x18a413283770282)))) (q (q (q (w 0xf842cc803900ee 0x19a01cc2ab0b26 0x25a033c1cd0a1a 0x3c436d847d0282) (w 0x18e401c862f00ce 0xde01b80170c66 0x19fc3c383ed0c51 0x10dc2ff82c3059a)) (q (w 0xd9419881970f2e 0x79c44e885b041a 0x7e43ff81030fe6 0x10242a6842d039a) (w 0x7e00f80208073 0x504033c36d101d 0xdc01c801f0c56 0x18bc00b801b0042))) (q (q (w 0x227403f80c4803f 0x40c3f981d503ce 0x7340fc81ad0ffe 0x216c3a8834e8073) (w 0xd9431581c700fe 0x64c36a85c50202 0xeac40a827f032a 0x73400f803905ce)) (q (w 0x15340108037085a 0x6c155855f0812 0x13bc227401f802e 0xbc082810b0356) (w 0x614317868902de 0x19fc34c82c3097a 0x52441f81bf08ba 0xc640a683f103f2)))))) (q (q (q (q (q (w 0x14fc2918741003e 0x734319840907ca 0xdc01080170036 0x1cb418882b0802f) (w 0xa435f83908037 0x5c30d401f8c5e 0xb1402681d28043 0x344004811d0506)) (q (w 0xa6163874f01de 0x474141827d05d9 0xa2017c003000a 0x123431740298092) (w 0x8410b813a806f 0x186a01cc0370e9e 0x5c01c81f90336 0x5f430e4039806e))) (q (q (w 0x187c31382630282 0x16c00b80370072 0x57407b4039806e 0xa418282cb03e2) (w 0xe43a78021042e 0x18cc0a18410809b 0x40c10e83c880ef 0x1d3c05e80cd04a2)) (q (w 0x1de03b863480ff 0x21439080d70011 0x19d412c8076810f 0x1d3c1f2874100fe) (w 0x136010805f009a 0x3da03bc1650229 0x1a2c00480290112 0x17c3a780c1017a)))) (q (q (q (w 0xcec1e5877c8053 0x640ee802701ee 0xb1c0ab80fd0256 0x1dc023803b04de) (w 0x19d416e8007007a 0x45c1fd81e10052 0x1d3c010805f010e 0x82003c039009a)) (q (w 0x1e003802980b6 0x148c2c985e70056 0x45c20482ab07c2 0x2dc18b83cc8073) (w 0x75c0ed80a08077 0x10e415482ff0672 0xe6c1f78889049e 0x8543ba83a3073a))) (q (q (w 0x7b4004803b0cea 0xe40e887b1010a 0x58201dc007040a 0x1d3c078803b0db6) (w 0xee01c8021000e 0x372026c8550e11 0x30405e80090946 0x18d40b3863280ff)) (q (w 0x640ee8027095e 0xf402382c70256 0x1b6c03f867505ba 0xec3a780f1010e) (w 0xe4003802103a2 0x25411e8334804f 0x1940b681a31096 0x7b444a827702a2))))) (q (q (q (q (w 0x47c01c874f0256 0x1e01380070042 0xa5c1bf808d0435 0xdfc140821a804f) (w 0xcc410d4039852e 0xb9416f84dd09c2 0x9c33a845908a2 0x43402f80e903e2)) (q (w 0x1a2c04487e8804f 0x34400f403b8e9e 0x85c16380450012 0x8410b802f0042) (w 0x9b43b080e2803f 0xb8400981b105b2 0x85c16384e7003e 0x4e3a78021000e))) (q (q (w 0x4c0e880870f61 0x9c3d840138042 0x4c02f8205010e 0x4e01080070e9e) (w 0xc3c080800d00ed 0xd44004400d800e 0xc2c11b401f809a 0xc40c88100804f)) (q (w 0x10c0db80270e5a 0x86a013c1170282 0x9bc2098019094e 0xec01e8675058e) (w 0xa44043801f001a 0x1c08b81d107f6 0x10c00640198e9e 0x9c08b81410012)))) (q (q (q (w 0x1c009801900be 0x1e010805b0042 0x1a2c0c7809b057d 0x1a94431400d817a) (w 0x19d417e800904b2 0x18b4006862b00d2 0x52009c00709ce 0x6600180050376)) (q (w 0x6a42a982fb093d 0x51c08380010966 0x5c416882d50296 0x17fc156808b021e) (w 0x18c327806d00fa 0x18b400c801300aa 0xa8431a86310c72 0x170c155859309ce))) (q (q (w 0x1c14204853f07c2 0x6003802107c6 0x6605981b7031d 0xab2000c001022d) (w 0x8741e382bb0586 0x53422b81c104b2 0x18cc31886390286 0xf842e180010c6a)) (q (w 0x18bc00383e30bc2 0x78c0b8401f891a 0x7c02a806300fa 0x1c204853f0002) (w 0x31c0d2842a803f 0x2f43458027831e 0x9e01380ec805f 0x87c230825f0891))))))) (q (q (q (q (q (q (w 0xb404283710c5a 0x2cc02e8009044a 0xbc31580270156 0x18e431886330c6a) (w 0xaac2af800103c6 0x8400383e50e82 0x154031809e805b 0x50440080368077)) (q (w 0xc00280b910fa 0x102429f803b005a 0x8400080070c66 0xac08b4001803e) (w 0xaac2c983910c5e 0x102429183e10bce 0x56425f401f8042 0xd0434481030306))) (q (q (w 0xa4402a80630c9e 0x14fc00f863303c6 0xe44317840905c2 0x400382a10c62) (w 0x2fc00a40018042 0x14001802100de 0x96409c40018002 0x53411986b1041e)) (q (w 0xb0c13a86128007 0x49c21b806301de 0x60415582630b3a 0x1631c80010c5e) (w 0x98c27385610c39 0x187c00b86270002 0x98c1a44015802e 0x70c051401f8002)))) (q (q (q (w 0x3dc2be81f700a6 0x1cb408d82b901fe 0x72c24d85dd013a 0x142c19488ad045a) (w 0x411980a9017a 0x7c317402b89ce 0x22440b18032803f 0x18ac00f86470c96)) (q (w 0x100415084e70056 0x400a8005087e 0x18c0c54005822e 0x1af4431853f00aa) (w 0xa3c00484090206 0x7e4252840b000e 0x1a2200ac0850002 0x15429f82470262))) (q (q (w 0x176c2f3840d050a 0x81c4318409086e 0x1af400483e10962 0x102c20080070c66) (w 0x542398263010a 0x18e40008021000a 0x1d041618002802b 0xf9421b862b0a7e)) (q (w 0x18cc316800f0812 0x98c20080070542 0x18e40008005002a 0x2002c1410c5e) (w 0x18bc31c8005016a 0xbf413986ea800b 0x2ec273862b0c5a 0xd32007c001000a))))) (q (q (q (q (w 0x3c08b40158cee 0x116c079807c801f 0xa3c081800703c6 0x1400081f9094a) (w 0x5200fc021001e 0x2405680b306e2 0x1c000840b010a 0xc31580f10f62)) (q (w 0xf9429f85230e82 0xb8400386330812 0x84007801f0002 0x12c3194001800a) (w 0x40a080f10db6 0x18e40028007001e 0xe0fc83188003 0x8e417b81d906bd))) (q (q (w 0x1e2c1bf833b09be 0x3e3c382bc800b 0xb8439c87a700e1 0x96416f85ac802b) (w 0x7e03c845708ba 0x4c31680630a79 0x167402f84e70c6a 0x84155862f0b26)) (q (w 0x1c00b828c8027 0x2141b6829e8057 0x18ac05580b30012 0x18bc01d802f004e) (w 0xaac2af805f0c66 0xac00384090a7e 0x142009c1170026 0x18d431981e905c6)))) (q (q (q (w 0xf842e185e7000e 0x4e00980278c5e 0x2427383430f05 0xae010862f00be) (w 0x2a414d8365101d 0x18ac2738066805b 0xac059805f005a 0x9c00980210c5e)) (q (w 0xc0c3bd835e8027 0x4c00380b1017a 0x9e000802100be 0x33c1b4836704d1) (w 0xe342b081f50782 0x9c31586f5075a 0x139c21f82a10c5a 0xada013c62f022e))) (q (q (w 0xc0c03180390102 0x2f400686bd0012 0x214000805f000e 0xb0c14e83a4801b) (w 0x3ac00f82b304b2 0x78c31886bd0012 0x1c042805f0c66 0x9c00087b1001a)) (q (w 0x672006c0130042 0x6c03182b50696 0x1af400480df10c6 0x342f687af0eba) (w 0x1c0fc87b1010a 0x4009802100be 0xb6c06e400d804e 0x2f40608009000a)))))) (q (q (q (q (q (w 0xcfc020400580be 0x9c002862d0012 0x17c00681410826 0x6400980010042) (w 0x34010805f000e 0x1834069804e8033 0xcbc29181010faa 0xea419985a10842)) (q (w 0x18b4396817f0676 0x24327800f0282 0x17c00382a10c66 0x504021807b085a) (w 0x18ac0108027001a 0x400980190162 0x18b43ea860c801f 0x28429180d10c66))) (q (q (w 0xc2c1d483330b42 0x4041a5872d02fe 0x2cc1fe81b703e6 0x64058862b001e) (w 0x1c00681410086 0x9c00080210026 0x3e177800d8c5e 0x18cc0f181a10c61)) (q (w 0x3e00780070c6a 0x3240d74013822e 0x67c23e81eb064e 0x3c430686db02ce) (w 0x1c00b86350c66 0x6600680010992 0x1ec2007c00f0026 0x400a801385de)))) (q (q (q (w 0x1fea00ac00d001e 0x1e1c3a6831309b2 0x16b402086930d6e 0x45c0a08413000a) (w 0xb8400a802100be 0x40068007001e 0x139c1ff862c800b 0x59c24b8252801f)) (q (w 0x3c31986db015a 0x179c2c985230e82 0xaac20483e50c1a 0x1c31a80f107c2) (w 0x45c00c400f801a 0x3cc0ce400f801e 0x1c0fc80030bda 0xb8422080110af2))) (q (q (w 0x3c0008005001a 0x4d412487fe8007 0x3cc157819d10b6 0xb842bc84410006) (w 0x1c0068005001e 0x139c0aa40018002 0x1af435540038002 0x160c2fb82f5018e)) (q (w 0x431481b3017a 0x16c15585930aee 0x44a002c0170c36 0xf2420385350016) (w 0x18ac45d821110be 0x18cc0a1828b000a 0x17843a083650006 0xf941f5844f0aee))))) (q (q (q (q (w 0x16c31882ab07c6 0x18d4314861b0456 0x182001c001002e 0xc7c05e83870d7a) (w 0x6cc05e842f023e 0xc31740058002 0xd7c1d086128007 0x1cf41b2868b01de)) (q (w 0x3641f5865f00aa 0x167401080bd0c52 0xe00080030556 0x4314836d07d5) (w 0x18bc31a80030c56 0xc00080f48007 0x41c380048007 0x2e00b861b000f))) (q (q (w 0x974076826700e5 0x10c411182a500aa 0x1af407985ff059e 0x53c20380e1083e) (w 0x18cc1e481430206 0x18ac00086291176 0xfe42e5866f0aea 0x2c001802109ce)) (q (w 0x3cc001400b8c62 0x3e05c827a801b 0x18d400580130005 0xa008c1410017) (w 0x2c08b827101e2 0xbaa005c0010022 0x1cf423d806d080a 0x7421740118bfe)))) (q (q (q (w 0x2f418e8229063e 0x4431840138002 0x3400086350c52 0x2c1fc86b50aea) (w 0x36010805b0017 0x1f42ff873d02e5 0x18a4005800301e6 0x1ad42e482ab0aee)) (q (w 0x18d4000800d07f2 0xa5421a80c28007 0x4184827f1076 0x181a005c3830006) (w 0x22fc11a400d8486 0x1242008c0ef0c5e 0x18a431c85ff059a 0x4631780110002))) (q (q (w 0x32c041401581e6 0x7bc211842504ce 0xd3414283210776 0xbe436d84b102a6) (w 0xdc41498221015e 0xa400386310c56 0x148c2ed80010c52 0x1834155855f0812)) (q (w 0x18e41f085e701e2 0xb043b3842e8033 0x67200dc0bd057e 0x1094249811902b6) (w 0x7bc1cf82bf0836 0xe2405582850586 0x22ec02e837107ba 0x18c403a801b0c56)))))))) (q (q (q (q (q (w 0x15d41f085db0006 0x4314805907f2 0x7631c84b10bfe 0x40c40d80bd03c9) (w 0x78c0568175034a 0x7420584e703f2 0xeec1dc832108ba 0x16411a86db0962)) (q (w 0x148c078860d0032 0xf8420485e70a7e 0x431486390bfe 0x560088021002a) (w 0x1832008c0f10021 0x179c008862d1056 0x86200cc01507c2 0x185c2f385230b26))) (q (q (w 0x441f084090556 0x17fa008c019002a 0x4314862f02be 0x5631583e10b32) (w 0x3c40108029000e 0x1364346400781de 0x1a5434782f106c2 0x4043fc817b0062)) (q (w 0x3442ee830d0936 0x14024858304b6 0x8140148001017a 0xc0788021001e) (w 0x119a00cc0ef0022 0xdb411d823f001a 0x18ac07780010c5e 0xa400383e10b32)))) (q (q (q (w 0x1df2003c01901e2 0xd2c0b582e91132 0x3b40e280350202 0x34c216822f0236) (w 0x2f400482bf085e 0x4091800301de 0x2407780148013 0x1c010801101e2)) (q (w 0x35400980148013 0x2e407782c101da 0x8409180090816 0x1e00080f1000e) (w 0x142c1809d0635 0x260078001017a 0x1af2006c0010c51 0x123a007c021001e))) (q (q (w 0xb0c1188197007e 0xc0008057027e 0x24006862b07be 0x18bc003802107be) (w 0x40413f80308013 0x141c1825b0502 0x4401082050006 0x106c1ae8124800b)) (q (w 0xf2420382c30206 0x22ec0a183dd04b2 0x400b869f088a 0x18ac1c7800308e6) (w 0x1541fc866f0aea 0x14264800f01da 0x84273800d0012 0x4dc149400f8022))))) (q (q (q (q (w 0x5c34f88bb0286 0xc26484730002 0xfe4337862b071e 0x1c84195810103e2) (w 0xc273800f0156 0x140088021040a 0x36a006c00d0012 0x3e306862d012e)) (q (w 0xaac2c9862b000e 0x160068009000a 0x164c004c00f0c55 0xa4002400d8556) (w 0x260098008800b 0x3e155859309ce 0x4e000831d0035 0x106c24488bf02ed))) (q (q (w 0x117400988bb080e 0x50c31984470546 0xc317863103c6 0x41fc85cb0cde) (w 0x840028007001e 0x2f400583cc801f 0xf6a005c0210022 0x101c1ee817108ba)) (q (w 0x18cc39e88bb00f2 0x18a431881e30286 0x15d4204853f0006 0x18ac00083f90cde) (w 0x3c07984e70016 0xaac2c98009000a 0x260108005000e 0x14fc34585170265)))) (q (q (q (w 0x40c35e81df017a 0x1ffc3d781990812 0x1400084e703f2 0x24008840b085a) (w 0x48401240058006 0x18bc31680970c26 0x1405e82ab0b26 0x6d2005c0070042)) (q (w 0x2f400583cd0706 0x840028003001a 0xe00880070012 0x183404b806b0c65) (w 0x45c00086290c5a 0x14440778096800b 0xaac01185930bfe 0x5043168261095a))) (q (w 0x18a400181170c66 0x12000c62f0002 0x50400080f10006 0x6) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h29 h31 h32 h55 h59 h61 h62 h76 h79 h80 h95 h96 h97 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2399753 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2594,Z3906⟩,⟨(R u80 Z388 80),(R Z1901 u97 97),Z2897,(R u80 Z388 80)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2080,(R u63 (R u62 Z3267 62) 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2254,Z3718,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u12 Z146 12),Z1763,Z2654,Z4044⟩,⟨Z455,Z1958,(R (R Z2938 u59 59) u61 61),Z455⟩,⟨Z962,(R Z2116 u97 97),Z3337,Z962⟩,⟨(R Z1233 u96 96),(R u125 Z2321 125),Z3764,(R Z1233 u96 96)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1796 u97 97),Z2707,Z4115⟩,⟨(R Z562 u76 76),(R (R Z2010 u111 111) u119 119),Z3001,(R Z562 u76 76)⟩,⟨(R u82 Z1011 82),Z2177,Z3561,(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),Z2359,Z3823,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1866,Z2756,(R u79 Z334 79)⟩,⟨(R u80 Z699 80),Z2045,(R (R Z3122 u123 123) u128 128),(R u80 Z699 80)⟩,⟨(R u82 Z1103 82),(R (R Z2221 u111 111) u123 123),Z3639,(R u82 Z1103 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2458 u16 16),Z3861,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u29 Z1508 29),(R (R Z2616 u55 55) u59 59),Z3913⟩,⟨(R u80 Z399 80),(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),(R u80 Z399 80)⟩,⟨Z926,Z2091,Z3317,Z926⟩,⟨Z1189,Z2266,Z3724,Z1189⟩⟩,⟨⟨(R Z190 u66 66),Z1777,(R Z2670 u50 50),(R (R Z4067 u32 32) u96 96)⟩,⟨(R (R Z511 u66 66) u76 76),(R Z1981 u55 55),(R u125 Z2956 125),(R (R Z511 u66 66) u76 76)⟩,⟨(R Z967 u81 81),(R u98 Z2145 98),Z3458,(R Z967 u81 81)⟩,⟨(R u29 Z1242 29),Z2330,Z3786,(R u29 Z1242 29)⟩⟩,⟨⟨Z244,(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61),Z4135⟩,⟨(R u29 Z624 29),Z2018,Z3071,(R u29 Z624 29)⟩,⟨(R u29 Z1032 29),Z2192,Z3577,(R u29 Z1032 29)⟩,⟨(R u82 Z1328 82),Z2370,Z3829,(R u82 Z1328 82)⟩⟩,⟨⟨(R u79 Z341 79),(R Z1875 u33 33),Z2795,(R u79 Z341 79)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2053,(R (R u125 (R Z3175 u93 93) 125) u126 126),(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1115 82),Z2228,Z3661,(R u82 Z1115 82)⟩,⟨Z1398,(R u80 Z2474 80),Z3874,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u34 Z1719 34),Z2636,Z3950⟩,⟨(R u1 Z424 1),(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),(R u1 Z424 1)⟩,⟨Z937,Z2097,Z3323,Z937⟩,⟨Z1212,(R Z2297 u61 61),Z3738,Z1212⟩⟩,⟨⟨(R u1 Z211 1),Z1781,Z2681,(R (R Z4073 u32 32) u96 96)⟩,⟨(R u12 Z522 12),Z1985,(R u62 Z2966 62),(R u12 Z522 12)⟩,⟨(R u18 Z983 18),(R u98 Z2157 98),Z3495,(R u18 Z983 18)⟩,⟨Z1264,(R u62 Z2339 62),Z3792,Z1264⟩⟩,⟨⟨(R Z294 u66 66),(R u98 Z1837 98),(R u125 Z2734 125),Z4158⟩,⟨(R u79 Z645 79),Z2027,(R Z3096 u59 59),(R u79 Z645 79)⟩,⟨Z1052,(R Z2196 u59 59),Z3591,Z1052⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2380 u126 126),Z3837,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z345,Z1886,(R (R Z2805 u114 114) u126 126),Z345⟩,⟨(R u80 (R u79 Z807 79) 80),Z2059,(R u62 (R Z3198 u61 61) 62),(R u80 (R u79 Z807 79) 80)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u12 Z2233 12),Z3682,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1424,Z2488,Z3881,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u65 Z447 65),(R u98 Z1943 98),Z2922,(R u65 Z447 65)⟩,⟨Z951,Z2106,Z3328,Z951⟩,⟨Z1224,(R u125 Z2308 125),Z3758,Z1224⟩⟩,⟨⟨(R u65 Z226 65),Z1792,(R Z2696 u114 114),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u79 Z555 79),(R (R Z2005 u111 111) u119 119),(R u62 Z2978 62),(R u79 Z555 79)⟩,⟨(R u82 Z1000 82),(R u98 Z2163 98),Z3538,(R u82 Z1000 82)⟩,⟨(R (R Z1282 u81 81) u93 93),(R u62 Z2348 62),Z3803,(R (R Z1282 u81 81) u93 93)⟩⟩,⟨⟨Z310,Z1852,(R u125 Z2746 125),Z310⟩,⟨(R u79 Z659 79),Z2039,Z3117,(R u79 Z659 79)⟩,⟨(R (R Z1074 u81 81) u93 93),Z2211,Z3596,(R (R Z1074 u81 81) u93 93)⟩,⟨Z1370,(R u63 Z2394 63),Z3849,Z1370⟩⟩,⟨⟨(R Z378 u16 16),Z1894,(R Z2880 u55 55),(R Z378 u16 16)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2067,(R u63 Z3235 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1158,(R u12 Z2241 12),Z3688,Z1158⟩,⟨(R u29 Z1464 29),Z2525,Z3885,(R u29 Z1464 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1500,Z2598,Z3908⟩,⟨(R u80 Z393 80),(R Z1903 u97 97),Z2898,(R u80 Z393 80)⟩,⟨Z917,Z2083,(R u63 Z3269 63),Z917⟩,⟨(R (R Z1181 u95 95) u119 119),Z2255,Z3719,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u12 Z159 12),Z1765,Z2655,Z4045⟩,⟨Z491,Z1969,(R u125 Z2943 125),Z491⟩,⟨Z963,Z2117,Z3339,Z963⟩,⟨(R Z1234 u96 96),(R u125 Z2322 125),Z3771,(R Z1234 u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1800 34),Z2710,Z4122⟩,⟨(R u12 Z569 12),Z2011,Z3007,(R u12 Z569 12)⟩,⟨Z1021,Z2181,Z3572,Z1021⟩,⟨(R u82 Z1319 82),Z2362,Z3826,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z335 79),Z1867,(R u62 Z2762 62),(R u79 Z335 79)⟩,⟨(R u80 Z701 80),Z2046,(R u127 (R u125 Z3161 125) 127),(R u80 Z701 80)⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3641,(R u82 Z1109 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2459 u16 16),Z3866,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u62 (R u29 Z1509 29) 62),(R (R Z2619 u55 55) u59 59),Z3914⟩,⟨Z406,(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128),Z406⟩,⟨Z934,Z2093,Z3318,Z934⟩,⟨Z1192,Z2276,Z3733,Z1192⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1778,(R Z2673 u50 50),(R (R Z4068 u32 32) u96 96)⟩,⟨Z512,(R Z1982 u55 55),(R u125 Z2957 125),Z512⟩,⟨(R Z969 u81 81),(R u98 Z2148 98),Z3488,(R Z969 u81 81)⟩,⟨(R u29 Z1247 29),Z2331,Z3787,(R u29 Z1247 29)⟩⟩,⟨⟨Z247,(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z4139⟩,⟨(R u29 Z626 29),Z2019,(R Z3092 u59 59),(R u29 Z626 29)⟩,⟨(R u29 Z1037 29),(R Z2193 u59 59),Z3578,(R u29 Z1037 29)⟩,⟨(R u82 Z1329 82),(R Z2376 u126 126),Z3830,(R u82 Z1329 82)⟩⟩,⟨⟨Z342,Z1880,(R (R Z2801 u114 114) u126 126),Z342⟩,⟨(R u80 (R u79 Z755 79) 80),Z2054,(R u62 Z3195 62),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1120 82),Z2229,Z3665,(R u82 Z1120 82)⟩,⟨Z1403,(R u80 Z2476 80),Z3875,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2641 u119 119) u123 123),Z3951⟩,⟨(R u65 Z440 65),(R u98 Z1936 98),(R Z2911 u128 128),(R u65 Z440 65)⟩,⟨(R Z938 u17 17),Z2100,Z3324,(R Z938 u17 17)⟩,⟨Z1214,(R Z2299 u61 61),Z3739,Z1214⟩⟩,⟨⟨(R u1 Z212 1),Z1789,Z2682,(R (R Z4074 u32 32) u96 96)⟩,⟨(R u79 Z550 79),Z1988,Z2969,(R u79 Z550 79)⟩,⟨(R u18 Z985 18),(R u98 Z2158 98),Z3496,(R u18 Z985 18)⟩,⟨Z1265,(R u62 Z2341 62),Z3794,Z1265⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1838 98),(R u125 Z2735 125),(R Z296 u66 66)⟩,⟨(R u79 Z646 79),Z2028,Z3111,(R u79 Z646 79)⟩,⟨Z1053,Z2198,Z3593,Z1053⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 Z2385 63),Z3839,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z346 79),Z1887,Z2859,(R u79 Z346 79)⟩,⟨(R u80 (R u79 Z812 79) 80),Z2063,(R u62 (R Z3199 u61 61) 62),(R u80 (R u79 Z812 79) 80)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2235,Z3683,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1429,Z2499,Z3882,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2647,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u65 Z449 65),(R u98 Z1944 98),(R (R Z2933 u59 59) u61 61),(R u65 Z449 65)⟩,⟨Z952,(R Z2112 u97 97),Z3331,Z952⟩,⟨Z1227,(R u125 Z2310 125),Z3760,Z1227⟩⟩,⟨⟨(R u65 Z227 65),(R Z1793 u97 97),(R Z2697 u114 114),Z4104⟩,⟨(R u79 Z556 79),(R Z2006 u111 111),(R Z2989 u50 50),(R u79 Z556 79)⟩,⟨(R u82 Z1007 82),Z2166,Z3539,(R u82 Z1007 82)⟩,⟨(R (R Z1286 u81 81) u93 93),(R u62 Z2349 62),Z3805,(R (R Z1286 u81 81) u93 93)⟩⟩,⟨⟨Z329,Z1854,(R Z2749 u119 119),Z329⟩,⟨(R Z669 u93 93),Z2040,(R (R Z3118 u123 123) u128 128),(R Z669 u93 93)⟩,⟨Z1076,(R (R Z2217 u111 111) u123 123),Z3613,Z1076⟩,⟨Z1375,(R u63 Z2396 63),Z3858,Z1375⟩⟩,⟨⟨(R u80 Z384 80),Z1898,(R Z2881 u55 55),(R u80 Z384 80)⟩,⟨(R u82 Z906 82),Z2070,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z906 82)⟩,⟨Z1161,(R u12 Z2242 12),Z3697,Z1161⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3886,(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u29 Z1506 29),Z2604,Z3909⟩,⟨(R u80 Z394 80),(R Z1904 u97 97),Z2901,(R u80 Z394 80)⟩,⟨Z922,(R Z2086 u33 33),(R u63 Z3270 63),Z922⟩,⟨Z1182,Z2257,Z3721,Z1182⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1766,Z2656,Z4046⟩,⟨(R (R Z506 u66 66) u76 76),(R Z1979 u55 55),(R u125 Z2944 125),(R (R Z506 u66 66) u76 76)⟩,⟨(R Z964 u81 81),(R u34 Z2131 34),Z3341,(R Z964 u81 81)⟩,⟨Z1235,(R Z2324 u111 111),Z3774,Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z4124⟩,⟨(R u12 Z575 12),Z2013,(R (R Z3016 u114 114) u126 126),(R u12 Z575 12)⟩,⟨Z1023,Z2183,Z3574,Z1023⟩,⟨(R u82 Z1323 82),Z2364,Z3827,(R u82 Z1323 82)⟩⟩,⟨⟨Z336,Z1868,Z2782,Z336⟩,⟨Z722,Z2047,(R u127 (R u125 Z3162 125) 127),Z722⟩,⟨(R u82 Z1113 82),Z2223,Z3642,(R u82 Z1113 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2460 u16 16),Z3868,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u62 (R u29 Z1510 29) 62),(R (R Z2620 u55 55) u59 59),(R (R Z3946 u32 32) u96 96)⟩,⟨(R u1 Z417 1),(R u34 Z1917 34),(R Z2908 u119 119),(R u1 Z417 1)⟩,⟨Z935,Z2094,Z3321,Z935⟩,⟨Z1201,Z2277,Z3735,Z1201⟩⟩,⟨⟨Z194,Z1779,Z2678,(R (R Z4069 u32 32) u96 96)⟩,⟨(R u12 Z516 12),(R Z1983 u55 55),(R Z2962 u123 123),(R u12 Z516 12)⟩,⟨(R u18 Z972 18),(R u98 Z2151 98),Z3489,(R u18 Z972 18)⟩,⟨(R u29 Z1248 29),(R u62 Z2332 62),Z3789,(R u29 Z1248 29)⟩⟩,⟨⟨Z277,(R u98 Z1828 98),(R u125 Z2731 125),Z4153⟩,⟨(R u29 Z628 29),Z2020,(R Z3093 u59 59),(R u29 Z628 29)⟩,⟨(R u29 Z1038 29),(R Z2194 u59 59),Z3579,(R u29 Z1038 29)⟩,⟨Z1341,(R Z2378 u126 126),Z3833,Z1341⟩⟩,⟨⟨(R u79 Z343 79),Z1881,(R Z2802 u114 114),(R u79 Z343 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2056,(R u62 Z3196 62),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1129,(R u12 Z2230 12),Z3670,Z1129⟩,⟨(R u12 Z1404 12),(R u80 Z2479 80),Z3876,(R u12 Z1404 12)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),Z3952⟩,⟨(R u65 Z443 65),(R u98 Z1937 98),Z2912,(R u65 Z443 65)⟩,⟨Z948,Z2102,Z3325,Z948⟩,⟨Z1215,(R Z2300 u61 61),Z3741,Z1215⟩⟩,⟨⟨(R u65 Z221 65),Z1790,Z2690,(R (R Z4075 u32 32) u96 96)⟩,⟨(R u79 Z551 79),Z1991,(R u62 Z2971 62),(R u79 Z551 79)⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),Z3506,(R u82 Z997 82)⟩,⟨Z1271,(R u62 Z2343 62),Z3800,Z1271⟩⟩,⟨⟨Z300,(R u98 Z1839 98),Z2736,Z300⟩,⟨(R u79 Z648 79),Z2030,Z3112,(R u79 Z648 79)⟩,⟨Z1065,Z2200,Z3594,Z1065⟩,⟨(R (R Z1367 u31 31) u59 59),(R u63 Z2388 63),Z3841,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z349,Z1892,Z2872,Z349⟩,⟨(R u80 Z818 80),Z2064,(R u62 (R Z3200 u61 61) 62),(R u80 Z818 80)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u12 Z2236 12),Z3684,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3883,(R (R Z1441 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1746,Z2652,Z4040⟩,⟨(R u65 Z450 65),(R u98 Z1948 98),(R (R Z2934 u59 59) u61 61),(R u65 Z450 65)⟩,⟨Z960,(R Z2114 u97 97),Z3333,Z960⟩,⟨(R Z1229 u96 96),(R u125 Z2319 125),Z3762,(R Z1229 u96 96)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1794 u97 97),(R Z2699 u114 114),Z4110⟩,⟨(R u79 Z557 79),(R (R Z2008 u111 111) u119 119),Z2994,(R u79 Z557 79)⟩,⟨(R u82 Z1008 82),Z2170,Z3540,(R u82 Z1008 82)⟩,⟨Z1288,Z2356,Z3806,Z1288⟩⟩,⟨⟨Z330,Z1855,Z2753,Z330⟩,⟨(R Z694 u16 16),Z2042,(R (R Z3119 u123 123) u128 128),(R Z694 u16 16)⟩,⟨(R u18 Z1083 18),(R Z2218 u111 111),Z3620,(R u18 Z1083 18)⟩,⟨Z1381,(R u63 Z2399 63),Z3859,Z1381⟩⟩,⟨⟨Z386,(R Z1899 u97 97),(R Z2883 u55 55),Z386⟩,⟨(R u82 Z907 82),Z2076,(R u63 (R u62 Z3265 62) 63),(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2250,Z3703,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3896,(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u62 (R u29 Z1507 29) 62),(R (R Z2615 u55 55) u59 59),Z3912⟩,⟨(R u80 Z396 80),Z1905,Z2904,(R u80 Z396 80)⟩,⟨Z924,(R Z2088 u33 33),(R u63 Z3272 63),Z924⟩,⟨Z1186,Z2261,Z3722,Z1186⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R Z1769 u33 33),Z2665,Z4048⟩,⟨(R (R Z509 u66 66) u76 76),Z1980,Z2946,(R (R Z509 u66 66) u76 76)⟩,⟨(R Z966 u81 81),(R u34 Z2134 34),Z3399,(R Z966 u81 81)⟩,⟨(R u29 Z1236 29),Z2329,Z3784,(R u29 Z1236 29)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z4131⟩,⟨Z618,Z2016,(R (R Z3017 u114 114) u126 126),Z618⟩,⟨(R u29 Z1025 29),(R Z2191 u59 59),Z3575,(R u29 Z1025 29)⟩,⟨(R u82 Z1325 82),Z2368,Z3828,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z340 79),(R Z1874 u33 33),Z2783,(R u79 Z340 79)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2051,(R u127 (R u125 Z3164 125) 127),(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1114 82),Z2224,Z3651,(R u82 Z1114 82)⟩,⟨Z1394,(R Z2461 u16 16),Z3873,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1548 u93 93) u96 96) u126 126),Z2630,Z3949⟩,⟨(R u1 Z421 1),(R u34 Z1922 34),(R (R Z2909 u119 119) u128 128),(R u1 Z421 1)⟩,⟨Z936,Z2096,Z3322,Z936⟩,⟨Z1211,Z2283,Z3737,Z1211⟩⟩,⟨⟨(R u1 Z207 1),Z1780,Z2679,(R (R Z4070 u32 32) u96 96)⟩,⟨(R u12 Z521 12),(R Z1984 u55 55),Z2965,(R u12 Z521 12)⟩,⟨(R u18 Z974 18),(R u98 Z2154 98),Z3493,(R u18 Z974 18)⟩,⟨(R Z1259 u17 17),Z2333,Z3791,(R Z1259 u17 17)⟩⟩,⟨⟨Z281,(R u98 Z1836 98),Z2733,Z4156⟩,⟨(R u29 Z638 29),Z2021,(R Z3094 u59 59),(R u29 Z638 29)⟩,⟨(R u29 Z1043 29),(R Z2195 u59 59),Z3589,(R u29 Z1043 29)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2379 u126 126),Z3835,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z344 79),Z1882,(R (R Z2804 u114 114) u126 126),(R u79 Z344 79)⟩,⟨(R u80 (R u79 Z805 79) 80),Z2057,(R u62 Z3197 62),(R u80 (R u79 Z805 79) 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u12 Z2232 12),Z3680,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u12 Z1410 12),(R (R Z2482 u111 111) u128 128),Z3880,(R u12 Z1410 12)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3959⟩,⟨(R u65 Z446 65),(R u98 Z1942 98),Z2921,(R u65 Z446 65)⟩,⟨Z950,Z2103,Z3327,Z950⟩,⟨Z1218,(R Z2302 u61 61),Z3756,Z1218⟩⟩,⟨⟨(R u65 Z225 65),Z1791,Z2691,(R (R Z4076 u32 32) u96 96)⟩,⟨Z554,Z1997,(R u62 Z2972 62),Z554⟩,⟨(R u82 Z998 82),(R u98 Z2161 98),Z3536,(R u82 Z998 82)⟩,⟨Z1277,(R u62 Z2345 62),Z3801,Z1277⟩⟩,⟨⟨Z307,Z1850,(R u125 Z2744 125),Z307⟩,⟨(R u79 Z657 79),Z2031,Z3113,(R u79 Z657 79)⟩,⟨(R (R Z1071 u81 81) u93 93),Z2205,Z3595,(R (R Z1071 u81 81) u93 93)⟩,⟨Z1369,(R u63 Z2390 63),Z3847,Z1369⟩⟩,⟨⟨Z363,Z1893,Z2878,Z363⟩,⟨(R (R u80 (R Z829 u76 76) 80) u96 96),Z2065,(R u62 (R Z3201 u61 61) 62),(R (R u80 (R Z829 u76 76) 80) u96 96)⟩,⟨Z1156,Z2240,Z3686,Z1156⟩,⟨(R (R Z1446 u76 76) u96 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3884,(R (R Z1446 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨Z139,Z1754,Z2653,Z4041⟩,⟨(R u65 Z452 65),Z1955,(R (R Z2935 u59 59) u61 61),(R u65 Z452 65)⟩,⟨Z961,(R Z2115 u97 97),Z3335,Z961⟩,⟨(R Z1232 u96 96),Z2320,Z3763,(R Z1232 u96 96)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1795 u97 97),Z2700,Z4114⟩,⟨Z558,(R (R Z2009 u111 111) u119 119),Z2995,Z558⟩,⟨(R u82 Z1009 82),Z2171,Z3543,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),Z2357,Z3809,(R u18 Z1297 18)⟩⟩,⟨⟨Z333,Z1860,(R u62 Z2755 62),Z333⟩,⟨(R Z695 u16 16),Z2043,(R (R Z3120 u123 123) u128 128),(R Z695 u16 16)⟩,⟨(R u18 Z1094 18),(R (R Z2219 u111 111) u123 123),Z3632,(R u18 Z1094 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2435,Z3860,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u80 Z387 80),(R Z1900 u97 97),(R Z2884 u55 55),(R u80 Z387 80)⟩,⟨(R u82 Z910 82),Z2077,(R u63 (R u62 Z3266 62) 63),(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2252,Z3716,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3903 u32 32) u96 96),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
