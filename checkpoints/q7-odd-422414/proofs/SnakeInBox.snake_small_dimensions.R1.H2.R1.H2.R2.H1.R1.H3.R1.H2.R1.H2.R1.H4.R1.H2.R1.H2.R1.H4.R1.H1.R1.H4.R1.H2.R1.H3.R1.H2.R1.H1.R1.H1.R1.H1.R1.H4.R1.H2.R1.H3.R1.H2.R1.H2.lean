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
private def s2399982 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 548899) (lf 548871) (lf 548871)) (lf 1433647) (lf 63227757764691) (lf 134706483716307)) (node (node (lf 9731956875) (lf 13825294414) (lf 9731956875) (lf 9731956875)) (lf 12416622741) (lf 118211594469526) (lf 3375389)) (node (lf 48929945346069) (lf 125358554317000) (lf 123709890977997) (lf 3277139)) (node (lf 30239321546759) (lf 5436448781) (lf 62129453998121) (lf 3441021))) (node (node (node (lf 4765048839) (lf 16107044899) (lf 4765048839) (lf 4765048839)) (lf 3288719405) (lf 133605092909203) (lf 136905641074869)) (node (node (lf 44531361898509) (lf 126458467762266) (lf 44531361898509) (lf 44531361898509)) (lf 101167352135830) (lf 66526963769369) (lf 3359023)) (node (lf 10537361547) (lf 118210990497927) (lf 12913153249393756520526) (lf 3408225)) (node (lf 8486285992611741450374) (lf 12322848423588720590862) (lf 59930565173291) (lf 100065222246416))) (node (node (node (lf 1138699) (lf 131953073193006) (lf 1138699) (lf 1138699)) (lf 132503030849709) (lf 14832804051) (lf 136905573990584)) (node (node (lf 3422773267) (lf 16108003440) (lf 3422773267) (lf 3422773267)) (lf 136901614297269) (lf 51133398278219) (lf 3522871)) (node (lf 1269903) (lf 7047159881) (lf 126459139874978) (lf 3391851)) (node (lf 12416524425) (lf 44535523123217) (lf 110016382146554406048989228) (lf 11677319192))) (node (node (node (lf 1155085) (lf 14362001475) (lf 1155085) (lf 1155085)) (lf 100617462112403) (lf 52232641470535) (lf 3326211)) (node (lf 116560313360530) (lf 2621488) (lf 1810525) (lf 3195205)) (node (lf 434217) (lf 58829174300683) (lf 1612345298024710182) (lf 3424627)) (node (lf 3020251149) (lf 114912858284177) (lf 132506789224625) (lf 100066027552796)))) (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 1360113478899417126) (lf 63227757748243) (lf 1099011914909499570)) (node (node (lf 11745239183) (lf 119861129461846) (lf 11745239183) (lf 11745239183)) (lf 31339772796951) (lf 48934106603545) (lf 3178789)) (node (lf 10330573028832560988168) (lf 43435608825863) (lf 123709890863261) (lf 3359063)) (node (lf 56628003266567) (lf 14832738507) (lf 136905372803303) (lf 3359103))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (lf 3288719377) (lf 1089990970954113170) (lf 2039929)) (node (node (lf 10035389090457605750796) (lf 136354072559706) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3825655861) (lf 123709622509769) (lf 3506479)) (node (lf 14698111123) (lf 127008023044231) (lf 1585320401457348688) (lf 3162467)) (node (lf 7046766631) (lf 114912858267791) (lf 1630362445917470762) (lf 119856431841296))) (node (node (node (lf 5033517067) (lf 113261912113206) (lf 5033517067) (lf 5033517067)) (lf 797232803100295312) (lf 16443449557) (lf 1982682)) (node (node (lf 12013723795) (lf 16644874360) (lf 12013723795) (lf 12013723795)) (lf 136351858475176) (lf 12765561280206010400794) (lf 3473723)) (node (lf 1843357) (lf 14564270279) (lf 860261) (lf 3539307)) (node (lf 58827026571307) (lf 62128917192781) (lf 1080994217999302828) (lf 14362001432))) (node (node (node (lf 918820095555379338) (lf 1876035) (lf 918820095555379338) (lf 918820095555379338)) (lf 1089970077883973778) (lf 12617996333166656897046) (lf 3482023)) (node (lf 30238247673863) (lf 680003) (lf 53332555816989) (lf 3162439)) (node (lf 1417379) (lf 113813212455051) (lf 127558852821190) (lf 3375481)) (node (lf 7315234829) (lf 132506252353741) (lf 132506722107568) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 97318524510375) (lf 102158438020455122562727954) (lf 66528306159669)) (node (node (lf 13892706443) (lf 126458199326806) (lf 13892706443) (lf 13892706443)) (lf 1396146674501730326) (lf 66526426882121) (lf 3326245)) (node (lf 50029725442067) (lf 56630151012359) (lf 995415378645057692) (lf 3539287)) (node (lf 100617059377319) (lf 15906513101) (lf 136904835915945) (lf 3473791))) (node (node (node (lf 13356032135) (lf 113261375242286) (lf 13356032135) (lf 13356032135)) (lf 7583703085) (lf 7852433491) (lf 1693419988130267224)) (node (node (lf 14026940559) (lf 15033253984) (lf 14026940559) (lf 14026940559)) (lf 8120639543) (lf 136904298930377) (lf 3309875)) (node (lf 51129237069845) (lf 1035945575462789254) (lf 15101305049) (lf 3408231)) (node (lf 7046766601) (lf 114363102478478) (lf 7584194667) (lf 126453501706256))) (node (node (node (lf 13624254603) (lf 12214640694) (lf 13624254603) (lf 13624254603)) (lf 1080961228892078224) (lf 16443416725) (lf 25502318684)) (node (node (lf 14161436819) (lf 136354877866086) (lf 14161436819) (lf 14161436819)) (lf 21072592922) (lf 121510733439131) (lf 3375425)) (node (lf 319523) (lf 15638077641) (lf 1908965) (lf 3375473)) (node (lf 7181000715) (lf 62127843385361) (lf 62129722499121) (lf 1875992))) (node (node (node (lf 25839664226315) (lf 16241279043) (lf 25839664226315) (lf 25839664226315)) (lf 7852171315) (lf 119311441748167) (lf 3211535)) (node (lf 12282159251) (lf 630857) (lf 6510321749) (lf 3260747)) (node (lf 1876137) (lf 113263389532298) (lf 1908841) (lf 3473785)) (node (lf 11611234445) (lf 123709085524113) (lf 64329148555315) (lf 10469851164)))) (node (node (node (node (lf 2617368583) (lf 15435874339) (lf 2617368583) (lf 2617368583)) (lf 96768768688270) (lf 133605361361107) (lf 112434528969722038816768052)) (node (node (lf 113811198697607) (lf 136353804124246) (lf 113811198697607) (lf 113811198697607)) (lf 101717107859607) (lf 53332287332377) (lf 3326247)) (node (lf 6107127827) (lf 118211393167559) (lf 6510338127) (lf 3539291)) (node (lf 127005875364007) (lf 52232238784587) (lf 8855486620552901755048) (lf 85771570872336))) (node (node (node (lf 40133852274697) (lf 11677769774) (lf 40133852274697) (lf 40133852274697)) (lf 62125695639569) (lf 7852499029) (lf 136905641107641)) (node (node (lf 1204243) (lf 15436914790) (lf 1204243) (lf 1204243)) (lf 3825541145) (lf 1117015867454570696) (lf 3408183)) (node (lf 1279072873654419468) (lf 5973286983) (lf 1859683) (lf 3211625)) (node (lf 11342766217) (lf 53331750412365) (lf 7315742765) (lf 136349106503696))) (node (node (node (lf 11476885643) (lf 131953610063926) (lf 11476885643) (lf 11476885643)) (lf 3691405331) (lf 48934106587207) (lf 3187075)) (node (node (lf 29139004497941) (lf 133057014022256) (lf 29139004497941) (lf 29139004497941)) (lf 12684984476) (lf 120410684874907) (lf 3506497)) (node (lf 1368227) (lf 50033081294923) (lf 57731273482279) (lf 3482023)) (node (lf 94569476931722) (lf 132505178595533) (lf 1657386792527724592) (lf 16241279000))) (node (node (node (lf 43433863553039) (lf 123159127523406) (lf 43433863553039) (lf 43433863553039)) (lf 12416622771) (lf 118761685926086) (lf 3424537)) (node (lf 14429642887) (lf 1876169) (lf 6510321693) (lf 3490127)) (node (lf 1026919682631073954) (lf 6241755211) (lf 66527500755017) (lf 3219847)) (node (lf 15906250925) (lf 8855378520966094717072) (lf 1666395641519685682) (lf 11677319203))))) (node (node (node (node (node (lf 548875) (lf 1335363) (lf 548875) (lf 548875)) (lf 26941189349415) (lf 63228026200147) (lf 16309313747)) (node (node (lf 96216999387275) (lf 131955220676686) (lf 96216999387275) (lf 96216999387275)) (lf 16443187381) (lf 1777753) (lf 3391773)) (node (lf 48929945329673) (lf 1630279) (lf 121510733455517) (lf 3293523)) (node (lf 56628540153895) (lf 7315628109) (lf 108807456308923179341512744) (lf 3473789))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (lf 26941189365777) (lf 981902380739747986) (lf 1117027414004498612)) (node (node (lf 26939175854089) (lf 14630600794) (lf 26939175854089) (lf 26939175854089)) (lf 101167352037526) (lf 66526426767385) (lf 3408175)) (node (lf 14698127515) (lf 127008023109831) (lf 1843297) (lf 3490145)) (node (lf 8486322021408760414342) (lf 12322848423038629232654) (lf 59930564976683) (lf 9664225296))) (node (node (node (lf 1812062219) (lf 133052584837166) (lf 1812062219) (lf 1812062219)) (lf 132503030849705) (lf 16443416787) (lf 1121530463204868280)) (node (node (lf 5570256915) (lf 16241279077) (lf 5570256915) (lf 5570256915)) (lf 136901614297257) (lf 12765570287955625001034) (lf 3359035)) (node (lf 1237135) (lf 7047028745) (lf 133056209641634) (lf 3441003)) (node (lf 15637881001) (lf 62128917192783) (lf 132507057627309) (lf 12214255640))) (node (node (node (lf 15944059559947) (lf 14630469699) (lf 15944059559947) (lf 15944059559947)) (lf 133602945179827) (lf 52232641470487) (lf 3350935)) (node (lf 1237015) (lf 21475295280) (lf 53332555817045) (lf 3260741)) (node (lf 434221) (lf 99739700883462732043010058) (lf 128108608643271) (lf 3309941)) (node (lf 7315234859) (lf 132506252353743) (lf 132506990739664) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 1360113478899417102) (lf 63228026183699) (lf 2007157)) (node (node (lf 13892722831) (lf 123159664394326) (lf 13892722831) (lf 13892722831)) (lf 31339772698647) (lf 53332287348809) (lf 3195173)) (node (lf 10330573028832560971784) (lf 56630687899719) (lf 1008927827197329612) (lf 3408215)) (node (lf 56628540137479) (lf 15906480331) (lf 132506789404873) (lf 3383707))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (lf 7583703087) (lf 1744981) (lf 66528306077785)) (node (node (lf 10035389090457605750792) (lf 15033213024) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 31339772813337) (lf 136904298930391) (lf 3522863)) (node (lf 14698111115) (lf 1035945575865450695) (lf 1585320401457315920) (lf 3309923)) (node (lf 3825606697) (lf 113813078204559) (lf 1630362445917274154) (lf 123154966773776))) (node (node (node (lf 9597722763) (lf 117659958689846) (lf 9597722763) (lf 9597722763)) (lf 1080961229026328744) (lf 14564368533) (lf 7852630109)) (node (node (lf 14161207443) (lf 15435907174) (lf 14161207443) (lf 14161207443)) (lf 136351858458792) (lf 12765570287405265141786) (lf 3506491)) (node (lf 1843345) (lf 15638012103) (lf 893029) (lf 3244397)) (node (lf 7181017131) (lf 62127843418129) (lf 130307430383788) (lf 14630469656))) (node (node (node (lf 918828892453707914) (lf 15435874371) (lf 918828892453707914) (lf 918828892453707914)) (lf 1089971177395601554) (lf 12617969311018801217558) (lf 3514795)) (node (lf 47830433718279) (lf 811075) (lf 51133398294557) (lf 3211591)) (node (lf 1482915) (lf 120410282221707) (lf 127558852821158) (lf 3408249)) (node (lf 11068532859376786292748) (lf 123709085556881) (lf 1085497268139327664) (lf 123155772080156)))) (node (node (node (node (lf 89070240874630) (lf 15033720928) (lf 89070240874630) (lf 89070240874630)) (lf 97318524477583) (lf 120410953392339) (lf 7852679221)) (node (node (lf 113811198697611) (lf 14362165334) (lf 113811198697611) (lf 113811198697611)) (lf 1396146124410372118) (lf 48934106505241) (lf 3162407)) (node (lf 1946378251) (lf 56630687883271) (lf 1008927826794610844) (lf 3359067)) (node (lf 127005338443943) (lf 15906611405) (lf 136905372803273) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 117659421818926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695672337) (lf 6241853525) (lf 1693419988130267192)) (node (node (lf 114910844559501) (lf 131956428636256) (lf 114910844559501) (lf 114910844559501)) (lf 66524279136281) (lf 9150593986187843240136) (lf 3326259)) (node (lf 51129237020685) (lf 1035945575865442438) (lf 15101305041) (lf 3424615)) (node (lf 89464347826477860678582280) (lf 114363102445710) (lf 62129722712141) (lf 9664544784))) (node (node (node (lf 10403045515) (lf 15369420854) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 9003002018649834406036) (lf 25502253148)) (node (node (lf 7748434236364146507923) (lf 16107044970) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 21072527386) (lf 14832853195) (lf 3408193)) (node (lf 352291) (lf 15638143177) (lf 1941733) (lf 3408241)) (node (lf 90068884478223274941366282) (lf 62128917192721) (lf 62129454063665) (lf 15435874328))) (node (node (node (lf 43431850270731) (lf 16643981379) (lf 43431850270731) (lf 43431850270731)) (lf 3825639445) (lf 119311441748119) (lf 3326223)) (node (lf 14429642899) (lf 11953940565911115726914) (lf 53332555767837) (lf 3342667)) (node (lf 1482925) (lf 119860459298954) (lf 66528037642343) (lf 3506553)) (node (lf 15906218155) (lf 132505178546321) (lf 64329148424243) (lf 131951865233436)))) (node (node (node (node (lf 4764852231) (lf 15436374118) (lf 4764852231) (lf 4764852231)) (lf 96768768655502) (lf 120410819158163) (lf 136905641320661)) (node (node (lf 13892968591) (lf 123159932829786) (lf 13892968591) (lf 13892968591)) (lf 100617327796375) (lf 66526426865689) (lf 3424553)) (node (lf 6107127819) (lf 127007486189767) (lf 6376087639) (lf 3318163)) (node (lf 127005338427527) (lf 12322848423588720623686) (lf 9150634525732254580904) (lf 9663963152))) (node (node (node (lf 92368641532038) (lf 15369355310) (lf 92368641532038) (lf 92368641532038)) (lf 7583703057) (lf 7852433429) (lf 136904835801273)) (node (node (lf 1812127763) (lf 868453) (lf 1812127763) (lf 1812127763)) (lf 8120639529) (lf 1117015867454554312) (lf 3424567)) (node (lf 14832345229) (lf 7047028807) (lf 63229100089443) (lf 3309929)) (node (lf 15637749927) (lf 62127843434573) (lf 7584194637) (lf 10469212184))) (node (node (node (lf 13624369291) (lf 133053121708086) (lf 13624369291) (lf 13624369291)) (lf 7717969971) (lf 52232775721031) (lf 3195139)) (node (node (lf 46731190542357) (lf 136355548954736) (lf 46731190542357) (lf 46731190542357)) (lf 21475295280) (lf 14698569883) (lf 3522881)) (node (lf 1400995) (lf 58829174317131) (lf 1612345848116297798) (lf 3539313)) (node (lf 95668988559498) (lf 114912858316945) (lf 1657386792259289136) (lf 16643981336))) (node (node (node (lf 43433863536647) (lf 13825253454) (lf 43433863536647) (lf 43433863536647)) (lf 12148170901) (lf 972895731106496662) (lf 3490073)) (node (lf 14429905047) (lf 1745101) (lf 6241820701) (lf 3539279)) (node (lf 1368103) (lf 7315497035) (lf 66527500754985) (lf 3375485)) (node (lf 15906349229) (lf 8855446076609772716176) (lf 1666395090623021106) (lf 11678277678))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825064995) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189349391) (lf 63228026216531) (lf 16309313715)) (node (node (lf 113809185431691) (lf 133054732320846) (lf 113809185431691) (lf 113809185431691)) (lf 9002857885867424759956) (lf 53332287348821) (lf 3490077)) (node (lf 10330428896601853558792) (lf 47834058006599) (lf 121510733389981) (lf 3342675)) (node (lf 30239724199943) (lf 7315496973) (lf 108807751456828358694338600) (lf 3506557))) (node (node (node (lf 13355786375) (lf 16241279011) (lf 13355786375) (lf 13355786375)) (lf 3288719401) (lf 1089988771796639890) (lf 1103514964915290292)) (node (node (lf 44531361882121) (lf 131956025983066) (lf 44531361882121) (lf 44531361882121)) (lf 100617260679318) (lf 123709622509781) (lf 3440943)) (node (lf 120407060603027) (lf 118211393151111) (lf 53332555800657) (lf 3514795)) (node (lf 1384489) (lf 114912858300615) (lf 58830516477995) (lf 113259361976336))) (node (node (node (lf 5033287691) (lf 136351119769646) (lf 5033287691) (lf 5033287691)) (lf 132503030849681) (lf 14295916693) (lf 136904768684216)) (node (node (lf 5570453523) (lf 16242221170) (lf 5570453523) (lf 5570453523)) (lf 101717040857256) (lf 12765570287955625000986) (lf 3391803)) (node (lf 10335993998) (lf 99135754527527676485877768) (lf 1876069) (lf 3457387)) (node (lf 1400875) (lf 53331750412305) (lf 131957302001868) (lf 548888))) (node (node (node (lf 24740957921293) (lf 15033172035) (lf 24740957921293) (lf 24740957921293)) (lf 133602945163411) (lf 12617996333166656897094) (lf 3416479)) (node (lf 30238247673875) (lf 581699) (lf 53332555817037) (lf 3293509)) (node (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 128108608643239) (lf 3342709)) (node (lf 3288702989) (lf 123709085573265) (lf 132506990739632) (lf 113260167282716)))) (node (node (node (node (lf 1204363) (lf 14630469667) (lf 1204363) (lf 1204363)) (lf 1360113478899384334) (lf 102157552558725185994768402) (lf 8121131123)) (node (node (lf 113811198713999) (lf 14362124374) (lf 113811198713999) (lf 113811198713999)) (lf 1396146674501828646) (lf 66526963769431) (lf 3227941)) (node (lf 1269787) (lf 56630687948871) (lf 1008927827197329564) (lf 3424599)) (node (lf 88858040197222780681601030) (lf 13758980237) (lf 132506789404841) (lf 3408255))) (node (node (node (lf 11208417415) (lf 100067235512366) (lf 11208417415) (lf 11208417415)) (lf 62125695688721) (lf 5973385299) (lf 66528305946681)) (node (node (lf 10035389090457605734408) (lf 15369764960) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3825655849) (lf 136903762043081) (lf 3211569)) (node (lf 981870491076804746) (lf 963883583378350214) (lf 1585320401323098192) (lf 3342691)) (node (lf 7046832169) (lf 114363102478534) (lf 1630361895557480490) (lf 9664503824))) (node (node (node (lf 10403029131) (lf 119858981978166) (lf 10403029131) (lf 10403029131)) (lf 1080961229026328720) (lf 16443482325) (lf 208914994790492)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 3422904347) (lf 121510733439179) (lf 3522875)) (node (lf 15100780689) (lf 13490512009) (lf 958565) (lf 3309933)) (node (lf 7181033515) (lf 62128917192777) (lf 1974385) (lf 15033171992))) (node (node (node (lf 918828892453732493) (lf 868419) (lf 918828892453732493) (lf 918828892453732493)) (lf 1482805) (lf 12617996333166656798742) (lf 3547567)) (node (lf 47832447000599) (lf 598083) (lf 6241869901) (lf 3490121)) (node (lf 1417385) (lf 120410416439435) (lf 127558852591782) (lf 3424633)) (node (lf 11879686315) (lf 132505178579089) (lf 1990771) (lf 15369207836)))) (node (node (node (node (lf 1105927) (lf 1876003) (lf 1105927) (lf 1105927)) (lf 96218744414351) (lf 133605092925651) (lf 8121131093)) (node (node (lf 11745222791) (lf 131955757547606) (lf 11745222791) (lf 11745222791)) (lf 101717107957927) (lf 66526426882073) (lf 3211559)) (node (lf 50029725442059) (lf 98530627489893313900199942) (lf 6510338139) (lf 3391835)) (node (lf 127005875314855) (lf 1695823) (lf 136905372803241) (lf 3539327))) (node (node (node (lf 13745036271623) (lf 119858445107246) (lf 13745036271623) (lf 13745036271623)) (lf 3288670225) (lf 7852466261) (lf 1693419988130136120)) (node (node (lf 14027202705) (lf 133055940280416) (lf 14027202705) (lf 14027202705)) (lf 3825639449) (lf 1008925627905638600) (lf 3391797)) (node (lf 1279072873654468628) (lf 1646665) (lf 15101272273) (lf 3457383)) (node (lf 11879653543) (lf 113813011087502) (lf 62129722712109) (lf 131951059927056))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 3691421747) (lf 1761367) (lf 3129438)) (node (node (lf 1220629) (lf 16241279082) (lf 1220629) (lf 1220629)) (lf 172626681348122) (lf 121510733373595) (lf 3440961)) (node (lf 417827) (lf 8560262142083443769480) (lf 2007269) (lf 3441009)) (node (lf 96218878664843) (lf 101553901350691461298487368) (lf 1657386792527921232) (lf 868376))) (node (node (node (lf 25839664226311) (lf 117661569302606) (lf 25839664226311) (lf 25839664226311)) (lf 7852204085) (lf 119311441649815) (lf 3457297)) (node (lf 118209782145171) (lf 1679561) (lf 6510321741) (lf 3359055)) (node (lf 1876141) (lf 1679437) (lf 62129454243913) (lf 3539321)) (node (lf 12685025453) (lf 132506252353681) (lf 1666395641519816786) (lf 133051376877596)))) (node (node (node (node (lf 2617434119) (lf 868387) (lf 2617434119) (lf 2617434119)) (lf 96218677297294) (lf 133605361377491) (lf 136905641320629)) (node (node (lf 7600842263877932630150) (lf 14630559834) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 828762948696850582) (lf 66526963769417) (lf 3244331)) (node (lf 10404368996933625331722) (lf 113812943986823) (lf 6376087631) (lf 3342687)) (node (lf 127005875298439) (lf 12322785372643846045710) (lf 9150666052578913616040) (lf 10939924496))) (node (node (node (lf 109962438189190) (lf 126455514972206) (lf 109962438189190) (lf 109962438189190)) (lf 91882494582086001678942224) (lf 102762974726248130400632852) (lf 136905574121688)) (node (node (lf 3422740499) (lf 1876074) (lf 3422740499) (lf 3422740499)) (lf 8120639513) (lf 1794139) (lf 3473719)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 12416589993) (lf 53331750412361) (lf 7584194605) (lf 286744))) (node (node (node (lf 13624500363) (lf 136351656640566) (lf 13624500363) (lf 13624500363)) (lf 7717937171) (lf 52232775720983) (lf 3260675)) (node (node (lf 117108525670547) (lf 136355683172466) (lf 117108525670547) (lf 117108525670547)) (lf 21475295280) (lf 14698504347) (lf 3547567)) (node (lf 1466531) (lf 58829979639883) (lf 1612345848116297766) (lf 3359091)) (node (lf 1417261) (lf 123709085573321) (lf 132507057856721) (lf 10940022812))) (node (node (node (lf 9961593089371192508422) (lf 15369617486) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 16443154611) (lf 118761685926038) (lf 3277083)) (node (lf 118209782145159) (lf 1876173) (lf 6241755165) (lf 3211601)) (node (lf 30239724216359) (lf 6241787981) (lf 66528037642313) (lf 3391869)) (node (lf 15906218125) (lf 1728595) (lf 16443662563) (lf 12214255651))))) (node (node (node (node (node (lf 1138823) (lf 13825761358) (lf 1138823) (lf 1138823)) (lf 26941189316623) (lf 50033618214931) (lf 16309182643)) (node (node (lf 9731956871) (lf 136353267253326) (lf 9731956871) (lf 9731956871)) (lf 1499191) (lf 66526426882133) (lf 3522845)) (node (lf 10330573028832560988180) (lf 56630151028807) (lf 123709890928797) (lf 3391829)) (node (lf 56628540203047) (lf 14027432139) (lf 108807751488355205353373736) (lf 3539325))) (node (node (node (lf 10134610055) (lf 16241680498) (lf 10134610055) (lf 10134610055)) (lf 26941189333009) (lf 1089990970819895442) (lf 1117027413064843444)) (node (node (lf 10035244958226898321416) (lf 133055537627226) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1515577) (lf 136903762043093) (lf 3457327)) (node (lf 120407060603019) (lf 127007486173319) (lf 1585320401457348696) (lf 3539297)) (node (lf 3288670247) (lf 114912858300559) (lf 1630362445917470794) (lf 117657408552976))) (node (node (node (lf 2885902347) (lf 12214362166) (lf 2885902347) (lf 2885902347)) (lf 132503030833297) (lf 14832836821) (lf 1990875)) (node (node (lf 10403111059) (lf 16643981413) (lf 10403111059) (lf 10403111059)) (lf 136351858475188) (lf 12765570287955624935450) (lf 3440955)) (node (lf 1286289) (lf 14027399367) (lf 827491) (lf 3506539)) (node (lf 3154485291) (lf 62127843434513) (lf 131957302001836) (lf 13825064984))) (node (node (node (lf 42333143965709) (lf 827459) (lf 42333143965709) (lf 42333143965709)) (lf 819754100241744018) (lf 103366625961301253300994070) (lf 3449251)) (node (lf 47830433718291) (lf 614467) (lf 6510321755) (lf 3342661)) (node (lf 1384611) (lf 120410416455883) (lf 128108608413863) (lf 3252619)) (node (lf 7315267629) (lf 132505178595473) (lf 132506990543024) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 14631067738) (lf 1335435) (lf 1335435)) (lf 1360112928808026126) (lf 102158438002440724053245970) (lf 66528306159701)) (node (node (lf 11745222795) (lf 15369683030) (lf 11745222795) (lf 11745222795)) (lf 1396146674501828630) (lf 53332287348761) (lf 3309861)) (node (lf 1946378259) (lf 47834057990151) (lf 1008927827197264028) (lf 3490135)) (node (lf 88859811120682653817520134) (lf 14832771277) (lf 136904835915977) (lf 3441023))) (node (node (node (lf 13355901063) (lf 11677491246) (lf 13355901063) (lf 13355901063)) (lf 3288702993) (lf 6241820755) (lf 66527500640313)) (node (node (lf 11879456911) (lf 126458870415456) (lf 11879456911) (lf 11879456911)) (lf 3825655833) (lf 136904298930389) (lf 3162419)) (node (lf 1286173) (lf 1035941177416278150) (lf 123709890961617) (lf 3359079)) (node (lf 7046897705) (lf 936862535504150670) (lf 1941613) (lf 15369109520))) (node (node (node (lf 11476770955) (lf 123157516910646) (lf 11476770955) (lf 11476770955)) (lf 1080961229026295952) (lf 14832803989) (lf 25502318700)) (node (node (lf 14161240211) (lf 133056342933606) (lf 14161240211) (lf 14161240211)) (lf 21072592938) (lf 14832853203) (lf 3350935)) (node (lf 15033663632) (lf 14564335817) (lf 1876195) (lf 3285391)) (node (lf 58827026554891) (lf 53331750363153) (lf 62129722695729) (lf 827416))) (node (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (lf 3825639475) (lf 12617996332616565440534) (lf 3383707)) (node (lf 10256632912558071889926) (lf 630851) (lf 6241869853) (lf 3162443)) (node (lf 1482921) (lf 119860593524939) (lf 127008761233574) (lf 3449251)) (node (lf 12684992683) (lf 132506252353737) (lf 64329148555347) (lf 126454307012636)))) (node (node (node (node (lf 1543626759) (lf 1876131) (lf 1543626759) (lf 1543626759)) (lf 96768768688294) (lf 118211795902611) (lf 8121131061)) (node (node (lf 13892706439) (lf 133055269191766) (lf 13892706439) (lf 13892706439)) (lf 101717107957911) (lf 66526963769429) (lf 3309863)) (node (lf 6107144219) (lf 98531217785703672605851654) (lf 6510338135) (lf 3490139)) (node (lf 100617059360903) (lf 44535523139655) (lf 136904835670185) (lf 9663873040))) (node (node (node (lf 22541666230281) (lf 123156980039726) (lf 22541666230281) (lf 22541666230281)) (lf 7583703081) (lf 5973385237) (lf 1693419987324829752)) (node (node (lf 7674638247921714299016) (lf 136354475212896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8120639541) (lf 1117012018962530504) (lf 3359031)) (node (lf 1279072873654468620) (lf 5436416071) (lf 123709823844560) (lf 3539303)) (node (lf 12416524455) (lf 1712209) (lf 7315742797) (lf 133050571571216))) (node (node (node (lf 13624270987) (lf 12214681654) (lf 13624270987) (lf 13624270987)) (lf 7717953587) (lf 52232775721043) (lf 3162371)) (node (node (lf 15944596496403) (lf 16643981418) (lf 15944596496403) (lf 15944596496403)) (lf 12685050012) (lf 14698569931) (lf 3473729)) (node (lf 811043) (lf 1663051) (lf 1892455) (lf 3457393)) (node (lf 95669055742114) (lf 123709085573325) (lf 1657386792527921200) (lf 16107044888))) (node (node (node (lf 43431850270727) (lf 119860592590926) (lf 43431850270727) (lf 43431850270727)) (lf 11363716797751741530132) (lf 118211661586583) (lf 3162391)) (node (lf 12282159239) (lf 1745097) (lf 53332555702301) (lf 3457359)) (node (lf 1876149) (lf 5436448843) (lf 62129454243881) (lf 3187075)) (node (lf 11879686285) (lf 8265082710607389065360) (lf 1666395641519816754) (lf 136349911810076)))) (node (node (node (node (lf 4764917767) (lf 1335402) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 120410953375891) (lf 134706483601589)) (node (node (lf 1187857) (lf 15369715802) (lf 1187857) (lf 1187857)) (lf 101167352135846) (lf 53332287234073) (lf 3391789)) (node (lf 10537361555) (lf 127008023060679) (lf 6376054863) (lf 3375457)) (node (lf 6715398561535624495238) (lf 12322848423588720623630) (lf 59930565173323) (lf 95667175669776))) (node (node (node (lf 109962438246537) (lf 11677810734) (lf 109962438246537) (lf 109962438246537)) (lf 97318524526737) (lf 14564368595) (lf 136905574121656)) (node (node (lf 5570224147) (lf 16107044965) (lf 5570224147) (lf 5570224147)) (lf 66524279021593) (lf 52233044189267) (lf 3506487)) (node (lf 1269911) (lf 7047094345) (lf 106994141352965631956762658) (lf 3359083)) (node (lf 15637815465) (lf 62127843434569) (lf 62129722466349) (lf 1335320))) (node (node (node (lf 7453250302387237781643) (lf 13825065027) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 92487031301390908245950482) (lf 48934106488855) (lf 3293443)) (node (lf 98966516703378) (lf 2621496) (lf 990912328639266970) (lf 3178821)) (node (lf 1859747) (lf 50033081278475) (lf 1612345848116068390) (lf 3391859)) (node (lf 3288703019) (lf 132505178595529) (lf 132507057856689) (lf 95667980976156))) (node (node (node (lf 9961593105863866925062) (lf 126457662455886) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 12685090997) (lf 118761685827734) (lf 3293467)) (node (lf 963870385950048390) (lf 1876181) (lf 123709890978005) (lf 3162451)) (node (lf 56628003282983) (lf 7315529805) (lf 66528037642281) (lf 3416479)) (node (lf 8707709976289488486540) (lf 50033618231379) (lf 16443662547) (lf 12215148598))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7a46fc41d08f1 0xe6a470c23b0456 0x156a471c3c30a32 0x1f5a472c2e505d6) (w 0x55c2ae48e7857a 0xd3c18048e982a2 0xed41a383b091d7 0x156c181847891db)) (q (w 0x23c647085da91df 0x1a92397c78b0e5d 0x15cc45b48f38ede 0x12843e948f5915e) (w 0x1b4247cc57311ef 0x12843eb48fb8f16 0xec247ec8db1166 0x1b6a47fc08d07b6))) (q (q (w 0x240617186db8cda 0x23de46888f7115d 0x1b54481c76f0ed9 0x1db43b78754920b) (w 0x241e11d82e28edb 0x18c2484c78b0d41 0x1e2432a490b8ae6 0x1e2c3b4490d8cde)) (q (w 0x24463c58788921f 0x14ac489c6550e3e 0x245e3978768922b 0x24662b9890b0ab6) (w 0x1cd248dc78b0d85 0x24762b087358cd2 0x1954488c9110ed1 0x1a82490c90b123f)))) (q (q (q (w 0x243c35b46a191f6 0x248e25087c8921f 0x1672492c2a70541 0x9c1d949278376) (w 0x24ae1c388ea9253 0x1e2c3a8492d8766 0x19542ed892f8f12 0xf6c1f083009263)) (q (w 0xf8615e87d287b7 0x24ce10489090ea1 0x1fca49ac4950f99 0x195249bc8a509d2) (w 0xf4c29549398f26 0x145428b88889277 0x222c28d889a927b 0x24b41da493d927a))) (q (q (w 0x23c62b988f0925b 0x176a49fc1cd0415 0xb8c29589418c5e 0x250e368871f0ea2) (w 0x25163d383230f61 0x251e44483231141 0x1aba4a4c3e50765 0x59412f86890eee)) (q (w 0x252e07d81448d5f 0x166a4a6c2b10519 0xeb24a7c34b0ace 0x189a4a8c3d906d2) (w 0x1a8416e49538506 0xe442f249558412 0x8c01e49578bd2 0xd1c1a7847e8047))))) (q (q (q (q (w 0x18dc3b685d692b3 0xc024adc5b10ae6 0x25761a3832f07b2 0x16c445282410bc9) (w 0x9e4133495f8b5e 0x258648d86d084cf 0x16242f24963859e 0x24ae21f892a92cb)) (q (w 0x1c824b3c1990ad5 0x4a4b4c77d0efe 0x26c424496b9016 0x23c009496d905a) (w 0x1dea4b7c82d0ffe 0x1c9439149718cde 0x14a44bac6d912e7 0x25e63ac86f692ef))) (q (q (w 0x1aa437cc7250df1 0x25ee33386ba8d53 0x25f63be877f0da5 0x1e2c389497f85c2) (w 0x1b2a4c0c71f0e27 0x1dfc362466b8cd6 0x19ae33587169307 0x1dea407c80f0025)) (q (w 0x204c00949858e26 0xbcc33186e69027 0xf7418049878d22 0x262e19183ac9313) (w 0x19524c4c5011311 0x26c43b478f8f1e 0x147c444498d906a 0x19a4353498f8a3a)))) (q (q (q (w 0x264e36b820d1323 0x2656409809110f1 0x265e28c851f1115 0x20da4ccc9090ef5) (w 0x20ca4cdc8790136 0x266c28b88750136 0x20cc28b8836933b 0x26861eb8300933f)) (q (w 0x268e425851b1099 0x2696447851b113d 0x227a40bc8170025 0x1ada4d3c8ad0a2a) (w 0x241431a49a98f16 0x26b64d486d09357 0x1dbc38649af8522 0x26c63c587088e1b))) (q (q (w 0x1e423ffc7ff0025 0x83432a86a70eb2 0x1aae33686aa8d4f 0xa924d9c1d50431) (w 0x123442e49b58332 0x1c7a4dbc84f1096 0x1dfc3be49b99362 0x26f60dd81789377)) (q (w 0x22da384c8fb0e11 0x270642789bf8562 0x5e24e1c09b0431 0xbca405c88f1016) (w 0x198c34849c58dbe 0x9cc373866382ca 0x18744de427385e6 0x56432086450aaa)))))) (q (q (q (q (q (w 0x26f623b83b48d23 0x271e4098515101d 0x11f24e4c97505c1 0x57415249cb883e) (w 0x23c0a249cd82b2 0x274604d8144939f 0xb824e9c9830d71 0x4a400949d59326)) (q (w 0x1bd63c586f493af 0x1dfc38a49d98e3e 0x22542c488908e2b 0x26be4d782da93b7) (w 0x23cc35d49dd909e 0x23ce15386408d77 0x8724efc1990ad9 0xcc402e89e18332))) (q (q (w 0x278e04983b30762 0x279646784051141 0x195417088fb0f11 0x23ee2b9855e8f13) (w 0x4a3fdc7fb0025 0x201c00949cd939a 0x279e29d88b0900f 0x6824f4c41708f9)) (q (w 0xd442cd41a182b2 0x1e4a4f5c5e70bca 0x155431f47938e4a 0xd4c2f449ed8aa2) (w 0x19a43ab49ef869e 0x1fac277889a93e3 0xbdc17d83fa93e7 0x1cfe3c5873e93eb)))) (q (q (q (w 0x1db431b49f78ed2 0xc9c1d9476d8baa 0x27ee0e682d293f3 0xb1e164816f058d) (w 0xb8a164c22905c5 0x27f611489939326 0xdca3b0c76f0ec1 0xecc1da89ff870e)) (q (w 0x1e2e3c5875c9403 0xb7a501c1bd0491 0x281e3288a0592fa 0x1d42504c18713f9) (w 0x1dfc35c4a0b8f16 0x25c43ae4a0d8ebe 0x25c612d85f70ca2 0x172a507c7690c6d))) (q (q (w 0x15cc3b64a118aa6 0x26ec3b5476d8b62 0x284e4b082d08ed7 0x1aec1464a1585be) (w 0x1aee12d81cd041e 0x285e2fd84610ac1 0x286643c851d1135 0x1a2450dc7770cad)) (q (w 0x73c50ec165000a 0x1dfc3af4a1f8392 0x17dc506828e9443 0x18d422e828e941b) (w 0x19bc33287690d72 0x18d23aec75d0ebe 0x118c22b828f121e 0x83a3aec75d0bf2))))) (q (q (q (q (w 0x1dfc398490f839a 0xabc3e44a238ebe 0x82c35082e0944b 0x12514c229144f) (w 0xcc232bc6590cae 0x12842964659868e 0x28ae4c187308a5b 0xeca516c9bb0ea5)) (q (w 0x182c3274a2f805e 0x28ce30685f89463 0x19661da86590761 0x25841704a3586da) (w 0x28e60f681d8946f 0x28ee362877f0d45 0xb7a51ec2bd0f91 0xac43ed4a3f944a))) (q (q (w 0x25841694a41855e 0x2112521c2df12c3 0x14644424a45839a 0x14644244a47916a) (w 0x14644434a49909e 0x146443b4a4b916e 0xc0250cca190a2a 0x96c16a4a4d87be)) (q (w 0x29460c3820e949f 0x194a336c66d0d99 0x183432846cd8b5e 0x295627c865094a7) (w 0x51252bc2b30f95 0x246c3bd4a5981c6 0x1b0c0e282d294b7 0x1d7252ec66f043a)))) (q (q (q (w 0x145c43a475d8c1a 0x15cc5074a5f90f2 0x29862b98636941f 0x1d5e3ab86690dad) (w 0x96c50a4a6385c6 0x299e512884a94cb 0xa3a52fc99714bd 0x29ae16f8a69935a)) (q (w 0x1d124e9c9d3059d 0x29be3648a6d8eb2 0x293a538c1b50431 0x61c0e685611456) (w 0x96c1684a4f8a76 0x1d063bf874094e7 0x14644034a758d72 0x29bc2d44a779026))) (q (q (w 0x110c2124a6f85a6 0x29ee1ef83b294f3 0xb3a53eca3d05bd 0x16bc2f14a7f8cda) (w 0x22bc28a88a09503 0x2a1628a88a29507 0x146443f4a879162 0x1ddc37f4a89915e)) (q (w 0x1034545c6df0dff 0x1ccc50b4a8d85e6 0x1a9433286670ebe 0x156a333c20f0d46) (w 0x1ddc37746a58ae2 0xbcc1b186df0ddf 0x275e4eb88a88ebf 0x14da4c4c4ff1311))))))) (q (q (q (q (q (q (w 0x26c3fd4a1787c6 0x8a43da4a8f812e 0x125431b4a919082 0x8041158a909527) (w 0x2a464708a90952b 0x194a54bc17b0521 0x106c26f4a998b62 0x25c01681449537)) (q (w 0xc642528300953b 0xcba54fc48108fa 0x120423e8aa18692 0x12a418c847e9547) (w 0x2a9e26d8144954b 0x1cca554c5b10bb1 0x6dc15047338ede 0xc8c1da4aab8342))) (q (q (w 0x2abe2808300955b 0x1202558c4ff0a6d 0xc02559c02d0062 0x256423e8ab5888e) (w 0x26c1d84ab7871e 0x2aee18c83ac9573 0x94255ec1290289 0x24ac23f4abf82e6)) (q (w 0x179c0df859a9257 0x12a41804ac18bc6 0xc942404ac3894a 0xe1c1a38300958b) (w 0xc02563c53708fe 0x2b0c23d4ac98962 0x2b3612982a49597 0x2b2a567c16d0595)))) (q (q (q (w 0x11fa565c389099a 0x11041804ad19586 0x1914141862495a7 0x15642d44ad58c7a) (w 0x1a8c3a285d70412 0x19bc33286690ea2 0xb4c36186c50d92 0x2aba332c1cd0b62)) (q (w 0x133c23e466989fe 0x93c0b6824c8d47 0x93e3068632849b 0x18f2361c9bd09bd) (w 0x19123a2c5710c16 0x2b5e15389bd8ae2 0x18f432081c30b31 0x6f40df864495b3))) (q (q (w 0x86c10e81d504a2 0x2b7653685aa95b7 0x268256fc1430761 0x266432949a187ba) (w 0x26660e685b10416 0xeb2570c09b0769 0x146c4b54ae387c6 0x2aac1524ae5901e)) (q (w 0x1efe3df80129557 0x2b9e43e851d113d 0xbcc0028a1b0dbd 0x35c01c80350dbf) (w 0x286e083810901b6 0x2ba612a82591439 0x2bae443851d1151 0x201a0b3c1670025))))) (q (q (q (q (w 0xc02576c80f0a3a 0x155456a4aef87de 0x14744244af18c7a 0x7345374af3909a) (w 0x1f1c28e87ca94df 0x21dc28d887495eb 0xcc41d74af7931e 0x223c28f887c95f3)) (q (w 0x201c28f896a95f7 0x261e4c3816495fb 0x2bfe440851f1125 0x2c063d3851f0f49) (w 0x2c0e418851f1065 0x2c1644a851f1105 0x2c1e44481170fcd 0x96c46781871085))) (q (q (w 0x19bc35b828f0522 0x2282337c2e30da2 0x20d235bc8910a36 0x1f2a584c8330a36) (w 0x1f02585c7c90a36 0x194a586c82d055e 0x2c462d88b0f89de 0x2c4e44a851b1149)) (q (w 0x22c22a0c54f0a81 0x20da58ac8810a32 0x3fa58bc8310a32 0xd241964b198196) (w 0x27264e485269637 0x143628682fb0a1d 0xb82287c41d08f9 0x70c3204a139426)))) (q (q (q (w 0x26b41714b1d8c7a 0x7a44c349ad851e 0xadc15d843b070a 0x4d409b86510ca6) (w 0x1b44340877b05be 0xe1613082a083d3 0x183432a89110c69 0x244648985268d03)) (q (w 0x130c58fc7150f19 0x14542738b218caa 0xdc15f81089647 0xd641af86de857f) (w 0xd441a3856c86b3 0x2c96255847c86bf 0xfe24d5c9ab05bd 0xbec17b8537029a))) (q (q (w 0x172e1c985ca964f 0xf2594c5b10b4d 0x704012c025069a 0x7062c485e8807b) (w 0xd3623689b90a55 0xffe20383ff0dbd 0x87c203c5710bd1 0xb8c596c6371657)) (q (w 0x12bc5644b2f857a 0x2bbe1f48aee9593 0x17a42f181f90b95 0x17942e183009663) (w 0xc8c2404b3393de 0x2cde27384c6966b 0xec2538ca710439 0xb8a59cc05b00a6)))))) (q (q (q (q (q (w 0xaf431b4b3b91c2 0x175259fc7c1167b 0x17525a0c575079a 0x16342b54b438786) (w 0xef42954b45832a 0x2d262708910968f 0x1c3a5a5c1b50341 0x19523c9c6550f26)) (q (w 0x13e44884b4d8f1a 0x2d462738910969f 0x1e325a9c4a10f81 0x19543bec77d0efe) (w 0xbca5aac64d0f1b 0x12543e046e78dce 0x2d66048814496af 0xb7c5adc97d0ca5))) (q (q (w 0x2d7e1db852896bb 0x1f022eec5dd0c79 0x1f025b0c82d0566 0x1c943874b63891e) (w 0x19543be86528e1f 0x2d9607f81448efb 0x195416a866d0f29 0x2d9e52d865285ab)) (q (w 0x1b025b4c6db05bd 0xedc2ea46c18dba 0x11e4017847c96d7 0xec401583ac96db) (w 0x2dc65b1883296df 0x1d643c8c7910ca9 0x2dd60a5824896e7 0x1c8c39287850ca5)))) (q (q (q (w 0x2db419784788e47 0xeb45b783308f0b 0x2de6161864496ef 0x14da5bdc4ab15b1) (w 0x120c29b4b7d8956 0x2e060a487de96ff 0xa7c150802d0341 0x2e162218ad89707)) (q (w 0x2e1e1c983910a6d 0x2e161808ac91709 0x1f02497c92f0ca9 0x1da459f4b89857a) (w 0x2e2e2b9855a967f 0x19125c6c0cb0541 0x2e3e2c8856b036e 0x16445c8c1950ad5))) (q (q (w 0x1754516864c9727 0x15ac018832c972b 0x249c2b74b978ad2 0x1dfc5a649278ad2) (w 0x2e6616986c58d8a 0x14a25cdc5890c79 0x6ec2cc4b9d8e3e 0x2e863058650973f)) (q (w 0x2e8e1e3814d0f3d 0xb7a372c6e505e5 0x6a42c34ba5857a 0x1e125d3c55b0ac2) (w 0x2a2c1794ba98956 0x1c5e39287169517 0x2d5c41e89211081 0x2eae1f18ac096af))))) (q (q (q (q (w 0x14a2362c6c505a1 0x2dcc37b49139226 0x13125b9c39b0def 0xe6a58fc655163e) (w 0xc344714bad861a 0x2ec61918478975f 0x178a52dca5b0ca1 0x5ec2ae4bb38b12)) (q (w 0x2ede15e89aa976b 0xb8a5dcc3030741 0xf944784bbb855e 0x6e401148f1876e) (w 0x6e60af85408047 0x67a134c15d04d1 0x1554312419f82b2 0x150e0af85428a83))) (q (q (w 0x7620ebc15b03ad 0x5640d141d982b6 0x9ae0ae826a8347 0x188a312c551129d) (w 0x15544a946238aaa 0x189e2aa8626929f 0x17220edc15b03b5 0x15442cc45c98aa6)) (q (w 0x16762a8859c8b33 0x171a2e2c5530b89 0x15442cd45c78aa6 0x99e0ae82668b37) (w 0x28e24a9c091151d 0x54c0e94a3982b6 0x160e2a4858283a7 0xd8a1b2c2e706c9)))) (q (q (q (w 0x15242c2436385ce 0x161e2a485868b0b 0x97a30cc54d0c31 0x5440c6425f82aa) (w 0x17062a585c0831b 0x1032208c2e90821 0xba4207440d85d2 0x63e0a8818e881f)) (q (w 0xc5218bc2e5062d 0x55c29f431585ca 0x14f60ab853c8a7f 0x275a547c515166d) (w 0x55435749d79056 0x2c9e2838b268d5f 0xd3250fc153143d 0xb9c1ac434d8a2e))) (q (q (w 0x2cde28a8b5086b3 0x2b6a1ffc2e907fd 0x197c0024adb811e 0x198633080048cbf) (w 0x1232dc65b0009 0x1a240b240058cba 0x1a2634581648cbb 0x592345c68d02c9)) (q (w 0x1a6c0d941658d1e 0x7ae34f81ea8367 0xbca13bc6b504ed 0x1b8c179468d8dc2) (w 0xd16376834485e7 0x148221ec7070879 0x1e5432a45218e3a 0x1a0e3bf86828cab)))))))) (q (q (q (q (q (q (q (w 0x9da0f5c77f03d5 0x1dfc21e42778efe 0x19e63b78678887b 0x19d20d9c76f0365) (w 0x1c9433d46758eb2 0x1a1639286848cf7 0x1a1a1a2c7250689 0x1ddc39446878dba)) (q (w 0x1a6e3bb86e88d1f 0x1a4a33bc7770ced 0x1de432d46938eee 0x1a263bc86888cb7) (w 0x1a2a346c7790d19 0x1d3c378468b8ece 0x163a780048d3f 0x19fa179c74f05e5))) (q (q (w 0x1c6c381467f8e36 0x197e38d865e8d6b 0x19ca36ec71b0dc9 0x1b3c34c46738d9e) (w 0x1ace36786b28d33 0x4a330c6cf0cc1 0x5ac009415982b2 0x57e0af801282d7)) (q (w 0x4a0adc15b0025 0x5a4009415d82ba 0x1b3e401801282d3 0x4a370c81b0025) (w 0x208c00946e3904e 0x1ba63ee80128dcb 0x4a376c82b0025 0x1e7400946f1903e)))) (q (q (q (w 0x2e00581788027 0x5e2007c00f02f1 0xbac29f40118022 0x14f6175853c82f3) (w 0x14f20bcc54702f1 0x153c2a1453d8a8e 0x150e0dd86248a7f 0x278a312c9971339)) (q (w 0x121c36e4703800e 0xc0c1d644878922 0x1c1e1ae8bac8923 0x16c42ea471b9062) (w 0x1c9641f85730e3b 0x1ca64208b85108a 0x141c3ef81170d89 0x120c59f474f84a6))) (q (q (w 0x1c942b983b70a6e 0xedc1f1871a8e4b 0x5b42cd85e88e37 0x2b043acca1103f2) (w 0x1c94420871b0ecf 0x1e44486897913e2 0x20ec18088450e9e 0x20cc584883f106a)) (q (w 0x45c1684725907a 0x14dc28387df0e9f 0x2d344bc89830e36 0x1c942578ad90f22) (w 0xc0441e88331612 0x94c41f88351076 0x21042d78baa8e4b 0x246c3bd8b110ca6))))) (q (q (q (q (w 0x141c3ef811705a2 0x37a3b7c83b09c2 0x1dbc229827b0292 0x37e0648253107e) (w 0x190413dc29704cd 0x11f43c280c901be 0x20ec1808725094a 0x37e0dc8609106a)) (q (w 0x1e444bc871b16ad 0x20f441a88331612 0x3ec5b047258a6e 0x17543aa89030c66) (w 0x285c42085730b62 0xedc392847d0f0a 0x186c22688450a6e 0x20f406f860b0892))) (q (q (w 0x37e41f883b0602 0x2d34392c9bb0c9d 0x27c438d87288eab 0x20cc41f879112f2) (w 0x20f441d8301082a 0x110441a8537076e 0x37c20a8b09087e 0x37e323883b0602)) (q (w 0x1c6e007800b02b9 0x2d344c1874f1701 0x45c50a47299612 0x1f040a487df057a) (w 0x20d40dc860904a6 0x1b6c5d287c08edf 0x2b1a3bbc8450caa 0xec423884770712)))) (q (q (q (w 0x10841eb89530766 0x1ddc28e8b091062 0xbec41d88450ede 0x1d3a3b7c83501be) (w 0x179c3ef821f146e 0xfa429b83930a12 0x1ca23bcc83b15b2 0x182412987790956)) (q (w 0x1dbc41a80df0372 0x1de638a8b4c8e53 0x194a3bfc35d1641 0x26ec16984c90b46) (w 0x1b44369891b0e26 0x179c10f811705c2 0x13841c985090fbe 0x20ec56c83e90a6e))) (q (q (w 0x1e561fe883f01be 0x11a40768aab1059 0x32c06889390e1e 0x2c2421187c10012) (w 0x1e5424184ab1066 0xbec3b7872907fa 0x179a394c83501be 0xcf44c3476f8726)) (q (w 0x18c421b81e10356 0xb4c2ea85d70c66 0x27c44818135026e 0x1e0c3c086870cda) (w 0x15cc2d886510f0e 0x2cc43ef8841022e 0x20ec2708509071e 0xdd43fc882f1072)))))) (q (q (q (q (q (w 0x2d5c41941e1907e 0xf5c41887850a3a 0x166c0f0853707d2 0x20f4313816f04da) (w 0x211430580df05f6 0x238415e82e283c3 0x1dd436d87c10296 0x120c41e88411216)) (q (w 0x1dae3b5890a8d0f 0x1e562bc857b130d 0x166c3438b7512ad 0x784313816f02e6) (w 0x20d406f82fb108a 0x1c1a0f0c7290c16 0x1e1428e88330dee 0x14dc1db83d71062))) (q (q (w 0x20c456f847c8c4f 0x1dec486851d1612 0x13841c4838f0ca2 0x37c41e8627106a) (w 0x1ca4305883f106a 0x1f7c277865081bf 0x2c24486877b0292 0x20d40f080df0956)) (q (w 0x2aaa06fc7290c16 0x37a0f0c0090196 0x1b4206fc7290bfe 0x191c06f4627921a) (w 0x1a1e1b38b7681bf 0xeb437bc05706e5 0x2ec441847298766 0x17a40fc8a108f3b)))) (q (q (q (w 0x29b43c847dd8bc6 0x200e41f88411652 0x206e23c830316e5 0x207e20c84151611) (w 0xedc1f288e10bb1 0x209e47082e09047 0x45c3bcc779098d 0xd7427085070fbe)) (q (w 0x194c4c284c69057 0x249a4c2c4ef022e 0x1be429c839b0606 0x267641d89391006) (w 0x1f7c5d18b271592 0xd7442085b1130a 0xc0432388351062 0x278e41f80df1076))) (q (q (w 0xc14277811703d1 0x1be40a4839b0fbe 0x20e44228939121a 0x7a641987f9105e) (w 0x206a51bc61b1735 0xedc51b81e9082a 0x14d459741e98a6e 0x211448686d10ed2)) (q (w 0x7a42418ac90f82 0x20c41ae882b13c6 0x20ec18080df107e 0x1df20f4c647106a) (w 0x206e41f88410b62 0x158c30482530d89 0x206c1f18ae30fba 0x110422684e106ae))))) (q (q (q (q (w 0x158e28387df022e 0x179c415c21f05c1 0x1c6442086db07c6 0x261426385af0b62) (w 0x141c3ef81170ac6 0xb822b1c83f09c2 0xf9447088230eae 0x2b1e20a8bb093c7)) (q (w 0x21044f1c5b113c5 0x158c29b8adf942e 0x2b243bb4563907e 0xc0406f81e90ac6) (w 0x7a632388351076 0x2c2428e84a50f39 0x191c41a81e9103e 0x7a641d830101be))) (q (q (w 0x17622b1c92f0ba9 0x13843be479d93e2 0x207e31382e28efb 0x1f7a497cb5b05c1) (w 0x32c2114b219746 0x2cfe0fc8a02964f 0x20c25a8ca2d0c9d 0x2d5e1ab835d1316)) (q (w 0x2d8617189050c6d 0x179c2f1821f0ae2 0x4400587fa96e7 0x240964b75801e) (w 0x2e8e0e58986970b 0x1df44c185a305a5 0x14243ef8117169a 0x1f7c08b84e10ef2)))) (q (q (q (w 0x1de641f81e90a12 0xf5c418835d1339 0x7a406f83b707d2 0x2d5c25b477d907e) (w 0x7a417d80df107e 0x1de63bc877d0a6e 0x1df626384ef1701 0x1c4c3be81171701)) (q (w 0x1f0415e82df0da2 0xa823bcc8450ef2 0x2e023bec26501e2 0x20c42d8835d130a) (w 0x20fc1f483d71082 0x1624598499d83d2 0x1e7c11d82e096af 0xd7441883b10116))) (q (q (w 0x16c432987870db6 0x2eb612989249757 0x17a42d7821f125d 0x21025dec5890bc6) (w 0x1f7c2778bbd1756 0x2eae41f83570292 0x2ef45dfc5b11081 0x2eac5c084ef130a)) (q (w 0x37c41f8779133a 0x52c54887888ef3 0x2e063238834933b 0x108424047798ef2) (w 0xecc4a980f31757 0x147441883d70646 0x12025e0c8351612 0x191c5e04bc38652))))))) (q (q (q (q (q (q (w 0x37e06f81e90ef2 0x7a603b83110741 0x19423bcc40b06b1 0x189c16f4bc18f1a) (w 0x194c2d785e6978b 0x2d343c489bb043e 0x24064808786978f 0x1c5e4c3310765)) (q (w 0x2f361b98bcb80ae 0x19443a785f30989 0x1dec4c187150be7 0x1d3e08b890d169a) (w 0xc0406f84ff0c91 0x25fc3284bcf9076 0x2f4e30684ef17a3 0x1cea5eac60b0be9))) (q (q (w 0x198439e4bd78dba 0x1b743a64bd98b06 0x27dc594474d8b82 0x27de306853b1216) (w 0x298a5edc4130f09 0x1f0447888e1057a 0x285c42085370296 0x261a478c51d1062)) (q (w 0x249a2dec5bd0b76 0x4a43fd4a638a7e 0x2f7e26f8bdd8256 0x285c41e832314c5) (w 0x1474252883111e2 0xc0406f88351612 0x1ddc4228bcf1076 0x2f8656f8b0291e3)))) (q (q (q (w 0x29a616f825b14d1 0x38c07d8b89105a 0x14dc5f0841308fa 0x120c5db87c09713) (w 0x23c441f860d1712 0x37c42188450eee 0x23c65e7883b0602 0x2e5a59fcb3f0bc5)) (q (w 0xff423e4b898b12 0x2f8e277874e97c3 0x1944153860b0c81 0x13bc08b85f297cb) (w 0x2f9e3ab85da8be7 0x52c1fc4be985c6 0x20ec18084af0a6e 0x156a5f5c8f1179e))) (q (q (w 0x2ea429d8833061a 0x15c42c48443107a 0xb7c15386450c82 0x24343c786d10e66) (w 0x12bc418883f17d6 0x210c478883b0602 0x14dc41f8adf01be 0xc0447884af179e)) (q (w 0x67c2b54adf9076 0x14fc2c48b8f01f6 0x104c3c2847d16da 0x14740a5883507f2) (w 0x14dc06f88311606 0x2fae41d8301095e 0xb824bfc97f1621 0x278c41f4be797ce))))) (q (q (q (q (w 0x12bc50b88410a6e 0x2f3c4788adf17d6 0x782478c83b0602 0x278e21381e181a2) (w 0x178a56fc02b0901 0x20ec5ba4bcf8ae2 0x2fae545840e96eb 0x12ea5f6c1af0b05)) (q (w 0x91c5ba4bef85f6 0xc0c1fe8478848f 0x32c2134bf18986 0x17025f9c47f08f2) (w 0x15c454045c18e96 0x2fd62dc81648e97 0xe8a5fbc31f0ad1 0xc3e187846d002e))) (q (q (w 0xe6a145c28b0319 0x10425fcc37d06f2 0x2fe232846d017e 0x18d25fdc38b06e1) (w 0x1a3439c863117da 0xa24150882c97db 0xa9c07185f904a6 0x17d4062840c8513)) (q (w 0x1141b24bfd8bee 0x2f0a022c3a10736 0x107c3fd436581fa 0xe0c1bc85a69787) (w 0xa26144846897ff 0x1cf2600c0730cc1 0x2a2c5fe4c038cc6 0x15bc1a5856a9517)))) (q (q (q (w 0x2f3e5e7855a980b 0x2fba603c32908fd 0x1b441714bef85ea 0x302e06682a09813) (w 0x303611b82bb05b9 0x1192607c5af0bd5 0x18b43284c11861a 0x30562dd85d49827)) (q (w 0x14dc1f783e911e1 0xbdc18f8bf2982f 0x303e2b88c0e9833 0x162e17a858b0fb9) (w 0xc0260dc6630ec9 0x18fa281c5050a06 0xb7c32882a70c16 0x1c9c39086db1376))) (q (q (w 0x2ef65de83b70a52 0x74e345869d03a5 0x11fa34ec0f9180d 0xd2c56a4c0781f2) (w 0x2ef62c48bbc983b 0x11602286ef1389 0x13c427a8bd70b09 0x14a429581ad0682)) (q (w 0x27c44b985d50bb2 0x169a377c7911272 0x1c8c2944c1f8c96 0x51c3ef472389f2) (w 0x2f1c1e2879f09f2 0x30861e18841076e 0x6ac11782b50cc5 0x127c17082df0dce)))))) (q (q (q (q (q (w 0x1f7c0a3879f0f82 0x14ac27c84f109ea 0x25cc36d8c210a52 0x20bc41c89390caa) (w 0x67a610c8370ff2 0x308e2b585690062 0xa94151827904d1 0x309e07b819d184b)) (q (w 0x30a618f84ad08fd 0xa9c615c4830c81 0x1fea616c2df1222 0x30be5b6847d01e6) (w 0x51423f806f1771 0x6f412383f69773 0x18fa123c5e50bc6 0x164c1804c31854e))) (q (q (w 0x12b425383009867 0x30de2c78568986b 0x2e5a5fbc58f17ed 0x2b5261cc5690692) (w 0x16245cd8c3b889a 0x111c1c788ea987b 0xbdc2c98ad491d7 0x2f0e5e18478987f)) (q (w 0xc341cb8c1f17f9 0x17544204c1f974e 0x2b52620c5710b26 0x209a621c2f706a2) (w 0x15c42ea875b0db6 0x23c417d83eb15aa 0xedc41f85b11886 0x20ec60b85371082)))) (q (q (q (w 0x194a1f5cc210eee 0x24343bd87890ba2 0x31142d88c40988b 0x20fc56a8c3f1082) (w 0x23c4486875109c2 0x20d41f584ff0a02 0xfae41d87771842 0x31063c787610be9)) (q (w 0xf0418280390689 0x255c33186e70ae2 0x8bc11a82b509f6 0x1e2416f8bc7043e) (w 0x52c3ef879f133a 0x1fe441788390292 0x24e448686d106ea 0x20ec56484830a6a))) (q (q (w 0x1ddc25588330f82 0x19021a2cc2107d6 0x139c48943eb8582 0xf140a3879e933b) (w 0x210c3a787df133a 0x1d3e41b834509ce 0x23c24cec59116f1 0x2df25e3c2f705f6)) (q (w 0x1502622c3870712 0x2e52623c59902de 0x200c1e185b10bde 0x139c3bf835d1082) (w 0x2e5641f8843068a 0xc1c02385b70dbd 0x156c2d685a70622 0x2e542c4883d0a76))))) (q (q (q (q (w 0x1c5c3998741151e 0x1e3c5a684030816 0x20bc41c877f1272 0xd7442187770ff2) (w 0x15c41a284e7107e 0x16c412388408623 0x182c310864d0b5e 0x18f432282f705f6)) (q (w 0x20ec486877b15aa 0x139c41f8777072a 0x91e41b8311068a 0x1932188c4ef1641) (w 0x1754188877f0bde 0x243440187510ef6 0x91c1a2835d1086 0x162441f88410b62))) (q (q (w 0x1ddc41d8ad50ae2 0x20ca188c247178e 0x2f3c181830d17e6 0x1d0457785a70b5e) (w 0x1e3c5a688030e66 0x20ec188883d0a76 0x20fc1ae8843097a 0x91e1238bc7068a)) (q (w 0x3042188c4030ef1 0x149c41b4403880a 0x120c205c90d0e3e 0x100e3c984028ef3) (w 0x1f7c08a84eb0dbd 0x132c07383050292 0x1c5c187846908ca 0x1dfc49c86f90e1e)))) (q (q (q (w 0x1f04202883f06ba 0x2b2425583751066 0xd1412384830e9e 0x20bc41c883b1086) (w 0xfaa08ac7770ff2 0xd3c2c542478c3a 0x386070813c861f 0x16f21a2c3c30e39)) (q (w 0x52428843eb8aee 0x12f406f82f50a6e 0x37c2588351178e 0x2e043bb81151842) (w 0x16c441f44eb822a 0x182c486877b0c9a 0x37c25884eb0c7a 0x13ae3bb8c21022a))) (q (q (w 0x2bbc38ec5930fb9 0x2f1c41d84eb1082 0x308408a80df05ea 0xd4429b44eb8eee) (w 0x308408a80df0962 0xfc459d474f8eee 0xa9c48686d10a6e 0x13ac270874f0c8a)) (q (w 0x45461080df0962 0x12c460b474f8eee 0x1d3c420479381be 0x45427584e10f26) (w 0x15a208ac7771842 0x1243af44eb8646 0x1f741c58bde8093 0x1d3e41d85e31662))))))))) (q (q (q (q (q (q (q (q (w 0x1d7e1d6834916ed 0x1e4e26183fd185d 0xc0c41e853b0ab5 0x2c861d6898b151f) (w 0xff45d88a8f08f1 0x20fc59083571646 0x1ccc2b881151062 0x1ab2547c8430f1e)) (q (w 0x11fa11ec23d0d12 0x2f02356c3251252 0x24a6547863d0c16 0x244a547c4430601) (w 0x20dc3bc8929076e 0x16542c481a09253 0x2e065b189109677 0x24a641b89291066))) (q (q (w 0x1ccc1b38b5f1641 0x1e3c18085710e3e 0x14fc5fb84eb121a 0x20cc5d88413107e) (w 0x45441888431076 0x20d43bc88371702 0x1f745df4b959252 0x2b5430582fb0c9a)) (q (w 0x2efe41f883b0c7a 0x156c1b683031785 0x2c86356853b1642 0x20fc5908571177d) (w 0x1ccc29483b71086 0x24343c7871f0ef6 0x20d408a88311066 0x24a45ca883d1702)))) (q (q (q (w 0x190a3bcc779106e 0xc5a321c60b054e 0xc5e2348465003e 0x24a617b831917e5) (w 0x1942590c6ad0ff5 0x3d459a496992d2 0x2d4e5a989109703 0x198a375c68d0dd5)) (q (w 0x20da5cac231046e 0x1de44228b5396a6 0x1abe13786ae8ef3 0x1d8e36e87630c31) (w 0x18625dfc06f0761 0xd2c1d64bc39836 0x108407a847c979f 0x2fde1c585e297bf))) (q (q (w 0x30461b480910761 0x13aa60bc3d91499 0x16245cd8bb10c02 0x190414b86088c03) (w 0x306e20a861b08fa 0x2c861ec8c111641 0x1c7618083df0e39 0x11f255dc3df1575)) (q (w 0x304438e4c218842 0x20ec5ef8c1b0ff6 0x1ab442286010372 0x30be08a88310906) (w 0x1e4c210859f11dd 0x191c41a8c111642 0x194c2d785e30ae2 0x24e438b890d0ef6))))) (q (q (q (q (w 0x180441e878f0e66 0x20c44228483107e 0x324133459f822a 0x1e4e23e86410c12) (w 0x167c38e84150c36 0x18040dc883b185e 0x45441888450906 0x186c60d87928b3f)) (q (w 0x167c1ec871d082a 0x20c441d86010372 0x2dc42418845022a 0x206c3bc88370816) (w 0x262c37b83b28817 0xbec259459f8646 0xe2c3ac44b385ea 0x1bde5fb87dc8c03))) (q (q (w 0x2ddc300c6011581 0x1ca41a587dc8eb3 0x1de61ef82f50c8e 0x2b4a205cb530815) (w 0x247c31b47938712 0x16a45a0804891df 0x1e44401874113e2 0x20bc41c853b169a)) (q (w 0x20fc42085b1022a 0x200e2b887dc8093 0xec418183670ab6 0xeac26f491f8766) (w 0xcfc5f64b218902 0x1da42958b538c62 0x107c5904b718e3e 0x29a25fbc95301e6)))) (q (q (q (w 0x38c07d882d161a 0x2fde0918bf7028a 0xf4c49d848d0ddd 0x1242d8890d0e3e) (w 0x20fc41788391082 0xedc1fe874e8093 0x1c7c387852b08ca 0xc9c2c4890d1272)) (q (w 0x14fc2c485690606 0x20cc0a3879f0092 0x138427c87df17ee 0x210c41a81151062) (w 0x102c27384f109ea 0xeac0a246ef906e 0xff4071874f89be 0xa242b4846d1277))) (q (q (w 0x2fb431a85710676 0x155c41788390c62 0x12e431184528513 0x3c406e80d304c2) (w 0xd9c4a9819f0602 0xecc2c6802909ae 0x20ec2b4856f075a 0x3762c5853f0246)) (q (w 0xc0c236893b08c9 0x25cc29583b701ba 0x26c43c582890ee6 0x1bbc422860d16e2) (w 0x14fc41788390aae 0x51c3cf80490b9a 0x1f7c5fb88330246 0x45441884e109f2)))))) (q (q (q (q (q (w 0x13c427a8843106a 0x37641b840b09ce 0xd5c144c1d10b59 0xc0c18983ad0cc2) (w 0x6a4145868088a7 0x156c2368ba7003a 0x1cec05c84530ac2 0x1b9c36e89530d32)) (q (w 0x14ac1db83cf123e 0x1c7c38787410e66 0x243449c8b4d0f1e 0x20e406e883d0a76) (w 0x173441f87f9105e 0x20cc0a3879f0092 0x138427c87df17ee 0x210c41a81151062))) (q (q (w 0x102c27384f109ea 0x2fdc4198b63106e 0x210c08a883109c2 0x13e43ef84e7106a) (w 0x20d432388370816 0x12641b840b09ce 0x109a06ec08b0765 0x32c5d8428b887e)) (q (w 0x2cd2205c32308fe 0x249a229c0cf018e 0xec225cc56906a6 0xc6c61b46238116) (w 0x1bbe09489528d33 0xb8a3b9c1b5033d 0x1b4429586370ba6 0x1e3c48689731206)))) (q (q (q (w 0x1014234493b9272 0x2dc6202846496c7 0x11e25f6c60d1355 0x2fb25fbc3190842) (w 0x24345074c11857a 0x306e0a48048941f 0x306c3ef8be31069 0x19ae33582d297c7)) (q (w 0xec423886ef09bd 0x2b0c2808367075a 0x20c40248bc71342 0xeb2377c83b022a) (w 0x52c4134c2f89a6 0x210402486550db6 0x23c41a987dc904f 0x30de41d8bc71342))) (q (q (w 0x170c05781b50491 0x16242f185e90ad6 0x14fc25b83670762 0x209c61b82f50d0e) (w 0x1245e389a10dde 0x17b441d81151062 0x50c56546ef97c6 0x268418c83b3075a)) (q (w 0x20ec08a8831178e 0x209e024850111e2 0x268429b84e11035 0x454418883b178e) (w 0x30ba40dc6ef0092 0x20ec61f4acb8636 0x11643184c378bda 0x1d84481855b0bea))))) (q (q (q (q (w 0x15c429d878f0e66 0x20fc2c58b31107a 0x20cc61b88450c1a 0x1404478881b104e) (w 0x26845f186ef0a6e 0x4544188049178e 0x12c43bb44599076 0x2f1c4d085110a6e)) (q (w 0x306c41d81151062 0x116442180df05ea 0x116442186470092 0x45608b84c48093) (w 0x116618083930bc5 0x2b52377c5890ad1 0x11242a047778c8e 0x185c30a85bc9037))) (q (q (w 0x2f8e21f84ba904f 0x56260dc44509bd 0x11fa61bc02d0196 0x139c4e44c49864a) (w 0x217425087c29897 0xe0421b8272989b 0x4dc09a81ab03ca 0x9ce08f87fe83cb)) (q (w 0xb821c0c2bd10b9 0xed221bc4e712ee 0x2b1419284d989b2 0x11fc21f892c92ef) (w 0x9ca627cac5064a 0x1d5c55442738242 0x314e15b82de98a3 0x315616f82750ca1)))) (q (q (q (w 0x315e11082250cb9 0xc024b0c96105c1 0x14dc283c5090a0e 0x272627489c88a13) (w 0x59262cc2b505bd 0x1ffa62dc221044a 0x31764298011001e 0x1dca62fc3c50f41)) (q (w 0x31723b9c0290426 0x91410c4c5d8016 0x318e120821898c3 0x31962b486470a7d) (w 0x108a633c0930769 0x68c10e4c69887e 0x111c5574c6b94e2 0x86c51c821c955f))) (q (q (w 0x25a6306896898db 0x86a637c1d9042d 0x26c1d94c71848a 0x2c9e21f8b2698e7) (w 0x2d8262ec85318b9 0x31d61158b618ae6 0x15cc31b89170abd 0x6ec0d14917857a)) (q (w 0x31e600680fe98ef 0x317a63dc3931581 0x25b6416896d0112 0x295262fc11713f5) (w 0x18f252ac91b0ef6 0x311c56c4c3b9876 0x282c2ea4c4795aa 0x288e51185f49417))))))) (q (q (q (q (q (q (w 0x31f623c8c3708fd 0x27aa63fc25b051d 0x2832640c16d0482 0x1a92641c60d0566) (w 0x182c35e863d0e6a 0x1942352ca0d051e 0x178410c4a0d89c2 0x157410185a8990b)) (q (w 0x27c439a8a6d0bae 0x32261578a08990f 0xa3407482ab1439 0x29243e6825b0526) (w 0x8cc2b5817b0332 0x2aa41b085710472 0x1bd44f8839d0baa 0x1e1c3bd87830d82))) (q (q (w 0x21941e385b11532 0x266c03788111156 0xc0c05c80890f56 0x2c5452384e1065e) (w 0x4a426f86470a7e 0x3cc23e84810692 0x2540478a77083e 0x26c50c82010c4a)) (q (w 0x22cc5ab84ba8467 0x137c55b84470466 0xd2419788ad0252 0x107c079848108fa) (w 0x26c50c808f14ee 0x8ce04a82010c4a 0x8e62f4895707ed 0x12ea155c38707ed)))) (q (q (q (w 0x224155832f1766 0xd241b8838b05f6 0x107c079847d0902 0x804312809514ee) (w 0x8cc047809b1432 0x1d4411d8aa88557 0x22cc1e3839d0dea 0x8cc1ab8b150556)) (q (w 0x3cc20f84810606 0x189453b87ab1432 0x266c04480950136 0x8ce100806f011e) (w 0x31b2155c0f31579 0x4ac53b86259566 0x8cc52f8a190556 0x29aa3c1ca1909b6))) (q (q (w 0x1f340718a6b855e 0x28643238a4704b6 0x51452f80fb1492 0x26b23c1c2330f06) (w 0xa2c23f49ad855e 0x322e064815c957b 0xcc410d819901fd 0x27044ee4c8d868e)) (q (w 0x17842b5817b0332 0x87c05a89f51736 0xcc453c843f191a 0x38c1198477084a) (w 0x53a4eec53f068e 0x320c45b4c8f816a 0x31dc12d853b0c7a 0xc8c3e6884f115e))))) (q (q (q (q (w 0x323c10d8c8d01f6 0x23ac2818513089a 0x22d44ee84df071e 0x2ae41a386471162) (w 0x204c1b6812b15c2 0x38c3c18233115a 0x32360168c6c93bb 0x17846324c91800e)) (q (w 0x28e405a8c6b13ea 0x274c1494c938766 0x71432388b504b6 0x213c0718c930432) (w 0x34636817b01e2 0x8cc3c18c9113ba 0x68c0b681d893a7 0x3192649cc6d18d6))) (q (q (w 0xecc4e9830106a2 0x3c46498367115a 0x1e0c64889dd001a 0x20ac10c49d38466) (w 0x22cc2d885ab038a 0x26a453686d10fba 0x22d412d82930d7a 0x274c2b383a50c8e)) (q (w 0x22c4636817b1926 0x34071835706ce 0x32444ee80f1109e 0x1d724e9c2330f06) (w 0x96c61d88b7137e 0xcc463688b50ace 0x137c1a3864711d6 0x213c4e98ae11572)))) (q (q (q (w 0x31c06580f11116 0x32444ee800d01e6 0x1d763c18233115a 0x31b401884dd15c1) (w 0x4ac094881313a7 0x1e0c119875d028a 0x31ac02c8c928ebb 0x2b844ff83b293bb)) (q (w 0x23fe47f814e93ff 0x298445983e7029d 0x14ec2b0872f0ed2 0x112445b8609116a) (w 0xe9447f8301186a 0xc64181817b115a 0x24f43c183231506 0x319624182a70eba))) (q (q (w 0x53c008823f016d 0xbec1c684bb0582 0x9463283b106e6 0x33c0c882a108fa) (w 0x6e44ee811f019a 0xc94191831902b2 0x24f43c188ad13fe 0x22c411981450eba)) (q (w 0x164647821898cb 0x1e0c63281211672 0x31b2632c233028a 0x319464ac21d00b2) (w 0xeca632c233028a 0x2b145708c979256 0x16e43274ac5864a 0x182432e860b1933)))))) (q (q (q (q (q (w 0x95412c88b50cae 0x60c0c5825304b6 0x26a44dd8291051e 0xabc17186d10da6) (w 0xc8c23b8a830372 0x87c02e88b115c2 0x22ac432821b043a 0x213c3e680e31022)) (q (w 0x3cc409804101f6 0x3194648875d127a 0xb7a119c2330f06 0x1e0e14889a90da2) (w 0x32760718c9b855e 0x24f407d884f0f9a 0x8cc0bd8c650eba 0x1d7620f8aa28467))) (q (q (w 0x2aca632c2af0f8d 0x5140038c6d09b6 0x25428b887501f2 0x327e11985191432) (w 0x51407189ad0f8d 0x874403821f00b2 0x146443a82ab0436 0x327c50c82330a2e)) (q (w 0x328e11d8be69943 0x2ecc2b8888307a6 0x2fb429f8a4b0ad6 0xabc1b883870716) (w 0x53c28187c709be 0x286424187a5148e 0xd24197851910fa 0x29dc20f848108fa)))) (q (q (q (w 0x23c04481410286 0x146443a825b1942 0x327c50c82330a2e 0x328650c8647148e) (w 0x2864095812914ed 0x329e62882e0994b 0x32ae1e98ca98476 0x2c5465582391105)) (q (w 0xd243d2832f0ace 0x120423e80890426 0x564079841f0556 0x8cc28b851910ea) (w 0x8e664f8ca11432 0x5140718c9b0f8d 0x32840bd8239011e 0x8cc28c8c9f194a))) (q (q (w 0x327e1b884de8473 0x18ec25d82fb088e 0xcbc0cc82a30ad6 0x107c240847d0692) (w 0x5140478095139a 0x21d411c8a4901f6 0x14fc11985170a32 0x31b225dca190c8e)) (q (w 0x4ac0a08ca5032e 0x8e650c82391492 0x12ea650c1990545 0xe3c26f42398472) (w 0x17844fa83fb084a 0x86c29f80b50ad6 0xd1c19881990c8e 0x25ac1b68ae11572))))) (q (q (q (q (w 0x145c07d80f101ee 0x8e404d81450466 0x26c0068b650977 0x96c4d64b658472) (w 0x140c46287d110a6 0x191c23b84df029e 0x86c10f80b516ca 0x12ec04d814501c6)) (q (w 0xdb45708ab9068e 0x29043c14b658472 0x216415e876c8f07 0x313442b87c310aa) (w 0x30ec2f2878310ba 0x75410881710b96 0x31ac63b81a309be 0x191c191847708ea))) (q (q (w 0xedc04d814501c6 0x5ec1b68ae11572 0x8cc0068b6501fe 0x12ec11c809b028a) (w 0x2d9612d8a6a8edb 0x1f2425d884b01c6 0x225c11c809b028a 0x12ee32382330a2e)) (q (w 0x32ae0ad81590439 0x26c3b684bb0556 0x26c0a28c910472 0x274c65544bb8472) (w 0x26c25d812b0252 0x3e456244bb8472 0x2dc0a7476d8136 0x28e4150838d007a)))) (q (q (q (w 0xf61d28c9306e6 0x4448b82c113ad 0x1f2c122823f114a 0x8640bd82a1029e) (w 0xf410e8a7118d6 0x120423e83030906 0x47c06680cf1506 0x51402d880f08a6)) (q (w 0x145c444876d0136 0x8cc28a84bb113e 0xf9c452403d8472 0xc0c55c814f122e) (w 0x47c01e8ae1128e 0x514067847d0906 0x145c44482390136 0x12ec11985150f96))) (q (q (w 0x5ec47f8c3513ae 0x334067847d054a 0xf44078145023e 0x227c28b88890eda) (w 0x26c11985150976 0x2b8419189dd0472 0x51444f876d007a 0x12ec44482390136)) (q (w 0x8fe11985170a2a 0x16410c8121191d 0xf455c8145047e 0x2b8201ec2390136) (w 0x6dc02e81a30646 0x8fe04d821b0432 0xec4191805d18d5 0x2fd432748ff8766)))))))) (q (q (q (q (q (q (q (w 0x182c0c1818b0cbe 0x26a44dd86090522 0x96436886d3114e 0xb8c129825504b6) (w 0x203444e82af135a 0x21343e580e310c6 0x6e44518a830082 0x31ac02e8ae108ee)) (q (w 0x3cc407809b01f6 0xf411c889f0eda 0x145c28a84bb1112 0x26ba48bc21f0466) (w 0x28e60bd89d3855e 0xc8c570805d043a 0x38c04d821f122e 0x203c07d884d0f96))) (q (q (w 0x22243b6803d01e6 0x145425d889f0a2e 0x1f2a48bc2390466 0x86c0bd884d193a) (w 0x3ec11c89170136 0x145425d8889007a 0x203a01ec2330a2e 0x67a119c0f901e6)) (q (w 0x67e2b4856f0376 0x8a445283e70f51 0x28ec16942398456 0x245e0e688b08977) (w 0x8a445983e70f55 0x14e42d64ac58456 0x27e604b89f897eb 0x204a647c0ed1935)))) (q (q (q (w 0xa945244c9186da 0xb3a649c25304b6 0x3cc3df4a3b9476 0xc8c2b74c9d8f92) (w 0x32be15787be995b 0x1bc2658c323033d 0x1b2439a85610a76 0x28ac2b04cb385a2)) (q (w 0x61c12d8cb29457 0x136626c84809967 0xc0c1918cb30dc1 0x1ffc32386e309b2) (w 0x4ac0948bdd139a 0x9a415044d9821a 0x30940d0816f036e 0x264411c820897bb))) (q (q (w 0x145401e88350d92 0x43445181cd13f6 0x8e601e8515106a 0x2ce41da8947030e) (w 0x145441a805b08aa 0x251e01e813f09b2 0xa8c12982a71429 0x2ce411c817b054a)) (q (w 0x13644a3884d021a 0x271c28a803d027e 0x8e601e813f09b2 0x251e01e822b106d) (w 0xf441b810d0cc9 0x22c411c88b3128e 0x13bc5b346658472 0x293c4274a1598be))))) (q (q (q (q (w 0x4fc08688b517ba 0x28725b3c03d106e 0x157c659c18902fe 0x4d406c80d70f2a) (w 0x22dc3e687350d0a 0x1b2436585b90b6e 0x11f462f8a15094e 0x22c45b3841513e6)) (q (w 0xed44ae83030856 0x2ab454186651672 0x204441b889b0fd6 0x16c11c88651156) (w 0x4344e380410242 0xf409f84d9134e 0x182c52d8c5e8473 0x6e445a860913e6))) (q (q (w 0xf441b8a83149e 0x213c45887eb1136 0xc0c01e8aab021a 0x27ea332c13f0902) (w 0x229c304860b14aa 0x21345428a4f0372 0x199428a88350fd2 0x2a0c55584810606)) (q (w 0x114c08f80cd019e 0x43401e84d90472 0x269c6274239827e 0x17d2229c13f0472) (w 0x25dc22944d98a76 0xeba11cc13f0472 0x8e40a2445386ae 0x182c5a885d68ccb)))) (q (q (q (w 0x25de32286410ae2 0x213c0c38947135d 0xf441b82391296 0x213c3e682af01c6) (w 0x8e40a282391296 0x1f2c0c389d2942b 0x145401e88350456 0x8e40a280e3142a)) (q (w 0xb94375831494ab 0x61c11589d2862b 0x29ac12d88428dd7 0x38c01e86eb0c8e) (w 0x26ec54c87d494b7 0x1f0411582e10da6 0x1fea52dc03d14b6 0x1b0c1b687bf0dd6))) (q (q (w 0x38c01e8a5b09c2 0x8e40a280f901e6 0xe3c1fd4a5594aa 0x128415e895a94b7) (w 0x13842d88b5c950b 0xed423a897696a3 0x2a1442e8b51054e 0x21341b686c30456)) (q (w 0x1f0c42b85b10a2a 0x285407980f90ffe 0x252c52a803d105a 0x25de11c81450472) (w 0x1ea250aca210bf1 0x1f2a52ac7ab0a2a 0x20d2542c7cd0a2a 0xa3241bc8370a2a)))))) (q (q (q (q (q (w 0x13ac45c4b5184b6 0x57a5b3c54f0aa2 0xc8c556819f06da 0x8ac157866e996b) (w 0x1f4c41e885501c6 0xf44a58cb50c8e 0x25dc0a282ab01f2 0x8ac5dd466f8472)) (q (w 0x16b43a486db1777 0x14e45428357039a 0x252c07c819f150e 0x2ab401e83230472) (w 0x32de4bb866f1506 0x32e642785151099 0x2cd241bc03d106d 0x32e441b8cb71256))) (q (q (w 0x2a0c1918aad0766 0x252c4bb8b670cde 0x325c59a466f8472 0x2292495c323155a) (w 0x8224bbc8b30a2a 0x145445446a18d42 0x25445264c97937e 0xda41d849518766)) (q (w 0xc644ae8301149b 0x28724a8c9510646 0xa4265bc2eb0a8e 0x157c39b86c1055e) (w 0xc0c1918a83030e 0x20dc11c894b1972 0x15c43328a8501c6 0x11e420a86489977)))) (q (q (q (w 0x3cc4e389511976 0x19bc4bb866501f2 0x191464b4cbb934e 0x22da64bc2a70566) (w 0x82265ec8a90a2a 0x73452a8cbf8452 0x20dc54387dd07ce 0x330e191856c9983)) (q (w 0x20dc0bd81871506 0x264417d8cc0998b 0x38c66282910d7a 0x32e45428cbb192e) (w 0x3cc4e389a712a2 0x19bc4bb866501f2 0x82264bc2391296 0x4240e68a510146))) (q (q (w 0x1af435f89910cf6 0x38c41b81870522 0x129c65e82b30906 0x32e454289a712a2) (w 0x271c54382391296 0xf9c52a80f901e6 0x199464b84750766 0x3312051c66f12ee)) (q (w 0x240c14886370ae2 0x16b43a487430d82 0x2a0c6588539039a 0xacc1ab8a870146) (w 0x120c23a8cbd076a 0xf44a88c97094e 0x8e44a58cb9134e 0x38c3378977106e))))) (q (q (q (q (w 0x3e407989c7150a 0x326c3eb40a38cca 0xb3a253c0e30cde 0x291429d825b1456) (w 0x2832332c8d711ba 0x26ec29688b50c1a 0xa4435f86b912e6 0x234233dc4e10566)) (q (w 0x96c16746658cca 0x20f446588cf039a 0x1ae439a89830abe 0xa9c2b882910d7a) (w 0x199633286410c7a 0x1a9632082a70d49 0x113401e867b0cc9 0x19ee1db830312ba))) (q (q (w 0x75c289813b00bd 0x4ee01e817505fe 0x14ec332860d12e1 0x19ec3e987d90faa) (w 0x3e465a80e3094e 0x191c01e894b01e6 0x113423a830309c2 0xc641d8838f0602)) (q (w 0x8e405186c3076a 0x30412b8a1c894f 0xb3c111822700ea 0x19b4104820f13f6) (w 0x1e842b087370d56 0x216c1f381cd0a76 0x20b442c885510ae 0x129c3fe884710a2)))) (q (q (q (w 0x252c07980f9196a 0x4ec02083030c8e 0xf433783b1071e 0xed405182390d86) (w 0x95c2dc8a1c8447 0x27ec16785a90182 0x1cdc398866d0e82 0x25a42964227839a)) (q (w 0x156c2b88c3b10ba 0x6240bf853b044e 0x21543e1885710b6 0x213c4238851105a) (w 0x5fe0a884e1007a 0x96c64186a51089 0x1f0441f88430a76 0x23cc4684189830e))) (q (q (w 0x25cc4bd852d051e 0x96c16786cb0d8e 0x1f4c46588cf039a 0xf40c488af107a) (w 0xc04226822302fe 0x32d407180410276 0xf44a580f301f2 0xc6418184e10c8e)) (q (w 0xe3c1db83b508ea 0x8e405186c30762 0x1b840c384a68277 0x4ec3fd87ff102e) (w 0x28c07980f9196a 0x4ee01e82391296 0x96c2d68a750525 0x1b8c0e681870a76))))))) (q (q (q (q (q (q (w 0x1fec3ff86f10dc2 0x191c09d835706da 0x38c07980f9196a 0xf411c80a31296) (w 0x154c2f188c08147 0x28c0a2413b8aa2 0x146445640a38472 0xd2c23f417f90fa)) (q (w 0x2acc612418986a6 0x290a111c64709b6 0x88c6524227838a 0x88e0518a19028a) (w 0xc0c1948a4f1511 0x136c58a8a470902 0xf458b8a190c8e 0x88c5248ca5021a))) (q (q (w 0x286415580a3028a 0x14643e642238146 0x146444142398f8e 0x2d9452344a79166) (w 0x292411c8a190c8e 0x28c11180e301f6 0x18ec55b85ea8147 0x137c253847d1496)) (q (w 0x16c41fe860d0546 0x87c0bd83570b5e 0x16b42d485fb0bee 0x29b43b0820b041e) (w 0xb3c36486c71322 0x28c0a1814100de 0x2c5c0e6817f1432 0xa4555417f807a)))) (q (q (q (w 0xf40bf82531926 0x2a2429d80a30286 0x294412d8a3a82ff 0x1bc0e6817f1492) (w 0x2a2401e8b170146 0x11f40158aa082ff 0x5fc52342238902 0x50c111841d162a)) (q (w 0x30920bfca190146 0x83a289cbdd0052 0xac2b7452d9476 0x14643d246658052) (w 0x8a4170466f8f56 0x2c5c040866f0cf7 0x242449f46a5807a 0x19bc11486a50da2))) (q (q (w 0xf458b806f0102 0x14fa337cb150146 0xac3328481083a 0x16246088a4a8d4b) (w 0x120c3238a470bd2 0x8e453b841f08fa 0x1a9404e80b1015e 0x5fc0a1803d0cde)) (q (w 0x289a0bfc0a31432 0x1bc58a81cd0456 0x129c01e8b170146 0x734514417f82fe) (w 0x4c4a986f10473 0x25c045809100de 0x22f2253c0a302fe 0x140c41d87af0472))))) (q (q (q (q (w 0x2c842408319029e 0x504037803d083e 0x28c0bf808b0286 0x99455544a7894e) (w 0x20dc03782388cdf 0x28c0bf808b14aa 0x14fa051c4a7150e 0x8e4469417f8c06)) (q (w 0xb82253c7b51082 0xf44cf46a58da2 0x3c44b5403d8146 0x1c63c46bf81ee) (w 0x1cde35f81448d87 0x16a43a1c5f10c9d 0x246c39f89bb059e 0x16c417086d10da6))) (q (q (w 0x53a3a4c647112e 0x1f408e809f025e 0x196c00286710cfa 0xb3c00c80430182) (w 0x246c03ec20905a6 0x265c17086d11212 0x202401e893d097a 0x1d2232dc0a310c2)) (q (w 0x145c1158893039a 0x19c601e80a3127a 0x12f44cb807d0415 0x219401e80a3127a) (w 0x1b4448d89091022 0x1f6338894705c2 0xa8c14f80f71915 0x1fee06c810a8e93)))) (q (q (q (w 0x19c401e891700f9 0x19c629f856e80fb 0x28c44a85171165 0xc7453d407d80fa) (w 0x1f741a583b2863b 0x16242b5483787be 0x61c4df88af128f 0x3b4149828f02f6)) (q (w 0x191c29f888b00fa 0x245c16786c712f6 0x1b1e051893d007a 0x18fc32284490969) (w 0x28c52f85890d32 0x2b1448f495180fa 0x1bc4c887350412 0x5ec16786670d92))) (q (q (w 0x1f415082a304a6 0xf448b888b14be 0x191c45a88b10a76 0xcc2333c0a3127a) (w 0xdb41d883b507be 0x50c07b80f11026 0x1f44a888af0cce 0x24f4323853f14be)) (q (w 0x1b1c3e643df8146 0x24f432388b504b6 0x19f408e46678146 0x1c403a812f000a) (w 0x1eac097c14f1452 0x290c4088865097a 0x1b4448d82cf04ba 0x22d401e891705be)))))) (w 0x19f6051893d0c8e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(17,13423141001),(18,13356040329),(30,15033163822),(34,3724368744495445259213762556098501381221564482),(36,11677712430),(62,16107962463),(81,15034146911),(95,6937420966373282454330931436748870),(110,114363102445713),(111,1094498417932353582),(112,544757697290793402271590924428),(138,12765570287955625000989),(151,37221304771809726363422849761817018385),(157,15369633904),(172,91819019944070),(173,94018043199622),(174,98416089710726),(175,124804368777350),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,99515601338502),(188,194621209362531),(191,1859795),(196,128107534688406),(198,10846928735012546469894),(199,10847144912192706764806),(207,8523413684433464967302),(208,1035923583082487942),(209,1035927981128999046),(217,127243279689435022388150280),(220,1884387),(224,1121528813870252208),(233,2150183021712667094620374800023562),(235,11678351531),(236,11544125578),(237,11678343306),(240,1035943925054292115),(242,3166841946426044148032764345832170247262806042),(244,100949106390483070995275783),(245,15385070972624821370892),(273,8486470663288824971407),(275,11476074522),(281,981902926401323098),(284,58827026341902),(286,2271877479334687806636249575604240),(287,532376785629993634439898423430),(291,1121529912375042229),(294,131953275027600),(295,1693419988063158328),(303,11289920813158069854226),(307,101717040849042),(308,133052988022930),(309,133053122240658),(313,819741454247182390),(315,15385107005820423782420),(317,101716839293074),(324,1630361895557480459),(325,1089990971155439762),(341,120410952851598),(351,84629271881429188815798289),(355,16644513974),(356,175925618925585),(362,51680402292762),(377,14794739153262386675778),(391,132506655072457),(392,2332724719933924086383570313297926),(394,247614002861602096447494873094),(395,6937391252185562137352696987500616),(398,1085481323139809415),(418,13577312603838975057999),(422,3579064714900986707990),(428,2028466290842674116885172300431366),(431,127007620407462),(433,12175256455500821782538),(434,1040449725516931207),(448,1116992766971658265),(450,828762948898046099),(493,1026937277300465809),(495,9187487456191239159903),(496,126451958202425),(501,18777556483107276516354576104372469794),(511,2028466291749516060052333485178886),(513,34760417766588171598618703),(515,132505111232617),(517,1040450275608486035),(518,12470404365078758055954),(519,12470512451469814947858),(520,12470512453668838203410),(539,436900847009005616),(542,126034796753829742013726740),(553,936862535235256395),(556,72846340947973834312122568),(579,122408203798455938494070850),(584,114363102478407),(595,1080959577745129486),(601,1117015867454570701),(604,74962256293719262833090758),(605,20334329882),(620,13651113095330943262802),(629,1044962122311327951),(641,1026942225773822109),(643,1026944424931295389),(644,8412728726288929980573),(646,123160135155868),(647,1094495120471548054),(649,73148498413213370851410063),(656,15052975561944064507982),(662,225205822710661134),(670,194620672491619),(671,1982691),(672,134706416484532),(673,136355079839911),(689,508966138500857936),(705,13282160193960348811304),(706,13282196222757367775272),(707,13282196226605859799080),(709,132506654998729),(716,1080992019110232232),(717,1117020816129196200),(718,1117024664621220008),(719,8523377664984039940300),(734,2292182186367447838471540521107490),(736,14610325769466728251436),(738,16108069068),(739,16108069036),(740,131957301805228),(741,130307430523052),(750,9187577559523492823249),(761,114860719424482289828716573),(768,74962293182703809416749256),(780,13724918087124272185396),(785,114363102478481),(786,7933045803833653018759),(787,2629726),(801,1121523865060548665),(810,3539038),(811,14351864145614343323654),(812,8486466158039661658246),(813,8264569234268700885007),(814,14315123789751604543522),(815,14942159955973048975366),(816,15089733908562725388294),(817,15089887040847405711394),(818,127008760782983),(819,123151745540151),(820,1026944424931451080),(821,23287119898),(822,3547451),(823,73450729868117028145094790),(824,133056410730662),(825,3350799),(826,3481873),(827,3186967),(828,3449113),(829,21475221521),(830,1008885487811420216),(831,3318043),(832,544998783139381304),(833,3416349),(834,3514653),(835,69521315265630145689002184),(836,14499591230488700059682),(837,14647165183078376472610),(838,14499591248083033849922),(839,3187043),(840,9187573042176412975271),(841,3186983),(844,1121523315976560841),(845,3187015),(846,127008090284167),(847,3285323),(848,1445681871819456550),(849,995415928669397142),(850,3375152),(851,423364756406321166),(852,2744623),(853,3547439),(854,972895730972352647),(855,282280554205729115229634494482),(857,3350835),(858,3318099),(859,1035947775424774239),(861,34760565169384181473787918),(863,963870935705796694),(864,3547447),(865,117659959222411),(866,6308642842),(870,25503309916),(871,80273610948675),(877,3547457),(878,14942313105852063088706),(879,2028448957264014187361744988487686),(880,1035908187906162790),(881,1089951383434608754),(882,1080944184179867760),(883,15052993570294320398402),(884,702641815480746012),(885,4169428061659701911574),(886,1116972981198831736),(887,1121528813870399686),(888,80273610948714),(890,3383631),(891,132506722107595),(892,3514703),(895,3187027),(897,64685206127272410331078795),(899,826976288808761382545797021775),(900,2810177),(902,3449175),(903,3514711),(905,3383643),(906,3416411),(907,3514715),(909,8412526043962317013138),(910,9187564041576107335884),(913,486442092378849309),(914,27985346668),(916,981899081869263046),(919,3383655),(921,3449191),(922,3481959),(923,7896030706951422820438),(927,3383659),(928,3416427),(929,1711431087567953971),(930,136903694131305),(932,101167352037514),(933,132505110683753),(934,2271899778577775247328590166507564),(935,66499000698578623949652118),(938,7785513054),(939,3023169),(940,614091105752709610040880390344),(942,69521315270132641979064454),(943,8486479672687237652682),(944,3449203),(945,2434178864865468816033824912195636),(947,74962293182703809416757448),(949,14056963983500848717912),(950,1026938926433427591),(951,1085489020191482032),(953,100067437764751),(955,9187523509179930837204),(956,133606837706953),(958,133603012305043),(959,3948026620722459328591),(961,136343133143062),(962,8486475169637500305608),(964,770096),(965,3383667),(966,3121246),(967,3440734),(968,3473502),(969,1026942225236975816),(970,20106703344301110340738612848971055138),(974,1914091971287842864),(991,80273610948632),(1006,132506722107596),(1021,84628054252211733247762440),(1023,819735405792378934),(1025,132505111461993),(1027,927821796849270862),(1029,963869287847886934),(1031,981864992377716826),(1033,1008886590141939808),(1035,125903880405126),(1037,134706416525492),(1039,6308692016),(1041,111229477380745186622972012),(1043,2454461274167221145002836253540386),(1045,2621617),(1051,1085481323341619342),(1135,1094495120471548102),(1136,95667176218673),(1137,12322934001327489499206),(1138,196819561537603),(1139,131949516423225),(1140,196819561537571),(1141,125359158403281),(1142,113813011112078),(1143,544992735825428536),(1144,1013422079767593006),(1145,136905573990457),(1146,9150621011627119288416),(1147,1117019166458298457),(1148,8486047271590759768153),(1149,13208413754460270542886),(1150,1117024664016519257),(1151,532377088673105276788441964678),(1152,25568935984),(1153,3449209),(1154,3088705),(1155,175929444204561),(1156,3383599),(1157,13872496542763753201752),(1158,3383390),(1159,1360145914492403726),(1160,53332622934104),(1161,53332622934096),(1162,53332622901328),(1163,123151745146923),(1164,36574286196931022469922886),(1165,3383611),(1166,1914086473058533414),(1167,886437913989574825051809439842),(1168,4464634545523806421080),(1169,963836847221055574),(1170,100617260548153),(1171,74962256293719262832951494),(1172,8929206035155875651785),(1173,8523422700980246069390),(1174,8412692695292820635790),(1175,7248511024),(1176,508963938806399024),(1177,1661854653933240358),(1178,1008872843427651671),(1179,8855419025868775497821),(1180,3506270),(1181,4464621025928227258424),(1182,123159933796447),(1183,1360145914559586318),(1184,111225640025567413313937456),(1185,124523824041332733221929008),(1186,7637848342013284106256),(1187,1121528813870399654),(1188,1013423728900579470),(1189,118209782169742),(1190,1396182408629731366),(1191,136355885252793),(1194,252227970566275110),(1195,132506722082992),(1196,118211527385238),(1197,36574175489444981777039408),(1198,72846267160992591470190726),(1199,70125741106289679358845018),(1200,3221569562),(1201,21542354986),(1202,1121528814205984944),(1203,1044962122311065775),(1205,963850593868234838),(1206,6715258910908740976686),(1207,6715272446999947296814),(1209,3514721),(1210,2892097),(1212,3481935),(1213,3449143),(1214,3121473),(1215,508965587872251933),(1216,2892123),(1217,3416379),(1218,486440442910031901),(1219,2028448957264014187371642338213922),(1220,8412728729038447321295),(1221,1040449725382910154),(1222,981863339888590894),(1223,119861129502799),(1224,3481903),(1225,252227970566242318),(1226,8264798949191549976654),(1228,4169446096399243796494),(1229,1008884938055467054),(1230,1121523315305275561),(1232,1026944424327389391),(1233,981902378725531702),(1234,125908712865887),(1236,3383607),(1237,66528238829624),(1238,247725470517501974),(1239,252231818924048406),(1240,3383639),(1241,792729753295634571),(1242,1040432131183337622),(1243,9150593984536427307062),(1244,2892119),(1245,3416445),(1246,136903694680169),(1248,1117015865104793657),(1249,113811266068650),(1250,14315123807345938333762),(1252,3579091738698310877213),(1253,986407080079573139),(1254,824241204979908742),(1255,96217603424395),(1256,113811198787734),(1257,247724370334785558),(1258,26391433494542),(1259,9150283194377475915866),(1260,2892111),(1261,9187528005075795230806),(1262,8486322025256245641350),(1263,1044962120432017583),(1264,1040432130981970062),(1265,73148498570860252624249006),(1266,8929260079443331440723),(1267,1008869545362612320),(1268,972895731307430035),(1269,74962293209726508034556072),(1270,16711983288),(1271,132505715417264),(1272,3481969),(1273,1008926173768187997),(1274,1080987070167130256),(1275,36574249303445074409619530),(1276,127007553347719),(1277,172630506594330),(1278,252227420206276622),(1279,8043712770123626561674),(1280,981898531508961418),(1281,833263249520951440),(1282,3121208),(1283,7785381944),(1284,3800281511003024400398),(1285,1670897591410032720),(1287,4464621029226762141752),(1288,15906472108),(1289,3355836442),(1290,1878064824006098994),(1291,1085491220020134095),(1293,3122240455364105195389349438561857214248787978),(1294,2028404384168011861222355525255174),(1295,2170465435547780508135207559380998),(1296,3416435),(1297,1616856045618741330),(1298,117653516001335),(1299,26391433527310),(1300,25841341964302),(1302,3121521),(1303,936862532081139847),(1304,25503375468),(1305,1666398390298755122),(1306,69521315265629591570571398),(1307,9187573055923462799573),(1308,752131377562066966),(1310,117655865049145),(1311,175936222445623),(1312,16643465271),(1313,3758440474),(1314,1116988373153439787),(1318,936862535705018507),(1321,208915330392156),(1323,981851245260513335),(1324,10335928343),(1325,8855446083207178027152),(1326,1860082864512679962),(1327,123159665295455),(1328,13872496541113814548536),(1329,74962330121229603719151814),(1330,63225677144090),(1331,117659958689849),(1332,63225677144086),(1333,30239925411862),(1334,3481963),(1335,486447590205153306),(1336,96218677321870),(1337,172631043530778),(1338,2974007),(1340,1103514963975757970),(1342,175936222732374),(1343,29058547754),(1344,132506722107501),(1349,503637179181652529255754080857739783372866),(1350,2028463815567242959403672777801746),(1351,1103507267192979656),(1352,131953073455153),(1353,13872496536164938219545),(1354,131951059410991),(1355,1396207697464320022),(1356,208914793455708),(1357,8117553797862142460051),(1358,113810661916807),(1359,68917073721256414755258518),(1361,8486470663288824971398),(1362,1013428127551529110),(1363,120410684440718),(1364,1657386792460615728),(1365,8486326530506415587462),(1366,1040449725315760270),(1367,8412728729038447386824),(1368,1013430327178862800),(1369,118211594215559),(1370,1026942225639637192),(1372,114363102478511),(1373,1085485721589465289),(1374,73148055835491134084399250),(1375,1080963428250878096),(1376,74962293209726508034818248),(1377,1026944424662982860),(1378,8265082711149895884847),(1379,8966158070098450620623),(1380,1121521666642092236),(1381,8523391177981945307337),(1382,100616455241779),(1383,136351858458797),(1384,8412728725738905714838),(1385,1026942225236984008),(1386,9187568547375831777492),(1387,136903694032953),(1388,75264635363109006095352008),(1389,75264487681039784630943883),(1390,1914089222441615402),(1391,968389378673074311),(1392,113813011087535),(1393,1085491219147604166),(1394,8043744266731232739423),(1395,125908712800351),(1396,2028404385074964498368057458114566),(1397,1117012568180719711),(1398,8043708237934213775455),(1399,1085492869623087313),(1400,1121529363693240532),(1401,981897980679020598),(1402,119860592631832),(1403,119861130412127),(1404,569517103277402199964580429958),(1405,125908444364895),(1406,7896134285344537362527),(1407,117661569466463),(1408,963883579619401744),(1409,963883581632667694),(1410,1080981572138434655),(1411,981902376980627483),(1412,981902378188660782),(1413,119861129502744),(1414,100067235536942),(1415,208914457780253),(1416,1711429987989151773),(1417,1080983771698561119),(1420,963886330949066886),(1421,977398780709625990),(1422,136905573990569),(1423,423388948615282714),(1424,544759813907237043329574289551),(1425,53332421525578),(1426,1121520016703504534),(1427,981904030141407383),(1428,1630365194696540234),(1429,132505110650929),(1430,113647919311233919278841905),(1431,113650834045464184061886489),(1432,1085495068847743184),(1433,72846340947971635288604845),(1434,1040449725517127830),(1435,6510305368),(1436,114363102093451),(1437,9187564044322335940742),(1438,1693419987324829721),(1439,72846340857882048206323856),(1440,13577312604388663763017),(1441,13577312604388730871887),(1442,1085494518957400233),(1443,12986944728738332008521),(1444,121502545199192),(1445,1035925232752582790),(1446,3407966),(1447,53332622901277),(1448,1396179110161997862),(1449,511804786775564539325184919369362681987138),(1450,63778922938460),(1451,9187564043226448634064),(1452,113809789468811),(1453,21542830172),(1454,7248511032),(1455,1585381974309847132),(1456,4464621029226359226416),(1457,103367400751576146292432918),(1458,63225609789462),(1459,125908511481958),(1460,3547192),(1461,1657439569421631592),(1462,118761685926023),(1463,114363102478471),(1464,103367400751576146292432966),(1465,8892393607397393498168),(1466,810743601982406702),(1467,8486466158589753508040),(1468,1121523865061089449),(1469,616567892894588977933727752392),(1470,1121520017039089872),(1471,123709823778905),(1472,8523364151436311453843),(1473,8486331036855090659496),(1474,981870491076739207),(1475,130307229155533),(1476,75264524642109967228846280),(1477,13208413754460270772294),(1478,950360688727310483),(1479,1121523315976634537),(1480,1044962122311065769),(1481,1121523315976364201),(1482,15089945614031377539106),(1483,8560329705974331457736),(1484,6308577306),(1485,1121530463808970968),(1486,1855536379099578448),(1487,8855486620552901755047),(1488,25503375452),(1489,17780452892580513814275791073520713762),(1490,21475827737),(1491,7302553858654636807934968194465862),(1492,75264118786712700272099528),(1493,1094492920239800467),(1494,100615380738099),(1495,100949475365906288218857546),(1496,1040450275608510671),(1497,1121528814205984976),(1498,1612380482799722594),(1499,66528238829593),(1500,827009236169686802115452338255),(1501,1441214006856900633),(1502,9187564043217656332380),(1503,114363102478351),(1504,7785398364),(1505,2434178864865468816020628893401122),(1506,770104),(1507,123709353738286),(1508,69521130771167260603170950),(1509,69521130771167260804972683),(1510,569518312424587249826945130696),(1511,1049453076279804105),(1512,7785381936),(1513,544998782937727005),(1514,1666466560019808338),(1515,13318999627365622546498),(1516,18611321846558736760168833117537255430),(1517,69521315274641193637101768),(1518,73148498413213370851410054),(1519,1094493471136735379),(1520,118761685434451),(1521,1117015867454546120),(1522,1711504762094714937),(1523,62129386946608),(1524,508963937866678320),(1525,2312442308819152052944432278290450),(1526,66528171720760),(1527,136354476007629),(1528,856719797112265680849350508615),(1529,8929206035155875692742),(1530,1630427866859126826),(1531,8966090515553747280019),(1532,12322848430735546228806),(1533,130305953980554),(1534,916177787583101432530488442964),(1535,1630361895557636173),(1536,1012658830855501803807421095942),(1537,13318999609771288756258),(1538,127008761258150),(1539,118761685827719),(1540,27649310768),(1541,828762947153215635),(1542,175929981542441),(1543,1085481871217631337),(1544,66528171720729),(1545,1711434385029013561),(1546,1657386792259289165),(1547,1085492868750647503),(1548,8929264583050610270409),(1549,8117553797862142460053),(1550,75264561522081818073440455),(1551,1247046469598402444110914919839952431605977935049799202810015844524104),(1552,1094493471136465043),(1553,8560329705972183711912),(1554,1089971726278901906),(1555,1089998115698786439),(1556,1121523315238314134),(1557,136905573728345),(1558,11807037737628257206364),(1559,995415928132460742),(1560,136905574121529),(1561,9187564044325960188108),(1562,1121521666105204940),(1563,116009685147786),(1564,8560329705974532849870),(1565,9187568547375831818456),(1566,75264561580636860640370904),(1567,9187568552323634102473),(1568,522480785271013458),(1569,9187568545176003158217),(1570,1121520016703463627),(1571,616567288431679170618536394952),(1572,972895730904776839),(1573,436900847009071152),(1574,1116992769656299574),(1575,8412683685340961161351),(1576,1445717609974202416),(1577,21475827765),(1578,208928684867637),(1579,14315123789751940145186),(1580,21475270681),(1581,14905419600110645796898),(1582,819754099772031030),(1583,1414189112973713437),(1584,1085463728873414798),(1585,1085463729074946190),(1586,113254932619319),(1587,932356186829086859),(1588,981904030141407378),(1589,8486322025257252274310),(1590,96218408665226),(1591,792729753228722314),(1592,1085463728604979342),(1593,114363102445743),(1594,4464621029226359226415),(1595,1049465169229701254),(1597,614091105752709613889171071176),(1598,972895730300936330),(1599,1396179110161997846),(1600,74962293209726508034547885),(1602,8892380097151891751054),(1603,1052283189531956009201350492207),(1604,3800277003003874123790),(1605,98416425255046),(1606,788212957448323207),(1607,47832447107097),(1608,67707926504680251662057568),(1610,96218408771726),(1612,208914994782253),(1613,30239120105494),(1614,680119419028553752),(1615,66499000698578074529382538),(1616,1040432681274695830),(1617,62129386946577),(1619,62129588273200),(1620,62129588273169),(1621,788210208669253766),(1622,1040455773166624934),(1623,657601420891463735),(1624,69823804979453883109982342),(1625,17115838850114959986196219847254360074),(1627,245127845437653925773738852358),(1631,1360112928808026129),(1633,1044962121573064870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2399982,get4 s2399982 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2399982 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec407b80f11921 0x19f404583e7028a 0x297c03e8a43021a 0x28c49e803d122e) (w 0x22da33ec667109e 0x19f415382bd07be 0xf7e333884f0f9a 0xec426e836d0e6d)) (q (w 0x196a333c08b07ce 0x199c3d38a290452 0x224c0e68a5f00fa 0x28c49e83df0a2e) (w 0xf7c28b8a67007a 0x5ec65f465b8146 0x212c333829f0f4e 0x246c167825304b6))) (q (q (w 0x196c16f86d11212 0x191c44b807d14be 0x145c01e8893039a 0x196e051893d07be) (w 0x212c333812f0f4d 0x246c167825b04ba 0xa9c16f8a430da2 0x1f425e8a5f0cb6)) (q (w 0x191c44b88611012 0xf7c28b8893039a 0xf6051893d007a 0xb3a03ec3b7080d) (w 0x3b44e940a384aa 0x1ea45858229025f 0xf7e28d803d0296 0xd8a203c1cd1145)))) (q (q (q (w 0x1c0403885b70d3e 0x104451385a90b5a 0x14e4451846b143e 0x15c42b6856b0606) (w 0x18dc5f686170c2a 0x218c44e84950c6a 0x1b4439f89b10a36 0x8a417186d51206)) (q (w 0x10ec01c85bc8823 0x162408381091626 0x9c4320863f0906 0x218c406889d0c16) (w 0x1a3437e83d48cb7 0xe403880a90b7a 0x41c0848a1b0266 0x2c4a054c4fd09f6))) (q (q (w 0x120c2498a170b7a 0x263c01e85230152 0x218c406889d15ee 0x194427d84e10a36) (w 0x2c4a054c51b0cb6 0x4ce2b885890bae 0x2a4327860b0c7e 0x263c20888a904aa)) (q (w 0x26ec07689ad0a36 0x27c436a86790da6 0xabc17186d70cea 0x3b44d682590452) (w 0x1fa43d48b0b0452 0x5f435b81490296 0xf7c0bd8187030a 0x2752054c51b007a))))) (q (q (q (q (w 0x1bc04587a90452 0x3c415080cd028a 0x52409643d595ee 0xf544078a9d07bf) (w 0x2a4426874902f6 0x2a628d8af7007a 0xf560e6853b0b51 0x104607b80f115c9)) (q (w 0x2b3232dc60d114d 0x2aa4451466782f6 0x1b5c4f883e31626 0xedc05482a705c6) (w 0x146c0a587a90452 0xdca33ecaf7007a 0x82c03783b10712 0x14dc48488a3039a))) (q (q (w 0xb8c3688af70cfa 0xa9c0a587a90452 0x19f628d803d0152 0x1a7e0bd84070411) (w 0x82a363c5ed0a7d 0xb8c3688909080e 0x1ea411480a9054e 0x1bf601e851b0296)) (q (w 0x514066869f0549 0x286c07180ed109a 0x227437e806f00e2 0x5243f48863101a) (w 0x19e436889091616 0x1ea411482e30daa 0x120c05482a70296 0xf433e8ac906ea)))) (q (q (q (w 0x51234fc51b134a 0x227450d80e3025a 0x146c3f48863101a 0x1c40e7820a8dfb) (w 0x203c04b88a30dfa 0x120c56483750d3e 0x52457b89a50cfa 0x19e436889091616)) (q (w 0x1ea411482e30daa 0x2a4153851b0296 0x2cfc2f441cf807a 0x99432d467d87c6) (w 0x15b4152832715ca 0xb1c57b84111152 0x195c0e3865c864f 0x2e4038807504da))) (q (q (w 0x2b9410682090596 0x15fc0ce817b036e 0x2c4c63a86b7064e 0x18dc31a85710cfa) (w 0x73c45482c7092a 0x1b4436a89091206 0x1ea4585822905c6 0xf405482a70296)) (q (w 0x218c406889d15ee 0xb4a038c2010a36 0x1972054c10d080e 0x35c2ec86570b7e) (w 0x41c1e5803501b2 0x5120e3ca1b0212 0x15fc0e380e30152 0x203444e88a9092a)))))) (q (q (q (q (q (w 0x1c4048804110c6 0x246c58581490fd2 0x27c436a86790da2 0x8a415382e30dae) (w 0xf428d814b0f52 0x1fec0b240a995ee 0x3c2c281dd0686 0x197c16082c30e7a)) (q (w 0x39c075884d0cc2 0x203444e81c701da 0xa9c020851b10c6 0xf2c05640e78c52) (w 0x73e33086e700ce 0x42406d80d701d6 0x39c0d885810216 0x146c431880d113a))) (q (q (w 0x73a073c2a70082 0x41410680d700ea 0x4e20e7c1b10352 0x176405683830206) (w 0x1ce434680670796 0x124c22e81cf0b0a 0x2a431480e70912 0x203444e89a50aae)) (q (w 0x1fa4038804110c6 0x1b444848b0b0292 0x1b5433c86d30d06 0xb8c36b867513e2) (w 0x52c3d48229054e 0xcc2033c03d0a36 0xf41d883b507ba 0x1942da81ea8153)))) (q (q (q (w 0x2be2056c2290392 0xf456484b106d2 0x2bdc0488007134a 0x83400e810481cf) (w 0x30405080a50cc2 0x36413b8139026a 0x1a0c36889090cc6 0xb8c36a86790da6)) (q (w 0x118c0e340a18452 0x1b9c06d8489087a 0x14dc30584e10142 0x208c1e580e70c7a) (w 0x218c406889d0bb2 0x19e458580410402 0x2b436b89f10daa 0x1b4c57b80711146))) (q (q (w 0x52c3d4822905c6 0x146c01e81490fd2 0x15d445488a30b62 0x19c35b85730aee) (w 0x19f4589851b054e 0xf457b82010296 0x2862d888a280cf 0x19f458980670bae)) (q (w 0x1b5c4f88af70402 0x1ea411482a705c6 0x19e01e851b0296 0x27c4052c5b10bad) (w 0x8a415382e30dae 0x15c401e814b0f52 0x2b628d88a300ce 0x2a41d9834b1795))))) (q (q (q (q (w 0x155c0568b1307c6 0x1c40488007007a 0x2c4a056c06715ee 0x2862c481330142) (w 0x2b435b8a931152 0x240c4f880670ae2 0xa9c17186d50dae 0x52c3d482291616)) (q (w 0x2f22033c03d0a36 0x2c4c056c3e30b26 0x22a405088a3014a 0x1b5c48189f11526) (w 0x24400382e30daa 0x8a45858af700e2 0xf428d814b0f52 0x2b401e40a18ae2))) (q (q (w 0x2b61a58330814b 0x1442081c1ff001d 0x190422683af06d2 0x2bdc04880e70a6e) (w 0x39e00380ad007a 0x26ec099c5b10c9d 0x176c56c87530c16 0x39c1db83dd0a6a)) (q (w 0x269445180a51626 0x52457b8091000e 0xb82052c03d0ae2 0xedc5f340e78db6) (w 0x190422685368273 0xec41b483011592 0x16242c78b130272 0x28415e88a9014a)))) (q (q (q (w 0x1c404889a50ae2 0x1ea41148b0b15ee 0x19c01e851b0296 0x14d45268ac88143) (w 0x2444d2803d0c8a 0x2840338af700e2 0x35c01a8bd880cf 0x41c08481c705e2)) (q (w 0x2ce452c82bf1436 0x218c406889d0aae 0x125404880410a36 0x169c0e48cb6814b) (w 0x35c01a8a810b56 0x2964083810901b2 0x2c4c0548b3906ae 0x1adc2b9857b1146))) (q (q (w 0x104003880d014a 0x1fa457b80710122 0x1cfc24a80a10292 0x1b5c4f886790da2) (w 0xb8c36a89031526 0xaf40a587a90452 0x2c2c28d80671152 0x209c4114035807a)) (q (w 0xf8c589857f0afa 0x27c45498635006a 0xb8c36a86d71206 0x19c4548495057a) (w 0x52c3d48b0b0452 0x218c406889d007a 0xd657b82010a36 0x14dc5898bb3096d))))))) (q (q (q (q (q (q (w 0xe241c585b10662 0xdcc2d582f505f6 0x5ec10e81c51146 0x1b444d4873f0522) (w 0x38c1d8835705be 0xbc20889a3055e 0x263457b8b090766 0xf4585898f006a)) (q (w 0x297436840678a36 0xabc64782df02f6 0x19c0a2810d1616 0x2c244c7851b131a) (w 0x249416f4071806a 0x1c4426812d019a 0x19c0a2803d0292 0xd44c7851b131a))) (q (q (w 0x29628885368143 0xbd417b8349007a 0x71410e81990662 0x284368891b05a6) (w 0x1c4426812d0012 0x5240338145021a 0x2bdc58483b3007a 0x263c28d8035131a)) (q (w 0xbdc1a480a480cf 0xda40a286c30e06 0xec41d9806700b6 0xd4584898f131a) (w 0xf428d814915ee 0xaf424a8b6080cf 0x95c2ba83ea80e3 0x27c4168864f0bb6)))) (q (q (q (w 0x1b5c086891b1376 0x51445386d10da6 0xa64305861b05c6 0x22a4322863d054e) (w 0x6642cc86b700e2 0x5ec097884d0322 0x2634431880d113a 0x2c2c01a8b09131e)) (q (w 0x10ac29a83dd076e 0x2c4c11d89a51342 0x1ea457b806707c6 0x28601e851b0296) (w 0x6fc0de85350c89 0x52c10e81ed04a2 0x86c01e806707c6 0x263457b8b090142))) (q (q (w 0x2964c7851b006a 0x18d42ec857d104d 0x1b5c48189f11526 0xaf424a82e30daa) (w 0x9440d280a51152 0x28410e821b03da 0xedc1f18b130476 0x52c3d48b0b00ce)) (q (w 0x218c01a8b09131a 0xf428d889d101a 0x287201acaf7131e 0x4d2033c06300ca) (w 0x17da050c11101ae 0xc341d040a58a76 0x4261e385da8153 0x1952088c1870d4d))))) (q (q (q (q (w 0x2c371412f94fe 0x85a09cc8c5001e 0x3c005815b02b2 0x110421341a58022) (w 0x240454c41c789a2 0xe4450841c989de 0x5aa0e7c5e50bd2 0x56a13bc08f012a)) (q (w 0x85c10d81d5012a 0x301419642bf8482 0x6f40db8216864f 0xe0e22084228687) (w 0x220a1d7c47f0845 0xb2a1f5c3c507a6 0x272203c14f0956 0x10f611184118332))) (q (q (w 0x11763fb84a10f75 0x118e45484a10f95 0x101c5bd81890c79 0x160657785e88913) (w 0x16d6331872d02f1 0x2a8a2dfc35d0735 0x23c009467d8842 0x512346c0950112)) (q (w 0x273234fc0f9012a 0x65c15246a781f6 0x1bf620b83008d6f 0x3ec04080871399) (w 0x1d4e04e81448e5b 0x1fee27384f90fd1 0x208e44383c50f71 0x2352413c60d1109)))) (q (q (q (w 0x18343db49018c1a 0x249629d8854922f 0x2e5a366c9bb0d99 0x24f62a782f90aa2) (w 0x254617a82f70a21 0x86a4a9c7fb13e5 0x86a4b4c6650336 0x2e7a4b8c027005a)) (q (w 0x25de31f864106a6 0x112417b8b9f0c89 0xfda4c6c9770a82 0x84414f498f85f6) (w 0x267e1e18528932f 0xd0c10d805503b1 0xd0e0de81b702da 0x8ac4d1c5730bad))) (q (q (w 0xbdc577858a934b 0x26fe0378218934f 0x271e291803d1221 0x16a24f9caef0a6d) (w 0x734506cb4d0e82 0x287e1ae84c69433 0xcba511ca230ab5 0x28a62138bf30012)) (q (w 0x312a2b1c5b10ac5 0x97a515c523007a 0x1a5c358818f02c2 0xb4c00c80c10cbe) (w 0x246c104820b059e 0x73416e86d11212 0x82c02182d282c3 0x1b440c7c9091236)))))) (q (q (q (q (q (w 0x5860e682dd02c2 0x16a20c7c1cd031d 0x2341d84697839a 0x5cc16c46b187ca) (w 0xe2439442d785ae 0x207a16ccb770662 0x24743c84a3b855e 0xc463e491d8a76)) (q (w 0xd442ce4a47800e 0x292e26784789493 0x25407b81970065 0x29360ac87488067) (w 0x22da49ac48d1269 0x293e49a87db091e 0x1662491c9231115 0xfe2528c351190a))) (q (q (w 0x56252ac2f705f6 0x226252ec1290256 0x21d252fca4f1246 0xa7a533c7c7091e) (w 0xdac26f4a7784fa 0xd2c3c24a7b8a02 0x123c45a4a8188f2 0x15410b4a838fb2)) (q (w 0xa7c0648268950b 0x24c47f4a878546 0x2a16542821a91ff 0x2a260df81bb0435) (w 0x2a760568a510765 0x23b241bc2f5106d 0x73a550c2f506e6 0xf0c4244ab78b2a)))) (q (q (q (w 0x1440354acd90b2 0x94c305828480a3 0x4d4168865101aa 0x1ae34189831376) (w 0x2c9a01ac4550069 0x33c0e34ae588e6 0x172e2a985ca838f 0x248a35fc0fb0d7d)) (q (w 0x4438d4923926a 0x24d628d8b628e37 0x1c1a35bc0fd0d6d 0xbe461f47078a3a) (w 0x1cde4a5873695f3 0x309a584c2e917d5 0x15343b14b138012 0x100e28e84028ec7))) (q (q (w 0x23fa11fc007047d 0x27b44bb48ff800e 0x2ade0b68ab692ef 0x1a1a58ac1751665) (w 0x152c2de468785ea 0x10de28a84368b7b 0x1e5258bc1511965 0xa421e47958a92)) (q (w 0x146e28d8b70887b 0x267a256c4ad1251 0x14544e4499f8a32 0x2c9e0ba8c809393) (w 0x27fa3bfc51d0efd 0x8ec0e449ff8136 0x2a765388a9c8393 0xe822e4c1f30b91))))) (q (q (q (q (w 0x145c18683c500f2 0x16c26a83728a2f 0x2b7e0138ade89ab 0x1572599c1971849) (w 0x1c5c24b3f8a76 0x16ce2d9898696c3 0xc45b1c56718ed 0x2e16010818c96e3)) (q (w 0x2e7e3cc83c50fc9 0x1745e4c1f303b1 0x85c5428bc897b3 0x2fae17a8a109793) (w 0x9a21c2c0f10709 0x240d04c27819a 0x17920d0ca8704d2 0x14fa134c5510aa6))) (q (q (w 0xcbc23f4c3f8c0a 0x6640c889ea9897 0x166e5f5859a98eb 0x25da5f5c9bb1531) (w 0x9941524c798332 0x9f46134c8181e2 0xcc2613c1450542 0x19624ffc9ff1542)) (q (w 0x30142ce4aa180ba 0xe14008459d8ad6 0x23b44a58330980b 0x320e02e8059076a) (w 0x632642c08d0765 0x300c2c246958d2a 0x300e2c4863e8b0b 0x323e07d85131295)))) (q (q (q (w 0x56218ec0970639 0x32aa648c749032e 0x21e2649c0f101ee 0xa8264bc7ab078e) (w 0xa7a652c63f04fa 0x31e6131861d18f2 0x32ce467857311b9 0x1bb265ac0111955)) (q (w 0x2324005800f0022 0xc9e193856e996f 0x2744605c0f11815 0x32e604d8c911926) (w 0x225a65dc0f10289 0x178455c4cbd8c1a 0x182265fc56b064e 0xfc0194cc18c16))) (q (q (w 0x126c18a40338656 0x232430688c4807f 0x171403481fe8657 0x3c008815e80d3) (w 0x16722e2c54f0016 0x440ac4cc58332 0x15062218540998f 0x33263db83c71109)) (q (w 0xa12665c60d11b1 0x2172222c4450886 0x333e42d8ccd8c1a 0x311a668c53b1715) (w 0xd445e74cd3889a 0x3640334bcf8b32 0x19e09b813501ae 0x36654c8a2d1551)))))))) (q (q (q (q (q (q (q (w 0x2ad2516cb950dcd 0x2ad623e84810692 0x33561a8834f0c89 0x2bbc66bc5c30bcd) (w 0x73a66ccac9095e 0x3d4150459b8b36 0x33760cc829e99b7 0x337e02a805d0761)) (q (w 0x17a23c6c78d14a5 0x206c3224ce187c6 0x338e07d8ca09037 0x86c636805d197d) (w 0x664193809b13c2 0x171265fc53f1626 0x1f52672c2c10586 0x16bc2f187d70b62))) (q (q (w 0xb8436989bb0ca6 0xd2c04587970452 0x2ae41d683b10f82 0x13fc18084e109a6) (w 0x339e01e85010fa2 0x19224bfc23b12fd 0x246c62f4ce98bda 0x33ae11482e10da2)) (q (w 0x13541b9894b11fd 0x1f0404d8ab90712 0x1e5c0a487bb19d6 0x1f2c01e8b0b0296) (w 0x11fa26ac7d519ce 0x12a41d98b0b8286 0x14cc26a4ce78632 0x290450344d5807a)))) (q (q (q (w 0xb844be8a5299d7 0x1f0461d82290fb6 0x514040808f0f2e 0xc841a584770f7e) (w 0x2b0c27f830109c2 0x134401e87d10a02 0x2bd420e87d9083e 0x13543e3851f0f92)) (q (w 0x1f6c3068cea8643 0x1f5c1e38ca289a3 0x134456a8af90ae2 0x3ec3e1814b0f2e) (w 0x10743ec832108fe 0x140456184ff0602 0x1f2401e87d115ea 0x138426a87c70a3e))) (q (q (w 0x182c1538a068643 0x1f62268c63d0c8a 0x1f6c675860d0c8e 0xd2c07d87c309a2) (w 0x2b0c190847908fa 0x13fc28087c90602 0x13543e38af50a3e 0xc8627087d1007a)) (q (w 0x134622a80f91939 0x135607880f70f7d 0x44007800b0de1 0x2c0ad497d917a) (w 0x16246114c9d8022 0x33b65eb858699d7 0x33be43c835d1135 0x61c34b8a750519))))) (q (q (q (q (w 0x2f5a53ac25b0a76 0x6b42c3837b0862 0x16b42fd85f70676 0x29d4104855d0ac2) (w 0x1cd44c8853b039a 0x1ae451086bd14da 0x6b60c3825b051a 0x22121bdcad316d9)) (q (w 0x73442b46b980f2 0xa40ec82188d7b 0x2c3704a75800e 0x2b4e45c800f0022) (w 0xe7a09cc0110271 0x2e0a354c20b0d52 0x61c4684bd784a6 0xf9c2f44cf190ba))) (q (q (w 0xd2c1a988de99e7 0xd1c1a788de99eb 0x33e6224894e99ef 0x1d9267dc22b05c1) (w 0x9c412f86190d66 0x294309816484bf 0x15bc32f88910306 0x7405d80470396)) (q (w 0x31fc53282cf02f6 0x202444b825b16a2 0x243428f8861111a 0x1b444d4891b0f16) (w 0xc9c19940bb85be 0x7340a28b03012a 0xb3c0bd80e3021a 0x24345a88c7f05a2)))) (q (q (q (w 0x2ec36889a91236 0x2ee12d839505be 0x2ea359c60b1855 0x18f205dc897144a) (w 0x40a615c5550aa2 0x232a081c0550096 0x83449f8857030e 0x2d6e5ad82dc99fb)) (q (w 0x1d2267fc2b1103d 0x2246304d01950a 0x2b3e0b98ace9a07 0x1b72335c66b098d) (w 0x1b6c53e4d0589e2 0xf2460a4d078caa 0x34265ca8764982b 0x342e27a84f10dcd))) (q (q (w 0x342613a8d090c31 0x34125a3c49d168d 0x185c2da4d0589ea 0x16722dac64f0c1a) (w 0x2a32544c56b1512 0x157225fc4bf085e 0x1a4c2b98b8b170a 0x16a2546c65d0e5e)) (q (w 0x24c10c4b8594da 0x343e33283269a1b 0x31b2392c7250da5 0x304c48840998132) (w 0x198c685890d0ef6 0x1c7c62982df168e 0x304e48686d1121a 0x2a2a688c36d186d)))))) (q (q (q (q (q (w 0xdb41d84a8b8f16 0x1702042c0851a27 0x7cc0e745c18d16 0x16c4506468b92ca) (w 0x1e9c1fa85e6941b 0x345e21f84b69a2b 0x281c24184e1142d 0x346644b8cbd17da)) (q (w 0x2742583c149160d 0xb440718d1b821a 0x96c4d4891b18fe 0x347611d810898ff) (w 0x347e071817b0525 0x348604d8af71219 0xf8c2d78b730c31 0x1944329843b0202))) (q (q (w 0x13bc09a8765112a 0x3a43f386611622 0x5ec14887c90292 0x74412a8259043a) (w 0x2c1c52182d1038a 0x2184486803d15ee 0x246c4d488891012 0x1b4c4dd86830da2)) (q (w 0x168c263410185be 0x34840804d238ca6 0x289442582df0da2 0x224c32385ed1096) (w 0x224c29f80ba8203 0xb7c3688c7f10ea 0x4044258a25112e 0x4061eb86868177)))) (q (q (q (w 0x28fa63fc4e11741 0x28b251fc6550db6 0xa463b43c98792 0x34864d0853698ef) (w 0x160208ac4e90229 0x96c36245818b26 0x23b452d83b09a4b 0x2d7e5af85e694b7)) (q (w 0x2c52693c4e91225 0x300c0e786450892 0x1126448889513b6 0x28c24edc22b0f11) (w 0x1b6c6164a318b5e 0xcec2c34b158caa 0x33ca2c3c55d0ac2 0xf451f4c2d8ae2))) (q (q (w 0x52c3d34a3f9096 0xe4c1804cf38452 0x1a5a694c5e713de 0x197439585b902f2) (w 0x96c12c86570cbe 0x1cfc0c782cf0146 0x1b440c2817d1236 0x6160e682dd12aa)) (q (w 0x6120c7ca2512a9 0x33cc0c78187144a 0x218451f8893039a 0x20cc4258809111a) (w 0x73409740bb8176 0x63e037820c830b 0x1ad621786b50819 0x1f9a0c7c21f031d))))) (q (q (q (q (w 0x111c69449558292 0x226401e8d06944b 0x34a66828c5a947f 0x1c4c4dd8d2305a5) (w 0x34ae36886d31236 0x202a696c2450bcd 0x30ca697c2c10586 0x30ce2f385e90b86)) (q (w 0x28c631f8a310bd5 0x25cc5afc5af16bd 0xb7c12086d916ba 0xf405d82a71a5e) (w 0x91a5aeca3f1116 0x90c515880b0906 0x34c605d821f0482 0x34ce14d8ae50c11))) (q (q (w 0x187469982630541 0x8640ea880b0d22 0x34c46808ab71a67 0x2d743be8c91011e) (w 0x22242738bbd0372 0xf444580bb0c8e 0x7341674b5d947e 0x58c138874d1a63)) (q (w 0x19441bf84350ec6 0xcf448d89bb0ca6 0x10dc51586d10da6 0x194a0b1c4e705c2) (w 0x1b644dd897316be 0x31545e1437f8da6 0x1c8421589bb0ca2 0xfb41f985290602)))) (q (q (q (w 0x94c53f43ed876e 0x194c5c181cd0f0e 0x17a42d785951126 0xb7c1f682a70bce) (w 0x89411087a706fe 0x20cc0b1821f0452 0x22242738bbd16ba 0x223c44688610c8e)) (q (w 0x18a4445803d1012 0x173405d85ed147e 0xfb601e878886ff 0xb4c16780c10d5d) (w 0x26ec54c88928183 0x75440543f38da6 0x324434681910432 0x8ec63c877d1a02))) (q (q (w 0xb7c17082a7043e 0x139c1bf889507e6 0x2ec51f86471112 0x276c41943f39116) (w 0xdfc44a803d07e6 0xfce10f878886ff 0x2e8458a4435807a 0xcec682873a8d5f)) (q (w 0x14ec48e855d0b0e 0xf41538bc48e43 0x1abc0d587208e9b 0x1b443bd873305be) (w 0x5ec3c4890d0f1e 0x10d43a68d010892 0x223443085cd1126 0x28fc314888b007a))))))) (q (q (q (q (q (q (w 0x20cc1bf88970176 0x2a144b88c8a886b 0x1abe0cc8ca1053e 0x714448853b1419) (w 0x22410d82190332 0xfb410f823b0f4e 0x20cc21a88951126 0xdfc44b803d0176)) (q (w 0x155c5eb818486ff 0xfb410f8ab70892 0x28fc01e88950e9a 0xdfc44982010176) (w 0xdfe1bf803d13b6 0xfb64bb827d1319 0x31ba21ac53b0bf5 0x70c5c84721950a))) (q (q (w 0xaec48d80c08387 0x73417081610da2 0x202e2b989308e9b 0x14ec5a687410b59) (w 0x24c651e8d189117 0x1aba4b8cd071131 0xb8416f821f054e 0x28ae30282a492ef)) (q (w 0x2bdc1f187790eb1 0x18c23acc88f0c8e 0x12fc51ec55b0672 0x95c5ff85b90f2a) (w 0x294c327842f018a 0x26ec48184d9014a 0x1b54397873f0f16 0x31629d86d10da6)))) (q (q (q (w 0x225c65e84bf94fa 0x202444688610eb2 0x22444b8889906fe 0x87c4d14a3f9126) (w 0x71436b821913e2 0x2c1c15e8a4305be 0xdfc57b809b0f92 0x1dec1188a8c94fb)) (q (w 0x193c62982e1181a 0x225c65e853b018a 0x22542d88a7d0c8e 0x21844488893147e) (w 0x22641438809111a 0x31641989710176 0x2c1c4f082bd044d 0xdfc57b809b0f92))) (q (q (w 0x32fc44a42278176 0x191c65e864f0b62 0x1b4c4dd8893044e 0x20cc4b880c512ee) (w 0x2c1a062c8990176 0x3452113c37f0c8e 0x16e43a6821f0452 0x202444688610b5e)) (q (w 0x1d361bf80bb050e 0x29b43bd85b50d2d 0x1b2448d82250442 0x89c0e682d312c2) (w 0x1d5c4d245b58e9a 0x225411585b105c2 0x22641bf88910eb2 0x1a5e4498971018a))))) (q (q (q (q (w 0x17b4404888d0b69 0x8ac11389608b6b 0x1a5c2ab85b5112a 0x31444c8893039a) (w 0x223443084be8b6b 0x24c41bf44bf9012 0x1a8635082e08d2f 0x2c4c193817b19e6)) (q (w 0x22440e6853f0d2e 0x225c65e8893097e 0x226406289710b6a 0xb8225fc0bb06fe) (w 0x225411585b10e4a 0x16d465e8893097e 0x193a062c899018a 0x16c444a44bf8e8a))) (q (q (w 0x34ac27789548b6b 0x6440478d328d2f 0x6e43be8d011922 0xb7c4bb821f054e) (w 0x1924583869705c2 0x224c05d80c506fe 0x89c32446979112 0x734113ccf312c2)) (q (w 0x224c1bf86971066 0x2f242b88bb48d2f 0x193a364c5e71462 0x2b2430589570b6a) (w 0x15742b886450c7e 0x5ec3c7877b0e66 0x2244680853b121a 0xb7c4bb821f054e)))) (q (q (q (w 0x191c44b862705c2 0x3141bf888f1066 0x16d634b88930176 0x179c29d85af1431) (w 0xa9c44a83f50892 0xb7c10f822b0f4e 0x225c31382e10cf6 0x191c44980c506fe)) (q (w 0x97a224c6970b6a 0x28409a86510876 0x246c34189bb05a2 0x4d627786d10da6) (w 0x86465c81971905 0x25dc10f82a70436 0x1f9c09a82e105be 0x26c0a487c90bda))) (q (q (w 0x222457b8649160e 0x1124314837f050e 0x28d209ac0bb018a 0x26c4e8873701ee) (w 0x190463f853684bf 0x16d62128a7a8877 0x1a5e4478ac9095e 0x1a5c32285e10875)) (q (w 0x90c6978c051922 0x2aa221dc88f0482 0x1b4439f8b290732 0x30ca1ccc6d713e2) (w 0x2a6a392ccd91562 0x26ca3a2c96b06e2 0x13fc0198745011e 0x1c9457783f507d2)))))) (q (q (q (q (q (w 0x223c6978cd915f2 0xce55b825f0c8e 0x2bbc2ae84af1379 0xcc68086c902f6) (w 0xe6444a843b0067 0x1cbc447825f10ea 0x14ec36989bb0da2 0x191c44b88931122)) (q (w 0x2ccc4b5425f8176 0x2ec094812b0d7e 0xe6444780328733 0x1b4c4dd86d10e5e) (w 0x225c44988910a76 0x862019c0bb0c8e 0x1e9c0e2843b8112 0x22542d8823b0b52))) (q (q (w 0x97c29d821f0066 0x225c449837f1122 0x1b4439f86470732 0x52c34b8ada8067) (w 0x26c4e8873701e2 0x6645898cbf064e 0x191c1cc853f06fe 0x97435a425f8176)) (q (w 0x29426c865102ca 0x1e9c51089bb045e 0x182c2ae814b0e62 0x223432286410ae2) (w 0x1ad629d837f1012 0x263234bc6971921 0x1a5c1c28c0519b2 0x6443e48c590d6a)))) (q (q (q (w 0xa9c0d58d0102f6 0xcc17082df043e 0x225c1cc825f1122 0x223c09a84bd0c8e) (w 0x224c05d80c506fe 0x1e429040338892 0x52c12e87a70cc2 0x10c00c891b059e)) (q (w 0x289c35088970da2 0x33cc32382e112c2 0x20cc0e68227097a 0x218444984490066) (w 0x661bf85231012 0x24fa019c191150d 0x1fd2062c1cd0976 0x1e410541358c1a))) (q (q (w 0xb94174846e844f 0x81c10d804884bf 0x81e10f806f02f6 0xdfe156823505c5) (w 0x2592027c04f0279 0xd320fac1fb03ea 0xd36182848b077a 0xe6642a858910b1)) (q (w 0xfac3d283c30f69 0x11261e287b087d7 0x21da25dc5910ad9 0x149c29584e7078a) (w 0x15b62738bc08a43 0xe0652083810f85 0x327234bc3c50f51 0x231409c46b5801e))))) (q (q (q (q (w 0x8a403c8a268273 0x1c9602e8bfa8d93 0xfda398c4e70f51 0x13cc3734745871e) (w 0x1dfc436474d89ee 0x1f923abc2e910c6 0x2a1a3acc877022e 0x15243184833832a)) (q (w 0xa9c15148758a9a 0x222610682e302f6 0x131a446c5890c89 0x2d34489871506ee) (w 0x8a43d0437789ca 0x24c652288d69127 0x1fc24aac33f0ec5 0x145c468497186ba))) (q (q (w 0x13a42028b1e8a2f 0x25de44c87f711ba 0xc4626383110989 0x220a4d2c30d0ac1) (w 0x32da4d9c8810b62 0x24524decc5d0562 0x261a50cc48b077a 0x28c644e880d10c6)) (q (w 0x208445f886f130d 0x17940fd81ce947f 0x291627388a283f7 0x1b7a53ec73f0b59) (w 0x7b435a4a7f8802 0x235c0d688dc83db 0x235a0d6c873118e 0x317c4544a8d839a)))) (q (q (q (w 0x234a558c8d70fee 0x7342964b07839a 0x1b3636685e68a5b 0x203a58ac77b1531) (w 0x2c7e008800f0016 0x221a5aec30d1199 0x24525afc7c70942 0x227c58f4b918786)) (q (w 0x1ee42508796963f 0x149c2948b5f078a 0x2ed627c87f69743 0x2e825e0c4f90fc9) (w 0x123c3e94bc389ce 0x21dc03c87a897af 0x2fec116820c97f7 0x2262606c8a50f52))) (q (q (w 0x194a28bc7b90a2e 0x297c5c84c559366 0x1cc4231852098bb 0x179a290cba11786) (w 0x2f0e2cf898b0716 0x142a62fc4b908fd 0x3f40af4c6f871e 0x49c26f4c7981ea)) (q (w 0x22141e287b698ff 0x32761d284de9907 0x317a65cc68111b1 0x262a62fc32316ce) (w 0x29245d88c191a22 0x2d9c27584b9124e 0x29262ce85570646 0x2f7260cc55718bd))))))))) (q (q (q (q (q (q (q (q (w 0x317e0f08c250062 0xf52419c16f1065 0x15442b443d58b62 0x32e665c88da99b3) (w 0xc8c5d8844317e5 0x341e191847e99e7 0x331e007800b198d 0x2c6a688c3231259)) (q (w 0x2a1a58dc02f08ea 0x2e0a68ac9ed131a 0x332c05241a18342 0x240268cc8d911a6) (w 0xf4c55449018b62 0x6540df856a9a57 0x2e7e27c8b9e837f 0x2252697c911122a))) (q (q (w 0x2292699c7d7091e 0x123c3f34d359532 0x183449047e78f76 0x34e6048892a9a6f) (w 0x221a69dc6070549 0x1eda69ec7b900f2 0x30ac3bb46b98d72 0x269e17c89a68eef)) (q (w 0x16fa054c51f0151 0x145408a45bf8a3a 0x32961608ca4822b 0x27aa28cc519168d) (w 0xbe462149eb84d2 0x16162a48584968f 0x16022e0c54b0b81 0x554574458185ee)))) (q (q (q (w 0x2ba60ba8c3282ab 0xfb24c6c9ed1319 0x147450f43ed93da 0xd3e1a78b46943f) (w 0x15b2512c2691449 0x147418845158a2a 0x145e28b88868623 0x2a21cfc3c5073d)) (q (w 0xbdc4c7456d878a 0x21fc413890a931f 0x34644664b479106 0x2440ae4c3391b6) (w 0x21c428d88609887 0xac55e4d1985ca 0x7cc35a4abd95be 0x350608b87f09a7f))) (q (q (w 0x1eca6a1c5b11161 0x8b60e68b07045a 0x1e326a2c43f09bd 0x351e45b88b512a6) (w 0x11b449a830d1141 0x352e1e380a89a93 0x194a6a6c25f10c1 0x5641934d4f89fa)) (q (w 0x3546005800f0022 0x32ca6a9c4950fad 0x27aa340c8ef0d02 0x13bc09a459b8b36) (w 0x193c32d86530c9e 0x1a063408cb89aab 0x1c8265cc5b71a9d 0x73c2cd8d4f8376))))) (q (q (q (q (w 0x157401083149aaf 0x2a1c0da81a09ab3 0x356e07d82a0950f 0x26cc1db8d130de1) (w 0x268c08485db0b62 0x184c4c34d5d8ae6 0x194c3278bff0872 0x117622e87ea930f)) (q (w 0x2922019c16f0065 0x13ac6568c190376 0x29262418be08377 0xc025f0c4ef10ed) (w 0x269e27f8501134e 0xb525c0c4211701 0x7141674c19839a 0x17ec33385609abf))) (q (q (w 0x11f423f83fd0606 0x358652f89148ccf 0x336a6b1c1911509 0x15cc1274d6584ca) (w 0x23dc47e87690fb2 0x93e340890d0942 0x1f62340c0f51395 0xaf43eb87d31a6e)) (q (w 0x34de5d287d69397 0x272e29189cb049d 0x128447e81330fa9 0x93c4e5877b0c5a) (w 0x283a099c523121a 0x139c45087cb057a 0x24443688d370c8e 0x2e52099c133121a)))) (q (q (q (w 0x3054373878918a6 0x1e4448689f10da2 0x23e43e787bd0f8a 0x128424b849d11fa) (w 0x1e22099c5230266 0x93e4888d0518b6 0x125e40e886d0b79 0x30922dec62d05bd)) (q (w 0x53a47cc2a501a2 0x2040a248fd8112 0x283e2f68bdc9397 0x120c246847d0031) (w 0x4a435f89cc982b 0x59c0b582ca8d7f 0x51c3dc4a4d949a 0x236c4ed88449a6f))) (q (q (w 0x9bc5164d678266 0xddc36283cd085a 0x349c08a82df1222 0x1b442748789022e) (w 0x45649c8717121a 0x9be3c4823b1a6d 0x20a445481150fee 0x4cc46d88c710e6)) (q (w 0x199c23b84de86ef 0x244c29d848309c2 0xedc46e88d7122a 0x19641d883b50c8e) (w 0x28846b3809306da 0x23443c78733169a 0x2ed21bbc3770266 0xddc443899f04de)))))) (q (q (q (q (q (w 0x4cc46d890d0e3e 0xdde047894a84df 0x359c216c0f113a1 0x199e099826f0dda) (w 0x13041ac801708dd 0x2a45d7899f090a 0xf0c5c88a19061a 0x20a44548667110e)) (q (w 0x9bc37680b9118e 0x1be4486871f1132 0x236c46889390e1e 0x191c46e46678266) (w 0x31b4181817b123a 0x1ee404683b311ae 0x148c6b083b707a6 0x236c468826f1ace))) (q (q (w 0x221a333c6670266 0x236c291866718ba 0x292426246678266 0x28b649c87171222) (w 0x34c0c882810595 0x9942108d65054a 0x120c5dc4a4981ea 0x10b444383c31722)) (q (w 0x199c07a89390df2 0x236c6b3826f0dda 0x4843fb426f8266 0x21cc41488a9022a) (w 0x28b2333c12b118e 0x199c1374baf81f6 0x1fda333c13311b6 0x21cc4148115023e)))) (q (q (q (w 0x182208ac8a9118e 0x45446d4c5d99f2 0x4cc13786670dda 0x4cc33386ed0252) (w 0x2cbc3e5411584de 0x9be31382c88267 0x109c17b843f1895 0x1b61ec806c8c4f)) (q (w 0x512041c08318c1 0x15e4127466791fa 0x240c3068c530c62 0x23f648686d10f1e) (w 0x240c48a83b70265 0x118c48686d10f1e 0x3ec5ee4133822a 0xcdc1ff4c4b801a))) (q (q (w 0x11b423488250626 0x318649a88cf126a 0x3184071800d17b9 0x1c3c48184e510ea) (w 0x24e43c78911122a 0x33e600c848d0082 0x33e2313c6271545 0x38c4e74c4b9896)) (q (w 0x139443a8c6119f3 0x244448a870f1206 0x123402089390f1e 0x312e62583770032) (w 0x2cda630c229127d 0x358600c8d37891a 0x3ec60a86071555 0x312e59b8c4b1ac2))))) (q (q (q (q (w 0x312c69b83770031 0x34de1218d629897 0x1e5a6b1cb2f0fb1 0x3052630c7d518c2) (w 0x6407d847f18be 0x317e59b8483091a 0x9940f08c5d17bd 0x646b3ca4d1aca)) (q (w 0x6e46258b37091a 0x2cbc3df4c5f98be 0xedc48687690da2 0x3ba6b4c48d122a) (w 0xe2c56040ef965e 0x1ca41d682f505fa 0x271433b80ee8e53 0x24d428d801f066e))) (q (q (w 0x2e443a83b7050e 0xedc68c8d691ac6 0x1da438784e309ca 0x24e448889150da2) (w 0x642468115121a 0x1834503401f9896 0x12843ec82a709ce 0x2cdc60a80d119b6)) (q (w 0x312c00f8a4d01ea 0x35845248a4c803f 0x7e6258c5f003e 0x314c3c6849d1a51) (w 0x243436888fd0f12 0x7e00f813281df 0x1e5451883370abd 0x1f2a099c80d10c6)))) (q (q (q (w 0x19de48686d1174a 0x89406082030265 0x314c27882df0442 0x2434368889d0f12) (w 0x1954336878f0e66 0xa1c488891506fa 0x12423188a10bda 0x29260a18c928267)) (q (w 0x224440488fd112d 0x304a404c4691a9a 0x18344138871104a 0x21c4412824e91fb) (w 0x18c4607864e849f 0x1f143de80ee981f 0x3ec40440ef8fb2 0xff40f08bdd01c6))) (q (q (w 0x24e4387804909be 0x1384486876910ea 0xcd412748099222 0x154431886010c1a) (w 0x202462986f70ae2 0x45448a8875076e 0x7c48687690da2 0x1f3c077424f8092)) (q (w 0x12412784a111ee 0xeb447e40ef8a46 0x303c0ee8bc90a86 0xaec6ab85e70bd2) (w 0x1b443c482df043e 0x21d448a83b70ef6 0x198a127c90d0ed2 0x235468585ab0396))))))) (q (q (q (q (q (q (w 0x183419a8871104a 0x18c430082bb0c96 0x1bdc2b8855111de 0x314c43a824f06ae) (w 0x1b443b48741076e 0x24345a68911122a 0xcd60688b8c849f 0x93e08a824f01dd)) (q (w 0x193c10f85af13d5 0x1b4469b85bd0f12 0x1a04526890d0ef6 0x93c24680190906) (w 0x3be08a801f01de 0x109432b842b1389 0x3ba127c00d0082 0x9a200fc01f0c8e))) (q (q (w 0xeb2077c1750492 0x2d3c3f845bd982e 0x2ce2325cb99039a 0x20c48a8d2f076e) (w 0x164093864b0092 0x2d3c3744083821a 0x20e04181290246 0x1234325c12b0d7d)) (q (w 0x7c08a86490106 0x16c02986588107 0x192e22a864a80b7 0x19da35fcc190fe1) (w 0x19de00c848d166e 0x2aac09082530d7d 0x6e408680fb1ace 0x3ec51684e90092)))) (q (q (q (w 0x4cc33b801f021a 0xfcc10c41338106 0x7c526805300b2 0x317466d41338266) (w 0x3340678bdf0d7f 0x20c00f86770266 0x7e04186470372 0x5140718a5f1269)) (q (w 0x148c44c85170122 0x1e443868979191e 0x1bb445488dd0f1e 0x58a041c01f108a) (w 0x1ee411480830bda 0x231c43981150b9a 0x20e00f88451152 0x1fdc52f84e91221))) (q (q (w 0x20c04081471296 0x7c37688a90a46 0xddc52f8b368107 0x22a429186ed0106) (w 0x19ec4224083803e 0x45c5d78976819b 0x1ee40a387f709d2 0x22a448686d1019a)) (q (w 0x20c078866f003e 0xe8419c83588267 0x1be4271839f03d2 0x20a449c8913122a) (w 0x7c46880b9118e 0x22444387b9078a 0x5140378133085a 0x7c454808301e2))))) (q (q (q (q (w 0x211433d87b88107 0xc4c20486568267 0x3164236846918ae 0x297c07188990f12) (w 0x2040a2894b0fb6 0x24e4368870f0266 0x20a429188dd121a 0x1bb402088c710e6)) (q (w 0x191c00f88d1108a 0x102453f41338106 0x11a4189830b02c7 0x2444387837d08da) (w 0x20a446e8939122a 0x10446888c710e6 0x273c52f80e31132 0x4cc32383770a46))) (q (q (w 0x4ce041801f0dda 0x297c50c874d1221 0x231c43985231132 0xc2c20f82228617) (w 0x316411082250cc6 0x1fdc3ed88870f12 0x3343dc81470116 0x231c414890d0da2)) (q (w 0x4cc07881450106 0x62066c01f108a 0x1be424180a90d02 0x1bc0418939122a) (w 0x2243dc83c511a2 0x10b444380f1028a 0x20e00f8133019a 0xb42042c3e70109)))) (q (q (q (w 0x1b6436582df175a 0x30940138c6c819b 0x4ce00480070c8e 0x4ca111c1cd12c1) (w 0x13741da4133832e 0x1a616b80688617 0x2461280310615 0xc4e0a5803c8617)) (q (w 0x1b5c4dd84bf190d 0x8ac2d882e10da6 0xe7e01a801886b3 0x2400383df0079) (w 0x246c1298d3087bf 0xb840bd86d1054a 0x2b22204c1cd0d42 0x1c43e344bf86ce))) (q (q (w 0x2c0c11484088a2f 0x191c6128aff032e 0xc4c58080f70012 0x1f5403888d28627) (w 0xc2a038c8d71196 0xc4c04b81450c8e 0x116c511430b81ee 0x65c04c431388ae)) (q (w 0x115e0048b328133 0x116e55984db1295 0x3f40048c250a26 0x1ae411c87b68cdf) (w 0x1ae65f6867791aa 0x19ba365cbed1085 0x4ce18581330c8e 0xd94194841d0ce1)))))) (q (q (q (q (q (w 0x4ce1858133033a 0x18d41068079122d 0x1b4448486cb168e 0x2a4417186d51206) (w 0x156c01f8636833b 0x1b4436a872f1206 0x2fa448383cb07a2 0xfe15e85730476)) (q (w 0x252a185c133073d 0x34ec56f436587be 0x4cc1b243cb8052 0x147443f43658616) (w 0x2455e43df9142 0x1474441466f86ca 0x14743d44671914a 0x3f41e583648e9b))) (q (q (w 0x147432d43658616 0xd9433743cb904e 0x4ce18580fd0266 0x1254171870908d5) (w 0x4ac5ac430b857a 0x196e04d8caa86cb 0x2fa2337c0570765 0x2dea384c573057a)) (q (w 0x3ec1cf48098c36 0x105454f48ef8c8e 0x253a47ec3d71342 0x359430484ab094a) (w 0xf4132842117be 0x253e20488d69223 0x22f465b82bd0391 0x1f443f687af1856)))) (q (q (q (w 0x5c40ba889f1182 0x52c47e853502ee 0x2444a581211672 0xf40dc8911139a) (w 0x191c1cf88ef0266 0x5cc2448ace92ef 0x48402c821904a2 0x23c0a589cf0686)) (q (w 0x181c2ff8aab0542 0x2b9c5518421139a 0x191c1cf88ef12ee 0x2a7a244c133007a) (w 0x281a37ecaa50dfa 0x27c45b548ef857a 0x242c1ab87710ebe 0x15cc2d8848313ee))) (q (q (w 0x1b9465480128ee3 0x133c540490b8de2 0x87c10c8a9092ef 0x16c450584d893d7) (w 0x147c28b887e9417 0x286628f87c68a2f 0x1dc2511c51f110d 0x1bc437086e30c1a)) (q (w 0x289a3b8c6e50dda 0x11845054a2d839a 0x14dc1898919076e 0x1dc430685730a76) (w 0x1bb437886e10dc6 0x118601e86e512d6 0x20f442289f71085 0x1c429b84090906))))) (q (q (q (q (w 0x129c5488357074e 0x784037801909be 0x4a421681450296 0x1dc6244803d01e2) (w 0x118441ec0911469 0x118624481330ee2 0x15cc29d83130ed5 0x1b8c30685b10c9a)) (q (w 0x25ac37686f10dc2 0x28b436543138dca 0x10244228495057a 0x641908a9100e2) (w 0x22c04d831301e2 0x134c32c806f0122 0x1224099846109c2 0x1a042988b2080e3))) (q (q (w 0x27440a289cd03c2 0x3ec189c64b06ca 0x1c6099803d00e2 0x118600c823b0a2d) (w 0x2c042308a230031 0x1c4582803d0296 0x29341bb8bdc88c3 0x3ec3258aa3083e)) (q (w 0x1224099807108c2 0x29241ac8b7480e3 0x5a40b581671592 0x5ae0998817007a) (w 0x4040b581591849 0x1bc437086e30a76 0x1c424481330dca 0x5ae099883d007a)))) (q (q (q (w 0x2dd44be873f07a9 0x1a4368813915a6 0xa9c161810105c6 0x1bc68a84a71522) (w 0x52c0ed824d04c2 0x10b455581450292 0x5ac00680f10252 0xf403884890266)) (q (w 0xd9434089cc80d3 0xf403480fb0956 0x261a034c0710266 0x16a42eb81cb0aee) (w 0xf4439f89bb13e2 0x32a436886d30dae 0x221429d89b305c2 0x21ec42f880510fe))) (q (q (w 0x8ec00c8aff0a3e 0x12240a58b01160a 0xcba0b5c069007a 0x30ac23f8413183a) (w 0x5ac07d84ab1546 0x4cc01e807100d2 0x253c42240698912 0x5ae5f688ce80e3)) (q (w 0x1a603484890c91 0x76e30085510ded 0xe4c3ee85510ecd 0x93639483191582) (w 0x1d7c0ed83530ded 0x134c50b8ac906b3 0x1f742a880ad075a 0xf41f181330202)))))))) (q (q (q (q (q (q (w 0xc4a056c39f00d2 0x2b407d803d0266 0x15442a985e28627 0x574488864887ab) (w 0x2ae41d88aab0122 0x2b0c560838b0372 0xf5418981330956 0xf407d8aa507c6)) (q (w 0x310a0aec069015a 0x2ae41d88aab03c2 0x57450b847d0f26 0x2b407d8aa507aa) (w 0xf4034813307c6 0x221c60887c6815b 0x57600c851f110a 0x90454343138906))) (q (q (w 0x2bf42f38385180a 0xdac1c585950c76 0xc4c57d81330dee 0x1a40568af70c8e) (w 0x18ec10985e8870b 0x137c04e833511f2 0x2bf40788129028a 0xc041c2814b0266)) (q (w 0xc4c2588afb095e 0x1a40568af70c8e 0x4ac2da4385807a 0x2bec1808385001a) (w 0x191c18984af0962 0x2abc01e80ad15ee 0xf432383130962 0xc4e0568afb15ee)))) (q (q (q (w 0x57400c84951445 0xd545bc803a82bb 0x191c0ae403b8b26 0x52c19083010076) (w 0xc4c29b850109fe 0xccc57b803d00d2 0xee09980ad15f6 0x2862189c5350079)) (q (w 0x22120aec01902ba 0x2a6a199c87f086a 0x13fc57e83710252 0x1b421aac03d15ee) (w 0xe1633d81cd14fa 0x87452882990c89 0x5141c28b031a6e 0x2c041ab805700ba))) (q (q (w 0x21fc57f853b07ea 0x4ac00c851f110a 0xc4c323815d06aa 0xec1f48afb15de) (w 0x2bdc099803d00d2 0x2c5c5814385815a 0x136415f827104ba 0x1e2c14c855d0666)) (q (w 0x1b440a281dd0e5e 0xb0416f8103001e 0x2c742b885e1054e 0x110c2ee863d0c82) (w 0x4ac1c284df07fa 0x14ec1aa800d0082 0x217c43f888515fe 0xb5c0ae851f10f6))))) (q (q (q (q (w 0xc4c0a486470032 0xec1f48aef09fe 0x1a40998af715f6 0x1d7201dc0ad007a) (w 0x2a04598410381ea 0x23c2894271899e 0x40c20e894b139a 0x4cc07d8aa30c96)) (q (w 0x1f92199c0ad0076 0x25821aac877161e 0x14744518a310396 0x15ec2bc861506aa) (w 0x26ec48186350c6e 0x9b417186d30daa 0x355c086800f043e 0x2bb455589cf1a6e))) (q (q (w 0x2a8c32484210c0e 0x120c1ef813301f6 0x2bd415e83750292 0x2b042e185af15d6) (w 0x12a45be8ae71586 0xf401d80690a6e 0xcba1c2c0ad0666 0xf423f814912a2)) (q (w 0x12a463d8ac2886b 0x2b9c1c284350956 0x1a409980fb0666 0xcce01d80ad007a) (w 0xcbc07d853508fd 0x2b401d833307de 0xee099803d00d2 0x1a61b68b3909bd)))) (q (q (q (w 0x1d3a056c66d05a5 0x1a452680f10252 0x12e2199c31b1a2e 0x1186199838599b2) (w 0x19840d88063014d 0x10e430986e70b0a 0x2d6c32785d707a2 0x20bc07585b11552)) (q (w 0x1e7c41c87f90fbe 0x11ac41f87c11086 0x26ec4f88675041a 0x1b5c0ee89091362) (w 0xb8c00886d10da6 0x2e415382c102f6 0x109419a88f906ea 0x129c26f8ac907fa))) (q (q (w 0x1bc0a181410606 0x2ae41d883ad1522 0x5242418557097e 0x12bc31480190296) (w 0xf429b84611726 0xec323853f0266 0xa64204883a80c7 0x22f44b3856b11c2)) (q (w 0x18c2a888c113da 0x14dc29f814b08c2 0xec099803d0c8e 0x29e15e89fc80c7) (w 0x14b446b87d50f66 0x5ec52680d304a6 0x1a426e806f0286 0xecc2b7844b178e)))))) (q (q (q (q (q (w 0xccc25b8d1715c6 0x32fc0a58a170266 0xec2c586470a7e 0x922034c03d00c6) (w 0x2ecc2c485e903f2 0x32fc29f8b4500d2 0xf4031814b0c8e 0x23844cc40638076)) (q (w 0xc0447888c1117a 0xeb4037808b0636 0xec2698ab90762 0xf427f850109c2) (w 0x1a41ea89a680d3 0xe7c01d803d00c6 0x2c0c0e686a080c7 0x2bfc193817b0332))) (q (q (w 0x2c0411d86470a7e 0x2bdc01d803d0296 0x1a60318b050266 0x5720eec64702b9) (w 0x14dc1938c391676 0x191c4d3853f197e 0x18c57b8afb00d2 0x18e01d8133007a)) (q (w 0x102c63e815f1959 0x31e45d540698646 0xcd218dc53f02be 0x3c42408249159e) (w 0x6645e180af02b2 0xc6c4938cad168a 0x12ac2548ac306ce 0xc8c1d9805700d2)))) (q (q (q (w 0x4cc01e8b671316 0x2be031803b0aae 0xc6e20e847114c5 0x3312199c31f1495) (w 0x15c04e8ce30686 0x14fc1c2847109be 0xf40a585370c8e 0x2bc031864b1296)) (q (w 0x1a8a1e8c1330076 0xf407d83d10a62 0x237c61d43d180c6 0x13fc180831f0b1e) (w 0x12ac6158b7d0a02 0x18c01d803d07a2 0x14741e387a887a3 0x20c428e88348817))) (q (q (w 0x112e3a687a4883b 0x228a230c9b306a9 0x118428e83c71952 0x241c36989bb08c3) (w 0x52c57a82bd0896 0x2df457586710292 0x2bc1e88063007a 0x104620882a48913)) (q (w 0x118433844af9296 0x34068841088c3 0x71c22084271296 0xf40a5853108fa) (w 0xf4407d803b0266 0x71e2448063015e 0x104623082a71409 0x112c23e86070542))))) (q (q (q (w 0xf40a4814b0a62 0x71c244806301f6 0x1fa20e3c0af07a2 0x259a1e8c7e50a3a) (w 0x102406f81991456 0x15c445185e9043e 0x240c1aa86370a3a 0x1b4c36a83cb1376)) (q (w 0x2dcc2d782df1356 0x2bc5758af5057a 0x120c0a48b7d01f6 0xec03185370952) (w 0x1dd21aac03d038e 0x118631b840996d2 0x1f543e082530a59 0x118415382bd0542))) (q (q (w 0x8a4038448981f6 0x15c424487b9108a 0x3094238817b0ad2 0x3ec0068a7b011e) (w 0x2b0c241814b16fa 0x191c29f83d50a6e 0x1bc0e3803d0076 0x4cc1aa864b1296)) (w 0x48980c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,1753174),(15,74961887142613322434355294),(17,13423141001),(18,13356040329),(25,1089972277175771305),(26,14630510679),(29,15436537951),(30,1835103),(31,20106865603577940070655881082380099590),(34,3724368744495445259213762556098501381221564482),(36,11677712430),(39,66497856824778177679360139),(40,918845935957803149),(45,8486466158036507517062),(49,117661704314975),(51,386577386038278509654456906192164514570246),(52,8523368657784717525126),(53,126037453499358649667264538),(54,72845492303143909704466573),(56,9150409314959325331504),(62,132502963167313),(65,74961887142624318423048286),(66,1085487920612253835),(76,932345739924816007),(80,10478165015062468829203),(81,172627016982570),(82,13651113095330943262770),(83,4464323755912596693006),(84,12322888959833724805134),(86,29058482202),(87,114363102322783),(93,14362787926),(95,6937420966373282454330931436748870),(96,777460802746683379178566664232),(98,481911551562039310),(102,235307770495002),(108,508965587939622960),(110,114363102445713),(111,1094498417932353582),(112,544757697290793402271590924428),(115,3547184),(119,1085493415955988624),(128,8486515704233438339277),(129,69521315270132644193656966),(132,13577312602188029493265),(136,3800452647788931833870),(138,74962256289190918019096670),(151,6308642858),(153,12282028127),(154,1089956879851757596),(156,1089970077414260850),(157,15369633904),(170,247607957162471252242194317318),(172,91819019944070),(173,94018043199622),(174,1117025762857828447),(175,124804368777350),(176,2312459644814741122330857843318818),(177,19109680895795185690677187267669344262),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,8929260026117017501752),(188,194621209362531),(191,1859795),(194,58830180728879),(196,128107534688406),(198,10846928735012546469894),(199,1360184403841900582),(206,40214015220313265727342513293508411430),(207,8523413684433464967302),(208,73148498417721920294600872),(209,1035927981128999046),(210,8412526042313250930856),(214,614091403925358338892200599599),(217,127243279689435022388150280),(220,1884387),(221,74962330121229603585056975),(223,1040455771018895529),(224,1121528813870252208),(225,1040455771153162409),(227,131955355476063),(228,4169446095850024706065),(231,132506721845420),(233,2150183021712667094620374800023562),(235,11678351531),(236,11544125578),(237,9150670554527931392200),(238,1117013118474109023),(240,1035943925054292115),(242,3166841946426044148032764345832170247262806042),(244,100949106390483070995275783),(245,15385070972624821370892),(246,1026919682966642856),(250,1121528813870096557),(253,132506721951920),(259,51680335159311),(273,58827093696538),(275,11142189231282564972561),(278,1080943078694838315),(281,981902926401323098),(284,58827026341902),(286,2271877479334687806636249575604240),(287,64987400589598832329089163),(291,1121529912375042229),(294,5030634338326197156985587644367055),(295,329428892308288283059520311762498661531654),(303,1540282755446235158),(307,101717040849042),(308,16175112368),(309,133053122240658),(311,51680804986897),(312,4888630235815050012419263817187534),(313,819741454247182390),(315,99517547561103),(317,101716839293074),(324,1630361895557480459),(325,1089990971155439762),(341,120410952851598),(351,1085463729074913426),(355,16644513974),(356,175925618925585),(362,51680402292762),(363,1548444),(364,569519219266552935536223912070),(377,14794739153262386675778),(389,36573216146145013569626134),(391,132506655072457),(392,57491443542417847953778846112267059206),(393,14564335711),(394,247614002861602096447494873094),(395,6937391252185562137352696987500616),(397,5030631862748350032120946129264840),(398,132505044328583),(400,14831837208),(403,8523413693231168536710),(405,136355684065397),(409,8523391177982482243785),(410,116010826260627),(417,12416573609),(418,13577312603838975057999),(422,436896997912944662),(423,136905439715529),(426,990911778749079647),(428,74962293182697762505490639),(431,127007620407462),(433,12175256455500821782538),(434,120410416005259),(443,968374536943911051),(445,68916926151810173283926151),(447,175925551767569),(448,16644489273),(449,995415378779332754),(450,9150666051479267909830),(460,9187527987483609186358),(463,14631485535),(471,65894427117316265315844242),(484,18777373921608059924081185396179214370),(485,8929206029652008542303),(488,981897978934190108),(490,16175112400),(493,1026937277300465809),(495,1035947774887903327),(496,126451958202425),(501,1080977169931051089),(502,75264561576132708304052391),(505,1450078),(511,2028466291749516060052333485178886),(513,4243215057748501389391),(515,65592158647310226220613776),(516,3088440),(517,8043428996612488831055),(518,12470404365078758055954),(519,12470512451469814947858),(520,72543592885137126380527633),(526,981897980142149678),(534,932345739924947091),(538,4665501444231675466413685406220383),(539,53332421509168),(541,96768768688273),(542,4361238061868040971532107659731082),(546,7859263338288086687922),(548,8486150848334338334799),(549,981897978128883728),(553,936862535235256395),(555,1089971726882881671),(556,72846340947973834312122568),(557,8080642278821190549639),(558,1117015863359905820),(560,66527433523256),(561,1117012560865607769),(579,122408203798455938494070850),(580,990906279512858719),(584,114363102478407),(587,34156176271749087689605160),(595,1080959577745129486),(598,9187568539678377894089),(599,38385819606440842048797147124055752838),(601,1117015867454570701),(605,1121523314097201318),(607,75264044999738604926918859),(616,118207634554904),(618,100615448510488),(629,1044962122311327951),(641,1026942225773822109),(643,1026944424931295389),(644,8412728726288929980573),(646,123160135155868),(647,1094495120471548054),(649,73148498413213370851410063),(650,7785422939),(652,1585333595798102089),(653,12618090910408166268998),(656,106394622693045905440645214),(670,194620672491619),(671,1982691),(672,134706416476340),(673,136355079839911),(689,508965588745044048),(694,100949106403997718168084494),(704,9187564041576979701936),(705,13282160193960348811304),(706,297137347494716228791800496162),(707,891425031574052344718489354278),(716,1080992019110232232),(717,9150670554525783654568),(718,9150666051479267508390),(719,8523377664984039940300),(729,153825742750172195952898288667683769876514),(734,8892357580805170086086),(735,12322906976431257542726),(736,277331515939561726010775109666),(738,124806650757288),(739,16108069036),(740,131957301805227),(741,15906611372),(761,114860719424482289828716573),(780,13724918087124272185396),(785,114363102478481),(786,7933045803833653018759),(787,599232500292500697545736077446),(801,1121523865060548665),(805,986406528176316550),(810,3539038),(811,14351864145614343323654),(812,8486466158039661658246),(813,932341339932147846),(814,14315123789751604543522),(815,14942159955973048975366),(816,15089733908562725388294),(817,15089887040847405711394),(818,127008760782983),(819,1008902534268666006),(820,1026944424931451080),(821,3468402267055859253274),(822,3547451),(823,936862535571259531),(824,1080983771161690207),(825,3350799),(826,3481873),(827,1089984369185931311),(828,3449113),(829,21475221521),(830,73450730012249808406995078),(831,3318043),(832,986407080079843475),(833,3416349),(834,3514653),(835,8486488679886492393677),(836,14499591230488700059682),(837,9187564043776405405867),(838,96217066496016),(839,3187043),(840,9187573042176412975271),(841,3186983),(842,14462490573459618586630),(843,8043428987816060264527),(844,1121523315976560841),(845,3187015),(846,127008090284167),(847,118209245298823),(848,26391433527334),(850,3375152),(851,968374534997622918),(852,232756908816962640674497576974),(853,3547439),(854,972895730972352647),(855,1040432681274704047),(856,1013423729169260689),(857,136901546647641),(858,1026919682631098536),(859,968374537145409671),(860,73147612793828306105860143),(861,34760565169384181473787918),(862,100059182391339),(863,5030639288877022623496438497558675),(864,3547447),(865,117659959222411),(866,6308642842),(867,1859699),(868,43433863757841),(869,8929007824536944967726),(870,1878133549724729436),(871,80273610948675),(877,3547457),(878,14942313105852063088706),(879,2028448957264014187361744988487686),(880,1035908187906162790),(881,1089951383434608754),(882,1080944184179867760),(883,15052993570294320398402),(884,702641815480746012),(885,4169428061659701911574),(886,1116972981198831736),(887,1121528813870399686),(888,80273610948714),(890,3383631),(891,132506722107595),(892,3514703),(894,68917073721254765286047891),(895,3187027),(897,64685206127272410331078795),(899,100949254004974105169363023),(900,4464621029225822289945),(902,3449175),(903,3514711),(905,3383643),(906,3416411),(907,3514715),(909,1026919683100868776),(910,9187564041576107335884),(912,96768768704678),(913,486442092378849309),(914,130305953980587),(918,968374534997680271),(919,3383655),(920,981863890114289680),(921,3449191),(922,3481959),(923,824243403734728790),(927,3383659),(928,3416427),(929,1711431087567953971),(930,8265136755452319170704),(932,101167352037514),(933,132505110683753),(937,62266099870727869073277062),(938,7785513054),(939,119852942090307),(940,981897978934050843),(943,8486479672687237652682),(944,3449203),(945,297140974714950986839901093940),(950,1026938926433427591),(951,1085489020191482032),(953,100067437764751),(955,1121523865262686420),(956,133606837706953),(958,133603012305043),(959,481935743771099215),(961,136343133143062),(962,8486475169637500305608),(964,770096),(965,3383667),(966,66528171769948),(967,3440734),(968,3473502),(969,1026942225236975816),(970,2454431560583041301546289728946210),(974,1914091971287842864),(991,80273610948632),(1006,132506722107596),(1011,963856088674541596),(1021,119857237205085),(1023,819735405792378934),(1025,132505111461993),(1027,927821796849270862),(1028,5050921702712394336472547949453512),(1029,4464621029226762076208),(1031,981864992377716826),(1033,1008886590141939808),(1037,9187582063672540201140),(1039,6308692016),(1041,9150512881256066981969),(1043,1089984367642452046),(1045,2621617),(1049,1089998115766198441),(1051,132505044328590),(1082,206716307021912),(1092,96725208226832052948164622),(1093,4243233078744483184682),(1094,1121528813870317752),(1097,819734300642910255),(1135,1094495120471548102),(1136,95667176218673),(1137,12322934001327489499206),(1138,196819561537603),(1139,131949516423225),(1140,196819561537571),(1141,125359158403281),(1142,113813011112078),(1143,66528238862361),(1144,1013422079767593006),(1145,136905573990457),(1146,9150621011627119288416),(1147,1117019166458298457),(1148,1089987120582672534),(1149,13208413754460270542886),(1150,73450656270314461604733078),(1151,7933036814229268979851),(1152,1089937638129803373),(1153,3449209),(1154,3088705),(1155,175929444204561),(1156,3383599),(1157,8855094760100280189008),(1158,3383390),(1159,1360145914492403726),(1161,53332622934096),(1162,53332622901328),(1163,1089950282781990928),(1165,3383611),(1166,4243233078744483151910),(1167,886437913989574825051809439842),(1168,4464634545523806421080),(1169,123159664599129),(1170,8486321992267675230262),(1171,74962256293719262832951494),(1172,8929206035155875651785),(1173,8523422700980246069390),(1174,8412692695292820635790),(1175,7248511024),(1176,136351119769643),(1177,1661854653933240358),(1178,12618090910408166268950),(1179,8855419025868775497821),(1180,3506270),(1181,4464621025928227258424),(1182,127008962691278),(1183,1360145914559586318),(1184,111225640025567413313937456),(1185,124523824041332733221929008),(1186,7637848342013284106256),(1187,1121528813870399654),(1188,1013423728900579470),(1189,118209782169742),(1190,1396182408629731366),(1192,121510666248348),(1193,123159933321309),(1194,2434178864865653283477311055216692),(1195,132506722082992),(1196,118211527385238),(1197,36574175489444981777039408),(1198,72846267160992591470190726),(1199,70125741106289679358845018),(1200,3221569562),(1201,21542354986),(1202,1121528814205984944),(1203,1044962122311065775),(1204,1040455770549117063),(1206,6715258910908740976686),(1207,6715272446999947296814),(1208,702611574951075868),(1209,3514721),(1210,2892097),(1211,70428415490241984489775310),(1212,3481935),(1213,3449143),(1215,508965587872096273),(1216,2892123),(1217,3416379),(1218,486440442910031901),(1219,4237634335697963120381636660080641146035175458),(1220,8412728729038447321295),(1221,1040449725382910154),(1222,75264561576132708304060583),(1223,1008923428546789520),(1224,3481903),(1225,252227970566242318),(1226,8264798949191549976654),(1227,6789226075725338370219),(1229,1008884938055467054),(1230,1121523315305275561),(1231,1585329197751697487),(1232,1026944424327389391),(1233,13577348635934797389872),(1234,13208332681419566997542),(1235,8892371100401353335003),(1236,3383607),(1237,66528238829624),(1238,247725470517501974),(1239,252231818924048406),(1240,3383639),(1241,131955220652110),(1242,1040432131183337622),(1243,9150593984536427307062),(1244,2892119),(1245,3416445),(1246,9150404814659709632569),(1247,96768768688143),(1248,1117015865104793657),(1249,113811266068650),(1250,14315123807345938333762),(1251,6510313560),(1252,436899197539975197),(1253,84672462856331),(1254,824241204979908742),(1255,96217603424395),(1256,113811198787734),(1257,247724370334785558),(1258,26391433494542),(1259,9150283194377475915866),(1260,2892111),(1261,7584071727),(1262,8486322025256245641350),(1263,1044962120432017583),(1264,1040432130981970062),(1265,73148498570860252624249006),(1266,8929260079443331440723),(1267,1008869545362612320),(1268,972895731307430035),(1269,1080957378722119729),(1270,16711983288),(1271,132505715417264),(1272,3481969),(1273,8892357587952868196564),(1274,1080987070167130256),(1275,36574249303445074409619530),(1276,127007553347719),(1277,172630506594330),(1279,569518312424582728630970433670),(1280,981898531508961418),(1281,833263249520951440),(1282,3121208),(1283,7785381944),(1284,3800281511003024400398),(1286,508965588342390826),(1287,69519986919880963575038067),(1288,15906472108),(1289,3355836442),(1290,1878064824006098994),(1291,1085491220020134095),(1293,3122240455364105195389349438561857214248787978),(1294,2028404384168011861222355525255174),(1295,12765628834750780792858),(1296,3416435),(1298,1085489020795486384),(1299,26391433527310),(1300,4908912642396202648349303235002568),(1302,58827093696526),(1303,936862532081139847),(1304,539769061058762446553242501160),(1305,1666398390298755122),(1307,9187573055923462799573),(1308,752131377562066966),(1309,51680737886233),(1310,931039112868096016611281748041),(1311,594245071879327059109264850984),(1312,16643465271),(1313,3758440474),(1314,119853881761885),(1315,118761685573767),(1316,100617059229834),(1318,1116993322700849286),(1319,136354474958935),(1321,208915330392156),(1322,1080981022584717456),(1323,981851245260513335),(1324,10335928343),(1325,72543814313632103021019278),(1326,120407731691654),(1327,136354475982937),(1328,13872496541113814548536),(1330,63225677144090),(1331,963883576465236046),(1332,63225677144086),(1333,30239925411862),(1334,3481963),(1335,486447590205153306),(1336,96218677321870),(1337,172631043530778),(1338,792729753228730503),(1339,1103483076057931942),(1340,1103514963975757970),(1345,1089994262777110615),(1346,96768768655499),(1348,74962256293718159898493070),(1349,562165746292053944971454513336003915743298),(1350,136347495292971),(1351,1103507267192979656),(1352,131953073455153),(1353,13872496536164938219545),(1354,131951059410991),(1355,1396207697464320022),(1356,208914793455708),(1358,576949579437753854169768378502),(1360,69521130766643865874161798),(1361,8486470663288824971398),(1363,120410684440718),(1364,1657386792460615728),(1365,8486326530506415587462),(1366,1040449725315760270),(1367,8412728729038447386824),(1368,11585672290854423691311),(1370,8412710711340798935190),(1371,136905372336297),(1372,114363102478511),(1373,1085485721589465289),(1375,1080963428250878096),(1376,74962293209726508034818248),(1377,1026944424662982860),(1378,8265082711149895884847),(1379,8966158070098450620623),(1380,1121521666642092236),(1381,8523391177981945307337),(1382,8855364996965891448886),(1383,16644513965),(1384,8412728725738905714838),(1385,1035926881885814886),(1386,9187568547375831777492),(1387,136903694032953),(1388,75264635363109006095352008),(1389,75264487681039784630943883),(1390,1914089222441615402),(1392,113813011087535),(1394,119861331779735),(1395,125908712800351),(1396,9187564032779745624237),(1397,1117012568180719711),(1398,8043708237934213775455),(1399,1085492869623087313),(1400,1121529363693240532),(1401,981897980679020598),(1402,119860592631832),(1403,119861130412127),(1404,1121529364297220297),(1407,117661569466463),(1408,963883579619401744),(1410,1080981572138434655),(1411,131948911910955),(1412,282280555275775397087943393298),(1413,118761685827727),(1414,100067235536942),(1416,1711429987989151773),(1417,133056410607751),(1418,226506979500124),(1420,963886330949066886),(1421,119310837670039),(1422,136905573990569),(1423,981883686357368922),(1425,53332421525578),(1426,1121520016703504534),(1427,9150670557827942441133),(1428,1630365194696540234),(1429,132505110650929),(1430,113647919311233919278841905),(1431,113650834045464184061886489),(1432,1085495068847743184),(1434,1040449725517127830),(1435,6510305368),(1436,114363102093451),(1437,9187564044322335940742),(1438,1693419987324829721),(1439,13208386729564038815782),(1440,13577312604388663763017),(1441,13577312604388730871887),(1442,1085494518957400233),(1444,121502545199192),(1445,1035925232752582790),(1446,3407966),(1447,53332622901277),(1448,1396179110161997862),(1449,511804786775564539325184919369362681987138),(1450,63778922938460),(1451,9187564043226448634064),(1452,113809789468811),(1453,59379802374192),(1454,8855473044873370263623),(1455,1117005963795832910),(1456,119857237680263),(1457,1049448126799470726),(1458,63225609789462),(1459,125908511481958),(1460,3547192),(1462,118761685926023),(1463,114363102478471),(1464,128106460790951),(1465,8892393607397393498168),(1467,8486466158589753508040),(1468,1121523865061089449),(1469,616567892894588977933727752392),(1470,1121520017039089872),(1471,123709823778905),(1472,8966158069548157690003),(1473,8486331036855090659496),(1474,1914089222441812010),(1475,130307229155533),(1476,75264524642109967228846280),(1477,13208413754460270772294),(1479,1121523315976634537),(1480,508960090515767375),(1481,1121523315976364201),(1482,15089945614031377539106),(1483,8560329705974331457736),(1484,6308577306),(1485,1121530463808970968),(1486,1855536379099578448),(1487,7600761199081552584785),(1488,106394622638968621897597020),(1489,17780452892580513814275791073520713762),(1490,21475827737),(1491,7302553858654636807934968194465862),(1492,75264118786712700272099528),(1494,100615380738099),(1496,1040450275608510671),(1497,1121528814205984976),(1498,1116978477548707933),(1499,66528238829593),(1500,827009236169686802115452338255),(1501,1441214006856900633),(1502,9187564043217656332380),(1503,114363102478351),(1504,927827291655610446),(1505,72846304009446391815987376),(1506,770104),(1507,123709353738286),(1508,130303940485286),(1509,69521130771167260804972683),(1510,569518312424587249826945130696),(1511,8855486620551492485288),(1512,7785381936),(1513,544998782937727005),(1514,1666466560019808338),(1515,1035883995898519639),(1516,15906463915),(1517,69521315274641193637101768),(1519,1094493471136735379),(1520,981897974706192413),(1521,1117015867454546120),(1522,1711504762094714937),(1523,62129386946608),(1524,508963937866678320),(1525,229255758569564),(1526,66528171720760),(1527,136354476007629),(1528,856719797112265680849350508615),(1529,8929206035155875692742),(1530,1630427866859126826),(1531,8966090515553747280019),(1532,12322848430735546228806),(1533,8043708236831480209423),(1534,916177787583101432530488442964),(1535,1630361895557636173),(1536,1012658830855501803807421095942),(1537,1121530463808970936),(1538,8412544060559849750675),(1539,118761685827719),(1540,27649310768),(1541,101167351947411),(1542,747788327321254800621033611302),(1544,66528171720729),(1547,1085492868750647503),(1549,8117553797862142460053),(1551,1247046469598402444110914919839952431605977935049799202810015844524104),(1552,1094493471136465043),(1553,8560329705972183711912),(1554,1089971726278901906),(1555,9039994568394855858318),(1556,1121523315238314134),(1557,16711983320),(1558,1085481321462112361),(1559,995415928132460742),(1560,136905574121529),(1561,111834788989416825252872242),(1562,1121521666105204940),(1563,116009685147786),(1564,8560329705974532849870),(1565,9187568547375831818456),(1566,75264561580636860640370904),(1567,1859763),(1568,522480785271013458),(1570,1121520016703463627),(1571,616567288431679170618536394952),(1572,972895730904776839),(1574,1116992769656299574),(1575,8412683685340961161351),(1576,1445717609974202416),(1577,21475827765),(1578,1711499813621301326),(1580,21475270681),(1581,14905419600110645796898),(1584,1360166255457402894),(1585,1085463729074946190),(1586,113254932619319),(1587,932356186829086859),(1588,981904030141407378),(1589,8486322025257252274310),(1590,96218408665226),(1591,1008927827197329617),(1592,1085463728604979342),(1593,114363102445743),(1594,614091105974070521880817033383),(1595,1049465169229701263),(1598,972895730300936330),(1599,8117553796212875042955),(1600,133602945056915),(1601,8929151952371149709393),(1602,936862535235526801),(1604,3800277003003874123790),(1605,98416425255046),(1606,788212957448323207),(1608,828762948495360138),(1609,824254949210833034),(1610,96218408771726),(1611,8265069165717538734161),(1612,208914994782253),(1613,30239120105494),(1614,66499000698579723998519450),(1615,66499000698578074529382538),(1616,1040432681274695830),(1617,62129386946577),(1618,1121523862846480534),(1619,62129588273200),(1620,62129588273169),(1621,788210208669253766),(1623,657601420891463735),(1624,69823804979453883109982342),(1625,9150675058121249792105),(1626,564555066033151200969620537478),(1627,1116991675178483832),(1628,208914390556701),(1629,100615649910926),(1630,1089988765688963158),(1632,1094498968359288949),(1633,1044962121573064870),(1634,74962256293718160435437736),(1635,1026919682631073959),(1636,8929151952371149840465),(1637,1090003059340124272),(1638,1116992770998689846),(1639,1117025760709615670),(1640,108203325485551235583762502),(1641,5050926655077383331691285249196232),(1642,136903225057464),(1643,1085481873164337325),(1645,968375087236792467),(1646,1040432681274720431),(1647,114363102224523),(1648,1085495068646301872),(1649,1040449723772100783),(1650,1121521114201645228),(1651,1013428127618687177),(1652,1785971),(1653,75264524642109965081100456),(1654,2434166482744992868098160277864488),(1655,8265123242997524987979),(1656,9150620988537844391975),(1657,74055635715979087561023695),(1658,1094502817254269129),(1659,1094495120404390089),(1660,96217603334167),(1661,21475762223),(1662,11142869348493644128270),(1663,66526762164272),(1664,828762948562706598),(1665,132502896590993),(1666,14942313113000029519938),(1667,1040450275608486038),(1668,2434178864865948503441732438204450),(1669,15052993577442286829634),(1670,932341891634380939),(1671,8523413693231168536719),(1672,69823878775441777262977166),(1673,986402681496125579),(1677,113811198754843),(1678,1657386792259280913),(1679,1396207703839662130),(1680,8412728728488490205391),(1681,940939005888312295069405503514),(1682,63228227280922),(1683,436900847009005597),(1685,13577312603838504894481),(1686,1085497266528444561),(1688,172630506618927),(1689,1080981565830078553),(1690,14020606479783776976986),(1691,1085468127255666827),(1692,8523422700980246069387),(1694,9150512881256066572303),(1695,1067478468093370536),(1696,85769021251611),(1697,123152886505568),(1698,8117553800061904306330),(1699,74962330049164858022953054),(1700,6937153602757642903437406078885910),(1701,100949475365900790123339790),(1702,1540348726613663766),(1703,1049435481946030249),(1704,571997215260455925765106925736),(1705,1080930438539321431),(1706,14020615486986320289900),(1707,9150670554525783679148),(1708,487301631484064890391735115939970007236679),(1709,118209849516210),(1710,500935525389704190307272558964863886819345),(1711,21073584178),(1714,1094492919300546707)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2399982 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x338c1528279080d 0x2d14244809d0332 0x191c325853f1296 0x52c29b814906aa) (w 0x18c07d80af0266 0xd560e3803d0076 0x30f457583cb11dd 0x138401e85310642)) (q (w 0xf541aa89a7015e 0x2be01d81c7007a 0x11fc30385670549 0x2cc4298840788fa) (w 0x18c07d8355015e 0x71c01d803d07aa 0x7344998aa880c7 0x26845618ac6815f))) (q (q (w 0x27ca0e3c55716ce 0x20fa077c03d01de 0x2aa43ea87b3014e 0x2a4403880e70eb6) (w 0x159c3bb80ef094e 0xddc612817b032a 0x11fc23e89cd0826 0x2c429a85330d02)) (q (w 0xf4325894b00de 0x3ec03183b70266 0x2b3c50140718076 0x15c415085e512ce) (w 0x18cc12985390b5e 0x240c51985f50c9e 0x1b54453878b1376 0xb7c27786d10da6)))) (q (q (q (w 0x2bac1e582bd140e 0x2bd41fe84431736 0x2b0c0a4847d07a2 0xf41f483f515de) (w 0x2b9c01d80fb00c6 0xc4c03140a780e2 0x33c06884ae8163 0x52c52a8427001a)) (q (w 0x18c099803d014e 0x3ec03880b108fa 0xc8c56840718076 0x3ec03883d716ce) (w 0x18c01d8557007a 0x16246518b0480e3 0xd3c5cb8b010ae2 0xf40ae853f0296))) (q (q (w 0x1c403183b70076 0x236c18587d6814f 0x235c18587d481df 0x70e0e188328617) (w 0xc2c2ce817b015d 0x23c401d83b701de 0xf8c54883dd07ae 0x2be031803d07ca)) (q (w 0x43c2498cb9049d 0x26ec03a896108d6 0x1f5c2538b071362 0x22fc3da87f311a6) (w 0x1b44369882110de 0x15c415382e317d2 0x2a44057863d0c82 0xf8c03883b711e2))))) (q (q (q (q (w 0x18c1eb83dd07ca 0x29c29f81c3007a 0x331203ac3fd0076 0x29e403a819915b6) (w 0x38c1da84df0606 0x2441b2812b06da 0x52403183e507c6 0x1c401e80b10032)) (q (w 0xec053853f0386 0xf8c1db81331216 0xf4053806307ca 0x106c2a889a080eb) (w 0xe9c1d484df0ad2 0x1d40788129028a 0x29c031803d0a7e 0xf403185330076))) (q (q (w 0x191c038c071073e 0xa84577841080eb 0x52c30384150896 0x2c407d847d0292) (w 0x18c01e8ae715ee 0x23f2053c07100ea 0x29c00c80fb16ce 0x1c40318557007a)) (q (w 0xee01d8075006a 0x18e00680c7193d 0x2b0a038ca050c9d 0xda4034407586ce) (w 0x3302053c98b0b3e 0x2be147863304a6 0x2f3a058c58f12ed 0x167a063c59709a6)))) (q (q (q (w 0x934077c98b0712 0x9366698ad88267 0x93e3718c110f7d 0x137c094812b13ae) (w 0xaac0b4428f897a 0x179c04e858d0492 0xa3c1c5836b0dee 0x120c01d819f08e2)) (q (w 0xf4561853f0296 0xc2e15e8b72833f 0xc4e01d885d0f86 0x52c33b8d3d0d75) (w 0x12021aac8d7007a 0xca433280f9154e 0x1e820cfc53f033e 0xec4b788570472))) (q (q (w 0x1046037803d0296 0x6b2244c16b11a1 0x6b601e814b0d72 0x6b4249c6cb1089) (w 0x10440d6ca410912 0x107c23984db028a 0x29ba253c483051e 0x215442b882d0a76)) (q (w 0x4340d6803b10b6 0x1e8411c882c895f 0xf40a5803b10ae 0x51403781ad0473) (w 0x16bc25380f9095e 0x120c0cf81db1582 0x1894655419f8b9a 0x514155812b09b6)))))) (q (q (q (q (q (w 0x3e4239828e835b 0x93c37642ab8906 0x254047828f083e 0x6b624182ab035a) (w 0xf0408580db0dcd 0xc0c32e839d006e 0x195c33081cb00de 0x44c16781450902)) (q (w 0x96c07180e901ca 0x19e45b28a6504da 0x235c3dc891b0dea 0x231c3fb8cb70fb6) (w 0x221c46e882910e6 0xb8c5b986d10daa 0x163410f82411482 0x135c26e85e70626))) (q (q (w 0xd5c0ed838b0dee 0x524241819f035a 0xf456183750296 0x20b403c823881b7) (w 0x52c01d88490f42 0x333c5db419f807a 0x93e01d885d0f86 0x5ac50489171355)) (q (w 0x1ee2155c03d0296 0x52c15588d11412 0x36a155c493007a 0x13740a240db87aa) (w 0xca4147836b013a 0x52c24189270636 0x27601e8ac30a7e 0x1bc437189f70dc1)))) (q (q (q (w 0xd5c1b586e50dda 0x6740c386ca8627 0xd520cec03d0296 0x12240ce884519e2) (w 0x27401d819f1482 0xf1c654409d8906 0x212442b87a1033b 0x332c4d5431b90b2)) (q (w 0x245c1e3839c86ab 0x1bd44818635104e 0xd5416f86d10daa 0x236a1b5c03d0296) (w 0x221c46b87b9033a 0x1bc18d8a4106d6 0x137424081450606 0x2740d6835709ae))) (q (q (w 0xf40a584830076 0x137c1c28312813b 0x3e4239813f08ea 0x14fc241809d01e6) (w 0x298204ec03d1586 0xc4e1aa81ad8812 0x1e8441680790189 0x18d2062c84910ae)) (q (w 0x241c36a89030656 0x230446487af137a 0x2740bb817102ea 0x52c241803b01b6) (w 0x26aa04ec647007a 0x2bac24180db8796 0xec04e8af31482 0x10265fd893e86d7))))) (q (q (q (q (w 0x13bc16f86d11212 0xdc0aa448987a2 0x286c06a80e90216 0x94c0e881cb050a) (w 0x1b7a0aaca1305a6 0x286c08580e90072 0x55408781130262 0x37c1218b1f05ae)) (q (w 0x218c40688a30912 0x170c10f865309de 0xf45b985e90b5e 0xdd4225803b15e6) (w 0x26ac30a860b0a9a 0x1b4c4dd86d11236 0x240c31b85710cf2 0x5241e882df0daa))) (q (q (w 0x2f8201cc03d0296 0x42e2ec86530816 0x185c08585b1092d 0x15f4225823b0c2a) (w 0x27c431b86350afe 0x1b5436b89bb1206 0xe433889070da6 0x112c5208ac306d6)) (q (w 0x2b9c57583d115ea 0x52c163809d15e6 0xf4241803b0292 0xf1c11d879c8073) (w 0xb7c41389170dae 0xc4c0b5409d9356 0x4c6298803c8217 0x228a0aac32b1355)))) (q (q (q (w 0x26cc2d8816b8a3a 0x1d5c42f43138ce2 0xe6098803886d7 0xe02098c16b1101) (w 0x240404e416b8076 0x102e01e814b1356 0x2ff446a435586aa 0x1a3c37f85b10a7a)) (q (w 0x18ac2b989c500e2 0x33242ea44898a92 0x18cc249c9010c1a 0x12264368488892f) (w 0x8ec48383c718a1 0x1fcc3f287990fe2 0xe429b803c894f 0x12e61958a06895f))) (q (q (w 0x140427f83010c8e 0x5ac01e84af09c2 0x1c4315849282d7 0x27601e814b013a) (w 0x290c58485a30991 0x21dc44080a10eb2 0x1b443898a070a9a 0x1b4c4dd86530d06)) (q (w 0x195a050c3d105be 0x2c7c035810f0226 0x5f40c080df0482 0x16e40b280370366) (w 0x28428e880d1146 0x2bcc01e89c50dba 0x153436a836b0076 0x26ec3298313140e))))))) (q (q (q (q (q (q (w 0x87c1e882df0da6 0xb5c2b8858d0946 0x178c5b98ac10bce 0x112c19082c708aa) (w 0x185430683cb0296 0xc4c2d78a070c2e 0x26ec32981310b6e 0x2bcc15882df0da6)) (q (w 0x12bc2708aeb0076 0x2b9c01c803d0a12 0x191c57b403982d6 0xe40ae406b8072) (w 0x1bc67e403980d6 0x2162035c03b0762 0x2863f087a10392 0xb8c368890900d5))) (q (q (w 0x262c55c80df1522 0xe417e83890266 0xec01e83810296 0x21340508856821f) (w 0x94c47f8a91135a 0x11f430480e31916 0x1104226813306f6 0x167c28881b905fe)) (q (w 0x14c41908381021e 0xec01e81490296 0xe0416f40a18072 0x2cb4035410f8076) (w 0x1b4436a89091206 0x262c55c80df021e 0xe042418b730716 0x28429b8ac30076)))) (q (q (q (w 0x2cd2035c03d0072 0x34441c281430c06 0x72c0f541338646 0x1e542dc822f00ca) (w 0x21bc46987b5119a 0x2c4446540659042 0x18dc0328a611142 0x185430b89bb1206)) (q (w 0x43c4d586d30daa 0x256a032c03d0296 0x1e643f887ef0476 0x120c09980650fe6) (w 0xe040a58149094a 0xf456183750076 0x28429b803900d6 0x72409d4065807a))) (q (q (w 0x227c45e87ed0f5e 0x31cc558884480d7 0x194c2d78ac10646 0x1b4c46d891b1376) (w 0x13bc08781c90da2 0x22a446b87f70f72 0x52401c806b00ca 0xec01e83810296)) (q (w 0x23540e488a680cb 0x4d430689171996 0x194324406b940e 0x11d44ee89d080cb) (w 0xec04d8c73064a 0x62c07489d28143 0x1f443d7823b007e 0x214c2a2803d0296))))) (q (q (q (q (w 0x4ce29d803f8076 0x1aa09ac0f31841 0x4ee3f988a509de 0x1bf20aec917140d) (w 0x12e20b5c03d01e6 0x19a432388531482 0xec01e853709c2 0x11c4147417d80ca)) (q (w 0x191c24183ad16de 0xe401e8075155e 0x230203ac17d00ca 0x14ec01f82490bd2) (w 0x11541ca88bd0142 0x13ac45c817502e2 0xf40a5854f0aa2 0x1d44648647118a))) (q (q (w 0xfe032803902fa 0x191c0aa4065873e 0x19a444788c9092a 0x14dc1c0832100ca) (w 0x1d601f803b007a 0x43a050c64700c9 0x15c431b87750db6 0xe0403a84830dee)) (q (w 0xa44667417d8076 0x18dc2b8856b02f6 0x38c4d489030c6a 0xb7c0a286d10daa) (w 0x13740be89270756 0xa3c29f803b0702 0xfc25b843f13f2 0x19401c86690142)))) (q (q (q (w 0x19603a8483007a 0x120c03283590215 0xec1c08075007e 0x2d9201cc0390142) (w 0x23743ed806581da 0x28401c889910ba 0x12da01cc03f0076 0xfc03a803905fe)) (q (w 0x5640b3859c8073 0x221428e88a6807f 0x14dc0a4895080eb 0xf401c8af70952) (w 0x1b243ac82d28143 0x339c050410b839a 0xec05d8039007a 0x12a419940a1806a))) (q (q (w 0x8ec06c417d807a 0x1ec446688cb078e 0x332c328418190fe 0x26ec4f88d5d0367) (w 0x7ae17186d30dae 0x362147cb6511b1 0x7ac44388d7078e 0x36601d83810476)) (q (w 0x3640aec15d0f71 0x3cc0a18181051e 0xc6c55a8b6d01c6 0xbd432384cf04e2) (w 0xec1c0814b05f2 0x14dc0be832109c2 0xe4050803d0952 0x5f611d870881b3)))))) (q (q (q (q (q (w 0x36606c81dd0141 0x2c140c0cbeb0da5 0x7ae32380a083bb 0x9c644b851f1109) (w 0xbfe01d8ccf140d 0x50c23d84cd0a6d 0x12a405083ad0766 0xe406c8319007a)) (q (w 0x36456580388667 0xd2c61743598142 0x36401c82f91662 0x32cc54940a18142) (w 0x183465e8ccb1206 0xe0416f8a070daa 0x604087434b8076 0x2841a588d711b6))) (q (q (w 0xccc270832106b2 0x31843e040a183d6 0x14fc1a985688303 0xaac12743338692) (w 0x31cc496806f0666 0x28429b84830692 0xe417c82f703d6 0xec01e838101b2)) (q (w 0x28607689ac8073 0x2bdc2558b9b0625 0x62c50e40d9807a 0x26b44e982590306) (w 0x10d465580e30082 0x2394474826d0a9a 0x18f42b886d10e5e 0x280c13b83df043e)))) (q (q (q (w 0x25445738ad90bce 0x1b4c4dd86530b5e 0xb140a5817305be 0x281c3058641163a) (w 0x2bd41578b7d09c2 0x2bdc255814915e6 0x7ae01d8039007a 0x7ac0038a4718d9)) (q (w 0x280c13b81310b72 0x16bc09a814b0bce 0x190458e82c502e6 0x254457384ab15b2) (w 0x1b4c4dd865301b2 0x1384503860b05be 0xec5798af5055e 0xf457b8b7d0292))) (q (q (w 0x147c42440d98072 0x1f220f5c03b1096 0x362127c7c70a3e 0x99c30440d98c8e) (w 0x96630d84150c82 0x10440098c890dc1 0xec406f806f0122 0x9642888c451572)) (q (w 0x5244a8814b0076 0x29c0dc81350642 0x14c401c80d90d5a 0xc9460340d9807a) (w 0xec06c80ba84b3 0x2df405d40d9806a 0xf401d803501b2 0xb144f640d98072))))) (q (q (q (q (w 0x215a133c17702e2 0x191c06c427793f6 0x11041818bf281b3 0xf7c5d4853b0ab6) (w 0x1d40988313187a 0x2bdc01e8c3b0ae2 0x1b4c4dd865315ce 0xb7c368872f09c2)) (q (w 0x254401d8af3055e 0xf419081490a62 0xc4e68e87b28557 0x99c61d80b10cd1) (w 0xec01e85310556 0x2be40ee82de8163 0x7ac57f8669055e 0xc8429884e10162))) (q (q (w 0xec01e82670556 0x1e8468e88588163 0x2c401c41dd9092 0x162461c40b181b2) (w 0xec03280ba8557 0x2df4127827103d6 0x36401e80390162 0x23fc62283728163)) (q (w 0xe401d803d1572 0x5cc50185e6864b 0x190432982c50b5e 0x281c369860b1376) (w 0x52c01c803b05be 0x165401e853109c2 0xe401d82671876 0xcce01e853101b2)))) (q (q (q (w 0x1e84305822917a1 0xa9c58682af0c82 0x13840a583250666 0xec01c80b10642) (w 0x932190c03d0a62 0x9642568321014e 0x99c29880b101b2 0x2ec01d8039007a)) (q (w 0x31a053c03b006a 0x36461d86690b1e 0xec133871d0a62 0xf4053850109fe) (w 0xe7a053c0390162 0xf401c80a716fa 0x15ac0da8ab6818f 0x602126cceb0b12))) (q (q (w 0x24244d8846b01da 0xff41268a910d4a 0x1bc0a0823909be 0xeb41d880bb0606) (w 0x99c25f8ab916ee 0x2df4058814b0076 0x29c29b84b10906 0x36429f803d0072)) (q (w 0xedc0be4039818e 0xdc51840a78072 0x4142db85b90946 0x45c06a85a9020e) (w 0x290c30f82850a72 0x17840e2800f0ad6 0x86c10e82bf0486 0x29ac0bd825304aa)))))))) (q (q (q (q (q (q (q (w 0x2bb407181431936 0x1e145b6847d05ae 0xec5798135082a 0x112c57b83e91586) (w 0x2b9c577842b07ea 0x2bd40a483d10072 0x1cc32b4037807a 0x26bc05580bd01d2)) (q (w 0x5940d481b1129a 0x87c1218b1f04da 0x257c2f289c50dba 0x15c4431880d10ee) (w 0x16dc2dc84a309de 0x294c31985af0a96 0x1d41e58d5501b6 0xec57983b7006e))) (q (q (w 0x2bbc21583f50896 0xf4457a803915ce 0x107201bc03d0292 0x19e433a80370216) (w 0x246c39f89bb1206 0x1b4c36a86d71352 0x112c575810f0da2 0xb1c0a4803907ea)) (q (w 0xec579803d1482 0x8ec6288906806f 0x52c2258a4100e7 0x2bcc01c83b7007a) (w 0xedc03940b18076 0x2c433840738072 0xde09880370163 0x2bdc07980f915d9)))) (q (q (q (w 0x28dc20a8ba8817b 0xb1432240c78956 0x2e6c5c785890c42 0x107454280bc81ab) (w 0xc0c0bd818708fe 0x15c42f0855b0aba 0x2ea429d84430c7a 0x14fc03a80d507be)) (q (w 0x19c43978aef018e 0xe416f80730da2 0x52c2258ae70262 0xdc57a84ab055e) (w 0xec5798af7007a 0xe41f780b0806f 0x1d601b8131007a 0x1d466a82a700e5))) (q (q (w 0xfbc1f886710896 0xe401e8131006e 0x1d605388ca806f 0x29e220844d0c11) (w 0xf941f1813b11b5 0x2c601c803d006e 0x574039806b11ad 0xf8c01d83810162)) (q (w 0xe401e803707ca 0xe41eb81c680d7 0x1a0c03340bd807a 0x45c369818b0306) (w 0x2334087878309de 0x22fc3f987b5114a 0xec42c882110de 0x235a033c03d0292))))) (q (q (q (q (w 0xec1c0807300ea 0x1ec42b980ae80eb 0x240c03a87a10f72 0xb7c36886d51352) (w 0xdc1f283e300ce 0xe040dc8039007a 0x23f420a80e30076 0x2f401e80391342)) (q (w 0xacc0394067806e 0x214c45e88c10f5e 0xf8c01d80671192 0xe401e803707ca) (w 0x15cc11d8be880cf 0x1f4c3cb87d70702 0xf8c1db803b0fb6 0x2f401c803d07ca))) (q (q (w 0x1e62033c03700ce 0x1ac03a87a909de 0xdc1f281490162 0xec1c08039007a) (w 0xf8c033853f0376 0x19e01c803d006e 0x1e5c3eb8a410391 0x1eec3e587d50f86)) (q (w 0xf941f1803b0292 0x19c01c803d006e 0x19e01a803b0176 0x2f469c80e3051d) (w 0xabc503860b16f6 0x5243f987d709de 0x1b9401d885907ba 0xf5c615816b07c6)))) (q (q (q (w 0xf425582590072 0xdc01c83e3114a 0x2fa2035c03d00ce 0x8fc2b882a7043e) (w 0x33cc65885690c82 0xc8c05e80690a7e 0xe412c83b70076 0x19c01e84ab006e)) (q (w 0xedc653406b80d6 0x1922039c23b0072 0xf8c1ee806b1012 0xf42558c2b1342) (w 0xde01c803700ce 0x2ea033c3730769 0xd601d8035006e 0x8745e38a690ced))) (q (q (w 0xe040a5878302f6 0xd401e86470076 0x195c06b8104806f 0x9b40b280770362) (w 0x1b744e2839d0c66 0x1bd44818679001e 0x1b5412085b90946 0x1c44d584fd0da2)) (q (w 0xbfc087821914e2 0x1f0c3f0819f199e 0x1ff4428884910ba 0x1740208037108e) (w 0x50c26f835706e2 0x11f418180e3027e 0x10ac209864708f2 0x5241db83e915de)))))) (q (q (q (q (q (w 0xd401c85330a6a 0xde01d803d0702 0x3002035c6470069 0x1e0c05580e501d2) (w 0x160c0d482350362 0x13f436e86e70e76 0x6cc251849b0c66 0x240c33a83551996)) (q (w 0x1b4c36a86d71376 0x22fc3f987d7021e 0x216446d882110de 0x5241db80371106) (w 0x1ac2ab803b0702 0x29a201bc03d0072 0x2bbc209847d01c6 0x1e843db87b500eb))) (q (q (w 0x14d40a5806b006e 0xf41c080350072 0x2f6c57740378076 0xe401e853507de) (w 0x1b4427e8a8a80ef 0x14ec251849b140e 0x23341aa8ccb021e 0x22fc3f987d711b2)) (q (w 0xdc03b88db10de 0x52422a8035097a 0x1ac01d803d0702 0x235403a88d2806f) (w 0xe429a803710ae 0xec01e8381006a 0x29643c1403780d6 0x6a42f28a5d0ee6)))) (q (q (q (w 0x22e42c1869d0ad6 0x1c043198bfd0a76 0xbcc3c589030e76 0x1b4436a84a30dba) (w 0x43c0aa84fb09fa 0xcac3f687d1140e 0x214c45e88c1118a 0x15442a988691192)) (q (w 0x1ac29f80370a8a 0xf40a485350702 0xd425e80390076 0xd1c23c403788aa) (w 0x1edc65488d480eb 0x16c427d848880ef 0x274529857d0b76 0xd425e84970816))) (q (q (w 0xf40a58149094e 0x1cc3dc409d8b9a 0xedc03b809d11ae 0x26ec368878b0072) (w 0x27c436a89030da6 0xec1c0810f0dae 0xdc22a803d0296 0x262401e403780d6)) (q (w 0x4fc26f406b8072 0x104c23e8479074a 0xf741eb83011586 0x1ae0358039007a) (w 0x22e204ec037006a 0x191c09c84eb0266 0x154446488bd1182 0x5dc2a7817102ea))))) (q (q (q (q (w 0xdc1ca83e3013a 0x115401a8039007a 0x19a467b834e806f 0xf42558c2b0072) (w 0xfe406a8300813b 0x11f409f84df188a 0x1ac01c803b1752 0x12ac04e814b1856)) (q (w 0x273c420409d807a 0xa3c12d80e31a62 0xb7c09586d11236 0x23643eb82af0dca) (w 0x107c01d885911a6 0x30ac5778c470d3a 0xe41a7809d0826 0x12ac01a86470a7e))) (q (q (w 0x1e5a055c03d006e 0xc6c65180af96ca 0xedc01d80e300ee 0x15c4577814b00d6) (w 0xd3c04e841315aa 0x12ac615853f0072 0xdc01a8647007a 0x23845f3406b8156)) (q (w 0x328c01c83b70d1a 0xedc03584db028a 0x2b542b8841f0296 0xd3c04e84131856) (w 0xd4323853f0072 0x2ac01e80370956 0x1ae0398796806f 0x7ac127806504e1)))) (q (q (q (w 0x191c01d80370176 0x19446c4073806a 0x19601d88590fae 0x282035c06b0fa9) (w 0x3b4057823b04b6 0xec01b80bb00d6 0x215c65487a080d7 0xec03b806b013b)) (q (w 0x2ec0328039076e 0xd4323803b006e 0xf403983e507c6 0x25c0a240358072) (w 0x33fc4988960806f 0x179c5b8821f043a 0xe601a82871662 0x290401c89eb103d))) (q (q (w 0x8740624039806a 0x179c2038b71043e 0x303201dc47f1662 0x1b444848713098a) (w 0x124153817b05c6 0x27ac4f082a1054a 0x138401c803b0636 0xbf430383fd08fe)) (q (w 0xd423e84410a22 0x131420488a28073 0xd436889090e26 0x12454a803b85b6) (w 0xa9c2038b7115b6 0xe45cd86410c7a 0x1c02c8b87065e 0x11042ff812d0a22))))))) (q (q (q (q (q (q (w 0x11f423f83fd0842 0x52c0a0813f12a2 0xd408684e10292 0xd740e6866a8073) (w 0x8a43d287b30f52 0xd410f82190092 0x19667f8856807b 0xe2035c0351219)) (q (w 0xf411140398a66 0x32ac37881170092 0x3e4119815b0dd2 0xf601a814301e6) (w 0x201c407877f0de1 0x5141fe84210056 0x52c01e847d08fe 0xf60a4803909c2))) (q (q (w 0x2f12039c38906dd 0x2861c08077806a 0x19455840ab81f6 0x1b44484891b127e) (w 0x2a52032c03505b6 0xe04032821f0bce 0x5ec54a899280cb 0xa841528b31054e)) (q (w 0xbf45c38065080e 0xcbc03780df0a22 0x5144e784410c0e 0x1c055847d08fe) (w 0x19629989510296 0x87c057c0350f11 0x14445c385e70163 0x1942998951018e)))) (q (q (q (w 0x94205ec039007a 0x17c10c8a7103ee 0x31e69a88a2818b 0x31c261811712e1) (w 0x1b4436987131376 0x1d6423c83fd05be 0x187431e8a430ace 0x1a440db82c50346)) (q (w 0x2b6c06281c503aa 0x4da062c035000e 0x73402f87f100c2 0x1fca030ca43038a) (w 0x31c08b87f11532 0x1b4c34189bb00c2 0x31406f8a9105ba 0x6743cb40618296))) (q (q (w 0xabc3ea87c70fae 0x138405e831b00c2 0x1944a8814b00e6 0x1eca030c039007a) (w 0x27c40e68b070212 0x1d6416e86d7144e 0xa9c2b88a950076 0xcbc320863d1736)) (q (w 0x11fc06f83fd0bfe 0x1bc0a1808f08fa 0x52c00384e100c2 0xe401e806512a2) (w 0xcbc203863c8077 0x3ec23e847f0bfe 0x1c01c80650076 0xe60a48951007a))))) (q (q (q (q (w 0x11fa01dcbc90bcd 0xa92015c02b004e 0x11f423f86070a86 0x8ec15e8b5a807b) (w 0x220c3d288870f8e 0x33fc45b40619366 0x1b644b98521109e 0x1b4a032c03505c2)) (q (w 0x19416f821f0d9a 0x3ec01e40658702 0xf1421b403d80ca 0xcba032c8b10f66) (w 0x3ec4a5847f0056 0xe4c1f985e68057 0x164c3c284410a16 0xf54598803d16ae))) (q (q (w 0xe4286814709c2 0x263c637403d806a 0xe42868147007a 0x4845238158807b) (w 0xae07d802b054a 0x1bd43898bf10b7d 0x24e2039c03506ba 0x319416f40bd806a)) (q (w 0x212462a87870db6 0x1eac64b8ca8818b 0x1cc5ce40c79166 0x1ce01a80c707d6) (w 0x234c3d9823b00c9 0xfac654406580e6 0x226c45187a9114a 0x3140a3806580ca)))) (q (q (q (w 0x19431e806080e7 0xbd40158147080e 0x110430385ff0a16 0x4d403980fb08fa) (w 0xe401e850d09c2 0x1c4c4dd8d228057 0x290c16f86d10da6 0x1f1c28382bd0eb2)) (q (w 0x21dc25584a9110e 0x138443c888110fa 0x14c40154039806a 0xf040a387aa807b) (w 0x1c0400283090b7e 0x464218840f1612 0x287c26186510236 0x1b4c37a87131376))) (q (q (w 0x289410f82e10da2 0x21944088375071e 0xf4286850b1156 0x17b4270845506ba) (w 0xd40158039088e 0x14298889a800b 0xe4c18540058056 0x12ac56188d70faa)) (q (w 0x120c45888bd0a5e 0x31a002c02b000a 0xf428688b1028e 0x45c3354005800a) (w 0xf61ae8039806a 0xac01a84831691 0x73401e4005800a 0x18615e87c68057)))))) (q (q (q (q (q (w 0x2de2032c38f0edd 0x32413d40738b2a 0x31e6158ad8818b 0x244a056c0ad0f0d) (w 0x350c45940c9806a 0x35e15780c081ab 0x36643b83c31149 0x197206dc35d1651)) (q (w 0x14e406d40df856e 0x3960c984ba81b7 0x3a6194819b0add 0x41622084470f09) (w 0x41e466818710b1 0x33fa084c0350f1d 0x2b94150410b806a 0x1e140828a28821f))) (q (q (w 0x209c4434105800a 0x46e01a84648233 0x149a096c0350a55 0xd42634131806a) (w 0x4de01a84c48267 0x14a209dc0350985 0xd42364141806a 0x56e01a846e82ab)) (q (w 0x132a0aec03508d1 0xd4233416b806a 0x60e01a894282fb 0xe6a0c5c0350741) (w 0xd41d14193806a 0x67e01a8754833b 0x2d320d4c0350ca9 0xd43c841b1806a)))) (q (q (q (w 0x71e01a82d48367 0x17ca05fc035017d 0xd44c241c9806a 0x7a601a81e883d7) (w 0x2ef2111c03517f1 0xd45dc4233806a 0x8fe01a87228473 0x122022c0350089)) (q (w 0xd418b4049806a 0x95601a8914849f 0x158a097c035025d 0xd448e4259806a) (w 0x9c601a8c4084cf 0x248213dc0351475 0xd4354428f806a 0xafe01a8b548567))) (q (q (w 0x1b1216ac0350f19 0xd450642db806a 0xbf601a8d2285c7 0x276a0c2c0350309) (w 0xd469342ff806a 0xc2e01a888a8613 0x81a088c0350221 0xd45cc4207806a)) (q (w 0x97e01a825e862f 0x349218dc0351741 0xd46a34321806a 0xca601a8d48864b) (w 0x2d3a195c0350a41 0xd46a6432f806a 0x7e01a801e8667 0x452137c03504dd))))) (q (q (q (q (w 0xd45c84115806a 0xd2e01a893a8693 0x20a1a9c0351015 0x162440d4035806a) (w 0x4340b540839806 0x2ddc1c58bcc86ab 0x4121acc3e30bce 0x86402441058cd2)) (q (w 0xdbe387815486d7 0xf8c3af83d5097d 0x43c304437b8956 0xe2604d8048821f) (w 0x14da1c9c21b0091 0xa40d1439b8cd2 0xe7629a86408053 0xe7e10b8c770431))) (q (q (w 0x1964f980650a21 0xe8624c849f0dcd 0xaca162c2830589 0x278a159c35d039a) (w 0x11f43c984411572 0x1abc02443a381f6 0xb7c1d2c2a7043e 0x19021d5c2e119f6)) (q (w 0xcb21e5c2c114ee 0x3942588ca1005e 0x336a072c99d0586 0x3d44f4426184c2) (w 0xf465418896865b 0x1f621efc0fd1891 0x2a3a1f8c8dd0942 0xfce32286410b26)))) (q (q (q (w 0xfe61dc84e50281 0x1912059c0b304a1 0x6242cc440788ea 0x7f60fe813c8313) (w 0x300a204c1bd0065 0x1b7a205c2c114ee 0x702207c42f0186 0x2a8a0fccbb303f2)) (q (w 0x16120f0c00903c2 0x1aac4444411835e 0xeb4442441d8db6 0x10d61818154875b) (w 0x6c221bc08f18c5 0x1b6c0d4444b9376 0x71e0e681c688cb 0xf0c09689d90315))) (q (q (w 0x11a64c584b488cf 0x572235c4e70275 0x1b402f446d9362 0x26c40aa406d8762) (w 0x11ee0cc856e88df 0xfea244c3e303f1 0x324402443fb816a 0x3c0058cb48927)) (q (w 0x3e66f81d88017 0x76400380931541 0x43409b449783ae 0x126610b8048826f) (w 0x126e10f89c31521 0xb444518d311a81 0x1c5c50f44a39a62 0x12b611487b8894f))))))))) (q (q (q (q (q (q (q (q (w 0x178a257c9670091 0x8bc33144b195de 0x12e61a18048896f 0x31ca25dc06b1811) (w 0x2ce45ac44c38606 0x131e202815a898b 0x11f2264c0911a25 0xd1c2b444cb81f6)) (q (w 0x8ec2ec4347972e 0x12ec4f88940899b 0x1c3c0ad44d98366 0x136e11584ba82b7) (w 0x6ca284ca150361 0xf9c2f3450b92f2 0x145e11480ae8a1b 0x4c228ecadd0365))) (q (q (w 0xb14322451f89ce 0x29b40d942c58c7a 0x149e2d8819e8a43 0xa610c8029042d) (w 0x4ca294c3c30259 0x8ec695452b89d2 0x14761ae851c8a5b 0x194a297c4e70191)) (q (w 0x8b4107444b8896 0x142c383422d841a 0x1b443b48b2e8a63 0xefc1dd86e68a6b) (w 0x14f627c80c88777 0xc5a295c1170a55 0x8ec0574563822e 0xdbe1b780bc8acf)))) (q (q (q (w 0x183415f457b861a 0x8bc11a80de857f 0x46a06fc2e105be 0x12ac08243ff87fe) (w 0x87c25d457d96fa 0x160e29085ac8aff 0x92e0b481670495 0x21b2104c22b0411)) (q (w 0x162e17382eb0b4e 0x112c32784390c31 0x297a2c6c06b0ef6 0x90438d458f9736) (w 0x167e1e18ca68b2f 0x1e5a2d1c9e7115d 0xc3426345b5891e 0x1461c68050898f))) (q (q (w 0x228a0ffc5c303fd 0x1e9a052c8a7014a 0x22ca2dbc7b10af6 0x101405245bb9a66) (w 0xca443b40a58bf2 0x190422184268653 0x325c45944278516 0xac3f543eb87d6)) (q (w 0x254c44d88b110f2 0xb0430e8c028057 0x187408782468b87 0x1912087c2c104c6) (w 0x278402d42479592 0x644390405b80b2 0xe1c1d941a5834a 0x123409845d5876a))))) (q (q (q (q (w 0x16562ca85e88bbb 0x2c1a2f9c5531a7d 0xbe42c045f98456 0x40e004810285f3) (w 0xf221bc1d5086d 0xf54560403d89de 0x16065e58b7687ab 0x18a2ffcc2b1875)) (q (w 0x54c0e940638196 0x14e029805a83a7 0x103a02dc09b13fd 0xba40b1440f85d2) (w 0x18061f2862282c7 0x20a00fc629003d 0x1c029408382e6 0x5ce07a81e080a7))) (q (q (w 0x1220f0c9290745 0x2b0a1d1c21f1386 0x122301c17519ae 0x1e43da41918322) (w 0xf0c2d8823e8c0f 0x95429e87e6847f 0x187e2858d4a8c2f 0x271a310c2290f55)) (q (w 0x2792311c255173e 0x2962848a21014a 0x50424784e70f95 0x105423e4509825a) (w 0x2b4329462581f6 0x216415888da815b 0x18d61a488da8c57 0x21da324c2b105bd)))) (q (q (q (w 0x90c2cb464d89ce 0x19561f18cde8b2f 0x1162332cb5d1105 0x1652223c44711d6) (w 0xb9c02244598486 0x2ba022c19306f2 0xef468545959522 0x74a335c131025a)) (q (w 0xb44167804703be 0x19c61538d5a83a7 0x2aea0f2c33d03c9 0xc6618c8c170cde) (w 0x18221cdc37b0735 0x2f7c1328d650c72 0x10845c081b90d7e 0x30f2132cbdf04ca))) (q (q (w 0xb7a210c589088e 0x111e0d486db11e6 0x235a31cc0071401 0x15d441488730b66) (w 0x17642a485730aee 0xc3466845778bb6 0x17660e688808b67 0xc5a2edc4950a69)) (q (w 0xabc3e5466f839a 0x13361e384cc8ceb 0x262c1d9805700d1 0x35642ad40578d5a) (w 0x221c31a88b68cef 0x19e632380048c6b 0x5ec46e830d04cd 0x19c414e877d1132)))))) (q (q (q (q (q (w 0x19f214ec0f1054e 0xaf43dd46718012 0x1a062f68af88cfb 0x1a0e4b283910381) (w 0x952346c92510ad 0xc431c468f891a 0x18e604d821d18d6 0x1a461f283e31529)) (q (w 0x86a34ec38117d9 0xf1412a46a398ea 0x1ae607b80368d53 0x22cc45885a31651) (w 0x29605281b08d77 0xb4235fc2ff1165 0x1ae4150810d04a6 0x1ae60d4866d01ee))) (q (q (w 0x1ae4362c2a700ed 0x1b2e0138a2e8d73 0x1e5a366c26f0f55 0x1b5600c848f0a2e) (w 0x2eda04cc0070131 0xda42de46d79246 0x27b423c83f30886 0x3242e8844a8dbf)) (q (w 0x5bc55f46e9815e 0x8ac26c82548deb 0x271c316851489b3 0x19f403b451580ee) (w 0x1bb237ec7f70c5b 0xb7a383c121023e 0x8ec3d9470992ea 0x331c2e289468e37)))) (q (q (q (w 0x3be07780048b8b 0x3bc60b88eb158d 0x1d43c24723800a 0x1ca617f86e480eb) (w 0x22ba397c9810275 0x2c4c193473f97ae 0x254636474d8332 0xedc3a5474f82be)) (q (w 0x16363b2858c8e97 0x16a40978b950be2 0x6cc53685b10146 0x1d5629381a90cda) (w 0x175a2c6cb950b19 0x4bc3aa85f112aa 0x29b44f880a30b52 0x10e40d4866d0366))) (q (q (w 0x16c4225837d0a4e 0x28c19f8ba28147 0x329c2eb82ad06fa 0x1b6c0d989f105ba) (w 0x112c29384390352 0x6ec00c40a38b62 0x17bc0c9811b110e 0x17b438786f90b4a)) (q (w 0x62c00b8154867f 0x30c1b1840d0cbe 0xcfc2fd8b290982 0xcec1a0857511a2) (w 0x231c43988290dce 0x29b405e870f0df2 0x17340d88a210366 0x16c422585270872))))) (q (q (q (q (w 0x5e38286f303a2 0xbc45ff853b0b09 0x6cc53685d3002e 0x16c42c68b950896) (w 0x8dc414823102ca 0x270c4434017918e 0x14fc00b82590776 0x7142f6825b14e6)) (q (w 0x1d545ca858d0092 0x20a4051821f0456 0x6a433688c710e6 0x16c422585270872) (w 0xaa416f401791ae 0x5e0d486db002e 0x10f4133830d0031 0xa743be80d111ba))) (q (q (w 0x1bb40788077054e 0x6640cb808f11a2 0x10ec10b821902f6 0x87c4e1888711ae) (w 0xa32051c931038a 0x87c10b817b0702 0x28c0d486c110ba 0xb3449881c5015e)) (q (w 0x3042d085868147 0x3404467864f02f6 0x1cf43b286af0c32 0x8bc11486631086) (w 0xabc42d814b0f6e 0xa9c15c82bd056a 0x5243fa84fb05be 0x1b6c10f88c3104a)))) (q (q (q (w 0x6cc39a81a90cda 0x3463ec81b11376 0x182c46e839d0bcd 0x194415382bd0b5e) (w 0x34403b89bb0ca6 0x23643ec821f0362 0x3460a587b70476 0x1f6414ec2bd00ed)) (q (w 0x230c06082de859b 0x89406b82de85e3 0x230c0e680af0442 0x6a433686db11aa) (w 0x143206bc7d91086 0xabc03b433b8b5e 0x138c1de86e6867f 0xfe41d089c704aa))) (q (q (w 0x12ea1b1c0bd12e6 0x33b215cc2250572 0x6be0d783410c5e 0x35a1cec211039d) (w 0x1abc42d43bb8136 0x1dc10f82a70562 0x22d21fcc0d7015e 0x10361db83e30a7a)) (q (w 0x17ac086842d16c5 0x2f6401883170dc6 0x86410d81c519be 0x35c04d83b10766) (w 0x6a436d840d1056 0x1eda206c7f511b2 0x2c52216c14b0ace 0x13e446a843b80d6))))))) (q (q (q (q (q (q (w 0x1fd4206842d116a 0x52c26687b6881b 0x16c454c84f9116a 0x34606882e0885b) (w 0xedc64185af1a59 0x22d427c853d0ca6 0x1dec21688d901a2 0x6a403586db0ea2)) (q (w 0x34644280d711aa 0x342216c3c30a79 0x1b8a068c7f5081a 0x353a093c125024e) (w 0x117c0c5440d82da 0xd1a22fc3490786 0x26d2260c1f90b12 0x17450044cd84f2))) (q (q (w 0x9d403b44fb876a 0x342c2c2cb950a4e 0x21c406482550682 0x1ac3a88aa904b2) (w 0x169641288c311aa 0x1fa2f7c5890d15 0x342c44b8673061a 0xc0c19c801b18fa)) (q (w 0x7542f285710abe 0x804461887103e6 0x10c10d817b0906 0x1bc10c81c5062e) (w 0x6ac060401b81ae 0xb7c0578c990087 0x157c14383390ec6 0x29d42b8826d0346)))) (q (q (q (w 0x233c00d81cf0272 0x86c0e2817b0bde 0x230c438806f0432 0x1ac3bd86d10e66) (w 0x18a446a81b11306 0x95421984f5156e 0x169446c80d70212 0x79c060401b8192)) (q (w 0x2bc305864f0356 0xa1c160864105be 0x7640038a850346 0x1b4406b88c30272) (w 0x6c44c1806b0ef6 0x31f41e8407f838a 0x148c0bd855f0606 0x4e624181090e66))) (q (q (w 0xce618683bb1109 0xc0c19c8b0b112d 0x306a19cc8cf0906 0x62c4428c17074e) (w 0x15c409c821b0672 0x7c42f385e5027a 0x1fc0f981ef03aa 0x23140e28317021a)) (q (w 0x138424181b312f2 0x95429e87f5156e 0x229c2d288d901ae 0x233c00d80c909ce) (w 0x193c2d082f08037 0x19042ae860b1932 0x2bc15381af0356 0xa40bd828705be))))) (q (q (q (q (w 0x21c4467801b042e 0x1dec36887331186 0x120c0d8898300d6 0x10cc27a8ab711aa) (w 0x236406b810904aa 0x7f200dc0c90b4a 0x49c0fd81cf08a2 0x16244b28b9b0602)) (q (w 0x2be400d868312d2 0x9542708483118a 0x14fc06b85a511b2 0x139c453853d0fea) (w 0x20ac12a83f10192 0xeb200dc06b0da2 0xd5c1db8303072e 0x221464287b680ff))) (q (q (w 0xedc06b83c307a6 0x5946828652824f 0x9b43db822f079e 0x85c10d85f3011a) (w 0x21c4412817b034e 0x1164035877b1186 0x87c06b85e70b5e 0x4e600d83b7015e)) (q (w 0x1ccc09c84c30abd 0x15c40e088cf0212 0x6c1db80d70bd2 0x35a09cc0af043e) (w 0x16ac46a413d8112 0x1fc09e8219038a 0x179c2d781b314da 0xedc057821f01ae)))) (q (q (q (w 0x1fe00d81391906 0x157c0bd80890435 0x15c409c8c8300fe 0x1ccc0e085e9119e) (w 0x87c00d83b70212 0x237203fc0d7015e 0x163203fc07f059a 0xb7c42d82a907f2)) (q (w 0x5ec2af88cf0332 0x1edc181808d0436 0x17442e98127110a 0x1fc46c83c307a6) (w 0x230c41280af043e 0x1b44084873301ae 0xeca00dc01b00d6 0x15a203fc21b16e2))) (q (q (w 0x35e0e085890752 0x6c45a814901a1 0x1abc13185968037 0x2643df40d199ba) (w 0xe0410182650092 0x59436e833711f6 0x9d430a81ab03be 0x6b412c85d70b56)) (q (w 0x1ef42b985b1051e 0xdd424187cf0f8a 0x29b439a806b0ea2 0x12ac3ed87d50366) (w 0x2b0c3e3836906ae 0xf543eb41278fa2 0x12a4255838b024e 0x1f443e389a11586)))))) (q (q (q (q (q (w 0x602093c7d3094a 0xec403786010136 0x12943e887c71342 0x49e09381a90d56) (w 0x6cc39a84911715 0x12943e887c71342 0x67a09cc4ab0fb6 0xf542d7813d8c1a)) (q (w 0x80c24c41818fb6 0x5ec19b8577043e 0x2e2c2d381c503c6 0x29b433b85830aba) (w 0x183c1ab87510e6a 0x4e403581b30c22 0x6043eb8573051e 0x1f4c093801b0a76))) (q (q (w 0x12a424184550f9e 0x2b0c1ba84ab0fb6 0x12943e887c71342 0x2c45e141278faa) (w 0x2684093898b06ce 0x1f4456187c7094a 0xe1429c8b288273 0x6cc53681390fae)) (q (w 0xd5c19187d50956 0x12944d081271316 0x12c2093c7d10f8e 0x193c2b887d70b5e) (w 0x4e63e886310a4e 0x18340c0c6470035 0x1f6c25284830272 0x1ac3bd87690956)))) (q (q (q (w 0x25e42df41398faa 0x249c0d3c1b30606 0x1e5a0d6c5cd078e 0x5343cb41af8296) (w 0x73401e86c90f76 0x20aa01ec7d5024e 0x16bc38c85e70db6 0x13bc0f581170266)) (q (w 0x77e0a487ba8267 0x4e43e5835d0266 0x129457787d5024e 0x29b406d41e38fa2) (w 0x5343cb81b3035a 0x1f5c2d881eb0f76 0x4e43e5835d03c6 0x1f5425584a90fa2))) (q (q (w 0x2e544d140db824e 0x1d4413a86150dce 0x1ac230828f077e 0x1f143de85b104b2) (w 0x2b0c1ba84830f9e 0x15cc09387d50fa2 0x36c3e984ab0fb6 0x10bc32841278fae)) (q (w 0x32642fb82570f2a 0x1da43bd87610c62 0x1834035810904e2 0x1f143de801b0a76) (w 0x4e63ed87d306ea 0x180c2cd840d0bd1 0xb8401e821f0092 0x6a436d86470f96))))) (q (q (q (q (w 0x49c2528aef0272 0x1f4456187d501b6 0x1e5a01ec4830956 0x105403a40db8452) (w 0x49e50b853713e6 0x4e65fb83190f7d 0x14420a6c2f70631 0x141c3348b870c4a)) (q (w 0x2f7c3df814d07aa 0x28401e83df0fa2 0xb5400d414d87c6 0x53627087db029a) (w 0x1410f8cf50bd5 0xb542d7801b015e 0x53408283ef0896 0x1f6c01e87d109c2))) (q (q (w 0x14ec2e0864e800b 0x9c4276877b056e 0x2bc03b822f046a 0x1f2c306806b05aa) (w 0x104c00d879707fa 0x27cc09383f500ea 0x1f6c0028a170a6e 0x173401e87d10f7a)) (q (w 0x1b141f940058fa6 0x1f445be83e900ea 0x2be203ac005007a 0x1f4403a81050cf2) (w 0x2be203ac005007a 0x4163e882f70272 0xec404881350f7d 0x1ab40828301188a)))) (q (q (q (w 0x1f4403a83e3007a 0x6e40534135800a 0x11345928641018a 0x1d450b81350882) (w 0x111a053c005007a 0x31601e8a17089a 0x1f0408881e10f85 0x87c1d8806f1572)) (q (w 0x3141808065188a 0x4141cd8507014e 0x1d450b83e30d5a 0xf43e887d3000a) (w 0x15e1918056800b 0x237c391406587c6 0x1d44d38bf280eb 0x1d629b84790882))) (q (q (w 0x2f4a053c5af057d 0x29c2f340c5843e 0x6c61e87db018a 0x19a43dd87cb01de) (w 0x138403a831f0a0e 0xf400287d10a6e 0x1f6c27782d480eb 0x16fa053c1df0036)) (q (w 0x13bc50340c58a16 0x2e6c153860b03be 0xf400280a7111a 0x308c21b85c4814f) (w 0x251c5c782830532 0x11f42c4888d1736 0x18c5b687bf0156 0x19a423e806507d2)))))))) (q (q (q (q (q (q (w 0x1f2c209853f07de 0x1403a8aef014e 0x1f2a031c7d1007a 0x1f1c3ea8647018a) (w 0x18c20a84790606 0x19403a83b715de 0x1601e87d1000a 0x52c01ec5670f2d)) (q (w 0x1e5a002c0050fae 0x2f9416f40638476 0x138c27289c480cb 0x2d4410182ce80eb) (w 0x96c09740a784b6 0x3be37d818a8157 0xec2082c30308a5 0x1b040d4411187c6))) (q (q (w 0x4e6338801a826b 0x6ac12d82a903a5 0xdb42818c7e829b 0x6b630388828317) (w 0x6a0e9c2630035 0x182400d41df8c3a 0x78e302801a83c3 0x6a0f5c5fd0035)) (q (w 0x106400d41ef882a 0x7ee2f6842483e3 0x9aa0fec5ed0851 0x186c00d42038bda) (w 0x98e2f68af0842f 0x2c4a135c77d0035 0x17b41a7426d8bda 0xa3e3bc801a84eb)))) (q (q (q (w 0x144a15fc5ed1849 0x17b42ff42cd8bda 0xc662f6898c85e3 0xfb218fc5ed184d) (w 0x17b40dd43398bda 0x6862f681a08377 0x30ca192c5ed0649 0x17b4019434f8bda)) (q (w 0xe5e2f688f88067 0x189a1d3c8fd0035 0x17b40e143ad8bda 0x4662f681188387) (w 0x1022041c5ed0105 0x17b42a043bb8bda 0xf1e2e1801a877f 0xa2a1e8c5ed084d))) (q (q (w 0x43c00d428b8bda 0xf565c0801a821f 0x1082132c2650035 0x17b405243df8bda) (w 0xfb62f68456814b 0x6a1f7c5ed0e99 0x320400d43f18a1e 0x346068801a87eb)) (q (w 0x82200dc1270035 0x49e45288a3039a 0x6418682671161 0xcd4457817b087a) (w 0x26c650826b0546 0x204c07882011336 0x12ea104c095011e 0x51460583f9854e))))) (q (q (q (q (w 0xa9c521440981e2 0x8640868c0b038a 0x3c4204821f028a 0x22436282088433) (w 0x26c49542098432 0x7762b881dc8433 0x2f2204ccef0d75 0x1ffa206c4ef094e)) (q (w 0xbf416944158d4e 0x50217ec11709de 0x4844e74419876e 0x1a7c4e781588843) (w 0x196c02e89c2884b 0x12ea213c09b155a 0x2c454244298702 0x4d4149817b087b))) (q (q (w 0x3a415787bf04b6 0x38c53480f301c6 0x21340e487e0826b 0x13a220c12b0242) (w 0x1474424404f80b2 0x6cc29d8b84888f 0x115e43f888108a7 0x29b42d48743025d)) (q (w 0x16bc03581b30ef6 0x33e42634479838a 0xbec0fd44919146 0x7cc2e58a1109be) (w 0x1244252c059001a 0x76402c81d70032 0x124605e870f03e6 0x4bc12d837710ad)))) (q (q (q (w 0x7cc0ec805903ae 0x71422b88cb0922 0x115e23c87250b5e 0x17cc2ef83cb1989) (w 0x70c10d82bf08ea 0x1b1c0cc896708f6 0x7cc0eb8055001a 0x251c10885ee80ab)) (q (w 0x2ae055885c8797 0x2aa1cec39d0ad5 0x129402a83cb027a 0x7142d78ce90b8e) (w 0x75c22b86c70e4a 0x177c2b5405583e6 0x147445440ab9792 0x7cc02a81d8827b))) (q (q (w 0x254c58d853680ab 0x87c2ef8b5b13be 0x16bc0cc89b51792 0xf2c2bf859a8797) (w 0x9e450883910b8e 0x7642e58281009e 0x75c1a185f304fe 0xb1c02a818103e6)) (q (w 0x166c0e98996809f 0x154c69b80d10be6 0x7cc2e381d703b2 0xb7410f8d5684f3) (w 0x38c23f801884ff 0x18dc14884870906 0x15c40bd8b710e56 0x155c1ce80ab02f2)))))) (q (q (q (q (w 0x29b42d4853904fe 0x6cc36887690d82 0x228c426806b0352 0x7142d78863113a) (w 0x28441ba85c703ae 0x13c13c818103e6 0x111c42b40ab80aa 0x38c1d781e082f3)) (q (w 0x5e4146829104a6 0x18dc360860b0906 0x340c081a90c66 0x2a140bd8b710aca) (w 0x7142d785710bbe 0xbec0ec85c703ae 0x13c13c81f31422 0x13e3b480ab00aa))) (q (q (w 0x13c0e7821f05b9 0x1ac0f985c70da2 0x6a436d827e809f 0x7cc2e381d7009e) (w 0x16bc1588178809f 0x13c1538279038a 0x295c42640ab80aa 0x13c15382790156)) (q (w 0x235a027c0550302 0x16bc0278887027a 0x13e02a8181038a 0x2ae1e381b9021d) (w 0x17bc601821f07f1 0x75c22c85f303be 0x171c0278a110722 0xb7209ec05503e6)))) (q (q (q (w 0x1b6c10f85df1862 0x4f40d181a91792 0x2ac0ef81d9000e 0xe440eb84590be6) (w 0x7cc2e3804f1422 0x3a027c0550302 0x13c0f98a1107b2 0x1fc413387ee80ab)) (q (w 0x17241c8800e827b 0x3e0f9804f00aa 0x12202ac573167d 0x49e0bd8199024e) (w 0xf220bcc70f0179 0xd2442441d7879a 0x120c19787e083bf 0x1a7213cc84f03e7))) (q (w 0x12ac13fc85d0906 0x21620f9c1f3109e 0x13e416a42818692 0xd0e0a587a0858f) (w 0x21545d981dd0ad1 0x12fc1c388490af6 0x7764298ac90906 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15101255704),(5,8412526041763293757582),(7,1941675),(8,1026919682631073939),(9,657604719695413264),(11,136347495833655),(12,1753174),(13,596756620582909862167413710962),(15,1035928528602734689),(17,13423141001),(18,13356040329),(20,8486322025807343861928),(21,8265123243000813322287),(25,828762948495548531),(26,9150620989089882620001),(27,113809789468807),(28,414381198463549469),(29,1085481871218172070),(30,9664602136),(31,74962256293718157952106630),(33,777460802746683379178902224938),(34,55497419007054343473973257905663180870),(36,1425454),(39,15906488491),(40,111611974221965),(41,7896138809287613046923),(42,108203325485551235583762470),(43,1040450275608494287),(45,69521278372141446366052486),(48,113257818472505),(49,79172420902936),(50,1711543796973109340),(51,8043712773423704948874),(52,8523368657784717525126),(53,413),(54,40047192331988312521137636160897663115),(56,7785513016),(57,1121528812863414441),(58,117269494288334069109948482),(59,56),(62,132502963167313),(63,70427603770432002836521102),(65,9187564043223495450739),(66,1085487920612253835),(76,113811735830663),(78,819734304602587190),(80,2031798),(81,136347495260187),(82,8486484122404553154610),(83,94912114339018837301010479),(84,12322888959833724805134),(85,9187564036076602826866),(86,59379802259482),(87,48),(88,177),(89,8855378505021028368525),(93,14362787926),(94,428),(95,846853145309220565352855535686),(96,777460802746683379178566664232),(98,481935193277063238),(99,9187577558973267247304),(100,6510313552),(102,235307770495002),(104,72846304054465343981478002),(106,131956428611680),(107,75264524642109966758838415),(108,8855419053355559501905),(109,79168125919256),(110,114363102445713),(111,14316114619606535258129),(112,544757697290793402271590924428),(114,616563963332200838486138675369),(115,3547184),(116,1040455773166362759),(119,1945599024791339022),(128,8486515704233438339277),(129,8486488680436113793171),(130,936862531476611143),(131,8855473083357954695207),(132,420),(133,8120623152),(135,9187496482082192269426),(136,1085491219147604110),(138,9150666050926625734753),(140,1117005965138223182),(141,1540279456911474758),(147,91282754858511256247394394),(150,193520556769360),(151,409642),(152,193520556802136),(153,1085481865513091101),(154,69823804979436288843079735),(155,1558330689396105298),(156,8486470661086043594866),(157,1558296054712647754),(158,8486204898674880069660),(160,193520556802128),(166,777461105199692868154357588014),(170,1540279456911376406),(172,91819019944070),(173,1932092074401251350),(174,1540279456911474710),(175,124804368777350),(176,2312459644814741122330857843318818),(177,2332724718724998253256490438705158),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,1558295504352788506),(185,8486470661088258408595),(188,343),(190,12617969311018801217558),(191,1859795),(192,1794162),(193,15200662114420499546160),(194,7181058095),(196,8855486620552029077654),(197,68916852337807882366197899),(198,10846928735012546469894),(199,1360184403841900582),(200,100616656707630),(201,1504246261309063238),(206,1504245711217672206),(207,950380),(208,69520023853918002194219123),(209,1035927981128999046),(210,8412539555311223431340),(211,896275155826376783),(212,432),(214,8855364976076176875535),(215,15099691024),(216,416),(217,424),(220,1884387),(221,74962256293718162583183475),(223,1040455771018895529),(224,1121528813870252208),(225,1040455771018829939),(227,58827227914266),(228,14021083914121373245469),(231,132506721845420),(233,100617462112370),(235,2292159902540046377448017102250018),(236,11544125578),(237,9150670554527931392200),(238,275393039750365952488219851839761957576897804728975382),(239,7600878275629433946166),(240,1099002567986659442),(241,15235178610),(242,386577386038335467288934402468910880497690),(244,12322888955985366491143),(245,16443531378),(246,1026919682966642856),(247,118211795902578),(248,120410819158130),(249,8006855301975858110518),(250,1121528813870096557),(252,1121528813870252205),(253,963886882650996851),(254,981902380672106611),(255,72845344643625127272333452),(257,100067571810419),(259,3288653839),(260,1008906933590188128),(267,136905641074802),(268,8523422700980246274198),(273,1504253408134668358),(275,11142189231282564972561),(278,11142914363599129722894),(281,1121528813869342812),(284,100953275899619970961244239),(286,2271877479334687806636249575604240),(287,508965588275159069),(291,9187523509180333392056),(293,8855234388181939994758),(294,9187564043226314096814),(295,846849518089030855946956030024),(298,6510280784),(300,62129588469840),(303,188022327369750),(304,968375087236817043),(305,1121523865061326963),(306,968387731620257906),(307,517972787932479526),(308,16175112368),(309,101167351881842),(310,127005875036275),(311,3758481425),(312,63779392733266),(313,819741454247182390),(314,136903225057395),(315,1414230342176727066),(316,1008925625757696054),(317,3691380761),(319,1117012016814252086),(320,8855256863844986380342),(324,1630361895557480459),(325,981904029939548275),(327,132505044328562),(334,991257),(341,75264524642109967430238414),(345,32342123342444149682331662),(348,3154452505),(351,824250001341431923),(354,1121523865061081256),(355,66528171794461),(356,175925618925585),(358,69519986919880963575111795),(362,8121114716),(363,1548444),(364,569519219266552935536223912070),(365,409626),(369,62129588420650),(376,1121523865396904051),(377,14794739153262386675778),(380,1121528813467541680),(382,14021083914120836374557),(383,925743),(388,53332421509149),(389,517972787932512298),(391,132506655072457),(392,57491443542417847953778846112267059206),(393,13577452218726092701775),(394,247614002861602096447494873094),(395,344090),(396,75264487744095128156168307),(397,12987624833858474352732),(398,132505044328583),(399,9039733359064497897587),(400,7717969946),(402,9150593986733705945184),(403,8523413693231168536710),(404,6937153602761000305435512970862614),(405,12987624840459705253985),(406,972895731307700371),(407,6510280733),(409,188030850195478),(410,116010826260627),(412,75264487744095128089059443),(413,1085481321462112365),(415,450585),(417,123707272380432),(418,13577312603838975057999),(419,8560329705974331482318),(420,62128917250127),(421,544997683829080120),(422,436896997912944662),(423,111834788980404120722473010),(425,544997684231667760),(426,1558330689328922698),(428,596756620472197869228625821872),(431,127007620407462),(433,123314123386406114666496025),(434,120410416005259),(437,96768432914478),(439,48384350666774),(443,968374536943911051),(445,75264524637605818181296335),(447,175925551767569),(448,16644489273),(449,995415378779332754),(450,9150666051479267909830),(452,13892706350),(457,96768164479022),(459,950360137830416499),(460,9187527987483609186358),(461,5050916747929848845424482691178696),(462,72846340961487379489980587),(463,8597218666330316988586),(464,123314123386405014953541657),(465,113810862383150),(466,1040432123062132782),(467,68917073721255864999002226),(469,175937364090993),(470,569518312461471699435135221875),(477,824256050333294707),(479,134704335847539),(488,9187460449436949430387),(490,8523364149785433104498),(493,1026937277300465809),(495,75264524642111067210186867),(496,126451958202425),(501,1080987069696835665),(502,824254949143666803),(503,69823804974949733793914995),(504,986407080079573106),(505,75264524628593670587252920),(506,100616455217266),(508,1515568),(509,8855446076609772716209),(511,465522895143708307142464802077541291606022),(513,4243215057748501389391),(515,9187523502031762817175),(516,7342826557262261427085032152719456),(517,9187564043223428407462),(518,481935193209544730),(519,2028471242300489109506482273075206),(520,297137347494716231541116469282),(522,968354193495605302),(524,193528073035868),(526,15975704609030874193934),(528,96217804750987),(530,7932888173449453944978),(531,69823399115038421580660870),(532,16644489264),(534,62128917176349),(538,1540340479873966102),(539,132502896615563),(541,7584178268),(542,11745411211),(544,940939013525660692990206566454),(546,7859263338288086687922),(548,8486150848334338334799),(549,884828),(553,517973337956999210),(556,1121528812326477993),(557,8080642278821190549639),(558,1117015863359905820),(559,100949475338879192359165966),(560,66527433523256),(561,1117012560865607769),(562,321),(563,4169401058206027399182),(564,571996006002585911711229362376),(565,1558298803491717194),(566,1860035030454779926),(567,1860035030454681622),(573,1040455772025577647),(580,9187564043226247192749),(585,828762946549137454),(587,1035945575932330155),(588,96768433111086),(589,1080977721432080433),(593,1414250140231155759),(598,1116971880478548015),(599,1044962122311065646),(601,1117015867454570701),(603,123616354638624696366809105),(604,12416524334),(605,458800),(607,75264044999738604926918859),(608,75264524642109967228846253),(610,114363102052491),(611,103367400792108542871592982),(612,120410483581067),(613,118761685926071),(614,8523229028602338467990),(616,118207634554904),(618,100615448510488),(620,544997683829014575),(621,7583760431),(629,1044962122311327951),(637,981898531509198990),(641,1026942225773822109),(644,1585386922112114768),(645,335),(646,1085497266461343889),(650,66526963794011),(651,385041),(652,1585333595798102089),(653,12618090910408166268998),(655,193520556793944),(656,363),(659,7785554027),(660,1585329197751664719),(661,1558298803491651613),(662,1657386792460754961),(663,6510305360),(664,3948067152569081397327),(666,15201202598604197003289),(673,136355079839911),(689,6107250717),(691,925713),(694,100949106403997718168084494),(701,463919145969901590),(702,616563661211475943816483684552),(704,8486466158589753491595),(705,58830449360938),(706,15089945617882889461794),(707,891425031574052344718489354278),(709,24294293571),(711,73753367367590581383118937),(714,16107552912),(716,1080992019110232232),(717,9150670554525783654568),(718,9150666051479267508390),(719,508965588275159088),(721,1035951067315855456),(729,886401642377635721902182555727),(730,648571678628700176),(731,69521130482871455388450832),(733,1080987070233444441),(734,8892357580805170086086),(736,277331515939561726010775109666),(738,75264524642111064458494120),(746,113813212414094),(748,113254932537387),(749,15201202598604196995097),(750,1585333595798208599),(764,131944684052523),(768,123708951314577),(779,117658213949520),(783,4169428079254035374094),(784,1008885487811043375),(785,927827294809759832),(789,1117024661197946937),(790,10469974044),(794,9150666047629634240600),(796,8486484172436829233322),(801,1121523865060548665),(804,21475827767),(805,986406528176316550),(806,981897974974750798),(810,1085491219147350155),(811,14351864145614343323654),(812,8486466158039661658246),(813,932341339932147846),(814,14315123789751604543522),(816,15089733908562725388294),(817,15089887040847405711394),(818,8855473096552094556231),(819,1008902534268666006),(820,1026944424931451080),(821,123323420558933362301591618),(822,3547451),(823,7181033498),(826,119852807692343),(829,21475221521),(830,85770027606044),(831,3318043),(832,1121528812863561843),(833,1121528813870227632),(834,3514653),(835,8486488679886492393677),(836,14499591230488700059682),(838,1035927977571672118),(839,66526963753040),(840,1013424829015400495),(841,3186983),(842,14462490573459618586630),(843,8043428987816060264527),(844,1121523315976560841),(845,3187015),(846,1116992771267125336),(847,118209245298823),(848,26391433527334),(849,614091105974070521880817033358),(850,3375152),(851,968374534997622918),(852,53332220174353),(853,3547439),(855,1040432681274704047),(856,1013423729169260689),(857,136901546647641),(858,1026919682631098536),(859,968374537145409671),(860,13893034119),(861,109416642148230388211515466),(862,100059182391339),(863,131956428505135),(864,3547447),(865,117659959222411),(866,185),(867,1859699),(869,114363102060679),(870,1008885487811100719),(871,80273610948675),(874,963849491604774959),(875,1008923972396285977),(877,3547457),(878,14942313105852063088706),(879,5050926654774266365506549070626955),(880,1035908187906162790),(882,1080944184179867760),(883,15052993570294320398402),(884,7584096348),(885,4169428061659701911574),(886,1116972981198831736),(887,1121528813870399686),(888,80273610948714),(890,131953543487632),(891,132506722107595),(892,3514703),(894,16644276252),(895,3187027),(897,64685206127272410331078795),(899,1116979029653635192),(900,2891832),(902,3449175),(903,3514711),(905,3383643),(906,3416411),(907,3514715),(909,79172421369905),(910,9187564041576107335884),(912,96768768704678),(916,1080944184179867695),(918,968374534997680271),(919,1589821252104241226),(920,981863890114289680),(921,3449191),(922,3481959),(923,824243403734728790),(927,1035951066443358295),(928,3416427),(930,8265136755452319170704),(932,101167352037514),(933,132498466873425),(935,1022413333821800586),(937,62266099870727869073277062),(940,981897978934050843),(943,8486479672687237652682),(944,3449203),(950,1026938926433427591),(962,8486475169637500305608),(970,2454431560583041301546289728946210),(1006,132506722107596),(1021,119857237205085),(1023,819735405792378934),(1025,132505111461993),(1033,1008886590141939808),(1041,9150512881256066981969),(1045,2621617),(1051,132505044328590),(1082,206716307021912),(1094,1121528813870317752),(1097,819734300642910255),(1137,12322934001327489499206),(1138,196819561537603),(1139,131949516423225),(1141,125359158403281),(1142,113813011112078),(1146,9150621011627119288416),(1147,1117019166458298457),(1153,3449209),(1154,3088705),(1159,1360145914492403726),(1165,3383611),(1167,886437913989574825051809439842),(1169,123159664599129),(1171,74962256293719262832951494),(1173,8523422700980246069390),(1175,7248511024),(1178,12618090910408166268950),(1179,8855419025868775497821),(1182,127008962691278),(1183,1360145914559586318),(1186,7637848342013284106256),(1187,1121528813870399654),(1188,1013423728900579470),(1189,118209782169742),(1193,123159933321309),(1195,132506722082992),(1196,118211527385238),(1198,72846267160992591470190726),(1201,21542354986),(1202,1121528814205984944),(1203,1044962122311065775),(1204,1040455770549117063),(1206,6715258910908740976686),(1207,6715272446999947296814),(1209,3514721),(1212,3481935),(1213,3449143),(1215,508965587872096273),(1217,3416379),(1219,4237634335697963120381636660080641146035175458),(1221,1040449725382910154),(1223,1008923428546789520),(1224,3481903),(1226,8264798949191549976654),(1231,1585329197751697487),(1232,1026944424327389391),(1234,13208332681419566997542),(1235,8892371100401353335003),(1240,3383639),(1241,131955220652110),(1242,1040432131183337622),(1243,9150593984536427307062),(1244,2892119),(1245,3416445),(1246,9150404814659709632569),(1247,96768768688143),(1248,1117015865104793657),(1249,113811266068650),(1250,14315123807345938333762),(1251,6510313560),(1252,436899197539975197),(1253,84672462856331),(1254,824241204979908742),(1255,96217603424395),(1256,113811198787734),(1258,26391433494542),(1259,9150283194377475915866),(1263,1044962120432017583),(1264,1040432130981970062),(1271,132505715417264),(1272,3481969),(1273,8892357587952868196564),(1274,1080987070167130256),(1276,127007553347719),(1277,172630506594330),(1280,981898531508961418),(1281,833263249520951440),(1287,69519986919880963575038067),(1291,1085491220020134095),(1299,26391433527310),(1302,58827093696526),(1308,752131377562066966),(1310,931039112868096016611281748041),(1311,594245071879327059109264850984),(1312,16643465271),(1314,119853881761885),(1316,100617059229834),(1318,1116993322700849286),(1319,136354474958935),(1321,208915330392156),(1325,72543814313632103021019278),(1326,120407731691654),(1327,136354475982937),(1331,963883576465236046),(1334,3481963),(1336,96218677321870),(1346,96768768655499),(1348,74962256293718159898493070),(1350,136347495292971),(1352,131953073455153),(1354,131951059410991),(1355,1396207697464320022),(1358,576949579437753854169768378502),(1361,8486470663288824971398),(1365,8486326530506415587462),(1366,1040449725315760270),(1368,11585672290854423691311),(1370,8412710711340798935190),(1371,136905372336297),(1378,8265082711149895884847),(1380,1121521666642092236),(1382,8855364996965891448886),(1385,1035926881885814886),(1387,136903694032953),(1392,113813011087535),(1394,119861331779735),(1396,9187564032779745624237),(1399,1085492869623087313),(1411,131948911910955),(1420,963886330949066886),(1425,53332421525578),(1426,1121520016703504534),(1427,9150670557827942441133),(1428,1630365194696540234),(1429,132505110650929),(1431,113650834045464184061886489),(1434,1040449725517127830),(1435,6510305368),(1437,9187564044322335940742),(1438,1693419987324829721),(1439,13208386729564038815782),(1440,13577312604388663763017),(1441,13577312604388730871887),(1442,1085494518957400233),(1445,1035925232752582790),(1448,1396179110161997862),(1449,511804786775564539325184919369362681987138),(1455,1117005963795832910),(1456,119857237680263),(1460,3547192),(1462,118761685926023),(1463,114363102478471),(1464,128106460790951),(1465,8892393607397393498168),(1467,8486466158589753508040),(1471,123709823778905),(1473,8486331036855090659496),(1476,75264524642109967228846280),(1477,13208413754460270772294),(1481,1121523315976364201),(1485,1121530463808970968),(1490,21475827737),(1491,7302553858654636807934968194465862),(1494,100615380738099),(1496,1040450275608510671),(1497,1121528814205984976),(1498,1116978477548707933),(1501,1441214006856900633),(1503,114363102478351),(1504,927827291655610446),(1514,1666466560019808338),(1521,1117015867454546120),(1523,62129386946608),(1527,136354476007629),(1530,1630427866859126826),(1535,1630361895557636173),(1537,1121530463808970936),(1538,8412544060559849750675),(1541,101167351947411),(1547,1085492868750647503),(1551,1247046469598402444110914919839952431605977935049799202810015844524104),(1556,1121523315238314134),(1558,1085481321462112361),(1562,1121521666105204940),(1563,116009685147786),(1567,1859763),(1574,1116992769656299574),(1575,8412683685340961161351),(1577,21475827765),(1580,21475270681),(1581,14905419600110645796898),(1584,1360166255457402894),(1587,932356186829086859),(1588,981904030141407378),(1589,8486322025257252274310),(1590,96218408665226),(1592,1085463728604979342),(1593,114363102445743),(1599,8117553796212875042955),(1605,98416425255046),(1606,788212957448323207),(1609,824254949210833034),(1610,96218408771726),(1614,66499000698579723998519450),(1615,66499000698578074529382538),(1616,1040432681274695830),(1618,1121523862846480534),(1621,788210208669253766),(1623,657601420891463735),(1624,69823804979453883109982342),(1629,100615649910926),(1633,1044962121573064870),(1634,74962256293718160435437736),(1638,1116992770998689846),(1646,1040432681274720431),(1647,114363102224523),(1648,1085495068646301872),(1649,1040449723772100783),(1650,1121521114201645228),(1652,1785971),(1664,828762948562706598),(1665,132502896590993),(1666,14942313113000029519938),(1667,1040450275608486038),(1668,2434178864865948503441732438204450),(1669,15052993577442286829634),(1670,932341891634380939),(1671,8523413693231168536719),(1677,113811198754843),(1678,1657386792259280913),(1679,1396207703839662130),(1680,8412728728488490205391),(1688,172630506618927),(1691,1085468127255666827),(1692,8523422700980246069387),(1694,9150512881256066572303),(1698,8117553800061904306330),(1704,571997215260455925765106925736),(1705,1080930438539321431),(1711,21073584178)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2399982 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b840b183051091 0x1ffc02481d1002a 0x1104094827705a6 0x1ff442884df021a) (w 0x5642b83fd0606 0x52c00a838b03b9 0x2b241ba85010d8e 0x1ac3bd875110a6)) (q (w 0x5740d4866d0e2e 0x2f43878935109a 0x2ec241836f0606 0xcbc427401583e6) (w 0x563f08483002a 0x161a04ac0950091 0x1ce442a868d031a 0x1a241f481c10d26))) (q (q (w 0x8bc15a88590cba 0x87c11d82350452 0x52c3d080af05be 0x1ac36887fd10a2) (w 0x3ac31481090e66 0x5413c8ac90f86 0x560f980bb10a6 0x120c00a869d10b9)) (q (w 0x3ae0bc8934802b 0xb3a0b1c1490029 0x1cd40d940a38146 0x7460ea8d0c82f3) (w 0x3220eec9c105bd 0x25cc0a041f3876e 0x22dc16e82778db2 0x114c234885484f3)))) (q (q (q (w 0xbd442b86bd0b62 0xd9c0b1882d05f6 0x9344c584b285a7 0x4943ff430587b2) (w 0x1a1c238818b09be 0x16f45b786c7060a 0xbec282836707b2 0x58c00a885305ea)) (q (w 0x33344018630824b 0x120c4298c3510ba 0xc2a182c1091206 0xc143af83570d7a) (w 0x804092885710aa 0x13c44818b52824b 0x271c084825506fa 0x155c126885d199a))) (q (q (w 0x213c241884710a2 0xc16363885902c6 0x4941c3c3b704a9 0x213c2418859060a) (w 0xe1a092c20102c6 0xe1e0b1884f0906 0x9541e981470f41 0x120c0b1884f002a)) (q (w 0x1a3404d891e8717 0x20b43ee85890732 0x21241c58859024a 0x21340848733070e) (w 0x120c0b1884f166e 0xc343468ba68717 0x20ac0e0439190aa 0x1cec1c8806b0da2))))) (q (q (q (q (w 0xf0c1de88590dba 0x211c42884f10716 0x9544e3837d070e 0x1ccc0b1884f0906) (w 0x30d405d86290212 0x10e4138437d90a6 0x101412743878802 0xdf61be827e849f)) (q (w 0x21341be82d303bd 0x120c12a83b7166e 0x1a320efc163109e 0x2152169c1df060a) (w 0x18a442b8305183e 0x4243b0873304fe 0x1cec16981b10e82 0xef417987011a0a))) (q (q (w 0x20b40ef81251092 0x214412a8b37109a 0x213c24189c709e2 0x211c1be837502c6) (w 0x51c35487a0824b 0x214c241876d1092 0x540b18125109e 0x51423a8c7283bf)) (q (w 0x1aa41db896d1092 0x120c0a387a104aa 0x58c0928201109e 0x12d400a81df04e6) (w 0xdf417d82f502c6 0x2124140884e802b 0x58e59b884e824b 0x5520efc7610211)))) (q (q (q (w 0x299c43c415581c6 0xa062da87aa84ff 0x1712169c2bd04dd 0x9044468b9b0506) (w 0x33946a842838486 0xbce49e82c30582 0xa420adc15b0179 0x1a02148c84d0cea)) (q (w 0x19217acb890556 0x1eba182c6db0ef6 0x9a21bec14b0ace 0xdf446082698162) (w 0xe2e07e83ec86fb 0x2d046854391822a 0x20542a285b10b0a 0x23041be88ad10d2))) (q (q (w 0x1ba417088bd04d2 0x9a4460837d115a 0x2b4c03586d10ea2 0xe660bb817502e2) (w 0x9a446082ff0091 0xa9c31f89bc875f 0x15540d486c1051a 0x5ec0bb817502e2)) (q (w 0x214c2a785510ad6 0xebc4b3885304b6 0x5c61cc85510a9e 0x10ec2738181113d) (w 0x9a4460837d115a 0x5020b8c8bd02e2 0x7c418041758e5e 0x1b2c2ea86c706be)))))) (q (q (q (q (q (w 0x9e0b880270ade 0x5c44d0841319d1 0x3fc3618c8c82ef 0x5de06581770136) (w 0x3fc361802f1401 0x26c0bb81ef03e2 0x5de0b889a10196 0xf5c0a186c300cd)) (q (w 0x5c44d081f103de 0x7bc06580ff005e 0x10a2033c1711342 0x3fc65881f1818e) (w 0x7c2134c6c70196 0x7f4017802d004e 0xf7413480f90196 0x10fc348844307c6))) (q (q (w 0x19c0bb80491342 0x50c1d9402782e2 0x9c3658b1908ee 0x14dc2678382804f) (w 0xb601380fb0196 0x10fc033c1fb0301 0x3ec065802d18d2 0x3ec00c402d804e)) (q (w 0xf8c1f2859482ef 0x7440cc849683e3 0x87c24d81fb8436 0x50c0f88cab015e) (w 0x3ec01683e507c6 0x9e065802701ee 0xb604d81fb1385 0x1c0a033c0670845)))) (q (q (q (w 0x19c17b82fb07f6 0x32c04d8cab005a 0x7c607d80f7004e 0x7c402486170d7d) (w 0x9c0a380fb076e 0x7ec4fa806683f7 0x7ee07d80270196 0x1354409848f04a9)) (q (w 0x5dc07b80270196 0x4b44dc817c84d3 0xecc181815a851b 0x2440bb83fd01c6) (w 0x51c028435f83f6 0xecc1d88025016e 0x9a41e980130116 0x5a40b386e50496))) (q (q (w 0x7c40fd835f1026 0x9607b80270196 0x1c42028c2a7053d 0xc0c0be816796d2) (w 0x5dc24783fd01c6 0x30dc26a8c8b00a2 0x9bc009416981ee 0x196c024816901ba)) (q (w 0x3dc61b8c8b00a2 0x1b6c16441698196 0xf9c09680130e4e 0x123c0288169076e) (w 0x30dc26a8c8b0092 0x5dc07b80cb0cb6 0x1b540964051804a 0x8ca04fc09f076e))))) (q (q (q (q (w 0x14242c08a5f0a4a 0x108c18182f702fa 0x25cc04f84c90766 0xff436886d91362) (w 0x27e11482e10122 0xa04096846d0e3d 0x5a61fe83b707ce 0x7c64a981470e61)) (q (w 0x5f44d8871f0262 0x110c2c08b9b149e 0x2b94211830305ee 0x38c0b484c90766) (w 0x3ec01380cb07fa 0x144048802502ee 0xd40fe810e82d3 0xed44ef836d0372))) (q (q (w 0x163c146405380a6 0x178402983030662 0x10fc2218703076e 0xb4005806705ee) (w 0x27c0248d37086e 0x3dc01383fd01c6 0x144048802502ee 0x5c40b480cb01f6)) (q (w 0xff4071815a805b 0x122028c30302ee 0x18f41538a9d0d9a 0x14e0b883f31736) (w 0x22dc0ae82bd02cd 0x10fc2218053149e 0x17541f38c1700ba 0x204c02883b3076a)))) (q (q (q (w 0x9401689950f9a 0xe5407b80fb02ee 0x9c06583fd01c6 0xcfc3e6402582e2) (w 0xb60128027109e 0x1754028c4d706e5 0x3fc3618097005e 0x1ffa029c0250196)) (q (w 0x11dc32086df195e 0xe0402980f908e6 0x940658077054e 0x1b84375804880a7) (w 0x1a4268865b0ffe 0x9406580e30dca 0xa42034c47301f2 0x27e1fe80e31646))) (q (q (w 0x61c0838bbb0fa5 0x2c8c426409f813e 0x4244bd83fd013e 0x12204fc06b0da2) (w 0x9404f80ff98d6 0x27e034809101f2 0x32c41a883fb084d 0x27c02b817f09d6)) (q (w 0x3e401280270196 0xdb41b4805d08e6 0x14c016835700d2 0x9c3618050804f) (w 0xd9c211402d804a 0x32c013802d05f6 0xbc23b8b18804f 0x50c1da4025804a))))))) (q (q (q (q (q (q (w 0x782012c027004a 0x5c418040278372 0xbe0b8895c805b 0x249a028c1711341) (w 0x5c4577405382e2 0x460b8801080af 0x30d2034c1710e39 0x5c4475409f82e2)) (q (w 0x3e60b885028197 0x313a083c1710ed9 0x5c4495410f82e2 0x5a60b889f282cf) (w 0x30120bbc171182d 0x5c455a417d82e2 0x61e0b886b482ff 0x269a0dcc1711a71))) (q (q (w 0x5c41d341e182e2 0x7f60b884be83f7 0x2a125c1710cd1 0x5c40f6400b82e2) (w 0x9a60b8857c83db 0x692146c17107b5 0x5c41cd41a582e2 0x91e0b882468523)) (q (w 0x1712164c17107bd 0x5c469042f782e2 0xc060b886a285f7 0x34200dc1710035) (w 0x5c40c540d182e2 0x8660b882188317 0x34220b8c1710505 0x10ec03b80af0872)))) (q (q (q (w 0x148459442838a4e 0x316062885e8663 0xb9c02481cd0b05 0x123c3e2435185d6) (w 0x2ec40128d0686bf 0x864079842686cf 0x7144df819c86d3 0xb9405e85830df2)) (q (w 0x21ca1b9c2eb05ce 0xedc2d7810b1766 0x1d040c9858b0217 0xb9405e81b10df2) (w 0xdce1b9821f05ce 0x64c2c582050215 0x160c37c8741033a 0xb9c17280bd0362))) (q (q (w 0x217c1b9804905d6 0x3b607687c48217 0x5ac0cd8a5d10c5 0xba4173810d192a) (w 0x31b41578a968337 0x66c4e886c30f8a 0x1c4438586c10e2a 0xa1c04d80ed04be)) (q (w 0x3b622a810b06a2 0x38c6618a390f89 0x864639821f0bc2 0x2184191810706d2) (w 0x3b6085835101da 0x41e16f814d05c1 0x11aa076c0ed10d9 0x5aa085c2e905ce))))) (q (q (q (q (w 0x66e17482e71a36 0x169a102c2af0f89 0x29b42ad81930e96 0x4240d9873312f2) (w 0x64e17582e705ca 0x6a436d820505b9 0x156c2b885e5043e 0x16bc17281090e66)) (q (w 0xbac0d98a6d0b4e 0xb9c076886b10da 0x219428588e281db 0x1c5c071819a840b) (w 0xba417280bd02b6 0x77e0ef85fa8433 0x21b212fc1490fc5 0x21bc17582e70662))) (q (q (w 0xd7c08d40ed81da 0x5d208dc1090e1a 0x218a0bac2e905ce 0x218c0ba818109ce) (w 0xb9c59141758302 0xd44436435f85d2 0xbf412f886486a3 0x246c38989bb0216)) (q (w 0x87c16e86d10da6 0x664068803b054e 0x218c076884706a2 0x31201dc86d0302) (w 0xb940ba886507c6 0xedc436818110c6 0x285c42f403b8076 0x4ec24184e10326)))) (q (q (q (w 0x1c3c38b886507fe 0xb9c17280bd1646 0x4400886705de 0x21b417682e90006) (w 0x21ac430818110c6 0x120c03240018076 0x6041af88628007 0x1c4c18240c590ca)) (q (w 0x6c270813b0e32 0x218c17482e70956 0x314000803b0302 0x21cc14e87c48003) (w 0xd42000c0010037 0x21840c088630432 0x24442f403b90be 0x5ac086894a818b))) (q (q (w 0x16b406287470e2e 0x21b413281cd0d9e 0x218c17482eb05ce 0x211c35c803b0302) (w 0x332062c85f01da 0x66c086810b8e2e 0x60443180fb06ee 0x3b4423803b10be)) (q (w 0x99436780c5105e 0x217c07688470d72 0x8ec073403b8076 0x52c0b587a30e32) (w 0xba4173894b021a 0x604431800110de 0x512062c0ed108e 0x6c4071871506aa)))))) (q (q (q (q (q (w 0xb94062886102b6 0x60443182e905ce 0xec17382e5040a 0x672000c00110de) (w 0xec000806f0a16 0x46a000c2e705ca 0x77a01dc2e905ca 0x31600082e905d6)) (q (w 0x1b1415040e784a6 0xec43080fb01ce 0xee43280ed108e 0x1b1c4a3833110dd) (w 0x417582e710da 0x3b442383510332 0x12ac19940e78036 0x15c4152863d01c6))) (q (q (w 0x1ccc2b088e502f6 0x42438782530c16 0x21ac05e80c504e2 0xba417582e501ce) (w 0x211c00d803b0002 0x21c0a2400181da 0x240a387528037 0xee078811f001a)) (q (w 0x28f2043c38109b5 0x269440c40c58af2 0x2242073c15102ae 0xf1414040ed8e7e) (w 0x4b208dc6170c46 0xc8c1c2413b891e 0x56e1008aaa82a3 0x19b4170804305bd)))) (q (q (q (w 0x16ec09840438db6 0x1bc65d416b9166 0x6cc4c888d3121e 0x3c415241758252) (w 0x4bc129817502f6 0x1aa20bac049160e 0x234a0c9c8b30b76 0xce43a4419b8a76)) (q (w 0x87c35788db0542 0x1dc17082a7057a 0x60403586d1001a 0x5d607881750fae) (w 0x9ea0cec4830471 0xabc16f41df952a 0x1f5c0ba8859040b 0xfd20bac06b0da2))) (q (q (w 0x9dc16f42198332 0x2eb416d425f89ce 0x1fcc138c11705be 0x107213bc06b0da2) (w 0x514548804900de 0x9dc08f814713a2 0xb6e0ba88a50352 0x19b43bd82fd11a5)) (q (w 0x1fcc05e87170352 0xb960ba88a500d6 0x2744024814703bd 0xb6c42c82e5023e) (w 0x8143eb41df8fae 0x2164102c06b0da2 0x77e0ef80f105b7 0xdfc62c84b706c5))))) (q (q (q (q (w 0x5243da88b304f6 0x208403586d1028e 0x5d445287d7117e 0x9ee00081df1106) (w 0x51c0a481930f69 0x9520c9c1df1106 0x5241f588b3033a 0x2f437c8193028e)) (q (w 0x47c13d885901e2 0x9da0c9c1df1106 0x5d4452819301e2 0x4330417585b6) (w 0x67600086dc8327 0x1b9a0efc0011389 0x432b42778002 0xb6e000879484f7))) (q (q (w 0x34120b0c00102c1 0x468542e58002 0xba6000898685cf 0x75a175c0010741) (w 0x40f241d78002 0xbb6000866a83cb 0x2cd2000c00100e9 0x22ca03ac3670516)) (q (w 0x137c3eb85330276 0x94264812b076e 0x2254035871f06ca 0x17841d842ef86da) (w 0x6640498967150a 0x82e114820a860b 0xdb418285170091 0xb92198c1810d8e)))) (q (q (q (w 0x32412a8c5b0916 0x25143d583b705c2 0x2441da81110762 0x1ac0c286d104ae) (w 0xcc43cd87ad0f66 0xc140248557010a 0xc161b681810d8e 0x1c22a80910cb1)) (q (w 0x2e943e6433186da 0x4b419cc8b70667 0x1b6c2658483013e 0x104c05e81a912e6) (w 0xec41db817707b2 0xc1419880190222 0x942096c09106da 0xb0420343058776))) (q (q (w 0xbfc1774331994a 0x4b4024836d155a 0x1c32c412d8122 0x4b4177c94b06da) (w 0x10f2096c12b0122 0x24409682ef0332 0x941b2412d8256 0x5b60b681a285df)) (q (w 0x2ab4003805918d5 0x166096809306da 0xa1415382d504f1 0x32c226844f05e2) (w 0x62c26f82d709c2 0x90c2f08413030e 0xec41db88ed02ee 0x7540c0800d0406)))))))) (q (q (q (q (q (q (q (w 0x2ab4096805918d6 0x87c049800706da 0xec405a8a5a830f 0x2742101c09306da) (w 0x9e626f8243804a 0xdb402c81870406 0x14420984de830f 0x24c1d888ed0496)) (q (w 0x3240ee420386da 0xedc20984df09c2 0x5bc0db83190762 0x73c0d486db0346) (w 0x7546338a8516e2 0x80c0c3800718d6 0xdb455680590302 0x9e20b7c12d0126))) (q (q (w 0x1640b7802d071e 0x24c1b683b111da 0x27604e885880b3 0x27d452d806709bd) (w 0xdb404983b1001a 0x73a006c12b00b2 0x62a033ca8516e2 0x17841ce806d0486)) (q (w 0x1b1c0968c6700ce 0x16432c83b10302 0x4ac042800711da 0x742036c09306da) (w 0x17a036c06d0482 0x2ca0b7c1d503ee 0x24c0b7805f14e2 0x2ce0658d4480bf)))) (q (q (q (w 0x2a242c880b504a1 0x5bc02f82110ad6 0x16400386590762 0x4ac1b681810d8e) (w 0xe0202cc06d0126 0x2cc03b82a70c8a 0x4b45b883b1051a 0x4ac02c8a8518ce)) (q (w 0x9e202cc09306da 0x1b402c800d0496 0xdb404988ed0256 0x16617784de801b) (w 0xec202fc36d09fe 0x53c1b6805f00a2 0x1641b688ed01f2 0x7cc35f405186da))) (q (q (w 0x9426f84e10762 0x1241b683650c02 0x360068051010a 0x32012c0d50ca5) (w 0x122006c12b0122 0x8a4113405198da 0x17e0cc840a80b3 0x4e2036c179167d)) (q (w 0x43a042c0f104ca 0xd8414440b381fa 0xb3c02382d08197 0x22404d87a4808f) (w 0x7640b68c6c8137 0x43e241825481f3 0x17da096c3410821 0x27c5cd41398ab2))))) (q (q (q (q (w 0x20c0e7414f8d06 0x133465040838b12 0x5e64ef804882db 0x22c20c3c2e502c9) (w 0xa2c240418b945a 0x6f40f641a388fe 0xd9a0dbc21b043a 0x340c02441cf8906)) (q (w 0x7760ba86e483a3 0x9e0f78217004d 0x122046c08d0091 0x3cc23e41ed848a) (w 0x1f423041f3883e 0x904024407d84aa 0x80e384851e83ef 0xcdc127869b0001))) (q (q (w 0x271c12a870f0a36 0x1bfc0ef4001817a 0x88c27883bd017e 0x271c12a870d12f2) (w 0xca205fc1090366 0x116402440eb81d6 0x8460e18cc483bf 0x233210dc4030d2d)) (q (w 0x41a111c87f0692 0x6c44c1806b0da2 0x92113c2ff020f 0x6dc650402592a6) (w 0x215c11f88588483 0x216211fc8490fc2 0x21443fe88570506 0x91611080428487)))) (q (q (q (w 0x93e05781cd0352 0x83610785f90419 0x902107c875118d 0x342120c19902da) (w 0x73c00c42798d8a 0x24c27d89e0839f 0x24e04c847b02be 0xecc0bd806f121d)) (q (w 0x241431842858ade 0x178c10f857105c2 0x18c2144c60d0bce 0x1b6c48182e11656) (w 0x16bc32787870f02 0x24a144c60d0512 0x60a049c32307aa 0x620c1c23b07a6))) (q (q (w 0xa2e241848d06ce 0xd2a0a8c15106cd 0x502168c84f136e 0xbb2177c3b909ea) (w 0xbbc15a866305d6 0x2d7c030834a85d7 0x12218cc8871106 0x11dc1cb42118422)) (q (w 0x278402e8c6c8653 0x15242a58b42866f 0x8840e680428683 0xc0618080488697) (w 0x2c1c122c245015d 0x5a1a8c1a9117e 0x122158c62b0562 0x81c2b0435587da)))))) (q (q (q (q (q (w 0xe6274803886bf 0x8721b0c3f90545 0x21521b1c04909f6 0xd9603586d10c92) (w 0x10ac24e8bff0629 0xa3412a868f0192 0x16a2146c395076e 0xb9a18ac1cb0b72)) (q (w 0x79c2d443699682 0x742bd41cb8396 0x99c2ad818d0c5e 0x1a5200ec53b061a) (w 0x8ac3448b8b0042 0x1f4c29d80550396 0x1f543eb87cf0f7a 0x63615b82bd0576))) (q (q (w 0xa22038c5af00e1 0x87402441e796fe 0xdce15382de843b 0x1adc15181d3036d) (w 0x12207ec0fd032e 0x76c08840998132 0x193a1bec3e3106e 0x280a1bfc54d0a96)) (q (w 0xaac0e0888d02e2 0xaae2c483470982 0xeaa1a3c23705b9 0xab41a3438388ca) (w 0x9861608260868f 0x149c16f85710c85 0x179a12cc259070b 0xefc23e438f801e)))) (q (q (q (w 0x53e341814f013e 0x20a1ccc4e109bd 0xb8416f821f054e 0xca6194856e8107) (w 0xbaa036c57100d9 0x2bc16f83150356 0xb0c019439b8a76 0x1c603889648067)) (q (w 0x2e6c0b882a70c16 0x41a0b8c015111a 0xff45ea41079176 0x2072161c785018e) (w 0x54e0a9815705c6 0x2cd20abc58506d1 0xb8e1b389ef17c6 0xe621b4c379081d))) (q (q (w 0x95c0c2437987fa 0x271c2ee81ce8733 0x1120e7c0bd12e6 0xf0c4cf830d0682) (w 0xd22022c48b090a 0xbf43f9439d94be 0x3244cf80d90743 0x2f44b987170ff6)) (q (w 0x1ac3bd81a90cda 0x2fe59b80be81b3 0x23da092cc4d0249 0x194a1d3c48306ce) (w 0x1acc32843af89f2 0x1ac3bd84f9065e 0x1eec0e487ca8763 0x1e6417e87a8876b))))) (q (q (q (q (w 0x117435487e485fb 0x13e418d43b98f32 0xe9c52f431b8772 0x2d4409c8632874f) (w 0x22a209cc25b0c1a 0x57c01f41c98392 0x57e0cb8048807f 0x1220cbc2010491)) (q (w 0x23c02441998332 0x2260448048811f 0x12210ac2150091 0x75402442138426) (w 0x9261008a0283ab 0x283a1dccae10091 0x32ac02443bb8402 0xf1e5938048877f))) (q (q (w 0x122166c2010599 0x2a1402443c98d62 0xf364e880488797 0x2cea1eacc930091) (w 0x31cc02443d78402 0xf7e4f0804887b7 0x12202dc05b0091 0x340402443e799c6)) (q (w 0xfb61008b8287d3 0x1220d0c2010341 0x273c024437786ee 0xfd6524804887e7) (w 0x9321fcc2011695 0x199c024424d8402 0x3a6074804887f7 0x122072c0e50091)))) (q (q (q (w 0x8040b9439f873e 0x2e005804882e7 0x1221ffc4370091 0xa40244401936a) (w 0x101668680488053 0x1220d2c1a50091 0x8042ca440799ba 0x103e4b480488817)) (q (w 0x122208c6390091 0x31c402443ef87de 0x109e3a780488847 0x122214c69f0091) (w 0x344024407f80fe 0x1096212804881a3 0x12209ac1350091 0x196c02442098412))) (q (q (w 0x108621080488857 0x12221bcc950091 0x80401d44398e42 0x80610c80488077) (w 0x12210cc3050091 0x17c024406780ce 0x5be0b7804880bf 0x1220dbc1b70091)) (q (w 0x5b402440f981f2 0x26e04d804882db 0x122182c3910091 0xcc024427984f2) (w 0xcde19b80488067 0x122120c2410091 0xe2c02440938126 0x5c60b880488717))))))) (q (q (q (q (q (q (w 0xe8a024c0fd0091 0xf3c0c340fd838a 0x2bc12a89c7045e 0xe8e52080768723) (w 0xf3e2a685470bed 0x1b442738003166d 0xda001c06b0ef6 0xb7221dc6cb16c2)) (q (w 0x1b6c360866d014e 0x10f609483cc814f 0x20a119c4e70465 0x61a041c06b0da2) (w 0xd9446841879682 0x10fe0a383ea86cb 0x142220c10d0641 0xe2400683cd1a3e))) (q (q (w 0x17ec1ab83788887 0xd9409c801686f3 0x1da4143834f0562 0x1d840d486c100d6) (w 0x61a00bc25b0212 0xc542d886e90c26 0x1d043a8853b0bee 0x1d8412d83cf0362)) (q (w 0x1ac36883470212 0xd14118812c8273 0x88c43f86a50552 0x1d440a9813900ee) (w 0x4b6314810700d6 0x9ec176833d03d1 0x10c40618a3f047a 0xaa4156865d0cc6)))) (q (q (q (w 0x17ec2fb80cb0642 0x14ec16f81cb05de 0x208446680af1106 0x1c7c3688017025a) (w 0x1d0405e86f900d6 0x4243b083cf0362 0x6a43608443020e 0x112a00bc25b0882)) (q (w 0x3542d186bb06f2 0x4243b08441002e 0x5e12d81b10e82 0x19b41438d5f0821) (w 0x30e00b825b0352 0x1d4429681f10dd1 0x32e00b810700d6 0x229406c843f0a5d))) (q (q (w 0x30c08380cb1106 0x30c0838409002e 0x5e0d88741002e 0x1ec2061c19b1199) (w 0xac403b40cb8ace 0xcfc01e40d5850e 0x5e10280170296 0x1b4432480a30641)) (q (w 0x96c0d4866d00d6 0x28e0a580ca807b 0x1b444698bbb0fa9 0x61206cc01700d6) (w 0x5c06c810784b6 0x5340d3847e802f 0xf0c29486a50906 0x1eac216811d0e3e))))) (q (q (q (q (w 0x19fc044809b0172 0x12640b2836b084a 0x8c411d81c5021a 0x4bc1908047043e) (w 0x19b40358153015e 0x1d8412d83cf0352 0x1dc15682a90212 0x87c0e2836a808f)) (q (w 0x1b94057812f011e 0x3a409a804702ea 0x1eaa023c6c704b6 0x22404d829308be) (w 0x12641b5817b00de 0x4bc10f823b038a 0x1be40d486c1015e 0x1b9205cc25b017a))) (q (q (w 0x714207836b011e 0x5d4057812f043e 0xa1c02380bb0172 0x11e12d80170d8e) (w 0xdac031808f03b9 0x4bc10f81c5081e 0x1dc157814b015e 0x5c363825b008e)) (q (w 0x11e0a38a94802f 0x96c1e7822711a5 0x96c0c281090ec2 0x1ef41414017802e) (w 0xcfc1bf87d50fae 0x354314806b0ef6 0xbfc4694017802e 0xe2421b83cc80c7)))) (q (q (q (w 0xabc08387d48173 0x71455b802881ab 0x366057812f043e 0xf2053c0d5014d) (w 0x5c143825b01b2 0xf405381a8807b 0x29e0fb8ae8807b 0xa60ef838f0051)) (q (w 0xcfc3e680030f95 0x35601e83a30302 0xedc1f185310f8d 0x2ec3e987d50f96) (w 0x1f6c00281810052 0x192419f80af043e 0xf400b828701aa 0x228a002c06b0da2))) (q (q (w 0x6ba014c8b10006 0x1406a833f0cf6 0x5a002c06b0da2 0xf61d180050106) (w 0x85c01680b10d05 0xa9c4468c03061e 0x1400b83a300ee 0x106c64e4005807a)) (q (w 0x139c374401782ee 0x1442c884f109a 0x10ac0af8050805b 0xf61e68389023e) (w 0x84181828d07b5 0x1542b9855b0f42 0x215442b868d0306 0x214442c884f10ba)))))) (q (q (q (q (q (w 0x424399806b000a 0xd8a041c1b10e82 0x2ee02883b906da 0x1542ad817b0606) (w 0x22dc2d188b111ea 0x26408a88b3115e 0x42439983890106 0xf6210803c80ab)) (q (w 0x1182016c1810059 0x1f3407d82bd1246 0x604012403d807a 0x23d4035877b007a) (w 0x26408a88b3116e 0xb42012c055005a 0x6ec42c885d0702 0x9400286c70422))) (q (q (w 0x6040b1884c805b 0xb4427885d0516 0xb82016c005004a 0x6dc203825312c6) (w 0x337c10f80b50dea 0xf7c0288393038a 0xe240168199007b 0x3e407f4025804a)) (q (w 0x2bc0ab86e8805b 0x215c03587510b62 0x214442c884f10aa 0x2ba02ac0050ffa) (w 0x3f418b40838e36 0xe244a5810d015e 0xf5421e83be81ab 0x101206cc389001a)))) (q (q (q (w 0x196402d805d0162 0x3641c480d500b7 0x15602a80d58d72 0x96462c84f103ad) (w 0x1b443e186e9015e 0x213c00a885700d6 0x143fe885110b2 0x2d410c40e9804a)) (q (w 0xe4c02881d519be 0xe24074819907be 0xf4c04e40b580aa 0x27600288590f42) (w 0x9405a86290485 0xe2401e4025800a 0x9602a80250332 0xc0c2d385cf0ab5))) (q (q (w 0xf24046894906ae 0x1ccc3a0823b0f42 0x14ec08481b1015e 0x25fc3d0403d90aa) (w 0xf40c0814b109a 0x21640a488570fc2 0x2c9201ec025000a 0x34a02ac0f5083e)) (q (w 0x91c22882950532 0xbec13a8599018e 0x137426b84d30a6e 0x15432c810103fa) (w 0x33a40068051077e 0x15601280330132 0x1dc0e4818d015d 0x1dec39987410dfa))))) (q (q (q (q (w 0x4240d8866d0e2e 0x1540d480bd00d6 0x141c4814901b2 0x15601e8099004a) (w 0x3ec21581fb0989 0xe2406c805b04ca 0x9401e809900aa 0x1e841f2807e807b)) (q (w 0xa9c10f823b0c8a 0x216400a8077015e 0x2840028389004a 0x2b407e892e80ab) (w 0x21342d8811709de 0x1f8442b80550302 0x9400288590292 0x16e0f1840680ab))) (q (q (w 0x86412881bf0972 0xe4c19b81d50792 0x6641c4821d00a2 0x9601e802500aa) (w 0x1b201ecc4d04a9 0xa9c028864502f6 0x2846748077001a 0xe2442a8857002a)) (q (w 0x87c0334055800a 0x19e1e380af03b2 0x3c03380031099 0x604208838909f6) (w 0x19e012800500aa 0x52432a843b0059 0x1044033884f07c6 0x141c480550302)))) (q (q (q (w 0x26dc34e402d804a 0x5c442e801506ce 0x1560168005004a 0x44450b84d319d1) (w 0x9400a838900aa 0xe041014055800a 0x1442e884f0516 0x1f841ab813280cf)) (q (w 0x1b61f181490222 0x1b4427823300cd 0x1541c48181109a 0xb60128005005a) (w 0xb404c80d919d1 0x19e06a802c80ab 0x297c16e846f0da1 0x1954071821f0606))) (q (q (w 0x2e41c980bb00a2 0x24c00c8389043a 0x34415381990302 0xb4012806700aa) (w 0x6dc1d481f880a3 0x17c4a38ce502f2 0x15406880510b12 0x9401680670332)) (q (w 0x1417f8858804b 0x51c5b0402d804a 0x2162028c0f70036 0x1560128005010e) (w 0x73418583b70209 0x22c411583531716 0x22cc45b88af0b46 0x17e01281090e66))))))))) (q (q (q (q (q (q (q (q (w 0x17c033c14b0815 0x17e0128055022a 0x22c54a893f00c5 0x6a4355805f00de) (w 0x27ec031405f804a 0x43401281a90cda 0x17c02a80f7006e 0x43412981c680ab)) (q (w 0x17e07d894b02b6 0x18e00282ff06a1 0x4c202ac02500aa 0x13a408b830903ca) (w 0x25cc34280af05be 0x1b603586d1017a 0x22a4383807f8fee 0x7c01a88c71052))) (q (q (w 0x21e114841c806b 0x23603b82bd0769 0x1bc04584ad127d 0x344eb86ed1976) (w 0x7c01a88d7097a 0x10a049c1a90d56 0xd5c2d5830b0b72 0x22ac0e6805f0cb2)) (q (w 0x1d040d488b1115e 0x141be80438362 0x94050809300aa 0x24e310818a80bf) (w 0x266546820b0f71 0x264056c29d18c1 0x1aac02f806f0116 0x1f6a02fc0250352)))) (q (q (q (w 0x25cc1db868f0276 0xc740ed40b5817a 0x2cc00c80b516de 0x17c0508055012e) (w 0xdf433788b08167 0x3dc01b810d0166 0x28402a8097004a 0xd5c5fa403780be)) (q (w 0x734191898b050a 0x17e17f802480ab 0x1f32059cb371099 0xa2205ac60d0dae) (w 0xbfc12a8859076e 0x1442e80370516 0x60405940b9804a 0x2e4002885d0516))) (q (q (w 0x2ce002884f006e 0x1aac037808b0459 0x6a40bd8a5d1976 0x9b4012859d007e) (w 0x3401b86c70386 0x1bc04580ac807f 0x1aac52681291976 0xdc13680250352)) (q (w 0x262056c00d0166 0x6a4037808b0d56 0x2b44eb86ed1976 0x9b401284bd001a) (w 0x2056c0b3006e 0x1aac3b48127041e 0x16740d4806b0032 0x70c2ab839502a2))))) (q (q (q (q (w 0xa2c05680b30d8e 0xa9c5b940b9806e 0xb8c2ef83350bc2 0x3ec275848100ea) (w 0x43e540758646 0xe5403a8b2f0032 0x2b405c86c70aae 0x9541db81a90db6)) (q (w 0x2cc0358769041e 0x6203ac0370516 0x264000806f1296 0x1aac3838147074e) (w 0x22a403681a90fee 0x2b403a88c71052 0x9b42ab8025072a 0x30b2000c0b3006e))) (q (q (w 0x12ec23087ab043e 0xe9c3e682bd04de 0x445b82ff1166 0x601b8557004a) (w 0x29140e740758302 0xecc0718434815b 0x1cc2048c091098a 0x9ac0a382a704de)) (q (w 0x15400c8091149a 0x1d044a983b713f2 0x73c12a870f0d56 0x2b405e81a90362) (w 0x2cc01b80250516 0x22c202ac0750002 0x1d600288ab049e 0x2a34048c2450351)))) (q (q (q (w 0x1403a8055118e 0x2732000c001004a 0x9940dc8167012e 0xbfc3eb405581f6) (w 0xf741d94075892a 0x1d428d405380a6 0x83403780530606 0x5ec38786ab024e)) (q (w 0x167405e81a90032 0x4012803f02a2 0x28401b86c70386 0xf8c0f081e6807f) (w 0x33a4000803f006e 0xfc0318024807f 0x176c11481ae80a7 0x14c1f1806b015e))) (q (q (w 0x28401f80550032 0xde0008037004a 0x338400685430e91 0xb7c10f88a9054e) (w 0x5243fb80af0ac6 0x26201fc06b0da2 0xfc1d980dd00de 0xbfc35588db07c6)) (q (w 0xdc42e8a8d0352 0x60008025000a 0x4a01bc6c70499 0x87c19d40138cf6) (w 0x1b8400980af08a6 0x4e0e6806b0da2 0x9c0f7829708f9 0x1a404f82170c82)))))) (q (q (q (q (q (w 0x1bdc5df8a26804f 0x162434183d9043e 0xdec3408290807f 0x22741a5405387c6) (w 0x1bc6058cba80ab 0x18e26d841d054e 0x11e05780470fe5 0x17c4528b070ac6)) (q (w 0xb435c8729001a 0x18c0d4405f804a 0x5d4012822b01e2 0x1f82016c02d00be) (w 0x14342d78147075e 0x1dec10f82290f42 0x14427806b015e 0x1bc202fc02d004a))) (q (q (w 0x9400686b90026 0x4e016805f19d2 0x10741148d310f65 0x32ec129806f0116) (w 0x4c078812902b6 0x1ae401281a90cda 0x65a009c05f19d2 0x5c04580d703f2)) (q (w 0x29740ac82c91976 0x251c5c986ef0d32 0x1b1c674800d0026 0xb402f86b9004a) (w 0xf64262400d8002 0x3ec1328415004e 0x15405740138d72 0x140d480290006)))) (q (q (q (w 0x40068181004a 0x1bc0458092801b 0x17c35c80050086 0x70200bc025001a) (w 0x1a82013c21f158a 0x10e363894702f6 0x1a415382171805 0x9c021803f02c2)) (q (w 0x22c40e680170aae 0x14016800d1022 0x224a006c001004a 0x9400280af0296) (w 0x14c6744017801a 0x9e006802d0002 0x285c1fc863b0e91 0x160416c83590dee))) (q (q (w 0x604147801316ee 0xf8c01380170d72 0x340128005005a 0x52c0cb40138002) (w 0x9436380371726 0x341f181c10912 0x5e01680010026 0x300c0da81eb128d)) (q (w 0x5c0a58249032e 0xb41f184890382 0x4012800d0026 0x400281248003) (w 0xc0c2338318801b 0x11f424081750906 0x9041cb82bf00de 0x418280fb0332))))) (q (q (q (q (w 0xe7400083188027 0x1da006c00d0026 0x34009c8db11ce 0x1ac3688258801b) (w 0x2b3442b8015001a 0x5e00288590002 0x1404e8147047d 0x11439f40258002)) (q (w 0x1c7c12a8a670a5e 0x2f437c806b0ea2 0x1ba40a38bc0804f 0xb600083c307d6) (w 0xde24186c50c89 0x192c212403f84aa 0xfa021c0fb0206 0x33c4a5808907d6))) (q (q (w 0x6241cb8043075a 0x400680331546 0xfe00b80fb0716 0x12bc194863b08f9) (w 0x3ec01f819907ce 0x36363800d002e 0xb40008a6704a9 0x1614173403f801a)) (q (w 0xd0424580270b3e 0xf0c0738349133e 0x1c7c3a88733007e 0x641f7806b0212) (w 0x5c00086c7001a 0x66402183ac801b 0x41c580fb057e 0x38c2dd857a807f)))) (q (q (q (w 0x234c133817b057e 0x220c021c8cd0cca 0x5d401f80190002 0xfba022c017001a) (w 0xfc02280538d8e 0x400b800d02ea 0x213c104803e801b 0x2cf43e64017800a)) (q (w 0xeac45b88f5149e 0x1da43688005109e 0x22cc00b801900d6 0x120c1c24045801a) (w 0x5ec15f80e30af6 0xc342d182670ab6 0x1b440008879115e 0x213c084873300d6))) (q (q (w 0x82402988b1000a 0x22cc00b8019008a 0x4002800d109e 0x136c56b8be6801b) (w 0x136442e80150456 0x2164000800d159a 0x42ec4017800a 0x14e20e80ee808b)) (q (w 0x4c02ac2ff0019 0x13cc1108a3e80bf 0xdd43f983bd015e 0x27c0918255138e) (w 0x316423f81a30906 0xc44a586d10572 0xeec166806b0fae 0xafc0008883001a))))))) (q (q (q (q (q (q (w 0x17c02a817501f6 0x2a544ea4063802e 0x192c4a5806f0e5a 0x25cc20c406982ea) (w 0x43402680cd016e 0x1cb40a3894b126e 0x3ec0ba821f152a 0xfac0d68052809b)) (q (w 0x127c18840539106 0x3344e4807b0e2e 0x1fcc49b810d13aa 0x14c39681471296) (w 0xc0c3eb8023009a 0x1b9403488a50346 0x5ec031826d1852 0x208400680fb057e))) (q (q (w 0x44418175117e 0x8e00b805f00aa 0x6444181750085 0x13cc51f40438002) (w 0xd34110825709ee 0x2bc0c281ab02d6 0x5143f9807701c6 0x1643da8081028e)) (q (w 0x220c09588d3160e 0x6a4355806b0e3e 0x9b437280010032 0x5c00680230086) (w 0x11a00bc05502ea 0x22fc00b88a500da 0x1afc00680551042 0x254024400d801a)))) (q (q (q (w 0xfc4016810e802f 0x8e006802501f6 0x254c21080170d4d 0x3ec011802d0192) (w 0x5e0068025010a 0x27341fe813706ed 0x2732011c0fb1546 0x10e1208095011e)) (q (w 0x9407d80170402 0x1ff41414017801a 0x2b3442b868f10a2 0x640068001000a) (w 0x74c0db4025802e 0x3dc04a8493054a 0x454003800902be 0x182023c00d004a))) (q (q (w 0x12625d86350692 0x90420081e31a1d 0x87c024404d8332 0x3dc5268a4f0796) (w 0x11c0cc8201009a 0x9400b80190002 0x120c12c4047801a 0xb43688255004e)) (q (w 0x11c000801900d6 0x339402d4027802e 0x109c04783df03aa 0x80402180f7064e) (w 0x9402380270332 0xbfc0068001002e 0x8a012c013002f 0x1c7c2498713000e))))) (q (q (q (q (w 0x139c12f8141054e 0x434085852a800f 0x2240a3894b0fe6 0x22941ae800707d6) (w 0x220c0ba80fb0302 0x19942dd80be800f 0x220c45f80070032 0x4006800510b2)) (q (w 0x101a003c01711a6 0xf7c0ea82f3187e 0x3ec3728327011e 0x1c0cc804301ee) (w 0x21640ba8001004a 0xaca003c005002e 0x51c1f58a95035a 0x2c1c1ae80390fe6))) (q (q (w 0x220c0c088a511a6 0x4ac4e540238002 0x5c0118006804b 0x1b6c1994007801a) (w 0x22c200bc8b70352 0x18a440888ab0506 0x1c459800d002e 0x4081803e800f)) (q (w 0x4644d9819e801b 0x5e0d987350b66 0x5c011c5670f71 0x6400080cb0106) (w 0x1c0a580a1001a 0xeb41b98334802f 0x2841c580fb1546 0x400b81a90db6)))) (q (q (q (w 0x42b387a4802f 0x9c2d98312804f 0x6cc39a89f10ae6 0x12ea011c14b0046) (w 0x23443d8823b07c2 0x5c00c814b0046 0x2543724017800e 0x8e0ba83cb0726)) (q (w 0xb6011821f06c1 0xb40718d530af5 0x1994469826702f6 0x220c050800d0032) (w 0x5c46d88cd0002 0x646a984028073 0x236c01c88a5007e 0x5c0ba8883119a))) (q (q (w 0x14da00bc0010142 0x1d8425582c304ea 0x1b1415140398212 0x1dec2708064808f) (w 0x1a3403580390da2 0x400284ab001a 0xba201cc007002e 0x156c3d685750b9e)) (q (w 0x14ec11b82310476 0x39c1868083015e 0x64003814b004e 0x1dec0d98a6d0e6a) (w 0x1c051803900d6 0x2bc11d83428073 0x1a026c0050093 0x62413140538296)))))) (q (q (q (q (q (w 0x12ac01f80fb065a 0x3dc1aa40558066 0x1ea4138879880b7 0xa9c18f863e80bf) (w 0x347425d806f0ae2 0x1b4402f823b0c3e 0x17e013806b0ea2 0x38c26385670f51)) (q (w 0x640a4802700be 0x1c3c026805300aa 0xe40038017017a 0xdba013c0070146) (w 0x15c401680e3006e 0x30c133855b02f6 0x6439a866511a6 0x5d4466803f0366))) (q (q (w 0x1400b802710b2 0xbf200bc1810002 0x1b6c04182e10476 0x1ac3bd81a90cda) (w 0x1a013c0bd0e2e 0xe84469402d8292 0xb40a58027114a 0x6a43368017000e)) (q (w 0x2f438b806b0ef6 0xeb401882be802f 0x407d81730346 0x5c029840a804f) (w 0x4c0508383002f 0x1402488588027 0x5c1c1802d800e 0x5bc0a582508063)))) (q (q (q (w 0x3940478437066e 0x10c07b80fb0dca 0x66401881750046 0x1c0008013005a) (w 0x1e0038067002e 0x314c52982e518b5 0xe940574013815e 0x164c178401780ee)) (q (w 0x104c02b816904d2 0x8e25580070002 0x2bc16f822105d5 0x5c436384ae805b) (w 0xc60038589000a 0xe043e184a100f9 0x1c002884f10ba 0x1c0078300806f))) (q (q (w 0xe61ff859a801f 0x74404481ed001d 0x1c0f68037000e 0x1e841e2803c801f) (w 0x4002884f1092 0xf605a88b6806f 0x1b4438f832b0671 0xa2441140438002)) (q (w 0x1c52f8255076e 0x12601b800d0002 0x2ffc1c382db0ab5 0x314c1868a53062a) (w 0x22dc45785a31162 0x64024881110f2 0x1dec3688037001a 0x6cc536873500d6))))) (q (q (q (q (w 0x3c03580430002 0x1dec28c8012801f 0x4e03586d10e3e 0x2144427884910ba) (w 0x12600080050ffa 0x1f6c016c2b90059 0x1364638829110e 0x4343378ba50fa9)) (q (w 0x1b4400f80f70036 0x2f44b9804d00d6 0x6e000806b0da2 0x31462d842f0339) (w 0x183405786510bea 0x7342d6835b0732 0x22dc45785a31162 0x1da4455881110f2))) (q (q (w 0x29b439a806b0ef6 0x408487610366 0x14e28b87b2809b 0xb3a02ac5170f49) (w 0x14c0e682df175a 0x6a4336806b0da2 0x469e809880bf 0x7c07b805e80c3)) (q (w 0x1aac026801b00c2 0x3e00780490352 0x6e3e382d30f49 0x28200fc21b0891) (w 0x1c04484230332 0xf9c0b682ca8093 0x1b1c5a283ef01f6 0x3c0008049006e)))) (q (q (q (w 0x4c4244037800e 0x214442780370002 0x4e002885d0ffa 0x327a024c2c70c59) (w 0x7cc20f8bef02fe 0x3ec3258025149a 0x1245da40258002 0x9452f803d138e)) (q (w 0x3c009826d028e 0x1428b87a0801f 0x243c11487b28027 0xafc037817b083a) (w 0x9635580fb1296 0x1a3c1e2829d0f2d 0x48c01d80250032 0x6a438f801b0636))) (q (q (w 0x4e009800100d6 0x3c00985170f71 0x145c3d54013806e 0x3e01b800f0026) (w 0x40228759062d 0x1ef43e7806c8027 0x6e250846308ba 0x1ef43e5806d0f75)) (q (w 0x95443a83b70a6a 0x1ac3b480070036 0x22a2012c00f028e 0x94463882900fe) (w 0x51c192800f028e 0x3c0358043001e 0xafa012c14b001f 0x3ec1dd82cd08b6)))))))) (q (q (q (q (q (q (w 0x13f400e85c0806f 0x183416a86930c9e 0x1e5c00c80df045e 0x1f3c3e987bd0f8e) (w 0xaec15e867d001a 0x1dc0578017056e 0x6cc368877b0e6a 0x1734000800500d6)) (q (w 0x1c0508149004a 0xaf406d401d801e 0x740128077015e 0x81c1e080a8803b) (w 0x235c29d8267174e 0x198c00c830d0e7a 0x8bc15a800d11a2 0x5c4bc8735046a))) (q (q (w 0x17340d980af00ee 0x44438829118e 0x2843ed80250f72 0x1ee428b801d000e) (w 0x3a00bc025003a 0x19b4046400f8292 0x2f438b800f0352 0x7600b806b0ef6)) (q (w 0x1dec33687170391 0x1ac0d480bd0fee 0x3e00e8017001e 0x1643d485630f31) (w 0x4ba00bc1a90d56 0x2ffc13b819304ba 0x3fc3468857038a 0x3cc3ff896f0082)))) (q (q (q (w 0x4ec24f80190472 0x3240f484330f86 0x51c3d083c504aa 0x212442887fd04e6) (w 0x1c7c42a80150002 0x29b44bc800500d6 0x1b141e8401d8366 0x642148b6d0246)) (q (w 0x51c3d083c50276 0x1c7c00e80090f86 0x213c424801500d6 0x260188001000a) (w 0x1f4a00ec159057d 0x963e387970ada 0x2bc16f81ab0721 0x201443d809b18b2))) (q (q (w 0xf603586d10002 0x1eb43d8839b0f65 0x123c01e80e70d52 0x1bc00e8209004a) (w 0xc400083f5028a 0x1cd44bc86d100b6 0x1ac38f81b314da 0x14ec1af403d801e)) (q (w 0x1f5401280af061a 0x43e687c70fa6 0x2c41b540418032 0x13841fe8c7f00ba) (w 0x1c3c24789c702ba 0x1084071808f017a 0x15840bd8438808b 0x168c057830d043e))))) (q (q (q (q (w 0x1040228879115e 0x25e439a803d07fe 0x48c00680190366 0x52400480310002) (w 0x360a3800f000e 0xfdc23f863b12ad 0x84c053802f12b2 0x105c1cb80110e6e)) (q (w 0x2a8c130811f066a 0x115407d803f0842 0x16c01980310002 0x3c00381490012) (w 0x7c3264011828e 0x94247813b138e 0x82408f814500de 0x51c00083f5003a))) (q (q (w 0x1c7c00c800900b6 0x340d9897900d6 0x4400781490062 0x1f2c26387d28013) (w 0x1c3c075401f8f8e 0x131c44d402f817a 0xbc13f80ed091e 0x2421080e3003e)) (q (w 0x4400c80bd0e1e 0x5240188001001a 0xb43e14009801e 0x1ff403586d10e3e) (w 0x21240a4884f10a2 0x3600480050002 0x7d44c7874501c1 0x329402582f703f2)))) (q (q (q (w 0x16246148195028a 0x1a9c1dd82bf0242 0xec003814701f6 0x402a40118002) (w 0xb614085b6803f 0x1e41e2813b0049 0x1c7c0a3801f005a 0x40d9897900d6)) (q (w 0x1e404940258032 0x22bc2bd81470502 0xeec071802510f2 0x4400c80010076) (w 0x51c36382aa804b 0x1c0a48011004a 0x24000800d001e 0xa0420187a88023))) (q (q (w 0x1e404340258f62 0x6a400c801f004a 0xb340a28123004e 0x4413680f7028e) (w 0x524004800d0076 0xc1c1b440098002 0x156c2d680650042 0x1a3442b855d0bea)) (q (w 0xe7c0e283170226 0x1904322860b0ae2 0x1dec39a8a6d0ec2 0x42410f82a70da2) (w 0x2bc03b806b0366 0x543f0803110aa 0x143fe88511092 0x33c1fd400d8002)))))) (q (q (q (q (w 0x407d803f1546 0xa9c1d8401180b6 0x43f2801f80ee 0x297409482be8043) (w 0x3c004800d00b6 0x7b402785e6804b 0x185c08d83b703a2 0x6429180070002)) (q (w 0x3429180110042 0x1582010c00f0012 0xa9c1f4817b0b46 0x2bc03b8735043e) (w 0x22bc00c830d0366 0x34000801110f2 0x46010800f0012 0x137c1b8838d03fd))) (q (q (w 0xbe40be83350496 0x11c10f82a7042a 0x51400e80af00ee 0xcc000802507e6) (w 0x1c16b801100b6 0x76004800f001a 0x179c26f844500ad 0xa6c125804f00ba)) (q (w 0x87c1f482f906d6 0xffc00582c1015e 0x741fa813f0286 0xcc003800105ae) (w 0x440078009001a 0x2e007803119d2 0x3c004801f0fc1 0x52c427400d800a)))) (q (q (w 0x2bc11487a1001a 0x682006c00b000a 0x1cc32083ed04fa 0x5cc01b4011800e) (w 0x76000800b001a 0x7e45785a31349 0x8643c832f0fc9 0x1f4c1e782eb115d)) (w 0xa7c07182530af6 0x12c2a70546 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,207),(1,16710901851),(2,55),(3,240),(4,1286259),(5,942126),(6,1491059),(7,2031731),(8,75264118746163259382849583),(9,119857237049391),(10,119309226369078),(11,8043483056849373487146),(12,1753174),(13,74961665939322519505608793),(14,126458535796851),(15,886434589627619429766742532134),(16,1008919576698355790),(17,75264118786714899630940275),(18,276899025776878149929946926242928582196104080289759266),(19,8486484176834942361647),(20,136904231829610),(21,8265123243000813322287),(23,69521278336062065973321750),(26,9150621008333282263137),(28,74962293182675219429548078),(33,1855619400952660112),(40,119859049537671),(41,9664544815),(47,100615381450799),(53,413),(56,9187564043222958112824),(59,56),(72,513465336725889066),(80,2031798),(82,8486484122404553154610),(85,9187564036076602826866),(87,48),(94,428),(96,777460802746683379178566664232),(115,1612415116274950179),(132,420),(158,8486204898674880069660),(167,616566985868115293249096302707),(170,1540314091594899526),(192,1794162),(199,1360184403841900582),(200,100616656707630),(210,824257699667869742),(212,432),(217,424),(309,101167351881842),(310,127005875036275),(316,1085494516071153710),(354,1121523865061081256),(378,75264524642109967228846195),(407,6510280733),(408,9187523502031762809013),(412,175938505277536),(447,3113061),(491,9187564044321865908271),(500,828762948562632750),(511,132502762119214),(518,481935193209544730),(585,828762946549137454),(593,1414250140231155759),(650,66526963794011),(822,3547451),(853,3547439),(866,185),(867,1859699),(887,1121528813870399686),(903,3514711),(922,3481959),(944,3449203),(1094,1121528813870317752),(1187,1121528813870399654),(1189,118209782169742),(1193,123159933321309),(1251,6510313560),(1326,120407731691654),(1368,11585672290854423691311),(1426,1121520016703504534),(1485,1121530463808970968),(1652,1785971)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2399982 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xb63f7830d0279 0x5ec016832f003d 0x120c01080e7004a 0x89411082a70022) (w 0x7400c80af00ee 0x6cc39a806b0e3e 0x3400081090ec2 0x7600780090016)) (q (w 0xa8c24180e3005d 0x128a00fc0010022 0xbc07182a104a6 0x6a433680110906) (w 0x9c00c86c50002 0x3c0058009003a 0x8c5924009801a 0x76006800f01f6))) (q (q (w 0xc3402f848302a9 0xa9c3d887a50022 0x6405780770452 0x24006814b003a) (w 0x2c00780bd0e1e 0x14402f40098002 0x294305863f07ae 0xbc07182a104a6)) (q (w 0xa9c008801f0906 0x24013801900ee 0x3c000800b000e 0x6f40384009801a) (w 0x2e6c153860b058a 0x16240028015111a 0x63c0a7400d800e 0xcc407d86ab1296)))) (q (q (q (w 0xbd40d4817b14ba 0x436389470dde 0x3c13685890016 0x3467480070012) (w 0x1452004c00f0012 0x240c0884d09ce 0x1442e884f000a 0x3600481808017)) (q (w 0x3401a80510085 0x10a007c0a100d6 0x46035800d028e 0x1ac368800f0671) (w 0xe200ac149001f 0xfa413584930322 0x2bc03b821f054e 0x6600480a1000e))) (q (q (w 0x4c02981cd002d 0x5400c80138296 0x9e2007c00f001a 0x3e003800f0012) (w 0x6c4e3400b8016 0x6a4336802b1562 0x3400889530002 0x45c206400b8016)) (q (w 0x2a008c1490fc2 0x3c05040158292 0x2c0c080150026 0x213c001800b8012) (w 0xe002800d109a 0x213400080111091 0x1442b8003001a 0x9ac1ff84928003))))) (q (q (w 0xb7c10f82a7034a 0x2400680ab015e 0x1ac36880070002 0xdfc04840018016) (w 0xa40e6806b0ef6 0x24005800d000a 0x1eb406040038002 0x884114866d039a)) (q (w 0x2bc0d480530356 0x4002814b00ee 0x30012 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h29 h31 h32 h55 h59 h61 h62 h76 h79 h80 h95 h96 h97 h117 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2399982 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3989,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1129,Z2067,Z2946⟩,⟨⟨(R u79 Z328 79),(R Z4109 u117 117),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3451⟩,⟨Z569,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2357,Z3703⟩,⟨Z925,(R u34 Z1918 34),Z2666,Z3876⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4009,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1184 32),Z2106,Z3007⟩,⟨⟨Z357,Z4127,Z357,Z357⟩,(R (R Z1390 u95 95) u123 123),Z2242,Z3536⟩,⟨(R u79 Z646 79),Z1781,(R Z2404 u15 15),Z3759⟩,⟨Z966,(R Z1983 u55 55),Z2707,Z3901⟩⟩,⟨⟨⟨Z194,Z4030,Z194,Z194⟩,Z1212,(R u98 Z2148 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4146,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1424,Z2281,Z3579⟩,⟨(R u80 (R u79 Z752 79) 80),(R u34 Z1813 34),(R (R Z2537 u97 97) u117 117),Z3803⟩,⟨(R u82 Z1010 82),Z2018,Z2776,(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z247,Z4081,Z247,Z247⟩,Z1264,Z2181,Z3327⟩,⟨(R (R Z509 u66 66) u76 76),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),Z2329,Z3633⟩,⟨(R u18 Z891 18),Z1868,(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨(R u18 Z1082 18),Z2044,Z2904,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1151 u31 31) u55 55),Z2080,(R Z2962 u123 123)⟩,⟨⟨(R u79 Z334 79),Z4114,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1344,Z2227,Z3488⟩,⟨(R Z590 u16 16),Z1753,Z2370,Z3716⟩,⟨Z936,(R u98 Z1936 98),Z2678,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4013,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1190 32),(R Z2116 u97 97),Z3071⟩,⟨⟨(R Z377 u16 16),Z4131,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u32 Z1395 32),Z2254,Z3542⟩,⟨(R u79 Z657 79),Z1792,(R (R Z2459 u16 16) u64 64),Z3765⟩,⟨(R u18 Z974 18),Z1991,(R (R Z2722 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4038,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1229 u96 96),(R u98 Z2157 98),(R (R u125 (R (R Z3175 u93 93) u117 117) 125) u126 126)⟩,⟨⟨(R u65 Z446 65),Z4150,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1445 u76 76) u96 96),(R Z2301 u61 61),Z3594⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z1827 98),(R u34 (R u18 Z2557 18) 34),Z3809⟩,⟨Z1027,Z2025,(R Z2802 u117 117),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4088,(R Z295 u66 66),(R Z295 u66 66)⟩,(R Z1286 u93 93),(R Z2193 u59 59),Z3335⟩,⟨Z520,(R u34 (R u1 Z1668 1) 34),Z2333,Z3642⟩,⟨(R u82 Z902 82),Z1882,(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨(R u18 Z1095 18),Z2051,(R (R Z2910 u119 119) u128 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1156,Z2089,Z2969⟩,⟨⟨(R u79 Z341 79),Z4118,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1366 u31 31) u59 59),Z2231,Z3496⟩,⟨Z625,Z1765,(R Z2380 u126 126),Z3724⟩,⟨Z948,(R u98 Z1943 98),Z2682,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1197 32),(R u34 Z2125 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u80 Z388 80),(R Z4136 u117 117),(R u80 Z388 80),(R u80 Z388 80)⟩,(R u32 Z1401 32),Z2266,Z3560⟩,⟨Z678,(R Z1796 u97 97),(R u80 Z2474 80),Z3786⟩,⟨(R u18 Z986 18),(R (R Z2008 u111 111) u119 119),(R u62 Z2755 62),Z3912⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1234 u96 96),(R u98 Z2163 98),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4156,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z2309,Z3614⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R u98 (R u82 Z2583 82) 98),Z3826⟩,⟨(R u29 Z1043 29),Z2030,Z2875,(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z303,Z4097,Z303,Z303⟩,(R u18 Z1297 18),Z2198,Z3384⟩,⟨(R u79 Z550 79),(R u34 Z1719 34),(R u62 Z2341 62),Z3666⟩,⟨(R u82 Z909 82),(R (R Z1901 u97 97) u117 117),Z2647,Z3862⟩,⟨(R u82 Z1108 82),Z2055,Z2921,(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4005,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1179 u95 95) u119 119),Z2096,Z2989⟩,⟨⟨Z345,Z4122,Z345,Z345⟩,Z1375,Z2236,Z3506⟩,⟨(R u29 Z637 29),Z1777,(R u63 Z2390 63),Z3741⟩,⟨Z961,Z1960,Z2696,Z3896⟩⟩,⟨⟨⟨Z159,Z4026,Z159,Z159⟩,Z1201,(R u34 Z2134 34),Z3113⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,(R u32 Z1411 32),(R Z2274 u76 76),Z3574⟩,⟨(R (R Z697 u16 16) u30 30),(R u34 Z1801 34),Z2488,Z3794⟩,⟨(R u82 Z999 82),Z2013,(R u62 Z2762 62),Z3916⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4046,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u29 Z1247 29),Z2172,Z3318⟩,⟨⟨Z471,Z4162,Z471,Z471⟩,(R (R (R Z1550 u93 93) u96 96) u126 126),Z2320,Z3618⟩,⟨(R u82 (R u65 Z859 65) 82),Z1854,Z2598,Z3830⟩,⟨(R (R Z1074 u93 93) u117 117),Z2040,(R (R Z2883 u55 55) u64 64),(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z310,Z4105,Z310,Z310⟩,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),Z3434⟩,⟨(R u79 Z556 79),(R u98 Z1737 98),(R u62 Z2345 62),Z3686⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),Z2655,Z3868⟩,⟨(R u82 Z1115 82),Z2060,(R (R Z2935 u59 59) u61 61),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3991,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1130,Z2070,(R u125 Z2955 125)⟩,⟨⟨Z329,Z4110,Z329,Z329⟩,(R u82 Z1329 82),Z2223,Z3452⟩,⟨Z580,Z1746,Z2362,Z3704⟩,⟨Z926,(R u34 Z1922 34),Z2670,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1185,(R Z2112 u97 97),(R Z3013 u126 126)⟩,⟨⟨Z359,(R Z4128 u117 117),Z359,Z359⟩,(R (R Z1392 u95 95) u123 123),Z2243,Z3538⟩,⟨(R u79 Z648 79),Z1789,Z2435,Z3762⟩,⟨Z967,(R Z1984 u55 55),Z2710,Z3904⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4031,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1215,(R u98 Z2151 98),(R Z3121 u123 123)⟩,⟨⟨(R u1 Z424 1),Z4147,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1429,(R Z2297 u61 61),Z3589⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 Z1815 34),(R (R Z2539 u97 97) u117 117),Z3805⟩,⟨(R u82 Z1011 82),Z2019,Z2795,(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z249,Z4083,Z249,Z249⟩,Z1265,Z2183,Z3328⟩,⟨Z512,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2330,Z3637⟩,⟨(R u18 Z894 18),Z1874,Z2623,Z3848⟩,⟨(R u18 Z1083 18),Z2045,(R (R Z2906 u119 119) u128 128),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1153 u31 31) u55 55),Z2083,Z2965⟩,⟨⟨(R u79 Z335 79),Z4115,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1349,Z2228,Z3489⟩,⟨(R Z591 u16 16),Z1754,(R Z2376 u126 126),Z3718⟩,⟨Z937,(R u98 Z1937 98),Z2679,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4014,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1191 32),Z2117,Z3085⟩,⟨⟨(R Z378 u16 16),Z4133,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1397,Z2255,Z3543⟩,⟨(R u79 Z659 79),(R Z1793 u97 97),(R (R Z2460 u16 16) u64 64),Z3773⟩,⟨(R u18 Z981 18),Z1997,(R (R Z2724 u55 55) u61 61),Z3909⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4039,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1230 u96 96),(R u98 Z2158 98),(R u62 Z3194 62)⟩,⟨⟨(R u65 Z447 65),(R Z4153 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1446 u76 76) u96 96),(R Z2302 u61 61),Z3595⟩,⟨(R u80 (R u79 Z812 79) 80),(R u98 Z1828 98),(R u34 (R u18 Z2560 18) 34),Z3813⟩,⟨(R u29 Z1032 29),Z2027,(R (R Z2804 u117 117) u126 126),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4091,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1287 u93 93),(R Z2194 u59 59),Z3337⟩,⟨Z521,(R u34 (R u1 Z1669 1) 34),Z2336,Z3644⟩,⟨(R u82 Z903 82),Z1887,(R (R Z2642 u119 119) u123 123),Z3859⟩,⟨(R Z1100 u30 30),Z2052,(R Z2911 u128 128),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4000,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1161,Z2091,(R u62 Z2972 62)⟩,⟨⟨Z342,(R Z4119 u117 117),Z342,Z342⟩,(R (R Z1367 u31 31) u59 59),Z2232,Z3498⟩,⟨(R u29 Z626 29),Z1766,(R Z2381 u126 126),Z3733⟩,⟨Z950,(R u98 Z1948 98),Z2690,Z3885⟩⟩,⟨⟨⟨Z139,Z4023,Z139,Z139⟩,Z1198,(R u34 Z2128 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z395,Z4137,Z395,Z395⟩,Z1404,Z2270,Z3561⟩,⟨Z689,(R Z1798 u97 97),(R u80 Z2476 80),Z3787⟩,⟨Z995,(R (R Z2009 u111 111) u119 119),Z2756,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4043,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,Z2166,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z455,(R Z4158 u117 117),Z455,Z455⟩,(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R u125 Z2310 125),Z3615⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R u98 (R u82 Z2586 82) 98),Z3827⟩,⟨Z1046,Z2031,Z2878,(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z304,Z4099,Z304,Z304⟩,(R u18 Z1302 18),Z2200,Z3390⟩,⟨(R u79 Z551 79),(R u34 (R Z1729 u2 2) 34),Z2342,Z3670⟩,⟨(R u82 Z910 82),(R (R Z1903 u97 97) u117 117),Z2652,Z3863⟩,⟨(R u82 Z1109 82),Z2056,Z2922,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4006,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1180 u95 95) u119 119),Z2097,Z2994⟩,⟨⟨(R u79 Z346 79),Z4124,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1381,Z2239,Z3510⟩,⟨(R u29 Z638 29),Z1778,(R u63 Z2394 63),Z3756⟩,⟨Z962,(R Z1979 u55 55),Z2697,Z3898⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4027,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u32 Z1202 32),(R u34 Z2137 34),Z3117⟩,⟨⟨(R u1 Z417 1),(R Z4143 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1412 32),(R Z2275 u76 76),Z3575⟩,⟨(R u80 Z712 80),(R u34 Z1802 34),Z2499,Z3799⟩,⟨(R u82 Z1000 82),Z2014,(R u62 Z2767 62),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4047,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u29 Z1248 29),Z2175,Z3319⟩,⟨⟨Z472,Z4163,Z472,Z472⟩,(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),(R u125 Z2321 125),Z3619⟩,⟨(R u82 (R u65 Z862 65) 82),Z1855,(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨(R (R Z1075 u93 93) u117 117),Z2041,(R (R Z2884 u55 55) u64 64),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z319,Z4106,Z319,Z319⟩,(R u82 Z1322 82),(R Z2218 u111 111),Z3437⟩,⟨(R u79 Z557 79),(R u98 Z1739 98),(R u62 Z2348 62),Z3688⟩,⟨Z917,(R u34 Z1911 34),Z2656,Z3873⟩,⟨(R u82 Z1120 82),Z2063,(R (R Z2938 u59 59) u61 61),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3993,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1132,Z2076,(R u125 Z2956 125)⟩,⟨⟨Z330,Z4111,Z330,Z330⟩,Z1337,Z2224,Z3456⟩,⟨(R Z586 u16 16),Z1751,Z2364,Z3706⟩,⟨Z934,(R u34 Z1924 34),Z2671,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4011,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1187 32),(R Z2114 u97 97),(R Z3016 u126 126)⟩,⟨⟨Z366,Z4129,Z366,Z366⟩,(R (R Z1393 u95 95) u123 123),Z2250,Z3539⟩,⟨Z651,Z1790,Z2446,Z3763⟩,⟨Z970,Z1985,Z2719,Z3906⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4032,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1218,(R u98 Z2152 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4148,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1441 u76 76) u96 96),(R Z2299 u61 61),Z3591⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1824,Z2541,Z3806⟩,⟨Z1023,Z2020,(R (R Z2800 u117 117) u126 126),(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z261,Z4085,Z261,Z261⟩,Z1277,(R Z2191 u59 59),Z3331⟩,⟨Z515,(R u34 (R u1 Z1663 1) 34),Z2331,Z3639⟩,⟨(R u18 (R Z900 u2 2) 18),Z1877,Z2624,Z3849⟩,⟨(R u18 Z1088 18),Z2046,(R (R Z2907 u119 119) u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3997,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1154 u31 31) u55 55),Z2086,(R u62 Z2966 62)⟩,⟨⟨Z336,Z4116,Z336,Z336⟩,(R (R Z1363 u31 31) u59 59),Z2229,Z3491⟩,⟨Z618,Z1763,(R Z2378 u126 126),Z3719⟩,⟨Z938,(R u98 Z1938 98),Z2680,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4017,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1192,(R u34 Z2119 34),Z3087⟩,⟨⟨(R Z379 u16 16),Z4134,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u32 Z1399 32),Z2257,Z3546⟩,⟨(R Z669 u93 93),(R Z1794 u97 97),(R (R Z2461 u16 16) u64 64),Z3774⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),(R (R Z2726 u55 55) u61 61),Z3910⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4040,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1232 u96 96),(R u98 Z2160 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u29 Z1464 29),Z2307,Z3596⟩,⟨(R u80 Z818 80),(R u98 Z1829 98),(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨(R u29 Z1038 29),Z2028,Z2859,(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4093 u117 117),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1288,(R Z2195 u59 59),Z3339⟩,⟨Z522,(R u34 Z1714 34),(R u62 Z2337 62),Z3658⟩,⟨(R u82 Z906 82),Z1893,(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨(R u82 Z1103 82),Z2053,Z2912,Z3954⟩⟩⟩,⟨⟨⟨⟨Z88,Z4002,Z88,Z88⟩,Z1167,Z2093,(R u62 Z2977 62)⟩,⟨⟨(R u79 Z343 79),Z4120,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1369,Z2233,Z3500⟩,⟨Z627,Z1768,(R u63 Z2385 63),Z3735⟩,⟨Z952,Z1958,Z2691,Z3886⟩⟩,⟨⟨⟨Z146,Z4024,Z146,Z146⟩,(R u32 Z1199 32),(R u34 Z2131 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u80 Z399 80),Z4138,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u32 Z1406 32),(R Z2271 u76 76),Z3564⟩,⟨(R (R Z694 u16 16) u30 30),Z1799,(R u80 Z2479 80),Z3789⟩,⟨(R u82 Z997 82),(R (R Z2010 u111 111) u119 119),Z2757,Z3914⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1236 29),Z2170,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z459,(R Z4159 u117 117),Z459,Z459⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2311,Z3616⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,(R u98 (R u82 Z2587 82) 98),Z3828⟩,⟨Z1052,Z2032,(R (R Z2880 u55 55) u64 64),(R (R Z3935 u76 76) u117 117)⟩⟩,⟨⟨⟨Z306,Z4103,Z306,Z306⟩,(R u18 Z1303 18),Z2205,Z3395⟩,⟨Z554,(R u98 Z1735 98),(R u62 Z2343 62),Z3680⟩,⟨(R u82 Z912 82),Z1905,Z2653,Z3864⟩,⟨(R u82 Z1113 82),Z2057,(R (R Z2933 u59 59) u61 61),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4007 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1181 u95 95) u119 119),Z2102,Z2995⟩,⟨⟨Z349,Z4125,Z349,Z349⟩,(R Z1388 u95 95),Z2240,Z3521⟩,⟨(R Z640 u15 15),Z1779,(R u63 Z2396 63),Z3757⟩,⟨Z963,(R Z1981 u55 55),Z2699,Z3899⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4028,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1205,Z2140,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4144 u117 117),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1413 32),Z2276,Z3577⟩,⟨Z722,(R u34 Z1810 34),Z2511,Z3800⟩,⟨(R u82 Z1007 82),Z2016,(R u62 Z2768 62),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u29 Z1254 29),Z2177,Z3323⟩,⟨⟨Z492,Z4165,Z492,Z492⟩,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R u125 Z2322 125),Z3620⟩,⟨(R u82 (R u65 Z864 65) 82),Z1866,(R (R Z2616 u55 55) u59 59),Z3833⟩,⟨Z1076,Z2042,Z2897,Z3942⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4107,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u82 Z1323 82),(R (R Z2219 u111 111) u123 123),Z3446⟩,⟨Z558,(R u98 Z1740 98),(R u62 Z2349 62),Z3690⟩,⟨Z922,(R u34 Z1916 34),Z2664,Z3874⟩,⟨(R u82 Z1121 82),Z2064,(R u125 Z2943 125),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3994,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1135,Z2077,(R u125 Z2957 125)⟩,⟨⟨(R u79 Z331 79),Z4112,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1341,Z2226,Z3458⟩,⟨(R Z588 u16 16),Z1752,Z2368,Z3708⟩,⟨Z935,(R u98 Z1932 98),Z2673,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4012,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1188,(R Z2115 u97 97),(R Z3017 u126 126)⟩,⟨⟨(R Z374 u16 16),Z4130,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1394,Z2252,Z3540⟩,⟨Z653,Z1791,(R (R Z2458 u16 16) u64 64),Z3764⟩,⟨(R u18 Z971 18),Z1988,(R (R Z2721 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4036,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1224,(R u98 Z2154 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u65 Z443 65),Z4149,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1443 u76 76) u96 96),(R Z2300 u61 61),Z3593⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1826 98),(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨(R u29 Z1025 29),Z2021,(R (R Z2801 u117 117) u126 126),(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z262,Z4087,Z262,Z262⟩,(R Z1282 u93 93),Z2192,Z3333⟩,⟨Z516,(R u34 (R u1 Z1666 1) 34),(R u62 Z2332 62),Z3641⟩,⟨(R u82 Z901 82),Z1880,Z2630,Z3854⟩,⟨(R u18 Z1089 18),Z2047,(R (R Z2909 u119 119) u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1155 u31 31) u55 55),Z2088,Z2968⟩,⟨⟨(R u79 Z340 79),Z4117,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1364 u31 31) u59 59),Z2230,Z3495⟩,⟨(R u29 Z624 29),Z1764,(R Z2379 u126 126),Z3722⟩,⟨Z941,(R u98 Z1942 98),Z2681,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1196 32),(R u34 Z2122 34),Z3091⟩,⟨⟨(R u80 Z387 80),Z4135,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u32 Z1400 32),Z2261,Z3553⟩,⟨Z671,(R Z1795 u97 97),Z2472,Z3784⟩,⟨(R u18 Z985 18),(R Z2006 u111 111),Z2753,Z3911⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4041,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1233 u96 96),(R u98 Z2161 98),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R u125 Z2308 125),Z3613⟩,⟨(R (R u80 (R Z829 u76 76) 80) u96 96),(R u98 Z1836 98),(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨Z1039,Z2029,Z2872,(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z300,Z4095,Z300,Z300⟩,(R u18 Z1290 18),(R Z2196 u59 59),Z3341⟩,⟨(R Z533 u15 15),(R u34 Z1715 34),(R u62 Z2339 62),Z3661⟩,⟨(R u82 Z907 82),(R (R Z1899 u97 97) u117 117),(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨(R u82 Z1107 82),Z2054,Z2920,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4004,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1177 u95 95) u119 119),Z2094,(R u62 Z2978 62)⟩,⟨⟨(R u79 Z344 79),Z4121,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1370,Z2235,Z3505⟩,⟨(R u29 Z628 29),Z1769,(R u63 Z2388 63),Z3739⟩,⟨Z960,Z1959,Z2693,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,(R u32 Z1200 32),(R u34 Z2132 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z402,Z4139,Z402,Z402⟩,(R u32 Z1407 32),(R Z2273 u76 76),Z3572⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 Z1800 34),(R (R Z2482 u111 111) u128 128),Z3792⟩,⟨(R u82 Z998 82),Z2011,(R u62 Z2761 62),Z3915⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4045 u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1242 29),Z2171,Z3317⟩,⟨⟨Z460,(R Z4160 u117 117),Z460,Z460⟩,(R (R (R Z1549 u93 93) u96 96) u126 126),(R u125 Z2319 125),Z3617⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,Z2594,Z3829⟩,⟨(R (R Z1071 u93 93) u117 117),Z2039,(R (R Z2881 u55 55) u64 64),(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z307,Z4104,Z307,Z307⟩,(R Z1311 u30 30),Z2211,Z3422⟩,⟨(R u79 Z555 79),(R u98 Z1736 98),Z2344,Z3684⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),Z2654,Z3866⟩,⟨(R u82 Z1114 82),Z2059,(R (R Z2934 u59 59) u61 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4008 u117 117),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2103,Z3001⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,(R (R Z1389 u95 95) u123 123),Z2241,Z3528⟩,⟨(R u79 Z645 79),Z1780,(R u63 Z2399 63),Z3758⟩,⟨Z964,(R Z1982 u55 55),Z2706,Z3900⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R Z4029 u117 117),(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1211,(R u98 Z2145 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4145,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1414,Z2277,Z3578⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 Z1811 34),Z2512,Z3801⟩,⟨(R u82 Z1009 82),Z2017,Z2769,(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z244,Z4079,Z244,Z244⟩,Z1259,Z2179,Z3325⟩,⟨(R (R Z506 u66 66) u76 76),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R Z2324 u111 111),Z3632⟩,⟨(R u82 (R u65 Z866 65) 82),Z1867,(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨(R u18 Z1077 18),Z2043,Z2898,Z3943⟩⟩,⟨⟨⟨(R Z326 u15 15),Z4108,(R Z326 u15 15),(R Z326 u15 15)⟩,(R u82 Z1325 82),(R (R Z2221 u111 111) u123 123),Z3447⟩,⟨(R Z562 u76 76),(R u98 Z1742 98),Z2356,Z3697⟩,⟨Z924,(R u34 Z1917 34),Z2665,Z3875⟩,⟨Z1126,Z2065,(R u125 Z2944 125),Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
