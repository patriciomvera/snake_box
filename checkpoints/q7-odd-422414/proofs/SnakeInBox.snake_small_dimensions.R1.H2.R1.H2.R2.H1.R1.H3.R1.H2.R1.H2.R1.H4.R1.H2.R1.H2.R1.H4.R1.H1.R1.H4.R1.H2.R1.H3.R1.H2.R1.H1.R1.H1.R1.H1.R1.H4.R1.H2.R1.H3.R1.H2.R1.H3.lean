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
private def s2395950 : Store4 := (node (node (node (node (node (lf 155659) (lf 12685058227) (lf 13060754226330580041762) (lf 10469531676)) (node (lf 1187857) (lf 118211393167559) (lf 132507057660081) (lf 13825253454)) (node (lf 1269903) (lf 62128917192783) (lf 3326245) (lf 1269903)) (node (lf 11745452171) (lf 66526426882133) (lf 3342697) (lf 11745452171))) (node (node (lf 11208351879) (lf 1515577) (lf 1612345298024710182) (lf 14362001443)) (node (lf 14161240211) (lf 15638012103) (lf 7852679221) (lf 1876058)) (node (lf 10773348927599370633250) (lf 132505178595473) (lf 3391803) (lf 10773348927599370633250)) (node (lf 1360113478899417126) (lf 136904298930391) (lf 3187075) (lf 1360113478899417126))) (node (node (lf 9597722763) (lf 136351858458792) (lf 108807751456828358694338600) (lf 117659421818926)) (node (lf 14429642899) (lf 6241755211) (lf 136904768684216) (lf 16643981413)) (node (lf 56628540203047) (lf 14228807826) (lf 3342661) (lf 56628540203047)) (node (lf 3288702993) (lf 6510321755) (lf 10939924496) (lf 3288702993))) (node (node (lf 25839664226311) (lf 630857) (lf 1941613) (lf 126456051843126)) (node (lf 10330573028832560971784) (lf 52232104501263) (lf 3326221) (lf 10330573028832560971784)) (node (lf 7046832169) (lf 52232641470487) (lf 3490139) (lf 7046832169)) (node (lf 1466419) (lf 6510338127) (lf 11677319192) (lf 1466419)))) (node (node (node (lf 1335431) (lf 1499191) (lf 827491) (lf 123155772080156)) (node (lf 9731956873) (lf 118211393151111) (lf 132506990543024) (lf 13825359950)) (node (lf 1843357) (lf 62127843418129) (lf 3408175) (lf 1843357)) (node (lf 3288702989) (lf 53332287348761) (lf 3457393) (lf 3288702989))) (node (node (lf 13356032135) (lf 8120639543) (lf 127558852821158) (lf 15033172003)) (node (lf 46731190542357) (lf 15638143177) (lf 136905641074869) (lf 16643981402)) (node (lf 1417385) (lf 8265082710607389065360) (lf 3522875) (lf 1417385)) (node (lf 97318524510351) (lf 1008925627905638600) (lf 3416479) (lf 97318524510351))) (node (node (lf 13624270987) (lf 172626681348122) (lf 136905372803273) (lf 15369355310)) (node (lf 14429905047) (lf 6241755149) (lf 25502318684) (lf 136354877866086)) (node (lf 127005875314855) (lf 6241820755) (lf 3342667) (lf 127005875314855)) (node (lf 7583703057) (lf 6241869853) (lf 113259361976336) (lf 7583703057))) (node (node (lf 96216999387275) (lf 1876169) (lf 13429734148748914294828) (lf 13825065027)) (node (lf 6107144219) (lf 12322848423038629232654) (lf 3277077) (lf 6107144219)) (node (lf 12416524455) (lf 12617996333166656798742) (lf 3408225) (lf 12416524455)) (node (lf 7717969971) (lf 1843297) (lf 14362001432) (lf 7717969971)))) (node (node (node (lf 89070240874630) (lf 1396146674501730326) (lf 1876195) (lf 10469916700)) (node (lf 5570207763) (lf 1035945575462789254) (lf 1666395641519816786) (lf 14362124374)) (node (lf 319523) (lf 101553901350691461298487368) (lf 3522863) (lf 319523)) (node (lf 15906218155) (lf 53332287332377) (lf 3424627) (lf 15906218155))) (node (node (lf 92368641532038) (lf 66524279119897) (lf 66528037642343) (lf 16107462768)) (node (lf 1237015) (lf 50033081278475) (lf 1693419988130267224) (lf 131956428636256)) (node (lf 1876141) (lf 50033618231379) (lf 3440961) (lf 1876141)) (node (lf 96768768655502) (lf 12765570287955625001034) (lf 3383707) (lf 96768768655502))) (node (node (lf 7453250302387237781643) (lf 2621496) (lf 9150666052578913616040) (lf 136351119769646)) (node (lf 31337759301641) (lf 15906480331) (lf 3187075) (lf 31337759301641)) (node (lf 6715398561535624495238) (lf 14564368595) (lf 3211601) (lf 6715398561535624495238)) (node (lf 132503030849705) (lf 6241820701) (lf 15369109520) (lf 132503030849705))) (node (node (lf 11745222795) (lf 125358554317000) (lf 1080994217999302828) (lf 1876035)) (node (lf 85772310036618) (lf 114363102478534) (lf 3391773) (lf 85772310036618)) (node (lf 15637815465) (lf 119311441649815) (lf 3162467) (lf 15637815465)) (node (lf 98968060313746) (lf 1585320401457315920) (lf 1875992) (lf 98968060313746)))) (node (node (node (lf 9597689991) (lf 101167352135846) (lf 1892455) (lf 12214255651)) (node (lf 10403111059) (lf 7047094345) (lf 2007157) (lf 14362230870)) (node (lf 1368227) (lf 123709085573321) (lf 3424567) (lf 1368227)) (node (lf 15906218125) (lf 66526426767385) (lf 3375481) (lf 15906218125))) (node (node (lf 1812062219) (lf 66524279021593) (lf 66528037642313) (lf 16644333688)) (node (lf 47830433718279) (lf 113813212455051) (lf 136904835801273) (lf 16107044965)) (node (lf 30239724216359) (lf 63228026183699) (lf 3547567) (lf 30239724216359)) (node (lf 3288719401) (lf 12765570287405265141786) (lf 3506559) (lf 3288719401))) (node (node (lf 918828891648401546) (lf 614467) (lf 15906463915) (lf 12214550582)) (node (lf 48932092846089) (lf 15906611405) (lf 3449251) (lf 48932092846089)) (node (lf 1384489) (lf 16443449557) (lf 3490135) (lf 1384489)) (node (lf 1080961229026328744) (lf 123160135106764) (lf 136349106503696) (lf 1080961229026328744))) (node (node (lf 13892706439) (lf 56630151012359) (lf 1657386792527921232) (lf 16643981379)) (node (lf 1279072873654419468) (lf 1712209) (lf 3195173) (lf 1279072873654419468)) (node (lf 3154468875) (lf 118761685827734) (lf 3424615) (lf 3154468875)) (node (lf 3825639445) (lf 15101305041) (lf 16643981336) (lf 3825639445))))) (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 13060808269526108487714) (lf 113260167282716)) (node (lf 10035389090457605750796) (lf 127007486189767) (lf 132506789224625) (lf 15369617486)) (node (lf 1237135) (lf 53331750412305) (lf 3309863) (lf 1237135)) (node (lf 783720904639398026) (lf 48934106603545) (lf 3244397) (lf 783720904639398026))) (node (node (lf 13355835527) (lf 3825655861) (lf 128108608413863) (lf 14362632278)) (node (lf 14161436819) (lf 13490512009) (lf 8121131093) (lf 15435874394)) (node (lf 1384611) (lf 132506252353741) (lf 3440955) (lf 1384611)) (node (lf 1360113478899417102) (lf 136903762043081) (lf 3219847) (lf 1360113478899417102))) (node (node (lf 13624254603) (lf 21072592938) (lf 136905372803303) (lf 11677679662)) (node (lf 118209782145171) (lf 6241787981) (lf 7852630109) (lf 16644874360)) (node (lf 56628003266567) (lf 14363025554) (lf 3342663) (lf 56628003266567)) (node (lf 7583703085) (lf 53332555816989) (lf 95667175669776) (lf 7583703085))) (node (node (lf 43431850270727) (lf 11953940565911115726914) (lf 7584194637) (lf 131953610063926)) (node (lf 1269787) (lf 12322848423588720623686) (lf 3457297) (lf 1269787)) (node (lf 7046897705) (lf 12617996333166656897094) (lf 3539291) (lf 7046897705)) (node (lf 3691421747) (lf 6376087639) (lf 12214255640) (lf 3691421747)))) (node (node (node (lf 1204363) (lf 30239992635415) (lf 860261) (lf 15369207836)) (node (lf 14027202705) (lf 127007486173319) (lf 132506722107568) (lf 136353267253326)) (node (lf 1843345) (lf 62128917192777) (lf 3440943) (lf 1843345)) (node (lf 7315267629) (lf 66526426882121) (lf 3482023) (lf 7315267629))) (node (node (lf 13745036271623) (lf 66524279136281) (lf 127558852591782) (lf 15033720928)) (node (lf 10182981059645284720658) (lf 8560262142083443769480) (lf 134705476960436) (lf 15033213024)) (node (lf 1482921) (lf 8855378520966094717072) (lf 3350935) (lf 1482921)) (node (lf 97318524477583) (lf 1117015867454554312) (lf 3441021) (lf 97318524477583))) (node (node (lf 11476885643) (lf 12685050012) (lf 136905372803241) (lf 126455514972206)) (node (lf 118209782145159) (lf 7315496973) (lf 25502253148) (lf 16107061360)) (node (lf 100617059360903) (lf 5973385237) (lf 3359055) (lf 100617059360903)) (node (lf 97318524526737) (lf 6510321749) (lf 117657408552976) (lf 97318524526737))) (node (node (lf 11745239183) (lf 1745101) (lf 16175177933) (lf 14362001475)) (node (lf 10404368996933625331722) (lf 114912858300615) (lf 3162391) (lf 10404368996933625331722)) (node (lf 11342766217) (lf 12617996332616565440534) (lf 3490145) (lf 11342766217)) (node (lf 7717937171) (lf 53332555800657) (lf 737304) (lf 7717937171)))) (node (node (node (lf 1543626759) (lf 1396146124410372118) (lf 1908965) (lf 136349911810076)) (node (lf 1812127763) (lf 5436416071) (lf 1666395641519816754) (lf 15369683030)) (node (lf 352291) (lf 123709085573325) (lf 3162419) (lf 352291)) (node (lf 12685025453) (lf 66526426865689) (lf 3539315) (lf 12685025453))) (node (node (lf 109962438189190) (lf 3825541145) (lf 62129454243913) (lf 933923)) (node (lf 30238247673875) (lf 12175202411205714526218) (lf 1693419988130267192) (lf 15033319520)) (node (lf 1876149) (lf 63228026200147) (lf 3473729) (lf 1876149)) (node (lf 96218677297294) (lf 12765570287955625000986) (lf 3408255) (lf 96218677297294))) (node (node (lf 42333143965709) (lf 2621488) (lf 1941731) (lf 12214362166)) (node (lf 48932092846103) (lf 13758980237) (lf 3293443) (lf 48932092846103)) (node (lf 8486285992611741450374) (lf 14832804051) (lf 3162451) (lf 8486285992611741450374)) (node (lf 132503030849681) (lf 6241755165) (lf 126453501706256) (lf 132503030849681))) (node (node (lf 13892706443) (lf 1630279) (lf 1974385) (lf 15435874371)) (node (lf 51129237020685) (lf 114363102478478) (lf 3490077) (lf 51129237020685)) (node (lf 15637881001) (lf 118211661586583) (lf 3309923) (lf 15637881001)) (node (lf 1482805) (lf 1585320401323098192) (lf 15435874328) (lf 1482805)))) (node (node (node (lf 11208302727) (lf 101167352135830) (lf 1612345848116297798) (lf 12215148598)) (node (lf 12013723795) (lf 7047028745) (lf 8121131123) (lf 136353804124246)) (node (lf 1400995) (lf 132505178595529) (lf 3473719) (lf 1400995)) (node (lf 8707709976289488486540) (lf 123709622509781) (lf 3424633) (lf 8707709976289488486540))) (node (node (lf 5033287691) (lf 136901614297269) (lf 66528037642281) (lf 100067235512366)) (node (lf 47832447000599) (lf 13893197963) (lf 136905574121688) (lf 16108003440)) (node (lf 25841275035655) (lf 102157552558725185994768402) (lf 3178821) (lf 25841275035655)) (node (lf 3288719377) (lf 1810525) (lf 3539327) (lf 3288719377))) (node (node (lf 918828892453707914) (lf 680003) (lf 1859787) (lf 123157516910646)) (node (lf 10330428896601853558792) (lf 14832738445) (lf 3482023) (lf 10330428896601853558792)) (node (lf 3288670247) (lf 16443482325) (lf 3539287) (lf 3288670247)) (node (lf 1080961229026328720) (lf 121510263619740) (lf 10469212184) (lf 1080961229026328720))) (node (node (lf 113811198697607) (lf 56630687883271) (lf 1657386792527921200) (lf 117661569302606)) (node (lf 14832345243) (lf 53331750412365) (lf 3227941) (lf 14832345243)) (node (lf 10994466657705893576714) (lf 118211594469526) (lf 3457383) (lf 10994466657705893576714)) (node (lf 7852204085) (lf 15101272273) (lf 10940022812) (lf 7852204085))))) (node (node (node (node (lf 1138823) (lf 12685090997) (lf 126459139874978) (lf 117658213859356)) (node (lf 10035389090457605750792) (lf 127008023060679) (lf 132506990739664) (lf 126457662455886)) (node (lf 10335993998) (lf 62127843434513) (lf 3244331) (lf 10335993998)) (node (lf 1417261) (lf 53332287348809) (lf 3285391) (lf 1417261))) (node (node (lf 11208417415) (lf 3825655849) (lf 127008828350631) (lf 737315)) (node (lf 15944596496403) (lf 14564335817) (lf 8121131061) (lf 16107044954)) (node (lf 1417379) (lf 132506252353737) (lf 3473723) (lf 1417379)) (node (lf 1360113478899384334) (lf 136904298930389) (lf 3375485) (lf 1360113478899384334))) (node (node (lf 10403045515) (lf 21072592922) (lf 136904835915977) (lf 123156980039726)) (node (lf 12282159239) (lf 5436448781) (lf 208914994790492) (lf 131956831289446)) (node (lf 88858040197222780681601030) (lf 1744981) (lf 3162443) (lf 88858040197222780681601030)) (node (lf 3288670225) (lf 6241869909) (lf 100065222246416) (lf 3288670225))) (node (node (lf 43433863553039) (lf 1679561) (lf 7584194605) (lf 12214747190)) (node (lf 1946378251) (lf 12322848423588720623630) (lf 3490065) (lf 1946378251)) (node (lf 7046766601) (lf 103366625961301253300994070) (lf 3318163) (lf 7046766601)) (node (lf 7717953587) (lf 6376087631) (lf 548888) (lf 7717953587)))) (node (node (node (lf 1335435) (lf 1396146674501828646) (lf 893029) (lf 126454307012636)) (node (lf 7674638247921714299016) (lf 963883583378350214) (lf 64329148555315) (lf 14362034262)) (node (lf 15100780689) (lf 53331750363153) (lf 3457327) (lf 15100780689)) (node (lf 7315234829) (lf 48934106505241) (lf 3359091) (lf 7315234829))) (node (node (lf 22541666230281) (lf 3825639449) (lf 127008761233574) (lf 1876003)) (node (lf 99516339626131) (lf 1663051) (lf 2039929) (lf 15369764960)) (node (lf 1876137) (lf 8855446076609772716176) (lf 3375425) (lf 1876137)) (node (lf 96768768688294) (lf 52233044189267) (lf 3539325) (lf 96768768688294))) (node (node (lf 13624369291) (lf 21475295280) (lf 8855486620552901755048) (lf 131953073193006)) (node (lf 963870385950048390) (lf 14027432139) (lf 3129438) (lf 136355548954736)) (node (lf 127005875364007) (lf 7852499029) (lf 3457359) (lf 127005875364007)) (node (lf 132503030849709) (lf 6510321741) (lf 9664413712) (lf 132503030849709))) (node (node (lf 13892722831) (lf 1876173) (lf 16175177901) (lf 737347)) (node (lf 10537361555) (lf 114912858267791) (lf 3424537) (lf 10537361555)) (node (lf 15637749927) (lf 119311441748167) (lf 3514795) (lf 15637749927)) (node (lf 92487031301390908245950482) (lf 1585320401457348696) (lf 15033171992) (lf 92487031301390908245950482)))) (node (node (node (lf 2617434119) (lf 101717107859607) (lf 1941733) (lf 11677319203)) (node (lf 3422740499) (lf 5973286983) (lf 1666395641519685682) (lf 126458199326806)) (node (lf 417827) (lf 132505178595533) (lf 3359031) (lf 417827)) (node (lf 15906250925) (lf 53332287234073) (lf 3342709) (lf 15906250925))) (node (node (lf 1138699) (lf 8120639529) (lf 62129454243881) (lf 1335410)) (node (lf 47830433718291) (lf 12175256454401242972170) (lf 1693419988130136120) (lf 136354475212896)) (node (lf 1026919682631073954) (lf 63228026216531) (lf 3506497) (lf 1026919682631073954)) (node (lf 1450033) (lf 12765570287955624935450) (lf 3441023) (lf 1450033))) (node (node (lf 9887797121270329483274) (lf 21475295280) (lf 1941707) (lf 113261912113206)) (node (lf 48929945329673) (lf 14832771277) (lf 3326211) (lf 48929945329673)) (node (lf 8486322021408760414342) (lf 16443416787) (lf 3359063) (lf 8486322021408760414342)) (node (lf 132503030800529) (lf 123709890928797) (lf 131951059927056) (lf 132503030800529))) (node (node (lf 113811198697611) (lf 47834058006599) (lf 62129722499121) (lf 16107044931)) (node (lf 1279072873654468628) (lf 114363102445710) (lf 3522845) (lf 1279072873654468628)) (node (lf 1400875) (lf 118761685926086) (lf 3342691) (lf 1400875)) (node (lf 3825639475) (lf 123709890961617) (lf 16107044888) (lf 3825639475)))) (node (node (node (lf 13355786375) (lf 101167352037526) (lf 1612345848116297766) (lf 548899)) (node (lf 14161207443) (lf 14027399367) (lf 66528306159669) (lf 15033172058)) (node (lf 1466531) (lf 132506252353743) (lf 3522871) (lf 1466531)) (node (lf 1433647) (lf 136903762043093) (lf 3449251) (lf 1433647))) (node (node (lf 2885902347) (lf 136901614297257) (lf 62129453998121) (lf 11677491246)) (node (lf 10256632912558071889926) (lf 1679437) (lf 136905574121656) (lf 933989)) (node (lf 56628003282983) (lf 118211795902611) (lf 3195205) (lf 56628003282983)) (node (lf 7583703087) (lf 53332555817045) (lf 9663873040) (lf 7583703087))) (node (node (lf 1171471) (lf 811075) (lf 1663147) (lf 12214640694)) (node (lf 10330573028832560988180) (lf 15906480269) (lf 3547567) (lf 10330573028832560988180)) (node (lf 7046766631) (lf 1761367) (lf 3359067) (lf 7046766631)) (node (lf 1080961229026295952) (lf 6510338139) (lf 286744) (lf 1080961229026295952))) (node (node (lf 13892968591) (lf 98530627489893313900199942) (lf 1657386792527724592) (lf 13825163342)) (node (lf 8117414155484147122316) (lf 62127843434573) (lf 3260709) (lf 8117414155484147122316)) (node (lf 96218878664843) (lf 1777753) (lf 3539303) (lf 96218878664843)) (node (lf 7852171285) (lf 123709823844560) (lf 95667980976156) (lf 7852171285))))) (node (node (node (node (lf 1204359) (lf 16443187381) (lf 1876069) (lf 10469720092)) (node (lf 10035389090457605734408) (lf 127008023109831) (lf 132506990739632) (lf 131955220676686)) (node (lf 1286289) (lf 53331750395921) (lf 3359023) (lf 1286289)) (node (lf 3288703019) (lf 66526963769431) (lf 3375473) (lf 3288703019))) (node (node (lf 13355901063) (lf 3825655833) (lf 127558852821190) (lf 1335386)) (node (lf 29139004497941) (lf 15638077641) (lf 112434528969722038816768052) (lf 933978)) (node (lf 1482915) (lf 132506252353681) (lf 3506491) (lf 1482915)) (node (lf 97318524510375) (lf 136904298930377) (lf 3391869) (lf 97318524510375))) (node (node (lf 11476787339) (lf 21072527386) (lf 136904835915945) (lf 11677769774)) (node (lf 14429642887) (lf 7315628109) (lf 25502318700) (lf 15435972710)) (node (lf 100617059377319) (lf 5973385299) (lf 3244363) (lf 100617059377319)) (node (lf 7583703081) (lf 6241869901) (lf 9664225296) (lf 7583703081))) (node (node (lf 9731956875) (lf 1745097) (lf 62129722466349) (lf 136351656640566)) (node (lf 50029725442059) (lf 12322848423588720590862) (lf 3227925) (lf 50029725442059)) (node (lf 11879653543) (lf 12617996333166656897046) (lf 3375457) (lf 11879653543)) (node (lf 3691405331) (lf 6376054863) (lf 13825064984) (lf 3691405331)))) (node (node (node (lf 1335443) (lf 1396146674501828630) (lf 958565) (lf 131951865233436)) (node (lf 1204243) (lf 1035941177416278150) (lf 64329148424243) (lf 123159664394326)) (node (lf 15033663632) (lf 62128917192721) (lf 3506479) (lf 15033663632)) (node (lf 11879686315) (lf 66526426882073) (lf 3391859) (lf 11879686315))) (node (node (lf 40133852274697) (lf 8120639541) (lf 1908841) (lf 16107044899)) (node (lf 116560313360530) (lf 50033081294923) (lf 66528306077785) (lf 126458870415456)) (node (lf 1482925) (lf 1728595) (lf 3408193) (lf 1482925)) (node (lf 96768768688270) (lf 52233044189211) (lf 3359103) (lf 96768768688270))) (node (node (lf 13624500363) (lf 21475295280) (lf 9150634525732254580904) (lf 11677876270)) (node (lf 31337759301653) (lf 14832738507) (lf 3162371) (lf 16643981426)) (node (lf 127005875298439) (lf 7852433429) (lf 3490127) (lf 127005875298439)) (node (lf 97318524493969) (lf 6510321693) (lf 123154966773776) (lf 97318524493969))) (node (node (lf 113811198713999) (lf 1876181) (lf 132507057627309) (lf 15033172035)) (node (lf 10537361547) (lf 113813078204559) (lf 3162395) (lf 10537361547)) (node (lf 12416589993) (lf 119311441748119) (lf 3539297) (lf 12416589993)) (node (lf 100617462112403) (lf 1585320401457348688) (lf 827416) (lf 100617462112403)))) (node (node (node (lf 4764917767) (lf 828762948696850582) (lf 2007269) (lf 11678277678)) (node (lf 3422773267) (lf 5973352521) (lf 1666395090623021106) (lf 131955757547606)) (node (lf 811043) (lf 114912858316945) (lf 3408183) (lf 811043)) (node (lf 15906349229) (lf 66526963769369) (lf 3252619) (lf 15906349229))) (node (node (lf 2885787659) (lf 8120639513) (lf 57731273269289) (lf 16643981347)) (node (lf 30238247673863) (lf 13893214411) (lf 1693419987324829752) (lf 15436914790)) (node (lf 1368103) (lf 50033618214931) (lf 3522881) (lf 1368103)) (node (lf 3288719405) (lf 12765561280206010400794) (lf 3473791) (lf 3288719405))) (node (node (lf 918820095555379338) (lf 581699) (lf 1941675) (lf 117659958689846)) (node (lf 48932092846101) (lf 15906513101) (lf 3350935) (lf 48932092846101)) (node (lf 8486322024707295297670) (lf 14832836821) (lf 3424599) (lf 8486322024707295297670)) (node (lf 797232803100295312) (lf 123709890863261) (lf 9664610320) (lf 797232803100295312))) (node (node (lf 11745222791) (lf 56630687948871) (lf 62129454063665) (lf 933955)) (node (lf 1279072873654468620) (lf 113813011087502) (lf 3178789) (lf 1279072873654468620)) (node (lf 3154485291) (lf 118761685926038) (lf 3359079) (lf 3154485291)) (node (lf 7852171315) (lf 15101305049) (lf 933912) (lf 7852171315)))) (node (node (node (lf 10134610055) (lf 100617260679318) (lf 1612345848116068390) (lf 13825064995)) (node (lf 12013756563) (lf 14564270279) (lf 7852679253) (lf 827482)) (node (lf 1859747) (lf 123709085573265) (lf 3359035) (lf 1859747)) (node (lf 26941189349415) (lf 123709622509769) (lf 3539321) (lf 26941189349415))) (node (node (lf 5033385995) (lf 101717040857256) (lf 108807456308923179341512744) (lf 113261375242286)) (node (lf 12282159251) (lf 5436448843) (lf 136905573990584) (lf 1876082)) (node (lf 30239724199943) (lf 117661972979858) (lf 3293509) (lf 30239724199943)) (node (lf 62125695688721) (lf 53332555817037) (lf 85771570872336) (lf 62125695688721))) (node (node (lf 25839664226315) (lf 598083) (lf 129757540335786) (lf 15369420854)) (node (lf 10330573028832560988168) (lf 1695823) (lf 3383707) (lf 10330573028832560988168)) (node (lf 3825606697) (lf 52232775720983) (lf 3391835) (lf 3825606697)) (node (lf 1080961228892078224) (lf 6510338135) (lf 1335320) (lf 1080961228892078224))) (node (node (lf 7600842263877932630150) (lf 98531217785703672605851654) (lf 1657386792259289136) (lf 123159127523406)) (node (lf 1269911) (lf 53331750412361) (lf 3309861) (lf 1269911)) (node (lf 11745468587) (lf 53332287348821) (lf 3211625) (lf 11745468587)) (node (lf 12416622771) (lf 1859683) (lf 100066027552796) (lf 12416622771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b460e481bd0b85 0x106e12b825d0835 0x1072369c2370be9 0x9c236ac111022e) (w 0x1b4423f46d7854a 0x15de2d885768db3 0x14b236dc3970be5 0xe5c2fa46dd8b62)) (q (w 0xbca36fc6cd0d62 0x14da18bc06f062e 0x1b6c357453789ba 0x16742cd46db8d92) (w 0x952371c5310dc3 0x16c428346e58392 0x1ba621884b08dcf 0x1bae26f85af0999))) (q (q (w 0x166e26c859b0969 0x159c376c5b10b5d 0x1bc61f886ef899a 0x147a379c5770b31) (w 0x1bde2b386f58b62 0x16622bdc4db0af5 0x1be626686ed8dda 0x1b7428346fb8dd2)) (q (w 0x1bf61cb85e88a0f 0x114237fc2210435 0x7c17a445182da 0x1c0e16686d68e03) (w 0x15b4272470585ea 0x1c1e11b85f289cb 0x1332384c38f0bd9 0x4dc10f470b8b72)))) (q (q (q (w 0xf741ef868c8e1b 0x1a3c1f1869c8e1f 0x1c1417b470f8e1e 0x1b6621886d88e0b) (w 0x1c4634682870d45 0x7b427b85a10a25 0x32408241ed8242 0xc5415c82f08a27)) (q (w 0x684283824e8e27 0x121a38bc1bd0e2b 0xca38cc48b05ae 0xa941bc401b8036) (w 0xc54138471b853a 0x14b238ec29d051e 0x110c243471f8dea 0x139e2cb84e68e43))) (q (q (w 0x10a2381c3510e05 0x16a42b44723829a 0x188c00847258b4e 0x15ae2b6856a8e4f) (w 0x1cae1f787298a6a 0x153a2a6c58b0a99 0x136428c454f8ada 0x169c2d4852e89b3)) (q (w 0x1572396c2530a33 0x16a4290455d8b62 0x189e31380108e5f 0x42398c55d0b49) (w 0x161427e462b8c56 0x13a6055812109d2 0x140413184d70a81 0x161614382f089fb))))) (q (q (q (q (w 0x19f22dac5b50999 0x1a32399c64300fa 0x19f239ac3e507ce 0x143239bc62700e6) (w 0x1ce629981a509b6 0x1cee31580730cfd 0x1cf633f807d0c89 0x196239fc31304e1)) (q (w 0x1a823a0c65707c6 0x1a823a1c69307c6 0x14523a2c6ad07ba 0x1b8c25a45158b62) (w 0x1d2628a852c8e8f 0x16742ab474b8422 0x15562d885548aaf 0x16da30dc61b0021))) (q (q (w 0x694266850d0b16 0x144626e85108a1b 0x159a3a6c14d043d 0x16a42d3474f8aaa) (w 0x1d4e11486b48ea3 0x188e34986230269 0x14023aac53b04c5 0x150426bc12109ae)) (q (w 0x189a280c26303f2 0x94a3abc62b07ba 0x47410f47298e52 0x1c408247598232) (w 0x1d7603e81048eb7 0x84c122872f0a2d 0x1d8639c82528ebf 0x152e2b385b10a95)))) (q (q (q (w 0x9322afc5a90abd 0x88425f424d8e96 0x1d8e0a6842a8e97 0x13c3b2c14d0365) (w 0x1d417a82f30522 0x94c36e85ae8ecf 0x10c420f45af899a 0x185e30b80108dbb)) (q (w 0xdda3acc7590021 0x4640a94769867a 0x121c153844e82a7 0x15b42dc476b8912) (w 0x104c20b84bc8b73 0xa94154848a8edb 0x1dc626d85888edf 0x1dce30483c90d39))) (q (q (w 0x1dd620a82d708e1 0xcb6133826b0659 0x952145c28b05e9 0x1ce412a47778376) (w 0x16423bcc1bb0e73 0x16c42c645918b3a 0x75a2d8c52d0b1b 0x1464128477b82de)) (q (w 0x1de23bfc4c90efb 0x16342c347818282 0x163c2d485168f07 0x1bde37b83f28a2f) (w 0x1e16128871f0489 0x1e1e33f83e50d39 0x13dc3c4c5a1099d 0x163a3c5c1210006)))))) (q (q (q (q (q (w 0x145c109458f8b52 0x89c2f445178926 0x68c28382528f1b 0x85a3c7c1bb0a0f) (w 0x133c001421783c2 0xa7414844cf89a2 0x1e4601382f489a3 0xbca3c9c49b0929)) (q (w 0x94a268c2f709a2 0x16a428447958e3e 0x8dc2f447978a42 0x1e6e3c682508f33) (w 0x1e7611382290bf1 0x94438fc71f048d 0xf741f0867c8f3f 0xc6c13847878f0e))) (q (q (w 0x1e8e0f482488f43 0x132a26ec4dd0a51 0x126c264452988c2 0x1e9e05881048f4b) (w 0x101608f84110809 0x91a3d4c6f50b49 0x6cc28f87ab82ea 0x8a412a44df89be)) (q (w 0x1eb621884b68a3f 0x136e2c484db0a65 0x7a43c2458984aa 0x1ec60f484968f5f) (w 0x125a3d9c2270bd9 0x1d2410747838f06 0x6ba3dbc2510f6b 0x7a412247b982ce)))) (q (q (q (w 0x1e663cc82508f77 0x1cda3dec4dd0485 0xb7c03c873b07ba 0xf7435147bf8f0e) (w 0x16842a947c18d5e 0xcee131833b0a76 0xff22a2c5a10a89 0x1f430b4553863a)) (q (w 0x6d40d847c380f2 0x19340dd85d48f8b 0x1f261c784b68f8f 0x1f2e0ce81bd0f8d) (w 0x4123e3c6d10f8d 0x9c23e6c079004a 0xdec1bb82810736 0x1f4614f828e8f9f))) (q (q (w 0xde23e9c37b06ee 0xde23eac39f0502 0xd441a983fd05d6 0xbae3ea87cf04e2) (w 0x86a2bcc59d0af1 0xbda3ebc15302d2 0xd5c13847d9850e 0x1f7603e82f28fb7)) (q (w 0xde23efc12f03bd 0x5c422747038e06 0x9c2227c4850912 0xdea3f0c39b073e) (w 0xe9c13847e38512 0x1f9e0f0821e8fcb 0xde23f4c1290481 0xd4c13847eb8fc2))))) (q (q (q (q (w 0x130410384aa8fdb 0x4a40ed47ef8976 0x126c25941db83ba 0x10bc24c84ba83bb) (w 0x12fc0b9844c8fe3 0x6040d941738976 0x1cfe18c873e8fe7 0xbc23fac07d05ed)) (q (w 0xf8c39347f7863a 0x1f5c10f47f98c4e 0x177e2ef80108faf 0x1a0e34183e50d41) (w 0x98c00187890a75 0x294017802b0f13 0x1fee06e80df0152 0x1ff634583e50d51))) (q (q (w 0x9c2091c1230021 0x105c3f747ff864a 0xf9432a48018976 0xf942f548038cb2) (w 0xf8c33d48058bce 0x482403c7350cfa 0xf9c32044fd89fa 0x3a430248098c7e)) (q (w 0xf8c351480b8d1a 0xf8c321480d8d2a 0xf8c2f5480f8c82 0x89c2f048118bd2) (w 0xf8c35248138c76 0xf8432248158d2e 0x27406648178c7e 0x1ca639483ec9033)))) (q (q (q (w 0x1d26107874904a9 0x86a212c4250809 0x1bb425a481b83de 0xfb2376c49b099a) (w 0x157c2d9481d8dde 0xf0426683b1103f 0x8e406f482187ba 0xac43c4402d805a)) (q (w 0x1d1c12842af855e 0x7415180328e8f 0xce221848a803b 0xa8e1b4874f07e1) (w 0xcc619b83310f11 0xcde0da842f0915 0x1d3e11b8255096e 0x1ffa3f2c3a50fc9))) (q (q (w 0xa1c1bd47ff8646 0x1ee63dc81b29047 0x2096026804505e5 0xacc26a852b0a91) (w 0xc0423c48278006 0x13342dc85589053 0x20ae2d984cc8b73 0x2072416c3cf1039)) (q (w 0xe5c2f0482f8782 0x169c2d485b29063 0x150413145a7899a 0x146628c84ca8a83) (w 0x15622d9c3890bc1 0x13742dd45598ada 0x132a124c4cd0492 0x20ce12287a98f52))))))) (q (q (q (q (q (q (w 0x147241ac53704a1 0x9c1bb451d8a72 0x8c178483786ea 0x16dc266483985e6) (w 0x20dc14783748b6f 0xbc441c82909077 0x20f611e84c09073 0xff241fc3a102e5)) (q (w 0x4242fe48418742 0x86c01281529087 0xb5c1fe48458432 0x168429d484785b2) (w 0x87229dc2630ae2 0x27410d457182de 0x10a4014828c9093 0x1144216484b884e))) (q (q (w 0x16a44154451884e 0x213612385218a42 0x20e2427c4430975 0x12642644851856e) (w 0xc1408685c290a7 0xeae1d5837690ab 0x94229fc53f04c5 0xe8441d4857846e)) (q (w 0x15862b6856090b3 0x205c404839b1075 0x148629082449013 0xeca377c6ef07dd) (w 0xdd240bc4cd103e 0x110c242481f850e 0x217611b874690b7 0x1b6242fc27305cd)))) (q (q (q (w 0x6a36cc2f9063e 0x4740f8401b82d6 0x54608c815082d7 0x12aa0abc11902ad) (w 0x46c0c141f1882e 0x55608c81548307 0x11c2226c4130899 0x1cc3e14471882a)) (q (w 0x5ee089817a8957 0xad221fc40b087d 0x96415942b584b2 0x110620584408567) (w 0x512253c40f094d 0x103423441458222 0x9fe12b827e88d3 0x100213ec25704f9))) (q (q (w 0x45c2014401822e 0x1f0e03887f28807 0x209a08ac11503d9 0xf7c15141ed84b2) (w 0xabe12c82ae8547 0xcc23f9c3dd105d 0x134c001433184b6 0xe26a800289a7)) (q (w 0x48226ac4f70241 0x13ec09044f789f2 0x48627f812089f3 0x1332131c53d04c5) (w 0x16a427844cd8b76 0x13b62ce84ec89e3 0x13ca271c58b09c5 0x14e427a44f38ada))))) (q (q (q (q (w 0x13ae2d084ea89eb 0x13da277c5a109dd 0x168c13144f78b46 0x13e62cb84f884c7) (w 0x14fa269c56509a5 0x14ac27044fb8aca 0xe295800289c3 0x4208cc1190021)) (q (w 0x47c0084127824e 0x46e08d8010823f 0x4208ec11d0021 0x18d40084125824a) (w 0x14ae318801089ff 0x4229cc5fb0021 0x1704008453d8c72 0x2600481348023))) (q (q (w 0x4d2006c00d0269 0x974200400f801e 0x100612e8402826b 0x100209ac4090269) (w 0x143b344018812 0x14fe07482448807 0x159600680090239 0x1e122b6c7c704a5)) (q (w 0x3a42fe458b81d2 0x165e1dd83d70766 0x133429b88570bc1 0x1e5429f459d8ca2) (w 0x168e16c84888b43 0x17f42d4c3c90991 0x2743eb45bb8212 0x1bac29645c1800e)))) (q (q (q (w 0x18c640f863e8bf7 0xbe418f86d108f9 0x132c39883b48c6b 0x94a31cc3c901d2) (w 0x17ec12a4767836a 0x146628c82528f2b 0x1dea413c09d067d 0xc2ba4861832a)) (q (w 0x95437184b690c7 0x12140da842f10cb 0x1c07848678912 0x21ae1e4884290d3) (w 0x1462436c1e10dfd 0x12142458461036a 0x9e417345198886 0xce4157406380c6))) (q (q (w 0xce639883b284f3 0x18c2398c5a70991 0x18c6321880f07ca 0x1222437c5fb04a1) (w 0x1d440da84cb08c2 0x1322438c82b0b5e 0x1cc219cc0e90672 0x193c328849b0776)) (q (w 0x18ec11584b290e7 0x192c06484310bc2 0x203c31888090f9e 0x13242d586e110e6) (w 0xd4c1ab83bb0c9a 0x9c432786510936 0x115417948758c92 0xc74060844f0956)))))) (q (q (q (q (q (w 0x203c31888090f9e 0xd4c1ab887510e6 0xbd2439c64904e2 0x21d602480050522) (w 0x132429f848f0765 0x1694397855f10ef 0x21e607486eb1056 0x132243dc5fd0c9e)) (q (w 0xeec43d487d891e 0x1924138864307aa 0x21fe15d82f290f7 0xc7406084ab0c2e) (w 0x20241bb883702e6 0x21cc43d880f0c62 0x9c41ab835306b6 0x1cb426448098c92))) (q (q (w 0x462396c49b0792 0xc2c048738042 0x15fc21f487b887e 0x8dc2c4443f89ee) (w 0x42c2f086d90da2 0x18fc2a9864d07fa 0x18c432584f787ca 0xf2419c45898c86)) (q (w 0x119423184fc8673 0xbdc22d84508c63 0xcf432584ab050e 0x18fc2c484f70aa6) (w 0x190c40783e50736 0x1944404864904e2 0x7a43da44f78b3a 0x2184242458984a2)))) (q (q (q (w 0x1ed6221884a8db3 0x21e2430c32f06ed 0x12642dd48818792 0x16941288221097e) (w 0x9c41d286eb0a5a 0x121a2ddc4f70c92 0x126425f446d88da 0x21da441c4c90442)) (q (w 0x11fa43bc3c901d2 0x221612a84db89b6 0x190a2ddc5bb0c85 0x11fa443c63f07ca) (w 0x1d443b884c90fe2 0xf24129852f0a66 0x136c12947f18bfa 0x42436887f089b7))) (q (q (w 0xff418f82f90c86 0x221c1d285530c9a 0x9c440484f70b76 0x28c2e044f78c92) (w 0xdea2e0c3410b77 0xffc24b46d18046 0xdd404e83408fe3 0x160c234480986f2)) (q (w 0xb0c16082e288d3 0xec00980028587 0xad22c1c2e705c6 0xee17382e30076) (w 0xfb215ac27306f1 0x14b412a48878e4a 0x222e04f821a9113 0x11e2446c27706c5))))) (q (q (q (q (w 0x13da17ec2fd08c6 0x118e1fe83250646 0x223e133829d1011 0x224613382851011) (w 0x132411084990979 0x15a429b875104a2 0x146417c83ef0ade 0x13e4282817a8a33)) (q (w 0x224e06383788ad3 0x1d5228cc4430a31 0x17f201dc03b0a8a 0xc0c2e183cf020e) (w 0xc0432682f910e2 0x70411684d68a8b 0x94c128854102be 0x41c2e185e1072a))) (q (q (w 0xf3c1e583cd0bfa 0x14dc2a283ef07e2 0x191c38584cd0ad6 0x151632286150c7a) (w 0x87c10e81ff02d5 0x21c6062814f0b87 0xa1614283a306f1 0x88444ac37d097d)) (q (w 0x185a44bc251103a 0x185e41b83770182 0x4141bc805d10bd 0x2266224827090bf) (w 0x226e1d1839d04e1 0x2276213829f1095 0x213c44fc35b0fdd 0xb5436b48a18886)))) (q (q (q (w 0x11243f746d786ae 0x11ac24248a384ce 0x5142698502914b 0x99c15387ee828b) (w 0x16d42c884908a07 0x75e0c781d6914f 0x1c2c2b0859708c5 0x151432488a309ee)) (q (w 0x190c32783350b3a 0x99c13584f688c7 0xdac04a85828b2f 0x15cc2ba84fb04ea) (w 0x82c15881448b07 0xb8c04a815b002a 0x4d413b836b083e 0x130c24884950b06))) (q (q (w 0x17f442a847f08f2 0x18f432383c50792 0x51617e83350c2a 0x16440a288791085) (w 0x153c2ac85b50af2 0x10bc37585870e16 0x19342cb86490fde 0x190c2a2859d08c6)) (q (w 0x1c1a041458c9e 0x165c2218859051e 0xb3c420420b8542 0x4342b642b1859a) (w 0x1bac29688790bfa 0x21ac16f820b0c9e 0x165c40486490fde 0x15142ce81450c82)))))))) (q (q (q (q (q (q (q (w 0x4ac0f8410d8c86 0xccc13c4145889a 0x127c04b82ae8417 0x82e1058491092e) (w 0x191213cc3351119 0xdf4375856707da 0x4d424f853a85fb 0x86c0f08497092a)) (q (w 0x2c405d82750c76 0x164413c836706c6 0x12e438585b50ab2 0xaf41be863d0c8e) (w 0xcd42f086490fca 0x16742a283a10c82 0xcce321864f021a 0xecc05c82750415))) (q (q (w 0x16441b383630762 0x1c2c2da85590ac2 0x1ffc452420b866a 0xffc435820a84eb) (w 0xb7c30a8647113a 0xe8432085e106fa 0x193c086859d0a8a 0x9e2105c3330c86)) (q (w 0x82c32542798b72 0x15141d0864104f2 0x193c321810d06fa 0x2bc07e410d8b3a) (w 0x82e21a8630815f 0x9fa199c287084d 0xc0f6854304c2 0xecc00b803f0126)))) (q (q (q (w 0xfe1b383630762 0x94213fc32f0c2d 0xddc051821f1026 0x107c09b84ab0182) (w 0xbcc2c282730c96 0x118e086863f05e2 0xab415d827f1041 0x14b4086863f08c6)) (q (w 0x10bc2da85790dd6 0x9fe25484be821b 0x118e144870106f1 0x43425d84990e61) (w 0x11e61aa8270821b 0xbf408682f90ddd 0x16cc40e410d8c8a 0x190c322810d0c82))) (q (q (w 0xfe19a803e821b 0xbf613382811011 0x207224fc7250991 0x71c26b44a99062) (w 0x12a432241c38386 0x452086c10d0ca2 0xb3c3ed41c783ea 0x12ae02e82f28953)) (q (w 0x110c2c282d10909 0xadc17844c3862a 0x151618a87a08a77 0x122a2b6c26510a1) (w 0xb3c3f6458382de 0x167637c84b68b2f 0x159c2aa855d007d 0xf04321403f87da))))) (q (q (q (q (w 0xbd2086c645021a 0xd441a045b380da 0xde404e881e8b73 0x2644114615850e) (w 0xaa422846178142 0xb44178463b884e 0x12dc23b825485a3 0x15ac370852d07e2)) (q (w 0x18fe38585b50dd6 0xd8a323c33506cd 0x126c3a34649866a 0x432326c2370c97) (w 0x2204321410d8212 0x436327810d0bfa 0x9c22fec0e90765 0xd640f846f986b6))) (q (q (w 0x1c960f884bc8e03 0x128e25284a30c61 0x1296012809d0231 0xd2c0fc809109d1) (w 0xecc0af818901ae 0x94412980f701ea 0x159c29b84f50aba 0xe5c2f140918ade)) (q (w 0xd2c28040d78cce 0x3d40af8189058a 0x3b430d418981ee 0x199c1c785e283f3) (w 0x13a611b86668697 0x13d61e0872b04a5 0xa241bc83510e09 0x10ec31845018fc6)))) (q (q (q (w 0x3bc0fc472b8872 0x1fb6117825083f3 0x7ee12881fb0991 0x9c238fc71f04a5) (w 0x9421eac3d707aa 0xadc18b4813845a 0x210e0e981ae9063 0x6ba428c481035d)) (q (w 0x1d417b4855839a 0x1ee40aa81b290b3 0x127e24d849e90d7 0x21e61d282750fc9) (w 0xbd222bc4570911 0xd44413488180fa 0x21962188864904f 0x1bcc20f488d837a))) (q (q (w 0x1bce11b8431096e 0x332452c16d02a9 0xb6422740cd8016 0x227e44f84ba9153) (w 0x5163f7814502e5 0x22ae1ba84a506f1 0x6ba107c1e9041d 0x20d42c948ad8906)) (q (w 0x8740f08221092e 0x1f43c34593843e 0x22c611387b6915f 0xde23a4c2270e91) (w 0xa243f188b38b72 0x22de04d811c916b 0x1c3a045c08b021d 0xc5c08748b9818e)))))) (q (q (q (q (q (w 0x22ee04581ae862f 0x1e1c07788250096 0x1ad245ec8af020a 0x20c4358889b0de6) (w 0xdf42f6810f03a6 0x1f041bd837704e6 0x46430b80ed0142 0x41438787870d5a)) (q (w 0x22bc0d78137117a 0x22fe38182f49063 0x1f8e14487e30fea 0x43c19086f30d61) (w 0x4dc1ce85ed0d6a 0x18c21cec37d04e6 0x10d421981fd0152 0x107c07a84c90996))) (q (q (w 0x1bd42bd84f30b4a 0x1dcc12385250a4e 0x18a4355866f0bda 0xe7438e86b10c12) (w 0x5d4076813701c6 0xddc30b87c11062 0x464050837b04e6 0x41445e86ad0fc6)) (q (w 0xe763878787115e 0xe7421ac45d05e5 0x1e1c38787e31062 0x1c7a1cec6ad115e) (w 0x6cc0da86ab82ea 0x414071839d0362 0x1f0c315439d915e 0xe7445c870f0182)))) (q (q (q (w 0x145429682509063 0x2c4457c2270422 0x32432d85ed1173 0x20c409b839d0e1e) (w 0x20c60a6821c873b 0x6ca45ec1e91161 0x1f8a460c11b0232 0x1aa23f1c07d018e)) (q (w 0x1a9400786f30476 0x43c2f581d30396 0x21ac0d781370436 0xdf422e81b30f72) (w 0x1f041bd837704e6 0x185c076809f0142 0x1f4082804d0c4e 0x1a841ef868d0fc6))) (q (q (w 0x230e3c3839d07ba 0x43c37983210d49 0x1fd438882730fba 0xddc1be80ed1186) (w 0x1e1c03e81050142 0xf742f583df0d1a 0xc5c44d86a9073a 0x2841bb821f026e)) (q (w 0x189c08280ed013e 0xf7c34687e31186 0x1f41ce83dd0d42 0xf3c37b43178f0e) (w 0xc5c32c86a70f46 0xbe407188bb02ea 0x3b430388c30fba 0x189c050837706fa))))) (q (q (q (q (w 0x1f408286a10fc6 0xf7c1ee868d0f0e 0x3bc0454317873a 0x41418b804b035e) (w 0x1e1c03e88c30fba 0xc5e0c0886a8117 0x304313807d0192 0x22c3c386a10fc6)) (q (w 0xe741ef83dd0d1a 0x1bde113824c8de7 0x1fd402781b3026e 0x1f40da86f3050e) (w 0x32432c85eb0162 0x1f8c04580c10c4e 0xf7435083df0d1a 0x17aa379c787073a))) (q (q (w 0x6c409b86591172 0x3243c386f300fa 0xf7c1ee868d0116 0x304313408b873a) (w 0x5b40a8439d818e 0x10020a8c427085a 0x4c04a81e910c6 0x844106842102f2)) (q (w 0x14542bb81a1034a 0x50412a852d0dce 0x1bce3cb8246812b 0x1c4612281e90d65) (w 0x2523cbc7b30cb5 0x173a04ac2270376 0x6f40dd86b10642 0xa2e03c828a8f47)))) (q (q (q (w 0x177a3d9c0bb115d 0x10b23f1c5e90182 0xa1c0a84863850e 0x11841e78832915f) (w 0x86a419c1e908be 0x54c095816902d6 0x20cc32c88b98b86 0x38c17b8287080a)) (q (w 0x3bc303804d0096 0x22c07f875707ba 0x1912419c3dd0d4e 0x1c4245dc08b037a) (w 0x117c32d84610f52 0x22c3b984051172 0x13402580ff01c6 0x1e2a388c75701de))) (q (q (w 0x1c423c5c143027a 0x1d5c02688330fb2 0x3d4067820c8e23 0x148c27984d90bda) (w 0x7a429f875f0a4e 0x1a7407183c90d66 0x196c04586450282 0x22c3eb87c10c12)) (q (w 0x58c27e40cf81fe 0xd3c162818d0532 0x83426484cb03fa 0x107c07a80f707e6) (w 0x13cc2b584d90b4a 0x149c29186f50af6 0x1a9c0f482450a4a 0x189434f80e3079e))))))) (q (q (q (q (q (q (w 0xf7432181410cda 0xf7430386590116 0xddc139837d019e 0x2843e087d706f6) (w 0x1c4430b80ed013e 0x1402067c0ff0116 0x33e07f80cf0e8a 0x22ec12641fd820a)) (q (w 0x33c289865b0282 0x89c058808b0c8a 0x33c289865b0bda 0x117a14cc0cf020a) (w 0x50437b42c5880a 0x22c32181bd0bd6 0x414058829907ba 0xf7432c43f3819e))) (q (q (w 0x144c1f9829909fb 0xf742e64299819e 0xf742f543f38b9e 0xf7432145018bda) (w 0x7a410645238c8a 0x104c19986b68a4b 0xaec3ab46178822 0x1f043ec80c70182)) (q (w 0x13f432d46438532 0x148e045852289fb 0xbd432187031045 0x185c3e082870fb2) (w 0x22fc41142998532 0x1c12321c2870fb2 0x1a921b6c35106da 0x1a9a322c6b107ba)))) (q (q (q (w 0x1aa2381c6b307ba 0x1e82382c75307ba 0xbca388c2f50e26 0x1c7413887138572) (w 0x1c4638882870502 0x15f428e82270421 0xa1c3e08141083e 0x33c28984fd04e6)) (q (w 0x7f428080b10a46 0xaec17b4753885e 0x3043ab87530ebf 0x1c123a9c1fd018e) (w 0x1c16110822b0982 0x1e8635483dd0d69 0xbcc190809507e5 0x97408b85230576))) (q (q (w 0x146c2bd8421012b 0x1f0413981410422 0x148c1aa881f06ea 0x3043ab87110162) (w 0x1c143a282990c8a 0x7f406385010ea6 0x45e067851309fa 0x10aa28dc49b0e05)) (q (w 0x4dc0a087c1050e 0xaec3ec47058a46 0x9cc04a85168e23 0x146c38182f703d2) (w 0x1c1438887c10576 0x1d4c08b84bb0f42 0x2c4067851309fa 0x31c06087570a02))))) (q (q (q (q (w 0x25614c864503fa 0x1d5c04a83710ebd 0x2560fe80c70182 0x33e15482a106f1) (w 0x45e29685150419 0x1f4204ac0950f0d 0x7f61bd83770046 0xa6645c80210b85)) (q (w 0x94a154c37d0569 0x1efc04a42b58376 0xcf41ab837686e3 0xc5416884888a2f) (w 0x148c0da81bf0c8a 0x19143b7827085a3 0x1d140da81bf05a2 0x1e1c03683f30a46))) (q (q (w 0x40c1bc837b06a2 0xbe404242d1812a 0x226c280853b01a2 0x834109851b0f42) (w 0x163c26c84e5092a 0x694284850b0a1e 0x13f40a081e905a2 0xde419780a30fae)) (q (w 0x40c02e808b06f6 0x148c3a2837100f2 0x2543c3806d07e6 0xad2042c7030f82) (w 0xfcc29186e70a5a 0x3463c3809500da 0x4841d7866d09a5 0x78420784a1048a)))) (q (q (q (w 0x11843eb84c70996 0x117c37a875109fa 0x14bc0a08143027a 0x5d40bc81770a5a) (w 0x1e3c15a81a50226 0x21417780d10376 0xfcc3e084050e06 0x22c1b8808f0a46)) (q (w 0x1e4036810300ba 0x11fa042c0950f0e 0x13f432281e90f06 0xb4438182f9062a) (w 0x9c4051853b043e 0xffc08f842f019e 0x185c1bc832f06a2 0xa1c411842d0856))) (q (q (w 0x1cc08180850832 0x21604a878700f2 0x3463c3828705a1 0x8240a883ff0f61) (w 0x1c0c19782870116 0x40c3c380791046 0x3440d285090b1e 0x1742918085026e)) (q (w 0x8843bc40d1812a 0x28c06884fd0436 0x46409b805d1046 0x40c03c8073010a) (w 0x1e1c03683f30a46 0x1c943d040d1812a 0x1914238843104d6 0x4dc20f845f0916)))))) (q (q (q (q (q (w 0x5b40b481ef0f82 0x54c094818302ce 0xbbc1768273080a 0x55c3eb80a306f6) (w 0x21408c808b01a2 0x1e1c081807900e6 0x122c322413d812a 0x15f428881a5037e)) (q (w 0x28c1bd82ed027a 0x54c3eb816d02ce 0x148c1f980d102ae 0x4dc036805d0116) (w 0x1e403980850232 0x21604a81030f0e 0x22e06280bf0e4d 0x41204ac0050199))) (q (q (w 0x31445b408b8116 0x382066c21d0432 0x110c21440d1814e 0x216042870e827b) (w 0x6ec0a1c0bb0ded 0x21408585cd1022 0x192c353415187c6 0x18c20abc3e3071e)) (q (w 0x37c40a834f005e 0x12f41be844301ba 0x1a7c24c81f7097e 0xc42106c66d0c4a) (w 0x20c31882630aa2 0x1fec079802f00be 0xf4c1e880dd01be 0x154c3188814805f)))) (q (q (q (w 0xfa4017837d071a 0x1a7c4038735010a 0xeec1f1866d0c4a 0xf8c10684c907a2) (w 0x110c23d8814805f 0x131c24c84bd085e 0x55c35481e3005e 0x1d4405d874907c6)) (q (w 0x1dc429884ed0a5e 0x89c12a853309c6 0x7a4353402f8376 0x1734017881080bf) (w 0x2034084810b0c0e 0x2140a881410272 0x6ec3b0402f87c6 0x41402e806d0b9a))) (q (q (w 0x201c05f821b013e 0x3ce08480f08107 0x4dc04186270f9a 0x2140178659019a) (w 0x1fe2017c3e3100e 0x20e3a18009001e 0x54606280bf0ff1 0x22c20abc49b0d4d)) (q (w 0x20441f180bb00be 0x90c09b87e680bf 0x20c0cd81750e2e 0x17c32c8151047a) (w 0x1bd425d82070496 0xc4c02b81db0a5a 0x67431a84610212 0xc7440a847f085e))))) (q (q (q (q (w 0x88412a85330ee2 0x17340dd82f9005e 0x201c04283e30216 0x227c2118152841b) (w 0x2141fe82f50052 0x1d0c09b81a500ba 0x15a168c19d100e 0x22840ed819b05b6)) (q (w 0x11840d2878b101a 0x132c250817500ba 0x90c01e81050992 0x1e14047809f0496) (w 0x87c0f086a70b86 0x8f4041818505a2 0x17c32c81510476 0x1d0c10683fd0776))) (q (q (w 0x67433686250d3e 0x14b437a86e70212 0x6ec12a852f0ea2 0x8841f1810b0b9a) (w 0x1fea02bc085005e 0x19642c9817906c2 0xadc179810300be 0x181c33686250d3e)) (q (w 0x14c427688110212 0x1f9415e83fb06fa 0x10a41ff81a30e86 0x14b437381a5026e) (w 0x17340dd822104aa 0x201c04283e30216 0x1a9c01780570972 0xfec403856d07c6)))) (q (q (q (w 0x1d0c04280570fca 0x17415b82f280bf 0x1f941fd880700be 0x15e3a1808500ae) (w 0x17e18e86d90915 0xe3c25a81570d51 0x1b8402b80838d52 0x20440dd82550a62)) (q (w 0xbc110810b0b9a 0x1352017c3e3010a 0x29423e84cf08ce 0x374184802b014e) (w 0x204202bc7fb01be 0x95429886e10106 0x42c2e681bb0442 0x482041c08507c6))) (q (q (w 0x11040c2829b01a2 0x8ec11e8581001a 0x2e432c800309a6 0x1a7c02b80bb016a) (w 0xd41f1866d0c4a 0x21a053c4ad0442 0xc2a080530612 0x2a405280b901a3)) (q (w 0x59421e80e101be 0x19b4312869f014e 0x29e110803507c6 0x694052806101a1) (w 0x2a60b2815d01b6 0x21c16380d501f1 0x98c029830908fa 0xd7c05484410afe))))))))) (q (q (q (q (q (q (q (q (w 0x12b40538383071a 0x1a7c3a184190106 0xbc01a866d0c4a 0x1b9c40881090c0e) (w 0x13b429784f10a5a 0x14cc27187710a62 0x17340dd822104aa 0x14e04283e30216)) (q (w 0xbcc17b83190521 0x20e00282bb010a 0x2054017807300a6 0x201c0ce810b00be) (w 0x1cc43f4053810a 0x11fc17c8807014f 0x17c40a80530153 0x1dc4403802f033a))) (q (q (w 0x6ec11082550a66 0x2141f1810b0b9a 0x17e039808280a7 0x34620c8807005e) (w 0x2a622180a91029 0x34440687c90d52 0x1b843b88053085e 0x88412a85310a66)) (q (w 0x17340dd8811005e 0x14e04283e30216 0x1aa4041842f0151 0x14cc37087710f92) (w 0xbc03982550a62 0x17340dd8811100e 0x10bc04283e30216 0x34615082908153)))) (q (q (q (w 0x136a02fc05f100d 0xd6c1fe40d585f2 0xae413887e5097e 0x111440a80d505e6) (w 0x8dc354805f0886 0x1cc3a1842f0152 0x6ec4088807005e 0x2141f1810b0b9a)) (q (w 0x1c4c3f2405f80a6 0x1d0c04284c107f6 0x14c403802f00e6 0xac43d405380be) (w 0x37c02b8261014a 0x1e9c01687fb01ba 0x189434f8419104a 0x1cc01a83e30cda))) (q (q (w 0xbc0398083071e 0x13b40848607100e 0x1b843e485330ee2 0x17340dd82550a62) (w 0x14c35482370216 0xae042881107c6 0x10ec21c84a30c69 0x12d4015831d102a)) (q (w 0x14cc37087710f92 0xe3c11b82550a62 0x20440dd80530d52 0x1a7c042810b0b9a) (w 0x6741f1866d0c4a 0xa7c148402b900e 0x4dc22e81b2805b 0x94429685150422))))) (q (q (q (q (w 0x1d0411380b105e6 0x1ccc403880f02a2 0xf8c40887350056 0x4dc26f852c805f) (w 0x204411387b304a2 0x1ccc017810501c6 0xac407873507c6 0x27c37f825080a7)) (q (w 0x424029865901e2 0x1ccc0178105010a 0x15e015873507c6 0x21402fc3db07f9) (w 0xa441328267053e 0x91c0ba81b3029a 0x1c02b852d0dea 0x38c029865901e2))) (q (q (w 0x214084802f020a 0x1ccc403880f05ea 0xbe39a83e30056 0x100c133829f00bd) (w 0x13415c8105012a 0x1ccc17982f5005e 0x201c015880f0e6a 0xbe04283e30212)) (q (w 0x14e11b838f10c9 0x11fc0f284330415 0x1d443b88245098e 0x14bc29980e30dea) (w 0x95408286a70a5a 0x12ec11082150932 0x203402986a90982 0x19640a3814d089a)))) (q (q (q (w 0x189434f81370286 0x203c39a87330cda 0xc6417c88110056 0x1d0c39f834507f6) (w 0xbc18e88150392 0xf8c08585cd100e 0xfec2604053810a 0x63c0ef817102de)) (q (w 0xbc18e810b0366 0x203c02981b1010a 0xf8c0158733100e 0x10e425140578e6a) (w 0x1dc43e484b508fa 0x95429885330dc2 0x15c3548237071e 0x6c40c781df02b2))) (q (q (w 0x20540e480530366 0x204401782f9063a 0x203c399810b0b9a 0x1a7c312866d0056) (w 0x201c39a808507c6 0xbe22484848057 0x11fa029c27705cd 0x5042864057860a)) (q (w 0x20e097818280bf 0x2561fe80fb07b5 0x21ca052c7bd0999 0x1160d781ad008a) (w 0x46a054c3530681 0x6b40d8817d00ee 0x5fc0d940d5839a 0xc0c187868681b7)))))) (q (q (q (q (q (w 0x37e0a6807e81bb 0xe5c2ed40e183fa 0xe5c2f540f98c26 0x3243ac40fb8d52) (w 0x54619e82708287 0x4120aec0230209 0x31c0ae407f80fe 0xf041e7860682bb)) (q (w 0x5f624d868882cb 0xf6a0c2c49b0bad 0x1dca0cdc26504ce 0x45c127416582ca) (w 0x7c01281b0822f 0x8c41cc8630804b 0x9ac19441db8472 0x82e18083ee83fb))) (q (q (w 0x8361f480851039 0xa3a10ac7ff07f9 0x8c61a08809000e 0x33211cc2270f29) (w 0xe1c384424b8232 0x17e41c486b484c3 0x1bf4347426384c2 0xa9c456844c8537)) (q (w 0x99c135832a8543 0x227c3f783fd054f 0x98c14d869a8573 0x179c1c4867a85a3) (w 0xbb6101821885b7 0xbbe2fb83890d65 0x5aa184c0470359 0xc4610e82190136)))) (q (q (q (w 0x6c2184c3090361 0xbd20b6c17102da 0x1952068c0d10542 0x16a0b8c6630602) (w 0xd7401540438086 0xcae1b788268057 0xa6a054c0a10151 0x3c2b2426184c2)) (q (w 0xbe18d802e8537 0x215218dc3e30c8d 0xa94447434582fe 0xd8613488a286bf) (w 0x21c2045c5130115 0xf9413c436f800e 0xdc61ee84f484f3 0x3821c1c40b0e55))) (q (q (w 0xf7401f40e18042 0xe361f18648807f 0x82a1d7c3a305f9 0x1ee4068420b87c2) (w 0x246074809081a3 0x9dc181806505cd 0x7c36843d187be 0xf860a585c287bf)) (q (w 0x22921f1c00510d1 0x180a1f9c0290846 0x107a201c5bf0606 0x2fc40d442384ee) (w 0x10b6217846c8853 0x86a219c45d035d 0x27c0b542018402 0x5ac00381528877))))) (q (q (q (q (w 0x1054243443d8622 0xa3c1bc44418826 0x86c101843a88cf 0x10a4007443b820a) (w 0x11ee03782f488db 0x144a23fc4430979 0x46214cc0c90532 0x230224ac0cd0296)) (q (w 0x19fa251c0bf018a 0x86226cc5cf060a 0x80c10d44df83de 0x10c436744e3897a) (w 0x3c46044ed8d8e 0x13f605f888a89eb 0x140600282bb09a1 0x125425184fd0eb9))) (q (q (w 0x2fc082450980fa 0x143624d86988a17 0x232287c17f0359 0xcd4248451b80de) (w 0x76e1c981da8a47 0x1546361849b0d7d 0x24006800f023d 0x3c08c45658822)) (q (w 0x15f61aa81f08233 0x199a2bfc49b0d95 0x195a2c0c6650936 0xd6c0a2434b8696) (w 0x18960e185408b27 0xddc1bd829f0fb5 0x18d6061821a8c63 0x11e023804f05e5)))) (q (q (q (w 0xfb22d3c5a70f49 0x1c04260449f893e 0x8f42b24645897a 0x153c17446478476) (w 0x1bcc0d146498e16 0x6fc07482c502ea 0x17403685f50b7a 0x16142f882f3089e)) (q (w 0xf5c2ed87dd0bc2 0xe7c3f084a905b2 0x17c42f588051022 0x20420dfc4ad07ea) (w 0x1cfc36b8353103e 0x177a1fac0850be2 0xb3c03987e10c2a 0x17c4143858505ea))) (q (q (w 0x20441fa828b010a 0xaec3f186308517 0xfd62f882cf0b2e 0x5d43a8852908bd) (w 0x6ec15a85070a5e 0x1f7417985e100ba 0x16f4231840507ea 0xe84084810b0336)) (q (w 0xac14580850776 0x6ec396428b9022 0x9c42fb83d70bb6 0x16f43f185df0a2e) (w 0x1784140806d00e6 0x17c43ee82f105e6 0x204423185eb0056 0x21414585f9037e))))))) (q (q (q (q (q (q (w 0xfd43f187d485e3 0xac23182f10576 0xa2c2fc81bf1022 0x40c1bc41bf810a) (w 0xa2e140839f05ea 0x6fe04283f9037d 0x130424c82210efd 0x6fc40242f18976)) (q (w 0x2fc06285de837f 0x3c004811a87af 0x199c0a086c88237 0xfe60de825287eb) (w 0x225216ec2dd08e1 0x104c25d44718932 0xc240664417882e 0x141e03588428953))) (q (q (w 0xf6a28bc12f0fd1 0x9c414f82150212 0x13ea14fc6930fee 0x14dc3cc45298796) (w 0xf2c2a0467b899a 0xf3429443cb879a 0xeb41a4833a8a53 0xd260c081ae8677)) (q (w 0x6c21d6c075035d 0x11a2368c07b0296 0x99c14f446989f2 0x202a14fc31d1072) (w 0x38c3ae46d78212 0x1bd410782450162 0x15a36cc1e90a2a 0x201c37540578392)))) (q (q (q (w 0x6d440387948de7 0x90c09b8175035a 0x145437a86d90a4a 0x1a640f482510a5a) (w 0x1e6a36cc6570f1a 0x229237bc4cd0a6e 0xf0c2fe46fd8042 0x1bfe08480848bfb)) (q (w 0x1bba380c1e90a41 0x6f42d747038786 0x133429b88968e0b 0x195c04286f68e13) (w 0x1c3e08585ca8def 0xb8413e47118376 0x100420e8421086e 0xc26a85730a86))) (q (q (w 0x84400984cf09a6 0x78c0f385150aee 0x14b40bc817703d2 0x93c38a81170e72) (w 0x19ac3c681410f2a 0x4e38886210d22 0x195c12181e90d31 0x45e127852d0dea)) (q (w 0x48409a84a10925 0x24c00184d30aea 0x1494107813f0272 0x5dc34c87bb03d2) (w 0x1bd42c6811702f2 0x19ac127852d0a2a 0x1e3432b86210d22 0x1bdc32b87110026))))) (q (q (q (q (w 0x1a32009c6d90c82 0xf0426441178782 0x4d424e84928273 0x181209fc5730242) (w 0x21433d41778212 0x8f431141798d36 0x11bc44c41e38476 0x71a0f3c4890916)) (q (w 0x25e1238243012e 0x22da0e3c8530e11 0x20c410c8309004a 0x45c0e34025829a) (w 0x1a3c04286eb0b4a 0x19ec34d411782f2 0x6d4110802482f3 0x1d920e3c25304a2))) (q (q (w 0x4c08b86d70d56 0x8463968176841f 0x1a6434d81170d1a 0x11a411784b2848f) (w 0x1dac2438159085e 0xb1c12381b50316 0x1b843d284c708c2 0x1a4429785310ea2)) (q (w 0x1a6434d86210d26 0x56634d879908e6 0x1ba425981db0bd1 0x14c43a886e1098e) (w 0x1884348866b0a5e 0x56434b87990862 0x56634a869b0a1a 0x1c9c04580ed0c09)))) (q (q (q (w 0xdbc03e87c30792 0x1a6434688070f4a 0x14bc3a88013029a 0x19040bc8159038e) (w 0x8420acc69b0026 0x1a6408b868d0e22 0xa7a0acc69b02b2 0xc742b6848908aa)) (q (w 0x158443b817682f3 0x133438585a509ba 0x1a6434681790de6 0x5de08b85af036a) (w 0x78c146800701a9 0x227c1b084c10aa6 0x53422188790ec6 0x56408b869302ee))) (q (q (w 0x72438740d58026 0x45c06a86970b5e 0x132424783b681ab 0x13441e4853f055a) (w 0x181437a855d0ea2 0x424296852f0296 0x8840f1825101b6 0x1a3434c85010a12)) (q (w 0x45c403807d0dae 0x566009815901aa 0x5640a687c5041d 0x4c06a880700fa) (w 0x45c38885ae81ab 0x1ce20acc0d50c82 0x8cc09d805500c2 0x139c27c84e10156)))))) (q (q (q (q (q (w 0x7b415985470a92 0xdc0c6848f076e 0x7940f5834f0596 0x3dc38f84c90996) (w 0x202c1e4853f01ea 0x13c43a881090c0a 0x14b429786f50aba 0x1a3439a871104a6)) (q (w 0x45c31086910d32 0xde0ac80d50c82 0x184202ac1470621 0xf0435440618936) (w 0x3560dd851e8157 0x3d612b825b06d5 0x3de11281c504a9 0x45e0cb81930e41))) (q (q (w 0x175203dc07b0365 0x37606e85c90602 0x19f209dc3030ba5 0xfb41f883c10606) (w 0x5de1e0873082b3 0xc8422581d50915 0x6360e581ae82f3 0x64e3ce84e90bc5)) (q (w 0x6c20cbc3030b99 0x46a0e3c1cf028e 0xf042e6411b801a 0x73e16a83288397) (w 0x756207840b0961 0x95409b82210439 0x110c26041a5834a 0x157c15f83b483b7)))) (q (q (q (w 0x78e1df882b0dde 0x1b220f2c1bb0b89 0xcd440b41eb87a2 0x1a6c30986cf0786) (w 0x24007852a83db 0x63c08d420f801a 0x340048626831f 0x1aec1074211801e)) (q (w 0x179c1cb868a841f 0x91e18086f0844b 0x16f2108c6a10421 0x89418185d9072e) (w 0x180a13ec3ed07de 0xf0413e428d879e 0xace1c485f2853f 0x7ae2ec81eb0d35))) (q (q (w 0xa7c0e580fb02b1 0xc0c2eb415984fa 0x1bb4365427d8d12 0x18ec4488450853f) (w 0xafe20c82870c2e 0xde214fc29f0d99 0x2408c42cb850e 0x80c0b54119801a)) (q (w 0xb8621e884482d7 0x1a5a184c3cf0805 0x18121a7c5f50712 0x3321dbc5db0712) (w 0x1bea0a7c24b029e 0x1cc32143d18936 0x6660cc82dc8803 0x17f2029c3e700a5))))) (q (q (q (q (w 0x9b413a42dd87ba 0xf9e11d84e284eb 0x802134c2690a05 0x10342344201840a) (w 0xcee12d833a840b 0x19220f3c13103cd 0xa94134440387ca 0x5de1ee817684d3)) (q (w 0xb920f5c1eb0d15 0xc0c02942a58606 0x7f613381fc85cb 0x19aa08ec0730239) (w 0xf7612b8677071a 0x8e1ef80231165 0x169a08dc1910235 0x64635a86b302ca))) (q (q (w 0xda418d82770d45 0x14e182805287bf 0x1a8a07ac0f50cd5 0x17d2182c60d01d2) (w 0x1bb42764437871e 0xf24030443d8b3a 0x131c0ab84cb098e 0x114603a850080c3)) (q (w 0x182214fc43d053d 0x1eac0d740f981f2 0xb140d482f2887b 0x15609580548353) (w 0x1e92234c37d10c1 0x1a41a4446f8792 0x17dc21881dc80d3 0xe5c36d86df0b32)))) (q (q (q (w 0x22320eec29f0dd6 0xf442fb429f846e 0x77411b85f50be6 0x6543ba41dd87d2) (w 0x1d40d782c505e6 0x5da1a4c1810576 0xe5c07d85f70936 0x221c09c417783ba)) (q (w 0x28c2e141398782 0x1ac08741dd843e 0xe1c1bb803687a3 0x2642ef448f86fa) (w 0x48c09382408133 0x137421e41278496 0x127608385d8887b 0xc2c1a381f50c49))) (q (q (w 0x94440e81e30a42 0x16bc074870305ba 0x1584375852d0786 0x72424e41e38e16) (w 0x1aa40f186130b5e 0x1b3436086790c6e 0x1c4289417782ee 0xb7605f875c83c7)) (q (w 0x158440e84690765 0x17aa185c0c90e16 0x17ec3bb43478e9e 0x99c1a8846688d3) (w 0xf4408244678682 0x1bc417c834687a3 0x1bac29685b50dc2 0x12760bb80fb068f)))))))) (q (q (q (q (q (q (q (w 0x128600580c91171 0x18cc13d82930661 0x1b1c18d836906ce 0x2c45c427b8636) (w 0xefc0ea827b0162 0x207437885590dc2 0xe1c01a870b0b6a 0x119c3e94331806e)) (q (w 0xcc6250833088cf 0x75413d80b10eb5 0x1bc42ac86e1077e 0xd438585b5103a) (w 0xcc40f18037070e 0xbcc428845e806b 0x1d60c082bb00ea 0x17da13dc3870fe5))) (q (q (w 0x126c09c43318e9e 0x14b43a785de8273 0x1bc417c86eb0b32 0x1d3c05e44d3870e) (w 0x5c149875509d6 0xbe4104831b071a 0x134c198808f03aa 0xef41df82f907ba)) (q (w 0x1bc429685990ab2 0x5dc375870b103a 0x5e01a8037070e 0x1dfa05ec13909fd) (w 0x17dc11083c10936 0x123c0518635072e 0x5c09380c30fe6 0xe1c1a34017806a)))) (q (q (q (w 0x127201ac177006e 0x215c2f54017802e 0xa4e08184a28273 0x119a198c0a31091) (w 0x2f431343478192 0xd64178034817b 0x1d41a3438d8942 0x2c01a838d00eb)) (q (w 0xda01ac40502ee 0x1d401a83870942 0x2c01a8387006e 0x59201ac177080a) (w 0x2f41f4881d01da 0x49a03ac017006a 0xe5c04c848f0142 0x5e00b803500ea))) (q (q (w 0x41405882d10635 0xfa434d81eb00e6 0x16dc2ab854d0532 0x14f435486cf0b6a) (w 0x207201ac0170ca2 0x144c30982d10786 0xfa401a8067020e 0xd600b853d0d52)) (q (w 0xd40f182d10fe5 0x5c35483e90a7a 0x19e15a8650806b 0xf0c074830b03d9) (w 0x19c2ec81070c26 0x5c35486eb0a5a 0xb9c14a82ae80cf 0x153c1de82a500c6))))) (q (q (q (q (w 0x18dc38586ef0de2 0x5c364808f0d82 0x1ac34585d90606 0x41402e806705ba) (w 0x5c3548035017e 0x18e15a85d8806b 0x149c128886d0489 0x42c04240678a6a)) (q (w 0x266015803680eb 0x1c00280f30109 0x49e00383e0817b 0x144a0f1c64b0c9d) (w 0x1a1205ec099017a 0x22d20f5c6a307ca 0x1c01141ed800e 0xf943434023817a))) (q (q (w 0xf942e640bd8d4a 0x5f41f28156852b 0x5f62d8879282af 0x8e04c80cb0045) (w 0x221214cc07d1181 0x1f3a152c431046e 0x1dfa0a8c7d502a2 0xe7c17e430b846e)) (q (w 0x17ac39685f6868f 0xa7c0f1438d8bb6 0x184a0f1c38d046e 0x1b1a14fc6a90b42) (w 0x15fc2cd43dd8c96 0xf7412a81e30a62 0xdf414f838d046e 0x4243e381e106ee)))) (q (q (q (w 0xb7403687d70b76 0x32401180850a26 0x10d40d741e38132 0x51c28b81df07f6) (w 0x1f5c10f807d0216 0x28404f84fd06ee 0x8c3ac808503c6 0x5120a3c0990192)) (q (w 0x105c1bb817306aa 0xd1c06481470742 0xb120a3c0850132 0x1ee402281df032a) (w 0x13402588b90216 0x51c00580730a26 0x8c04280990192 0x107c15487ac808b))) (q (q (w 0x1b8429685770862 0x33c0a241478a62 0x77e04283a10572 0x77c3fe814704a1) (w 0x87c0858221026e 0x119c19e80a30662 0x7ac05e80c90fa6 0x2140228683100e)) (q (w 0x126c18540458046 0x104c20a8484828f 0x1f84235844e83bf 0xc740ef83a103c7) (w 0x26404280c90faa 0x16ec08e41eb808a 0x165c3ee82f30fae 0x77c0f5855306ee)))))) (q (q (q (q (q (w 0xc7404c80c90faa 0x47604280450046 0x201a0f5c3fb0109 0x1a0c0f1429f823a) (w 0x1141fe839f1082 0x78e08e8085053e 0xaa633e858b0c05 0xde4084819b051d)) (q (w 0x22a43f042b9810a 0x78c15c83a1073e 0x11401180c90d06 0x78e14f811d010a) (w 0xa3c06483fb06f1 0x47414f81e3064a 0x1160118085008a 0x1854455811f10c5))) (q (q (w 0x14ec3f0411d850e 0xa1c17a8049023a 0x8c04286170b0a 0x12604c80450832) (w 0x12d208fc2950b91 0x1b9429886e102ae 0x42c4028237023e 0x1ff405e83fd06fa)) (q (w 0x12404c80851082 0x37e06f821e83c7 0x28c06f42958a26 0xd4c1a085130016) (w 0x42c1fb83770152 0x3240228023010a 0x2a60f180990092 0x37e30183e50c0d)))) (q (q (q (w 0x201411b846b10cd 0xdf442080490ffa 0x77c04c83fd0fc2 0x167a0f1c0850152) (w 0xae625b829f906a 0x22843fe81570615 0xeec04283f7037e 0x2a40ef81e30092)) (q (w 0x145c3bd4049808a 0x10bc10d84870e46 0x12cc0f083ff08c2 0x1b843c98491098e) (w 0x14c4353858d0ea2 0x9441e4852d0a5e 0x1ff40ab82370efe 0x20141978355109e))) (q (q (w 0x1f84084837701be 0x21419183270ffe 0x1a0c02280c90092 0x78e0f580488153) (w 0x2c05080a30529 0x2a408582a70682 0xddc0248023010a 0x8e02280c903c6)) (q (w 0xc4c30b82870fd5 0x106404280c90046 0x8e04c8049008a 0x93a022c77d098d) (w 0x12611481e902fa 0x2a611481410499 0x198c2f182a50cc1 0xadc3f0417d8046))))) (q (q (q (q (w 0x7ae23587e083c7 0x118c2c282bb0239 0x19441fa8760849f 0x161422742958046) (w 0x5ca152c2cf05b2 0x11c0c141738b26 0x4bc16782d908be 0x11e1ad81f104e2)) (q (w 0x1eb2097c57f0e8d 0x1b2a097c12f053e 0x1ebc36341838f5e 0xa7e0ab874683e3) (w 0x2140ef81eb10cd 0x4bc1ee41eb86fa 0x8ac1be829e825f 0x1ff40118803100a))) (q (q (w 0xdf40f5812e854f 0xa9c1fe8084825f 0xeec0ab877e83d7 0x200c3fe822903d6) (w 0x64c12841eb8046 0x1e0432842a78046 0x186a16cc5d90d92 0x2c406084ff117a)) (q (w 0x29c011846306ee 0xb7604283fd037e 0x1f74144845910d5 0xc96011807d1102) (w 0x354297875100c1 0x3560c2877e80c3 0x1d4403085810989 0xc9427b87770a5e)))) (q (q (q (w 0x93c152844f08c2 0x8c0c981eb01aa 0xff41dd81090216 0x11744354061810a) (w 0x356011807d0fba 0x68c19780490c9d 0x174081817506ee 0xb3c42382f308be)) (q (w 0x354202808507fa 0x17fa024c24f08c6 0x12432c866508de 0x1d4416e835307b6) (w 0x954296852f0dce 0x8c23180d50f8e 0x214085810907fa 0x8c0c98061049e))) (q (q (w 0x12ac14a404983d6 0x118c16e80d50b2e 0x118422786cd0392 0xa9c29787510996) (w 0x7ac12783fd0776 0x124042810b0bb2 0x9b413783da8093 0x2141fe81090092)) (q (w 0x78c2c2812e8093 0x8c042819303d6 0x18416c866680c3 0x1f742c280230326) (w 0x78c179806d00ba 0x1742030c1eb010a 0x167c29b80750dca 0xccc11586b70f5a))))))) (q (q (q (q (q (w 0x197c0ef85f1041e 0x4b409884130d86 0xdf403081330822 0x1260f580230092) (w 0x18604280c102a1 0x1a9a024c0490131 0x7aa03ac68907ca 0x4c02480850516)) (q (w 0x932024c02b0046 0x8c333865107ea 0x4c61448892825f 0x4cc096823f0ed9) (w 0x165c45082c4825b 0x5d402b8377017a 0x22f412182a90162 0x227c217807503d2))) (q (q (w 0x1dc437a8683100e 0x1d4426584610a66 0x94429683bb0a5e 0x66c0118803044e) (w 0x42c08f810907ee 0x2f60248085037e 0x201a08fc4431139 0x21402480bd1082)) (q (w 0x8fc041845e817b 0x11c1ed84bf108e 0xb7406a859706a6 0x22842258405014e) (w 0xebc44f81310212 0x124011812d017a 0x5ca023c08507ee 0x2f41d78047049e)))) (q (q (q (w 0x124042812d07ee 0x8c01580130046 0x11c4208098808f 0x7c2023c0850092) (w 0x424351860d01d2 0x3a43d74049810a 0x26614e83748107 0xf4c2c6833b0f25)) (q (w 0x14b40598399081a 0x22f414f80450616 0x8ac01580df04a2 0x200c03a81e902ae) (w 0x1ff404281090046 0x57414740bd900a 0x15d424b81350832 0xddc1bc8003065e))) (q (q (w 0x38c07281110cda 0x14fc05880b3016e 0x7a42c487af0a4a 0x1bd42c6807506be) (w 0x94406f852d0a2a 0x2f41d08109044e 0x21440288071006 0xa03ac0470046)) (q (w 0x2dc3c2854101ca 0xe4c1cc82c70166 0x1dfc02285890c16 0x101c042810910ba) (w 0x197c0f486710c5a 0x60c33140038046 0x954299877108fa 0x21ac16287c708c2))))) (q (q (q (q (w 0x40402582bb0fb2 0xc7417c80e301e2 0xac0098047063e 0x2ce04281090046) (w 0x47422d80730fb1 0x11c042831d057e 0xf240a340b78262 0x189c27f853d0a72)) (q (w 0x5f40548048817b 0x13dc3e380b1025e 0xbe40398349020a 0xc6418f831d0626) (w 0x2140c9804700ea 0x2f42ef40a98046 0x42403a80b30152 0x2a601180850326))) (q (q (w 0x15442f880030d7d 0x2dc05480610d86 0xc4c1fd81310326 0x4c042804700ea) (w 0x412001c0230056 0x89c04140a980f2 0x13fc30d85390bbe 0x122041c0230c4e)) (q (w 0x3a43cf40498282 0x68402486590bfe 0x95429686e70046 0x1440cc82c48093) (w 0x8c26d866280a3 0x17d2059c04705f2 0x10bc059822709b6 0x5d402482210982)))) (q (q (q (w 0xd543e780ff00a2 0xd2441f84f70f8e 0x20c03982bb0fb2 0x105c030873f0dfe) (w 0x4c00183a10262 0xc4c17c80230056 0x1d418c831f063a 0x1bac001c047010a)) (q (w 0xae001886e8047 0xc2d740478326 0x1c2a028c1b50093 0x8dc2f340618006) (w 0x20e16a85a280eb 0x20f2042c2d51151 0xc37740b38896 0xd4c1ab883a816f))) (q (q (w 0x1b140a08662817b 0x37e00185b481ab 0x1212072c003102d 0x2f411840f18896) (w 0xc1b140bd9076 0x40600183f081ff 0xed2088c00307d9 0xc1d9411d8006)) (w 0x4be00183b0825b 0xda2099c00307dd 0x1358006 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,95),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,14362787926),(11,74961887142613322434355294),(13,13423141001),(14,13356040329),(17,413),(18,1040432681274704047),(21,56),(22,1035947225669755014),(23,1121528814205788361),(25,1121528813870252208),(26,74961887142624318423048286),(27,1753174),(29,454633859463090455976202208202782331682882),(31,19109721485375914416294164928947306530),(33,918845935957803149),(34,7785513016),(35,2031798),(36,48),(40,177),(41,100949475365900790123339790),(42,101167352111273),(43,1657386792259280913),(47,3800452647788931833870),(48,428),(49,1441288229865062447),(51,235307770495002),(52,96768768483467),(58,113257818472505),(61,932341341542989959),(63,62266099870727869073277062),(65,132505983885488),(66,74962293182703810289180872),(69,824243403734728790),(72,874015894349371106865015177245),(74,8302007727251003113627),(75,777460802746683379178566664232),(76,972895731106586825),(82,6308642858),(83,13960339595),(84,113809789468807),(85,136347495702621),(87,544757697290793402271590924428),(89,1121528812863414441),(91,6510313552),(94,8486497688185728516296),(102,101167352037514),(103,128107534688406),(104,576949579437753854169768378502),(106,8855473083357954695207),(107,1116992769656299574),(109,96218878623886),(110,1080977169931051089),(111,420),(112,4361238061868040971532107659731082),(114,50583642456090),(120,1121528814205796521),(121,123705461194890),(122,1540348726613663766),(123,175925551767569),(124,1117015863359905820),(125,136345952141401),(127,1540279456911474758),(128,193520556769360),(134,11677712430),(136,193520556802136),(138,282280554095039643588122443794),(139,1121528813870096557),(140,1026919682631073959),(141,1067478468093370536),(142,1558296054712582170),(143,75264524642109967430238414),(144,14905419600110310195234),(145,92918531571846),(146,95117554827398),(147,100617059221639),(150,1558296054712647706),(151,1558296054712647754),(152,118761685901447),(153,193520556802128),(154,1540279456911376406),(156,21475827802),(157,8486150848334338334799),(158,1121528813870399654),(159,67133518578307852587661242631723483170),(161,968374534997622918),(162,75264487744119319828267208),(167,1040432681274458250),(168,68917073721254765286047891),(169,1035923583082487942),(170,1035927981128999046),(172,12987624833858474352734),(178,15033663581),(181,16443138194),(182,128104850071694),(184,8855364996965891448886),(187,1117024664419049566),(188,1121528812259319953),(189,1342097980676988938),(196,3166841946426044148032764345832170247262806042),(198,788225053955334286),(199,1026919682966642856),(200,1117015863359963230),(201,16644489273),(203,648571678695759951),(205,14832705692),(210,96725208226832052948164622),(212,71335109796399563205386415),(225,15089945614031377539106),(227,824254950418817166),(229,79171347521552),(231,8265136755452319170704),(234,206716307021912),(235,797232803033186448),(237,1121528813870317752),(238,116010759012502),(239,16175112400),(241,8412728726839155613899),(242,819734300642910255),(243,9187564032779745624237),(246,118211392749703),(252,819741454247182390),(253,208928684867637),(254,1008923428546789520),(256,103916131229846),(258,33853944681719847509622818),(261,1585329197751697487),(262,6510313560),(264,98967590600794),(266,8892357587952868196564),(267,828762947891413043),(274,1117005963795832910),(284,51680737886233),(291,508960090515767375),(292,51680402292762),(293,828762946549137542),(295,1040450275608494287),(304,123159664599129),(305,136354474958935),(308,16711819465),(314,1085495068646342861),(316,4243215057748501389391),(317,66526963785815),(318,927820695726727249),(319,1121515068766748853),(322,1121523315238314134),(326,927827291655610446),(329,100617059229834),(332,932341339932147846),(333,1026919683100868776),(336,70428415436174596618125454),(337,3579064714900986707990),(343,2028466290842674116885172300431366),(344,1121520016703463627),(345,1035883995898519639),(346,21475221521),(348,66527433523256),(353,12322848430735546228806),(354,129757808771242),(357,1040450275608486038),(360,136354475982937),(365,963883576465236046),(368,8486331036855224877224),(370,100949106403997718168084494),(373,68917073721254765286482070),(374,1103483076057931942),(375,123152953450583),(376,136904768684124),(382,118761685901513),(386,126454307012635),(388,7600761199081552584785),(392,101167352152230),(395,8486322025255373201542),(397,12618090910408166268950),(405,14564352151),(406,1080987070167130256),(408,116010826260627),(411,132505110650929),(412,522469239929061405),(418,132502896615566),(420,1080990368299081867),(421,1117010367546597430),(423,1080981565830078553),(432,136905372664009),(438,8412692696942356586638),(439,15503646855),(440,53332421509168),(449,299615645683329272013247643682),(462,118207634554970),(469,74961665925842512922607766),(470,932341891634380939),(471,136903627759817),(475,963856088674541596),(485,15052993577442286829634),(488,1008902534268666006),(490,1026944424931295389),(491,100615448510488),(495,846820504349002472911067013142),(497,10470252679),(499,1121523862846480534),(505,128106460790951),(508,21475762223),(512,8523422700980246069387),(513,409871001766641678),(523,16711983320),(525,196819561537603),(529,13208337187767973437478),(530,15235342503),(532,101167352160403),(534,132502963724393),(537,111612242813070),(538,114363102224526),(539,1080930438539321431),(541,1103483076057677966),(542,1950155407419883546),(543,2271889873848535090615370251567138),(544,16175112368),(550,1080992019110232232),(551,74962293209726508034818248),(552,1035945575932354699),(555,132505111232683),(563,8486470661086043586694),(564,51680804986897),(566,8412544060559849750675),(568,136901546647641),(572,1103507267192979656),(573,936862535235526801),(575,1121530463808970936),(586,828762948495360138),(591,4464630033127482032216),(593,824254949210833034),(594,116009685147786),(595,13724918087124272185396),(596,828762948562706598),(609,9187564043225576104141),(614,3539038),(615,14351864145614343323654),(616,8486466158039661658246),(618,14315123789751604543522),(619,15089887040847405711394),(620,8265069165717538734161),(622,3547451),(623,828762948898177171),(626,3514641),(631,3186971),(633,3514653),(634,564555066033151200969620537478),(636,14647165183078376472610),(637,14942313105852063088706),(638,101167351947411),(640,1035945575932084363),(643,132502896590993),(644,932346290217803914),(645,100615649910926),(647,96768768712870),(648,3547439),(649,118209782169742),(651,16644513965),(652,9187564043217656332380),(653,62871780364736984255660168),(654,3547447),(656,6308642842),(657,13651113095330339184727),(658,1396179110161997862),(660,14942313113000029519938),(661,1080944184179867760),(667,3547457),(669,114363102503110),(670,1116972981198831736),(672,15052993570294320398402),(674,1085492868750647503),(677,2892111),(678,3481935),(679,3514703),(681,1085491220020134095),(682,3383639),(684,3514711),(686,3383643),(688,3514715),(690,124806650757288),(692,247603725590029681966163705866),(693,3514721),(694,1035945575999725773),(696,824256049930616982),(700,3449191),(701,3481959),(702,16443400372),(703,131949516464240),(705,1085495067505270953),(706,1040449725382910154),(711,3416435),(712,3449203),(715,1026942225236975816),(723,66528171769948),(724,208914994651165),(729,114363102445713),(731,3473502),(732,14564352146),(733,1035943925054292115),(736,1035944476689227950),(737,100616455241874),(781,819735405792378934),(787,80273610948698),(789,1008886590141939808),(792,8412710711340798935190),(794,968375087236792467),(796,486440442910031901),(799,4464621025928227258424),(801,8523422700980246069390),(802,136904768422068),(803,1121521114201645228),(805,66528171720760),(806,66528171720729),(872,932345739992227975),(873,131949516423225),(874,196819561537571),(877,1117019166458298457),(878,13208413754460270542886),(880,3449209),(881,3088705),(888,53332622901328),(892,1103507267864068296),(893,4464634545523806421080),(894,1049465169229701263),(896,63228227280922),(897,436900847009005597),(898,7584071727),(899,126451958202425),(902,100617260548135),(908,132506722082992),(909,118211527385238),(910,72846267160992591470190726),(912,1121528814205984944),(913,1044962122311065775),(916,436900847076180016),(919,3416379),(921,78621121822766),(923,657604169670803534),(925,8264798949191549976654),(926,1008884938055467054),(927,1026944424327389391),(931,66528238829624),(933,136905573990457),(934,1040432131183337622),(935,113650834045464184061886489),(936,3416445),(940,824241204979908742),(941,96217603424395),(942,113811198787734),(946,1040432130981970062),(947,2621617),(948,972895731307430035),(954,131957301846188),(955,175925618925585),(957,833263249520951440),(959,7785381944),(964,2028448957264014187361744988487686),(968,936862532081139847),(971,123157516910649),(974,16643465271),(975,3758440474),(977,8265082711149895884847),(984,1666395090623021111),(986,75264524642109967228846280),(987,30790016974870),(993,11745411211),(995,131953073455153),(997,131951059410991),(1001,8486470663288824971398),(1003,8486326530506415587462),(1004,1040449725315760270),(1006,114363102478511),(1007,1080963428250878096),(1008,1026944424662982860),(1010,1121521666642092236),(1014,21475827765),(1016,1666456664415027250),(1017,6510305368),(1018,113813011087535),(1023,1085492869623087313),(1024,136904768684244),(1033,21475270681),(1036,963886330949066886),(1039,1040450275608510671),(1040,53332421525578),(1041,1040449725517127830),(1042,114363102093451),(1044,13577312604388730871887),(1045,3407966),(1046,53332622901277),(1048,1040432681274695830),(1050,3547192),(1051,118761685926023),(1052,8486466158589753508040),(1053,8486475169637500305608),(1055,616567892894588977933727752392),(1056,1121520017039089872),(1058,8486331036855090659496),(1061,8560329705974331457736),(1062,6308577306),(1063,1121530463808970968),(1067,21475827737),(1068,932356186829086859),(1069,1121528814205984976),(1070,66528238829593),(1071,827009236169686802115452338255),(1077,8486322025257252274310),(1078,100615380738099),(1082,69521130771167260804972683),(1083,114860719424482289828716573),(1084,9187564043776204480729),(1086,1711431086494081075),(1088,114363102445743),(1089,1711504762094714937),(1092,27649310768),(1101,1121521666105204940),(1107,522480785271013458),(1111,69823804979453883109982342),(1115,98416425255046),(1116,8486326528305781686406),(1118,63225609789462),(1120,788210208669253766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395950,get4 s2395950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9a0a0c00306d5 0xc1dc41478006 0x576001836482af 0xb8a0b9c00305cd) (w 0xc174417d8006 0x61600187288307 0x13320ccc0030671 0xc41541a18006)) (q (w 0x6fe00185b68347 0x21da0f5c0030491 0xc31c41f18006 0x8ae00182c2841f) (w 0x217a118c0030a31 0xc01d42498006 0x24600180908077 0x1bc2086c0030219))) (q (q (w 0xc052424d8006 0x95600188a6814b 0x1bea11cc0030471 0xc2d3426f8006) (w 0xa2e00185208513 0x1c0a14ac0030e09 0xc02f429f8006 0xa96001884c80bf)) (q (w 0x642153c0030e01 0xc1ef41918006 0x56600181588553 0x3d215fc0031059) (w 0xc24f40f58006 0x5e00180168587 0x5da167c00308d1 0xc12341778006)))) (q (q (q (w 0xb56001863e848f 0x432001c0030069 0x156409a4035835e 0xb6603e810c826b) (w 0x55216ec1b10219 0x1bf40d740218042 0x20c1ed4155835a 0xe542a04083842a)) (q (w 0x81c11f42e38722 0xd4c3ee85c0847f 0xb9e06483770b2e 0x8840da80250219) (w 0xba612983f904a2 0x1da20f7c1ef0c69 0x112423c430b8186 0x4ca18fc4c1097e))) (q (q (w 0x1132192c2fb077e 0x15ac08040cf819e 0x8ec176847e8667 0x216c0ca803285db) (w 0x1c2dd87d28673 0x14dc28881a48677 0xd1e3a881a2834b 0x5ca1abc5370341)) (q (w 0x5ce18081010a96 0x3921afc555028d 0xcd40ab4363866a 0x110c43c884e86cb) (w 0xda624a810c86cf 0x26006800909e9 0x216c2b6400d868a 0xd16017854504e2))))) (q (q (q (q (w 0x4321b5c1ad0219 0x70426b43758e46 0xe460118888871b 0x4b21c9c2731101) (w 0xcd40a0412d866a 0x212c14e8426872b 0x6360bf818c853b 0xe420a0c5590281)) (q (w 0x15340df4399837a 0xece19084888763 0x13021dac1bb0091 0x6b211fc4bb047e) (w 0x10fa010c1af0042 0x8c2cc416182c2 0xefe1e080b68773 0x1d3a1a3c3470995))) (q (q (w 0x2da1e9c52d0b32 0x3a415243db879e 0xf760e48048854b 0x1820ccc49b0331) (w 0xc209ac277026a 0xbd40b480890032 0xa0c26082ab0856 0x76200cc3a7088a)) (q (w 0x812018c1250246 0x7a40f54089858e 0x209402582a082d3 0x144c228404b80fa) (w 0x1f411d85090096 0x1f421a404b8256 0xfcc22e82f683b3 0x1f40ec84830362)))) (q (q (q (w 0xa841f9888083b3 0x110c02581d90366 0xd12025c12b00fa 0xd3425341d988d6) (w 0x8c2d28347098e 0xa0e1c485bc83d7 0x10a150c2770729 0x4d42e5404385a6)) (q (w 0xd3c35841358ba6 0xaa6154867c8557 0x16e425f83550681 0x37426c86b0858f) (w 0xa44133809481bb 0x6043b24095805a 0x1f406484a308a2 0xd063f284c085a7))) (q (q (w 0xb3617b82cd05e9 0x46a1a2c44b0915 0x9ac13a411b882a 0x6618c801884eb) (w 0x20e20efc1df089d 0x994042434d90ea 0x9960898568810b 0x582051c0a306ed)) (q (w 0x105c0a241618816 0x5e2568016828b 0x28a042c26d0109 0x30c19d409b8136) (w 0x30e17e82e68147 0xeda0b0c1b702c1 0x14a136c24d07b6 0xc2410640538762)))))) (q (q (q (q (q (w 0xf042f542e7849a 0xbf608081330712 0x15c2010c17f0041 0xf0433e416782ce) (w 0x77c1cf83fc8613 0x6437c83fc83bf 0xc7413a836710f2 0x7441a240198886)) (q (w 0x3c623580f08677 0x5f416082590075 0x5f63e380488077 0x44408082ff0795) (w 0x7ec0c584d48583 0x94c128815f0996 0xf40c382648317 0x6220c3c2450486))) (q (q (w 0x1d2c1284189852e 0x176a0fdc1a10a6e 0xb5c0194265846e 0x9ac0ec42978e42) (w 0xb5e1c3824c83b3 0x21620c9c1930c95 0xc0c12643458576 0xd9e06280a8869f)) (q (w 0x1a7c35e85230d21 0x1ac21cac40f0812 0x784122439f852a 0x3141b3821b01c6) (w 0xaa1d3c1a109ba 0xe9e1d383b78442 0x1c00280f306cd 0x7e00f879081e7)))) (q (q (q (w 0x16f21b3c2cf0b9d 0xf2e01b8389076a 0xcca1efc7a30091 0x2172199c53505f2) (w 0x11d41a3426184c2 0x1f7a1a3c049016e 0x7d409f412b8256 0x184c132802a827f)) (q (w 0x996036864283eb 0xf8607780ed0a79 0x46608c85650279 0xf9622585830981) (w 0x14aa04cc0991075 0xacc35743ed852a 0x59c0ff818e8567 0x59e0d38495043e))) (q (q (w 0x69e0e1859503d5 0x454282800102f5 0x89c0c384f9012e 0xac02484dd045a) (w 0x67435e86330342 0x8dc01540018bee 0xaa08ac5f7012f 0x70e2fb817b844e)) (q (w 0x8341e181070c21 0xa5432741eb8d4e 0x12fc04d816a87df 0xf941db81db108a) (w 0x1b3c1f786cb0642 0xdf417783970d32 0x19942fb83e903d6 0xbfc2a0409b8386))))) (q (q (q (q (w 0xb8c106824d077a 0x5ae030856b064a 0x70e32781b70091 0x14b4319881309ad) (w 0x19dc35e816b0046 0x26c34486a70386 0x8cc1c8409b8bee 0x193c04d81eb8372)) (q (w 0xb24043409b8bee 0x2dc12680d905c6 0x1a9a043c06109ca 0xb8c27d820d077a) (w 0x4840438307061a 0xb3c11681c309ae 0x6ec35e86770c66 0x26c2fb864f0bae))) (q (q (w 0x8cc16785d6810f 0x193c2fb809b010e 0x42c1da85d6810f 0x21e32780870d66) (w 0xf6c01584f30311 0x26e1e78061057e 0x88411480250cc9 0x21c024802b036a)) (q (w 0x7040e28000804b 0x42c2eb8049010e 0xce4221829c8003 0x70e0ff874c81b3) (w 0x2de05b83c10d4d 0xc3c344847b0bad 0x7fe17c80870602 0xc3409085290995)))) (q (q (q (w 0x1bc0f985d70382 0x56c0d681b10236 0x1af433b8633026e 0x118419d80230b4a) (w 0x1240da80870912 0x107a08dc0b705f2 0x37c2bc811b0726 0x122c21780330d8e)) (q (w 0x6d405b82f9010e 0x1ac043411b8092 0x48422b81ae8243 0xbe402481b5010e) (w 0x46e05b811b04fa 0x45608d81150d9d 0x19941118025034d 0x107c363814d04a2))) (q (q (w 0x9cc03781b1026e 0x11dc0ff86890bae 0x1b2c180830f08ea 0x18cc02481b5022a) (w 0x37c2bc80870d7a 0x9605b80230a5a 0x117c0ca84810ee9 0x1be3fa87dd084a)) (q (w 0x601280010d65 0x9ba012c3130a75 0xdf400085f90936 0x77a043c3a10be6) (w 0x17d43ff808508d6 0x17c43f083a1010e 0xee425840858736 0x17e41be80010936))))))) (q (q (q (q (q (q (w 0x1f8413a842f0742 0x13ec09f40878be2 0x131c1e284650706 0x17bc2f285dd0992) (w 0x164401185a50936 0x17ac21c816301be 0x192c01185990962 0xaf41be80010936)) (q (w 0x21420c85f10fc2 0x21c2fa83a10bf2 0x122429b8766810b 0x3a408e84610ac6) (w 0x176a043c3c9041e 0xa2400040b78212 0x131a08ac3bb0bf2 0xf1c2d2822f040a))) (q (q (w 0x12401581c1038a 0x17ac24d80230512 0xff419380010b7a 0x2142ee85f9022a) (w 0xedc18f411588e6 0x17c442083230132 0x2f204cc115010a 0x454042809906c2)) (q (w 0x154c1ad81fa8133 0x30c2f140bd810a 0x1743ee85e100be 0x20c15881b505e6) (w 0xd841ea80bd04e2 0x45404c8553063a 0x17e04285f10be6 0xa22041c31d049d)))) (q (q (q (w 0x2dc00085f90792 0x2dc1e4877e8133 0x76c42782210932 0x17ac042805f0132) (w 0x42c1ee85bc80bf 0x94202fc05f0bea 0x2ec33140859106 0xc7417940998bea)) (q (w 0x3942d2887c816f 0x61a05dc0230516 0x2f60af81e90446 0x107a061c1cd0a1d) (w 0x9dc2bd86b1085a 0x38401b81bf00a6 0x1abc09b81ab08da 0x20c410e80550662))) (q (q (w 0x1f402e85cf0d5a 0x18ac05f819d0e7a 0xe4203bc07700e2 0x2fc08284fd0442) (w 0x5d4110879e81c3 0x4140d780e309fa 0x38605f80e1036a 0x38403583b700ed)) (q (w 0x38603e864280ef 0x186a072c17502d1 0x1c418b41158286 0x3bc3ad411b800a) (w 0x6d421e856e823b 0x3f2090c1850222 0x156403040ad815a 0x4fe45e866281fb))))) (q (q (q (q (w 0x56e1be82bf0bfd 0xe84333837d0325 0x198a0adc15b0cb6 0x42c2e2415f848e) (w 0x156418d865882c7 0x56c009837d00c2 0x39c267818a82d3 0x2e432c83c906c6)) (q (w 0x19740b485e3016a 0x14b42ff86530c32 0x56c00980230b4a 0x2e607e831a816b) (w 0x1eda05ac1090169 0x1c82073c1e90f3a 0x3a435440fd836a 0x1fcc32c415b8c26))) (q (q (w 0x2d432d837d02d3 0x5b60b68008816b 0x57e32a815f0cb5 0x19fa0c2c59101bd) (w 0xa0c2e7418b85b6 0x213c10381188327 0x6560e881cd03b6 0xd820a0c14100c1)) (q (w 0x4b20d3c7b5023e 0xf742e8412d8792 0x14422041ad8216 0x6b60d686bb035f) (w 0x7b20e0c0cb024d 0xf0435040cb8196 0x1aec0d686ad068e 0xd1446041ad835e)))) (q (q (q (w 0x1f404e80c706e6 0x39a0d7c09d0686 0xaec4578115107e 0x31c1b982f708b6) (w 0xc6404e80b10686 0x1cfc0d78355063a 0x31e0d681030002 0x20641b9810305e9)) (q (w 0xda063c0c7003e 0x3241a140e78192 0xe7a063c09d018e 0xbe4169810d04da) (w 0x6be06381070192 0x2740d7832d067d 0x9320d7c0c9018e 0x2741eb862b0712))) (q (q (w 0x71607380c5018e 0x2c417a82730281 0x6bc03980e7065e 0x234083804283a3) (w 0x1b417a82f3003a 0xc40e2830f0022 0x18ac09281230a56 0x27416981af03a2)) (q (w 0x86200ec0c5018e 0x20d42ad40318442 0x2c4139815d0087 0xc40738389065e) (w 0x31425283d7116e 0x16cc1678010811b 0xc414c810d011a 0x27406284a5116e)))))) (q (q (q (q (q (w 0x15bc29b8776811b 0xbe419081010022 0x4341c48031011a 0xa6425283d7116e) (w 0x7407380c5013a 0xbe41e581008063 0xfac11840818102 0x57417e834d05a2)) (q (w 0xbd419f827304ce 0x14d42aa856b0102 0x94c039832f0a5a 0xd7c2b340818376) (w 0xbe419081930202 0x41c0e5408d865e 0x15542b3811102ca 0xd34427826302ba))) (q (q (w 0xcfc139826706aa 0x2c404682f50656 0x324063809d065e 0xc4039801d01ce) (w 0x48e169810c811b 0x39c06380b10102 0x2740648031003a 0x2c40a04031811a)) (q (w 0x20613980e7065e 0x88406883670219 0x6b418f884f0976 0x51c11b8042811b) (w 0xd5404682630d6a 0xc842a2804f06a2 0x20417a82f7059a 0xc439d85ed0c56)))) (q (q (q (w 0x31406480e7003a 0x27419780b105be 0x17b200ec1ad018e 0x74063865b02f6) (w 0x10e04e83428063 0xaec02188210739 0xc601882ad065e 0x2062021c86b0219)) (q (w 0x7600e802706e6 0xc400e810305ed 0x9e0d68270803b 0xbaa018c1ad0e39) (w 0x6b43f0404f835a 0x2360d687fe8103 0x3a04ec1ad0fc9 0x6b444d400f835a))) (q (q (w 0x39e0d6829a818f 0x852081c1ad06d9 0x6b42a24125835a 0x5760d68630828f) (w 0x5420d7c1ad0801 0x6b40f14151835a 0x360d6800c838b 0x63a004c1ad0011)) (q (w 0x6b41a0418f835a 0x660d680188397 0x4620e8c1ad03b1 0x6b41324119835a) (w 0x59e0d6816683b3 0x5b2070c1ad01c1 0x6b40ca416d835a 0x207c00e82ca832b))))) (q (q (q (q (w 0x130c0d6c0c7003b 0x94405e825283bf 0x96c12e87b0817b 0x5020f1c001030a) (w 0x125a0a0c25b04ae 0x940404185830a 0x3a40848600804b 0x20612d825902ae)) (q (w 0x7b612d82591041 0x19b2042c37d0109 0x17920f6c66f03da 0x19a04bc679012e) (w 0xec40c140678ac2 0x96c12e81848307 0x95c0c141858002 0x42c2e3418384b2))) (q (q (w 0x60e0f6818300ca 0x3fc01580d30bc9 0x95c0a080610ab2 0x7dc0b040d384b6) (w 0x9541c883990572 0x19e42f28237030a 0x19ac00e837d0742 0x9740c1866901a6)) (q (w 0x412f825b0c3a 0x34e31e841903da 0x1c320a0c1c50b09 0x7842bc84210192) (w 0x97412b818501be 0x78c32980d30ce6 0x10bc25d867882c3 0x3fc20d837d095e)))) (q (q (q (w 0x37c2ac84990af2 0x97412b806104aa 0x34c339800104b6 0x202069c1610cd6) (w 0x7b4174852d0aba 0x1912040c1e30ca6 0x30c22182ed0c8e 0x19b40408675027a)) (q (w 0x78c329814d012e 0xe8407a408181a6 0x10bc10f84bb0162 0x15e4210841b026e) (w 0x37c2ac81e10932 0x19cc030818504aa 0x96c12e82570102 0x194c04b81ed0002))) (q (q (w 0x8f4322408183c6 0xd4c0ae4097888e 0x4a401040d387b2 0x1c083807e8043) (w 0x1fe05f80ed0016 0x55c01c822b0f11 0xe041578403025e 0xe604083350716)) (q (w 0x64a07ac2b30d29 0x3fe13682e70606 0xc42080c3890201 0x6743eb412989be) (w 0x1ac4155834e825f 0x55e1be8248827b 0x1fc20aec22704a1 0x58641188af065e)))))))) (q (q (q (q (q (q (q (w 0x58406a82270a49 0x7a42fa8007021a 0x68c2c781a10a3a 0x39443540d58cc6) (w 0x1d7403e80e101c6 0x1f6003866301aa 0x1f400583b70a11 0x1b43e381a48017)) (q (w 0x27c0d0851300ba 0x35608680070fae 0xcc42ea8221059d 0x43406a882303b2) (w 0x2e000807d0016 0x3a4128886d0515 0x8c296860f00fb 0x43402e81a481ab))) (q (q (w 0x41c3ae81050f8e 0x1a940d080d501da 0x26409f800081c3 0x17d4070800b0d2e) (w 0x14b40ae85f48017 0x2fc04cc6630046 0xe340b5400b8016 0x1ac411c80f71026)) (q (w 0x14b408381090baa 0x17d435c862f0046 0x20400586870d4a 0x42409e85d481c3) (w 0x3960058687020e 0x37435881570499 0x153c07281070212 0x38433180bf00c2)))) (q (q (q (w 0x2e005868701da 0x1a9400580bf01a9 0x20401f400b8132 0x26604082e2807f) (w 0xb0206ac0810311 0x20404d40e18102 0x742dc88228103 0x1ad442b85ec8137)) (q (w 0x3de0a682ec81cb 0x9441228221042d 0x8740b78008827b 0x314093413f8362) (w 0x90c01e8244824f 0x2060408048807b 0x55e14b80c7109d 0xdea0aec1c31061))) (q (q (w 0x63a0b0c3790b72 0x5ae0d881b302de 0x14aa0c1c5070219 0x126c26341858016) (w 0x6c60e9810c8313 0x40e1bc810306f5 0x1aba0d9c1cd0219 0x2e415441c384f2)) (q (w 0x70e0e1869c8173 0x2f20cbc279032d 0x68c39780230a5a 0x66619a8198817b) (w 0x5340ae816b1061 0x17ac07d864c82d7 0x50404141a38d52 0x1b8c2584083863a))))) (q (q (q (q (w 0x12140da842f04a6 0x12c20a0c49b0912 0x14dc3708253066e 0x118426385ad0b56) (w 0xda0a0c49b0282 0x7161be8387003a 0x9600e82870049 0x73617d83cd0265)) (q (w 0x8b426b809901c1 0x1d416a4099839a 0x1d63458687044a 0x386205840d1051) (w 0x4a60a681290495 0x1120d1c27b0345 0x884128404588c2 0x74e368810c839b))) (q (q (w 0xcc0ed81950ef5 0x110c14e80d9023e 0x3661ab82e88067 0x2208fc23b03dd) (w 0xdda004c18d038e 0xa5c0ab80c70afa 0x6361d1836082af 0x1c8202ac23d00a9)) (q (w 0x88424c8045808a 0x2d40ed884f032a 0x71e05882a2832b 0x82c13b80e10075) (w 0xee1c2837f0602 0x1962070c2d1048d 0x35c0af41e3877e 0xdf400e86da82bf)))) (q (q (q (w 0x7be1e784ca83db 0x13220f9c2671001 0x16941e782bf08e2 0x7c42f541f78046) (w 0x7b416841fb8bb6 0x7fe0f886a883db 0x4320c0c1810219 0x52c086417f82fe)) (q (w 0x5360a6810c8297 0x432038c0710219 0x6ac086406b80d6 0x54e0ce81528357) (w 0x22e2102c7c30219 0x36c0864207833a 0x82e3ae810c81b7 0x432107c5090219))) (q (q (w 0x146c08642159102 0x8663b2810c842f 0x432068c0d10219 0x674422421d8952) (w 0x1ee03d810c844b 0x432113c19d05c1 0xd2408641a98352 0x8ae219810c8453)) (q (w 0x432116c2930219 0xf44086406980d2 0x75e0ce81d6845f 0x432006c00d0219) (w 0x674051415582aa 0x8e63a6810c8147 0x432025c04b0219 0x6740be423d875a)))))) (q (q (q (q (q (w 0x59e0b3810c82fb 0x432037c06f0219 0x5b408640c38186 0x486090810c82db) (w 0x43208dc11b0219 0xa64086407780ee 0x47608e810c8487 0x1fa010c0210219)) (q (w 0x3dc086407f833a 0x4fe09f810c81ef 0x4320aec15d0219 0x240864127824e) (w 0x15602a810c8013 0x4320b5c16b0219 0x70408641298252 0x4360ca810c833b))) (q (q (w 0x20cac0730a01 0x4a05dc0e90176 0x7061be8389003a 0x17fc32c83c90175) (w 0x1e7401540bb8212 0x103c2048492848b 0x3041358150848f 0x4c41d78243028a)) (q (w 0x91c05e41318742 0x2f60f480df0b22 0x3aa040c0e30101 0x1fca075c69d03ee) (w 0x169429683c1010a 0x3ac3cb80858046 0x135410984ef0126 0xa9c01e8113033e)))) (q (q (q (w 0x6dc0dc82210446 0x2f40248251014a 0x14b410481e9048e 0x68426e851d0046) (w 0x412280df0b22 0xadc0d48488807b 0x82049c46b062a 0xf8c05440218366)) (q (w 0x5ec0fd401f803e 0x1842d284dd0ac2 0xf408480230342 0x1bc11e403d8002) (w 0x1360268181040a 0x174a037c3c10461 0x1f2a052c10b07ba 0xb340d640bd820e))) (q (q (w 0x79a075c2d9050e 0xf041a341138366 0xf4331865b0cb2 0x36c095813e828b) (w 0x3b4121814b03a6 0x36e10582d9020e 0x48c06d81770321 0x1ea095c229028a)) (q (w 0x1c0a581d302ce 0x47406d4005800a 0x4c13d865880f7 0x196c33380b5003a) (w 0x48c0b54013807a 0x4ac16c801301b7 0x24087412b8002 0x1ec114820f0476))))) (q (q (q (q (w 0x4ac16c81450246 0x63c11d81288013 0x15410c82dd0302 0x7042f1407b829a) (w 0xb7c32c83c1007e 0xf432d86190832 0x2409580eb006e 0x3ac1d3807a81d7)) (q (w 0x4095800905b2 0x2401e80ba8013 0x7d442b81fe8177 0x4e4354405f80be) (w 0xdc26882ad06ca 0x13742b085a500be 0x68403080230a6e 0x82c0718109024e))) (q (q (w 0x2ec16c80090246 0x1344028822a80bf 0x49c02f82290262 0x405d800905b2) (w 0x17e16c80da8013 0xb0a004c0bb0012 0xf0401e866701ae 0xbc4025816c8177)) (q (w 0xb6400483c10176 0x10a025c03d016a 0x42405b801f08ba 0x84025865b063a) (w 0xf416c80010cb2 0x434000401f8012 0x8600f803d0012 0x7418e834b0281)))) (q (q (q (w 0x199c00080b50026 0xf4004801f0042 0x31c13f80268027 0xc2c013401f831a) (w 0x9a010c18d018e 0xbc25e84c106b2 0x134422e845501a2 0xe9c006823b003e)) (q (w 0xc8410b400d8126 0x145c087805b0362 0x27c076821f0036 0xa04105820f0486) (w 0x32c16c81230206 0x6e091820b009a 0x18dc35480910c25 0x5c09081330d82))) (q (q (w 0x1a740cc8608803f 0xbe404340278d6a 0x5c00f86a90c26 0x3b41568165004e) (w 0xb64004824309a2 0x48c105804d01c6 0x48c0028013006e 0x9ac1d540058026)) (q (w 0x45400d82810142 0xf400280cb0206 0x82c02682d90012 0x252002c0130246) (w 0x2dc10a82b7009e 0x82c002831d024e 0xb6400980090246 0x1402a800c800b))))))) (q (q (q (q (q (q (w 0x4009800905b2 0x1402f8012800b 0xf414a8662800b 0x5dc1cf4009800a) (w 0x27c103400d800a 0x4e0648513025e 0x2a00dc3ed0009 0x8c296801b07f2)) (q (w 0x240098195000a 0x3400480f3000a 0x34036817c801b 0x42c0be400d800a) (w 0x7e14a86cc8037 0x3a414f80d50221 0x13cc02482510786 0x8c29680610ad6))) (q (q (w 0xf84017c613004f 0xc36086370d52 0x6dc0444003802e 0x1fb40c48289046a) (w 0x1ad4239825104a6 0x14b400280010c52 0x3400180230b4a 0x66c0924017808e)) (q (w 0x4c148802d04ce 0x5c18e82f50212 0x36023800d000a 0x11a00bc1bb0349) (w 0x2fc0d240038006 0xb62e7862b0376 0x10e015823703f5 0x169403085610212)))) (q (q (q (w 0xc016800109ba 0x3402e806d00e6 0x1402381a10046 0x14b4006806d00c6) (w 0xf8a001c0050046 0x4042fc400d8212 0x1842b582f905ae 0xbd4014813c805b)) (q (w 0x31405480e300f2 0x1374011852d0006 0xf7a025c0470342 0xdc002804b005a) (w 0x314054800d0196 0x612001c003008e 0x93417c80a7052a 0xe7c0018005038a))) (q (q (w 0x24001800506de 0x5a2006c005003e 0xf43338003038a 0x2b200fc03d0cb6) (w 0x145c12080590402 0x52429d80d3021e 0x77419880a1028e 0xd440d781d90136)) (q (w 0xa1c00e80c91046 0x68c01b401d8006 0xb6006801f003a 0xb424d82610bd9) (w 0xb600f800d003a 0x1ad405581ed007d 0xdc01686a90c6e 0x3420c82df003a))))) (q (q (q (q (w 0x360008003003e 0x17d411b838f0e8d 0x9401b82950afe 0x76001800d000a) (w 0x7e2f581990bb5 0x42400f838f0281 0x7418e8083006e 0x760008003001a)) (q (w 0x184c0ad80670259 0x29c29e80bf0212 0x418e836f0d52 0x9401b82950d9a) (w 0x199c001800d000a 0x652001c03d003a 0x1f2c295806d0026 0x1414a80490016))) (q (q (w 0xe62006c145074e 0x760a7852b0442 0x1a941e082ab007d 0x1f6401b82950c5e) (w 0xb7c00e82bb00e6 0x141cf83a70832 0x142a006c00d0012 0x694110805d09fa)) (q (w 0x2c0d081bd0732 0x24002800d017e 0x2f430740098002 0x7bc2ff400d8092) (w 0x17141d98461020e 0x1242d281b50376 0x1401e865b0046 0x75c162401d8012)))) (q (q (q (w 0x11ac18a80f10912 0x81c0368021056e 0x140ef80c90026 0x89a009c003074e) (w 0x8842e6842902f2 0x12401586270376 0x4c0ca83a7010a 0x140018009003a)) (q (w 0x41413981c6803f 0x29c07782f705f2 0xb7c39b86270576 0xad419983388043) (w 0xf9c2e680970422 0xe2401080bf020e 0x8c403781650bd6 0xe9c002801f0886))) (q (q (w 0x2400e8013006e 0x41c30440098006 0x15840dd81f10b9e 0x18402485a509ba) (w 0x2434e80230342 0x12004c0050002 0x79200ec0090036 0x1401e80490216)) (q (w 0xedc066401f8012 0x74404e80b302a6 0xc7400280a70026 0x74001801f074e) (w 0x6400440058012 0xe00e8003000a 0x16001803d02bd 0xdf4139817300e9)))))) (q (q (q (q (q (w 0x1741bb837b0016 0x5340b581dd0b86 0x2600181770192 0x24070800300e9) (w 0x1b4c0154005800a 0x78a002c0050d9a 0xf40018171007a 0xde40f9828e8013)) (q (w 0x324001824d06fa 0x6740028055019e 0x1cca009c0090192 0xdac0b981b506e2) (w 0xdec0bf837d04e6 0x77402e80e706ee 0x53403d823902ba 0x67400280550026))) (q (q (w 0x180a002c0090192 0x1ac08385130102 0xc0406e861f0d02 0x160048003000a) (w 0xb6c1df803b0565 0x8c2c38567049a 0xa32009c0610a9e 0xc0406e8347020e)) (q (w 0xba400940198006 0xc011852d0032 0x160048005006e 0x3242e1814d08cd) (w 0xd2009c003033a 0xda403880198302 0x94400ec1b50442 0x8c296800b0092)))) (q (q (q (w 0x160048005003f 0x261b782050a55 0x8842e7806906d1 0x12412881b50392) (w 0x1ac4011852d00ee 0x1601e80050cb6 0x9c0064021852a 0x8431786b90d4a)) (q (w 0x16002839f000a 0x1762006c01f0cc5 0x734198401f87ba 0x67406487d308ce) (w 0xc0d08537008e 0x81404780108043 0x1b7400a81370072 0x173413b82a104f2))) (q (q (w 0x49c02481c90b92 0x1842b085590a9a 0x6fc2bd84310daa 0xc1ee85c88023) (w 0x7c0018010802b 0x1c1c1c840118216 0x4436485d30392 0x8401b83950216)) (q (w 0x11c00280df0b22 0xdc21b82788023 0x1b1436686a50026 0x11c008800b0d0e) (w 0x7240b140118006 0x8601e801f8092 0x2002012c10b0009 0x4c064830b019e))))) (q (q (q (q (w 0x16fa016c0550742 0x12f201ac5cd00fa 0x17421782210876 0x72402980570722) (w 0x8c2c3852d006a 0xf742e64035802a 0x5401a80b10542 0x9401680370212)) (q (w 0x4403085590042 0x3400280a5000a 0x170a006c001007a 0x28c0b084670052) (w 0x5f2008c0030192 0x198a006c00d004a 0x56002803d003e 0x2200fc00d01b2))) (q (q (w 0x540a6801f0016 0x16002801b001a 0x12412881b70131 0x2e38c81ca8013) (w 0x53402a80c30ac9 0xf4086837501ee 0x392006c0050886 0xc296856702b2)) (q (w 0x260f58008802b 0x4ea00dc3b50b91 0x17bc013401f832e 0xe5c07d80f90bba) (w 0x17ac01385da8043 0x75417c83d30bba 0x16640028021049a 0x1aa2010c1070046)))) (q (q (q (w 0x843608637005e 0x540838191020e 0x10a00ac1090046 0x158400a81a109ba) (w 0x8601185a500c2 0x169426e856103fd 0x8c0d080610c26 0x186a00ac021002a)) (q (w 0xdc12480c10236 0x171418185e30202 0xc32a81f9020e 0xf40118567016a) (w 0xb1a010c1bf0a9a 0x40401b8837076e 0x178c08385c50606 0x8c2b38021000e))) (q (q (w 0xf432d8655016a 0x17ca003c00d0006 0x862f385bd05ca 0xca41bc84b90e31) (w 0x6ac08980310e36 0xcf40ee800f0116 0x1f4c08f80ed0662 0xd740648013023a)) (q (w 0x49c02a800d0006 0x540028109000e 0x7c1844025820e 0x841c48101041a) (w 0x1dc076810500ba 0x41c001822d0eb2 0x159c01b8007024e 0x340df854d0046))))))))) (q (q (q (q (q (w 0x1e01280150212 0x179c2f582a10be5 0x1842ac80b8803f 0xb6150869c8053) (w 0xa40c580f50712 0x1c08e80b1003e 0x9401b80610ab2 0x54084800d0006)) (q (w 0x159c00485e2800f 0x197430c80230a5a 0xc32a81090cb6 0x2ba004c007007a) (w 0xce408b81fd039e 0x4141f380410232 0x3bc22182850292 0x3240a182070b86))) (q (q (w 0xc03f8005020e 0x6e001801a803f 0x82012c1930269 0x9403283030202) (w 0x8c2b381070036 0xdc00181bf0a9a 0x19fc01686ae8043 0x18405885590042)) (q (w 0xdc001807f040e 0xea44004021803e 0x114c42d826903fa 0x8422181070066) (w 0x540028109003e 0x7e00380030012 0x174c0c982790b99 0x8403280168043)))) (q (q (q (w 0x440d080370036 0x7c1b780c5020e 0x1e08480070012 0x5540ba82a50cb1) (w 0xac0da82210982 0x2d42ff800d0092 0x2841174009807a 0xc06480130fa6)) (q (w 0x8840fb4017824e 0xc301801b8056 0x60c0d88456803f 0xc13680ff05f2) (w 0x7c01b83e9000a 0x1c00483e9002e 0x6d400c4017802a 0x1dc31580710092))) (q (q (w 0x540038009024e 0x2340894017802e 0xe8408f830b001e 0x2402a80050026) (w 0x19f2007c015000e 0x10740c3848d0b52 0x8740058137085e 0x1241108233036a)) (q (w 0x180c2f3802b1026 0x2400186810d0a 0x16942968005000e 0x15ec0d084dd0046) (w 0x4e00b8015037e 0x78414584230609 0x2c10d8137085e 0xac0da8221043a))))) (q (q (q (w 0x1400380090092 0x540df857b006e 0x2e0098017001e 0x2fc024801d0055) (w 0x5400380090016 0x17fa004c015001a 0xf400a80070036 0x2c085865a8017)) (q (w 0xf402481bb0b8a 0x9c33e400b8012 0xc33f861f0c06 0x8941018226801b) (w 0x3e00280b3097e 0x3c1be820d0385 0xdc0158221001a 0x16440b28011072a))) (q (q (w 0x54004800701be 0x11ac24440078016 0x3c1d2809d011a 0x12401581b50442) (w 0x2c00a8009000a 0x5bc0224007800e 0x213c1108499047e 0x110c01e80b503b6)) (q (w 0x1440ab4009800a 0x1422180c907ce 0x2600a80070012 0x69c024845301f9) (w 0x1c00480050006 0x1002a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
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
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have good : Claims4 f s2395950 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1319 82),(R Z2511 u53 53),Z3947⟩,⟨Z353,Z1777,Z2901,Z4106⟩,⟨(R u80 (R u79 Z752 79) 80),Z2019,Z3496,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u117 Z1065 117),Z2226,Z3800,(R u117 Z1065 117)⟩⟩,⟨⟨(R u65 Z126 65),Z1394,(R (R Z2620 u55 55) u59 59),Z3995⟩,⟨(R u65 Z450 65),(R u98 Z1828 98),(R u62 Z2972 62),(R Z4126 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2047,Z3591,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2255,Z3866,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1446 u76 76) u96 96),Z2671,Z4023⟩,⟨(R u79 Z551 79),(R u34 Z1910 34),(R (R Z3122 u123 123) u128 128),Z4149⟩,⟨Z935,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3641,Z935⟩,⟨(R u32 Z1196 32),(R u62 Z2332 62),Z3899,(R u32 Z1196 32)⟩⟩,⟨⟨Z306,(R u34 Z1719 34),Z2753,Z4044⟩,⟨(R Z591 u16 16),Z1976,Z3380,(R Z591 u16 16)⟩,⟨(R u18 Z983 18),Z2183,Z3739,(R u18 Z983 18)⟩,⟨Z1235,(R u63 Z2390 63),(R Z3922 u76 76),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1341,(R u34 (R u18 Z2551 18) 34),Z3952⟩,⟨(R u80 Z384 80),Z1790,(R (R Z2909 u119 119) u128 128),(R Z4111 u121 121)⟩,⟨(R u80 (R u79 Z807 79) 80),Z2027,Z3538,(R u80 (R u79 Z807 79) 80)⟩,⟨(R u18 Z1088 18),Z2230,Z3829,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1401 32),(R (R Z2642 u119 119) u123 123),Z3999⟩,⟨Z472,(R u98 Z1839 98),Z3007,(R Z4131 u109 109)⟩,⟨(R u82 Z906 82),Z2059,Z3596,(R u82 Z906 82)⟩,⟨Z1158,(R Z2271 u76 76),Z3875,Z1158⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2690,Z4027⟩,⟨(R u79 Z557 79),(R u34 Z1923 34),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4156⟩,⟨Z952,(R u34 Z2122 34),Z3670,Z952⟩,⟨(R u32 Z1202 32),(R u62 Z2339 62),Z3906,(R u32 Z1202 32)⟩⟩,⟨⟨Z329,(R u98 Z1737 98),(R Z2776 u53 53),Z4079⟩,⟨(R u29 Z628 29),(R Z1984 u55 55),Z3417,(R u29 Z628 29)⟩,⟨(R u82 Z998 82),(R Z2195 u59 59),Z3759,(R u82 Z998 82)⟩,⟨(R u29 Z1248 29),Z2435,(R Z3929 u76 76),(R u29 Z1248 29)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),(R Z3958 u121 121)⟩,⟨(R u1 Z415 1),(R Z1796 u97 97),(R (R Z2933 u59 59) u61 61),Z4116⟩,⟨(R u18 (R u1 Z833 1) 18),Z2032,Z3543,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1109 82),Z2236,Z3837,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1410,Z2652,Z4010⟩,⟨Z512,Z1867,(R (R Z3092 u59 59) u64 64),Z4137⟩,⟨(R u82 Z912 82),Z2065,Z3616,(R u82 Z912 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2297 u61 61),Z3881,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z244,(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),Z2699,Z4032⟩,⟨Z573,(R u98 Z1937 98),Z3318,Z573⟩,⟨Z964,(R u98 Z2145 98),Z3690,Z964⟩,⟨Z1215,(R u62 Z2348 62),Z3911,Z1215⟩⟩,⟨⟨(R u79 Z340 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2805 u126 126),Z4088⟩,⟨(R (R Z669 u93 93) u109 109),(R (R Z2005 u111 111) u119 119),Z3452,(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z1009 82),Z2205,Z3765,(R u82 Z1009 82)⟩,⟨(R (R Z1286 u93 93) u121 121),(R (R Z2460 u16 16) u64 64),(R Z3933 u76 76),(R (R Z1286 u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1389 u95 95) u123 123),Z2594,Z3983⟩,⟨(R u65 Z443 65),(R u34 Z1811 34),Z2965,(R Z4121 u121 121)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2042,Z3575,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1121 82),Z2243,Z3858,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1414,Z2664,Z4014⟩,⟨Z521,Z1882,Z3117,Z4145⟩,⟨Z922,Z2083,Z3620,Z922⟩,⟨(R u32 Z1187 32),(R Z2302 u61 61),Z3885,(R u32 Z1187 32)⟩⟩,⟨⟨(R Z296 u66 66),(R u34 (R u1 Z1666 1) 34),(R u117 Z2736 117),(R Z4040 u109 109)⟩,⟨Z585,(R u98 Z1948 98),Z3333,Z585⟩,⟨Z970,(R u98 Z2157 98),Z3722,Z970⟩,⟨(R Z1230 u96 96),(R (R Z2376 u109 109) u126 126),Z3916,(R Z1230 u96 96)⟩⟩,⟨⟨(R u79 Z344 79),Z1765,(R (R Z2880 u55 55) u64 64),Z4099⟩,⟨(R (R Z697 u16 16) u30 30),Z2011,Z3489,(R (R Z697 u16 16) u30 30)⟩,⟨(R u29 Z1037 29),(R (R Z2221 u111 111) u123 123),Z3787,(R u29 Z1037 29)⟩,⟨(R u18 Z1302 18),(R u80 Z2476 80),(R Z3938 u76 76),(R u18 Z1302 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),(R Z2513 u53 53),Z3949⟩,⟨(R Z377 u16 16),Z1778,Z2904,Z4107⟩,⟨(R u80 (R u79 Z755 79) 80),Z2020,Z3505,(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1070 u93 93),Z2227,Z3813,(R Z1070 u93 93)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1395 32),Z2630,Z3996⟩,⟨(R u65 Z452 65),(R u98 Z1829 98),(R u62 Z2977 62),(R Z4127 u109 109)⟩,⟨(R u82 Z901 82),Z2051,Z3593,(R u82 Z901 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2257,Z3868,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),Z2678,(R Z4024 u109 109)⟩,⟨Z554,(R u34 Z1916 34),(R u62 Z3194 62),Z4150⟩,⟨Z936,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3651,Z936⟩,⟨(R u32 Z1197 32),Z2333,Z3900,(R u32 Z1197 32)⟩⟩,⟨⟨Z307,(R u34 (R Z1729 u2 2) 34),(R u62 Z2767 62),Z4046⟩,⟨Z618,(R Z1979 u55 55),Z3395,Z618⟩,⟨(R u18 Z985 18),(R Z2191 u59 59),Z3741,(R u18 Z985 18)⟩,⟨(R u29 Z1236 29),(R u63 Z2394 63),(R Z3923 u76 76),(R u29 Z1236 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1355,(R u34 (R u18 Z2557 18) 34),Z3954⟩,⟨(R u80 Z399 80),Z1791,(R (R Z2910 u119 119) u128 128),Z4112⟩,⟨(R u80 (R u79 Z812 79) 80),Z2028,Z3539,(R u80 (R u79 Z812 79) 80)⟩,⟨(R u18 Z1089 18),Z2231,Z3830,(R u18 Z1089 18)⟩⟩,⟨⟨Z146,Z1404,(R (R Z2645 u119 119) u123 123),Z4000⟩,⟨(R Z483 u2 2),Z1850,(R (R Z3016 u121 121) u126 126),Z4133⟩,⟨(R u82 Z907 82),Z2060,Z3613,(R u82 Z907 82)⟩,⟨Z1161,(R Z2275 u76 76),Z3876,Z1161⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1549 u93 93) u96 96) u126 126),Z2691,Z4028⟩,⟨Z558,(R u34 Z1924 34),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),(R Z4162 u121 121)⟩,⟨Z960,(R u34 Z2132 34),Z3680,Z960⟩,⟨Z1211,(R u62 Z2341 62),Z3907,Z1211⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1739 98),(R u117 Z2782 117),Z4081⟩,⟨(R Z640 u15 15),Z1985,Z3422,(R Z640 u15 15)⟩,⟨(R u82 Z999 82),(R Z2196 u59 59),Z3762,(R u82 Z999 82)⟩,⟨(R u29 Z1254 29),Z2446,(R (R Z3930 u76 76) u109 109),(R u29 Z1254 29)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3959⟩,⟨(R u1 Z417 1),(R u34 Z1800 34),(R (R Z2934 u59 59) u61 61),Z4117⟩,⟨(R u18 (R u1 Z836 1) 18),Z2039,Z3553,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1113 82),Z2239,Z3841,(R u82 Z1113 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u32 Z1411 32),Z2653,(R Z4011 u121 121)⟩,⟨Z515,(R Z1875 u53 53),(R (R Z3093 u59 59) u64 64),(R Z4138 u121 121)⟩,⟨(R u82 Z914 82),Z2070,Z3617,(R u82 Z914 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2299 u61 61),Z3882,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z262,(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R u125 (R u117 Z2731 117) 125),Z4036⟩,⟨Z575,(R u98 Z1938 98),Z3325,Z575⟩,⟨Z966,(R u98 Z2148 98),Z3697,Z966⟩,⟨Z1218,(R u62 Z2349 62),Z3912,Z1218⟩⟩,⟨⟨(R u79 Z341 79),Z1746,Z2859,Z4091⟩,⟨Z689,(R (R Z2008 u111 111) u119 119),Z3456,Z689⟩,⟨(R u82 Z1011 82),Z2211,Z3773,(R u82 Z1011 82)⟩,⟨Z1288,(R (R Z2461 u16 16) u64 64),(R Z3934 u76 76),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3984⟩,⟨(R u65 Z446 65),(R u34 Z1815 34),(R u62 Z2966 62),Z4122⟩,⟨(R u82 (R u65 Z862 65) 82),Z2043,Z3577,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1126,Z2250,Z3860,Z1126⟩⟩,⟨⟨(R u1 Z207 1),Z1424,Z2665,Z4017⟩,⟨Z522,(R u117 Z1894 117),(R (R Z3118 u123 123) u128 128),Z4146⟩,⟨Z923,Z2086,Z3632,Z923⟩,⟨(R u32 Z1190 32),Z2329,Z3886,(R u32 Z1190 32)⟩⟩,⟨⟨(R Z298 u66 66),(R u34 (R u1 Z1668 1) 34),(R u125 (R u117 Z2743 117) 125),Z4041⟩,⟨(R Z586 u16 16),(R u98 Z1949 98),Z3335,(R Z586 u16 16)⟩,⟨(R u18 Z971 18),(R u98 Z2160 98),Z3724,(R u18 Z971 18)⟩,⟨(R Z1232 u96 96),(R (R Z2380 u109 109) u126 126),(R Z3918 u76 76),(R Z1232 u96 96)⟩⟩,⟨⟨Z345,Z1766,(R (R Z2881 u55 55) u64 64),Z4103⟩,⟨(R u80 Z701 80),Z2013,Z3491,(R u80 Z701 80)⟩,⟨(R Z1046 u53 53),(R (R Z2222 u111 111) u123 123),Z3789,(R Z1046 u53 53)⟩,⟨(R u18 Z1303 18),(R u80 Z2479 80),Z3942,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1325 82),(R (R Z2538 u97 97) u121 121),Z3950⟩,⟨(R Z378 u16 16),Z1780,(R (R Z2906 u119 119) u128 128),Z4108⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2021,Z3521,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1076,Z2228,Z3823,Z1076⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1399 32),Z2636,(R Z3997 u109 109)⟩,⟨Z460,(R u98 Z1836 98),(R u62 Z2978 62),(R Z4129 u109 109)⟩,⟨(R u82 Z902 82),Z2054,Z3594,(R u82 Z902 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2261,Z3873,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z2681,Z4025⟩,⟨(R u79 Z555 79),(R u34 Z1918 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4154⟩,⟨Z938,Z2117,Z3661,Z938⟩,⟨(R u32 Z1199 32),(R u62 Z2335 62),Z3901,(R u32 Z1199 32)⟩⟩,⟨⟨Z310,(R u98 Z1735 98),(R u62 Z2768 62),(R Z4047 u121 121)⟩,⟨(R u29 Z626 29),(R Z1982 u55 55),Z3397,(R u29 Z626 29)⟩,⟨(R u18 Z986 18),Z2192,Z3756,(R u18 Z986 18)⟩,⟨(R u29 Z1242 29),(R u63 Z2396 63),(R Z3926 u76 76),(R u29 Z1242 29)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3955⟩,⟨Z402,(R Z1794 u97 97),Z2921,(R Z4114 u109 109)⟩,⟨(R u80 Z818 80),Z2029,Z3540,(R u80 Z818 80)⟩,⟨(R u18 Z1095 18),Z2232,Z3833,(R u18 Z1095 18)⟩⟩,⟨⟨Z158,(R u32 Z1406 32),(R (R Z2646 u119 119) u123 123),Z4002⟩,⟨Z491,Z1852,Z3071,Z4134⟩,⟨(R u82 Z909 82),Z2063,Z3614,(R u82 Z909 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2277,Z3879,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),Z2696,Z4030⟩,⟨(R Z562 u76 76),(R u98 Z1932 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4163⟩,⟨Z961,(R u34 Z2134 34),Z3684,Z961⟩,⟨Z1212,(R u62 Z2343 62),(R Z3908 u109 109),Z1212⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1740 98),(R u117 Z2783 117),(R Z4083 u109 109)⟩,⟨(R u79 Z645 79),Z1991,Z3434,(R u79 Z645 79)⟩,⟨(R u82 Z1000 82),Z2198,Z3763,(R u82 Z1000 82)⟩,⟨Z1259,(R (R Z2458 u16 16) u64 64),(R Z3931 u76 76),Z1259⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1375,(R u98 (R u82 Z2586 82) 98),Z3981⟩,⟨(R u1 Z420 1),(R u34 Z1801 34),(R (R Z2935 u59 59) u61 61),Z4118⟩,⟨(R u18 (R u1 Z838 1) 18),Z2040,Z3572,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),Z2241,Z3849,(R u82 Z1115 82)⟩⟩,⟨⟨Z194,(R u32 Z1412 32),Z2654,(R Z4012 u121 121)⟩,⟨Z516,(R Z1877 u53 53),(R (R Z3094 u59 59) u64 64),Z4139⟩,⟨(R u82 (R Z916 u66 66) 82),Z2076,Z3618,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1182,(R Z2300 u61 61),Z3883,Z1182⟩⟩,⟨⟨(R Z270 u2 2),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R u125 (R u117 Z2734 117) 125),Z4038⟩,⟨Z580,(R u98 Z1942 98),Z3327,Z580⟩,⟨Z967,(R u98 Z2151 98),Z3716,Z967⟩,⟨Z1227,Z2368,Z3914,Z1227⟩⟩,⟨⟨Z342,Z1751,Z2875,Z4095⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z2009 u111 111) u119 119),Z3458,(R (R Z694 u16 16) u30 30)⟩,⟨Z1023,(R (R Z2217 u111 111) u123 123),Z3774,Z1023⟩,⟨(R u18 Z1290 18),Z2472,(R Z3936 u76 76),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1392 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3989⟩,⟨(R u65 Z447 65),(R u98 Z1826 98),Z2969,(R Z4124 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2045,Z3579,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1129,Z2252,Z3861,Z1129⟩⟩,⟨⟨(R u1 Z211 1),Z1429,Z2666,Z4020⟩,⟨(R Z533 u15 15),Z1905,(R (R Z3119 u123 123) u128 128),(R Z4147 u121 121)⟩,⟨Z924,Z2094,Z3633,Z924⟩,⟨(R u32 Z1191 32),Z2330,(R Z3895 u76 76),(R u32 Z1191 32)⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1669 1) 34),(R u125 (R u117 Z2746 117) 125),Z4042⟩,⟨(R Z588 u16 16),(R u98 Z1950 98),Z3339,(R Z588 u16 16)⟩,⟨(R u18 Z974 18),Z2170,Z3733,(R u18 Z974 18)⟩,⟨(R Z1233 u96 96),(R u63 Z2385 63),(R Z3920 u76 76),(R Z1233 u96 96)⟩⟩,⟨⟨(R u79 Z346 79),Z1768,(R (R Z2883 u55 55) u64 64),(R Z4104 u109 109)⟩,⟨Z722,Z2014,Z3493,Z722⟩,⟨Z1052,Z2223,Z3792,Z1052⟩,⟨(R u18 Z1308 18),(R (R Z2482 u111 111) u128 128),Z3943,(R u18 Z1308 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1329 82),Z2541,(R Z3951 u109 109)⟩,⟨(R Z379 u16 16),Z1789,(R (R Z2907 u119 119) u128 128),Z4110⟩,⟨(R u80 (R u79 Z805 79) 80),Z2026,Z3536,(R u80 (R u79 Z805 79) 80)⟩,⟨(R u18 Z1077 18),Z2229,Z3826,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1400 32),(R (R Z2641 u119 119) u123 123),(R Z3998 u109 109)⟩,⟨Z471,(R u98 Z1837 98),Z2989,(R (R Z4130 u109 109) u121 121)⟩,⟨(R u82 Z903 82),Z2057,Z3595,(R u82 Z903 82)⟩,⟨Z1156,Z2266,Z3874,Z1156⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),Z2682,Z4026⟩,⟨(R u79 Z556 79),(R u34 Z1922 34),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),(R Z4155 u121 121)⟩,⟨Z948,(R u34 Z2119 34),Z3665,Z948⟩,⟨(R u32 Z1200 32),(R u62 Z2337 62),Z3904,(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1736 98),Z2769,Z4048⟩,⟨Z627,(R Z1983 u55 55),Z3415,Z627⟩,⟨(R u82 Z997 82),(R Z2193 u59 59),Z3758,(R u82 Z997 82)⟩,⟨(R u29 Z1247 29),(R u63 Z2399 63),(R Z3928 u76 76),(R u29 Z1247 29)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3957⟩,⟨Z406,(R Z1795 u97 97),Z2922,Z4115⟩,⟨(R (R u80 (R Z829 u76 76) 80) u96 96),Z2031,Z3542,(R (R u80 (R Z829 u76 76) 80) u96 96)⟩,⟨(R u82 Z1103 82),Z2233,Z3835,(R u82 Z1103 82)⟩⟩,⟨⟨Z159,(R u32 Z1407 32),Z2647,Z4009⟩,⟨(R (R Z509 u66 66) u76 76),Z1854,Z3085,Z4135⟩,⟨(R u82 Z910 82),Z2064,Z3615,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2280,Z3880,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z2697,(R Z4031 u121 121)⟩,⟨Z568,(R u98 Z1936 98),Z3317,(R Z4165 u121 121)⟩,⟨Z963,(R u34 Z2137 34),Z3686,Z963⟩,⟨Z1214,(R u62 Z2345 62),Z3909,Z1214⟩⟩,⟨⟨Z336,(R u98 Z1742 98),Z2795,Z4085⟩,⟨(R u79 Z646 79),Z1997,Z3441,(R u79 Z646 79)⟩,⟨(R u82 Z1007 82),Z2200,Z3764,(R u82 Z1007 82)⟩,⟨Z1264,(R (R Z2459 u16 16) u64 64),(R Z3932 u76 76),Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1388 u95 95),(R u98 (R u82 Z2587 82) 98),Z3982⟩,⟨(R u1 Z423 1),(R u34 Z1810 34),(R (R Z2938 u59 59) u61 61),Z4120⟩,⟨(R u18 (R u1 Z840 1) 18),Z2041,Z3574,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1120 82),Z2242,Z3854,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u32 Z1413 32),Z2657,Z4013⟩,⟨Z520,(R u117 Z1881 117),(R (R Z3096 u59 59) u64 64),Z4142⟩,⟨Z917,Z2077,Z3619,Z917⟩,⟨(R u32 Z1184 32),(R Z2301 u61 61),Z3884,(R u32 Z1184 32)⟩⟩,⟨⟨(R Z295 u66 66),(R u34 (R u1 Z1663 1) 34),(R u125 (R u117 Z2735 117) 125),Z4039⟩,⟨Z581,(R u98 Z1943 98),Z3328,Z581⟩,⟨Z969,(R u98 Z2154 98),Z3719,Z969⟩,⟨(R Z1229 u96 96),Z2370,(R Z3915 u121 121),(R Z1229 u96 96)⟩⟩,⟨⟨(R u79 Z343 79),Z1763,Z2878,(R Z4097 u121 121)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z2010 u111 111) u119 119),Z3488,(R (R Z695 u16 16) u30 30)⟩,⟨(R u29 Z1025 29),(R (R Z2219 u111 111) u123 123),Z3784,(R u29 Z1025 29)⟩,⟨(R u18 Z1297 18),(R u80 Z2474 80),(R (R Z3937 u76 76) u121 121),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1393 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3993⟩,⟨(R u65 Z449 65),(R u98 Z1827 98),(R u62 Z2971 62),(R Z4125 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2046,Z3589,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1130,Z2254,Z3864,Z1130⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1441 u76 76) u96 96),Z2670,Z4022⟩,⟨(R u79 Z550 79),(R u34 Z1906 34),(R (R Z3120 u123 123) u128 128),(R Z4148 u121 121)⟩,⟨Z934,(R (R Z2112 u97 97) u109 109),Z3639,Z934⟩,⟨Z1192,Z2331,Z3896,Z1192⟩⟩,⟨⟨Z303,(R u34 Z1714 34),(R (R u117 Z2749 117) u119 119),Z4043⟩,⟨(R Z590 u16 16),Z1958,Z3341,(R Z590 u16 16)⟩,⟨(R u18 Z981 18),Z2177,Z3735,(R u18 Z981 18)⟩,⟨(R Z1234 u96 96),(R u63 Z2388 63),(R Z3921 u76 76),(R Z1234 u96 96)⟩⟩,⟨⟨Z349,Z1769,(R (R Z2884 u55 55) u64 64),Z4105⟩,⟨(R u80 (R u79 Z751 79) 80),Z2016,Z3495,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u117 Z1053 117),Z2224,Z3794,(R u117 Z1053 117)⟩,⟨(R u82 Z1316 82),Z2488,Z3944,(R u82 Z1316 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
