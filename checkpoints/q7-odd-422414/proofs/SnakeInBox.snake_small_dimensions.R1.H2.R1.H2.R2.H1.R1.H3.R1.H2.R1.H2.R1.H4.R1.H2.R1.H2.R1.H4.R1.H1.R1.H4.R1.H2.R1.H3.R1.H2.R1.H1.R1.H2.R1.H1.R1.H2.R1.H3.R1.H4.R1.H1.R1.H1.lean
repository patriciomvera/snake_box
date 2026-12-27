import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2528807 : Store4 := (node (node (node (node (node (lf 548875) (lf 170427993702438) (lf 63229100089443) (lf 9663873040)) (node (lf 14429905047) (lf 56630687948871) (lf 202317388120112) (lf 1876003)) (node (lf 319523) (lf 12322848423038629232654) (lf 3408159) (lf 15436914790)) (node (lf 12684992683) (lf 118211661586583) (lf 3359063) (lf 12684992683))) (node (node (lf 2885902347) (lf 33539064422427) (lf 2007269) (lf 10469212184)) (node (lf 102815008792731) (lf 7047094345) (lf 134156727894194) (lf 12214640694)) (node (lf 56628540203047) (lf 6510223437) (lf 3326247) (lf 56628540203047)) (node (lf 792729753094504590) (lf 6510288921) (lf 3514795) (lf 792729753094504590))) (node (node (lf 13892722831) (lf 4094124077) (lf 7047274569) (lf 86871887822876)) (node (lf 10551960965571011592206) (lf 58829979607051) (lf 206715971502168) (lf 14630469699)) (node (lf 12416524455) (lf 133605092925651) (lf 3506487) (lf 12416524455)) (node (lf 97318457376912) (lf 1810525) (lf 3178861) (lf 97318457376912))) (node (node (lf 3422773267) (lf 680003) (lf 129207851638955) (lf 113260301500446)) (node (lf 53328528793625) (lf 14027432139) (lf 3350935) (lf 14362124374)) (node (lf 90068884478223274941366282) (lf 14295916693) (lf 3227973) (lf 90068884478223274941366282)) (node (lf 102266796671155) (lf 6510338079) (lf 3375481) (lf 102266796671155)))) (node (node (node (lf 1630345) (lf 101717107957911) (lf 133606435250403) (lf 95667175669776)) (node (lf 32437673631771) (lf 118211393167559) (lf 64329148555347) (lf 11677491246)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 3522847) (lf 128658296356966)) (node (lf 1433647) (lf 118761685827734) (lf 3539287) (lf 1433647))) (node (node (lf 112710479126669) (lf 1414163272302936090) (lf 1612345848116297798) (lf 12214255640)) (node (lf 102265185861787) (lf 14564335817) (lf 7852679253) (lf 133053121708086)) (node (lf 11745435815) (lf 114912858284177) (lf 3408175) (lf 11745435815)) (node (lf 1450033) (lf 51133398212635) (lf 3342691) (lf 1450033))) (node (node (lf 11745353871) (lf 11658617006051033448476) (lf 128108541542600) (lf 113260167282716)) (node (lf 87421577519247) (lf 129206509478091) (lf 1941693) (lf 15435874371)) (node (lf 12416524425) (lf 133055269994707) (lf 3473723) (lf 12416524425)) (node (lf 63225610018867) (lf 53332555767837) (lf 3441009) (lf 63225610018867))) (node (node (lf 14228553877) (lf 11953940565911115726914) (lf 129207784521898) (lf 10604027934)) (node (lf 18143888220177) (lf 15906513101) (lf 3514795) (lf 133055269191766)) (node (lf 129205167038635) (lf 48934106587207) (lf 3211591) (lf 129205167038635)) (node (lf 7852171315) (lf 6376054863) (lf 3506553) (lf 7852171315)))) (node (node (node (lf 1368215) (lf 101167352037526) (lf 1876069) (lf 113259361976336)) (node (lf 50029859659795) (lf 14430052551) (lf 1666395641519816786) (lf 126455514972206)) (node (lf 1482925) (lf 1712209) (lf 3195173) (lf 1482925)) (node (lf 1360113478899417102) (lf 5973401685) (lf 3490139) (lf 1360113478899417102))) (node (node (lf 25840603750411) (lf 103916399583387) (lf 127558852821190) (lf 14362001432)) (node (lf 8117414157133615939732) (lf 15638012041) (lf 16443662549) (lf 119859250413626)) (node (lf 12282355879) (lf 63227757764691) (lf 3522863) (lf 12282355879)) (node (lf 401455) (lf 12765570287405265141786) (lf 3457383) (lf 401455))) (node (node (lf 1187857) (lf 4094042145) (lf 59930565173323) (lf 10469810204)) (node (lf 87421510402190) (lf 128656686547147) (lf 3162371) (lf 13825212494)) (node (lf 1400875) (lf 6241820755) (lf 3375425) (lf 1400875)) (node (lf 63225610002451) (lf 14832853205) (lf 3359091) (lf 63225610002451))) (node (node (lf 47832447000599) (lf 1745101) (lf 13429720636300764741676) (lf 133051511095326)) (node (lf 6509830173) (lf 44535523106831) (lf 3211535) (lf 126458467762266)) (node (lf 128655344107691) (lf 47834326425623) (lf 3342667) (lf 128655344107691)) (node (lf 12685058227) (lf 53332555800609) (lf 3416479) (lf 12685058227)))) (node (node (node (lf 1188989886728896521) (lf 12416614568) (lf 958565) (lf 9664503824)) (node (lf 50031738707987) (lf 15503909063) (lf 134706483716307) (lf 113261912113206)) (node (lf 1368103) (lf 5436465225) (lf 3326245) (lf 1368103)) (node (lf 97318524510351) (lf 5973401673) (lf 3375457) (lf 97318524510351))) (node (node (lf 9961593097067841052682) (lf 103366643761306) (lf 127008761233574) (lf 1875992)) (node (lf 17044242358287) (lf 58829174317131) (lf 206715971502168) (lf 126456320278586)) (node (lf 3288670247) (lf 63228026183699) (lf 3359031) (lf 3288670247)) (node (lf 401425) (lf 120960977617098) (lf 3391851) (lf 401425))) (node (node (lf 7674638256168252850312) (lf 21475229728) (lf 1630362445917274154) (lf 95668115193886)) (node (lf 2214846493) (lf 7315497035) (lf 3260675) (lf 128656685744206)) (node (lf 58827831894059) (lf 7852499029) (lf 3522881) (lf 58827831894059)) (node (lf 102816619602099) (lf 14832738461) (lf 3277173) (lf 102816619602099))) (node (node (lf 47832447049751) (lf 1630279) (lf 7315726385) (lf 13825064995)) (node (lf 6509830161) (lf 52232104501263) (lf 3424537) (lf 15435874400)) (node (lf 4094042157) (lf 12617996333166656798742) (lf 3490127) (lf 4094042157)) (node (lf 16443187381) (lf 12986944728738600517664) (lf 3441023) (lf 16443187381))))) (node (node (node (node (lf 1161964990027153418) (lf 170427993702422) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 117659959279767) (lf 12027664488512367419458) (lf 202317387923504) (lf 15435874339)) (node (lf 352291) (lf 114912858300615) (lf 3440927) (lf 15704342629)) (node (lf 15906218155) (lf 118761685926086) (lf 3408215) (lf 15906218155))) (node (node (lf 5033385995) (lf 32439015923739) (lf 1892455) (lf 10603446296)) (node (lf 120407194837147) (lf 14027399367) (lf 134156727763122) (lf 15369420854)) (node (lf 10846928735012546469922) (lf 6510223433) (lf 3244331) (lf 10846928735012546469922)) (node (lf 96768768688270) (lf 14564360392) (lf 3539297) (lf 96768768688270))) (node (node (lf 96217938927759) (lf 4094124061) (lf 7047274537) (lf 100066027552796)) (node (lf 88521357615255) (lf 99739700883462732043010058) (lf 2007277) (lf 786499)) (node (lf 15637749927) (lf 133605361361107) (lf 3522871) (lf 15637749927)) (node (lf 97318323159184) (lf 53332555817045) (lf 3244397) (lf 97318323159184))) (node (node (lf 5570256915) (lf 811075) (lf 129758144512202) (lf 117658348077086)) (node (lf 2214846481) (lf 14832738507) (lf 3416479) (lf 15369683030)) (node (lf 90068884532266470469812234) (lf 14832836821) (lf 3293509) (lf 90068884532266470469812234)) (node (lf 133053122248883) (lf 6376087639) (lf 3424633) (lf 133053122248883)))) (node (node (node (lf 1237135) (lf 828762948696850582) (lf 128658297356515) (lf 100065222246416)) (node (lf 50029859676187) (lf 127007486189767) (lf 64329148555315) (lf 113261375242286)) (node (lf 1417385) (lf 114363102478478) (lf 3178785) (lf 1417385)) (node (lf 26941189316623) (lf 118211594469526) (lf 3359067) (lf 26941189316623))) (node (node (lf 1171471) (lf 1414162721943142426) (lf 1612345848116297766) (lf 12482723864)) (node (lf 119857371906203) (lf 15638077641) (lf 7852679221) (lf 12482797626)) (node (lf 127005338443943) (lf 114912656949392) (lf 3440943) (lf 127005338443943)) (node (lf 3288719405) (lf 12765570287955625001034) (lf 3359079) (lf 3288719405))) (node (node (lf 13892837519) (lf 12685107381) (lf 128108541542568) (lf 117658213859356)) (node (lf 87971601793174) (lf 129207314784459) (lf 1810621) (lf 15704342595)) (node (lf 15637881001) (lf 133055538430163) (lf 3522875) (lf 15637881001)) (node (lf 32439150206995) (lf 53332555702301) (lf 3457393) (lf 32439150206995))) (node (node (lf 1237015) (lf 1679561) (lf 1941613) (lf 15369224222)) (node (lf 2214830105) (lf 8707854109071898132620) (lf 3547567) (lf 14630518874)) (node (lf 129205167055019) (lf 48934106587159) (lf 3342663) (lf 129205167055019)) (node (lf 7852236853) (lf 6376054815) (lf 3539321) (lf 7852236853)))) (node (node (node (lf 1630359) (lf 100617260679318) (lf 827491) (lf 117657408552976)) (node (lf 32437673615371) (lf 127008023109831) (lf 1666395641519816754) (lf 128654538260526)) (node (lf 1876141) (lf 53331750412365) (lf 3227941) (lf 1876141)) (node (lf 1360113478899384334) (lf 53332287348809) (lf 3178845) (lf 1360113478899384334))) (node (node (lf 43432789794827) (lf 102816351084699) (lf 127558852821158) (lf 14630469656)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 16443662517) (lf 12483035194)) (node (lf 127005875364007) (lf 63228026200147) (lf 3277107) (lf 127005875364007)) (node (lf 3288719377) (lf 121510733439179) (lf 3506535) (lf 3288719377))) (node (node (lf 82209907429036952849072140) (lf 21475328048) (lf 59930564976683) (lf 15369207836)) (node (lf 1318945) (lf 128657491853515) (lf 3187075) (lf 13825253454)) (node (lf 32438747504683) (lf 7852433491) (lf 3440961) (lf 32438747504683)) (node (lf 63225878437907) (lf 14832853197) (lf 3391859) (lf 63225878437907))) (node (node (lf 30238650327059) (lf 1876173) (lf 15906726093) (lf 12214255651)) (node (lf 2214797329) (lf 52232104534087) (lf 3244303) (lf 128657491050586)) (node (lf 3288703019) (lf 52232641372183) (lf 3359055) (lf 3288703019)) (node (lf 12148170901) (lf 53332555735073) (lf 3359103) (lf 12148170901)))) (node (node (node (lf 1812062219) (lf 1531963) (lf 1876195) (lf 15369109520)) (node (lf 50031738707979) (lf 1646665) (lf 134706483585203) (lf 117659958689846)) (node (lf 30239724216359) (lf 6510223439) (lf 3162407) (lf 30239724216359)) (node (lf 97318524477583) (lf 5973401625) (lf 3440993) (lf 97318524477583))) (node (node (lf 9961593105863934074890) (lf 102816283967642) (lf 1908841) (lf 15435874328)) (node (lf 10551960966121102983190) (lf 58829979639883) (lf 25233883240) (lf 128655343566906)) (node (lf 7046832169) (lf 102157552558725185994768402) (lf 3408183) (lf 7046832169)) (node (lf 97318524526737) (lf 120960977617050) (lf 3441003) (lf 97318524526737))) (node (node (lf 1812127763) (lf 175925887369248) (lf 1630361895557480490) (lf 100066161770526)) (node (lf 53328528793629) (lf 6241787981) (lf 3285391) (lf 133054732320846)) (node (lf 58827026554891) (lf 14564368595) (lf 3547567) (lf 58827026554891)) (node (lf 133602945179827) (lf 6510338139) (lf 3309941) (lf 133602945179827))) (node (node (lf 12282224791) (lf 47834058006599) (lf 7315529777) (lf 14362001443)) (node (lf 87046200935750735069642768) (lf 12322848423588720623686) (lf 3244315) (lf 15704342624)) (node (lf 7315267629) (lf 12617996332616565440534) (lf 3539279) (lf 7315267629)) (node (lf 16443154581) (lf 12986944728738600452128) (lf 3473791) (lf 16443154581))))) (node (node (node (node (lf 1237129) (lf 170427993604118) (lf 106994141352965631956762658) (lf 86871082516496)) (node (lf 10330573015638421454856) (lf 12027736546106405347394) (lf 202317119488048) (lf 15704342563)) (node (lf 417827) (lf 114912858300559) (lf 3473695) (lf 15705350250)) (node (lf 12685025453) (lf 972895731106496662) (lf 3424599) (lf 12685025453))) (node (node (lf 5033517067) (lf 1414163272303001642) (lf 57731273482279) (lf 286744)) (node (lf 120409073885339) (lf 14564270279) (lf 133605831098546) (lf 126456051843126)) (node (lf 10847144907794660253730) (lf 6510223377) (lf 3309867) (lf 10847144907794660253730)) (node (lf 96768768655502) (lf 1794139) (lf 3162467) (lf 96768768655502))) (node (node (lf 113810124972175) (lf 4094074909) (lf 860233) (lf 102265050841116)) (node (lf 88521357615247) (lf 99740291179273090748661770) (lf 2007261) (lf 827459)) (node (lf 12416589993) (lf 133605361377491) (lf 3359035) (lf 12416589993)) (node (lf 1466419) (lf 53332555817037) (lf 3285391) (lf 1466419))) (node (node (lf 5570453523) (lf 598083) (lf 129758144512170) (lf 119857371365406)) (node (lf 53328528793617) (lf 15906480331) (lf 3449251) (lf 126458199326806)) (node (lf 102816082665643) (lf 16443449557) (lf 3342661) (lf 102816082665643)) (node (lf 133053390684339) (lf 6376087631) (lf 3449251) (lf 133053390684339)))) (node (node (node (lf 1368207) (lf 101167352135846) (lf 133056343867619) (lf 102264245534736)) (node (lf 50031738724379) (lf 13893181639) (lf 64329148424243) (lf 117659421818926)) (node (lf 1482921) (lf 114363102445710) (lf 3244321) (lf 1482921)) (node (lf 25841409253391) (lf 1777753) (lf 3391835) (lf 25841409253391))) (node (node (lf 25840603766799) (lf 103916399648939) (lf 1612345848116068390) (lf 548888)) (node (lf 119859250954395) (lf 15638143177) (lf 7852433461) (lf 113262180548666)) (node (lf 12282306727) (lf 1728595) (lf 3457327) (lf 12282306727)) (node (lf 3288719401) (lf 12765570287955625000986) (lf 3408231) (lf 3288719401))) (node (node (lf 13892968591) (lf 12685107373) (lf 128108407095464) (lf 119857237147676)) (node (lf 87971601793166) (lf 129207314800843) (lf 134156258083004) (lf 117661569302606)) (node (lf 15637749897) (lf 133055538446547) (lf 3277117) (lf 15637749897)) (node (lf 32439284424723) (lf 12839352759550854397980) (lf 3482023) (lf 32439284424723))) (node (node (lf 30238650343447) (lf 1745097) (lf 7315742797) (lf 126454441230366)) (node (lf 53328528777241) (lf 1695823) (lf 3383707) (lf 14630559834)) (node (lf 102266259734699) (lf 48934106488855) (lf 3195211) (lf 102266259734699)) (node (lf 11363716799950764785684) (lf 6375989279) (lf 3187075) (lf 11363716799950764785684)))) (node (node (node (lf 1630375) (lf 12416630964) (lf 860261) (lf 119856431841296)) (node (lf 50029859659787) (lf 14430101703) (lf 1666395641519685682) (lf 102266795671606)) (node (lf 1876149) (lf 5436465229) (lf 3260709) (lf 1876149)) (node (lf 1360112928808026126) (lf 6510288983) (lf 3244381) (lf 1360112928808026126))) (node (node (lf 43433863536651) (lf 103366643826858) (lf 1044962122311188646) (lf 786456)) (node (lf 1302559) (lf 1663051) (lf 1103514964915290292) (lf 12483076154)) (node (lf 15503581351) (lf 63228026216531) (lf 3309875) (lf 15503581351)) (node (lf 401453) (lf 121510733373595) (lf 3539303) (lf 401453))) (node (node (lf 114910844690577) (lf 21475328032) (lf 1630362445917470794) (lf 126454307012636)) (node (lf 18144022470681) (lf 5436448843) (lf 3195139) (lf 15369617486)) (node (lf 58827026571307) (lf 6241853525) (lf 3473729) (lf 58827026571307)) (node (lf 92484965266054652776169490) (lf 14832853149) (lf 3424627) (lf 92484965266054652776169490))) (node (node (lf 47830836371475) (lf 1876181) (lf 15906726061) (lf 12482723875)) (node (lf 53328528744465) (lf 43435743043599) (lf 3457297) (lf 827488)) (node (lf 4094009387) (lf 12617996333166656897094) (lf 3440975) (lf 4094009387)) (node (lf 16443154611) (lf 53332287299617) (lf 3383707) (lf 16443154611)))) (node (node (node (lf 2885804043) (lf 33539064487979) (lf 1908965) (lf 126453501706256)) (node (lf 85232590831888008332066826) (lf 5436416071) (lf 133605898215603) (lf 119858981978166)) (node (lf 56628003282983) (lf 53331750412305) (lf 3211559) (lf 56628003282983)) (node (lf 792729753094504590) (lf 6510288981) (lf 3473761) (lf 792729753094504590))) (node (node (lf 10671497359) (lf 1548349) (lf 860263) (lf 15704342552)) (node (lf 10551960966121102983182) (lf 50033081278475) (lf 25233883224) (lf 13825065027)) (node (lf 7046766601) (lf 102158438002440724053245970) (lf 3424567) (lf 7046766601)) (node (lf 97318524493969) (lf 120960977551514) (lf 3457387) (lf 97318524493969))) (node (node (lf 3422740499) (lf 581699) (lf 130307900334283) (lf 102265185058846)) (node (lf 18144022437905) (lf 7315529805) (lf 3293443) (lf 119861129461846)) (node (lf 58827831861259) (lf 14832804051) (lf 3178821) (lf 58827831861259)) (node (lf 133603213615283) (lf 6510338135) (lf 3342709) (lf 133603213615283))) (node (node (lf 14429708439) (lf 56630151028807) (lf 7047094321) (lf 14630469667)) (node (lf 88521357631633) (lf 12322848423588720623630) (lf 3277083) (lf 16241279072)) (node (lf 7315365933) (lf 119311441748167) (lf 3162451) (lf 7315365933)) (node (lf 1499191) (lf 12986944728738332016672) (lf 3506559) (lf 1499191))))) (node (node (node (node (lf 1368201) (lf 1396146124410372118) (lf 106994141370980030466244642) (lf 9663963152)) (node (lf 1269787) (lf 12027736550504451858498) (lf 1990771) (lf 100067235512366)) (node (lf 811043) (lf 113813078204559) (lf 3490079) (lf 16241279077)) (node (lf 15906250925) (lf 118761685926038) (lf 3490135) (lf 15906250925))) (node (node (lf 1155085) (lf 1414163272303001626) (lf 57731273252903) (lf 11677319192)) (node (lf 120409073901723) (lf 15638012103) (lf 2007157) (lf 128655075131446)) (node (lf 100617059377319) (lf 114912858316945) (lf 3359023) (lf 100617059377319)) (node (lf 96218677297294) (lf 51133398278219) (lf 3309923) (lf 96218677297294))) (node (node (lf 113811198713999) (lf 4094009373) (lf 860201) (lf 10469531676)) (node (lf 88521357582479) (lf 120410416455883) (lf 2007229) (lf 1876035)) (node (lf 15637815465) (lf 119861130461395) (lf 3391803) (lf 15637815465)) (node (lf 32439284441139) (lf 53332555816989) (lf 3375473) (lf 32439284441139))) (node (node (lf 46732801122323) (lf 630851) (lf 129758144315562) (lf 10603986974)) (node (lf 6509830175) (lf 14832771277) (lf 3482023) (lf 128657222615126)) (node (lf 129204361732267) (lf 1761367) (lf 3162439) (lf 129204361732267)) (node (lf 4094074931) (lf 6376087583) (lf 3473785) (lf 4094074931)))) (node (node (node (lf 1630351) (lf 101167352135830) (lf 133056612303075) (lf 9664225296)) (node (lf 32437673615379) (lf 127008023060679) (lf 63228563054643) (lf 11677728814)) (node (lf 1876137) (lf 113813011087502) (lf 3178789) (lf 1876137)) (node (lf 1360113478899417126) (lf 53332287348821) (lf 3473755) (lf 1360113478899417126))) (node (node (lf 43433863553039) (lf 103916399648923) (lf 1612345298024710182) (lf 13825064984)) (node (lf 1286173) (lf 14564270217) (lf 13724904574675183108148) (lf 117660227125306)) (node (lf 127005875314855) (lf 50033618231379) (lf 3506479) (lf 127005875314855)) (node (lf 3288719377) (lf 12765570287955624935450) (lf 3424615) (lf 3288719377))) (node (node (lf 113811198828687) (lf 12685107357) (lf 1925227) (lf 10469769244)) (node (lf 87971601760398) (lf 119860593524939) (lf 3129438) (lf 119860592590926)) (node (lf 8560118009301034123400) (lf 1744981) (lf 3350935) (lf 8560118009301034123400)) (node (lf 63225878470707) (lf 12839366271999003951132) (lf 3539313) (lf 63225878470707))) (node (node (lf 47830836387863) (lf 1876169) (lf 7315742765) (lf 128653464518686)) (node (lf 2214830097) (lf 44535523139599) (lf 3211529) (lf 15369715802)) (node (lf 128654538801323) (lf 52232641470487) (lf 3244363) (lf 128654538801323)) (node (lf 12416622771) (lf 53332555800657) (lf 3219847) (lf 12416622771)))) (node (node (node (lf 891803995751956616) (lf 12416630952) (lf 893029) (lf 9664462864)) (node (lf 50031738740763) (lf 15503843527) (lf 1666395090623021106) (lf 12214362166)) (node (lf 125356406571176) (lf 53331750412361) (lf 3309861) (lf 125356406571176)) (node (lf 97318524510375) (lf 53332287348761) (lf 3318163) (lf 97318524510375))) (node (node (lf 43433863667727) (lf 103366643826842) (lf 127558852591782) (lf 827416)) (node (lf 18144022421519) (lf 50033081294923) (lf 7852597337) (lf 15369453626)) (node (lf 15503646887) (lf 50033618214931) (lf 3391797) (lf 15503646887)) (node (lf 401449) (lf 120410684874907) (lf 3359083) (lf 401449))) (node (node (lf 7674566190327676371080) (lf 175925887369248) (lf 1630362445917470762) (lf 10603487262)) (node (lf 18144022470673) (lf 6241755211) (lf 3227907) (lf 126457662455886)) (node (lf 32438747488267) (lf 7852466261) (lf 3506497) (lf 32438747488267)) (node (lf 92487031319405306755432466) (lf 14832803997) (lf 3473779) (lf 92487031319405306755432466))) (node (node (lf 47832446984211) (lf 125358554317000) (lf 1067481769849749676) (lf 548899)) (node (lf 6509830169) (lf 52232104534031) (lf 3490065) (lf 1876064)) (node (lf 7315234859) (lf 12617996333166656897046) (lf 3457359) (lf 7315234859)) (node (lf 12685090997) (lf 12986944728738600517712) (lf 3408255) (lf 12685090997)))) (node (node (node (lf 5033287691) (lf 33539064487963) (lf 1941733) (lf 128652524994576)) (node (lf 85232590957988797898440714) (lf 5973286983) (lf 134156727894226) (lf 12214599734)) (node (lf 56628540153895) (lf 5436465169) (lf 3309863) (lf 56628540153895)) (node (lf 96768768688294) (lf 6510288969) (lf 3490145) (lf 96768768688294))) (node (node (lf 11745239183) (lf 4094124085) (lf 7047274537) (lf 16241279000)) (node (lf 10551960966121102950414) (lf 58829174300683) (lf 25233784920) (lf 14362001475)) (node (lf 11879653543) (lf 120410953392339) (lf 3473719) (lf 11879653543)) (node (lf 97318457409680) (lf 120410617757850) (lf 3539307) (lf 97318457409680))) (node (node (lf 5570224147) (lf 614467) (lf 130307900137643) (lf 10603749406)) (node (lf 2214846489) (lf 7315628109) (lf 3326211) (lf 14362083414)) (node (lf 90067113590792198824411146) (lf 16443416787) (lf 3195205) (lf 90067113590792198824411146)) (node (lf 133603213631667) (lf 6510338127) (lf 3252619) (lf 133603213631667))) (node (node (lf 118209782210711) (lf 56630687899719) (lf 202317388120144) (lf 786467)) (node (lf 10805805200) (lf 12322848423588720590862) (lf 3359007) (lf 15435874405)) (node (lf 11879686315) (lf 119311441748119) (lf 3293523) (lf 11879686315)) (node (lf 30239992635415) (lf 1859683) (lf 3539327) (lf 30239992635415))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3a385c3450705 0x11c2386c6170366 0x6c4304470f882e 0xf7c17d46098372) (w 0x41c21547118636 0xaa413b47138202 0xc3c18682c90e2b 0xc3c151830a8e2f)) (q (w 0x1c6e30484848e33 0x13fa2d5c5f50b55 0x1794295471d8bea 0x10f437c471f8b5e) (w 0x1c8e1d0863a8e43 0x2ea392c5f50aa1 0x139c2f34727812e 0x1be421485b10976))) (q (q (w 0x156627585588e53 0x1c8c37c472b84b2 0x1cb604382368e47 0x154c397c5e50bc5) (w 0x6e412c84bb0e63 0xe84311860101ce 0x17942e44733887a 0x12ec39ac4850bc6)) (q (w 0x1ccc30b87210372 0xc3439183110652 0x44005807d0872 0x126423182c904ee) (w 0xe3414a83830712 0x12c426184a70842 0x1cde0dc82588e67 0x199c19480df0c2e)))) (q (q (q (w 0x1ce6005807d061a 0x9da39dc0970d65 0xe8a39cc2c90e72 0x12641c1873d8552) (w 0x12c426184630612 0x1d0621087388e7f 0x1c843a1c4090861 0x2c1c447458876)) (q (w 0xab43a4c30d0e8f 0x18240c8474b8556 0xac02680410d1e 0x5443a083890e2e) (w 0x13b429384c308ca 0x178c27285530bc2 0x18d425387450982 0x1cfc21084b10e66))) (q (q (w 0x126439c838a8e83 0x178c27285530e82 0x108431a873f0982 0x1d1439984b1094e) (w 0x1d062fa85268e73 0x10f425c81910bc2 0x1a423a6c63b0c4e 0x178c0c884c1087a)) (q (w 0x154c27684e50a4e 0x1d3407b82590aa2 0xac02680410c12 0x182625384210e2e) (w 0x1a462f185e50b35 0x1d3e25e874d87fa 0x1d4607383e107f9 0x181421e81b90909))))) (q (q (q (q (w 0x166c2e487510cda 0x130621e84c08ea7 0x25c35c47558cda 0x21c11b84c10de2) (w 0x166427684ff0176 0x1d5407383e10ea2 0xca43a984e50bc6 0x1403e82b30622)) (q (w 0x126c304838900d6 0x1ce439984c7094e 0x9dc3a58431059a 0x1cfc21084b10592) (w 0xace261846502a2 0xe0c1c5800b0e2d 0x12c421082b30c13 0x1c5e2fe84ce8567))) (q (q (w 0x1ce6283873389d2 0x17cc267473f817e 0x17843aac4ed0e97 0x1d662fa85e08eaf) (w 0x108415984990c11 0x1cbc26042b38962 0x17d42f946098ea6 0xff43a9c4cf0b32)) (q (w 0x1d762d585e08eb7 0x1d7e21e84c10852 0x18722a2c5f50a89 0x139c2d84761864a) (w 0xaca3b2c42f0ec7 0x1d5c26042b3852a 0xaac006830c8ecf 0x1da614584390862)))) (q (q (q (w 0xf6c25387670dca 0xacc36f82cd0dba 0x130c23182c904ee 0x149a3b5c4210962) (w 0x1d6429c476d8e4a 0x1dbe1d086308eb3 0x1dae15986df0ed6 0xc3a3b8c76f0981)) (q (w 0x1d5c3b847738016 0x1dd616683b88ee3 0x1dc23bbc7570975 0x1b943ba86dd07b6) (w 0x1b7c3b584090932 0xace26284a70566 0xaac3b5c1430899 0xa4c21c84310612))) (q (q (w 0x10f425387768ee3 0x108437387710e12 0x1dc615986fb07b6 0xee23bbc73d0611) (w 0x1dc43798779868a 0x1dc615986e7098a 0x1c523bdc00b0619 0x1dfe186877d85c2)) (q (w 0x1e061c1838b0016 0x1b9c2588421052a 0x1c223c1c7710566 0x10e41c683250c12) (w 0x12c00683890c3e 0xb84186800b0082 0x1e162fa85c68c13 0xd1414a860905a5)))))) (q (q (q (q (q (w 0x1bec25387710f06 0x1dda304c2b30dce 0x126414983830f02 0xacc37386090816) (w 0x1d3a159c4b10842 0xca413b460981f2 0x187c3bbc3270ee3 0x108418483110c12)) (q (w 0x182430f4781894e 0xa8c13b83270f07 0xe5425384210622 0xbac13b478787ba) (w 0x14c38480270516 0x139c2f184f50982 0xff42cd859d09ca 0x129c21080f90372))) (q (q (w 0x19bc3a987508517 0xe54145861f008a 0x962145c02b07ba 0x1d2c27682eb8aa2) (w 0x19bc0d880e709eb 0x187c02380450d26 0x1e1c185828b064a 0x12c426284c30f02)) (q (w 0xacc37d83dd072a 0x129c2f084bc8517 0x1d2e14b87088d27 0x134c2d284070ebe) (w 0xc8c19082690aba 0x1b2c3428487094e 0x1d2a3a8c2790e06 0x166c27285e30982)))) (q (q (q (w 0xdd4197875107fa 0x129c34984ed0b02 0xacc37d83dd072a 0xa3413b469384f2) (w 0x4c067474b858e 0x34c073866f0ea3 0xc1c3a586f30d26 0xa2c37d84b10842)) (q (w 0x187c1928608860f 0xca43c146938082 0xc3418882e104ee 0xc1c25384210d26) (w 0xf741ca84b10516 0x1872145c2b30df6 0xe541ee875f0c12 0xc1c3908728860f))) (q (q (w 0xc2c1ff8311064e 0x3c13b82c908c6 0x108413c8297051a 0xa3626184b1094e) (w 0x1dc2183c4eb0a11 0x104187830d0592 0x15842ef85c28a13 0x13da238c26908e2)) (q (w 0x5ac0d344f78b42 0x63a349c1310c13 0x1cd426047298242 0x1cd621e81b9064a) (w 0x1cd23a5c1310421 0x1d3a39ac395094e 0xf7425387350ec2 0x118a39ac0f9072a))))) (q (q (q (q (w 0x130c16683b90932 0x1343494499898a 0xa3428487348d27 0x1aca39ac4210962) (w 0x21c04b81510472 0x1a3c07180bd0322 0xac025804d0cce 0x17242428311061a)) (q (w 0x13b427284ff0a4e 0x13fe0dc85e10bc6 0x18d2293c7410b8d 0x13fc26085c98736) (w 0x1d1437c86eb07c6 0x126426384a70e6a 0x77c11a4499851a 0xf741ca876689ff))) (q (q (w 0x129c24c86170c3a 0xa2c159828d0a12 0x113224cc4210962 0x10c421c81430ed2) (w 0x108414684990812 0x962145c2b30516 0x1d5c25e428d8362 0x14b42e685048567)) (q (w 0xf6c1ee86dc8933 0x1b7c1f186ea8a0b 0x25c05e45058a0a 0x178e3bf830e8a13) (w 0x4bc21b814b0419 0x1c6e21e871a8e6b 0x1d161ed83e10cc9 0x1d1437583e70ccd)))) (q (q (q (w 0x1d3e0ac81908e8b 0x1d7e07380e30c2d 0x1abc35983950eb5 0x1d9e09a84368ec3) (w 0xe223b4c07f01a1 0x1cb23b8c2a30552 0x15142a8472d847a 0x1df61ad877c8eff)) (q (w 0x8da3c0c1330865 0x13c0664783849e 0x167e2d0859e8f0f 0x15e22bbc5cd0aed) (w 0x1e2629785798b42 0x162a29ec4e50a79 0x1e2e2cc858b8bea 0x1aca3c6c5f10a8d))) (q (q (w 0x13842b2478f849e 0xc223c8c51904d2 0x17e426747938526 0xf4c16383bc8bf3) (w 0xf7c1f486de8f2b 0x1a341ee868e8f2f 0x1bdc1ed86ee8f33 0x1e762fa85388f37)) (q (w 0x1e86102879f8aa2 0x141c10284e90a81 0x16162f285848a83 0x140a2c0c5f50b01) (w 0x17342fd47a38a7a 0x14b60c984cf0a5a 0x15d2298c4eb0a61 0x4cc10945758b0a))))))) (q (q (q (q (q (q (w 0xf4e1e982768f4b 0x1e9e34f83950d35 0x68a274c4e90a0d 0x136c2994507809e) (w 0x45a26dc51503ae 0x157413447a98dc6 0x42427085188f57 0xfac1ee866689c3)) (q (w 0x1eb621084a08a33 0xf7435747af8836 0x5ac0cf47b18d66 0x1ed602780d08f67) (w 0x15ca3c6c78d0a75 0x16322b9c5990bea 0x16bc21647b78be2 0x4cc0d347b989ca))) (q (q (w 0x1ef619a86f08f77 0x133c12b87250be5 0x1efe21e842c8e4b 0x146436f83e10cc5) (w 0x1be41f0866c8a33 0x1f0e200866e8f83 0x100437d47c58ce2 0x1f141f086fd0f8f)) (q (w 0x19ac1f086f68f8b 0x64c24c80be8f93 0x17f62d085fc8933 0xcaa3e5c4e70b95) (w 0x16da3e6c26d04e2 0xa5c18647cf8bea 0x85c08682148fa3 0x85e0d78258842b)))) (q (q (q (w 0xb4a2eac5e50ba9 0x1e142db47d385c2 0x17462fa85d08b6f 0xb423c2c2950619) (w 0x1f561dd83bf05c6 0x1f5e34e81210de1 0x14ee2e985f10a75 0x8da3ecc5e1097d)) (q (w 0x89a3edc1ef03ee 0x1f7e12a87dd8efe 0x1baa3f0c0f70c61 0x13423f1c6d107ca) (w 0xc28787e58bda 0x5540ad87e78212 0x1974022860c82ab 0xe8425e415b8d5a))) (q (q (w 0x1fae2f885d28fd3 0x16b23f6c53b0405 0x125c21785d30be2 0x95a1b7c36f06e6) (w 0xa1b9c1910eda 0x80a268c4d309a2 0x17840e284ed0a72 0x13b6009830c89a7)) (q (w 0x12fa29cc78d040d 0x5c22e9c2050eb2 0x17c4294475982fe 0x1dfc114476d8a8e) (w 0x1b6a3f8c2550fdf 0x1a623f9c6fd07be 0x1b3a3fac69f07be 0x1f8e3f183db07be))))) (q (q (q (q (w 0x8aa1c2c2790709 0x13ac2a547f7839e 0x152e090842e89d7 0x14fa206c41b0819) (w 0xb34187453f89ce 0x1b441ee86cc8ff3 0x1e5c28282cd0ff7 0xc940d984848ffb)) (q (w 0x200621e84be8fff 0x1982273c4e70aa9 0x199a401c3df07c2 0xfb640186d107da) (w 0x69a401c745059a 0x90c3ef480582a2 0x201e0b581a28fbf 0x802273c4e70b95))) (q (q (w 0x73c3ef45cb8f1a 0x188c1f086349013 0x1a7c1f0865a9017 0x203e0e78496901b) (w 0xee41e9c3d107a5 0x1fee3cb87fa9023 0x204e12a879f0405 0x196634783e10cb1)) (q (w 0x205637d83e10cdd 0x15242dec5cd0b79 0x68a2a4c7f708b6 0x68a2e6c181030a) (w 0x14fc2d84817827e 0x89a29fc42f0402 0x56422c45b1839e 0x206e2f885b89033)))) (q (q (q (w 0x64240ec4eb0449 0x6cc3ff85278a4e 0x208602587e2903f 0x208e37c83df0dad) (w 0x15f62ae85ed0af9 0x342412c43b097d 0x10ba413c04b0022 0x16e42d7845b05e6)) (q (w 0x14a429584e309ca 0x6562008159032a 0xc3a179c5e50b5d 0x541c544e38526) (w 0xd8c13b44e58022 0xb9c3b883870a57 0x16e6027830a8b5f 0xeea414c2a5070d))) (q (q (w 0x4440e1482b85c6 0x1df63be8388905b 0xe2a2a4c4010a91 0x714109482f852a) (w 0x20ce08582189063 0x6fa41ac39b0979 0x8ea0dfc1c10216 0x1e3410141c1838a)) (q (w 0x20de25384ba8f1b 0x120a41cc5bd08b1 0x13c18745278a4e 0x1fdc0e7878c9077) (w 0xc3f2855c8f1b 0x7343f3455d84d2 0xffc25047e5838e 0x20fe0ef8212907b)))))) (q (q (q (q (q (w 0x8ea3b6c76d0fed 0x1e44084484183be 0x102e20d840a8f23 0x210e36c83df0df5) (w 0x211634583df0d1d 0xe1a423c32507f9 0x1f7412b4849868a 0xb3418447dd8486)) (q (w 0x20a6414838a9097 0x1e7e101879f04b1 0x2136343802d0c15 0xefa26dc4db0211) (w 0x1bc05d482b9056 0x77c252484f87d6 0x14062f8850090a3 0x17da429c75307f1))) (q (q (w 0xaf42ae48558f6e 0xa8c21b4857856e 0x126c25a48598556 0x88c24b485b83ea) (w 0x14042c6422388b6 0xcdc197855c8a03 0xaec04583ae8b1b 0x1cce399859090bb)) (q (w 0x12fa42fc0890175 0x1d3621e83a10e9a 0x35e30080d70c41 0x69a430c2930715) (w 0x1e2c1fc4817902e 0x153c2b84863875a 0x15c600182c509be 0xb24239c47308c5)))) (q (q (q (w 0x1d5e3ab84be8593 0x77c2504865887a 0x21a603d80d090cf 0xbea435c0a30199) (w 0x80a436c3fd0ae6 0xc6c23f486f8f46 0x21ce18b83fc90e3 0x17d42cc831b07f9)) (q (w 0x161a2f9c4cf0be6 0xde42fac4cf0bfa 0x21d639c87268bfb 0x189a2fbc5f7099d) (w 0x159413448778742 0x21e607b86268acb 0x21ee21880150865 0x32a2fdc5fb099d))) (q (q (w 0x16842c3487d81a6 0x17f603c85fc8b0f 0x133c11584eb0bfd 0x150e2ad85428457) (w 0x156e26782030bfe 0x4c1c3487f80e2 0x3c18448818706 0x1d4c1fb48838616)) (q (w 0x20bc14a8772910b 0x22262f885f6910f 0x222e00a80130421 0x120a446c43d08fd) (w 0x44107488f8636 0x1e405d4891841a 0x225601e80ce9127 0x10a23ecc5810fb1))))) (q (q (q (q (w 0x5141084897887a 0x226e00982129133 0x9a244ec12f0865 0xa5c21c45618ac2) (w 0x10c43b58438913f 0x151e44485468ed7 0x25c1d748898452 0x158e2b182689143)) (q (w 0x9a20bdc17b08e1 0x16842c8457d8afa 0x168603c82028b23 0x89a451c2cf08c5) (w 0x21541d645478a8e 0xa0417d4855899e 0x229e1498382914b 0x11da25ac4210969))) (q (q (w 0x10742254477883e 0x112620e84488897 0x1d12226c41d0899 0x108442d48219042) (w 0x586081816090b7 0xa1a257c419095d 0x97c162428784ba 0xb0e12f82c2858b)) (q (w 0x75a0b1c10302c5 0x4140ea41d7820a 0x48e080812283ab 0xcf219dc2610675) (w 0x40c0af433d84c2 0x496080812482bf 0xa0a142c25d0509 0x41c202428384ba)))) (q (q (q (w 0x100e0838402880b 0x1c9a203c107080d 0x97c2b8472787ce 0x55608181548ae3) (w 0x21b242bc25f10ad 0x9842c6486d87be 0x218e1ed88628b1b 0xa26ec4dd0005)) (q (w 0x135400144df89be 0x135e26b800289ab 0x422001c4d90005 0x144408444d98a1e) (w 0x144628981088a1f 0x422289c5150211 0x14dc0f641098a2e 0x9a62af826883db))) (q (q (w 0x7b2267c5ff099d 0x179427c41ed8be2 0x14562f685a489f3 0x146a28bc5ed0acd) (w 0x17bc2b6451b8bda 0x13562f784d48a6f 0x9a2287c5ef0a1d 0x177c26b42698bde)) (q (w 0x14462ef851089af 0xa2afc5df0ac1 0x171428940038b8a 0x15862cb857e8a27) (w 0x158a26ec59709b9 0x153c29045638b2e 0x137e2a784de8a43 0x100a202c2630809)))))))) (q (q (q (q (q (q (q (w 0x98c203440384c6 0x10162098404880f 0x101a201c4130805 0x106c20744078826) (w 0x153e1af885a881f 0x17f22b3c3eb1125 0x1ec43b0456d87d6 0xe641c885628aff)) (q (w 0x169615d88a48b2f 0x9522e2c5430405 0x6040b745df8486 0x17b63aa85508bcb) (w 0x129229ac4dd0a69 0xc3a1afc4a106be 0x137c2d445ef852e 0x96439884be8be3))) (q (q (w 0x17fe39c80ba8bfb 0xeea39cc1c51079 0xe2a3b0c087065a 0x156412a483d8532) (w 0x224e2c885b290b7 0x332452c5ed04a9 0x1c41bb48a98096 0x22b603e80ce9157)) (q (w 0xa12457c07b019d 0xe1a458c4df0ad6 0x139c24248b3865a 0x3c1c544e784b2) (w 0xcf62be833c916b 0x9da2bec31b1109 0x9521ecc3d707b2 0xd2c1c1488581ee)))) (q (q (q (w 0x22e614382fa916f 0x127a45dc40908c5 0x95245ec4b10682 0xb5c17d48bf847a) (w 0xb9416848c185b6 0x231601e80cc9187 0xf362af85950799 0x124c24880650675)) (q (w 0x1656040883c80cb 0x11fc24282df02f5 0xb5c22a417b887a 0xd14440483d85be) (w 0x12d60fa84b4918f 0x232621c82a70865 0x8da265c4cb046d 0xa641c448cb814a))) (q (q (w 0x8e40f881e2919b 0x77425048cf8476 0xa041ba48d18966 0x22ce03588b291a7) (w 0xef246ac2b50779 0x77c10642d185a2 0x1444291816091af 0x148e03e88cc82c3)) (q (w 0xfea46cc07d0711 0x236e18d87538ea6 0xfea46ec1d30929 0x7bc0f248df8636) (w 0x4dc470c2130422 0xb9c38a48e380f6 0xb2c239471586c6 0x23960f1823488e7))))) (q (q (q (q (w 0x239e2fc85d50921 0x234a474c43b0861 0x9da2fac5f5066a 0x77c11b48d385ce) (w 0x23b61a3849e91d7 0x332477c1df1121 0x10c2478c04501fa 0x60c0b648f38526)) (q (w 0x1d2614a874891eb 0x1d22455c3971155 0xa141ba48f78622 0x23ee2a784cc91f3) (w 0x200247ec3030771 0x9a42b448ff8bc2 0x6d40db84e09203 0x110c08f842a9207))) (q (q (w 0x110e03c80be823f 0x14aa482c04b01a1 0x1cac2d142e385c6 0x241e03c87268a57) (w 0x752484c2b5061d 0x57422d41d58a66 0x242e09b889e8a67 0x243609b8297086d)) (q (w 0x1e12487c35b0695 0xab43b547858082 0x441c449118862 0x245617482769227) (w 0xff425f847d04b1 0x1d542cf872f0aa2 0x1a3c48bc7170bf2 0xdda43bc68f10ee)))) (q (q (q (w 0x21e443b4919866a 0xcd41ba48778d1e 0x246e144870a90f3 0x113248ec15108ad) (w 0x12fa48fc2ad028e 0x11142424921888e 0x10243b549238646 0x69409a840a8ed7)) (q (w 0x1f434d492582d6 0x1a7c40683dd01a2 0x24a603e80d0924f 0x1aa2495c2950711) (w 0xcb41ff8489093e 0x13041ba8429094e 0x1a6c1ee87a7087a 0x9e414b82950d4a))) (q (q (w 0x15442d58581061a 0x122634f85530e5e 0x6a40d881a50d0d 0x33402a80fe8d53) (w 0x10dc352492d814e 0x121421d843d125f 0x1e9c1fe859d0f96 0x24c634d869f07ba)) (q (w 0x1a62499c3a10c51 0x3cc31449358636 0x24e61218724926f 0x121438d843b125d) (w 0x3cc12c85550f96 0x18a434c860b063e 0x12c01e800d001e 0x1a1a497c1b10312)))))) (q (q (q (q (q (w 0x692497c92f0092 0x6bc343893b8022 0x13bc00c493d8352 0xd4c09e82db04d2) (w 0x2141fe83f90542 0x167c1bb84bf097a 0x155c2c0872f09f2 0x1a5c12c85510aa6)) (q (w 0xe5c07b83dd0d42 0x1f4035869f0d36 0xc3c34c40198c52 0xb4a042c2b50576) (w 0x4f6186830f064e 0x1aa2150c3c70d3d 0x6600c892f0022 0x8a4277c1510345))) (q (q (w 0x21c27581b10d0e 0x190c34a82430352 0x24bc00c80cf01fa 0xe841fe44f98c16) (w 0xc6c24486988b03 0x160418882550913 0x90c069869f0c52 0x33c07e86430d2a)) (q (w 0x168c305892f0032 0xc3a27cc0a709f2 0x24fe4178295076e 0x13e43fa83dd0d36) (w 0x13e649780190d3e 0xa541c4835b0bc5 0x201c3434941905e 0x4f60d4813d0362)))) (q (q (q (w 0x24bc09e80150d51 0x1aa649786a8827b 0x162c3538085075d 0x16040d1859902d6) (w 0x540d8831b0d0e 0x21c056813d0d32 0xa840d4862901a6 0xf6c35480fd0c86)) (q (w 0x33c34f84f90d3a 0x216305892f0032 0xc6c1d6878b0b01 0x25041c38699065a) (w 0x1a8c1c683970d36 0x34c34f8629010e 0x33c07e86430542 0x2b6305892f0032))) (q (q (w 0x158c16a82d90905 0xd4c49189210212 0x96c1228247097a 0xebc35086730d2e) (w 0x162c3e5872f10c6 0x16642ce859b0ab2 0xa8405683f90b46 0x21407e8643010e)) (q (w 0x33c069860b0d3e 0x1222056c92f0032 0x155c2cf85810622 0x29c34a824304ae) (w 0x190c31480ad0d3a 0x182c34f808501fa 0x24bc00c80cf01a6 0xf744a0869a810b))))) (q (q (q (q (w 0x1a7c04280ad8fea 0x6649786a30032 0x21649786a30159 0x6e4056c52b108d) (w 0x21400c86290742 0x24f405640858186 0x1a6c1cb83dd0032 0x214067862900fa)) (q (w 0x6449b869f125e 0xc4418689348033 0x24bc00c80d10026 0x33406986a91262) (w 0x34403e80130022 0x6634f892f0032 0x216047809309bd 0x2b60d581ad0211))) (q (q (w 0x4f611c81f10475 0x127a0d5c0a50471 0x6920d6c36506b6 0x1bc31441f1807e) (w 0xa860b5823884b7 0x2422244c4090359 0x7c2b844f98056 0x6943ac81a68a57)) (q (w 0x15c609584328aaf 0xb3a2c0c04f0619 0xb3e234846505ca 0x692004c00900ad) (w 0x10f42fe4057808e 0x1d7421642e58362 0xab413b442d897e 0x1226204848910f6)))) (q (q (q (w 0x1962095c12b033d 0x5440ac858b834e 0x20bc035800b0f1a 0xfb41db808709ca) (w 0x200c40a85190e8a 0xb94118858a8b37 0x1f242f18365099a 0x20022c5c38d07da)) (q (w 0x11ac22a85bb0e5e 0xa54417800b0b16 0x29432080ed09ca 0xe34200859b0cba) (w 0x20541db83b5056a 0x1d141f6880b1006 0x17121dac3e10a32 0x1fa441785eb00d6))) (q (q (w 0x129424f81c5094e 0x108c20583b50ce2 0xfb440583b71006 0xed61f085190e8a) (w 0xd9425f84d30945 0x10dc2f1840f0876 0x1ac272800b0872 0xed433688610526)) (q (w 0x14643e48803076e 0xe341f0874507da 0x119c0a8881e876b 0x9dc207843b05d2) (w 0x10e421b86050cb2 0x1341a2833f0ee2 0x221c005800d0082 0x1e4c149830f0056))))))) (q (q (q (q (q (q (w 0x1d141f685190f92 0x1dc448a44d387c2 0x220a2c5c84b08c6 0x20bc19f83890e7a) (w 0x14641f68745052a 0x1676418880c8b37 0x16722d1c23d04ad 0x17440c984970242)) (q (w 0x16762e785c70a62 0x16be1c585af11f9 0xcfc1dc83631101 0x1f2428c874504ee) (w 0xed4040880c8b77 0xc0c1c187150776 0x199c1f685af0b76 0x14643e48277067e))) (q (q (w 0xfb419383290e8a 0x16ee1e983ba8b5f 0x171613b83630775 0x20342e8c0810a31) (w 0x16bc3c285188bfb 0xed42fe45af87da 0xa5428c83830716 0x221c28c43b58776)) (q (w 0x2c2cd45fd87da 0x1c541c1459b861e 0x78a338c7751096 0x14442b7468783ea) (w 0x116c2db84848adf 0x14641da83b88b6f 0x1cda1dac74507da 0x6e424285cf0ab2)))) (q (q (q (w 0xc9421e80f90d53 0x16be2d786050cce 0xf4439ec00b0bc5 0x1f2443088a7076a) (w 0x16bc33682930cce 0xed63a2851907da 0x1f24401840f1221 0xfb42d7866d0526)) (q (w 0x134c3a28519068a 0xed42d7866d0cce 0x19b4149859a87a3 0x134e28c83ed0b5e) (w 0x103c13b80111191 0xe242698803058e 0xed41a2833f07a2 0x19b414987450f92))) (q (q (w 0xed628c83ed0b5e 0x10e421d81190ba5 0x178441243d18862 0x80c272879d086e) (w 0xf4420784a3038a 0xe34035867106ca 0xa4c45385d1101a 0x146443087c90e8a)) (q (w 0xa4c453873d07da 0xfb428c88610f92 0x8c423b84cc87a3 0xeec00581a702ca) (w 0x4840e786590d66 0xf443e082050406 0x1744406806b0ce2 0xfb42fe82c70716))))) (q (q (q (q (w 0xed41f087c90e8a 0x14641c1836506c6 0xe343ce88fe86c7 0x81408c836289a7) (w 0x1744406806b09a6 0xf8437e83830716 0xf443e08519076a 0xe0c1f6838b0e7a)) (q (w 0x1cf21b1c7c90a32 0xe2c2058363035a 0x14643e486710706 0xa541e8874507da) (w 0x168a0d6c51907da 0xd8e0d282370352 0x1bf4196859d0e35 0x6b43a28519068a))) (q (q (w 0xed41f0870d0cb2 0x108c206858b0f8a 0xc44015837f068a 0x1041db8309001a) (w 0x1d1419f85e3009a 0x6b428c837d0f92 0x14c40c843d187da 0x121423385cf02a2)) (q (w 0x10dc21c843b081e 0x196438683d10df2 0x134006804105d2 0xac18882a904ee) (w 0x1f241db85e30612 0xd141da83e107da 0x14641be8745067e 0x200c1de42e9835a)))) (q (q (q (w 0x3421c43d18e8a 0xcfc1f687c90bc6 0x6b428c837d0e8a 0x1f2402685e289a7) (w 0xdf43a2833f07da 0xb922c5c1ad0a32 0x10430b880b01ba 0x162c32c838d07da)) (q (w 0xf8420784d30f82 0x1d140d68345076a 0x178c17483d10a32 0x1d1419f83ed0f92) (w 0xba60d6851906fa 0xba428c87730711 0x14641f6829507da 0xcb43f6849687a3))) (q (q (w 0x1744406806b0dfa 0x21643e087c50712 0xb1c13b82891226 0xba41f687c9067e) (w 0x6b41a283b507c2 0xf4440185190e8a 0x16fc2ac836289a7 0x5440c0845b02de)) (q (w 0x73c359823b046e 0x3743e284d3038a 0xca442c86170f82 0xedc15a83450dfa) (w 0x202c4898803102a 0xe242e8880d0016 0xcfc16382770512 0xed41f087c9035a)))))) (q (q (q (q (q (w 0x1d141e882e90a32 0xfb4174874907da 0x220c1f642e98a32 0x1d140d682e90766) (w 0xecc005871886c7 0xb9c13b877107da 0xd8c3e4833f05d2 0x6b628c8745035a)) (q (w 0x6b2173c82b0b89 0xedc27242e98092 0x1f406880a70aae 0x6b43f187fb0596) (w 0x1f8c37b881086c7 0x90c3f782568767 0x6940d381a902a2 0x6a43ee43b581a6))) (q (q (w 0x172c3fb43d181a6 0x73c1e881a302a2 0x46409887f507db 0xd143f983b509a7) (w 0x193c03e80cf0766 0x21c05380a30d66 0x6b417487e30ff6 0xba43fd83631252)) (q (w 0xba44944363835a 0x33a1d9c1ad0ff6 0x193c03e84e5076a 0x21c05380a30d66) (w 0xd8c13b833f0766 0xba43f187fb0dee 0x134c00b4363835a 0xe241a282af0fe6)))) (q (q (q (w 0x1f414880cf0716 0x29c05186b30c9e 0xba43f187fb010e 0x1fda148c363035a) (w 0xabe0e783d109de 0x8ec11e81c51025 0xa4449443638472 0xa4617481ad0ff6)) (q (w 0x4c186878f1259 0x1e741028119034a 0x9540e28551046e 0x34403580d31026) (w 0xba414886b3014e 0x1ec00c43b3835a 0xba405380d10766 0x6b21d9c1ad0d66))) (q (q (w 0x14144a084d380fa 0xa4417486f70766 0x1f437b89408767 0x13be0d6829105d2) (w 0x69400c81a90f3d 0x1ac0e2882700f6 0x141405380d1046e 0x6b41d9823d09de)) (q (w 0x34c359829105d2 0x13be48783888767 0x334053807d0a09 0x146635981ad019e) (w 0x234a1d9c2e90766 0x162e1df83bd06ba 0x1ff42ab42a38546 0x1f400980111076))))) (q (q (q (q (w 0x42c0b8459b835a 0xa44174859a8b3b 0x14e22d1c3b30436 0x73c20082af06de) (w 0x127c0fa81e0855f 0xabc37e836f894a 0x1bec20584e50dbe 0x1a7c41d82cd076e)) (q (w 0x4d409880150df2 0x28c32783b50232 0x168c06880cf010e 0x86c14882e9035a) (w 0x1f4c18642af8766 0xc322d1c83b0a73 0x20bc41d85af8efa 0x1bdc0d685bf852a))) (q (q (w 0xabc282829105d2 0x90c3d08254855f 0x86c2cd82ae8b8b 0xa4617482910766) (w 0xabe3fd88ad0359 0x1292174c1ad0092 0x73c37e83b3868a 0x7d425245cf838a)) (q (w 0x12920fac345093e 0x7d61a281f503c2 0x13941a283ed0fe5 0x21c17483b50232) (w 0x28c32480a70d5a 0xf74366807d01a2 0xf7c0d687e30092 0x4c41da43ed8522)))) (q (q (q (w 0x28c06286ad0c92 0xf7c0d68087014e 0x1fd417487e30522 0x1243b442e987da) (w 0x6b41f687f505d2 0xa441ee83df0d9a 0xfb6099821085d3 0x6b4174804f10d1)) (q (w 0x116c21284848ba3 0x1e743e787cb040a 0x21642a885550dca 0x1b9c309832b0e6e) (w 0xc440d4805502a2 0x69c15a82cd058e 0x249c41d830d034a 0x174403e80130022))) (q (q (w 0x33406880d300d6 0x6b4027829107ba 0x152437445d185d2 0x5c408881e1094a) (w 0x5c6373869b02a2 0x7140e784a50dd1 0x102c0b881a307a2 0x1b9415a82cd076e)) (q (w 0x5409a869b1076 0x1ec432583b50262 0x28c043829107ba 0x1744053859b019e) (w 0x5c60d682e9009e 0xa5441783b71075 0x1744053859b02e2 0x5c60d682e9009e))))))))) (q (q (q (q (q (q (q (q (w 0xed6027807d0b7d 0xba40b886ef0dba 0x6b414883dd07b6 0x1f441080ce82e3) (w 0x101a148c505035a 0x55c02e81cf0be2 0x814100842f02b2 0x1d043ce85ab031e)) (q (w 0xba609082590aa2 0x95a1e8c0eb0b89 0xe22077c24301de 0xf6e14a882f06b6) (w 0xba60d780f305d1 0x11418782b50b6d 0x116a2a4c311035a 0x1d043e7819109f2))) (q (q (w 0x185c07982590aa2 0x10dc1ff843b0a92 0x5c434781b10872 0xb3402585ee89f3) (w 0xa5c27c4549835a 0x18d414885490df6 0x1a3c08c81210df2 0x22a40d644f982e2)) (q (w 0x16de02588ae8b37 0xc1428c45bf835a 0x56435980a70b16 0x13e442c85490df6) (w 0x46437b8291035a 0x16fc34f81210df2 0x1f42182c1710d1e 0x48437c83050096)))) (q (q (q (w 0x1a7c0b8868f035a 0xf4431a43058b7e 0x193c02580cf00d6 0x6b405380a30d66) (w 0xc142df869f0522 0xd840fd8068860b 0x7ee182859a80d3 0x8a4056815709b9)) (q (w 0x71c2ac84eb04a6 0x10bc29f85b5039a 0x172c11340ad8242 0x48405683ff0b9e) (w 0xe2c13c82991046 0x1a3c33f86f50d86 0xc163fa87fb02e2 0x7140e782130fe9))) (q (q (w 0x15442a2822706c3 0x6bc1a280ef0fe6 0x3c12186170716 0x1acc327803d001a) (w 0x21c05380a30192 0x1fec0b8868f035a 0xf4403e80ca87a3 0x6b40fd87fb055e)) (q (w 0x1db40c841fb8522 0x11a447a8462855f 0x1ffa27cc3ff07a3 0x10dc2eb843b0f96) (w 0x11a41ff840d092e 0x1a2c0a881591086 0x14663f983df02e2 0x6428c81af055d))))) (q (q (q (q (w 0xd143f9836111c2 0x18441c5832d076e 0x1ab401e800d001e 0x6b404380a70192) (w 0xf74366802b0522 0x7ec1ef81710d16 0x32406581ac8193 0xa4c21c40c98016)) (q (w 0x90c1ea864a855f 0xb34373815906e6 0xd860d783bf0776 0x3260d6804b0191) (w 0x9e414c80ad1045 0xd140fa838b07fe 0x90c3fa88090fe6 0x32406781ac815b))) (q (q (w 0x56412187f08a33 0x21c05387b10a7f 0x1a340d680cd035a 0xb3437380ed02e2) (w 0xf743fd8291061e 0x192a2a4c0c903f6 0x4c318854910d6 0xf740648291035a)) (q (w 0xa8c18540c983f6 0x32428c41fb861e 0xa4614782768193 0x6b428c807d0191) (w 0xa8e0d8818e8193 0x146610981c50fbd 0x15260b881b10d1d 0x25022c5c11d0fcd)))) (q (q (q (w 0x3240d680c30f36 0x16d60d9860c8b37 0x6b4061893f0b35 0x11ac23340c38192) (w 0x7060a881c08b37 0x16fe12e89010505 0x125207fc0af01fd 0x14c40c745c58fd6)) (q (w 0x173e0e782008b97 0x30c0d684d301a1 0x107447987008187 0x34c1b144d38836) (w 0x138c2d7886086c7 0xdf42f145af8526 0x104c3f3435b86b6 0xf7c37b437d84c6))) (q (q (w 0xa9c1c445d18daa 0xd1418242a7855a 0x151411381cf0fe6 0x34c12182570aa2) (w 0x29c35980870192 0x6b43f180a30c9e 0x30c068854903fa 0x206c2d64305835a)) (q (w 0xbe417b842f08b6 0xd143f981950802 0x21143f1811909ca 0x34c28c419582e2) (w 0x5c41e842f78192 0x4dc2728345081a 0xbe63f186b305ee 0xbe442181590329)))))) (q (q (q (q (q (w 0x4dc2728823076e 0x193c18287f505ee 0x5c442286b30da2 0x34405180a7010e) (w 0x65606187e3035a 0x324069853f1085 0x5c41e88171108a 0x4dc2728345081a)) (q (w 0x1f8c1ef86ad05ee 0x21c17b84e5076e 0xf7c32480a70d5a 0x1f8c06880a3032a) (w 0x2b217bc1ad0186 0x21143f180c901a6 0x1ab432482f702e2 0xf7c36986bd0cf2))) (q (q (w 0x21c05380a3032a 0x30c3f181ad01a2 0xb92056c1ad00fa 0x34c0078389071a) (w 0x31c4118171108a 0x30e05680c9035a 0x656006800f0871 0xe2c1c3828f05cd)) (q (w 0x10dc15383a285cf 0x2334007800d067e 0x1f8c06285d105ce 0x6b405680c70186) (w 0x6b4056804b0192 0x2b40b88798815b 0x3162cd84828187 0x2ca063c1e70f21)))) (q (q (q (w 0x9c1b084cd00d2 0x14c05183d508d6 0x206c27b864b08b2 0x14a4297823d0486) (w 0x1b9c0ac819106e6 0x9e06982b5059a 0x14e05183d50779 0x5643e580c50dcd)) (q (w 0x3bc1b9855502a2 0x9c029864b0486 0x32406981ad0f62 0xf7405685050ff6) (w 0x9e19280c30366 0x1e740c881c10405 0x1a612c85510e82 0x324069807b0d36))) (q (q (w 0x34403580c30366 0x2b428281ad014e 0x6b402583dd004e 0x120a013c0ad0ff6) (w 0xc2c059c46b0622 0x1f2c37387fd08ce 0xdcc2aa815102b2 0x324069824304ae)) (q (w 0x30c0d880ad0ff6 0x1fec3fe81fa818b 0x6b405386e301df 0x1a20e0c0ad0a0a) (w 0x1ec34d40698362 0x3440358069054f 0x192c06286af014e 0x9c309804501fa))))) (q (q (q (q (w 0x1fec06480d3035a 0xf7406180ad0a0a 0x1a60538868804f 0x31611b81c50f3d) (w 0x34c034869b0bca 0x1a605380d100d6 0x29c068806b0f3d 0x1a411d81c5054e)) (q (w 0x5c405380d101a6 0xac1ee81c10192 0x2b428281ad004e 0x119c059888280d3) (w 0x56437380b38ffa 0x15143e5822902a2 0x90c12b85510aaa 0x34c04380a30c96))) (q (q (w 0x1a43d885050ff6 0x32406183dd0362 0x14120e0c0ad035a 0x1b92077c0ad01de) (w 0xffc212843b086a 0x63c22d84850232 0x15543a087cf0f96 0xc4418182590aa2)) (q (w 0x3bc373815901a6 0x1b8c013802b0382 0xf740d880690f62 0x1fec15a80c90186) (w 0x1f4437242a7815a 0x3f4318861305d2 0x1afc33d82430c96 0xb9e434869b04f2)))) (q (q (q (w 0x1840e3846f06f9 0x116422d811b0036 0x1f3c0c78229044a 0x95c2a887410a8a) (w 0xc34434869b05ce 0x34c0fd82b5054e 0x56433d85050ff6 0xac0e080ef0dce)) (q (w 0x1a43d886e3004e 0x32406183dd0362 0x3fa013c0ad035a 0x13f401c809d00a2) (w 0x18426a800309e2 0xe611482250036 0x152406480d304b1 0x129c41a4051804e))) (q (q (w 0x1cbc22c846b099a 0x1442a885530f9e 0xad416686fb02b2 0x193c1ea80530c6a) (w 0x14143fd81ad0486 0x2b401386df0186 0xe40c84051847a 0x14141d28797016a)) (q (w 0x19fc36180c3015a 0x15442a28741035a 0x34c013854904ae 0x1bea01cc0510192) (w 0xe40a881590166 0x34c12b85550f96 0x30c05687fb0192 0xe602880270a92))))))) (q (q (q (q (q (q (w 0xd22028c07b0421 0x209c028405386ba 0x1ec40d680a70ff6 0x1a605685050072) (w 0x29c3fd82091209 0x2760568505035a 0xdcc01580ef02dd 0x8ec11e81510302)) (q (w 0x5c4034809d046e 0x1bdc06180c901a6 0x6b405380270a92 0x2b428280390f62) (w 0x6b402587fa80d3 0x179411d409d815a 0x8b41b140b3814e 0x1a7c06481710166))) (q (q (w 0x9c37b80ef00d2 0x29c04e80d100d6 0x14140d680390f62 0x34403580c5015a) (w 0x29c034869f013a 0x9c2a480390f62 0x141406480d3035a 0x48437c4027815a)) (q (w 0x69c11982128073 0x27618d861080d3 0xbf201cc0390d3d 0x207426740ad8636) (w 0x57c26e85248167 0x31602480ce8187 0x3260d1800d033d 0x10e2077c66b022d)))) (q (q (q (w 0x102421940ff8812 0x5c60fb823482bf 0x5060a28141033d 0x11920d6c24d11c9) (w 0x173411c41c188ea 0x7bc0b841f782ca 0x8261d0862082e3 0x1d32112c3a10c65)) (q (w 0x191207ac0f5064a 0x1012114c6b3078e 0xaec17d42a78b52 0x1f402480d085cf) (w 0xbde098821285d3 0x22d217cc1710431 0x8e2181c00f09de 0x10043524305814e))) (q (q (w 0xaf415b858c86c3 0xb3e0b582ce856f 0x6921b1c011019d 0xe8e0ca8373826a) (w 0x24ea21ac12903e1 0xe8431144678016 0x13be21e848088eb 0x15d417d44f78362)) (q (w 0x93c0d544fd86ea 0x141628b84d88357 0xeba28cc0f70c45 0x56422b45298576) (w 0x190407686228a5f 0xab415287428a7f 0x15162ee84ae855b 0x13d22a4c2cd0615))))) (q (q (q (q (w 0x1d942fd455581ee 0xe6c31545758802 0x16b6155844c8b37 0x1b7a2e4c3950b91) (w 0x8322e6c5c90ede 0xac0ce41e583ca 0x1c4311419d82a2 0x51c0a181a48ba3)) (q (w 0x9ac16987188ba7 0x181407c866684d7 0x96c34d45d78ebe 0x17961f388a084b7) (w 0xbda2f7c3e31231 0xf9442e42f78102 0x16961f285a48be3 0x110a284c3e70a11))) (q (q (w 0xf8438b43eb87d6 0xdf6083837c8887 0x17d219ec2610679 0x40c06145f587ca) (w 0x162e080858a8187 0x22aa1f4c3e909f9 0xf8c43c43dd87ba 0x2b61ef80ac89fb)) (q (w 0x15f22fec3df11bd 0x13c2d1457d87be 0x60e0c184768b47 0x13ce26b84f30075) (w 0x2382325c00b1169 0xf041dd46598262 0x1a2e200842a8ce3 0x6920fdc2cd03f5)))) (q (q (q (w 0x842347c02b0232 0x2324226470d8016 0x11c186471b8866 0x5b60b684648e6f) (w 0x1b42028c13100a1 0x13b239ec617063e 0x10f43844741809a 0x1bac2f786de8e87)) (q (w 0xaec22d47458dfa 0x1d760b580c88eb3 0x45a248c3350921 0x76408b475f8836) (w 0x1536289854c8ecb 0x127a3b6c43d0975 0x2941de476f868a 0x4b43b2820e8ee3))) (q (q (w 0x240c2b247758022 0x1e2e02681a68efb 0x1c3210cc1d90431 0xad41df470d801a) (w 0x836099820c8f1b 0x1d92338c32d0ce1 0x83e1078211025e 0x80a3c7c2cd1105)) (q (w 0x5043af4791839e 0x4c107414182e2 0x4bc21984390296 0x1c5c2bc8300841f) (w 0x1e5e36a81168f27 0x193238fc71f0855 0x100437847998112 0x1b4415d86ea8f37)))))) (q (q (q (q (q (w 0x1e6604b87988f3f 0x1e8603c806d0c61 0x23604680970c81 0x45a12dc7a104b5) (w 0x1c0408b47a18dee 0xb409084988f63 0x183435c865d00da 0xad422c47c18c56)) (q (w 0x1f262e584ce8f8b 0x1ce23e7c0790409 0x12ec100842b094e 0x1ce6397853d05e6) (w 0x13fa0e0c1690381 0x2c065416982d2 0x37c31a47d3819a 0x1dd63ba82108fbb))) (q (q (w 0x1c223a2c5870e89 0xbfc17e82810576 0x18ec06f866c8fbf 0x1f9e08888328fc7) (w 0x1b9a3f4c0270ea9 0xffc235845108c6 0x22143184451856a 0x12fc39882528fdb)) (q (w 0x101a398c43d0b9a 0x157c1e183ab0666 0x17042e186dd0a2a 0x1b34231870f059a) (w 0xc6c235845102fa 0x121424083230642 0x17ec38b87cb0b22 0x1b9c1ff86e10d7e)))) (q (q (q (w 0x1cc4203c6df004e 0x1fa42a84451887a 0x1f4a2afc2530903 0x1f8442d45c18142) (w 0x170e01386df099e 0x1594190817b07f5 0x1382387c39d073e 0x12fc25d870f03d6)) (q (w 0x17e43e5859f0e5e 0x9c36f85fb0e2e 0x1b8435f85c304a2 0x6dc0da843d0cf6) (w 0xe7c2b1445188a2 0x5443e2470f873a 0x68e02381a30616 0x121412c83f5097d))) (q (q (w 0x17ec3e586df087a 0x17e439784cf0ab2 0x240c2ee4731804e 0x12ec1ce81eb095e) (w 0x1c3a3e2c255097e 0x1f2c23f875b08da 0x1f843e2470f8bf6 0x17e42ac872f0e62)) (q (w 0x100433d86e1099e 0x1b7c013843d08a2 0x1b3418881a288a3 0x1cc61cf88728347) (w 0x227a3f7c11b0401 0x16740cf47f1826a 0x42c107459d8e36 0xfb2107c1330e36))))) (q (q (q (q (w 0x68c1fd47f388ce 0x52c3f941a38bfa 0x1e04099871b028e 0x114437283ff0fe7) (w 0x120624082588feb 0x8023fbc6df0fc2 0x15443ce87fb824a 0x240c11f81c704aa)) (q (w 0x16a429087f7036e 0x114433d86e10806 0x1a6c36f87e10312 0x173c15345218fea) (w 0x167411f81191206 0x14f42a881a904aa 0x113c2fc875509ea 0x1f843fa869b0a42))) (q (q (w 0x1b941ff867b0dc2 0x1abc36f802708a2 0x13842238406854f 0x16a42e18241047e) (w 0x114433d86e10806 0xa9c34681b10d5e 0xc6c14b86cc880f 0x10e4219843b090a)) (q (w 0x171c298818f0232 0x101c0ac8755099e 0x1abc153868d0362 0x9c22886e507fe) (w 0x1d74346418f8dbe 0x1b9c3fb81a90362 0x146c09242a7831e 0x148626c8201080f)))) (q (q (q (w 0x1f1425d81eb0916 0x122e0db81b1036a 0xb5c1ce80c70401 0x68c22c875b0232) (w 0x111423c847d0866 0x150c2de848b0876 0x1b8435f84cf0bf6 0xa9c3f080270cf6)) (q (w 0x166434d81b7036a 0x1fb406481510bc2 0x1b9410787e90aa2 0x184c37183ff08a2) (w 0x63c0d486df0372 0x31e3fb81b10d1a 0x63e21985d30e35 0xc2a0d1c25b0cc5))) (q (q (w 0x184c02387bb08c2 0x1522107c311064a 0x83c36642a7808e 0x1043e8420f8636) (w 0x122e023855688a3 0x3322a4c75d0d5d 0x15c366459d8086 0x225c215827d0232)) (q (w 0x136202bc43d018e 0x9542e7823f080e 0x101e26785590a86 0x2304250828b0d99) (w 0xe741008565038a 0x1d6c3a982790232 0x111448184310866 0x1f1411f843b08fa)))))))) (q (q (q (q (q (q (q (w 0x150c2bb872f04aa 0x133c2fd85f90ab2 0x1a6c20386e90d7e 0x1b7c3f084230fe6) (w 0x6c40db80270d1a 0x1b8433d87f7036a 0x11c616f84708b87 0x21c42fe875b073a)) (q (w 0x69402386cd0636 0x1d8c21580570232 0x1d542fd85990b8e 0x6a406386e10d7e) (w 0x9c0dc8613036a 0x6c434686df0fc2 0x10ae372843d0fee 0xb5c05645c38b86))) (q (q (w 0xe741cf86cd0aca 0x1d6c3a9802b008e 0x4cc1078903034a 0x101c12a869b047e) (w 0x6a433d86e10d7e 0x6e430981b7036a 0x1fdc0d8868d0fc2 0x15dc26785590846)) (q (w 0x10ac20486e90bf6 0x1b9c01386df0b86 0x6c434681a90a92 0x1c3a107c6e70fee) (w 0x240c08485650642 0x6a41d144078952 0xe8e3fb81b10d1a 0x1f1425d84ab080d)))) (q (q (q (w 0x15643b1872f00ae 0x1afc26785fb0bf2 0x6d40d4867b0dc2 0x83c0dc8613036e) (w 0x9c1d186e5087a 0x6c434686df0fc2 0x247406440578fee 0x19ec37087c508f2)) (q (w 0x103c24381a9018e 0x1b7c3f0844f00ae 0x15643fb81b10d1a 0x1cbc2fd85bd099e) (w 0x15e013820f0bf2 0x155a063c5bd08ad 0x4c40d2420f809a 0x12443443a3809a))) (q (q (w 0x24e04984d0880f 0x10ae1f080e71149 0x1296252835f068d 0x6822a4c02b0349) (w 0xc843be41a182a2 0x24e04780928643 0x2ca2bbc07309a1 0x158419d40b382b2)) (q (w 0x170e237852e8677 0x42420184ab0925 0xd5c2a245a78b4e 0x100424b454589c2) (w 0x184e0a5889c8ba7 0x12ec25f8357095d 0x17dc40d845a86af 0xdc284467b8802))))) (q (q (q (q (w 0x1a6e15d88188d1b 0x27a0ebc53503ad 0x69204fc4d709f6 0x69443b44d7809a) (w 0x6a401581190316 0x41403081d689f7 0xdce026837283af 0x14d603c886f0acd)) (q (w 0x79c124c54d0491 0x276192809c8a9b 0xd9e1b3825b0ba1 0x14b22e8c1b10e49) (w 0x117c461452d8242 0x1b960d8888e88bf 0x1592374c6ed0799 0x13421e4c3cb0792))) (q (q (w 0xbbc1d783ab00c6 0x4bc0f242ef806a 0x106420a84b8825f 0x1b7403c869c83cb) (w 0x1edc16a83ae8797 0x1c3e1e285f70ea6 0x1a522e5c1b10b95 0x6c427a4755812e)) (q (w 0x1d760e7854689eb 0x24e23bec395097d 0x26c26e479d81e2 0x23a443840998132) (w 0xf1c2f847bb84f2 0x25416083b08be3 0x5fe0bf81168583 0x17c635d85f10c89)))) (q (q (q (w 0x1ae23e2c1210d15 0xdc32e47e18eda 0x36c42f47ed8d5a 0x54423585268feb) (w 0x146607385188a4f 0x14fc07080db0c41 0x3861d0862e81b7 0x45a29fc6ef022d)) (q (w 0xe8431547f78c36 0xfec18d80e08ffb 0x3b432447ff87f2 0xb341e840ed8c5e) (w 0x2006005883e87a3 0xa4c26989110711 0x20262d6830c9007 0x200a405c0110e35))) (q (q (w 0x43409748038846 0x203620e8430825f 0x1ac2409c2930711 0x1ec44a42298452) (w 0x192e1a2864a902b 0xb9a1b3c1fd06cd 0xf843fa42e787ca 0xb061f382c087c3)) (q (w 0x11c21efc3df0e61 0x1b0437443e7882e 0xf8e1f187de88e3 0x1e4a374c1050fc9) (w 0xf94177473187ca 0x127e204849e85df 0xb421f2c3e50a51 0x1f541a4835d04e2)))))) (q (q (q (q (q (w 0xb462cd86ae84e3 0x188a06ec0dd0c05 0x35406e40d781ae 0xa0437840d581ae) (w 0xd2609387b281bb 0x7521aec1330e35 0x82432740038006 0x200c0a1880a83ab)) (q (w 0x1d3a0a1c8f3055e 0x13bc37845298a62 0x1904074860489df 0x1e8206ac0d501ae) (w 0x45a06bc7a9072a 0x3dc31540e982ca 0xa243ca82768b37 0x180e0ef84a48513))) (q (q (w 0xeea357c0e70cc1 0x17c19e471b87aa 0x85e2f682168f27 0x17b60828107092d) (w 0x18022e9c3350ba5 0x1d623d9c0f901ee 0x39c33547df8802 0x1fd60ef87348fcb)) (q (w 0x3a2107c131041d 0x200e0d281a7028a 0xd2e1ed834b105d 0x4ba1edc80d1221) (w 0x244c464412f8c26 0x68e1b381a28c27 0x1f4a1b3c07d1129 0xa4438547d38146)))) (q (q (q (w 0x202e14a88d88523 0x1b423a3c00f0e8d 0x39c33246af8d5e 0xf940138732901b) (w 0x206607b863c8e67 0x1ecc31a80f30c2d 0x1ece40686ea81e7 0x1d4a406c0e70fb9)) (q (w 0xc6c3674753804e 0x1bac3468666903b 0x207e40c86fa8d1b 0x199a3ffc0270ffd) (w 0x36e06d864f01b2 0x1f7628c87dd0ccd 0x150601385410175 0x1932410c31b0cc1))) (q (q (w 0x6c4129482381e2 0x209e01388a4904b 0x3a227ac02709e9 0x3a611c823703ba) (w 0xe120f8c13503e1 0x166c3594385865a 0x20c614c87669057 0x1c7a419c1a90191)) (q (w 0x9c46d471f87fe 0x20ce4198258906b 0x5a2421c02710a9 0x9c05d4169849a) (w 0x2fe01380be8177 0xff21bac02706e9 0x9c1fc43fd804e 0x2f601380bc87f3))))) (q (q (q (q (w 0xeba060c0270181 0x9c1d643af804e 0xeae01383aa875b 0xfda1fdc02707f5) (w 0x9c1bc43f7804e 0xdee013837a86f3 0xec21bbc02706ed 0x9c17e43b1804e)) (q (w 0xbfe01382fe85fb 0xc0217dc02705f5 0x9c39f4301804e 0x126601384988e7f) (w 0x1d32422c02710a5 0x9c2ad474d804e 0x211e013887e8ab7 0x133a159c0270565))) (q (q (w 0x9c2fc44cf804e 0x17de01385f68bf3 0x17ea38bc0270e2d 0x9c45c45fb804e) (w 0x8ae013822a90a7 0x23022ffc0270bfd 0x9c43b4855804e 0x217601388f890b7)) (q (w 0x15d23adc0270eb5 0x9c4734575804e 0x3d601380f490bf 0x1f022aac0270aa9) (w 0x9c2a347c1804e 0x2ce01380b28a8f 0x19ea392c0270e49 0x9c3e4467b804e)))) (q (q (q (w 0x14b6013852c8f93 0x1c3a27dc02709f5 0x9c444470f804e 0x1e76013879c90c7) (w 0x1d722e8c0270ba1 0x9c432475d804e 0x1d5e013875690cb 0x17ca10bc027042d)) (q (w 0x9c48b45f3804e 0x9e013887490df 0x196a439c58706f1 0x1a520d1c25b0346) (w 0x69442d425b8f82 0xaec1f186e68f83 0xc0e005830287c7 0x18fa43ac0811255))) (q (q (w 0xf141fd48778742 0x3dc31f48798626 0xd44031855c8c7f 0xd462b983fa80c7) (w 0x1374084823f04a5 0x64408d815302ae 0x54e2ac85310326 0x3040c9c307099d)) (q (w 0x15ce31f86fc84a7 0x205a25ac4b50999 0x564115463f82d6 0xaa4152884a90f7) (w 0x1ede3db83b08553 0x210a425c539061d 0x161c27e487f866a 0x221619a83b09103))))))) (q (q (q (q (q (q (w 0x2f2280c5010761 0x221e17e857b060e 0x222604b85010a11 0x223e35985df0c9d) (w 0xfea44ac5d50bf1 0x1fa42e3489d8782 0x5ac419489f890a 0x2296037862e9143)) (q (w 0x22a61cd806f06ed 0x1202241c1b90905 0x37c42748ab8372 0x22b62c38716909f) (w 0x17da1f1c3e305f9 0xdc06045c58b8a 0x30417a837a916b 0x20e42fd48b98762))) (q (q (w 0x23062de85fa9073 0x136a461c32507f5 0x80410281e700ba 0x6d42ac854304aa) (w 0x136e24084cf036e 0x1e2a464c31b07f9 0x15e438b48d3826a 0x20e615d883891b3)) (q (w 0xec20b7c16f0469 0xe4c2b248db8576 0x23642d248df871e 0xc6418a85648b4b) (w 0xc664398716862b 0x16341ba48738502 0xc3415282e291cb 0x2a41dd42a58616)))) (q (q (q (w 0x239e06c85de85c7 0x8aa460c8c108b5 0x8fc48148e9839e 0x89c11f84d891e7) (w 0x1ba42ad80b90aee 0x952113c4cf09d6 0x87609c8201043a 0x1dc247ac06d004d)) (q (w 0xb3438c477187aa 0x23e63fe88c88e33 0x126247ec39b05c9 0x6c43e04499805a) (w 0x107c26648ff8352 0x174c36649018842 0x1b3c36d86d90dae 0x1f1e3e386f88db7))) (q (q (w 0x1614422867106ed 0x1f9437b46718bf2 0x27604e873c8fcb 0x119239ec3110909) (w 0x64c284490582d6 0x242603883788a13 0xc32434c04b10d1 0x20fa170c30f05c2)) (q (w 0x1132488c0150026 0x245639a843710b2 0x12841db84c711d5 0x77c169840b10a2) (w 0x8ec12780aa922f 0x1fe4252846109fe 0xb841878915122e 0x20403d800b061a))))) (q (q (q (q (w 0x2ae48881df0022 0x11840b881690ebd 0x77c109812d11de 0x8ec14584a08477) (w 0xb841878917089e 0x2ac109800d026e 0x2002055c91103be 0x200c0b7400d801a)) (q (w 0x128425984c70fce 0xe6c3ab416f83be 0x5bc20584370876 0x5be31786cd0daa) (w 0x1e5c39a88fd0dad 0x210447587db0302 0x154438e884f010e 0x5bc304885b051a))) (q (q (w 0x18bc366866101be 0x77c41f808100f6 0x5be00688ef1222 0x544433871f0545) (w 0x1e5a0b8c17103f2 0x1b5c21e817102d2 0x216c096811911de 0x2ac0b781370262)) (q (w 0x5442e585ea82d3 0x131c27f843d0976 0x5a420584a1094e 0x4c409b885b0dae) (w 0x77c055816f0232 0x5a63af87ac8157 0x1302088c1110359 0x44423b416f872a)))) (q (q (q (w 0xe541fc41118306 0x6061ca83fc82e3 0x6b6136833f0b75 0x45a11dc0a7080d) (w 0xd0c251416982d2 0x93c46543fd8962 0x6b613a81ac880f 0x18a0b0c10302c1)) (q (w 0x140a7406384c2 0x12c6035837688ef 0x92e126824b0ebd 0xdcc0a3804d1011) (w 0xa12126c2970ece 0x6c0eb4373884e 0xfac2b385a1048a 0x1564183854304aa))) (q (q (w 0x109e27d87ce83af 0x1e12259c1a90a91 0x37436e45498eee 0x166206ec3e305fe) (w 0x4aa17fc7ff0fd2 0x1ab21f1c571028e 0x15c633086cf012e 0x1aca2e5c09711b5)) (q (w 0x1bac34f863511ea 0x59c064471f8cce 0x1cd609f889882cf 0x17fa0c9c1930179) (w 0x1c8425d475f80da 0x188c07a86048ecf 0x181207ac6670cda 0x51446b46058372)))))) (q (q (q (q (q (w 0xdd2093c1270692 0x14c1df43498502 0xbcc2174053877a 0x7143d2442f8bf2) (w 0x121c1ff840d092e 0x1eb600a86088c47 0x1f9e35280790cd9 0x1ffe1408401112d)) (q (w 0x1ac4045808d0c89 0x90c324408b8f32 0x19163aa869c811b 0x1bc2241c31f0905) (w 0x1b7637986dd0ffe 0x11523aac5bf0851 0x184a16ac2d505ba 0xab6204828f055a))) (q (q (w 0xb7631080f10c69 0xb7407b80eb0c9d 0x1aec20086b881d7 0xd861b086a68c27) (w 0x212a310c3950eb5 0x13c0d38799802a 0x2026456837a9003 0x150c3ab836d0409)) (q (w 0x149c234436d899e 0x16dc3ee452788c6 0x25c1d8484181a6 0x125a433c335109f) (w 0x3542404899912a 0x200c3ed80a501ab 0x82a465c1a50352 0x14c18782330026)))) (q (q (q (w 0x1e2c02682ed0156 0x1f8c240420b8262 0xc4424287430cf6 0x1fa42e387750e82) (w 0x6a43c5816502a2 0x103c485804d034a 0x4c417680ab0d26 0x1d042b984808e83)) (q (w 0x8ec465820b056a 0x13409881a50352 0x1202105c2ed0156 0x8ec30d866b01c6) (w 0x13409881a50352 0x15bc161420b8416 0x5f620b82d902fa 0x35605280a701a9))) (q (q (w 0x35443485d70901 0x356105885b0362 0x84c10881490431 0x219437c4149802e) (w 0x1564146885a8417 0x6a42404211899e 0x4c411dc1a50433 0x210406a80410422)) (q (w 0xc440d8889e81ab 0x52c17c42c38876 0x1f44441870d08c2 0x103c349885b0586) (w 0xbb4055890d1216 0xb0c0a5844a8587 0x1c1c24886e08297 0xb6620c84130dda))))) (q (q (q (q (w 0x222c18682ab0891 0x52e161814b0e1a 0x704195826f0ec9 0x2ac161840d1122) (w 0xb84169830d05da 0x1c34445830f01aa 0x4b423b877484df 0x6fc137810b021e)) (q (w 0xb8416986930296 0x1c34445830f01aa 0x212c0ec889a8217 0x13409886931006) (w 0x34c2db85d6825b 0x70a0a5c1b10902 0x4b40d28165021e 0x4b602681310f16))) (q (q (w 0x42c096814b10b5 0x1d6c3a2410b81aa 0x2104172412d8e2e 0x21bc37c414b8b9a) (w 0x216c42085cd0296 0x17343fa812c8297 0x35418885ad1082 0x4dc0a4806b121a)) (q (w 0x42c0a582970082 0x42c020814b0fa2 0x6a4420848081ab 0x10406a8131034a) (w 0x161c1bb40418216 0x42e00584ec81ab 0xb72096c081105d 0x20b20a4c64f01ee)))) (q (w 0x4d40c7410d821a 0x534226414b832a 0x109c1f5414d8562 0x1564183854304b2) (w 0x10f41ca8756831f 0x524437864e832b 0xa4c64f0412 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425616602537183590800834570),(4,7674741838959682371724),(6,133603213631631),(12,12215115830),(19,409860003831472150),(28,1035927976296177703),(32,117661637238967),(40,101167352111263),(41,1089991520709853338),(43,1753174),(49,247616118444883924500303011850),(50,916177787583101432530488442964),(52,56524034363536096271450254),(66,15089733922307694649371),(69,8043618172539943247899),(70,927827290380279867),(73,14351864159359312584731),(76,14942272563558670942235),(78,13825605713),(79,222849156487367541195838472202),(85,133603213631566),(86,1504255607157899278),(89,481918149437308975),(93,1288047087694594070),(94,1288047087694594062),(95,1288047087694561294),(96,1288046537603203086),(97,19949416053143706691321866),(98,96218006151318),(99,1914089222441812010),(100,11812593834),(106,1932092624492707862),(107,963869287847886937),(109,10604478497),(110,827014676889565655717609332750),(112,113256207949902),(116,73450656103665879947215002),(117,1277985),(118,927827291655487521),(119,810742502202261534),(121,1179681),(122,126454441574430),(127,1094503917571063974),(132,14905419600110310195234),(133,13960339607),(134,12148154512),(136,8929291613443661979830),(143,1612345298024587305),(145,1324087980348211239),(146,1324114368627277863),(147,8966176068551893704873),(149,1040428282691272873),(150,118211594543287),(151,8929264587446643253417),(158,102816485294234),(160,8375664084311025746090),(161,127008761372879),(164,1277980),(165,15503999151),(166,1908873),(169,71946493676244855658828510660783128590),(170,264949393987766175309473579026),(173,6862832853051513225232),(175,1094503917638443174),(176,262473513392659557448776220682),(177,10994736881380184383498),(179,129204428857517),(180,1094473677444317352),(182,8707921672960638042284),(183,1693417238478725207),(184,1585320401323089952),(189,7464189208565672839403260449718338),(190,2211005499581924213504224828604426),(191,1026919682966642856),(192,1585320400987488288),(193,130307833036971),(199,1950106471098482719),(201,17594266632206),(202,6913007703),(206,792729752825061391),(208,792729752825872427),(209,117659959279639),(213,120409073991837),(214,120410953392282),(223,11879694480),(224,129207784399021),(234,10469711900),(235,8782565635006702168346768122830877),(242,25233760344),(246,15385107008019447037972),(248,127005405601937),(250,8966135553749580988598),(251,842269349196808334),(253,8670996655768945770638),(261,15435825240),(262,1040432681274720431),(263,1053956124741918895),(264,1425440),(266,1515702),(267,3154378769),(268,1450016),(270,792375319070627035314632597536),(273,7505387856700126030729720984199195),(274,119853277724761),(275,16616688732438838410733783526651584522),(276,981886983817895994),(277,32438948806682),(285,96218408665120),(292,247606446115881701997610811420),(293,124807254859944),(294,15503843503),(297,17044175241230),(301,4665414777546452971113285337604128),(308,14499591248083033849922),(309,1053962173465305230),(312,8929278094399113904282),(321,1468220762757857351),(322,1468229558850879559),(323,1468229559387750471),(324,68916852360328629752225946),(325,134706483552362),(326,21475221536),(328,601708682971479263127449272524),(336,1058449279075868826),(337,166029410254886),(338,8412710712440176369806),(339,8670956117324985655441),(340,1058466323519627465),(342,1094503917571203273),(343,1040455773166624934),(345,950360),(347,247615514129579598823826194466),(352,12765628834200420605963),(354,12175328513094859710474),(356,129207784562893),(359,8670987648019868377263),(360,117660227149882),(362,1630361895557537869),(364,1666464917665529957),(366,10469253144),(368,113813212414094),(369,8117553796211801309340),(371,12322906976431257542726),(372,118209245339802),(373,27649245216),(375,64640729236572871077548868048787881999),(377,3449191),(379,118209782366383),(381,1504246261309063238),(382,1504246261309063182),(383,113256207974432),(384,1504245711217672206),(385,133055538454671),(386,986391685037899935),(387,3547423),(394,15052993570294656000066),(396,48384350666774),(400,2028481146123219314910669719347234),(413,14942268070955837972498),(414,282280555275775397087943393298),(420,12618036865563303231567),(421,1089990971021189270),(424,1508759207657734176),(427,1693557976705335348),(429,8412692696942356586638),(430,1040455771018879144),(431,133605831123122),(432,8634112154473641828406),(433,91819959640206),(435,118208238706833),(438,468422194767519782),(439,1094498968359354550),(441,12027750056905287458855),(442,1540279456911474758),(443,1540279456911474710),(444,1540279456911376406),(445,1540278906820018198),(446,3652689537967054798858),(450,972895727079022663),(465,113811735838895),(469,1558296054712647754),(470,1558296054712647706),(471,1558296054712582170),(472,1558295504352788506),(473,1094498968963571890),(474,1026938926433427615),(484,123314123386407213708361757),(485,8043744286519219970071),(486,247616118703174372530829410332),(488,8670987648569691291822),(489,125359158419656),(492,125359158263965),(493,127008761389254),(494,12618009843415447429145),(495,1585320400450560032),(496,10551974491763392094230),(497,1040455770481967273),(498,12765628834750780792858),(499,32947139713123221101887532),(500,26599578134329822517215302),(501,10551929453568162258958),(502,1040432681274695830),(507,1585320401323098192),(508,1585320401323098144),(509,1585320401323032608),(510,133605361361074),(513,194620672491619),(514,194621209362531),(515,120409074057373),(517,15705358563),(518,16242229475),(519,16242262243),(533,6510051359),(534,468430992001515558),(535,56631426072614),(538,96768768680081),(545,28723388447),(550,15638003880),(552,127007553347729),(559,130305953980587),(563,11812593815),(568,65889888668765151050661916),(569,129207784661197),(570,86867928883230),(576,393248),(577,202317387915281),(580,8966176092744169758924),(581,8634008573885262643345),(588,14508844000472858901004305),(591,1099011915513651410),(594,1094498968896454834),(599,1675403390463148084),(600,1540314091594899538),(601,96218407903247),(602,8929287102147990094003),(608,206715971493976),(613,121508585685146),(615,432),(616,1751936541212688394),(617,125908511481958),(618,1769950939722170378),(619,113811266068646),(620,14315123789751604543522),(621,34458075469070690897117216),(622,1823994135250616330),(623,1842008533760098314),(624,15089887040847405711394),(625,1040449725315760270),(626,14430126247),(627,57179973746720),(628,3514655),(629,3547451),(631,13577839586018541125680),(633,193138595101796551330933891082),(634,385056),(635,202317388111919),(636,1058456975590146147),(637,3288653839),(638,12618090910408166268998),(639,1094478076094898346),(640,1292583126337929242),(642,12064621012759039246370),(643,932341891634380959),(644,409860003831472142),(647,14499591230488700059682),(648,14647165183078376472610),(649,14794739135668052885538),(650,3187043),(651,3187015),(652,10603995169),(653,3186983),(656,51509653890049695051188111275354030114),(657,127008090284191),(659,71032730740451889146880014),(660,15975362285431414972430),(661,32039412254177977467813903),(662,463901001410535438),(663,13355929156955920621615),(664,3547439),(665,13355924648406880313355),(666,3209981194294905790490),(667,3219787),(668,8634058125027915120782),(669,3039543),(670,3449143),(671,981883686357368922),(672,2029313002488157388822),(673,3547447),(674,289712427268387664956875931682),(675,32989308665882),(676,1026938926769234065),(677,13208332681418425950255),(678,247606446115877198397983440924),(679,16443400371),(682,6509953049),(683,1053944579131490446),(684,3547457),(685,3691397142),(686,247613398103517356855681761290),(687,491568),(688,3318099),(689,14942313105852063088706),(690,15052993570294320398402),(691,10551929453568162258970),(694,396364600662482975),(696,8043708259925788049435),(697,16241279009),(698,517972787932479526),(699,117570471175457090184601610),(700,3514703),(702,53332488683599),(703,963872580207853600),(704,936862535235526815),(706,3449175),(707,3514711),(709,2089335797133173826439968242941962),(710,247615514129579597174357114890),(712,3514715),(714,127008023134391),(715,14942313108601580388418),(717,102261091418145),(718,788217906391629969),(719,3514721),(720,1396163716932059167),(721,8634058125027579388063),(722,3948067152569081397327),(723,67133518563449852033142546417290903586),(725,3383655),(727,8523422700980246069390),(728,11585073225236054728730),(730,837748699420827695),(732,936862535503962271),(733,1026941125658214554),(734,3481963),(735,30226318708691662164000839),(736,102815075917981),(737,13355924648405873582125),(738,63779392602162),(740,729175),(741,104576031409769848825667615),(742,1753177),(743,1396179110363324454),(744,4026916896),(745,111829881547431942942285874),(746,3449203),(747,10604380193),(751,175925820129309),(753,8412692695292820635790),(754,12765561280205473407007),(758,203417369329699),(759,12618090910408166268950),(760,7018293135022669957784852675117087),(761,53332220174368),(762,4243215057748501389391),(763,416),(764,420),(765,424),(766,1585320401323024416),(767,17594266632214),(769,8966135553199758074039),(770,86871082672158),(772,1058448728514674830),(777,8634112156672665083962),(784,53332153073696),(785,111834013960417611940257874),(799,1058448728514699406),(802,8043618185727237677083),(805,133605361377423),(812,1089973376687399062),(824,66194370657973198062354454),(829,517972787932512298),(835,134706416238771),(837,13208386729564038815782),(838,708167594758010030823435526176),(839,96768767614991),(840,3088737),(845,109411771653779054783848495),(852,57179973615633),(855,113260301500449),(877,7505090787060779112545627602010162),(878,886435798775263908915116195919),(882,1657384043010449455),(884,247607957310063223078939590666),(901,1094495120471548102),(903,436899196801646618),(904,1504255607157899334),(905,196819561537571),(906,125359158403281),(907,428),(908,1058466322848489614),(909,120410617389210),(910,3383583),(911,8043618185734217531424),(912,15435898976),(913,15435874393),(914,4026925088),(915,10551947470165694996502),(916,11142297321521979711530),(917,29058531360),(918,102816283074587),(919,3449209),(920,409871001766641678),(921,481935743771074586),(922,100617193595030),(923,936862535235526801),(924,15533252941954410799142),(925,837722313356206107),(926,202324166115376),(927,17594266599438),(931,14497276047),(932,118761685909711),(933,101167352111254),(934,463924093302079513),(935,11142315338119512449038),(936,109412145684622),(937,53332488618016),(938,59485062437019639940397353020015870024),(939,852056),(940,13355924648408021327914),(941,53332220182560),(942,517946946456313882),(943,247715573772009497),(944,120960976576539),(945,3481959),(946,8412557571359201657000),(947,206723622010976),(948,968374535870169230),(949,8966176092744169619654),(950,25233883239),(951,1099011914909573335),(952,120410080764061),(953,113813011087511),(955,1026937277300465809),(956,1094495670428688586),(957,114363102445719),(958,206715166138455),(959,2629947),(960,1044962122311065775),(961,102816283861146),(962,118211460325521),(963,932341340871843994),(964,2744623),(965,113811198918822),(966,120410617364555),(967,129207314809039),(968,1396179110363324438),(969,282280555275775397087943393303),(970,120410416455834),(971,927840490828922958),(972,1053962173465026702),(973,8486484121854260568154),(974,53330273763357),(975,981897975645864011),(976,98967590600800),(977,2547999),(978,1040432131183337622),(979,117659958714422),(980,963869287847886934),(981,14315123807345938333762),(982,1058455326389821582),(983,16309330098),(984,1035926881885814886),(985,119857371365409),(986,932341340804694166),(987,1878051077896093722),(988,1896072624640409638),(989,111229698818180833809653831),(990,8486484121853924925523),(991,196819494158374),(992,96768164479022),(993,8633787858466026315806),(994,108203104088588605979025455),(995,1053968764360220768),(996,26391433527334),(997,3481969),(998,14295900304),(999,1396163716931960863),(1001,120407261962397),(1002,1053962723422486682),(1003,8486484158686758821927),(1004,23019192408),(1005,102816753819802),(1006,1294369),(1007,109412029908202684592807978),(1008,1693479916211699770),(1009,126454441230369),(1010,15369224225),(1011,8486322015906839584791),(1012,413),(1013,3416435),(1014,7600896314764337471503),(1015,1396146124410445865),(1016,127008761307311),(1017,127008761110703),(1018,8966158060200966676649),(1019,810742502202146832),(1020,1058466322848465038),(1021,93702598165046504173453352),(1022,102261091672122),(1023,13208386729563971575887),(1024,8634058125026035843231),(1026,96218408665131),(1027,1058448728581857422),(1028,47834259308566),(1029,118761685901471),(1030,270367),(1031,13651108582383788974135),(1032,1026941125658230984),(1033,1040450275608486038),(1034,100616052662417),(1035,96218677321870),(1036,128649974784033),(1037,3416427),(1038,981897974974726225),(1039,15704342561),(1040,927828391167139870),(1041,981870487184031777),(1042,21475328047),(1043,491552),(1044,118211594494102),(1045,12482723873),(1047,118211594543254),(1048,127558852731055),(1049,175933605888032),(1050,53332488609824),(1051,25234940008),(1052,486447589735653418),(1053,932356186829086879),(1054,1630361895557636173),(1055,1094477526070509718),(1056,13893034017),(1057,50583642456090),(1058,53332488683552),(1059,47832447205401),(1060,1094495120471548054),(1061,1053962173465280654),(1062,6715398548333900587023),(1063,12765556771658043711519),(1064,1094498968359362743),(1065,827042477460455760500823244872),(1066,1504253408134668358),(1067,247615514018881117783834509330),(1068,127007620407462),(1069,1425454),(1070,846849518089030855946956030024),(1071,63779392733266),(1072,1040449725517127830),(1073,32989308600346),(1074,843864),(1075,104576326557677776622018591),(1077,986376289995956366),(1078,29319698112943136233275424),(1079,6510280736),(1080,1657384043480358991),(1081,463919145969901590),(1082,118761685901495),(1083,133048558166105),(1084,12986944727088460570656),(1085,481917599077490714),(1086,87421510402081),(1087,517964540790104090),(1088,15827824379233628250182),(1090,12765664862997775466522),(1091,24181431311140196295327758),(1092,27506087995559712257204238),(1094,202317388111952),(1095,1441254145809711136),(1097,2941275),(1098,371),(1099,196819494387782),(1100,63228495937586),(1102,1585388571379499040),(1103,6979977264),(1104,1441281085925613600),(1105,8707921672962785788108),(1106,927789357228875799),(1107,1040450275608510671),(1108,1540278906819698713),(1109,262161),(1110,343),(1111,100616052662414),(1112,252563344724350999822212415498),(1113,118761684885527),(1114,10551893420373029634070),(1115,8929206035155875692742),(1116,57496048109911269118111202800784588822),(1117,1094504467595583690),(1118,133605831139541),(1119,21476384800),(1120,58830449360938),(1121,1585320401322639377),(1122,87971601793169),(1123,133605361385687),(1124,1585320401054588960),(1126,127008090284182),(1127,1089973926376063130),(1128,133605830910133),(1129,127007485976746),(1130,120960977158219),(1131,1094477526137757862),(1132,335),(1133,12765628834200420999194),(1134,13651113095329265180691),(1135,123314123386405015691821122),(1136,1089973376687325334),(1137,1089998115900416159),(1138,56826525286097205461726660409856114698),(1139,175925820121117),(1140,517946396431958042),(1142,9003105606939157643476),(1144,932332544577454225),(1145,15089887045796214743074),(1147,118761685901393),(1148,12987345550753831272480),(1149,1062970472500002995),(1151,11141234737),(1152,15369732284),(1153,1842027226665984034),(1154,1062978719843836079),(1155,86441553801713007995387935),(1156,12617969311017995788313),(1157,127008761307319),(1159,133055538471123),(1160,133604018970807),(1161,118761685827751),(1165,8966104026902922125513),(1167,15638143153),(1170,8375664079363223412878),(1177,100062068416566),(1184,1026938926433222798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2528807,get4 s2528807 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2528807 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3420ecc8ff0901 0x1ec024813100d2 0x1cd40f7817e80d3 0x18aa068c0510426) (w 0x342104c31b0e9a 0x1d6434240d1832e 0x1b42137c103020e 0x115a14bc6fb0e66)) (q (w 0xec2083c103020e 0x164404885ff00be 0xd4417e42b18e2e 0xefc1dd82b50782) (w 0x166444e83b88587 0x2f4443871d056a 0x1822161c2c3010e 0x2422172c0110016))) (q (q (w 0xe9c17d42f98736 0xcdc03a88b886a3 0xee60f787a4874f 0xefe2b9887710dd) (w 0x4fe0a3813f086d 0x5020a3c3bf0df9 0x87c2ad4141830a 0x8d21dfc5ff104e)) (q (w 0x4cc0cf820d0282 0xef415a82228283 0x83638d83d5065a 0x1d8c34584790f91) (w 0x67c42d44278bf6 0x112e2ab885a8893 0x216a23bc8d905cd 0x38c455449185ee)))) (q (q (q (w 0x13b607f814681c7 0xe4c1fa82b705f5 0x15e4140887306f6 0xeb22b7c7170b0e) (w 0xeaa1d6c3f106d6 0xe4c1c783f110ae 0xf0c1e287aa871f 0xdec02d83ac8ae7)) (q (w 0x16e1408349071e 0x164402d836b0add 0xfda02dc7170b0e 0xadc180435186a2) (w 0xc4c1f987ab05de 0x16442cf8351062e 0xade140832f0e2e 0x10c067806b0add))) (q (q (w 0x18d428c86370c4a 0xada177c0d301e6 0xbbc31387170af2 0x18d431b862d0c4a) (w 0xbbe0698366856f 0x3cc28c82b70c62 0xd9c31842b78c6a 0x18dc31282b700b6)) (q (w 0x34c07986350a32 0x18d41b3851880b7 0x218a15bc0d301e6 0x55c04d815304a2) (w 0xc4c1fb409b806a 0x17042cd4157878a 0x18dc31686250136 0x155a04dc51901a6))))) (q (q (q (q (w 0x284067801101fe 0x26c313859d0086 0x9ec1b481570b1a 0x34c31b862504f2) (w 0xcd40a383370a32 0xfcc00d83ae8137 0x55e15e82fb0602 0xc5c18983f511c9)) (q (w 0x130c24f427b85f6 0xad415d863d1176 0x164404d815704f6 0x1c5c2cc85790b0e) (w 0x189431484cf0fd2 0x3cc31a82dd0c6e 0x51c02d863b065a 0x16e15b8631066a))) (q (q (w 0x26e28c80d31189 0xd9c06784b10c61 0x1c5c421858707e2 0x21c01e80d30a32) (w 0x205402d85190136 0x34c07986350a32 0xb840148008807b 0x9fc0bd4009864e)) (q (w 0xfc407f83790c76 0x22141d7844f028e 0x1ddc15a82d3069e 0x24085830f0622) (w 0x34c31c86370c5a 0x44009806b074a 0xd9c06780870c62 0x171c2c3859111e2)))) (q (q (q (w 0x18bc02287e90e2e 0x18d428c82dd007a 0x18ca004c0d301e6 0xb7406980090fa6) (w 0x51a014c6350a32 0x1d842e2403d8766 0x199a022c1cf11d2 0x29c029405b8eb6)) (q (w 0x1e5c3ac853e80a7 0x3fe2da825a8137 0x55e15d80c31181 0x64a12dc6050901) (w 0x1c40144037806e 0x9ee04883a68327 0x156a13fc8970d71 0xd140a342b780d6))) (q (q (w 0x76e0ed8146857b 0x51a0eec1dd028d 0x128c0a342dd8942 0xcbe2048146864f) (w 0x51a19bc487081d 0x121c0f14345893a 0xa2e145814683c7 0x51a1a0c341028d)) (q (w 0x121c1a643438686 0xd4624d8146869b 0x10320efc1df028d 0x21440a34369890e) (w 0xe3e41f814686d7 0x51a1d3c487116d 0xd7c0a343ad917a 0xebe385814686bf)))))) (q (q (q (q (q (w 0x51a1d9c48711c5 0x1dac0a343f191da 0xfd648d814687e7 0x23820fac1f5028d) (w 0x12240a343f7890e 0x103646381468813 0x51a207c76f028d 0x235c0a3448989fe)) (q (w 0xdbe1b781468937 0x51a24ec849028d 0x12940a3449f91a2 0xc0e24383028943) (w 0x4ba1a5c4870695 0x1de40a3412f890e 0x3a607481468947 0x51a148c291028d))) (q (q (w 0x121c13844a58e72 0x12c624384b484e3 0x51a25ac4870d0d 0x121c088415f82be) (w 0x2ae05581468223 0x51a261c4870db5 0x121c467416982d2 0x1466243890e89ff)) (q (w 0x51a1fec3fd028d 0x1ebc0a3400d801a 0x15be48881468a7f 0x51a2c6c7f5028d) (w 0xab40a34127824e 0xb6624382d8855b 0x51a2cdc4870cb1 0x192c0a345ad8c06)))) (q (q (q (w 0x14e2438052828f 0x1ac437981590545 0x211442186ea890f 0x8cc24f81688b6b) (w 0x201c064840b02ca 0x92c26382dc82d3 0xcb42da44c7846a 0x33c1c680d3010e)) (q (w 0x29c272804900fa 0x16d600a891305d2 0x240408b81870999 0x131c11781dd0a9e) (w 0x16d41e08169032e 0x4a448984e50a32 0xba40538135002a 0x33c069823b0092))) (q (q (w 0x13920b4c04900fa 0xaf43ea41978a32 0x8ee0e7855a845f 0x31e2fd8401018d) (w 0x115a174c6d70db2 0x17ec2de88390f36 0x131e08c87c888af 0x216a2dac43d0d15)) (q (w 0x121e08c8133090e 0x1aec35c87c50d29 0xc8619183208b6f 0x263d080f70011) (w 0x1ab22e2c31b10d9 0x21ea301c6b30be6 0x22b42f74605839e 0x186e00f88848bdf))))) (q (q (q (q (w 0x15cc2688095017a 0x1d43ad8845053a 0x1c5c2c884e90bde 0x6406f865a8c4b) (w 0x71419346278c52 0x1544313828c8c53 0x1c02c46318fd2 0x16607b8028800f)) (q (w 0x196a31bc02d0a59 0x192e34a869d0a12 0x196637c80f10ca9 0x9e434c85c50d3d) (w 0xaf4313838b105e 0x10341c684a3056a 0x1f42ff865a8947 0x21c251806b0c4e))) (q (q (w 0x18a2251c2bd0776 0x17cc34f4629894e 0x189c1c6866b8d32 0x1c540a382a48d0f) (w 0x103434384a30d46 0xcc41ac885e828f 0xcc619a885c854b 0x8dc05881f303c5)) (q (w 0x78e313866a8163 0x7ce0248135034d 0x1332251c0f70c71 0x241442d46398782) (w 0x1a1e035887c8cd7 0x1a2e08a81e10a7d 0x1a4e37b84a30e49 0x107420d84c70865)))) (q (q (q (w 0x26437744c78362 0x47426683d50212 0x8f411f82410ca6 0x2cc3ce887b0f92) (w 0x1c140ac84c70f62 0x1044210841b02da 0x1bdc3638681083e 0x6c429f81c50d6e)) (q (w 0x44c08a810f10b6 0x1d1c45185568133 0x4c4432838d10ea 0x9d4139842107e2) (w 0x10743c087b1083e 0x43c089868b0836 0x6543d44273822a 0x1e043d88273081e))) (q (q (w 0x106c08a868b0132 0x10740898421021e 0xe5443740998dee 0x1fdc051859c84e7) (w 0x3c407c87e50ca6 0x44c08a810f01a6 0x2042cd42758dee 0x13341ea865287e3)) (q (w 0x9d4413823d0486 0x9d635b841f0842 0x1204263c3210ea5 0x8f411f84cd0782) (w 0x10844378827073a 0x1b1c340841f0822 0x43c00444118dee 0x1adc2088113022a))))))) (q (q (q (q (q (q (w 0x21fa004c2750dde 0x1ec437785d3043e 0x133421983c107aa 0x194c11e85d50232) (w 0x1e7434985f90f92 0x107c20e84210836 0x45408781b10dee 0x9d642d81590226)) (q (w 0x1a8c1a5c0810695 0x1f2440d81210136 0x43c0d884010bee 0x216c0ac8113022a) (w 0x1e24173409b8dc6 0x46413c831b0546 0x134c21984310daa 0x106c377809b0e02))) (q (q (w 0x216c0ac86f7083a 0x133204dc2750dc6 0x1a4c329823d07aa 0x6c4382809b0f3a) (w 0x106c004885b02da 0x1bdc089841f0842 0x1bda004c0990d6e 0x23dc36a40998946)) (q (w 0x21142fe83fb071a 0x5a407784430b3e 0x240898115021e 0x209a04dc0990dee) (w 0xf0448080ef847a 0x13d204dc0990136 0x26604d885b0132 0x93c32980f104e5)))) (q (q (q (w 0x1bdc20f8421099a 0x44c04c87a90012 0x261e0810f022a 0x26437b80d71089) (w 0x2408781150226 0x18da004c6f70946 0xdfc43a40998366 0xb6016873e8137)) (q (w 0x126206bc0970a01 0x35c393410f835e 0x16142e6837681af 0xcb403580570bf2) (w 0xd0c13b409b8136 0x42c170833710b2 0x2400584390ff2 0x1bac06b86b28217))) (q (q (w 0x20e04d808281af 0x2404183410a91 0x1f5c072810e8227 0x1c7c01386650c2a) (w 0x3d607a85d701fe 0x8540a781c1022d 0x2407a849f037e 0x53c125823481ff)) (q (w 0x11841a281bf042a 0x1ac42d80ff01ea 0x4427680050226 0xb8413b82ab061e) (w 0x1d241a083810016 0x24041837f0136 0x3d6230878a800b 0x4340f0828b05b9))))) (q (q (q (q (w 0x44c07a84d7089e 0xe04005830f0022 0x26c00282e50106 0xe9c3e68748800b) (w 0x20c1bf8381000a 0x1bac112875a81eb 0x9c3c8865a81ff 0x84403582e50ffa)) (q (w 0x3fc3ad84cf0a86 0x35c172821081ff 0xc3c15a80ff0cce 0x1ac3c2800b0622) (w 0xe04002809b065a 0x163ee80f50106 0xe04002800b0ff1 0xe043b940058106))) (q (q (w 0x16d430f40d78106 0x4842fc82f30132 0x1be4072802c8133 0x213439f402d8c3a) (w 0x216c01680990c4e 0x184001402d80d6 0x125c111801b03d2 0xd8439f85ff10be)) (q (w 0x19cc34b86270d4e 0x17dc40d85f90baa 0x186402845a8007 0x27c26f83c91185) (w 0x184365861f0df6 0x106408281d1039e 0x1fa42cc885f092e 0x17dc40d85f90baa)))) (q (q (q (w 0x135c0d4855480c3 0x18ea04fc63d0133 0x1f1c04f84010132 0x1cfc2ff801b00c2) (w 0xcdc157806b0bae 0x1ac005802d0006 0xa6c15a83a5065a 0xabc19f82c704ee)) (q (w 0x1419b80d70022 0x2404182bd0136 0xc3bb877a8007 0x24041833f0702) (w 0x54427f865c8007 0x206c24b845b039e 0x17e42fb87c30baa 0xc32d866f0cda))) (q (q (w 0xad41db8011055e 0xcb415e833701ae 0xe00280830136 0xc1c0800b1095) (w 0x212a001c0050106 0x12c0ec40058056 0xb4a005c0030022 0x42c21c834d065e)) (q (w 0xb84187807d0022 0xb6001804b0026 0x18ec1ee87b70b05 0x812030c6f90de2) (w 0x18409085f90a7a 0x216c06980cd010e 0x102c23087f9034e 0x18618782b5065a)))))) (q (q (q (q (q (w 0x189c1af81c5056d 0xd1c1a6809b0016 0x332041c00300fa 0xb40308083076e) (w 0x4c03e830f00ae 0xc03580110096 0x26c005862701a6 0x2e00482768007)) (q (w 0x178a008c00907a5 0x2408b402d8012 0x20e00483f280c3 0xed204cc0091281) (w 0x241ec409b8012 0x35e00485ae813f 0x16ea072c0091021 0x2420440f58012))) (q (q (w 0x416004835a81ff 0xa22085c0090ec9 0x24074410d8012 0x43e004829081d3) (w 0x1dda089c00902fd 0x240fd41158012 0x2600480d0822f 0x204a068c3970c59)) (q (w 0x18b20a7c8a70006 0x203a0b6c6c30aaa 0x213a0bfc26104c6 0x18b20d9c26104be) (w 0x10ec41b41bf8736 0x7ee06f862c83c3 0x1a240b6c1b102d9 0x1b0c46c8710842b)))) (q (q (q (w 0x9d638886c28447 0x9de12f825d0445 0x3920bfc89502fd 0xaa41fa42898e32) (w 0xa2e15e82cd01ca 0xb602682950059 0x225a148c04d0131 0x98c12e85f905e6)) (q (w 0xf8c030429b8d92 0xcbc0b5849f0382 0x1c4446986bc8383 0x5ac46942a98d86) (w 0x23040a888d28557 0x98c12f82ab0d96 0x1aaa155c2150536 0x9d20bfc2ab02fe))) (q (q (w 0x88c35e42ab8af2 0x5fe12f825d02fe 0x5fc19787f10429 0x9d435e417f8536) (w 0x15e412f825d02fe 0x544154417f8e2e 0x15e40bf86cb1182 0x97c12e829b0e2e)) (q (w 0x7d20bfc21504c6 0x16520e0c32f0382 0x3441f44215857a 0x98412f825d0636) (w 0x3441ba42238d7e 0x9742fc858501a3 0x1afc361827584c2 0x18b407b85c48553))))) (q (q (q (q (w 0x97c12e840d071a 0x1af2157c2a90d86 0xaa415e82af025a 0x1a5a096c17f0d2e) (w 0x1b0a154c17f0102 0x1a5a111c2a90446 0x88e111817f0156 0x1a5c1118137071d)) (q (w 0xaac2d9413782fe 0x97409b86c9112e 0x1a5c055826304be 0x22b4472413782fe) (w 0x19dc362826704ba 0x4b436082650002 0x2222000c6bf037e 0x1b04130825f03f6))) (q (q (w 0x6fe09b86ab025a 0xac0df804b0cbd 0x224c44b404b8d7a 0x35c04386c90762) (w 0x97c12e807f0ed2 0x5fc34b826104c6 0x435e812d0d82 0x20406b41bf8096)) (q (w 0x163c3b188970d92 0x12c0df865f0366 0x98c12e86bd0002 0x4b4360817f0d2e) (w 0x613b81370d56 0x1d1a025c8d90601 0x183c18e886d071a 0x1da406580d301fa)))) (q (q (q (w 0x1a5c03f825f04ba 0x14641c4412d82fe 0x2841fb84e5002a 0x1a5c03f80010146) (w 0x4b609680a182fe 0x1af402782170d11 0x183c0698769025a 0x1fc05080cb01fa)) (q (w 0x1afa050c17f0d2e 0x28636180a104ea 0x413082631131 0x9742174001838a) (w 0x13d434440cb84c6 0x46406586c90f4a 0x1afc03f80010426 0x28432380f104ea))) (q (q (w 0x1fe361817f0d2e 0x98412e80d10d7d 0x96425980be8143 0x28205fc559060e) (w 0x1ac05f858905ee 0x197c07380010f4a 0x1a5c09986c300fe 0xa6c0b6868902fe)) (q (w 0xcc04a80bc8003 0xd941eb84cc80ff 0x18d43af8666812b 0x10a41c284968143) (w 0x34618983fa8197 0x131a078c0a90779 0xf1c096c00104a2 0x4de0da81b70492)))))))) (q (q (q (q (q (q (q (w 0x20a0b6c1e105b9 0xe2a041c299055a 0x233414c83db068a 0x401a84d082ff) (w 0x6fe03580d68367 0xe4c00d80911161 0x17bc39f85ff1012 0x12e20f0c001066a)) (q (w 0x7ee2208429053e 0x85e0e284a705b9 0xec400d88550ab9 0xe4442b87310756) (w 0x88e00083350732 0xc5c03f85770ae5 0x1c5c3ad884509d2 0xa7c23b425d8002))) (q (q (w 0x97e00083ef0ae6 0x2ee10187a30175 0x1d6a130c53909c5 0x67a131c31905e2) (w 0x7fc1bd419f88c2 0x40aa41ff8aea 0x996000859682ab 0x137a133c00109b9)) (q (w 0x40bd42758002 0x9de00083cc82f7 0x1eaa14dc0010ac5 0x42b242a98002) (w 0x9a600082688557 0x1352156c00109a1 0x404242af8002 0x30e00080c2810b)))) (q (q (q (w 0x15da15bc0010b15 0x437442c78002 0x24e000809285a7 0xf22170c00107cd) (w 0x40a942e78002 0x89e000822682a7 0xc5217bc00111bd 0x427943018002)) (q (w 0x75e00081d6861f 0x55a18ac0010641 0x42b941578002 0x60008624862f) (w 0x156a016c02d10b5 0x209a18cc2b30c52 0x2d4045431d8e5a 0x95c11081908117))) (q (q (w 0xc8603c85fe84af 0x30a19fc2bd0775 0xaec3ac845502ee 0x6bc017819082ef) (w 0x1c5c24680d4835f 0x35603882b30ab6 0x18e14e82db00c5 0xd0625e848d0405)) (q (w 0x14ca1a6c0810131 0x72c0f642bf857e 0x143c11f84ad00ce 0x48c28e82af04d2) (w 0x48e15684d880cf 0x31a0e5c0e70cb9 0xa0402540c7884e 0x2ee03680ba8097))))) (q (q (q (q (w 0x18ba0f6c3b907d9 0x2ee34c81cf0176 0x9a62d8877f04a9 0x2f2157c01f061d) (w 0x13a424084fb063a 0xb5c3a9431d8e2e 0x1c5c2bc831305fa 0xa7c15683168627)) (q (w 0x1fc04883a905f6 0x9741ce82a88123 0x1c5c274807f058e 0x7e40f7832685f7) (w 0x7e6126885a83df 0x133a01cc0390f91 0xc9e37d86b30a52 0xd6e1c485190715))) (q (q (w 0x1aca177c2ef01e5 0x51408941cb8396 0x1f72089c1a5034e 0x20a4005414585de) (w 0x6960db84d88017 0xaaa177c04710b5 0x3f41b3435f89c2 0x95c00d82b686cb)) (q (w 0x14c43f485510f92 0x4141c54257899e 0x10410741058712 0xdb43dc85f8856f) (w 0x13c00180ce86cf 0xdee43c82fa86db 0xdfe3f48599004e 0xf1404882fb0bfd)))) (q (q (q (w 0xe7c3a984e90af2 0x1b642f9831b0e2e 0xe0640c87030d0a 0xa1615485170509) (w 0x176c25781e90ab5 0xb8423f43858536 0xe7c3f485c7096e 0x100a1c5c3ef073a)) (q (w 0x92403285cf084a 0xa6c2d482e7078a 0x19608484e10ac2 0x72410188b30929) (w 0xe2c25d813b00ca 0x1fa42f087030d0a 0x133c2a185f70fd6 0x1b9c1ce839f071a))) (q (q (w 0x12ea09dc179072a 0x12ac096424988fa 0x209c09d87530492 0x1c0c342839d04b2) (w 0x4ee3f485e10aa2 0x8601080231181 0x216a0b2c16510b5 0x18fc42d41f783ee)) (q (w 0x98e131873e8493 0x193a0a5c14b10b5 0x20cc42d438b87aa 0x16141a08376871f) (w 0x22021a0c72f0a7a 0x18a000c4430002 0x21143ad86d30cf2 0x17fc39f801b04c6)))))) (q (q (q (q (q (w 0xde438b858706ee 0x1c5c43985870da2 0x98e450885a80c7 0xa741988517062d) (w 0x21143ad858709fa 0x1cec37543178e2e 0x221429580bc8663 0x1c5c2c884e90e1e)) (q (w 0x4be097835c86ef 0x9d21aec3950be5 0x78438782f700ea 0x164416042f7862e) (w 0x1b5a18bc71705ee 0x25c18b43798be6 0x1bc43de87090d72 0x1d6a18bc66d0d06))) (q (q (w 0x186c28443938646 0x1a7c34a864505ee 0x1fac2f687170b22 0xcc217bc3350bee) (w 0xbdc03c856703c2 0x13a43f582d90bda 0x15c19a87170bee 0xbde3d381e283c3)) (q (w 0x1a921cbc11307d9 0x6ec0b3439990ca 0xe6e18d85a482cf 0x7b609981ed072d) (w 0x17fc05e806b0056 0xbea1cbc71709d2 0x21e435a869507be 0xbee35987170b3e)))) (q (q (q (w 0xaa415d82b10559 0x13a403f86a10d4e 0x20c02b43a78e2e 0xac0df43a980f2) (w 0x4e40ae8226837f 0x120447485cf0482 0x1b6434c850904d2 0x1b4c33c86ad0ae2)) (q (w 0xeae2678543016a 0x6fe01381bf0a11 0x15e442d8091072d 0x1c5c27a875309d2) (w 0x1ab4359831b0be6 0x24635886b50cea 0x1e921dac097072d 0x2041fb43b780d6))) (q (q (w 0xed410843b98266 0xdc1cb885a876b 0x1bac11285f2806f 0x2441da83c78d9e) (w 0x156c0e481368123 0xe7424082fb104e 0x180c35686950d66 0x9721e4c6b50cea)) (q (w 0x215a12ec37f073e 0x21c420a84b711ba 0x11dc38885ed05c2 0xe241c38279065a) (w 0x1fac0358057036a 0xe7424085790b8e 0x1d4c310838d073e 0x1c5c3f485f7004e))))) (q (q (q (q (w 0x25c05d831b0be6 0x89a05dc0910792 0x12041bfc033036e 0x1bd413482410a12) (w 0x2ec368869f0cfe 0xf1c04883c9012e 0x9a60dc82ea8177 0x21bc1c6814f05a1)) (q (w 0xf1e05d82eb8d66 0xe341ca814f00ad 0xf1a1e6c86f0793 0x11c0ec43c7876a) (w 0x9a430a82110266 0x7661e380bb0fd2 0x6fc1e3c86f0d65 0x108c0f0814f071a))) (q (q (w 0x6fe0ec80bb05da 0x2ec0df83cd0dd5 0x100c15283ce8177 0xab413a85930b52) (w 0x164c00f82ac837f 0x1ac1e781d30182 0xffc31182a5092e 0x17b42678307025e)) (q (w 0x1c5c2c883b105ae 0x74e04b887f066a 0x17bc14f83910509 0x133c18388b51012) (w 0x1c5c2c883b105ae 0x6fa0ecc87f066a 0x1d40c8874f004a 0x216c0d881d9016e)))) (q (q (q (w 0xb642f682d703a6 0x14c42c887eb0762 0x133c38b85f710fe 0x25c19a80d901ce) (w 0x51402b80df0c56 0x37c31984230176 0x8ec31540258176 0x51402b807901be)) (q (w 0x9605d80250c4e 0x216a05bc25d004d 0x23cc15540bb83da 0x37e19787f281b3) (w 0x156c1ce81e7026d 0x17cc17d8481104e 0x1acc34a86750d6a 0xe9c2e583808323))) (q (q (w 0x20c1c3826f065a 0xd541ef862100ae 0x17cc38785fd071a 0x9c03580970636) (w 0x1c5c2c887e90b32 0x90411f81a48107 0x1a7c4138481058e 0x206c041867f0dea)) (q (w 0x142401385f70066 0x20e01280910322 0x164436c82c1061d 0x38c1d48073067a) (w 0x1424013870f0e2e 0xe7435686790da6 0x13d4139886f073e 0x20c2b886d10d32))))))) (q (q (q (q (q (q (w 0x20e0128091016a 0xe24238827910a9 0xe7402b806b0486 0x209c2bc838d073e) (w 0x17cc1398753077e 0x20740c8c6b10e2e 0x20c36786eb0d3a 0x37c10840838122)) (q (w 0x20c1da82ea8123 0x6fe1078210834b 0x121c30a848b0421 0x133c3f4853104d2) (w 0x69404180250122 0x74e0238260834b 0x21ba0ecc2eb0105 0x5b20f0c69f0f4e))) (q (q (w 0x140c0e2815f0e5e 0x150448385350232 0x25c19781e10752 0xcbc0ec814300ae) (w 0x960d28083004a 0x216c0e980e30c2d 0xa4c1c684f510de 0x1e4013416d829e)) (q (w 0x20c0b6805703c2 0x960ec8025034a 0x35a0b6c27300ad 0x1ac1e58615008e) (w 0x13d41df80e310b6 0x69401286b10d3a 0x4cc2ab40258106 0x9640680248107)))) (q (q (q (w 0x149206bc1a90341 0x14ec3fd41a584ce 0x216a0e9c51f0b4e 0x17cc27a82d10772) (w 0xcea0ecc6ad0d66 0x125410181d300be 0x21c425b806503ce 0x1fac0da81b705c2)) (q (w 0xe7c1ce85c70a86 0x1d4c3108481104e 0xf1c3f484cf0bee 0xc6c33a86b509ea) (w 0x108c0ec86950d66 0x1ab42278025074a 0x4cc0cf83bc80cb 0xf0404381a9025e))) (q (q (w 0x1d4c01b848110b6 0x67e012831b09ea 0x15a402286730a1d 0x2154019828702c2) (w 0x239c11f82770626 0x21c420a84b7104e 0x15e40da81b705c2 0x12041e085510b8e)) (q (w 0x1c5c310839f073a 0x17cc27a87530fd2 0xe94211819f0636 0x1160328025089e) (w 0x114070c0e110dd 0x13d4097885a808b 0xcb424b83ff025f 0x21c10f864f0e36))))) (q (q (q (q (w 0x154412a80370486 0x6dc290419f8fd2 0x12040e9c241047e 0x7660e784f504aa) (w 0x1fac0cf81e78d3e 0x133c2fb85510a86 0x19fc37a86d10fd2 0x942118065008a)) (q (w 0xad42bd80ac808b 0x1fb40d885270e56 0x1d6a032c31b016a 0x216c06f81c105a2) (w 0x94359831b00ca 0x43a032c045065e 0xd7402b40df875a 0x11cc07f80df021f))) (q (q (w 0x37e0228025065e 0x1cfc07fc1b506fd 0x1a7c1d4819f8902 0x37c33f86f50122) (w 0x242032c04500ca 0x7d40b64091808a 0xcbc03286d10122 0x842022c025008a)) (q (w 0xd02022c045049a 0x1f74022406580f2 0x20d43594045816a 0x17f432740918d5a) (w 0x10aa01bc0370112 0x166401b86d1011a 0xde1e080910fd2 0x15442cc8171111d)))) (q (q (q (w 0x190a06fc0570fd2 0xe2403583e10476 0x420e0c71709d2 0xfe41c681c1051e) (w 0x37c2a88599111e 0x9401b80910fd2 0xde01283d50782 0x2d401b83d501b5)) (q (w 0xcdc0974037804a 0x91448140df808a 0x23e4359412f85ce 0x7b63f485990d5a) (w 0x9e438882b501e1 0x1c5c2bc80b50382 0x2152078c5f3071a 0x21c20e0c2df0f76))) (q (q (w 0x9da107c415082e 0xd541d280f1015e 0x83c2f985990bfa 0x15c0e087e90b8e) (w 0xf7c2fe85f3072a 0x171c2cc8337004a 0x11438b85790fd2 0x9640e781d281e3)) (q (w 0x19e434c84f50856 0x1fa42a880f10da6 0x3c621185f90a7a 0x12040e781d304a9) (w 0x19fc37a81e68383 0x154429e81ed01e2 0x108c06f87e90bf2 0xde05a87dd006e)))))) (q (q (q (q (q (w 0x37e02283371216 0x17e41ca806503c1 0x1a7c0e785a080cb 0x14f406f82eb00ca) (w 0xcdc0a180570bf2 0x2d43ee8037008a 0x1fa42a888e6806f 0x1fb4041885a80cb)) (q (w 0x2d415e82c30056 0x1acc18d857f0d5a 0x9401b80450d5a 0x19c41a283b68107) (w 0xe5c1e080870776 0x85402b8395108a 0xdc01282110fe6 0xf5446a88c081bf))) (q (q (w 0x22412a864f0442 0x1fa41cb8551010e 0x216c37d87f307fe 0x20c06f80f189ea) (w 0x2d43ee8045004a 0x74e03c83be8107 0x21ba0f0c7fd078d 0xefc035849d071a)) (q (w 0x74c17b41e7828e 0x940f081e700ae 0xafa0f3c083006e 0x4240fa826707fe) (w 0x1cc02b881b047e 0x17dc41381b5036e 0x1a7c240819f03a6 0x1acc33f86f50da2)))) (q (q (q (w 0x11401281e70df6 0xd5a0cfc083006e 0x9d416985dd088e 0x90410f82530066) (w 0x71c0e687e90bc2 0x209409241cd8ab6 0x6d40db84d90a36 0x7343f485510abe)) (q (w 0x156c29e81c70f9e 0x1e433f86f50bf2 0x72c35780e70c4e 0x20c0cf814500ae) (w 0x20e01b8423016a 0x39e2ff80870ce1 0x1aca092c1010545 0x9402280df01e2))) (q (q (w 0xc6206fc0b50fba 0xaf41c6886100d6 0x39a078c14f028e 0x3c402b83950346) (w 0x20c0128037016a 0x74c02b414781be 0x51c359869f01e2 0x9401b80df0106)) (q (w 0x39e1ca80e681e3 0x71422883fd0229 0x175c31380790ab6 0x37c078814500ae) (w 0x2d401280370106 0xde04285fe804b 0x1ac435685f10d65 0x21614b86ea8107))))) (q (q (q (q (w 0x2da06fc45705d1 0x234081864d0ca2 0x223c2d888e900ca 0x1fa42a8808b0106) (w 0x133c27587170b22 0x156c0b9854c80cb 0x120412a87df023e 0x1aec35c861305f6)) (q (w 0x1ac435a86750d5a 0xbcc3f4855103fa 0x942fb881b0bf2 0x1b3a032c065015e) (w 0xb9c06840838756 0x91408484e10536 0x2360d0885a8117 0x21c044820d0c9d))) (q (q (w 0xe74255813681a3 0xf1c24082550fc2 0x1fa42a885e101e3 0x1ad433a86b30d62) (w 0x20cfc025028f 0xe5440e85f30cf2 0x175402b82d90c42 0xc6c0bd41a18bf2)) (q (w 0x78c2fe83df073a 0xfc435286990d42 0x166427a885b0342 0x71e01287e90b8e) (w 0x15c4049820f09b1 0x67447441cb816a 0x40409c81cb017a 0x6a411f82410232)))) (q (q (q (w 0x216c24082550402 0x15440e381cf09ea 0x1c5c27487e90b8e 0x88a0cec5f90a7a) (w 0x1d419a83490502 0x5cc10e8160838f 0x1d9c47484810956 0x71c02b83f10d3e)) (q (w 0x1a34013807f10b6 0x19fc37a86f90da2 0x2d40ce86eb0662 0x13a43f485e10aa2) (w 0x1c5c2c885870af2 0x58601285f90a7a 0x5b20b9c07506ed 0x7ec3aa419d8696))) (q (q (w 0x8ac1e1848f091a 0x7c00e85e50762 0x1c5c2c887e90bc2 0xb120e3c5f905e6) (w 0xec15884f10a6e 0x5cc0e384f5061e 0x1424013870f04d2 0x19cc34e8645087a)) (q (w 0x943f486a50d42 0x24c37684d88077 0x62c0464093812e 0x24c05e88e90056) (w 0x90408c81010272 0x95410081a9047e 0x67401d81cf0902 0x1c5c27487e90aa2))))))))) (q (q (q (q (q (q (q (q (w 0xee17685f90a7a 0x9e43df84fb0901 0xac2fc82f3020a 0x1d416b852a811b) (w 0x15a082c87f10ce 0x9c0358105011a 0xcc433f86f90a12 0x584176803b0dd6)) (q (w 0x113c01287170b22 0xe7c0bd4027833e 0x1ab201dc5c7073a 0x41601286b90412) (w 0x11fc3068311054d 0x11ac3f485c704d2 0x4141e882cd08c6 0x9c1b486b9087a))) (q (q (w 0x22940314105804a 0x15c08783950dae 0x704352406387e2 0x1fa42a886ff0d06) (w 0x5ea0b9c5f90a7a 0x17cc2fe83df073a 0x5ea0c5c20f0636 0xe741cf812d062a)) (q (w 0x120412a886f047e 0x10f4389818b0da6 0x13d442d806302e6 0x171c2cc8551089e) (w 0x4142fc82f30fd2 0xc443104063804a 0xf441f8878f00ae 0x21c08b417b86d2)))) (q (q (q (w 0x1a9430e88e9008e 0x676188878e822f 0x45c21e819f88fe 0x11ac0a8826902f6) (w 0xf44166846308d2 0x4143f485c700c6 0x18e012802706d2 0xad440480b90095)) (q (w 0xf5438d83bd065a 0xa0404380890c9e 0x11ac180847e8097 0x12a411e84cd1206) (w 0x9541ea84a70956 0x1b4444787670902 0x1be421e86f50cfe 0x17842e38551004e))) (q (q (w 0x2e601280630fd2 0xb34231846b033d 0x1fa421e85c70172 0x941b480630df2) (w 0xfc41084027804e 0x19434a40638342 0xb1c01b4065804e 0x20f415482ab00ce)) (q (w 0x4040da81b7057e 0x16d4240839d0802 0x83c2f985fd02e6 0x20c1ef806502c2) (w 0x171c2cc806309ea 0x206c2fc82f30fd2 0xde01280270bee 0x15c16c8195062d))))) (q (q (q (q (w 0x2d42fc85d50696 0xdc1768025004e 0x19d407886b080c7 0x1fa42f085510d6a) (w 0x1613c800480cb 0x1a941b0864b112e 0x18c2fc82f3016a 0x18e0128027006e)) (q (w 0x23a405e815d061d 0x404039813b0126 0x6d40db886f047e 0x13d412a82010406) (w 0x9a403181cf0902 0x154401b82ed00ca 0x14f438b84e90fd2 0xde01280270bf2))) (q (q (w 0xac415683330551 0xafc2e5827d107a 0x164436880850f3e 0x19fc37d86eb0e2e) (w 0x9e4015884b0dea 0x1acc37c88970a12 0xdc3e386eb0662 0x17dc40d85f905e6)) (q (w 0x216a01bc025004e 0x12a413b406387e2 0xde40f284c1015e 0xe5405482db0646) (w 0x15c13881710c42 0x2d427a885b07e2 0x9c3f485e10b32 0x19601b83a5004a)))) (q (q (q (w 0xe740da808b04ed 0x20f42408255023e 0x24434a860307be 0x1aec35c86130d5a) (w 0x16642a886b50cea 0x20e2fc82f30fd2 0x20f40da81b700cd 0xc6c2fe889f057e)) (q (w 0x1a841b085b507be 0x1fa42cc86a70d32 0xbcc21e87131036 0x100406540678bf2) (w 0x15c035838d0276 0x9cc101808590de 0x5cc21e8067039e 0x14f403284f50106))) (q (q (w 0x206c2fc85d505e6 0xe9401280270bee 0x14141414065806e 0x1f841cf81b503d6) (w 0x47c240825504e6 0x184c34a83c704fe 0x154435a86750d72 0x17e417987e90bc2)) (q (w 0x1a0c0ec86a480cf 0x14f43f485510dfe 0x20f42df40838bf2 0x18843a9834f073e) (w 0xbb418881150eb6 0x8fc018817c8117 0x842018c11d1182 0x225c13c808b0e6e)))))) (q (q (q (q (q (w 0x1a9c350860b06c2 0x1fa413485f71036 0x942fc82f30106 0x9cc04283be8117) (w 0x20c21e808b039e 0x19417681bf00ce 0x9c2fc85d505e6 0x35c22d4065804a)) (q (w 0xbc417a885b090a 0x1fa42e386d109ea 0xc42e840678056 0x1fa42e384f702b2) (w 0xac03382ed0896 0x16d439080bd0232 0x19fc37c80d1112e 0x1943e386fb0d66))) (q (q (w 0x175440d8037074a 0x17e42fb84e905e6 0x9e01280270e2e 0xc616a846d08fd) (w 0x9543f081eb026d 0x1ad4432839d0902 0x154435886b90cea 0x1acc01287e90bc2)) (q (w 0x1bc41128864806f 0x9401b8331012e 0x4342fe86ac806f 0xcfc1d781ad0782) (w 0x1acc432838d05a2 0x9435c87e90b32 0x90412b4065804e 0x1c6c3274067847e)))) (q (q (q (w 0x22e0e9869e810b 0x17f41c683f50c91 0x1c6c07a83c1108a 0x1fa42cc82bd067e) (w 0x9dc1ac82b28123 0xeec1968375053a 0x5c40f283c105b6 0x24402b83950c42)) (q (w 0x17842cc8089074a 0x19438b85870fd2 0x2460138037010e 0x17440d8815900cd) (w 0xb3437d82b710b6 0x1be437a804b0da2 0x2241c583bd011e 0xaf402b8025010e))) (q (q (w 0x21c0448085004e 0x21415e80570116 0x21c03280890122 0x151201bc027006e) (w 0x1f840db81b503d6 0x1784240882710ca 0x19d435a80270fd2 0x1aa2025c0250d72)) (q (w 0x17741ab4065864a 0x3fc240406789c2 0x1a9c46d8698810b 0x4c408940898d3a) (w 0x76c109408b8e96 0x13d442d81310116 0x2f401585ff00d6 0xdc013871709d2))))) (q (q (q (q (w 0x1a9405b86f08117 0x16640c5820f0d06 0x362047c7e90b8e 0x209c240839d073e) (w 0x1b4c33c88650e1e 0x23e04786d70d9e 0x10f438986f50109 0x2f42fc82f30c76)) (q (w 0x17fc036871709d2 0x642036c69f0da2 0x1c5c2c885cb0636 0x6dc1608226810b) (w 0x21436786d30cf2 0x224240825502f2 0x1fa42a8836f065a 0x1c5c27480bd0b22))) (q (q (w 0x1b4047844f0816 0x12c01380250116 0x1ac04c404b806e 0x13a405e802b0bfe) (w 0xdc025816d0e2e 0x1ac04686f880db 0x15c0378634810b 0x1c5c27480bd010a)) (q (w 0xdc012806d0bfe 0xa4442d404b8096 0x1be1ca839880db 0xb2c22e80950015) (w 0x44072823d05c6 0x127441482550816 0x2d40d182bd03ea 0x1fa42a880270096)))) (q (q (q (w 0x9404585ff00d6 0xe34206400b806e 0x6740c040119192 0xde01f885a804f) (w 0xd3201fc3a310b5 0xec3a9404b809a 0x88a01dc7e90be6 0x13a42fa828104f6)) (q (w 0x1c5c2c885870af2 0x2e406800a810b 0x9e444b804709f1 0x962023c3090616) (w 0xc6c356408b836e 0x216c0d481f0811b 0x1d3c40c8326811f 0x24e06a862a8123))) (q (q (w 0xe4a04ac7a70731 0xd0c0724097873e 0x16ac02381150652 0x9e16680270b32) (w 0x14f439f868f040d 0x55406340478bf2 0x81c21f81d10392 0x1ae435a81210b6e)) (q (w 0xbcc29e86bb0d2a 0x8c05640a98bf2 0xbe2011c033017a 0x13c14440338fb2) (w 0x155a056c2cd06da 0x17ca057c04f06c6 0x25c3aa40b588ea 0x100421e83c50786))))))) (q (q (q (q (q (q (w 0xbcc36b86d30d9e 0x145c42940b78bf2 0xbe431a40b984be 0x34649981e2818f) (w 0x13c2dc87190655 0x16e442d40d5859a 0x16e410805a81af 0x125c196878d1181)) (q (w 0xd7a06cc5f90baa 0x1ac06540e5853e 0x150c3e181cf0f22 0x17e42ea82f3099e) (w 0x48421e836681e3 0x1c6038862a81eb 0x24e02b82d10125 0x216a07fc16b10b5))) (q (q (w 0x13442d41058262 0x45609a885a809b 0x216a08bc12910b5 0x69c42d40498092) (w 0x47e099885a823b 0x216a021c04310b5 0x13c42d41298336 0x4c60cc885a809f)) (q (w 0x216a099c1bd10b5 0x20ec42d41358376 0x4ee40b885a826f 0x216a0aec92510b5) (w 0x168c42d409b8136 0x4ae095885a82c3 0x216a064c0c910b5 0x182442d416b859e)))) (q (q (q (w 0x5ce3da885a82db 0x216a028c05110b5 0x160442d417988ce 0x6463f9885a82f7) (w 0xf420ccc78b10b5 0x3a442d41898312 0x66e0f8885a81d3 0x216a0cec83110b5)) (q (w 0x141c42d419f8542 0x68e3c3885a8343 0x216a0d3c43510b5 0x49c42d41bb8f5a) (w 0x6f6400885a824f 0x216a004c00910b5 0x135c42d406980d2 0x706172885a837f))) (q (q (w 0x216a0a0c14110b5 0x5a442d41c783e6 0x2fe05f885a82d3 0x216a089c11310b5) (w 0x2b442d40c5818a 0x11e023885a815b 0x216a057c0af10b5 0x12c42d416782ce)) (q (w 0x35606a885a8097 0x24a0e4c14500ad 0x11d44324093828a 0x72e00586670cda) (w 0xee0ca81c90075 0x2b402a8015037d 0x62406a80d7026e 0x2b61b482c9059a))))) (q (q (q (q (w 0x464090804f0f81 0x20c2a181a90402 0x73c0fe84cf0902 0x1ae206ac1cb028e) (w 0x13ba06bc6b3032a 0x11a423582b5110a 0x16c40a8825108ca 0x1ac43e808711d2)) (q (w 0x156c2e3859109d6 0xda43f48717099e 0x72406b81cf0392 0x2b60e580ad01aa) (w 0x120408c81a90f81 0x35626785430b9e 0xec35640d7809e 0x1ad435986b9011a))) (q (q (w 0x13d402480d48077 0x2340c981c8811b 0x113c01d81cf0ab6 0x219201dc0ad0396) (w 0x23635c86b30ffa 0x9e145802700ad 0x1ff425f869107f1 0x2b635983650452)) (q (w 0xc443e080fd000d 0xfe40c081a90452 0x17a42ac859f04b2 0x15c168877d0bd6) (w 0x1943068027015a 0x1ae421e86b30076 0x1e41581cb009e 0x10f414684a50aa5)))) (q (q (q (w 0x1cf418640278242 0x10b42f382790f96 0x3e4168877d02b6 0x6c401381450392) (w 0x1ae421e80070242 0xbb401d800b0d66 0xe344058056800f 0x9e0e5886f04e6)) (q (w 0x6dc0da823f00cd 0x1fa424088270bc2 0x19fc37a872100cb 0x1c01d802700cf) (w 0x173407b820a800f 0x1e00381450052 0x15a4257835310b9 0x9e289850f0bb2))) (q (q (w 0x20943418241047e 0xe540ca8445088e 0x3d437c4029882a 0x12400a88fe815b) (w 0x15c1c6807d0712 0x1f6139848110de 0x72a07ac2430291 0x173401940f780fa)) (q (w 0xce14086df0c6a 0xec07b80670d65 0x1b4439080328077 0x5140e480590df2) (w 0x13d4003c0070076 0x72405680590067 0x1c92003c0070066 0x85c1004033847a)))))) (q (q (q (q (q (w 0x16602180d48077 0x1f0408c80710409 0x133c2a184810352 0x1064209849280e3) (w 0x58c02e81a4815b 0x81400e810302ea 0x14b439485cf0402 0x1760d888250242)) (q (w 0x1c40dc80430c19 0x10c43540718902 0x35606980f301d6 0x199a07bc2730ccd) (w 0xe3404d80f990de 0x35c07b409b829e 0x1c02282eb00ae 0x26e00380450136))) (q (q (w 0x199c06bc47501f1 0x1f0207ec007008a 0x454024819d123e 0x22ac30b41378a46) (w 0x1c09b80fc828f 0x274310814681fb 0x15c07b80590136 0x1c022809b03da)) (q (w 0x404290405981fa 0x173c120823f0272 0x133c2a188270902 0x73c2fc85d5015a) (w 0x3f63ee80588137 0x31209bc09300b1 0x34c0e7855b00d6 0x4dc07e8059018b)))) (q (q (q (w 0x99c00d88e880b3 0x1fbc0a98109031a 0x1dc120823f0b9e 0x156c0e4855f0a86) (w 0x13d40d881cf099e 0x3f632e86570cd2 0x54a09bc4f500b1 0x151c4748251031a)) (q (w 0x2b4080887d010e 0x175403580770b9e 0x133c2fc855b0a86 0x4da09cc1cf0392) (w 0x16407e81390126 0x11609b8007008a 0x1c022832f0295 0x150c01d405989ea))) (q (q (w 0x57a01dc4cf0566 0xec3ab81190876 0x1640a285cd065e 0x3c2003c045000e) (w 0x3e402b838d087a 0x2c336865d01ee 0x1d7201dc7dd000e 0x11604380a301ea)) (q (w 0x464103806b02e6 0x1c26785430896 0x1e4202cc04f039e 0x23a4043817300d6) (w 0x150c02c81bd02a2 0x1c2202cc007099e 0x166437d86d90316 0xeea049c7e90b8e))))) (q (q (q (q (w 0x175424b832d008a 0x223a022c1cf0bf2 0x1141e083d505fe 0x7f404980830802) (w 0x23402c87e90aa2 0x48a022c0070076 0x40402f81b5047e 0x173c3c88481104e)) (q (w 0x73c05684cf0a86 0x154404585f90baa 0x2dc02fc2bf0fd2 0x73c2fc85d5092e) (w 0x20c20085f71036 0x28e17f827303fa 0x125c051805f0da1 0x7f404980830802))) (q (q (w 0x17dc40d85f90baa 0x1c02c8045039e 0x8ea022c08d0076 0x16606980cf00d6) (w 0xac021809d01b9 0x1c5c2bc84c300b2 0x73c0a285f90baa 0x34c41580af01aa)) (q (w 0xee003803b008a 0xf0423d80330999 0x8400e83e505fa 0x124c19c84a702ae) (w 0x1c5c2c88579092e 0x11ac3ef85f90baa 0x206c15d845508de 0x1f7c33c40218bee)))) (q (q (q (w 0xea019c1030cfa 0x4842e7404589ea 0x125c0f4885e80b3 0x1dc151837102aa) (w 0x2a4090854b087e 0x1ae430985b70d76 0x133c29881fd0d6a 0x1c2fc85d505e6)) (q (w 0x174384405f8076 0x150c29887e90aa2 0x17601d8007099e 0x8ec04386870fcd) (w 0x17c02e860500b2 0x150c0fe80450392 0x7b201dc03b099e 0x197403880570286))) (q (q (w 0xec0038337004a 0x94211809a804b 0xee3ee80258076 0xea021c04301e5) (w 0x96012882b018a 0x9201dc1030249 0x166415804589ea 0x90403b811b0245)) (q (w 0x6c11d82a3047e 0x2440ac86050166 0x17540568531103e 0x1c26781cf0bf2) (w 0xec02c81b10392 0x11401284cf0a62 0x20ac0f086b28037 0xc7c22982fc804b)))))))) (q (q (q (q (q (q (w 0xbe0d78483005e 0x19a4022c43d00c9 0x11202cc66d0cae 0x6e430e86190c0e) (w 0x75443240458902 0x177c02283650caa 0x16402b87e90aa2 0x11600d80250016)) (q (w 0x94022827300cd 0x65433640458036 0x1d9a02cc1c90cce 0x21ac253865902de) (w 0x156c0e284a105ba 0x1fa42f0840b0036 0x1ac00381c9028a 0x1640698043019e))) (q (q (w 0x18e202ec0450016 0x8f4372857d08d6 0xacc41284a70052 0x6c401c877d072a) (w 0x171c2a8801b03fa 0x1c5c2c387e90bc2 0x9402e81590392 0xa60038045103e)) (q (w 0xf2401cc0b50cc1 0xa4005866701f2 0x18041d0886e808b 0x185a02ec3650c2e) (w 0x17402b82730336 0x177c0d481b90292 0x943f485510902 0x11627a80450052)))) (q (q (q (w 0x1f7402181150895 0x17600380450052 0x145428884050b85 0x9da02fc50b0a1a) (w 0x56434d84590572 0x1d3c03b81b280cb 0x11b423c83850552 0xacc222835900ca)) (q (w 0x206c26785310eae 0x111401340658bee 0xe543be81e50566 0x1c5c2c387e90bc2) (w 0x994472817c804f 0x11141b9846d003e 0x10141ab852f08b6 0x4242d4856b0bba))) (q (q (w 0x178401386f509c2 0x17dc40d87170b0e 0xa8c08d81b10e9e 0x8fc267853102b2) (w 0x1fa42a888250482 0x83c032857c804f 0x1963f485c7072a 0x17c169884701f5)) (q (w 0xbc01a80650dea 0x90c11f8241004e 0xa8c412874f0236 0x724211803b0362) (w 0x14c43f485c70aa2 0x206c38b8579099e 0x17440f81590bee 0x6c014800b004a))))) (q (q (q (q (w 0x15a003c007008a 0x19b4333804b032a 0x6e00580070cb6 0x41401f80090331) (w 0x1c00d801900f6 0x6600380188013 0x2400583cd0ccd 0x6403d80ba8037)) (q (w 0x26004801b009e 0x34c3ee8043115d 0x2600380090c4e 0x6e00480070c61) (w 0x6c42084f50011 0x2c33380390013 0x2400380d08017 0x43c00480e08037))) (q (q (w 0x2a004c01b00c6 0x18c34f40198032 0x172425f401b800e 0x1c34f83b30e42) (w 0x6c02b87e90bc2 0x2627a80090016 0x14410981db0225 0x2c082807b0092)) (q (w 0x2627a80090032 0x34c40a400b8fba 0x1c00486270016 0x1c0798008800f) (w 0x262e68670800f 0x98a005c21b000d 0x6600387e90aa2 0x3fc0d580db04c5)))) (q (q (q (w 0x6e00387e90aa2 0x1e542a781110999 0x93c20383d50e36 0xe22012c007014a) (w 0x21141c683830006 0x8f411b84b10782 0x1c0d6810d104e 0x13341e081708007)) (q (w 0x1c11b8057096a 0x1e54088800301de 0xe00387e90b32 0x264013c21902f1) (w 0xabc33d4029809a 0x1a94353807504d2 0x159c05e85ff0ce6 0x21c014805701ee))) (q (q (w 0x54417687e90006 0xe00d84cf060e 0x225c254829f0b7d 0x1d9c432818f0062) (w 0x1bd437d87210f8e 0xc34f86670df2 0x1fa42f085c705da 0x133c2fd85bd0ec6)) (q (w 0x4bc2fe40038036 0x1b5c240825507be 0x1c6c22f88fa8053 0x93c3b8840707aa) (w 0xef2017c007014a 0x36415a81c50996 0xa201ac0071182 0x17b401a84130802)))))) (q (q (q (q (q (w 0x16642a887d5065a 0xd62fc85d50fd2 0xe6003831d0cc1 0xe3444f874711fd) (w 0x46401c85f30636 0x17ec3b1843d0b6a 0xe43ff80568077 0x17ec3b185b50076)) (q (w 0x1a0c37f80288073 0x154401a82330072 0x5240a887e90b32 0x392014c007005e) (w 0x10a425584a9048e 0x22c12a88650062 0x19fc39087c70ece 0x52401486f90dea))) (q (q (w 0x15440018093005e 0x1d8c3f485e10b8e 0xe00d85fb0b7a 0xc06d8025005d) (w 0x15441c740038036 0xa606d80258fd2 0xc0d580db071d 0xe00387e90aa2)) (q (w 0x1a018c4ff000d 0x3fc003403583ba 0xee05280068073 0x1a01fc0a7000d) (w 0x8d400340438466 0x14611c8006808b 0x1a02ec237000d 0x77c003405f849e)))) (q (q (q (w 0x1960b2800680c7 0x1a033c22d000d 0xdac00340718462 0x1de0ae800680eb) (w 0x1a03dc00b0185 0x5ac0034083860a 0x2460b68006811b 0x1a04cc1f7000d)) (q (w 0x1f6c003409b8356 0x29608580068147 0x1a053c489000d 0x3a400340a98936) (w 0x2be2e08006815b 0x136a059c19f000d 0x19ac00340b58016 0x2ee1248006816f))) (q (q (w 0x1a055c0ab000d 0x92c00340c3880e 0x34600581d6818b 0x1a006c00d000d) (w 0x163400340d58ade 0x3860dd800681bb 0x1a072c127000d 0x16b4003406980d2)) (q (w 0x106020800681d3 0x1a078c1c1000d 0x4f400340f38282 0x14e029800681eb) (w 0x1a058c0b1000d 0x2c0bb40fb82d2 0x1e3c1800681fb 0x182005c00b0041))))) (q (q (q (q (w 0x3d404c80218276 0xfac043802b0133 0x7403d40f58ace 0x60c1a884cc803b) (w 0x30c1ea87950e36 0x23fa03dc03b00be 0xcfa061c11905de 0x39a07fc40f098a)) (q (w 0x3fc02b809500f2 0x15c2b3809481ff 0x3fc0438043007a 0x25626783070816) (w 0x129c068840f00ad 0x34634f87670c9e 0x133c03d840b012a 0x4b204ac7e90bc2))) (q (q (w 0x12041ce8245025e 0x3e44138641012e 0x25432b86690cce 0x1ee00d800300f6) (w 0xf601e8043045d 0x178403c80e701a1 0x1fa426782f701ee 0x4cc0d3409580ae)) (q (w 0xf4017809481cf 0x6c205800300f6 0xeb4016840c805f 0x34407a806e805b) (w 0x133c2f0830701ee 0x26c01680570fd2 0xbc001801b0816 0x1be0268098805b)))) (q (q (w 0x1d9a03dc76d0dad 0x16642f0807b0022 0x102c20784a70fd2 0xc00d840b012a) (w 0xe017809b005a 0x1fa42a888bf00a1 0xe3ee80028023 0xde2016c04b0081)) (w 0x71424b84010e46 0x9c43ea8491065a 0x17c5f90baa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2332724721747608004249684594130975),(1,1035948323033563182),(2,1053962173464240143),(3,11946664090),(4,66196584523972169770991638),(5,2332742054721804996918910787108896),(6,12282093682),(8,11409768480),(12,15770959904),(13,129207314399278),(14,207189775000682511),(16,810742502336348206),(17,100955857912324294663462923),(18,11408883744),(19,10133815328),(20,93469092839470),(22,13893034030),(23,318542515185235007943004379043599390982176),(24,100066967896179),(25,109415830383344830013825059),(26,12148170866),(27,9731956782),(28,15771983918),(29,14698127515),(30,70730499362183653157593202),(31,14698143899),(33,12013887643),(34,12617924778),(35,53194765430097064021450774),(36,10671480878),(38,13892706350),(39,113810124955694),(40,12617859226),(41,986405979695603827),(43,1753174),(44,126454440665118),(45,7600770180441679593502),(46,12617924762),(47,1548445),(48,12081004712),(49,12282388594),(50,11611234350),(51,12685041835),(52,12282224686),(54,118211392749614),(55,113810863243310),(56,12684976283),(58,124258908299378),(59,1022413883913125934),(62,87417684344864),(63,10551947481160811274251),(65,120409141100703),(66,284757342565251230070105980959),(68,856725237389638863758578597914),(69,21475172384),(70,1058470171877425198),(71,127003324194862),(72,129203757498414),(73,1053968770467184672),(75,6510157856),(76,93468824289326),(78,13825605713),(79,14832697501),(80,711621521373921306),(81,12416622746),(82,100617327837352),(83,103366375325810),(84,101167352037490),(85,12281856078),(86,846769099258085422),(87,10738720925),(88,66497856874319423049252979),(89,129205233991726),(90,4206308039007634997280),(91,129758144512046),(92,30510039908002542827154213493213548028575454150728),(93,129203958825006),(94,1288047087694594062),(95,15975627990661530378262),(96,1288046537603203086),(97,932324840747417639),(98,15235260584),(99,1540283854957887543),(100,11812552750),(101,61484056442545548688442607980019204146),(106,13356163186),(107,86867928416286),(108,66194370739048437453832234),(109,10604478497),(110,1040440377856041074),(111,579425459663894030720105799722),(112,129205972090926),(113,253969),(114,1058446529088340014),(115,11342585902),(116,1017933376915955826),(117,1277985),(118,927827291655487521),(119,1548320),(120,15771820078),(121,8523418179786486661166),(123,86867257327646),(125,14429708334),(126,896300930824261719804348612618),(130,12282290222),(131,199018853261347),(135,117654254379040),(137,833264898251276334),(138,15503515694),(139,11342766126),(142,93469629595694),(143,127005875298350),(148,97317987409966),(149,1040428282355720238),(152,97318255845422),(153,97318121644078),(154,97318390079534),(159,127006882013353),(162,1761313),(165,15503999022),(166,1908873),(176,8634058125027579256878),(179,129204227285038),(185,932332544376094766),(188,11812397102),(189,936862535235395630),(191,1040449723436286066),(199,1950106471098482719),(200,127008761110574),(202,6913007703),(203,981904030208155763),(204,113810863341614),(206,127558852730926),(208,932341891298746414),(209,932333094467485742),(222,8634058125025700208686),(223,113811265994798),(227,127005002817582),(228,704545),(241,113261912195126),(247,115461137539186),(252,15503843374),(255,6936868843000473018281953585455155),(263,202316918300751),(268,1450016),(301,86871082532894),(308,27649114129),(309,1053962173465305230),(312,8634062632476034154611),(340,1747451636638908488),(344,409868250168680467),(355,14351814606019314769930),(375,113809185431598),(379,117661570089014),(385,119861197004915),(387,3547423),(391,23575750736072334194630666),(400,391843406298734618),(411,15705333875),(429,981902929555538035),(436,15436898419),(444,8486430071511235362848),(445,479134189942247728525146231437311888056343),(446,3652689537967054798858),(460,126456051728438),(461,3948067155867884773455),(517,15705358563),(548,96768433111086),(550,15638003880),(576,393248),(584,118209782366254),(592,1017933376915914866),(615,432),(627,57179973746720),(628,3514655),(634,385056),(684,3547457),(694,396364600662482975),(700,3514703),(706,3449175),(707,3514711),(712,3514715),(734,3481963),(742,1753177),(745,111829881547431942942285874),(746,3449203),(747,10604380193),(759,517963990832963606),(761,53332220174368),(762,4243215057748501389391),(764,420),(765,424),(766,1585320401323024416),(767,17594266632214),(787,12214255649),(796,134156257820765),(812,126454307012641),(829,517972787932512298),(855,113260301500449),(878,886435798775263908915116195919),(903,436899196801646618),(907,428),(936,109412145684622),(937,53332488618016),(940,13355924648408021327914),(945,3481959),(947,206723622010976),(969,282280555275775397087943393303),(972,1053962173465026702),(975,981897975645864011),(985,119857371365409),(992,96768164479022),(993,8633787858466026315806),(995,1053968764360220768),(1006,1294369),(1007,109412029908202684592807978),(1009,126454441230369),(1012,413),(1023,13208386729563971575887),(1039,15704342561),(1040,927828391167139870),(1041,981870487184031777),(1043,491552),(1052,486447589735653418),(1061,1053962173465280654),(1079,6510280736),(1094,202317388111952),(1099,196819494387782),(1108,1540278906819698713),(1120,58830449360938),(1151,11141234737),(1161,118761685827751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2528807 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1ac2ff85cd00b5 0x21c02184910426 0xbe0828093005e 0xbc055803d021d) (w 0x10c06c402f8816 0x1ffc36f8491038a 0x1bec37c81510f8e 0x18d2020c5fb0ec6)) (q (w 0xf419686df1152 0x1c5c2c3804100ea 0xb401786670da2 0x6e001801b0816) (w 0xac01b80bd04b5 0x21c08e84cf060e 0xc00d81050022 0x1e402340038fba))) (q (q (w 0x2cc26480b68023 0x1e640df401b86d2 0xc00d802f809a 0x2c2020c219007b) (w 0x34c06d805f013e 0xf4098826b0082 0xa200dc0030036 0x6e00d805100be)) (q (w 0x15c17b801101ed 0x540cb89128023 0x71400883030f82 0xc00d80ef00ba) (w 0x1f7c3d940118432 0x4440f86af0fc6 0x2342fd85bd02a2 0x4600183690036)))) (q (q (q (w 0x14402f80db01dd 0xe62008c011002b 0xa5402b83950ada 0x39c425825b04f2) (w 0xe407780ad009a 0x17c07380ac8037 0x185a014c0db0bae 0x38c05a84810186)) (q (w 0x1a7c33386f50cfe 0x4401480030036 0xdec05f401b80de 0x182c30a86190c22) (w 0x133c073825b0c0e 0x9a408b87e90b32 0x1fa404b80ef015a 0xf600d80110006))) (q (q (w 0x1abc3f1839b0f65 0xc01e81c9103e 0xdf201ec0390036 0x1fc158808b03d6) (w 0x133c1838559104e 0x11bc2f087670052 0x1e7c41c88c10fd2 0x199c36886fb0dd6)) (q (w 0xc0a88039007a 0x4600a801b0022 0xba00ac20f0da5 0xe6200dc4810352) (w 0x1b402b839500f2 0x21c06b85ff00d6 0x1406040298022 0xe5401c80790ada))))) (q (q (q (q (w 0xa40e4862700b2 0x21c00184cf060e 0x4a43cc40058022 0x82017c0c90332) (w 0x1e42f74021806a 0x189c0e487b300b2 0x11201ec1c9072a 0x17c17781670042)) (q (w 0xba010c0db0bae 0xa401e80210006 0x18e2002c003000a 0x11ec25d8753094e) (w 0x11ac3f485e108f2 0x24c06f80218902 0x440a8803900e2 0x9601280050006))) (q (q (w 0xb1c18782b90551 0x1164437801f073a 0x16f40108073020e 0x1fa413480970bf6) (w 0x7c0da801c803f 0x1e4a00ec48100e6 0x2240ca839d0e1e 0x7435281e30d3a)) (q (w 0x133c18385ff017a 0x171c00a87170b22 0x223200ec0970fd2 0x7433688210042) (w 0x1fa42e3809301de 0x21c00c8025000a 0x163ee80030022 0x4434f80870141)))) (q (q (q (w 0x3f2002c7dd000a 0x4620080230562 0x1200ec3690119 0xda4046801f805a) (w 0x31404640218006 0x2ac07280a705da 0x1400180390042 0xe340e280ca8043)) (q (w 0x100421e80810922 0x1b3c37886dd0be6 0x17e42ea85fb0ec6 0x96040835a8047) (w 0x636683950001 0x9400082bb0021 0x1004019889704f2 0x1c5c2bc84cf060e))) (q (q (w 0x542fd85bd0ec6 0x2e2000c7e90b8e 0xaec2fe831b072a 0x25c00086d706f2) (w 0x5438b85790b32 0x601187e90b8e 0x2c33181c50921 0x19b433087c30ffe)) (q (w 0x1d8c04980230002 0x1ffc35740018bf6 0x40e4881f0fc6 0x1400185fb0ec6) (w 0x3f2000c01f0042 0x2140e482b100fe 0x1bec3e3879f0da2 0x1be437a867f0dd6)))))) (q (q (q (q (q (w 0xc1c2de80010cce 0x8400f84cf0bf6 0x124407440018006 0x84205800100c6) (w 0xc2000c0050006 0x22001c03f0072 0x15c0b9806b007e 0x9c400080fb007e)) (q (w 0x407d8003007e 0xad40a8867a800b 0x209c11e80530106 0xc00286f90df6) (w 0x9c2002c00101f6 0xc00280d30346 0xe00080fb007e 0x3c40e18055019d))) (q (q (w 0x61c07080bb02f6 0x2dc00e81a1009e 0x2002c3690072 0x1400d400980fa) (w 0x7fa005c0010006 0x1b4414085d3066a 0x1be437586fb0023 0x16142ea807d0d3e)) (q (w 0x1402b800b0bf2 0x2e00080fb0006 0x56027875102c1 0x3b441183950be9) (w 0x34c00080af0cb2 0x2c069801500ae 0x400180fb000a 0x1be400886ea8037)))) (q (q (q (w 0x17e42c285d50036 0x207c0698627002a 0x15c00180050016 0x5ca001c00101f6) (w 0x16000803f004e 0x15c2fc8585018d 0xa0434f800101f6 0x2600486f90da2)) (q (w 0x407d8057000a 0x34c02480cc800b 0x16000803f000a 0x5cc20580430941) (w 0x6f40b080fb0026 0x400180050032 0x3ec00480568007 0x3aa001c0030002))) (q (q (w 0xc002c0d3015e 0x1a400040038002 0x61406440018006 0x2601d80da8007) (w 0x2e03280e700c1 0x4609981350149 0x2009c1f90001 0x36a00ac3370296)) (q (w 0x3bc02e4007800e 0xe400a4007800e 0xa6409f8178802b 0x63c17b401982fe) (w 0x175c02b825b099e 0x2b40fc800b0032 0x40338015006a 0x66018800b800e))))) (q (q (q (q (w 0xe005800300a1 0x264095800f027d 0x1c01a800300c2 0xe00580010032) (w 0x1e12d808f0901 0x1ac05e802b002d 0x1c38b85ff09d2 0x4540ce8299029a)) (q (w 0x1e0008003010e 0x15c17b832101ed 0x4c0018087000e 0x1d641ff84a0800f) (w 0x51440f87b30d5e 0x54400985fb0b7a 0x1c00180090086 0x175a001c039002a))) (q (q (w 0x1c08a811d006e 0x139a001c0030002 0x175c04e84370876 0x6a40088199001e) (w 0xe4048844901e6 0xc0c8811f066e 0x3408940078002 0x2e08f80a90146)) (q (w 0x9b41a380090901 0x37421b81ef089a 0x3406a811311fe 0x18c05484910016) (w 0x4001811f000e 0x6a400282588007 0x12403b87e90aa2 0xc00081c70296)))) (w 0xe3ee800189ea 0x180050001 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h28 h31 h32 h55 h56 h59 h60 h61 h67 h69 h76 h95 h96 h97 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u62 := (R u126 Z3177 126)
  have good : Claims4 f s2528807 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2499,(R Z3895 u76 76)⟩,⟨(R u67 Z558 67),Z1763,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4002⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1984 u55 55),Z3462,Z4142⟩,⟨(R u82 Z1107 82),Z2211,Z3716,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1455,(R u98 (R u82 Z2587 82) 98),(R Z3918 u76 76)⟩,⟨Z647,(R u34 Z1811 34),(R (R Z2960 u123 123) u125 125),Z4042⟩,⟨Z935,(R u56 Z2025 56),Z3506,Z935⟩,⟨(R Z1178 u119 119),(R u60 Z2242 60),Z3763,(R Z1178 u119 119)⟩⟩,⟨⟨(R u67 Z333 67),(R u32 Z1502 32),(R u60 Z2655 60),Z3940⟩,⟨(R Z750 u31 31),Z1872,(R (R u60 (R Z3097 u28 28) 60) u64 64),Z4083⟩,⟨(R u82 Z998 82),Z2093,Z3578,(R u82 Z998 82)⟩,⟨(R (R Z1233 u96 96) u120 120),Z2329,Z3810,(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 (R u1 Z1668 1) 34),Z2745,Z3969⟩,⟨Z784,(R u98 Z1932 98),Z3328,Z4116⟩,⟨Z1046,(R u98 Z2152 98),Z3635,Z1046⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 Z2392 63),Z3858,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1370,Z2525,Z3900⟩,⟨Z621,Z1777,Z2920,Z4020⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),Z3467,Z4153⟩,⟨Z1129,(R (R Z2221 u111 111) u123 123),Z3724,Z1129⟩⟩,⟨⟨Z288,(R (R Z1471 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),(R Z3923 u76 76)⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 Z1836 98),(R u60 Z2968 60),Z4047⟩,⟨(R u67 Z949 67),Z2044,Z3538,(R u67 Z949 67)⟩,⟨Z1182,Z2285,Z3774,Z1182⟩⟩,⟨⟨(R u67 Z343 67),(R Z1525 u62 62),(R (R Z2694 u120 120) u124 124),Z3949⟩,⟨Z761,Z1881,(R u128 (R u126 Z3218 126) 128),Z4091⟩,⟨(R u82 Z1010 82),(R (R Z2114 u73 73) u97 97),Z3594,(R u82 Z1010 82)⟩,⟨Z1239,Z2342,Z3828,Z1239⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z3973⟩,⟨Z788,(R u98 Z1943 98),Z3337,Z4121⟩,⟨Z1058,Z2172,Z3644,Z1058⟩,⟨(R u18 Z1297 18),(R u63 Z2399 63),Z3863,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z1392 u95 95) u123 123),Z2541,Z3906⟩,⟨Z631,(R u67 Z1781 67),(R (R Z2933 u59 59) u61 61),Z4028⟩,⟨(R u82 Z910 82),Z2011,Z3489,(R u82 Z910 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u60 Z2226 60),Z3739,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z314,Z1481,(R (R Z2641 u119 119) u123 123),(R Z3929 u76 76)⟩,⟨Z720,(R u98 Z1841 98),(R u126 Z2997 126),Z4055⟩,⟨(R u67 Z960 67),Z2067,Z3543,(R u67 Z960 67)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z2302 u61 61),Z3789,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z353,(R u32 Z1620 32),Z2706,Z3953⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1901 u69 69) u97 97),Z3317,(R Z4105 u112 112)⟩,⟨Z1023,(R u34 Z2122 34),Z3614,Z1023⟩,⟨Z1251,(R u126 Z2361 126),Z3833,Z1251⟩⟩,⟨⟨Z522,(R u98 Z1739 98),(R Z2778 u62 62),Z3978⟩,⟨(R u32 Z793 32),Z1965,Z3384,Z4127⟩,⟨(R (R Z1074 u69 69) u81 81),Z2185,Z3670,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),Z2448,Z3875,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R (R Z1446 u76 76) u96 96) u124 124),(R u34 (R u18 Z2561 18) 34),Z3910⟩,⟨Z637,(R u67 Z1792 67),Z2946,Z4038⟩,⟨Z917,(R u56 Z2017 56),Z3496,Z917⟩,⟨Z1158,(R u60 Z2231 60),Z3758,Z1158⟩⟩,⟨⟨(R Z322 u3 3),(R (R Z1497 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),(R Z3933 u76 76)⟩,⟨Z735,Z1855,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4059⟩,⟨(R u18 Z971 18),Z2083,Z3572,(R u18 Z971 18)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2323 u111 111) u125 125),Z3803,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z404,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2724 u55 55) u61 61),Z3963⟩,⟨(R u32 Z780 32),(R u34 Z1911 34),Z3323,Z4109⟩,⟨Z1038,(R u34 Z2134 34),Z3619,Z1038⟩,⟨Z1262,(R u126 Z2375 126),Z3847,Z1262⟩⟩,⟨⟨Z531,Z1746,(R u56 Z2872 56),Z3993⟩,⟨(R u32 Z797 32),Z1976,Z3434,(R Z4135 u112 112)⟩,⟨(R u18 Z1087 18),(R Z2195 u59 59),Z3686,(R u18 Z1087 18)⟩,⟨(R u82 Z1329 82),(R Z2458 u64 64),Z3883,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2511,Z3896⟩,⟨(R (R Z561 u73 73) u76 76),(R Z1768 u3 3),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4005⟩,⟨(R u18 (R u1 Z836 1) 18),Z1985,Z3463,Z4143⟩,⟨(R u82 Z1109 82),(R (R Z2217 u111 111) u123 123),Z3718,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1464,Z2594,(R Z3919 u76 76)⟩,⟨Z648,(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),Z4043⟩,⟨(R Z938 u3 3),(R u56 Z2028 56),Z3521,(R Z938 u3 3)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2275 u76 76) u112 112) u124 124),Z3764,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z334,(R u32 Z1503 32),(R u60 Z2656 60),Z3944⟩,⟨Z751,Z1874,(R u128 (R u126 Z3214 126) 128),(R Z4085 u112 112)⟩,⟨(R u82 Z1000 82),Z2096,Z3579,(R u82 Z1000 82)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2330,Z3813,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3970⟩,⟨(R u32 Z785 32),(R u98 Z1936 98),Z3331,Z4117⟩,⟨Z1048,(R u98 Z2154 98),Z3639,Z1048⟩,⟨(R (R Z1285 u73 73) u81 81),(R u63 Z2394 63),Z3860,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1388 u95 95),(R (R Z2537 u81 81) u97 97),Z3901⟩,⟨Z622,Z1778,Z2921,Z4022⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),Z3469,(R u82 Z906 82)⟩,⟨Z1135,(R (R Z2222 u111 111) u123 123),Z3733,Z1135⟩⟩,⟨⟨Z300,(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),(R Z3924 u76 76)⟩,⟨(R (R Z666 u69 69) u73 73),(R u98 Z1837 98),(R u60 Z2969 60),Z4051⟩,⟨Z950,(R (R Z2063 u112 112) u120 120),Z3539,Z950⟩,⟨(R u32 Z1184 32),(R Z2297 u61 61),Z3784,(R u32 Z1184 32)⟩⟩,⟨⟨(R u67 Z344 67),(R u126 Z1533 126),(R (R Z2695 u120 120) u124 124),Z3950⟩,⟨(R (R Z773 u95 95) u111 111),Z1886,(R u128 (R u126 Z3219 126) 128),Z4093⟩,⟨(R u82 Z1011 82),(R (R Z2115 u73 73) u97 97),Z3596,(R u82 Z1011 82)⟩,⟨Z1241,Z2344,Z3829,Z1241⟩⟩,⟨⟨Z512,(R u98 Z1735 98),Z2753,Z3974⟩,⟨(R u32 Z789 32),Z1955,Z3339,(R Z4124 u112 112)⟩,⟨Z1064,Z2174,Z3651,Z1064⟩,⟨(R u18 Z1306 18),(R u63 Z2401 63),Z3864,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨Z632,Z1789,(R (R Z2934 u59 59) u61 61),Z4029⟩,⟨(R u82 Z912 82),Z2013,Z3491,(R u82 Z912 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2228,Z3742,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z315,Z1490,(R (R Z2642 u119 119) u123 123),(R Z3930 u76 76)⟩,⟨Z722,Z1850,(R u126 Z2998 126),(R Z4056 u112 112)⟩,⟨Z961,Z2070,Z3559,Z961⟩,⟨(R u56 Z1192 56),Z2307,Z3791,(R u56 Z1192 56)⟩⟩,⟨⟨Z377,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2710,Z3954⟩,⟨Z777,(R (R Z1903 u69 69) u97 97),Z3318,Z4106⟩,⟨Z1025,(R u34 Z2125 34),Z3616,Z1025⟩,⟨Z1254,(R u126 Z2363 126),Z3835,Z1254⟩⟩,⟨⟨Z524,(R u98 Z1740 98),(R u126 Z2787 126),Z3983⟩,⟨(R u32 Z794 32),Z1969,Z3385,Z4128⟩,⟨(R u18 Z1077 18),Z2188,Z3680,(R u18 Z1077 18)⟩,⟨(R u82 Z1322 82),Z2450,Z3880,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1447,(R u98 (R u82 Z2577 82) 98),Z3911⟩,⟨Z638,Z1799,Z2948,Z4039⟩,⟨Z922,(R u56 Z2019 56),Z3498,Z922⟩,⟨Z1161,(R u60 Z2233 60),Z3760,Z1161⟩⟩,⟨⟨(R Z323 u3 3),(R (R Z1499 u95 95) u125 125),Z2647,(R Z3934 u76 76)⟩,⟨(R Z747 u31 31),Z1866,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4060⟩,⟨(R u18 Z983 18),Z2086,Z3574,(R u18 Z983 18)⟩,⟨Z1211,(R (R Z2325 u111 111) u125 125),Z3805,Z1211⟩⟩,⟨⟨(R u1 Z417 1),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2726 u55 55) u61 61),Z3964⟩,⟨Z781,(R u34 Z1916 34),Z3324,Z4111⟩,⟨Z1039,(R u98 Z2145 98),Z3620,Z1039⟩,⟨Z1265,(R u63 Z2385 63),Z3848,Z1265⟩⟩,⟨⟨(R u67 Z555 67),Z1751,(R u56 Z2875 56),Z3995⟩,⟨Z799,(R Z1979 u55 55),Z3445,(R Z4136 u112 112)⟩,⟨(R u18 Z1089 18),(R Z2196 u59 59),Z3688,(R u18 Z1089 18)⟩,⟨(R u82 Z1334 82),(R Z2459 u64 64),Z3884,(R u82 Z1334 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2512,Z3897⟩,⟨(R Z590 u28 28),(R Z1769 u3 3),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4007⟩,⟨(R u18 (R u1 Z838 1) 18),Z1988,Z3464,Z4144⟩,⟨(R u82 Z1113 82),(R Z2218 u111 111),Z3719,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1469 u31 31) u61 61),Z2598,(R Z3920 u76 76)⟩,⟨Z654,(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),Z4044⟩,⟨(R Z940 u3 3),(R u56 Z2031 56),Z3524,(R Z940 u3 3)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2276,Z3765,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z335,(R u32 Z1512 32),(R u60 (R u56 Z2664 56) 60),Z3945⟩,⟨Z752,Z1875,(R u128 (R u126 Z3215 126) 128),Z4087⟩,⟨(R u82 Z1007 82),Z2102,Z3589,(R u82 Z1007 82)⟩,⟨Z1235,Z2331,Z3823,Z1235⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1714 34),(R (R Z2748 u119 119) u125 125),Z3971⟩,⟨Z786,(R u98 Z1937 98),Z3333,Z4118⟩,⟨Z1051,(R u98 Z2157 98),Z3641,Z1051⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 Z2396 63),Z3861,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z1389 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),Z3902⟩,⟨Z628,(R u67 Z1779 67),Z2922,Z4023⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),Z3471,(R u82 Z907 82)⟩,⟨Z1141,Z2223,Z3735,Z1141⟩⟩,⟨⟨Z308,Z1478,(R (R Z2619 u55 55) u59 59),(R Z3926 u76 76)⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1839 98),(R u60 Z2981 60),Z4053⟩,⟨(R u67 Z951 67),Z2064,Z3540,(R u67 Z951 67)⟩,⟨(R u32 Z1187 32),(R Z2299 u61 61),Z3786,(R u32 Z1187 32)⟩⟩,⟨⟨(R u67 Z345 67),(R u126 Z1535 126),(R (R Z2699 u120 120) u124 124),Z3951⟩,⟨(R (R Z774 u95 95) u111 111),Z1892,(R u126 (R Z3228 u125 125) 126),Z4103⟩,⟨(R u82 Z1012 82),(R (R Z2116 u73 73) u97 97),Z3602,(R u82 Z1012 82)⟩,⟨Z1247,(R Z2354 u62 62),Z3830,Z1247⟩⟩,⟨⟨Z518,(R u98 Z1736 98),(R u56 Z2756 56),Z3975⟩,⟨Z790,Z1958,Z3341,Z4125⟩,⟨(R (R Z1070 u69 69) u81 81),Z2179,Z3663,(R (R Z1070 u69 69) u81 81)⟩,⟨(R Z1311 u28 28),(R u63 Z2402 63),Z3866,(R Z1311 u28 28)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R (R Z1443 u76 76) u96 96) u124 124),(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨Z633,(R u67 Z1790 67),(R (R Z2935 u59 59) u61 61),Z4034⟩,⟨(R u82 Z914 82),(R u56 Z2014 56),Z3493,(R u82 Z914 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u60 Z2229 60),Z3745,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z316,(R (R Z1495 u95 95) u125 125),(R Z2644 u123 123),(R (R Z3931 u76 76) u112 112)⟩,⟨Z724,Z1852,(R Z3015 u124 124),Z4057⟩,⟨(R u67 Z962 67),Z2076,Z3560,(R u67 Z962 67)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2311,Z3792,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z399,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3955⟩,⟨Z778,(R u34 Z1906 34),Z3319,Z4107⟩,⟨Z1027,(R u34 Z2128 34),Z3617,Z1027⟩,⟨Z1256,(R u126 Z2365 126),Z3837,Z1256⟩⟩,⟨⟨Z525,(R u98 Z1742 98),(R u126 Z2788 126),Z3985⟩,⟨Z795,Z1971,Z3395,(R Z4133 u112 112)⟩,⟨(R u18 Z1081 18),(R Z2191 u59 59),Z3683,(R u18 Z1081 18)⟩,⟨(R u82 Z1323 82),Z2453,Z3881,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1452,(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨Z640,(R u34 Z1800 34),Z2958,Z4040⟩,⟨Z924,Z2020,Z3500,Z924⟩,⟨(R Z1176 u95 95),(R u60 Z2235 60),Z3761,(R Z1176 u95 95)⟩⟩,⟨⟨(R u67 Z331 67),Z1500,(R u60 (R u56 Z2652 56) 60),(R Z3935 u76 76)⟩,⟨(R Z748 u31 31),Z1867,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4079⟩,⟨(R u18 Z986 18),Z2088,Z3575,(R u18 Z986 18)⟩,⟨Z1214,(R (R Z2326 u111 111) u125 125),Z3806,Z1214⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R u1 Z1663 1) 34),Z2732,Z3965⟩,⟨Z782,(R u34 Z1917 34),Z3325,Z4114⟩,⟨Z1043,(R u98 Z2148 98),Z3632,Z1043⟩,⟨Z1268,(R u63 Z2388 63),Z3849,Z1268⟩⟩,⟨⟨(R u67 Z556 67),Z1752,(R u56 Z2878 56),Z3997⟩,⟨Z805,(R Z1982 u55 55),Z3446,(R Z4138 u112 112)⟩,⟨(R u18 Z1094 18),Z2198,Z3697,(R u18 Z1094 18)⟩,⟨Z1341,(R Z2460 u64 64),Z3885,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1367 u31 31) u59 59),Z2513,Z3898⟩,⟨Z618,(R Z1770 u3 3),Z2912,Z4017⟩,⟨(R u18 (R u1 Z840 1) 18),Z1997,Z3465,Z4147⟩,⟨(R u82 Z1115 82),(R (R Z2219 u111 111) u123 123),Z3722,(R u82 Z1115 82)⟩⟩,⟨⟨Z247,(R (R Z1470 u31 31) u61 61),Z2604,(R Z3922 u76 76)⟩,⟨Z660,(R u98 Z1828 98),Z2965,Z4045⟩,⟨Z948,Z2041,Z3536,Z948⟩,⟨(R (R Z1181 u95 95) u119 119),Z2281,Z3773,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z336,(R u32 Z1514 32),(R u60 (R u56 Z2665 56) 60),Z3947⟩,⟨Z755,Z1880,(R u128 (R u126 Z3216 126) 128),Z4088⟩,⟨(R u82 Z1009 82),(R (R Z2112 u73 73) u97 97),Z3591,(R u82 Z1009 82)⟩,⟨Z1236,Z2333,Z3826,Z1236⟩⟩,⟨⟨Z469,(R u34 Z1715 34),(R (R Z2750 u119 119) u125 125),(R Z3972 u112 112)⟩,⟨(R u32 Z787 32),(R u98 Z1942 98),Z3335,Z4119⟩,⟨Z1053,Z2170,Z3642,Z1053⟩,⟨(R u18 Z1293 18),(R u63 Z2398 63),Z3862,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z1390 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),Z3904⟩,⟨Z630,Z1780,Z2932,(R Z4025 u112 112)⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),Z3488,(R u82 Z909 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2224,Z3738,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z310,Z1479,(R (R Z2620 u55 55) u59 59),(R Z3928 u76 76)⟩,⟨Z671,(R u98 Z1840 98),(R Z2990 u62 62),Z4054⟩,⟨Z952,Z2065,Z3542,Z952⟩,⟨(R u32 Z1190 32),(R Z2300 u61 61),Z3787,(R u32 Z1190 32)⟩⟩,⟨⟨Z346,(R u126 Z1536 126),Z2700,(R Z3952 u112 112)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1900 u69 69) u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4104⟩,⟨Z1021,Z2117,Z3613,Z1021⟩,⟨Z1248,(R Z2355 u62 62),Z3832,Z1248⟩⟩,⟨⟨Z519,(R u98 Z1737 98),(R u56 Z2757 56),Z3976⟩,⟨(R u32 Z791 32),Z1962,Z3352,Z4126⟩,⟨(R (R Z1072 u69 69) u81 81),Z2183,Z3665,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1316 82),Z2446,Z3868,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R (R Z1445 u76 76) u96 96) u124 124),(R u34 (R u18 Z2560 18) 34),(R Z3909 u112 112)⟩,⟨Z634,(R u67 Z1791 67),(R (R Z2938 u59 59) u61 61),Z4036⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2016,Z3495,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1156,Z2230,Z3756,Z1156⟩⟩,⟨⟨Z320,(R (R Z1496 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),(R Z3932 u76 76)⟩,⟨Z729,Z1854,(R u60 Z3085 60),Z4058⟩,⟨(R u67 Z963 67),Z2077,Z3564,(R u67 Z963 67)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2320,Z3801,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z401,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3961⟩,⟨Z779,(R u34 Z1910 34),Z3321,Z4108⟩,⟨Z1037,(R u34 Z2131 34),Z3618,Z1037⟩,⟨Z1260,(R u126 Z2374 126),Z3839,Z1260⟩⟩,⟨⟨Z528,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2802 u120 120),Z3989⟩,⟨(R u32 Z796 32),Z1973,Z3397,(R Z4134 u112 112)⟩,⟨(R u18 Z1083 18),(R Z2193 u59 59),Z3684,(R u18 Z1083 18)⟩,⟨(R u82 Z1325 82),(R Z2456 u64 64),Z3882,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1453,(R u98 (R u82 Z2586 82) 98),Z3913⟩,⟨Z643,(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),(R Z4041 u112 112)⟩,⟨Z926,(R u56 Z2021 56),Z3505,Z926⟩,⟨(R (R Z1177 u95 95) u119 119),(R u60 Z2240 60),Z3762,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u67 Z332 67),(R u32 Z1501 32),(R u56 Z2654 56),(R Z3937 u76 76)⟩,⟨(R Z749 u31 31),Z1868,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4081⟩,⟨(R u82 Z997 82),Z2091,Z3577,(R u82 Z997 82)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z2328 u111 111) u125 125),Z3809,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R u1 Z1666 1) 34),Z2736,Z3967⟩,⟨(R u32 Z783 32),(R u34 Z1922 34),Z3327,(R Z4115 u112 112)⟩,⟨Z1044,(R u98 Z2151 98),Z3633,Z1044⟩,⟨Z1274,(R u63 Z2390 63),Z3854,Z1274⟩⟩,⟨⟨Z557,Z1754,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3999 u112 112)⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R Z1983 u55 55),Z3460,Z4141⟩,⟨(R u82 Z1103 82),Z2200,Z3704,(R u82 Z1103 82)⟩,⟨Z1355,Z2488,Z3886,Z1355⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
