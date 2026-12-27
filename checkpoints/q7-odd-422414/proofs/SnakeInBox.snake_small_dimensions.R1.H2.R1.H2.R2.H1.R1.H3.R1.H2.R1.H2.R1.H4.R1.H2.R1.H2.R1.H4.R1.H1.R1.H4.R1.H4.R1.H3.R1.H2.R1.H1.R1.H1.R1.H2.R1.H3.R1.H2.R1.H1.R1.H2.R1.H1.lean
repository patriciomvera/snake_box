import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2082668 : Store4 := (node (node (node (node (node (lf 90119) (lf 4279914871868140961812) (lf 128108608643239) (lf 1597475)) (node (lf 2951695242168969052172) (lf 105565801365660) (lf 67627817787443) (lf 15704342595)) (node (lf 121506840682651) (lf 6241755211) (lf 139104664395965) (lf 121506840682651)) (node (lf 1908921) (lf 66526426882133) (lf 100065222246416) (lf 1908921))) (node (node (lf 11208302727) (lf 66524279136309) (lf 136355080093896) (lf 126455514972206)) (node (lf 12013723795) (lf 1597507) (lf 66528306159701) (lf 16643981398)) (node (lf 53328528793629) (lf 5436399631) (lf 3260709) (lf 53328528793629)) (node (lf 4094009357) (lf 1810635) (lf 100065759117336) (lf 4094009357))) (node (node (lf 5033287691) (lf 136902151184537) (lf 1941613) (lf 133053121708086)) (node (lf 47832447049751) (lf 1745101) (lf 66528238960728) (lf 133056342933606)) (node (lf 106113677893777) (lf 62128917192721) (lf 3293509) (lf 106113677893777)) (node (lf 35737416622097) (lf 16980353237) (lf 102265050841116) (lf 35737416622097))) (node (node (lf 112160656171146) (lf 102816283967642) (lf 7449960495) (lf 13087801408)) (node (lf 7969822186296669536392) (lf 14027399367) (lf 8255266875) (lf 7969822186296669536392)) (node (lf 11745419399) (lf 7852466261) (lf 3244397) (lf 11745419399)) (node (lf 63225878437907) (lf 106993846205060452603936802) (lf 12482723870) (lf 63225878437907)))) (node (node (node (lf 1204359) (lf 30790016876566) (lf 127558852591782) (lf 917539)) (node (lf 6493974569610265067656) (lf 1581121) (lf 549502933931933746) (lf 16241279043)) (node (lf 121506840682645) (lf 6241755149) (lf 139104597278908) (lf 121506840682645)) (node (lf 32438747504683) (lf 66526426882121) (lf 9664380944) (lf 32438747504683))) (node (node (lf 13355835527) (lf 35737953542169) (lf 67627280850987) (lf 136351119769646)) (node (lf 14161436819) (lf 811075) (lf 112434676543674628493180980) (lf 15704342624)) (node (lf 35736342749201) (lf 60478106157070) (lf 3211559) (lf 35736342749201)) (node (lf 495422350444281870) (lf 1728715) (lf 10201251864) (lf 495422350444281870))) (node (node (lf 11476770955) (lf 67624059232299) (lf 110016382146554406048989228) (lf 12482797626)) (node (lf 100065692762246) (lf 6912925767) (lf 66527433523256) (lf 133056611369066)) (node (lf 105563922071696) (lf 1728595) (lf 3244363) (lf 105563922071696)) (node (lf 62126769446957) (lf 16980353181) (lf 10469687324) (lf 62126769446957))) (node (node (lf 3154255887) (lf 35738222026781) (lf 62129856946225) (lf 126456722931776)) (node (lf 32437673631771) (lf 14564335817) (lf 68727732019293) (lf 32437673631771)) (node (lf 15503515783) (lf 14832836821) (lf 3195253) (lf 15503515783)) (node (lf 133602945163411) (lf 133056343859394) (lf 704542) (lf 133602945163411)))) (node (node (node (lf 1597587) (lf 101717107859607) (lf 62129454243913) (lf 100067235512366)) (node (lf 7674638256168252850312) (lf 35738154893344) (lf 134706483585203) (lf 16912449603)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 3162371) (lf 8117288054694580748428)) (node (lf 129204361715851) (lf 66526963769369) (lf 128652524994576) (lf 129204361715851))) (node (node (lf 7305658333200028598407) (lf 12953526455) (lf 130307900334283) (lf 12214362166)) (node (lf 116558434312338) (lf 1859779) (lf 139104664576213) (lf 16912449632)) (node (lf 53328528777241) (lf 5436448785) (lf 3211577) (lf 53328528777241)) (node (lf 792729753094504590) (lf 1810525) (lf 10201464856) (lf 792729753094504590))) (node (node (lf 13624270987) (lf 549472143847866394) (lf 15906717900) (lf 12483076154)) (node (lf 88520954929289) (lf 109964519030918) (lf 136905574121656) (lf 16643981424)) (node (lf 811043) (lf 16309199059) (lf 3342675) (lf 811043)) (node (lf 106114751783057) (lf 53332555800657) (lf 128653330300956) (lf 106114751783057))) (node (node (lf 2080497671) (lf 35738221912093) (lf 508967238281003088) (lf 136352327729216)) (node (lf 10537361547) (lf 8560262142083443769480) (lf 68727329235005) (lf 10537361547)) (node (lf 127005875298439) (lf 14832803989) (lf 3252619) (lf 127005875298439)) (node (lf 133053122240658) (lf 893029) (lf 15704342558) (lf 133053122240658)))) (node (node (node (lf 1543626759) (lf 101167352037526) (lf 136904835915977) (lf 13087653934)) (node (lf 5570453523) (lf 106115490054320) (lf 134156727763122) (lf 15435874390)) (node (lf 1318945) (lf 15906480269) (lf 3350935) (lf 1318945)) (node (lf 128654538793098) (lf 136903761928345) (lf 138548129792016) (lf 128654538793098))) (node (node (lf 10268844169) (lf 16711622839) (lf 129758144512202) (lf 12214640694)) (node (lf 47830836387863) (lf 1679555) (lf 138555110105300) (lf 16643981413)) (node (lf 53330676293657) (lf 6510223377) (lf 3178821) (lf 53330676293657)) (node (lf 96218677297294) (lf 53332555702301) (lf 10469228572) (lf 96218677297294))) (node (node (lf 86321394720907) (lf 102816351084699) (lf 925807) (lf 133053390143546)) (node (lf 119309428072601) (lf 5973286983) (lf 8389615723) (lf 138555109113976)) (node (lf 56628003266567) (lf 5973385299) (lf 3318163) (lf 56628003266567)) (node (lf 32439284441139) (lf 53332488618016) (lf 138548935098396) (lf 32439284441139))) (node (node (lf 79174434898054) (lf 106115557187741) (lf 508967238012370992) (lf 786499)) (node (lf 837755303000948874) (lf 13758980235) (lf 563017030879117372) (lf 837755303000948874)) (node (lf 1908903) (lf 48384350666774) (lf 83572547584016) (lf 1908903)) (node (lf 7852171315) (lf 495453140528414790) (lf 16912449566) (lf 7852171315))))) (node (node (node (node (lf 286739) (lf 1499191) (lf 127558852821190) (lf 704547)) (node (lf 2951695242168969052168) (lf 138551351550138) (lf 64329148424243) (lf 15705071722)) (node (lf 86322065875085) (lf 6241787981) (lf 139104127525053) (lf 86322065875085)) (node (lf 1908873) (lf 53332287348809) (lf 102264245534736) (lf 1908873))) (node (node (lf 13355786375) (lf 35737953558553) (lf 1925227) (lf 128654538260526)) (node (lf 14161207443) (lf 581699) (lf 68727597867093) (lf 16912449622)) (node (lf 18144022437905) (lf 60478508843078) (lf 3309861) (lf 18144022437905)) (node (lf 7315365933) (lf 1810587) (lf 102264782405656) (lf 7315365933))) (node (node (lf 5033517067) (lf 16711622809) (lf 68727060930667) (lf 136351656640566)) (node (lf 100615582834835) (lf 116561924391106) (lf 66528238960696) (lf 136354877866086)) (node (lf 106113677861009) (lf 14027423944) (lf 3342661) (lf 106113677861009)) (node (lf 62126769446959) (lf 14832803997) (lf 105563585773596) (lf 62126769446959))) (node (node (lf 1171471) (lf 1548349) (lf 909415) (lf 12885606464)) (node (lf 7969822190145161576584) (lf 14564270279) (lf 13946297033705831350330) (lf 7969822190145161576584)) (node (lf 15503581351) (lf 7852499029) (lf 3309933) (lf 15503581351)) (node (lf 92487031319405306755432466) (lf 106994141370980030466244642) (lf 12885426206) (lf 92487031319405306755432466)))) (node (node (node (lf 1597575) (lf 30239925518358) (lf 127008761233574) (lf 16241279011)) (node (lf 7674566190327676371080) (lf 35738222010417) (lf 549502383035138098) (lf 16241942642)) (node (lf 121508719763613) (lf 14027432139) (lf 139104060407996) (lf 121508719763613)) (node (lf 58827831894059) (lf 66526426882073) (lf 9664462864) (lf 58827831894059))) (node (node (lf 11208417415) (lf 66524816023605) (lf 67627146371115) (lf 138550143057966)) (node (lf 29139004497941) (lf 1630403) (lf 112434676557187076642734132) (lf 917600)) (node (lf 53328528793617) (lf 1712209) (lf 3326247) (lf 53328528793617)) (node (lf 495422350444249102) (lf 1728667) (lf 10201333784) (lf 495422350444249102))) (node (node (lf 13624254603) (lf 67623924949035) (lf 110016824868412175078228012) (lf 13087752250)) (node (lf 1253401) (lf 5839052807) (lf 136905641238745) (lf 136355146301546)) (node (lf 319523) (lf 63227757764691) (lf 3342667) (lf 319523)) (node (lf 62126769446929) (lf 139103053717661) (lf 10469769244) (lf 62126769446929))) (node (node (lf 25840603750411) (lf 68723839311931) (lf 62129856716849) (lf 128655746220096)) (node (lf 102814874558611) (lf 15638077641) (lf 68727732019261) (lf 102814874558611)) (node (lf 100617059360903) (lf 16443449557) (lf 3277173) (lf 100617059360903)) (node (lf 133603213598867) (lf 133056612294850) (lf 786462) (lf 133603213598867)))) (node (node (node (lf 106662426919046) (lf 100617327796375) (lf 66528037642313) (lf 102266258800686)) (node (lf 7674638256168252833928) (lf 35738154827808) (lf 133605898215603) (lf 16913031292)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 3285391) (lf 8117414157133615939732)) (node (lf 129205167022219) (lf 103972048106303450790821912) (lf 9664593936) (lf 129205167022219))) (node (node (lf 1188989885655097350) (lf 106115288719513) (lf 130307900334251) (lf 13087719478)) (node (lf 116558702747794) (lf 696393) (lf 139104933028053) (lf 15704342629)) (node (lf 53328528777233) (lf 6510223433) (lf 3277113) (lf 53328528777233)) (node (lf 96768768688294) (lf 68725987057749) (lf 133051108442136) (lf 96768768688294))) (node (node (lf 11476885643) (lf 103916399648939) (lf 16913375436) (lf 126456320278586)) (node (lf 119307817394327) (lf 126457193447558) (lf 136905573990584) (lf 16912449648)) (node (lf 1315106070263595042) (lf 16309182611) (lf 3211609) (lf 1315106070263595042)) (node (lf 12953460881) (lf 53332555800609) (lf 10469900316) (lf 12953460881))) (node (node (lf 3154370575) (lf 68723839311917) (lf 508967238281003056) (lf 138551351017536)) (node (lf 12550643867) (lf 1663051) (lf 563017031416119388) (lf 12550643867)) (node (lf 1450151) (lf 16443416725) (lf 3187075) (lf 1450151)) (node (lf 133053390676114) (lf 958565) (lf 917534) (lf 133053390676114)))) (node (node (node (lf 4765048839) (lf 100617260679318) (lf 16712016103) (lf 11677646894)) (node (lf 10403094675) (lf 106115490054304) (lf 133605831098546) (lf 15704342614)) (node (lf 18144022470681) (lf 8707854109071898132620) (lf 3326217) (lf 18144022470681)) (node (lf 128655344099466) (lf 136354006204616) (lf 85772107743256) (lf 128655344099466))) (node (node (lf 13490069641) (lf 136901614297241) (lf 129758144512170) (lf 126456051843126)) (node (lf 47832447000599) (lf 1745091) (lf 2039929) (lf 16912449637)) (node (lf 53330676293649) (lf 7583965201) (lf 3195205) (lf 53330676293649)) (node (lf 1450033) (lf 68725987057693) (lf 10469269532) (lf 1450033))) (node (node (lf 112710479093899) (lf 103366643826858) (lf 7584210991) (lf 136351925076026)) (node (lf 6789122479188201341064) (lf 7047028807) (lf 8389615675) (lf 6789122479188201341064)) (node (lf 10846928735012479320070) (lf 6241820755) (lf 3342691) (lf 10846928735012479320070)) (node (lf 32439284424723) (lf 53332220182560) (lf 286750) (lf 32439284424723))) (node (node (lf 95667176464522) (lf 139101174472891) (lf 508966138500743216) (lf 1597536)) (node (lf 1286173) (lf 15772246155) (lf 563013732344234044) (lf 1286173)) (node (lf 1515697) (lf 47834259308566) (lf 85771570872336) (lf 1515697)) (node (lf 4094107701) (lf 495453140528414758) (lf 11677319203) (lf 4094107701))))) (node (node (node (node (lf 9518817198302440800262) (lf 30790016974886) (lf 127558852821158) (lf 786467)) (node (lf 88520417992841) (lf 138551150198940) (lf 67627683307571) (lf 917571)) (node (lf 103914386186389) (lf 7315529805) (lf 139104597410012) (lf 103914386186389)) (node (lf 1044936280432230536) (lf 66526963769431) (lf 105562780467216) (lf 1044936280432230536))) (node (node (lf 10134610055) (lf 66524816023607) (lf 61030211084387) (lf 11677859886)) (node (lf 12013756563) (lf 614467) (lf 68727597867061) (lf 827488)) (node (lf 35736342749209) (lf 60478508843022) (lf 3326245) (lf 35736342749209)) (node (lf 1433647) (lf 14832787659) (lf 105563317338136) (lf 1433647))) (node (node (lf 9597722763) (lf 1531963) (lf 68727060930637) (lf 138550679928886)) (node (lf 100615582834823) (lf 1630279) (lf 66528238829624) (lf 138553901154406)) (node (lf 88521156264080) (lf 14027423888) (lf 3211591) (lf 88521156264080)) (node (lf 62125695688721) (lf 16980353229) (lf 10469531676) (lf 62125695688721))) (node (node (lf 25840603766799) (lf 35738222026805) (lf 7449927727) (lf 12885688384)) (node (lf 7969822190145161560200) (lf 15638012103) (lf 2072701) (lf 7969822190145161560200)) (node (lf 12282290311) (lf 14564368595) (lf 3342701) (lf 12282290311)) (node (lf 102816619585683) (lf 133606435250403) (lf 548894) (lf 102816619585683)))) (node (node (node (lf 1204363) (lf 101717107957927) (lf 1908841) (lf 16643981347)) (node (lf 7674638247921714299016) (lf 35738221944865) (lf 134706483716307) (lf 16643981379)) (node (lf 103914386137229) (lf 15906480331) (lf 1007727) (lf 103914386137229)) (node (lf 102816082649227) (lf 66526963769429) (lf 9664503824) (lf 102816082649227))) (node (node (lf 13355901063) (lf 66524816023577) (lf 4501501009324950700074) (lf 102266795671606)) (node (lf 86321931657363) (lf 1663171) (lf 139104933028083) (lf 16241279072)) (node (lf 53330676293663) (lf 6510223437) (lf 3162419) (lf 53330676293663)) (node (lf 495421800352890894) (lf 1663131) (lf 126454038577176) (lf 495421800352890894))) (node (node (lf 10403045515) (lf 270248416591036442) (lf 139104127639757) (lf 12482953274)) (node (lf 101715094462613) (lf 98531217821732469624815622) (lf 136904835801273) (lf 138554169589866)) (node (lf 352291) (lf 63227757748243) (lf 3162451) (lf 352291)) (node (lf 12953460911) (lf 139103053652125) (lf 10469810204) (lf 12953460911))) (node (node (lf 2080497675) (lf 35738221977629) (lf 62129722499121) (lf 12885819456)) (node (lf 10537361555) (lf 15638143177) (lf 68727731888189) (lf 10537361555)) (node (lf 127005875364007) (lf 14564368533) (lf 3309941) (lf 127005875364007)) (node (lf 102266796662930) (lf 827491) (lf 827422) (lf 102266796662930)))) (node (node (node (lf 1105927) (lf 101167352135846) (lf 13282160193960349040712) (lf 105564793733166)) (node (lf 1204243) (lf 35737886392352) (lf 134156727894226) (lf 786518)) (node (lf 8117414157133615939724) (lf 14027432077) (lf 3293443) (lf 8117414157133615939724)) (node (lf 102266259726474) (lf 103972048137830297449857048) (lf 133050571571216) (lf 102266259726474))) (node (node (lf 84122371432583) (lf 136902151184567) (lf 130307900137643) (lf 12214517814)) (node (lf 1237015) (lf 11953940565911115726914) (lf 136355885498580) (lf 917605)) (node (lf 53330676293661) (lf 5436416017) (lf 3277117) (lf 53330676293661)) (node (lf 96768768688270) (lf 53332555767837) (lf 136349643374616) (lf 96768768688270))) (node (node (lf 13624500363) (lf 103916399648923) (lf 7584211051) (lf 128655343566906)) (node (lf 119307817394325) (lf 1646665) (lf 136904768684216) (lf 136355683172466)) (node (lf 1368103) (lf 1089987672217763986) (lf 3244381) (lf 1368103)) (node (lf 105564995960976) (lf 53332488683600) (lf 133051376877596) (lf 105564995960976))) (node (node (lf 96216999387275) (lf 68723839311901) (lf 4169459615997977296944) (lf 704579)) (node (lf 12550627475) (lf 12175328511995280900106) (lf 563017031416119356) (lf 12550627475)) (node (lf 1515687) (lf 48384350765126) (lf 3219847) (lf 1515687)) (node (lf 3825639475) (lf 1892455) (lf 16241279006) (lf 3825639475)))) (node (node (node (lf 9597689991) (lf 1515577) (lf 15638257865) (lf 11677728814)) (node (lf 12013707411) (lf 106115489988768) (lf 2007157) (lf 917590)) (node (lf 18144022470673) (lf 5436432455) (lf 3178789) (lf 18144022470673)) (node (lf 4094042157) (lf 119311240331416) (lf 10200793112) (lf 4094042157))) (node (node (lf 1138699) (lf 12953526425) (lf 129758144315562) (lf 128655075131446)) (node (lf 47830836371475) (lf 1679561) (lf 66528305946681) (lf 128658296356966)) (node (lf 88521223381137) (lf 62128917192781) (lf 3227973) (lf 88521223381137)) (node (lf 35737416622125) (lf 68725718556701) (lf 95667980976156) (lf 35737416622125))) (node (node (lf 112710479126669) (lf 103366643826842) (lf 7449960551) (lf 138550948364346)) (node (lf 7969714099905612644488) (lf 7047159881) (lf 8255332459) (lf 7969714099905612644488)) (node (lf 10847144907794593103878) (lf 7852433491) (lf 3211625) (lf 10847144907794593103878)) (node (lf 63225878470707) (lf 1859683) (lf 11677319198) (lf 63225878470707))) (node (node (lf 95667176464518) (lf 139100906021021) (lf 1990771) (lf 1597541)) (node (lf 3394471143134332141580) (lf 1053954476615417994) (lf 139104664527069) (lf 3394471143134332141580)) (node (lf 1450121) (lf 1777753) (lf 9663922192) (lf 1450121)) (node (lf 7852204085) (lf 495453140528185382) (lf 12214255651) (lf 7852204085))))) (node (node (node (node (lf 1138823) (lf 30790016974870) (lf 1044962122311188646) (lf 15704342563)) (node (lf 97317584773261) (lf 138551351550108) (lf 549502933931933778) (lf 1597552)) (node (lf 103914386186381) (lf 7315628109) (lf 139104597409980) (lf 103914386186381)) (node (lf 1400875) (lf 53332287348761) (lf 13087408144) (lf 1400875))) (node (node (lf 11208351879) (lf 66524279136281) (lf 67627280851019) (lf 133052584837166)) (node (lf 14161240211) (lf 680003) (lf 112434528969722038816768052) (lf 15435874400)) (node (lf 53328528793625) (lf 60478508810254) (lf 3162407) (lf 53328528793625)) (node (lf 495422350444281894) (lf 14832787611) (lf 13087473688) (lf 495422350444281894))) (node (node (lf 10403029131) (lf 67624059232307) (lf 68727060930605) (lf 105565599039546)) (node (lf 83573018345606) (lf 5839069255) (lf 544999333566283832) (lf 15704391786)) (node (lf 105563922071704) (lf 14027391120) (lf 3162443) (lf 105563922071704)) (node (lf 35737416605713) (lf 14832738461) (lf 13087506460) (lf 35737416605713))) (node (node (lf 2080514063) (lf 35738222026797) (lf 909359) (lf 12885729344)) (node (lf 1269787) (lf 13490512009) (lf 68727732084797) (lf 1269787)) (node (lf 15503646887) (lf 16443416787) (lf 3285391) (lf 15503646887)) (node (lf 133603213631667) (lf 128658297348290) (lf 1597470) (lf 133603213631667)))) (node (node (node (lf 1597579) (lf 101717107957911) (lf 66528037642343) (lf 16912449571)) (node (lf 7674638256168252850316) (lf 35738154893360) (lf 134706483716275) (lf 16644595832)) (node (lf 121508719730837) (lf 13758980237) (lf 999534) (lf 121508719730837)) (node (lf 129205167055019) (lf 66526963769417) (lf 126453501706256) (lf 129205167055019))) (node (node (lf 13356032135) (lf 11511308765289750364184) (lf 4501501008774590709802) (lf 105565330604086)) (node (lf 117108525703317) (lf 1728707) (lf 136905641320661) (lf 16643981408)) (node (lf 35736342732825) (lf 7583965261) (lf 3277107) (lf 35736342732825)) (node (lf 97318524477583) (lf 120960373571738) (lf 128653061865496) (lf 97318524477583))) (node (node (lf 11476787339) (lf 549472143847866410) (lf 16913375466) (lf 12483035194)) (node (lf 119307280507029) (lf 127007083520135) (lf 136905574121688) (lf 16241279088)) (node (lf 417827) (lf 12470512450370236071954) (lf 3277139) (lf 417827)) (node (lf 11879702673) (lf 1135028616360984732) (lf 126454307012636) (lf 11879702673))) (node (node (lf 25840603750407) (lf 68723839311925) (lf 62129454063665) (lf 133053792796736)) (node (lf 102814874558603) (lf 14564270217) (lf 68727329366109) (lf 102814874558603)) (node (lf 127005338427527) (lf 16443482325) (lf 3342709) (lf 127005338427527)) (node (lf 133053390700723) (lf 860261) (lf 15435874334) (lf 133053390700723)))) (node (node (node (lf 4764803079) (lf 101167352135830) (lf 13282196222757368004680) (lf 11677491246)) (node (lf 5570224147) (lf 106115557171361) (lf 134156727894194) (lf 827478)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 3326211) (lf 8117414155484147122316)) (node (lf 128655344124075) (lf 136903762026649) (lf 136349106503696) (lf 128655344124075))) (node (node (lf 10268778631) (lf 12416639129) (lf 129207851638955) (lf 12214599734)) (node (lf 30238650343447) (lf 1646787) (lf 138554908754132) (lf 16241279077)) (node (lf 53328528744465) (lf 7584096337) (lf 3350935) (lf 53328528744465)) (node (lf 96768768655502) (lf 68725987057741) (lf 138548666662936) (lf 96768768655502))) (node (node (lf 7453250302387237781643) (lf 103916399583387) (lf 7584211047) (lf 12483166266)) (node (lf 119307280490633) (lf 5436416071) (lf 8389615731) (lf 138554706460786)) (node (lf 56628540203047) (lf 1744981) (lf 3293533) (lf 56628540203047)) (node (lf 1466419) (lf 53332488683552) (lf 136349911810076) (lf 1466419))) (node (node (lf 96216999387271) (lf 95509714816837451367415836) (lf 508967238280806448) (lf 1597526)) (node (lf 12550627467) (lf 15772262603) (lf 563017031415988284) (lf 12550627467)) (node (lf 1368201) (lf 48384350765078) (lf 3309947) (lf 1368201)) (node (lf 4094074931) (lf 57731273252903) (lf 16643981342) (lf 4094074931)))) (node (node (node (lf 10134560903) (lf 35737953558581) (lf 16712016073) (lf 11677769774)) (node (lf 10403111059) (lf 106115221553312) (lf 68727597867123) (lf 16241279062)) (node (lf 35736342749213) (lf 7449747527) (lf 3195173) (lf 35736342749213)) (node (lf 7315267629) (lf 1810643) (lf 95667712540696) (lf 7315267629))) (node (node (lf 2885787659) (lf 16711688377) (lf 129207784521898) (lf 12214730806)) (node (lf 47830836371463) (lf 1745097) (lf 66527500640313) (lf 15435956326)) (node (lf 106113677893785) (lf 62128917192777) (lf 3260741) (lf 106113677893785)) (node (lf 62125695688749) (lf 12839492372788570325020) (lf 100066027552796) (lf 62125695688749))) (node (node (lf 112159850864778) (lf 103366643761306) (lf 909419) (lf 12885450816)) (node (lf 7969822190145161576596) (lf 5973286921) (lf 8255332411) (lf 7969822190145161576596)) (node (lf 12282355879) (lf 6241853525) (lf 3309929) (lf 12282355879)) (node (lf 63225610002451) (lf 63229100089443) (lf 12214255646) (lf 63225610002451))) (node (node (lf 95667109314694) (lf 139101174472861) (lf 67627817787475) (lf 15436636262)) (node (lf 103914654638235) (lf 1679437) (lf 139104664527037) (lf 103914654638235)) (node (lf 1908913) (lf 53332287348821) (lf 95667175669776) (lf 1908913)) (node (lf 7852236853) (lf 495452590436827174) (lf 12482723875) (lf 7852236853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6e2c581c50c39 0x185236ec3f10895 0x161236fc1c50396 0x1b7e36f857f0386) (w 0x1b8619b84590645 0x1882371c2e90585 0x1892372c6bf08b6 0x1b96372845708ca)) (q (w 0xa52373c0650351 0x55c1ff46e98382 0x1a9c20786ae8dd7 0x1aac1c885b08ddb) (w 0xf9420146ef8da2 0x1bce20784c08de3 0xf6a37ac2250989 0x5d410b46f7825a))) (q (q (w 0x1bee11282048df3 0x1bf615682b10871 0x18fa185c30b0dc5 0x15c42b046f58dea) (w 0x112e15a844b0a7a 0x97a2b0c18f0371 0x5ac10c46ff830e 0x79c12d4701818a)) (q (w 0x1c160e182948e07 0x1312383c2690ba5 0x63c2f04709870a 0x1034260470b8bba) (w 0x115422e86be8e1b 0x1afc0b3863e8e1f 0x1c4e0c581a88e23 0x1c5609681290b15)))) (q (q (q (w 0x11e238bc38507b5 0x12fe14a83db097e 0x14b238cc1eb0025 0x9fc08a452d8ae6) (w 0x1c760b684048e37 0x197238fc4ad0931 0x191a390c67304f2 0x1c86390827f04fa)) (q (w 0x4a391c6770025 0x1ac2392c0ed01e2 0x1c92393c64f04fa 0x4a394c0f30c96) (w 0x1984009472b8d26 0x1cbe33d80128e5b 0x150a398c64b0025 0x149415a87338a32))) (q (q (w 0x1cde0b681b28e6b 0x1ce6007801101f1 0xad42a985750a75 0x1cf604f80c88e77) (w 0x1a8239fc6330025 0x1d063318635044a 0xb0a3a1c16d0435 0xe143214745878a)) (q (w 0x13423a3c6370c6a 0x894357474982fe 0x147a3a5c6370cca 0x14c60a985310aea) (w 0x14ba3a6c4d709ed 0x144e29081e30a26 0x17ca29cc5390569 0x1464292474f88b2))))) (q (q (q (q (w 0x1340dc451982a6 0x1d4625684d28a4b 0x13523a9c0f704bd 0x9ec12e475582f2) (w 0x974029825a8eaf 0x18740c6872e8eb3 0x1d760c781b28eb7 0x125a3afc18f0879)) (q (w 0xf9421d4761895a 0x1d9625684ce8ec7 0x43e1b8810f0165 0x17ba1b8c16d0811) (w 0x117c2f8476788c6 0x17d40f385e08ed3 0x1dae2fc84d709b6 0x1db613582690bb1))) (q (q (w 0x19623b7c4d70a1d 0x18523b8c5d504d2 0xac4205477388ce 0x14c411747758556) (w 0x97a3bbc6b90a63 0x4a292c18d0a4a 0x118c34c47798c32 0x1df61ef86a88ef7)) (q (w 0x6d23bfc3c70221 0x115c3634781831a 0x7340db478388ba 0x85a3c3c15f0f0b) (w 0x18a23c4c0c303ca 0x1aa23c5c61b070a 0x114a3c6c61d08c2 0x127c262478f8626)))) (q (q (q (w 0x1e4e05d82088f23 0x13123cac2750521 0x77412847978716 0x1e6e07981448f33) (w 0x1e76024804f0111 0x6b23cfc3910989 0x62c0d647a1830e 0x1e960cc82608f47)) (q (w 0x1428e85730a21 0x1034261451182a6 0x1ea60aa83fe8f4f 0x82a3d5c36d0165) (w 0x89c3cf47ad83ae 0x1ebe22184f88f3f 0xa4a3d8c2230411 0x75c10347b38376))) (q (q (w 0x1ede13182908f6b 0x55410447b984ba 0x1ef60dd82948f77 0x1efe11182250b69) (w 0x1f0630882250c29 0x131237fc2630dfd 0x55c0d647c3844e 0x13c028843e8f8b)) (q (w 0x1f2611282948f8f 0x14223e5c2690521 0x178a3e6c49d04c6 0x89434747cf844a) (w 0x110423b47d18cc2 0x1d161e087448fa7 0x81a3eac1570355 0x1f6611387d7816e)))))) (q (q (q (q (q (w 0x14223edc1dd040d 0xd9c1aa47dd893a 0x1f86220850a8fbf 0x15323f1c2630525) (w 0x1274262454d8ae6 0x151e2b985468fcb 0x14223f3c27b0a11 0x7042c947e98966)) (q (w 0x6940e187eb8c4a 0x1fae36f87ea8fdb 0x19c23f7c49d0985 0x110c23b47f1844e) (w 0x1fd620784c28fe7 0x9823fbc0690351 0x103426a47f983ae 0x1ff620784728ff7))) (q (q (w 0x133e267818109a5 0x4a3ffc17f09a9 0x76c28848018b4e 0x140425c41d983b2) (w 0xa740bd829a83b7 0x201617582c29007 0x6aa403c1e70435 0x982404c589038a)) (q (w 0x1cd40a9480b83ce 0x2036131850a8e6b 0x82a407c4ad0a09 0x1404143481182ae) (w 0xee01d82c29027 0xf6a40ac2e305a1 0x9a414948178682 0x206e1c383d69033)))) (q (q (q (w 0x207630880650b01 0x7e4240851302a5 0xc34218845083f3 0xf5a289c505092a) (w 0x95407c481f8762 0x79c24d40f9814a 0x208e1f284949043 0xc92412c4910969)) (q (w 0xa6a413c459066e 0xce41ed4829827e 0x103c1c884c89057 0x2e41c38378905b) (w 0x20c6233850e905f 0x11c2419c44d0871 0x11c2208c411067e 0xbec21f4835866e))) (q (q (w 0xde241cc3e5106f 0xce4192483b8176 0x20fe131825e907b 0x20d2420c0c106f1) (w 0x21042ee4843881e 0x211e0c9880a908b 0x212624a84b108a5 0xf6a425c2c107ca)) (q (w 0x74c14f484d8666 0x214620683f8909f 0x214e2678369075d 0x1e2c42ac81f075d) (w 0x4842de48578c3a 0xebc2ee83c310b3 0x177242bc8570c3a 0x18742cf885b905e))))) (q (q (q (q (w 0xb2425784cf072e 0xdd242ec84b0c42 0x145c29b8551069e 0x185c05f80bd000a) (w 0xf42ee83790bf6 0x18743c5861b0592 0x212c310835708fa 0xde205fc61b10ba)) (q (w 0x29442943578592 0x2fc00984af0932 0xeec1eb45518c32 0x16f42ee81210bf7) (w 0x187430c878b0e4a 0x29424c84b10c56 0x186405f801310ae 0x118c28745518aa2))) (q (q (w 0x184c26d862110a7 0x12c4315849b0e32 0x154430c8431092a 0x5e420540bf817e) (w 0xb4442ec40310af 0x18642a88431017e 0xb2442d861c817f 0x133c1cb859f0c36)) (q (w 0x8622a8c621095e 0x20a242dc165046e 0x150c15a485f84f2 0x143a430c32d0a87) (w 0x31442d486389b6 0x1774417859f10b7 0x219630d82c90c22 0x2192433c27f1051)))) (q (q (q (w 0x186c164878b108a 0x188405f85510c3a 0x21164208610817f 0x10fa05fc84b017d) (w 0x103c1fc484b87ba 0x188431286e510cb 0x21ae09c829090d3 0x1c62421c4631085)) (q (w 0x340ca486d8326 0xf74434486f83da 0x21c611e829e90d3 0x184a439c11f0521) (w 0xe2c3e1487590c6 0x21de12c81948f87 0x11da43cc49d09e5 0x1034238487b866e))) (q (q (w 0x21fe1be83d690fb 0x852440c0b906f1 0x21da3d4c2390f52 0x21de24d843f00a6) (w 0x210430881e710e9 0x1b9424784cf06fa 0x1352441c61b0bba 0xe1c2cf824310fa)) (q (w 0x1844420837d110b 0x210c31488830f52 0xb2419b887707ba 0xebc30d861d0bba) (w 0x189418b830d0882 0x1b94310844d0c56 0x21de30c80bf0586 0xbc0b3886d10dd))))))) (q (q (q (q (q (q (w 0x12e420d8403080a 0xf9424a849b087e 0xb0c186844d10ee 0xdd205fc619017e) (w 0xcec238486d8592 0x48408885bc90df 0x22143c548778232 0xcdc164837506fa)) (q (w 0x188405f83490882 0x220e30d86250dca 0x1872442c3510585 0x8c410a48839106) (w 0x222619b83d4910f 0x222e205802d0435 0x106c202817509a9 0x1012447c3e5111b))) (q (q (w 0xad2448c41b02ce 0x21f4201453d8a7a 0xd242208375058a 0x116405f888307ca) (w 0xdf4447487d866e 0x220c30d861d10fa 0xbc168487d8c4a 0xdd2449c403080a)) (q (w 0x2fc1a4861b0f16 0xf9443e885d058a 0xf6a05fc61d1106 0x4841ed487d8272) (w 0x225609083d69107 0x135244bc745101d 0xe1c2cf824310a2 0x1884372837906fa)))) (q (q (q (w 0x214631082c90182 0x184443a81e70f51 0x17741ee82c910a2 0xb0c17b861d0872) (w 0x2fc30d86e50c32 0x222430e47a98c42 0x203c26783b106fa 0x2fc3d4862b095a)) (q (w 0x150415a47a98c4a 0x214625c84948a83 0x14ae15a87330a55 0xa42399c2c907f1) (w 0x22661168875825e 0x1cca225c19f0895 0x186c17b843907ba 0x1b943d48629081e))) (q (q (w 0xb0c31080bf0c4a 0x19c19247338c32 0x226e03383268f53 0x1b8244ec0c1040d) (w 0x1544399489f8592 0x228622284708aa3 0x1bca1e0c3c10a09 0x13be444884309de)) (q (w 0x188416488690929 0x1bce2a8861b0c52 0x1e2c31084ef0c49 0x1bcc258862b0c3a) (w 0x13be2a887330c52 0xa622a8c3b107b1 0xb2442046f384c6 0x21a617983228e67))))) (q (q (q (q (w 0xb0a451c27904b9 0x1e2c38648a585ee 0x12bc31486191126 0xf9424a849d0c3a) (w 0x10e430c88a509de 0x13be27780bf07ca 0xa52386c22d0521 0xac10a48a78446)) (q (w 0x8d426948a9842e 0xfa615883e89157 0xb4a456c09d0165 0xaac16842d38556) (w 0xd56157835485a3 0xc2a17ec2ad05f9 0xa243f5430b855a 0x1f7e15787de8fd7))) (q (q (w 0x76a40ac2ab1029 0xfbc20a41db86de 0x12a61f984a8882b 0xbd2166c2a30599) (w 0xfbc20b42f5854a 0x12ae1f984aa882f 0x78a253c3f3094d 0x52c0ad41e3829e)) (q (w 0x11261f8844882b7 0x5721a7c2a7069d 0x5441f0415d8296 0x5460a883e287c3) (w 0x7e21f1c60d0eed 0xe1c41d41f987e6 0x145628a80048eef 0x54a002c5170009)))) (q (q (q (w 0x147c0a945178a3a 0x147e29081528a3b 0xad20a9c52302a5 0x14fc15a45218a76) (w 0x138e2bb84e2856b 0x15a2291c5730a4d 0x15d428e45278aea 0x14862ba85208a3b)) (q (w 0x147a29dc5710a79 0x159c15a451f8ace 0x14f62ac8556856b 0x150228ac5590a29) (w 0x14dc28d453f8ab2 0x1629b80048a37 0x5421f0c2a907c1 0xfb41f041518552))) (q (q (w 0x5461f681508553 0x20921f0c2b107cd 0xac400943ed86ce 0x150630080128a6f) (w 0x4a150c2a10025 0x179c00945578cfa 0x159e33f80128ab3 0x4a2b4c68b0025)) (q (w 0x171c00945718d0e 0x15d634780128ae7 0x4a2bbc6830025 0x53c0fc45c78b0e) (w 0x1806095882a83f3 0x19f61c483810a7d 0xa4a412c0530331 0x3041bb48af84d6)))))) (q (q (q (q (q (w 0x22ce05d83769163 0x126a33ec67d02a5 0x143a1b3c49706ce 0x136428748b588be) (w 0x22e61398518916f 0x8623d4c33b0f51 0x9d414948bb82e2 0x10340aa8408917b)) (q (w 0x10062008214917f 0x142a460c2f30649 0x87437948c384f6 0x2316270850e8de7) (w 0xdda463c34906ed 0x110423848c98172 0x23361c588c89197 0x4a465c8cb0a09))) (q (q (w 0x116428748cf804e 0x234e29f855e91a3 0x1312436c86d0c41 0x158a46ac2910f9a) (w 0x1052224c4490a7e 0xdd22b1c51d0aba 0x137428748d78692 0x236e468862491b3)) (q (w 0x13d246ec4df0a1d 0x9fc08948df8886 0x111439a48e18b7a 0x12cc2674447888e) (w 0x239610e879491c7 0x12cc473c4510a09 0x23ae259850491d3 0xa6a476c1d704b9)))) (q (q (q (w 0x18542cf827f0466 0xf5a477c12d024e 0xf3416148f1826a 0x9fc28583cb8796) (w 0x48409685bd0c2a 0xa72479c3db0c32 0x23bc2de48f584fe 0x2142477c1190242)) (q (w 0xf9421c48f787ca 0x13240fe84a891f3 0xc0419141fd8982 0x6400248fb8606) (w 0x6619383230082 0xdd41bc8097069d 0x23f618682fc812f 0x1864161835109dd))) (q (q (w 0x240620a84c091ff 0xefa481c431075d 0xbd22aac53b0aaa 0xc8e19383230082) (w 0x112a000c0010599 0x103c2388479060e 0xc1e17b88fe859b 0xa42225c2c511ad)) (q (w 0xafc2774905825a 0x8f441448f791ee 0x48430a85bd04f6 0xeba414c3db0dee) (w 0xf6a483c0f705f6 0x242e19b8909824e 0x167a486c3370c49 0x20a6312890b1052))))) (q (q (q (q (w 0x18ac3c585dd121a 0x189c26f861309ae 0x11fc1bb490f91b6 0x244e15e84529223) (w 0xea448ac8f9017e 0x102a48bc90f11ee 0x1bdc30a4919859e 0x24660b889189237)) (q (w 0x24761f281e90ef2 0x46409088e10c29 0x29404e83db0dee 0x23861f2849b066e) (w 0x20e417d8053075d 0x126c47081ed123a 0x20e62ee83e509de 0x48430a871b0b79))) (q (q (w 0x1241ed86f70232 0xea41d5843f032a 0xcdc1f285dd1072 0x1c6c41485dc8e37) (w 0x1e2c3128917066e 0xe9448a471b921e 0xb94202482991ee 0xe8447c42e58816)) (q (w 0x20e61f2849509fa 0x110420688350c49 0xe9422588f90de2 0x143438d88291072) (w 0x243c3c5861b11b6 0x112e19b83da874b 0xbf415e830d11e5 0x189419b85dd0f16)))) (q (q (q (w 0x3cc42c83da8e37 0x1364315871b075e 0x177431184e10c26 0xcdc46d878b074a) (w 0x21dc148471b8c4a 0x9ec05986150f82 0x12c40f3826304fa 0x12c289826104be)) (q (w 0x3407b83af00aa 0x243c31485dd0e36 0x138430984d90c56 0x144e46d83a50c46) (w 0x31a314c27b04bd 0x59c4038215046e 0x79c1308199000e 0x1c6c45886108e37))) (q (q (w 0xd241a983ab0bba 0x243c3c5861b0a26 0xe9431184e10c26 0x22542ee451391b6) (w 0x1f0602a82fc8e37 0x20a624c850104b9 0x16f41d8878b0e35 0x136431585130792)) (q (w 0xe9646d83a50c46 0x2112289c21d0521 0x177448683db11de 0xb2430984db0c56) (w 0x24341ed45bd8c42 0x13bc15f84b911de 0x79c410849907ce 0x243c1d285bd0c32)))))))) (q (q (q (q (q (q (q (w 0x177446d861b0f16 0xb243c585dd108a 0xf9e30d83a50c42 0xf9a2dec0f304b9) (w 0xe9431082c911ae 0x9821d2c78b0c36 0xbcc37043e783e2 0x20e6077825e8e37)) (q (w 0x12f427b48458326 0x21663788620897b 0x228243bc4530871 0x79c10a432f865e) (w 0x1f363e68290912b 0x1872450c7c104c1 0xeec1ec43a5874a 0xf1c1e182c291c3))) (q (q (w 0x23be18b84528787 0xcdc1ec48f38872 0xc8c2a3853891ef 0x234e4698416921f) (w 0x86a48bc2350531 0xdf41ed491d83e6 0x24861be84d2923f 0xd361a680bd06f5)) (q (w 0xf52491c37d0ded 0x224a492c3b306fe 0xb0a493c40305c6 0x167a494c399072e) (w 0xdf41cb89099212 0x24b6120829e9257 0xc461b483110dc5 0x232a371c24109a9)))) (q (q (q (w 0x20ca465c40d0996 0x1ddc30d483385ee 0x167c3088409058a 0x1354121823902ea) (w 0x1842497c3a50836 0x90c11c859f0eee 0x107c41982c28c23 0x188c30c88e309aa)) (q (w 0xfa430d82c90c22 0xe9430e892f0c42 0x2940f8492f8c56 0x24ba498c25b04be) (w 0x236c31384d709ba 0xb0c1cc8908925f 0xdf430c844d1256 0x142c13d891a9213))) (q (q (w 0xdf431283371212 0x24341ea4909874a 0xdf448483b1121b 0x18ac3098623125e) (w 0x236c26b84df09ba 0x184e313861d0bba 0x1b403880050a95 0xb241a683270646)) (q (w 0x79410d400588c6 0x1c611c84d480db 0x116431243238836 0x24260168814869b) (w 0x246e30c83e5124d 0xc1e20c83071229 0x225a495c3530935 0x22ea497c619017e))))) (q (q (q (q (w 0xbf41d748bb818a 0x189419b88ca85fb 0x24ce11c84d09197 0x22d249ac1e704b9) (w 0x24e6311893789b2 0xd2417b88f910d9 0x21b627780bf11fe 0xd3443688b70c45)) (q (w 0x186c309837d05da 0x167c44085dc869b 0x235c1be84ef0732 0x246c31082c906fa) (w 0x186c30983a5069a 0x18421a6c62b1272 0x134448d86210592 0x187430d892f05da))) (q (q (w 0x184c1a683a5095a 0xdf4486861c89df 0x90c435859e8c23 0x134410e823f0c2a) (w 0xec428482631196 0x117c256861d0c22 0x184c1a684ef0c46 0xb2442c434d874a)) (q (w 0x223c31144ef858a 0x1846231845f0c42 0xe0c1bf832f121d 0xc1c31082c91112) (w 0x18ac30b861f066e 0x188c30d840d0c22 0xc1c2748470860f 0x18442068625066e)))) (q (q (q (w 0x1772183c62b09b2 0x185419b83d9025a 0x22241c3859f0dc6 0x187446d83070c36) (w 0x18941d28613069a 0x104448a8620865f 0x187c370890f05e6 0x184419b86230c2e)) (q (w 0x13bc1db83b309d2 0x1364311832f0c36 0xd3446d83070c56 0x189430983a50c3a) (w 0xcbe25684ce860f 0xe941838613069a 0xd3624e84d0860f 0xb0a1d2c3871165))) (q (q (w 0x23ac161441191d2 0x5f414f44ef8e8a 0x184e24f874c8c23 0x96a30bc1c90a31) (w 0x15b4253461f84f6 0x3dc42346238a7e 0x21661a884948e9b 0xe6e15e82c10735)) (q (w 0xde2435c1eb04c1 0x90c26a486d858a 0x7f2465c41b1167 0x24ca0fec53f0ada) (w 0xb04228456d8836 0x236e38c825c91af 0x226a474c1d70429 0x8fc26a48eb8592)))))) (q (q (q (q (q (w 0x24360dd829891ff 0x1344487c36b096d 0xc3e187805e922b 0x4a48dc74b0985) (w 0x97a497c02b0146 0x63412f49338326 0x24ee0c381a89273 0xf6a49ec5fb0b7d)) (q (w 0x8b4321493f870e 0x250e19b84be9283 0x10fa4a2c18f04c1 0x104c223494787ca) (w 0x252e22a87f29293 0x1eba4a6c4db0c59 0x1ecc0da47af89b2 0x25460e18292929f))) (q (q (w 0x254e115826f0521 0x54a4aac1bd0a2d 0xce42c04957837a 0x256e079825e92b3) (w 0x25761b583650929 0x6da4afc4630c75 0x63c12f496180ee 0x25960e088ae92c7)) (q (w 0x6e24b3c3e512b9 0x116431f49698336 0x25b608c881e92d7 0x9724b7c1d310e1) (w 0x3ac089497183d6 0xbb4161497384fa 0x25d61f28967124e 0x18cc39f87191255)))) (q (q (q (w 0x25e60b181b292ef 0x25ee12f80a504b5 0x135c32781e70d59 0x4cc2dc497d89b6) (w 0x10b60c5842c92ff 0x6aa4c0c1550815 0x1eec205498382aa 0x261605080128f77)) (q (w 0xffa4c3c1ed0935 0x72c457498987be 0x26360b682189317 0x98c135825d0c99) (w 0x26460aa820a931f 0x16224c9c195087d 0x1d0414a49958682 0x26661e485c8932f))) (q (q (w 0x14424cdc1570acd 0x61c3fc415982b2 0x103423945118416 0x229a4cec4d50ff3) (w 0x10341fd499f8386 0x268e0ab83fc9343 0x102a4d2c501096d 0x6a24d3c0270052)) (q (w 0x20642e449a98386 0x23a60aa88e89357 0x1ab24d6c1570d4d 0x70414949af8932) (w 0x26ce1ef84889363 0x10fc129839f0a11 0x125405481ed0752 0x10fa4dac4ad092e))))) (q (q (q (q (w 0x226a4dbc43b061a 0x20d433249b98676 0x1f1435f49a99352 0x23403189a90c7e) (w 0xb2419c83268f8b 0x164c4ddc6bf00d2 0x15f24dec69d0d56 0x26a44dfc06900e6)) (q (w 0xc6405f87c5137a 0xb0c20684390882 0x60c24a82af12ba 0x2fe37282ed02fe) (w 0x2fa3e2c33b08f1 0x63c129829905ee 0x257416184cd030e 0xbb40f6817f055e))) (q (q (w 0x2fe24b84950152 0x26a6088829f050d 0x16124d6c9ad0c6d 0x26f633285e30256) (w 0xbb416180bf136d 0x2fe4ae8495055e 0x270615e82430739 0x26d44e083a910ed)) (q (w 0x125405f84d112ba 0x270622c8834817f 0x249a4e1c8410bd5 0x271624a82af0836) (w 0xea421c83130685 0x271405f82e9092a 0x17bc44f85ea817f 0x133a4e2c5e90be6)))) (q (q (q (w 0xb2419440bf817e 0x10ea4e4c6bf138f 0x178a4e5c9b708a6 0x1c6c21f49cd80e6) (w 0x16540e8866e8e37 0x6cc02688ce939f 0x97c4bd88cf836a 0x141c1b784b493a3)) (q (w 0x31410d49d38a16 0xd9c25c49d582d6 0x3d446749d7892e 0x276e19c83d893b3) (w 0xb9416849dd8776 0x27861f2840a93bf 0x278e33482c90cc5 0x6ca4f2c3e50809))) (q (q (w 0x102a4f3c17b02ea 0xce438b49e9858a 0x27b60f8825a93d7 0x27be0bd81750361) (w 0x141a4f8c33b064d 0x1eac06d49f3895a 0xc5c22847ab81c6 0x27de0c7843e93eb)) (q (w 0xa7a4fcc18f13cd 0x27d428449fb847e 0xeec2dc49fd8a0e 0x269c0b781b693ff) (w 0x280e0b089609403 0x28162f3818d0026 0x6d403b80750025 0x97a502c5e7140a))))))) (q (q (q (q (q (q (w 0x1dc0d84a07850e 0xd0a504c1cf02c2 0x6da505c31305d6 0x2614506c0250056) (w 0x284610c8215141f 0x1d52509c17909a1 0x285650984b706d6 0xd1a50bc45b08f1)) (q (w 0x66a1a2c345057a 0x279c1a3c1b7009e 0x1ff250cc17b02ea 0x256a3fec4650386) (w 0x9ec14c495b84fa 0xb7c00b80329437 0xce404183db064e 0xce1e48144802f))) (q (q (w 0x1672041c23f1435 0x8fc26842df8eee 0xbb417186f0943b 0x288620d8404943f) (w 0x288e202817f036d 0xf940ca816313bd 0x862512c00900aa 0xb444981ed0302)) (q (w 0x28942ac82cf005e 0xbe02a83e50bce 0xdcc2f580e105bd 0xb0c4ba8351092a) (w 0xb141f285e705ee 0xb444981810bd2 0x1c642ef82cf0046 0xf942f3802f03ce)))) (q (q (q (w 0xd4c2ac402f80aa 0x126c1b388a5059e 0xf942f38055005e 0x17cc38d85ea805f) (w 0xbe1f2802f058a 0x65216fc3511091 0xb0416f471b836e 0x234437857c85bf)) (q (w 0xc4c2f9874f02fe 0x8c16f82c30632 0x224c168840d134e 0xbc47c84410bce) (w 0x6ec046402387ca 0x119c0d681a7137e 0x1f1c0c880490bba 0xb84017843f030e))) (q (q (w 0x8c172815505ce 0x13f41d742df87ca 0x125424d8851014a 0xb3c16f855906a6) (w 0xbc47c8023057e 0xb8c446402387ca 0x224a017c02307ca 0xf942f3802f0836)) (q (w 0xf9442b40238046 0x17e2011c0230de2 0x852017c5e109b6 0x1e2c30e42df846a) (w 0x196c1c585a285cf 0x190c1c585a08f17 0x20041c585749093 0x224e11a84d490df))))) (q (q (q (q (w 0x22961c2838b0b55 0x22942da83870d5d 0x1a541c885a8914b 0x734118829e91f3) (w 0x124405481f292eb 0x289e16483fc944b 0x229645288f90d41 0x16ba1fec15507f9)) (q (w 0x1ab247cc6a9070e 0x6ca514c5b3070e 0x2840f94a2b809e 0x6da516c219042a) (w 0xc6402f4a2b9456 0x28c601185f4945f 0x5e40db4a338bde 0x72c23b4a3582fe))) (q (q (w 0xdf426a88a4946f 0x28ee0b183e09473 0x97412f818d1309 0xbd402181a8947b) (w 0xa9449285390a8e 0x285c23b83ef088a 0xcdc1928327058e 0xa8c16388d2888b)) (q (w 0x9e414d454787de 0x4ec2f548d38482 0x7b209dc7150afa 0x1c5604e88ad04f2) (w 0x1f861d887e108ed 0x143a492c0e904a1 0x11843894a3f88c2 0x290609a82928e27)))) (q (q (q (w 0xac41f54a4384d2 0x24be157892e87d7 0xc3a4d2c36f1349 0x4ec4de404b8096) (w 0x26f60a1896e861f 0xf02469c13f11a5 0x11643e243c18962 0x10b6270842c8f8b)) (q (w 0x17ea311c3f30c45 0xb242a34a45826a 0x111e1f884468a8f 0x5624a4c3ef1291) (w 0x11744c441598296 0x111622d84449313 0x1f2166c4570599 0x10b203dc07b000e))) (q (q (w 0x11643d4407d88c2 0x1ea622d8834885b 0x176241ac27b0971 0x2472523c6b10242) (w 0x6c0ad491d82d6 0x292619c859882b7 0x6ca525c3390af5 0xb243624347868e)) (q (w 0x293e0128218949b 0x164a053c0a70935 0x103c5134a518672 0x10e402a8194944f) (w 0x2ac1004a538876 0x80619d858a8157 0x29562f7840f0bed 0x102a52bc2810a11)))))) (q (q (q (q (q (w 0xbec21e49df93be 0x296e1e4850894b3 0x85252ec4c5093a 0xc640304a5f82be) (w 0x298e48a889294c3 0x972532c09f04b9 0xe142f54825904a 0x29a607b801294cf)) (q (w 0x16523fcc7f909a1 0x57c0d94a6b8676 0x73414c825314db 0x14d628f853494df) (w 0x8fc538c1cd0531 0x29d60c789d094e7 0xac415682b910ed 0x29de1dd88f690ef))) (q (q (w 0x98253cc16707d1 0x213c2be4a7b81ee 0x4d42f181190266 0x29fe03b81b894fb) (w 0x85a540c1410539 0x2a0e0f388950056 0x1f12542c8a507ad 0x235c25a4a87881a)) (q (w 0x38246bc9fd13a6 0x74c0a24a89818a 0x2a3620f82c29517 0x2a3e14d8a8b122d) (w 0x1352527c027149d 0x1f12175c2eb05d2 0x5fc0d94a918396 0x2a560f384b69527)))) (q (q (q (w 0x6c254bc16b0371 0x1ffc0d94a9982fe 0x2a7604f82609537 0x1f1254fc1e5042e) (w 0xd342444aa1838a 0x1e461c58790869b 0x862551c16d0429 0x59c4ef4aa582ce)) (q (w 0x86406980c6954f 0xa6c0bf81731126 0xeec2f54917922e 0x2aae48a83229553) (w 0x1672556c1cd12f1 0x16e40988a7d047a 0xe141eb4a7d84f2 0xeec53e88f6955f))) (q (q (w 0x16e413d85f90bd6 0x17c253ec5f304f2 0x135c26c85f50046 0x134448784d49563) (w 0x2ad611f841b1567 0x1302556c18f1559 0x111e22389490712 0x1cd23c9c2270f25)) (q (w 0xa4c1ec83090342 0x18041c1837f0102 0x68603383390103 0x8dc184c15f0431) (w 0x2ade0b081b29293 0x2ae623284610d79 0x1e6255dc4ad09a1 0xb24417479989be))))) (q (q (q (q (w 0x137c26e8654957b 0x30405b85a8957f 0x9c0cd81b49583 0x2e431a4ac3800e) (w 0x162a560cac10b42 0x1b0a091c123024e 0x1ce2562c64302ae 0xca239cc00b0e52)) (q (w 0x2b1e23282c900e6 0x69a564c0c10411 0x25443554acb830e 0x2b3e0928290959b) (w 0x59410c4ad18446 0x2b5618c845295a7 0x6aa47fc41b11fd 0x143a56bc46700e6))) (q (q (w 0x30434a4ad988ca 0x296c2e44adb8bd6 0x12744904add8d46 0x19b256fc4f707ae) (w 0x1f236fc7ed0dbe 0x5f4045407d8886 0x74414e408f811e 0xabc15d88508fdb)) (q (w 0x79c24c48518562 0xb24231832695c3 0x1fce19d87f295c7 0x2b9631a8ac10fb5) (w 0x1722573c0650bd1 0xecc29f4ae98f2a 0x22e613788b895d7 0xa42576c18f12b5)))) (q (q (q (w 0x15ba577c22b04ca 0xe340ff84a90c2e 0x2bc614884c90986 0x2bce1db83b30a85) (w 0x2baa426c38f1099 0x11f45164aeb876e 0x104e209854295eb 0x1c7257bc7410521)) (q (w 0x2bc1aa471d82fe 0x2bee07b872295f3 0xa4c13382650a31 0x88428c4afd8386) (w 0x2bfe22a850e8443 0xb0a580c0eb0e45 0x64c3a94b0385ca 0x2c161f286988ea7))) (q (q (w 0x103c432815b07f5 0x56e11585170a46 0x2bc2291c1910369 0x70c0e4815b081e) (w 0x1e0603a878082b7 0x285a432c9a713bd 0x10344e049a7881a 0x2bcc25e83d695e3)) (q (w 0x254c148884d0a32 0x2c1e0b18a20897b 0x2b442d44b0987ca 0xbdc21e4b0b8c6a) (w 0x2c3e096844a961b 0x6da588c4590d39 0x4fc4384b1380c6 0x19345888862962b))))))))) (q (q (q (q (q (q (q (q (w 0x2c560e68b14962f 0x48409385c90b52 0x2c6e45284c49633 0x1bea58ec12d0d29) (w 0x74454046fb82aa 0x2c7e05481ec9503 0x198c14981cb0d39 0x2c8e22f869a9643)) (q (w 0x24a2592c1bb0fc5 0x134c4f98509062e 0xa5410e8741095a 0x19dc0dd8b25062f) (w 0x2c963318b170d46 0x1a6a590c2631641 0x72c18b4b27918a 0x4f42c48b210d3a))) (q (q (w 0x2c5c35186630cee 0x1a8c4078af6862f 0xd1a590c663162e 0x2aec4948179089a) (w 0x13fc57b8243099e 0x1a8c13186771642 0xf243318b25162e 0xb92590cb170d46)) (q (w 0x1fd434c816307ca 0x2ca633b844d0586 0x5dc08a873d01c5 0xd1c18c839b1586) (w 0x12c459484511432 0x142c24e84ad0d42 0x2c5c35185090d3a 0x1a8c28484ad0e82)))) (q (q (q (w 0xe342a1439b962e 0x2c841e4839a9433 0x2c5c3518317164a 0x12b43a08904862f) (w 0x248649083d68737 0x198c34a839b0a11 0x2b0e1cf84988737 0x198c2e482690736)) (q (w 0xe6c2568af68737 0xe6e33185c904d2 0xc5c1cd83170501 0x17a458b86a30c9a) (w 0xe6e3db8662862f 0x1274256879f0d41 0x2c8634a85a90c6a 0x2c5c351839b14b6))) (q (q (w 0x18d433185a90446 0x143c12382068737 0xe6e18b839a94b7 0xe6c2e4826915a1) (w 0x18d432683170b52 0xf8218bc5e90cc6 0x2c1434d439b889a 0x12aa582c45508ae)) (q (w 0xdf440b435d86ba 0x1a7a592c5890957 0xdf44654b2991ba 0x2cb649488ca9657) (w 0x2c44597cb290c99 0x137c1284b31862e 0x249613489249667 0xe6a57bcaf70cc5))))) (q (q (q (q (w 0x2aec49484950836 0x7b412184cf0152 0x2cbc57b84ad101e 0x2cc458886a30cee) (w 0x4f4517439b962e 0x29404e8113022e 0x123c5128987001a 0x17240f785090a16)) (q (w 0x2cc41cd826304d2 0x198c58b86a30c9a 0x77418b869e8737 0xc5e31a864d03ae) (w 0x1a7a517cb0b0bd1 0x2c842844af78fb6 0x198c51782630d46 0x88c57b8b170736))) (q (q (w 0x19341cd85a91582 0xe6e2f486630c6a 0x134c1be83d70d29 0x1a7a517c3b1095a) (w 0x8743a08a2f1666 0x172407486630522 0x2662517c5e90792 0xe6c3318a2f04d2)) (q (w 0x2c5c351864d062e 0xc5e33185e9163a 0x1a6a1cdc0ad0225 0x12b42844a2f89c2) (w 0x2c2e22c847695ef 0xa6410e87dd1635 0x2c5c351827f162a 0xf623eec3170d42)))) (q (q (q (w 0x12743fa4995932a 0x1a541d88a848feb 0x2c4626f869e950b 0x1384166800105e9) (w 0x116421688d11136 0x14ec2a285490d3a 0xe341ec83b90a42 0x162419c8601071e)) (q (w 0x19d411e829f0286 0x63268b190d2e 0x1a6424b83e5068d 0x1a7420781d702aa) (w 0x127426482070412 0x89c57284c50d3e 0x42d488a51582 0x73431a87dd0b92))) (q (q (w 0x1a543268b17062e 0x2652000c5e90d42 0x8f434e829f0286 0x2c645428b190762) (w 0x1a5418b8001039a 0x284c0d940018bd2 0x26d440784ad0866 0x138426f869b0d3e)) (q (w 0x151620d8aba859b 0x1a7411f82cd11a1 0x2c5c3518001039a 0x23da000c3170c9a) (w 0xc5c34e86951632 0x600085e90762 0xb3600084670c35 0xb3432688630d45)))))) (q (q (q (q (q (w 0x1f760a883fa862f 0x1a543a089050bd1 0x70c34e49958cc6 0x24a42268896950b) (w 0x1d442d48ae58732 0x2a14147821d0446 0x138426f869b0d3e 0x193433b899515b2)) (q (w 0xc5c000861b0c6a 0xb342874b178cc6 0x2c6609685e8859b 0xb9416184b110b1) (w 0xd74245485982aa 0xf944da435d8912 0x137c34d869f0917 0x1a644ca82cd09c2))) (q (q (w 0x265618b864d162e 0xb9258bc3630951 0x1ff434c83e50df6 0x1104226869d0586) (w 0xf24284850b0962 0x137c123869b0d3e 0x19dc35082cd09c2 0xc5c000861b0c6a)) (q (w 0x265413485c904c6 0x2bda37dc6630c9a 0x12b434f4b1b8792 0x1bec41884df15ba) (w 0x198c4ca826304d2 0x1394000861b0c9a 0x6fc34e46fb862e 0x1ae03585e8837f)))) (q (q (q (w 0x17a24cac40f0d39 0x1ac0df81d900de 0x1a5c33a81ad034e 0x143412581570c06) (w 0x18d432680010c36 0x18d40ab820480d7 0xb3403580010c36 0x8842ad87dc80d7)) (q (w 0x1a5c0d381bf00df 0x1ba0dfc1570c06 0x265403581bf0312 0x18d4301869702ae) (w 0x143435080010c36 0x193416684df09c2 0x1be039861a80d7 0x251c17988270d39))) (q (q (w 0x143434a81ad030e 0x137c34f84e10d36 0x1a642f4806f0c36 0x4166864d00d6) (w 0x1a641f2883310b2 0x137c34d869f00d6 0x193433b82cd09c2 0x106c50e406b862e)) (q (w 0x8fc4d08aba80df 0x122c1ee869902ae 0x137c34d869f136a 0x1a7422d82cd09c2) (w 0x186c31a864d00d6 0x637d83170002 0x1ae4f989f515ed 0x6261f284b11605))))) (q (q (q (q (w 0x7b20dfcac10bd1 0x277a0ecc49506a6 0x2bac4ab420587ca 0x14842a983928443) (w 0x1a8c22c88628497 0x283a166c69d0c9a 0x5b44c682151456 0x5ec0bf8aaa862f)) (q (w 0x154e5158a108727 0x8e400046fb82be 0x21660af8a2c8fbb 0x1a5411b88a50895) (w 0x30c39149478002 0x251e4a3869c932b 0x5442ad8aef0c2d 0x250c28784df02b6))) (q (q (w 0x193430186970d32 0x108c35080010406 0x1c741f28b2882a3 0x19dc22c8151062e) (w 0x430d86950c9a 0x2c9c326415189ca 0x251c0a8869b08aa 0x54634e82cd0cc6)) (q (w 0x2aea0adc7bd0365 0x137c468471d82fe 0x251e326871d0d3e 0x2aec57b82ed0795) (w 0x57c0db49a18ea2 0x1f1c0af8a1093eb 0x154a4fac9f50cee 0xfa4507c4ad1426)))) (q (q (q (w 0x433b894713ea 0x2c2451649478fba 0x43ee894702da 0xfec1be87fa928f) (w 0x28b42c48155102e 0x1c7434f83df039e 0x1a6422a80010d2a 0x283c42c800093eb)) (q (w 0x27d6000867713ea 0x28b43a881cf1649 0x1f744fa816d062e 0x1a740a889470d36) (w 0x1a5400086770c36 0x290c4cc4151859a 0xf2c4d547dd8a16 0xec428449478cee))) (q (q (w 0x70c3f1499984c6 0x27d60a886631357 0x1ff23eec7dd0d29 0x70c4fa87dd0882) (w 0x1a7435086990c9a 0x1f760a88663059a 0x142c284844d0311 0x98c13485c90796)) (q (w 0x19dc0b382e50526 0x41f281c30c9a 0xd6c1eb41898d3a 0xaa4250838d090e) (w 0xcf419f855b0a86 0x1a7c26f84bf15fa 0x70c3ee83f50312 0x19d4211869d08b6))))))) (q (q (q (q (q (q (w 0x1a5432686030d2e 0x1a840a882cd0cc6 0x13241b084a88313 0x138451f42a98986) (w 0x62434d864d05cb 0x1544285418982a2 0x2c6c1f58890867f 0x1a721b0c2690b92)) (q (w 0x121e0a886631356 0xfa4529844110f5 0xa4c13485c91342 0x1a5432686770472) (w 0x70c22d81a50002 0xb8c20444a18d3a 0x10640b383230953 0x1934000850b128e))) (q (q (w 0x59c254839c8647 0x134426a84b31252 0x1fa2254c2390cee 0x12a420c82c30796) (w 0x9a42e48323089a 0x432686770526 0x1a740e184870942 0x54433182cd0312)) (q (w 0x7842b7835c8647 0x69c02081590a32 0x1a7c1ef842f0e26 0x138430186970cea) (w 0x9942e48b1b0316 0x1a64149826704d2 0x70c22d84bb09ca 0x25420acc69b0d3a)))) (q (q (q (w 0x1a744d5815906c2 0x624191864d0002 0x546166866302a2 0x13520acc40f142d) (w 0x62611d84190732 0x198c34a8b1902a1 0x69e0e1894282a3 0x24aa0f0c37d0ea1)) (q (w 0x8c40a842cd83d2 0xc8e0a8884f0002 0x19cc1aec1c10fed 0x1c3c3c186bc86c3) (w 0x106611282908797 0x54a243c1550f59 0xa44149821f038e 0x2bcc57588b90943))) (q (q (w 0x1b6419c84a987b2 0x1a3435c860d0ce2 0x20ac1c283830e8e 0x7043e444bf8232) (w 0xa4c37f81a88ab7 0x2c0b585528dff 0x1e0e0c688388e1f 0x1a3c37d47c98fc6)) (q (w 0x143c27682928fbb 0x70419c846707b2 0x1f761c287dd060e 0x1e2438087c90ae9) (w 0xb1420447c98376 0x119c57183270d86 0x1940bf81730672 0x17dc3ee87c9060e))))) (q (q (q (q (w 0x20ac1c286710db2 0x1f2608c8149097e 0x131414884f107ad 0x16043eec22509e3) (w 0xe142c285990232 0x1fde19b85928fd3 0xe1408c87fd87b6 0x165a3e4c7c90b2e)) (q (w 0x8dc25f87e98fd2 0x1f7449e44bf8f92 0x1d439f47c9870a 0x224652285be9073) (w 0x1b4a495c28704b9 0xf6c264829508de 0x1f243228225127b 0x24dc36547c9870a))) (q (q (w 0x73c14389d1031e 0x24de3e486d90d1e 0x250e08c84bf027a 0x170c4a3c3850bf5) (w 0x129a4fac6730ce2 0xc1427c84fb09ae 0x255c28c853f0ade 0xf643ca81bd043e)) (q (w 0x29141c1837f0526 0x175c32183bb04ea 0x1a3435c860d0db2 0x27d44a183070f92) (w 0x129e25f813d0232 0x63403a815f0371 0x1e24522857309f3 0x13e4395456f8e02)))) (q (q (q (w 0x1c043c483850ade 0x63403a894e89f3 0x1b642eb857504ea 0x13e63c4870109f2) (w 0x85413081550f41 0x12f626b84bc8adf 0x79c4a1c76f0ba9 0xc1c03984670ade)) (q (w 0x119c5418942929f 0x16e44a780f70ae6 0x250e27c83070f12 0x216c14389330ad1) (w 0x253e0c985f09267 0x250e1c28a451285 0x1caa507c193140d 0x1b345078a1190b6))) (q (q (w 0x1b5c2878a4389ba 0x1cc233856f03ce 0x17e427c83070f12 0x10fc3664aab9286) (w 0x5c428783e909ba 0x1b5c10b821904b2 0x1cac2338a83018a 0x250c55580f7075a)) (q (w 0x250e27c83070f12 0x1b2c555c461116d 0xc1c5418013108e 0x1dba56ec6d90d1e) (w 0x1dba577c6cb08c2 0x8640b886c308ca 0x283c5774afd818a 0x2b7436a8afd0aea)))))) (q (q (q (q (q (w 0x1b6427c83070f12 0x13e608c813d1286 0x29a63478a8314d1 0x13402387b30119) (w 0x3141ec85750656 0x1b2a023c11901a2 0x10fc56ec2c91312 0x5c41d686c307d2)) (q (w 0x3dc0aa86d50aea 0x11c10b821904b2 0xeec13a84f914d2 0x4644a186d90bae) (w 0x129c4fa8789027a 0x12fc09e80478232 0xe1410e84f0894f 0x24f433944f193ea))) (q (q (w 0x13c610e838509e2 0x13e636c87950bad 0x24f610e84f10ce2 0x46425f813d094e) (w 0x3043da87b8894f 0x18dc3a580f30bd6 0x2ae40d544bf8cca 0x59c0c981c100ca)) (q (w 0x854397875b02aa 0x98411b885b0f12 0x1c040b689de94d3 0x119c23183070d4e) (w 0x8dc287848907ba 0x79c4be86ad093e 0x162c3578a6903ae 0x12fc07986650bd6)))) (q (q (q (w 0x12fe25386b10232 0x52255cc74b0f29 0x2ae42e544bf897e 0x1aaa55cc6b10cca) (w 0x13dc27a83bd088e 0x25f4356849f12a6 0x181449583bd83ce 0x19942e582750cf2)) (q (w 0x3dc39744478d62 0x1e2410b8953818a 0x19e430283bd15df 0x239435885cb04ea) (w 0x4f42e58ab9088e 0x199435786b1097e 0x18fa1dec119094e 0x129e2c084478396))) (q (q (w 0x12fe575860902a5 0x188c27a83f1033e 0xde423582a705ae 0xecc1db83db1162) (w 0xa9c1bd4ab98182 0x11a425f8afd8546 0x127427a83f1033e 0x2ae41be838309a6)) (q (w 0x2b7c4b580c1043e 0x12fe25d850f0526 0x2ae60a7814b0415 0xf6c581c31f06f1) (w 0x53c2444b1b8182 0x2bcc2248519084a 0x13d41f8819f08d2 0xdf41c184d3093a))))) (q (q (q (q (w 0x30410f8afd1636 0xedc1d9829312d6 0x241425f8adf0a1e 0x11a60c78306884b) (w 0x6a2253c4a70525 0xc1c40e84bf8382 0x61c2c0863d031e 0x63c0e08306903b)) (q (w 0x16422c6c6b30b1a 0x12844ab846988d2 0x14e42a6834f0006 0xedc1d982d715d6) (w 0xf5c458837907b6 0xa4410f80c115fa 0x1122001c2930b1a 0xf640cf846d060a))) (q (q (w 0x71c234446d89f6 0x2ae428c41c7837a 0x12742368af3038e 0xdf41c1837f09a6) (w 0xa4410f858d0006 0x20740608afd0526 0x109428684d909ae 0x71e130825d04c6)) (q (w 0x136400181b30fd5 0xe14981bb09ae 0x164436383410951 0x1fac0d9818f0b1a) (w 0x52c0dd80030706 0x82c57e829302aa 0xe0eb80c109b2 0x129a234c48f1395)))) (q (q (q (w 0x2942001c1c70006 0xdf426a840d08e6 0x81c1ec83d70516 0x25641ec44a18182) (w 0x13b4250c4eb0942 0x71c0eb850d0006 0x46409e8425038f 0x63c3724425877a)) (q (w 0xeba253c8cb0796 0xddc08b83490096 0x143c253837d01aa 0x12e060825f027a) (w 0x356287887f094d 0x71c131804b0779 0x109408c83bd027a 0x8bc22382948097))) (q (q (w 0x12ec065851f0a66 0x12c2c085fd0c72 0x464212827304de 0x13ca025c3bd027a) (w 0x3cc025422f860a 0x9be3a7850e8097 0x21a41d744258096 0xce41be84d30922)) (q (w 0x1c2c4df84be888f 0xf6c2238261030e 0x17bc07983390592 0x135c55885f10bea) (w 0x15f4212850d09b2 0xef408c82450096 0x12e1de8243027a 0x134a13bc53504ed)))))))) (q (q (q (q (q (q (q (w 0x232c1e5842588d2 0x103454886d2888f 0x29241ed837d09aa 0x4f42cc83bd0232) (w 0x12e1de82430096 0x11a606981790431 0x8ec253c4d309a2 0x97c0248116897f)) (q (w 0x14ce3f5829289e7 0x94c0bc817f0366 0x216c00984f304c6 0x243c15d80af09aa) (w 0x4640f384bf152a 0x13ce11d8789027a 0x85c10a80d30ea9 0xef411d80f309e6))) (q (q (w 0x12bc456404b8096 0x1af2279c4d301c2 0x143c26c863d1022 0x111c27988cb016a) (w 0x255a212c1d7084a 0x14fc1488293043e 0x13b42e685bb0b7e 0xf5c16b83bb0766)) (q (w 0xf6c1bb82a706f2 0xa9c0608890854f 0x24a417f84670a1e 0x2824183842506fa) (w 0x2c05281f104b2 0x136434142a7806a 0xeec13a843f15be 0xa9c2b987190a6e)))) (q (q (q (w 0xeb4052825903e2 0xb5e13a8ade854f 0x52408c80f7054d 0x1b22212c3bd0096) (w 0x96a223c4d909ae 0xf942e84535850e 0x143c231845f0b9e 0x174a2c6c0d50776)) (q (w 0x13ae13a84eb0f52 0x13ee27d83f108d9 0x283418384eb0526 0x1354070840d02fe) (w 0xf5c1be838306fe 0x13ae26c80c115fa 0x6a42ddc1c30c7d 0x63c18380730f53))) (q (q (w 0xd40c384eb0c7a 0x1baa275c4d90a1a 0xc1c2e7881d8592 0x16fc2e8818f07ca) (w 0x143426c84eb0776 0x12bc05983dd0b1a 0x126c24c8537093a 0x143c22c85d289d7)) (q (w 0x21a606a83bb0b1b 0xeec1ec83370d9d 0x13ac43484d70baa 0x14d402983ab01ea) (w 0x134c224887889d7 0xdfc22c845f065a 0xf5c2e6837d0706 0x2b7c13a827315fa))))) (q (q (q (q (w 0x9ce060850f07b2 0xef408c842509d5 0x1b4a212c04b0292 0xb4279444991ee) (w 0x123c202840b0996 0x21e622586d290d3 0x21a4269889186fa 0x29fc18381570d8a)) (q (w 0x75c12c820b02aa 0xf943664869806a 0x2566231845f0d8a 0x108c4b5c8cb07c1) (w 0x9141c1853f09c6 0x138e43c86bb0d22 0xb1452681690811 0x138c1be84cb06f2))) (q (q (w 0xed41dc89590a1e 0x21a424d84990892 0x138e06085d908fa 0x143c434c4590da5) (w 0x29460e186d292b3 0x63c18380730352 0x256428684dd0d9a 0x256636b8535030e)) (q (w 0x119c366818f0c55 0x7c44ac4a9188be 0x3d4271c72b09c6 0x109432280f70756) (w 0x12c0a483bd0232 0x25663ca85be884b 0x10961de82430849 0x1d9e3b480230ecd)))) (q (q (q (w 0x134c1be88890be5 0x96421f848f1113 0x1bac3854ab98be2 0x2ae424d83dd0a6a) (w 0x2ac42f885ef0592 0x9143b3850f09b2 0x1bae2fc85b91552 0x1bac2fa84d704dd)) (q (w 0x1bae2fc83ad0756 0x17e42dc85df11ca 0x12c1de8119084a 0x2aa61318ade884b) (w 0x1cc103828b0351 0x61c0c783071573 0x11b258ec26304be 0xccc196837f0c46))) (q (q (w 0x11b614983d907ae 0x2c741488623843e 0x3042e285cd0ba2 0x1364286892b03ae) (w 0x134c24e84fa8b8b 0xf5c1be838306fe 0x9d427dcafd0526 0x13642e2c5c50b9b)) (q (w 0x30425d847d04e6 0x135c2e685d49643 0x304590827309b2 0x29fe0c78a7e9643) (w 0x29fc18381c30ba5 0x15cc105829302aa 0x24ac50781d703d6 0x13b42e885d50182)))))) (q (q (q (q (q (w 0xeec2c684d909ae 0x52421281191642 0xb5a2c6c3bd0096 0x282216bc5bf0776) (w 0x2c860398307031e 0xebc2488493017d 0x2d4279892905ee 0x1cfc005803509f6)) (q (w 0xeec4958a0f03d6 0x136431e85bf04ea 0x163416b84d70c82 0x52421283bd0232) (w 0x75c44e458d8096 0x163410e892b12b2 0x1636212804b0232 0x13524acc92909a5))) (q (q (w 0x2c9e1618b25883e 0xebc17b8b299252 0x24ac44484af0922 0x17d426c85f10bce) (w 0x12c1de826f09ae 0x16e2444c58d084a 0x464444821d0f2a 0x16344ff858d0096)) (q (w 0x2a44503458d8096 0x30455c47958a1e 0x2a460e78a029113 0x2224315818d0e56) (w 0x61c26e86d703d6 0x98c58e825f0d9a 0x18ae0eb80c10a1a 0x1b5c0f58a030e55)))) (q (q (q (w 0x6340e786cd09ba 0x23b458e4ab9831e 0xe0c1bc48ed84c6 0x255c1494b1d858e) (w 0xa1c12f8ab9060e 0x24ac3158291043e 0x2c7429f860f0d76 0x1a4422483b50772)) (q (w 0x52406085d90d76 0x163432287950232 0x16342fc804b084a 0x16364188306884b) (w 0x18ae3c485730e02 0x9d41dd823b15bd 0x46411d80f70c56 0x2ae60f3892a8c57))) (q (q (w 0xdcc00980351511 0x1e242698a950576 0x28540dc4a898476 0x159a56fc075031a) (w 0x2a2423180d3131a 0x119c183870115be 0x524287823b0f12 0x18ae315892b1572)) (q (w 0x2a262ea8a830ae5 0x1e240f3885b0ad1 0xeec27d4b2f8476 0x9d45978217016a) (w 0x1e2408c80f71512 0x18ac26b84d90476 0x2ae449986c89513 0x18ac26c84d71512))))) (q (q (q (q (w 0x2842315c23b0f12 0x18ac11d878901ee 0x109431587951267 0x1b5c52183bd0096) (w 0x1e2431589331572 0xef402584250476 0xf6c59586688097 0xce40338ae3084b)) (q (w 0x46409e85e30b0a 0x143a3cac1490c57 0x116433649338ee6 0x23dc3364a118a1e) (w 0x19cc2e183bb1487 0x12c1de81190c56 0x18ae22c86aa8097 0x11543554a898a1e))) (q (q (w 0x2cbe2878b2b8d52 0x6ca598c04b1511 0x121e0c78261090e 0xa4c4d881bb060e) (w 0x17ac0a480f311da 0x143426c86a915b6 0x199408c858b1662 0x23b602586370d62)) (q (w 0x2b32598c1c30d55 0x282438c4b3384ea 0x1ab433d8a0701ee 0x1364354818f09ae) (w 0x63c29a8b358d62 0x13643548b33060e 0x23b409e85cb1512 0x12c35886650232)))) (q (q (q (w 0x3bc062872e8a6b 0x23b63c48a69042e 0x57c48787ff0aa5 0x79c4188307097e) (w 0x19ec33285eb11da 0x14d41de823b0096 0x12fe025858b0292 0x25f42f588ed0291)) (q (w 0x1ac4332858b097e 0xef429a823b0096 0x1c0456f872e897f 0x1e240f38831060e) (w 0x254c49548ed8476 0x8ec3c488ed042e 0x2a0c39748ed827a 0x25f449586ad01ee))) (q (q (w 0x12fc09e88ed09ae 0x8ec3c4804b0d62 0x23fa025c535077a 0x2aa453943bd86fa) (w 0x2ab42e844bf8232 0x14d6231845f0b9e 0x90429a83bb097d 0x16342878869027e)) (q (w 0x14d63a383d6897f 0x276c1eb83850b2d 0x175c525871691db 0x1b64524871692a7) (w 0x23b44a983bb14d3 0x4fc554c11912a7 0xf6225fc4bf0286 0xce43fb4adf9492))))))) (q (q (q (q (q (q (w 0x102a59bc3d90fef 0xb141be83e50eaa 0x2b8c19383db0b9e 0x292c2e885d500ce) (w 0x136426b83bb0af6 0xef43624b398a1a 0x29240338ae307b6 0x46459b8b390b32)) (q (w 0x90425f8143027e 0x27fc4ed857c897f 0x4fc08c84bf0bf2 0x50c09f8aa90286) (w 0xc1a4ffc04b097f 0x1e1e03180650f0e 0x1d72554c3850da1 0xc1c3548b39839a))) (q (q (w 0x2cee287883108be 0x1aac20286db150d 0x18740ab86a707ca 0x1aa459c81550b16) (w 0x2cee0aa8b3b09b2 0xc1c3548aad0d4d 0x143c418845f08c6 0x82c59d86ad09ae)) (q (w 0x17ac31b80c10d62 0x8043554b3b83ae 0x1aa259fcae3167b 0x135c5444b4189b2) (w 0xf945104b438d5a 0xbcc0c3884a9443 0xb2456381ad07fe 0x132c49343ff82ae)))) (q (q (q (w 0xf9451080bf0eaa 0x1cec1ca40bf8cf6 0xcc41bc837b06b2 0xcc657182c9066a) (w 0x135c35380bf0d59 0x2a2426c86a90662 0x1a9406584bb00ce 0x18dc06086b10cf2)) (q (w 0x162c0338b3e8663 0xeac41a825c866b 0xf9424d849706ce 0x136435483350d4e) (w 0xcc45a186b11512 0x17ac19ac58b0d62 0x12c0a189ff1676 0xc1a1acc04b047a))) (q (q (w 0x25f4119883114de 0x1e342b743678d62 0x1e1c13081930eb6 0x314397815f15de) (w 0x8cc10a8789042e 0x162c2f5835906ce 0x12e025814313fe 0x3521acc41b0811)) (q (w 0x128400140d58762 0xec406a850d03ae 0xec408c879515be 0x524085810104be) (w 0x4644ed40038096 0x81a06ac04b0762 0x1b641cac0c1044a 0x1fa2250c6730c8a))))) (q (q (q (q (w 0x2842001c00301aa 0x35609e811904e6 0x46406a82d70c5d 0xec42e240d5827a) (w 0x135c26c84bb0746 0x9ce1d88a430182 0x61c0c787a9060d 0x283c39f8b21140e)) (q (w 0x18bc320863d03d6 0x143426c84d704e6 0xe8c1d8811901aa 0x11240258003027a) (w 0x35602583b10232 0xc09e893713e9 0x9ce2c6811901aa 0x188a16bc7c913e9))) (q (q (w 0x9cc14884d909ae 0x1ae42eb864304ea 0x27d425082d70d1a 0x464001813d01aa) (w 0xe0eb804b0762 0xf1c1e189291649 0x291206ac5e70292 0x82c05a84f306fa)) (q (w 0x1564385803502ae 0x17bc0f58a07141e 0x135c55885f10bea 0x1bac2dc826f09b2) (w 0x12c12280d5027a 0x177c2f185f903ae 0x2abc2fb40d58006 0x46400180d504e7)))) (q (q (q (w 0x972001c04b0762 0x25b206ac10b0202 0x97440984d306fa 0x12c00180d50746) (w 0x128645a86ca8893 0x135c4188307031e 0x1b6216bc2d70daa 0x11244fa82d70f92)) (q (w 0x204c24c82610232 0x3541cf83a304ba 0x1912001c04b0006 0x90c00142d789b2) (w 0x3541d1892a8893 0x46444e853481ab 0x75c10e804b0762 0x9ca224c0030892))) (q (q (w 0x11241d881190486 0xe025800301aa 0x2482139c36f1529 0x9cc1d881190476) (w 0x23b2001c04b0006 0x464025813d0762 0x11c0a442738006 0x46449e800304e6)) (q (w 0x12c06a800304e6 0x116c3554003897e 0x187403281c10352 0x1aa426c8b2e808f) (w 0x61c023818f04e7 0x4f4080825f0b16 0x17ac33286b10216 0x1872023c04b0006)))))) (q (q (q (q (q (w 0x172c5448b351666 0x199435881190292 0x12c06a80470006 0x3561b38b3a808f) (w 0x1abc0ed8613135d 0xe7c35883b10662 0xe8c12e82630bd6 0x1d6c233856e8203)) (q (w 0xa5c080878910b6 0x19c06a826104ba 0x11c0a1858b0746 0xe02580030bd6) (w 0xe72023c2230521 0x134c268836905da 0x40620d86e48097 0xa5e20f88770585))) (q (q (w 0x18fa198c99f0d9d 0x2b1c35f43678896 0x1efc4a085a086d3 0x1efc3f885a48893) (w 0x2b0405d859c897f 0x14d626b883089e7 0x66408b844d00bd 0x142c0f8800d015a)) (q (w 0x284070405f95ee 0x1d4425981f1115a 0x171601c8243099e 0x184e01c824301c1) (w 0x97a311c4650fa9 0x156c2be46e59276 0x116c2f946eb8bee 0x1d6e11287048e77)))) (q (q (q (w 0x96a3c3c237042d 0x17c12e478d9276 0xf2413e80f300bf 0x1fe23cac14912b6) (w 0x1ea60e184ad0882 0xd243d488b10c7d 0x134420d83e1092a 0x12b42e2837d01b2)) (q (w 0x6644bd47a9827a 0xeba3dfc1f1001a 0x7c418687e98152 0x1efc12a850308a2) (w 0x1fc616489888f7f 0x1ea43df47f982ae 0x1ea6001830708ce 0xcdc2b382c9064d))) (q (q (w 0x4442e857100e6 0xac400582ab001e 0x1ea422685c51252 0xc1838467027a) (w 0x125415889288f53 0xe7c1e285c51027 0xda2425c4ad101e 0xc1c1f5885d0896)) (q (w 0x1d141d782f305ee 0xdf41cc88151252 0x4407a80a90b8a 0x1ea442581f10012) (w 0xc3ca813d0232 0x3642a283e086d3 0xeac130832f0866 0x36625687610932))))) (q (q (w 0x1b3a3d4c82504b5 0x2544412c6c711b2 0x1ea4495c2631243 0x5fc0464937860e) (w 0x135439e80251416 0x184e12180390c26 0x100c39f87330acd 0x24a4265800b0556)) (w 0x12cc059861306fa 0xe8c07a8a610a12 0x96c12e87590866 0x613889a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12483739734),(1,1135009921240342615),(2,2332739578841320548247495283851295),(11,653665589781604728124605603854),(12,1012668200547274807223397834770),(17,133606435250206),(23,138550948356126),(25,1139532212565377168),(29,954875284208885897),(35,292766964819165209),(37,1121530462466408600),(47,2821383225409160522249138139255243961521086608),(53,1139547611231764668),(54,842273746773524627),(55,136905574113473),(56,136904768684215),(61,11678122127),(62,4612194984015730008111),(64,9135466937891829281239810894720436752733215793166),(65,1139547607875936432),(71,936836693155233932),(75,12470512452569527910470),(83,1094498966211616915),(85,35061062630343810759237657),(95,75264598447103407342141536),(106,623980117370516576429813792855),(108,626472924476858505515895103641),(124,851278746333962378),(128,136904835448943),(135,121508719665298),(145,79167052046361),(157,9664208929),(168,12886425686),(169,1819509228529090594),(172,4464621029225822289967),(173,6457126128998823690272),(174,1324114368627269638),(196,1121523314298642585),(208,136129065422557340740153045025876571578385),(211,36574175502952480580689952),(223,100065759379479),(227,22746704601116304392371038221099553498937919012895),(236,9003105606937009897651),(237,136355885326525),(240,1139547611231354969),(241,11289920815357093109778),(252,4538425995178212163602),(254,20605488388510002600252167781001789506),(256,79172421288017),(258,1094503917570801798),(272,170157800778040553344717729201773397532706),(279,4612235521359776194637),(293,2434136767347830231678982132613144),(311,999454),(313,15704498272),(315,307039355139028688265558638620),(331,9298280538665083633868),(336,80273610948675),(339,103679292244337237264356408844048860524295088132115953172449853471),(340,112434676561689027270869044),(346,14794739153262386675778),(358,133605830877331),(360,13423403142),(361,15436669062),(363,1135007169910759478),(367,1121502422369714342),(370,7181131823),(371,136351119515694),(373,136903225057464),(378,1486246156249423882),(382,8634067133876504051850),(387,1425454),(388,101167352111254),(389,119311240405195),(391,12886081569),(392,121510599205058),(395,8523269561548874842287),(401,102265319989334),(407,139104933011672),(408,73144218237098086350716953),(410,343036697274970495096527320341632806215711),(415,9335115454169695780896),(418,1712272),(419,1053944579198673062),(422,75264192388990276721197106),(423,1522279351851835410),(426,133055135768722),(427,56630755123222),(428,136904701427878),(430,495431696293117969),(432,76169410743952772562239505),(435,819708464401399840),(436,2776704145149254105116538207646947631870517279),(440,1044962120432017583),(457,9298280542513239875761),(458,4464503914743112024095),(461,66497856775238581778325651),(466,436896998114123801),(478,136904701386841),(480,139104530301141),(481,121509458231453),(485,15705358447),(496,15705358563),(497,74957828291419568188260376),(499,8929066404872709161106),(500,16242229475),(501,16242262243),(502,136355885244595),(510,752161617890566214),(511,581865067724589254096365805582),(512,8597223194669492920498),(520,76473745623137275432468674),(521,1010195646232350740450671951938),(522,1621357445551800392),(523,1621361843598311496),(524,544971293066715168),(530,616552173648623986148947525664),(534,62127373279249),(546,309519165886895822621223804942),(547,133056611459195),(548,1116992773347090489),(549,62128917250080),(564,8597160120635142447257),(566,11419319741545964501228017914599404471852951044128),(579,71031291777372783406145558),(581,9335174031210683621558),(592,136355146317944),(595,9187577528183787102361),(596,170157800778008366903696309316274280988689),(597,977343248056188945),(606,170161290366630200330950537246035797098528),(607,1116998270905163831),(615,16712106200),(625,56998293768630561959699090760206651539866529795797409065834040093660378562591),(629,103679292274989393130910312007273305764063494495322964899840393247),(631,9335174027360312295618),(632,5111781296414971834888599043235872),(633,819738700904062999),(636,76171476923409714874089504),(637,338951812232721435739230918589338391674902),(648,6899775868149443117078),(649,101709188136992),(650,14942159955973048975366),(651,1747451634491162658),(652,1842027226665943074),(653,3350793),(654,1769969632628015138),(655,1805998429646979106),(656,14499591248083033849922),(657,1058442681200525451),(658,846779546028261515),(659,3219829),(661,10884029409635961733186),(662,3186995),(664,297135834677153679078179749912),(665,783705504362233888),(666,8389550127),(667,124804368777350),(668,14315123807345938333762),(669,14647165200672710262850),(670,3318109),(671,14942313105852063088706),(672,80273610948643),(673,15052993570294320398402),(674,1139547611231740088),(675,4427691503485559865415),(678,3187027),(680,121502545084448),(681,7158165463547868733606),(682,307039356319737415769300418588),(683,80273610948709),(684,80273610948638),(685,4464404830053214715921),(688,1058448728514674830),(689,277330306866276256178634063906),(691,1035908187906162790),(692,1089951383434608754),(694,136905574113463),(695,463045192032744552135454482446),(696,80273610948720),(697,702641815480746012),(698,1116972981198831736),(699,1053922586415644778),(710,1425530),(733,819690869933613103),(734,103366643826845),(738,626472923480486623156550967441),(739,657604719695413264),(742,338951812232721435739230918589336512602134),(765,563003285641101341),(768,53332219781137),(776,106115221422217),(777,23112771405698853183658782955196155073456732037151),(779,123616834470152191827386402),(783,1139516821147631786),(785,463901001410535438),(788,1139516821147566234),(789,909408),(830,2454419176951518759556780883542050),(877,783705507583754289),(878,13429788191944845393964),(879,864786795630829615),(880,62128917135430),(881,1121523865061171353),(882,56826413297785957559689230),(883,4058499894839557218321),(884,292764765259038737),(885,74958713771164452685873182),(886,1117019159009239136),(887,136349643309145),(888,1094503917638443206),(889,106114683740217),(890,6715159842164379942977),(891,436897547735801887),(892,100617260687510),(893,873799495061995695),(894,15839617219),(895,463036122395363842618812530702),(896,828762948495417479),(897,1094478076094898346),(898,508942495779250208),(899,702623118883528763),(900,544999333096513592),(901,1058439924568932382),(902,544971293066526745),(903,828762948562706567),(904,91816737947702),(905,481917598943272974),(906,7822288785896996495509),(907,544988887064903712),(908,8965991420966902775942),(909,6862981522973755818122),(910,1139547611231355057),(911,1139547611231568050),(912,851266649557827642),(913,80273610948694),(914,106663165255814),(915,851266649558089786),(916,86322065752122),(917,1134987379708313724),(918,864771402066083904),(919,80273610948704),(920,837749804301860922),(921,463919145969704991),(922,247613398103517356856889933858),(923,1040432131049119914),(924,107214867226682),(925,7449468958),(926,100065961238662),(927,819735405792378934),(928,1116998272918667321),(929,1040432131183337622),(930,139103053611202),(931,136351656386614),(932,136905573728433),(933,1116998272918749241),(934,1094503914618151051),(935,909342),(936,1139547611231617208),(937,129205234262155),(938,136903694680231),(939,1139516821147631770),(940,103366643826827),(941,4464621008333423632416),(942,1058448728581857446),(943,1062978718233223343),(944,1139547611231699122),(945,1094504467595583658),(946,1139547611231748312),(947,16308363294),(948,15704383518),(949,1135007723424800798),(950,1134992872366907451),(951,8389550190),(952,8929061886975671803965),(953,105564794118208),(954,15503745190),(955,436896997308817433),(956,783706608773414958),(957,15435948118),(958,1053905541636317280),(959,7563885732483294199948),(960,842269899086766219),(961,846779546028187787),(962,106114617491598),(963,100617260572822),(964,842274297670213779),(965,9150422813659485626426),(966,56826413405872348616581134),(967,16913375441),(968,4612231017210057261081),(969,544983387358937113),(970,5132066181898775980172122596253840),(971,544999332425170969),(972,517946946456313882),(973,842261651407437968),(974,6494024117452704669832),(975,544999333096251417),(976,770176012574310414),(977,4058765613814977445902),(978,8633918497494601515146),(979,128101225758776),(980,1053945679448522926),(981,55616491363022193669849224),(982,98409981984790),(983,563012083009683516),(984,292764214899187734),(985,97311141625888),(986,98410049232918),(987,103908211359776),(988,6899884008967802126368),(989,8523413684425008275478),(990,97311141593120),(991,626470808635299740231711219886),(992,128656552321195),(993,544999332425162777),(994,62129386684433),(995,129207784038539),(996,623976791680553264061052624928),(997,292766415130460189),(998,9335043357540847386656),(999,864757652734271518),(1000,1116999922856960055),(1001,1067415241476407344),(1002,4058747597217511890958),(1003,252231819058208793),(1004,544965794837291033),(1005,517946396499173398),(1006,37783396411920546150146080),(1007,134706416476306),(1008,76471494575364247365746736),(1009,103908211294240),(1010,134698295296056),(1011,1139544860908855483),(1012,990902980709662867),(1013,95667175825457),(1014,869298093920878737),(1015,134698295427128),(1016,517972787932618790),(1017,4612194985665601339409),(1018,1103448436743397432),(1019,9664471121),(1020,4243233078744013266991),(1021,136903694680169),(1022,648571678561140752),(1023,136903694680241),(1024,684627416971264024),(1025,12953551008),(1026,1049455275437293762),(1027,1094477526070509718),(1028,43525498965730549813264398),(1029,1094477526070542490),(1030,139104060407869),(1031,1139547611231781084),(1032,463901001544753174),(1033,75264635376612656943825049),(1034,14564253830),(1035,508960090112655377),(1036,292766414593589277),(1037,436899747228549145),(1038,4058747620859629199407),(1039,121502545149984),(1040,1094498968359362743),(1041,1099011915513651410),(1042,133056611352686),(1043,62128917135374),(1044,76473524203656097062863002),(1045,53332219789329),(1046,4464621029226963206169),(1047,436896997308620825),(1048,999471),(1049,139103993348301),(1050,9150688559029829476539),(1051,129207784259723),(1052,55012581810496695578968118),(1053,396364600662482969),(1054,495449290290896910),(1055,102815746965565),(1056,396364600662482975),(1057,544997684567400545),(1058,1058449279075721355),(1059,8966176068551893532811),(1060,9150404799260976144438),(1061,5132066197314387961180616553341073),(1062,66526963638304),(1063,106115221422225),(1064,138555110088899),(1065,999527),(1066,7748542322751646138400),(1067,128108608635078),(1068,1089973376754573487),(1069,12282175623),(1070,15503999174),(1071,869297544769020057),(1072,123314123386402266510065730),(1073,8389509179),(1074,127008760971407),(1075,1139516820946133145),(1076,16912449647),(1077,1094477525197996179),(1078,109407313256470),(1079,74959009283906837427200087),(1080,106114684551321),(1081,292766964886265885),(1082,292766964886249497),(1083,16913359043),(1084,1134975282328567840),(1085,508967238280945712),(1086,436897547735801881),(1087,119303521927200),(1088,396364600662286361),(1089,436897547735523357),(1090,1094490721619607746),(1091,106115154460838),(1092,2231280477615814722042217193881631),(1093,8523413676186859257991),(1094,136904701657304),(1095,1121529913650503896),(1096,1135026411431272480),(1097,1121523865061171383),(1098,1094477526137757862),(1099,9335174031210750476482),(1100,544971293066502169),(1101,495439944173740049),(1102,391843957598208031),(1103,508963389251969098),(1104,8633995072433034772634),(1105,869297544366366874),(1106,16644243545),(1107,292764215570333721),(1108,101167352135815),(1109,1121530462130938039),(1110,116560246309013),(1111,562985691509030944),(1112,396364601467789343),(1113,136904768684185),(1114,999531),(1115,8389509227),(1116,15089999657227778498594),(1117,1040432681274515591),(1118,562985690770702365),(1119,127006881423399),(1120,111607812849678),(1121,1139540462862344379),(1122,7382851643),(1123,116004383023126),(1124,396364601467592729),(1125,136904701575321),(1126,544983389170819097),(1127,7158129430352400441490),(1128,999537),(1129,1121502422637977753),(1130,76472675203001665288863776),(1131,1139547061408841916),(1132,7718420587),(1133,73449401725068866288173190),(1134,7718420539),(1135,4612235521361185693756),(1136,563003285104230429),(1137,139104932790485),(1138,833234654902616093),(1139,1139544861848600780),(1140,101167351095335),(1141,4058747614811845287953),(1142,9150233632238767628320),(1143,16913375453),(1144,436899747295928349),(1145,1135036313882042570),(1146,1139516820409286813),(1147,62128917282848),(1148,1053925882802675799),(1149,60479381282886),(1150,130307833028746),(1151,136904701575361),(1152,108807788399861599707005000),(1153,8744815161660094955674),(1154,436884902009831455),(1155,1058466872805515403),(1156,14564253847),(1157,508960090112647193),(1158,106115490054193),(1159,138554908754137),(1160,4538426026516776935446),(1161,16913375433),(1162,9298280542513307263160),(1163,75262753561001015309910150),(1164,1040455772226904199),(1165,74960485185552973719994464),(1166,73146875099735434166681735),(1167,119303521828896),(1168,73148645658343258305454112),(1169,977334450822586399),(1170,4501298320399858393117),(1171,1044962122311344322),(1172,1121515617918664857),(1173,73148646014152368214892576),(1174,1121502421899804825),(1175,116009685147786),(1176,1089974476467519658),(1177,105564794208320),(1178,1094478076094898330),(1179,599233708074455528823834812448),(1180,846779546028163211),(1181,770176012641493006),(1183,436896997979717657),(1185,188591442671487147958897042823464713310313705302925344),(1186,1058448728716075162),(1187,4612231007314452414493),(1188,100617059246230),(1189,563012083009585200),(1190,837769594638655542),(1191,842267147891458078),(1192,508942496047685664),(1193,76171476923422911161360416),(1194,117269494144196338226946082),(1195,122105197422654854925770786),(1196,9187577539179641766041),(1197,139100771664029),(1198,133605831155925),(1199,126456051916854),(1200,792729752825897095),(1201,1058449279075868826),(1202,4611978784841914384401),(1203,1094503917571219669),(1204,8633913992245169733770),(1205,1121524965311185049),(1207,106113610752145),(1208,1094478076094660755),(1209,76472675500278829288685715),(1210,106115154436256),(1211,73450582312183234219262006),(1212,127005405601962),(1214,824257146489102432),(1215,702614870398582801),(1216,127008761233447),(1217,752161614132011022),(1218,873796744135131270),(1219,8966135548799832473746),(1220,517972787932479526),(1221,4612194960923368357905),(1222,1040432681274695830),(1223,6567734513308464062525),(1224,91812912316438),(1225,8670987639222433071242),(1226,6752197464743073595478),(1227,74960485185533728843497504),(1228,139104596238397),(1229,69518621698681120282239015),(1230,75263602093174969877758000),(1231,4169256924873861890073),(1232,76473745663655377353769117),(1233,4058752127206894788655),(1234,134706416558269),(1235,1049400840953397295),(1236,5111711970866040685487522242003084),(1237,851242456342454304),(1238,1035927976296177703),(1240,292766964282294289),(1241,4501528034771005661234),(1242,9335174031210683580598),(1243,129207784546474),(1244,508967235730268177),(1245,69517367193962979648725009),(1246,12953264273),(1247,9664061455),(1248,62129655578721),(1249,432393948578234423),(1250,15435644958),(1251,495452589698662414),(1252,8486006737543637843982),(1253,138554237534378),(1254,105557411618831),(1255,8929021365024385925136),(1256,7158183480145401471146),(1257,1139547061408858300),(1258,824256600088977543),(1259,1135043461848514738),(1260,7158178970498392998043),(1261,53332488224785),(1262,563003281882980369),(1263,127008760971398),(1264,1094503917571063974),(1265,126456722677824),(1266,1094503917638443174),(1267,12416573610),(1268,127008760971335),(1269,544988887064510481),(1270,8929070911221921038482),(1271,101716571013262),(1272,508967235730153486),(1273,1139547611231781052),(1275,1058470170803527855),(1276,129205167136943),(1277,136902151110816),(1278,139104597393596),(1280,1040455770549117063),(1281,96768768483463),(1282,6899875013318856024094),(1283,9298023807093816131738),(1284,96218677125255),(1285,15906709713),(1286,96768768532615),(1287,76170997470230224758325387),(1289,136905573728423),(1290,1135044011536875687),(1291,508963937866612783),(1292,1010195645752699359689353789506),(1293,1139516821147680944),(1294,136905574121665),(1295,1094503917571219657),(1296,1121529913650503846),(1297,1040455770481934478),(1298,134704335896755),(1299,4464621033075656810534),(1300,1089954680358510679),(1301,96768768655499),(1302,1089973376754573478),(1303,128651115544635),(1304,129208119345182),(1305,129200267509790),(1306,15637799054),(1307,4169459615996366561297),(1308,127555698098265),(1309,128658095595687),(1310,58639839069350577686372486),(1311,8188157999),(1312,436884902009765917),(1314,563003285641371677),(1315,1134992876326101023),(1316,1134986279256858705),(1317,702640713217220636),(1318,1135033558256771143),(1319,101167351849095),(1320,1134975280180764719),(1321,1062978719843827886),(1322,1117019159009239070),(1323,9335151500565276999836),(1324,129758144053387),(1325,4058558448232722522134),(1326,9334899264346762444856),(1327,101167352135855),(1329,76171514204269011489194167),(1330,846779546229465235),(1331,66526426882078),(1332,76171476869368720516636704),(1333,1089950282312196177),(1334,100617126535338),(1336,106115490054319),(1337,136902151209135),(1338,8670843516337842946223),(1339,563012082338103325),(1340,133056142172327),(1341,102816283967627),(1342,106115557187614),(1343,8670811983992216232071),(1344,869298093920854161),(1345,1094477526137757831),(1346,47283362471983),(1347,128100688330769),(1348,999520),(1349,869292045667369112),(1350,1121524414548639938),(1351,75262753561001015309992088),(1352,11745239175),(1353,128104850079910),(1355,824254950485901447),(1356,1049434931854622862),(1357,9187451427393683931302),(1358,842270998262898835),(1359,842274297670353043),(1360,62129386676241),(1361,1040432681274720431),(1362,127005942538390),(1363,127008761110662),(1364,1116954286749327447),(1365,8389484591),(1366,1058472918978617519),(1367,544988887400505376),(1368,127001982623774),(1369,1135044011537268920),(1370,1135044011537260737),(1371,96768768688263),(1372,76171292618135405923106970),(1373,1139547611231748280),(1374,463924093771833369),(1375,128655343706227),(1376,100065758928919),(1377,134156727853234),(1378,9150620988537844391975),(1380,391843957598109727),(1381,770176012641493030),(1382,432381302382387232),(1383,292766964886265881),(1384,292766964819157017),(1385,101167351906439),(1386,16913375373),(1387,26391433494559),(1388,8188125231),(1389,6442901527),(1390,74962034432828689017921574),(1392,1099011913835569335),(1393,56630687957006),(1394,76473745663677919288377497),(1395,47282154250255),(1396,5755947148234163945504),(1397,122408351372412926619615298),(1398,1139539910891790493),(1400,128100688822369),(1401,123315045737123898500644930),(1402,837770698042949747),(1403,1139547611231649980),(1404,8929174477518729814162),(1405,842258352268427350),(1406,5839020054),(1407,8188207211),(1408,6899789433930282745942),(1409,499947942988881942),(1410,1094499511604994134),(1411,136904701657263),(1412,1121529913650503855),(1413,62129655382064),(1414,129758144340138),(1415,508960090112925727),(1416,133049162055739),(1417,96768768655375),(1418,106114617417881),(1419,13724936101522781741108),(1420,53332085841953),(1421,33551270559020858906771487),(1422,53332153016342),(1423,116010960470195),(1425,15704383574),(1426,136903694819512),(1427,9187451442788793073848),(1428,9187433423991565910169),(1429,15704383584),(1430,1121523314500059289),(1431,15704473696),(1432,52780920610863),(1433,4612118399728897753117),(1435,79171347513376),(1436,1058452027854938278),(1438,9664462929),(1440,128651250065504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afc10e841b09a1 0x18fc03983ff0522 0x184c13184ff12a2 0x4f408c80d9126e) (w 0xc183879508ce 0xe8c12e493d86d2 0x2b0c40749418a16 0x1214105496d895a)) (q (w 0xdf40c288b102aa 0x87401c88cb0836 0x6ec1ff82910d7e 0x1b3c06088310526) (w 0x24844a880730c7e 0x24f44a0826312da 0x1e54233811906d2 0x17121b4c003060e))) (q (q (w 0x19ac49ec44d1252 0x19a42a2866f09ba 0x2274105821d02ae 0x18bc060866103ae) (w 0x24a4465866892f7 0x1374335844d07fe 0xc4bd80d90cde 0x27343178661027a)) (q (w 0x171440a835892f7 0x5540ab8669135f 0x212c0f8820b0012 0x10924fac62f03ae) (w 0x19ac33683ff066e 0x27d44b6866f09ba 0x18bc060883112f6 0x4f408c8369139a)))) (q (q (q (w 0xc183879508ce 0x137449e86a886d3 0x109633d85450d5a 0x212c0f88009135d) (w 0x5540ab86a7084a 0x75c44e820b043a 0x1a9a212c63715b6 0x11341ff89291196)) (q (w 0x36435684dd0d52 0x109403986370cf6 0x2b3206cc003027a 0x3644a0884b84c6) (w 0xda43328831084a 0x1e54233813d0232 0x17ca06cc003060e 0x10961be83698896))) (q (q (w 0x171609e81190b8a 0x17cc43dc1c310f5 0x17ca4bdc441127b 0x27d613189af92a2) (w 0x178c2e2897b1282 0x1e5423380d90bd6 0x36618380030232 0xf6a2e2c44d1251)) (q (w 0x137441847958fee 0xd760c3835c93ff 0x28462cb82250b01 0xebc02a84350331) (w 0x142412e850b07da 0x256c1e4827d01e6 0x290e43d86d087db 0x1bd61c2844b0de9))))) (q (q (q (q (w 0x2986131841906cd 0xe8c37a849d0a12 0x22742f946f5870a 0x2a56112870514df) (w 0x75c54a81a70c7d 0xe1437a8a6104ba 0x1bd62208a43034f 0x1bd2521c32b0ded)) (q (w 0x203237ac30708ce 0x70c47b82930762 0x69e23381a70da2 0x69a406c2630831) (w 0xc1c08c81a78dea 0x11fc20a81fc8deb 0xcb4290855d1202 0xf5c1ad82c9066e))) (q (q (w 0x20c4458837907b6 0x18bc060884d070a 0x199c32f85e30ce2 0xc1c27281190dea) (w 0x1d2c598829483fb 0x3640fe86650deb 0x36618380030232 0x7f602a843511f9)) (q (w 0x2bdc28587df075e 0xf2413e80f30a12 0x137446848fd92b6 0x21ec42d857092b7) (w 0x298611d878901ee 0x27f41e287df075d 0x15c40c9805508a2 0x9740f3885b10f6)))) (q (q (q (w 0x8ec3c48a6104be 0xc1c23387df8882 0x298427f84a694c3 0x8ec59444a78476) (w 0x15a44ff857694c3 0xac4005800f0872 0xe841e2836f14c2 0x1e24285850713e6)) (q (w 0x22a42b845078476 0x20924f9c0f704aa 0x94c42d857114b2 0x1cc4f9856f03ce) (w 0x27ce11d87890be6 0x129c283826312a2 0x129e18384670232 0x64c4ffc4dd0cd5))) (q (q (w 0x3dc0f3825f0cde 0x3145694a618eb2 0x143a561c23b152b 0x1e24561872d14c2) (w 0x27043364ac78476 0x2b1c27f84d1081a 0x143a563c23b0882 0x94c3378a5913fe)) (q (w 0x1cb407b856f03ce 0x273456385071586 0x119c11d8789094e 0x236435444a7860e) (w 0x79c12f86ad0326 0x2b0c397875901ee 0x212c4ffc23b0f12 0x119c08c84a70cca)))))) (q (q (q (q (q (w 0x129e001830701b2 0x64c563c87b0ae1 0xaec0094ad391ae 0x8640f38165096a) (w 0x13742bb44b5842e 0x12d40628ac695bf 0x1424285844108ce 0x12d63c483a301ee)) (q (w 0x2b1e4e9844115a5 0x9740f3846710b6 0x1e2418384b504be 0x143c56f8568896b) (w 0x14dc2338821087e 0xeb412b82551152 0x15ba569c3ab01ee 0xd5c2f7456f80e6))) (q (q (w 0x17dc1c2816715bf 0x225410b80b50ade 0x231c4834aef83ce 0x1fc42bb48c78a06) (w 0x2092590c5690ace 0x1fc42f8487b90f6 0x1b0a3f8c5f50bde 0x209256ec6d515ba)) (q (w 0x2b7656e83850896 0x2ca615682fb0025 0x59c1f48add087e 0x1e2410c815510b6) (w 0xe141ab4add84a6 0xe1448884c0966b 0x61420686cf0da2 0x20c414981bb0386)))) (q (q (q (w 0x2d406882131677 0x2cfe08c826315ba 0x15640c981670fe1 0x22a413081550ade) (w 0x119c5778b3f042a 0xc18384b515a6 0x2a5439647f18f12 0x102254ac78914c2)) (q (w 0x59c15f840d05a2 0x19b41f483551382 0x1104281843f075e 0x13743358a5905f6) (w 0x216c129866f0e5a 0x2a54569856f15de 0x1fc42f187730a1e 0x1e2400184a7060e))) (q (q (w 0x64c46b450381b2 0x3dc0f387f184be 0x216c3978759152b 0x140c332884b0f12) (w 0x129c06c83070232 0x36606c82370006 0x6a2253c48f087d 0xdcc45645038dbe)) (q (w 0x174c13a86d295df 0x2d0e16c824a967f 0xf641ed83010766 0x2d1619c8325064e) (w 0x1a5c351858908ce 0x36408c80cb0cea 0x1a5418389bf0976 0x135c34f4b4781b2))))) (q (q (q (q (w 0xeec47b869c9693 0x1a545a5c5c90d46 0x4645a3813d169b 0x1d043744b4f81b2) (w 0x2d4608c86630b12 0x198c351874115d1 0x2d3c5a8813d15d3 0x2d3e18380d90232)) (q (w 0x17e13e805f04bd 0x1a82281c1870a05 0x156e31a85890ab6 0x1f8619b87e111ed) (w 0x70c3f18b518386 0x198c2338b538d3a 0x2d5e34a811916ab 0x1a7250cc32d1431))) (q (q (w 0x2d66183846716a2 0x2d6e1dc83b50a85 0x28661ec8a1907ad 0x198c3a087b716b1) (w 0x2d5c5a74b598d2a 0x5225a7c0d9060e 0x2d1c11d878911fa 0x1dbc34f4b47969e)) (q (w 0x2ae45418afa96af 0x8ec3c486a316ae 0x2d4c1838467027a 0x46434a866308ce) (w 0x2d1c5a780d9060e 0x119c1ae825e9573 0x70408c80f30fc6 0xc1c2c486630292)))) (q (q (q (w 0x213450c435d81b2 0xa4c13682710a32 0x19d408c8a851433 0x4f42e486030d2e) (w 0x21345ad4afb860e 0xa4c13682710a32 0x255c426853e968f 0x2d3e1da83b904da)) (q (w 0x172457d8a85168d 0x198c350835d027a 0x19d434b86030d2a 0x2ae406c83070232) (w 0x162c4b2864e81b3 0x87c040435d8d62 0x2ae612481a892cb 0x2c742544afb9362))) (q (q (w 0x160c32e80c10672 0x18b42ff86490ca2 0xd8412489b08953 0x119c41884db0b32) (w 0xd760a8835d0952 0x17e21b0c4db1061 0x1784254c46710c6 0x1ba25aec11906ba)) (q (w 0x160c19c81c112ca 0x193c2ff86490ca2 0x2bea4b2c9bf0c5a 0x122c2c74afb8382) (w 0x2bec2c8859507fe 0x26fc28784e109be 0x2d864a8863e96bf 0x137c3208af704c6))))))) (q (q (q (q (q (q (w 0xf242338b5f0a1e 0x4640a48b5f92ca 0x2bda5b1cb5d02a2 0x143c26f85f513ea) (w 0x46439d81490792 0xc1c5ae8b630bc2 0xb244d149f581b2 0x136447284fa9347)) (q (w 0x119c1dd82750a1e 0x178432e85c10182 0x136c52844fb8c5a 0x1db4472c8310526) (w 0x2d4432b44fb89f6 0xdfc4304a5184c6 0x14645ad83d707b2 0xa4c14881bd043e))) (q (q (w 0x17040608b1d14a2 0x17842ff86490ca2 0x91c44448618c5a 0x78436442478492) (w 0x1cc16483ff1082 0x1afc24586ce83c3 0x70c10e81e10d8e 0x137c12382930522)) (q (w 0x17ca0f0c83109c2 0x9a44d74a518386 0x7860f08b518b72 0x7842df826916c1) (w 0x46427d846710c2 0x23925aec13d060e 0x172c23381e104d2 0x4645ae86370c9e)))) (q (q (q (w 0x5444fa813d060e 0x91c20c49f581b2 0x26fc2878afb0b2e 0x16043a3860095f7) (w 0x25942338afb0c6e 0x1baa4b2c1510232 0xc1c4b285df0232 0x1062375c9f501b2)) (q (w 0x17dc2ef85e104d2 0x2640fc49658b72 0x22740de84c51162 0x20c41c28225052a) (w 0x8943684afb8cb6 0xa4c0e1829116bb 0x2bec2338831048e 0x296e52d829096c3))) (q (q (w 0x2d843a5864f08ce 0x14645ad4b618182 0xa4c1eb822b037a 0x16fc134884d0522) (w 0x18dc31686430e8e 0x2d8431c85fd0c62 0x1bac09e896502a2 0x364183811913ea)) (q (w 0x122c1ff86688dd7 0x1384339866f0cd6 0x273449984db09be 0xffe2f1862f0ee6) (w 0xf6c4b2c3370cd9 0x19c45b0c38513eb 0x199432383ff16c7 0x54418381190dd6))))) (q (q (q (q (w 0x13b447b43ff81b2 0x1bae183865712a2 0x12b45b2c1791459 0x135426986eb0cba) (w 0x8ec08c850f1246 0x160c1ff833908ce 0x3642f080d9060e 0x9b413885308dd7)) (q (w 0x195a491c293052a 0x32c5b3c9230386 0x17fc25d82030232 0xc1c09e85c10ca2) (w 0x1bae1ff80d90dd6 0x1aec30781a10b31 0xa4c13582650d22 0x218c2cc4b698232))) (q (q (w 0x2da65b481c116d7 0x1b4a3b6c76d0525 0x1db40e1850f09b6 0x4645b4813d0edb) (w 0x6825b4c30708ce 0x165430586890d6e 0x2374131826515ee 0x5241e487eb0526)) (q (w 0x2da418384670232 0x68606c81510dd6 0x12b41cf83c51025 0x98c3b88af70ea2) (w 0x182e11d829311ba 0x1b3c3a884691575 0x70c28784df0476 0x2da40d0813d0c16)))) (q (q (q (w 0x544183811908ce 0x68637583ff01b2 0x17d42f984ab0ea1 0x163426f81190afa) (w 0x1bac0d0823b0952 0x2d42234c30707fe 0x1bac0d08469027a 0x14c20d0c3070232)) (q (w 0x3a4128829103ea 0x7042c5813d0b96 0x136c1358293037a 0x1a9410181190196) (w 0x268435641f58c0a 0x70414988dd04c6 0x19ec08c858b0292 0x172c1348acc88d3))) (q (q (w 0x7d43588469027a 0x12ec183811908ce 0x68432783ff0476 0x6860d085eb01b2) (w 0x7d62c183390ded 0x11a628c8b5b07ad 0x12ae149826d04e2 0x14c61c28b4f07ad)) (q (w 0x11a6148822b08d1 0x170425581bd0a62 0xe1442681f5027a 0x196c2ff86490ca2) (w 0xc1a0fac1510232 0x2ae428744ab88ce 0x46414989bf0a63 0xc1c0d081f50fd6)))))) (q (q (q (q (q (w 0x14c2302c4ab01b2 0x1c1a344c29300e6 0x213423446a58386 0x14fc151809688d3) (w 0x1ade4aa89570a9a 0x1bae1f983ef0981 0x5340a780e90499 0x174c1da86eb0d6e)) (q (w 0x1bdc1158303109a 0xe140e1829107ae 0x1a94368850f09be 0x181409e86890386) (w 0xc1c08c81f50956 0x53e0d080d902a2 0xa4c03984670a61 0x53c3278b310232))) (q (q (w 0x15f20a7c0d9060e 0x4640fac5f713d6 0x3640a881a1029e 0x4f440c85b8849b) (w 0x53c2f08119049a 0xe14234424d81b2 0x176c2f285ed04d2 0x15f409e85b90bee)) (q (w 0x178412681bd0382 0x3640a883070232 0x53c2f5814f0342 0x6865728750829f) (w 0x1384339866f0cd6 0x1dcc28784db09be 0x191c33083ff0476 0x1802126c0d9029e)))) (q (q (q (w 0x9345b14269870a 0x53c33281510232 0x29e451640d981b2 0x9364c18218829f) (w 0x7041ffc12d0525 0xac4155840288d3 0xf444d384d48a63 0x174494460586fa)) (q (w 0x22418a82968d6f 0x134c0bf84af0122 0xe6c47e429789aa 0xc4c04743158792) (w 0xe6449488970632 0x5cc04443138ea2 0x3bc58043198072 0x1a6c4a186ca8737))) (q (q (w 0x36c1b688ac8dd7 0x13c18c436d81c6 0x1640f3889504c2 0x4b436f8292809f) (w 0x71c2874319860e 0x75c0c388890c8a 0xc64131825d04be 0x3cc096830708ce)) (q (w 0xc9c5a186f6838f 0x16245a286a28633 0x119c09686750d2e 0x32c25d81c700e6) (w 0x26c42cb41c7860e 0x1f742cc4813825a 0x4b41c2882b0b02 0x276c27688308fbb))))) (q (q (q (q (w 0x1f742cb86d91026 0x71c2adc55b025a 0x17a0e3c307025a 0x17e07983ed0792) (w 0x17c0e382430ab5 0x1afa02fc307025a 0x55c0c281c78836 0x14440d6455b82aa)) (q (w 0x6ec0e1855b0a23 0x1f7609680c10dfe 0x1f7409685bb0dfd 0x3cc03984670072) (w 0x1cc23381a89027 0x225e12f81871033 0x4b44098a850dfd 0x3cc183807308ce))) (q (q (w 0x88423648138486 0x183436c821f07fe 0x222458e868d0d72 0x4b40608395113a) (w 0x139c262422188ce 0x2bac1eb43958516 0xa42273c12d12ae 0xe54273c4e70456)) (q (w 0x190c418884d0352 0x17f431886450e8e 0x11f421182210c72 0x75c0f881870332) (w 0x119c096825d04be 0xfb4079830700e6 0x11b2110c009000e 0x255c26b84d915d6)))) (q (q (q (w 0x87c35c860d0db2 0xa4c57e8291044a 0x4b40608831163a 0xffc42684e6872b) (w 0x18c432287470c86 0x98c1ca86390bfa 0xfb4183812d0442 0x75c145889c8443)) (q (w 0xe54131825d0dfe 0x11b60398467025a 0x183612e88450e31 0x183413184e707fd) (w 0x1364320863d10a2 0x190c418884d09ae 0x17f431886450e8e 0x4b4110846d0c72))) (q (q (w 0x204c1f680f3060e 0x4b454282948443 0x204c18382210e82 0x1fac40c405f80be) (w 0x3cc12f81870443 0x25442c9446d860e 0xc1c236826308d2 0x1e742b8446d825a)) (q (w 0x61c40c81bb0386 0xe411d878904be 0x26a457c83ae89cf 0x24c02882eb0786) (w 0x15c400780590112 0x98c4a883ff0376 0x15bc0f3878911fa 0x3cc42d812d08ce)))))))) (q (q (q (q (q (q (q (w 0x216c27380390476 0x11b6079830708da 0x7042cb83850ff9 0x143c27688ec89cf) (w 0x4b453484e707fe 0x139e1f6830708ce 0xf6423488b915e5 0x1a843518339109a)) (q (w 0x19d434b86030b12 0xfb4183812d09ce 0x11a606c805f08da 0x135c2768aaf0da9) (w 0x119c09683ff0a1e 0x1e7429a856889cf 0x1b32273c4e70376 0x1b5c395884511b2))) (q (q (w 0x15bc0f3825f09ce 0x1dbc36a44e788ce 0x15042ab84bc8a6b 0x24a150c5690542) (w 0xe1415080591486 0x6ec233812d0a6a 0xffc0e186d3037a 0x15bc0f384e704c6)) (q (w 0xe411b885b0f12 0xfb4079830708ce 0x15bc0f38b568543 0xa84351823708ce) (w 0x17c23683ed08d2 0x17e18380d901e6 0x9d427689db0af5 0x1732150c12d0526)))) (q (q (q (w 0x16042bd80c10776 0x7041504469825a 0x119c28784d908d2 0x2040fd82928543) (w 0x183c35d81c10dd2 0x4b42cc8a490d22 0x140c12d408180e6 0x7ee1838af703e2)) (q (w 0x2040fd82630a65 0x119c09683a301ea 0x225a0fdc30700e6 0xa840fd87eb0fc6) (w 0x7ee121812d060e 0x276c1dc83b50631 0x1a5c2c485c90672 0x4b406581fb0cea))) (q (q (w 0x17c183807308ce 0xa9c27541fb8976 0x1912150c12d09ca 0x3dc1d5812d09c6) (w 0x184c49b42a781ea 0xa9c57b850b03e2 0x4b415080f50746 0xa86183846701ee)) (q (w 0x14545ad803f01f9 0x1b3c0a9851903be 0xfe0a680150d6a 0x4c06d82bb0165) (w 0xfc10540b38e7a 0x156c0d68685163a 0x2cc31f80c1043e 0x70c0de871f0ba6))))) (q (q (q (q (w 0xa1c14982910376 0xe4150826304aa 0x39c1d580f701ea 0x1cc233812d01b2) (w 0xfe0fd805f060e 0x17f42df85bb1245 0xe43ee80b38c72 0x1cc233812d0196)) (q (w 0x17c183803f0976 0x2d2a01fc24303f6 0xc1c096803f16aa 0x9d436c403f80be) (w 0x4b43e483950bae 0x3f60968307034e 0x3f432181a70f91 0xfc02f8307025a))) (q (q (w 0x3f45ac8ae881fb 0xfe02f812d007e 0x15042ab81c11245 0xdb207ec5730b8e) (w 0x31445482190042 0x4b407b80fc8043 0x61c110830681fb 0x1fac1ff414d84be)) (q (w 0x3f40a6815384c6 0x12ec10183070196 0xfc11d80210f12 0x15c207ec0d900be) (w 0x15042ab89230386 0x4b406580f70ae6 0xeba0a6c7890406 0xaec15682b9079e)))) (q (q (q (w 0x245403841a7855e 0x8ec01c879d02fe 0x69c0098a070383 0x5342b781e70f12) (w 0x8ec23384bb0042 0x119c3ef850683bf 0x171441241fb860e 0x3c4f984ff09a6)) (q (w 0x7ec13189510ae2 0x5342b781e703be 0x8ec3c4802101fa 0x119c09680d90976) (w 0x3f601f805f060e 0x4b44a180210299 0x87427884f8829b 0x5360968953029a))) (q (q (w 0x3d41838ad30969 0xc1c06c814d046e 0x77e0968952829b 0x250c37588b70db1) (w 0x840098a0f03be 0x119c09680d90f12 0x3f40a681a7060e 0x24120d3c05f007e)) (q (w 0x13c42eb86d904ea 0x3f409681a7043a 0x2b1c12f41a780be 0x15bc0f380210f12) (w 0x54e0a9830708ce 0x2d410980391675 0x54c25a826315ba 0x119c096856f03ce)))))) (q (q (q (q (q (w 0x5340d38237060e 0xfc02f80d901fa 0x5365ab86a281fb 0x15bc0f38b5308ce) (w 0x1e24010872301ee 0x54e233812d0476 0x2a140968b471431 0x180c2e481530d42)) (q (w 0xfc07e86750d2e 0xfe18380d900be 0x17e36984db0cad 0x135426984b31519) (w 0x9ac47240fd9252 0x4b400587390e56 0x924276865c82a7 0xdf40d4829307ae))) (q (q (w 0x9404980e30376 0x4b4047807f006a 0xd6183807308ce 0x37c072801f0e79) (w 0x40e02e81031252 0x7b425b896b0935 0x10f4160837d09a6 0xbac3c783430dee)) (q (w 0x36428780350656 0xeac076835d08ce 0x6540968307075a 0x54c08180f1007e) (w 0x4b41ae80f101da 0x90c06c8307007e 0x1b4c4318656806b 0x1cfc4cd8b208207)))) (q (q (q (w 0xab44c9898710ba 0xabc155800f0022 0x54e18382b10016 0x2a320d3c2830229) (w 0xa0c26a8113015e 0x77e0d3805d1252 0x77c1d888f70205 0xd41218467025a)) (q (w 0xc1c09680d906ba 0xd601f815102a6 0x21ea081c12d16bd 0x77e2338441089a) (w 0x4b4285843d1255 0x88612180fc83f7 0x1c7c0ca81fb03be 0x3b41d583ad03da))) (q (q (w 0x54c183846701e2 0x5fc04941df8792 0x1d444b68a0b01ae 0xbdc49040d79576) (w 0x98c06b8355075e 0xb0402e877f022a 0x119c09681ed01fa 0x24a407240d78792)) (q (w 0x2b4088803900ba 0x77c12183c901ae 0x3640a980350206 0xd601f8151060e) (w 0xb0c057836f0225 0xa0c26a84d3083e 0x4a06bc23b1252 0x8ec07e410390b6))))) (q (q (q (q (w 0x13543a88b6481fb 0x7ee0bc8aba83bf 0x33c10b821903e6 0x216c009805b0222) (w 0x16e1e6823b03be 0x30c10c817701b5 0x1caa02dc05b015a 0x3c008873110c6)) (q (w 0x33e18384670016 0x143c59b84ed0101 0x119c09686df07fe 0xf1c0d34081860e) (w 0x1c9404080d700ba 0x16a040c0cf10b6 0x3f442d87250476 0x1cc4462857680b7))) (q (q (w 0x3c00882ad1326 0x20402d82b10016 0xc1c06c803508ce 0xc1a01ac03f02a2) (w 0x2060a8812d09f6 0x119c43081e10165 0x4b418380cb0102 0xd425d803f02a2)) (q (w 0x9d44a886568103 0xc1c096865d0b82 0x4b418384670eda 0x19445b385c08167) (w 0x12ec09680cb0bfe 0x295a067c3070406 0x1d441be83d70762 0x70c09686cf095a)))) (q (q (q (w 0x33c305850f09be 0x20411d80b308ce 0xfc0968307006a 0x4b457d862c806b) (w 0x4b412382928103 0x89452d40b39062 0x30405981c30da2 0x4b41b340b3825a)) (q (w 0x20423380b30e8e 0x195a040c151060e 0x196c1c286f7066e 0x99c13283e28167) (w 0x32c0968293052a 0x70c36840cf8406 0x33e05980cf060e 0x35e0968689060d))) (q (q (w 0x137c2628b1707ad 0x1aec28f856b0a1e 0xa2c52e83850c1e 0x98c352826504d6) (w 0x3f60de8385025a 0xd8c1ba82c91201 0xcb45ad83bf06b6 0x14f42ae86f707ae)) (q (w 0x8ac4ab851d0a32 0x21340de81c3070a 0x1ad40968291025a 0x20c426d86090d0a) (w 0x33c06b81c301fa 0xd404084ab0166 0xd6183803f02a2 0xfe15182a50651))))))) (q (q (q (q (q (q (w 0x30410381d70f19 0x1d6445480128103 0x14344448acc8167 0xfb2067c18703ae) (w 0x25f40f286b111fa 0x97c067863701af 0x3cc34a830704ba 0xc1c01a858d1096)) (q (w 0x61c57b89ec819f 0x1bfc0d483a301ea 0xd418386f51662 0x3f459986b081fb) (w 0x172c18380730a1a 0x3dc3f840fd806a 0x2cc54a872e8223 0xa5410e87890042))) (q (q (w 0x27fc33d86ab0386 0x172c28682750d62 0x13740c986a882ef 0x79c07b86ad04be) (w 0x1e2401080b30e5e 0x3f40bb85130cf6 0x212c183803501b2 0x163401a8307019e)) (q (w 0x1ab451086a8819f 0x1ac207ec4d709b2 0x3f607980fd062a 0x1a9c07e874b040d) (w 0x75c105815502ae 0x3cc18380d904ba 0x55c28840fd8c6e 0x2fa0bbc0c100e6)))) (q (q (q (w 0x26dc22940bf8486 0x2fc4eb82530ec6 0x1aa40bb86a707ca 0x9f426b84d90d5a) (w 0x18dc06080fd0e4e 0x3cc28682450d2a 0x1634067811f0b96 0x1cba05fc307006a)) (q (w 0x1aa406280c3108e 0x135c26c87870d5a 0x2fc06b825d0e4e 0x33c08f85cb01e6) (w 0x2fe01a82450b1a 0x33e12788e90359 0x18dc28682471599 0x92414681a881af))) (q (q (w 0x171440740fd8a1a 0x19ec10e874b0ea2 0x5dc598828e82ef 0x47c2e583c901fa) (w 0x1ab427086a901ae 0x1cc26d86b109be 0x92459881a881af 0x2cc414980730a1a)) (q (w 0x5de1f28aa681fb 0xbec21f8493075d 0x69e10c8215130a 0x1bb40d4818707fa) (w 0xb2435586a70cf6 0x216c39281770d4e 0x172c02d83c9046e 0x35c59880fd023e))))) (q (q (q (q (w 0x1aa435686b100e6 0x143427084df09b6 0x1a5405f864f0b1a 0xd433d830701b2) (w 0x6040ba8404806b 0x2fe3ea86a680b7 0x223206bc1351179 0xe406d40fd924e)) (q (w 0x3cc565825e83c3 0x17e423380d70b72 0x20c455885ef02ae 0x17742f085df0bf2) (w 0x25ec28541f3806a 0xa52115c4670746 0xfb411285b9026a 0x13742fa42478bee))) (q (q (w 0x27405080da8493 0x90c01c831303e2 0x26fc123822b04ba 0x36403185dd0bce) (w 0x8ac3724247806a 0x17742ef824708ce 0x442b4422b806a 0xe1434c42478016)) (q (w 0x7cc11585e084cb 0x2aac2f841f3806a 0x1dac418422b8bf2 0x1e242f380b304cf) (w 0x794081426b8476 0x8ac42280f304ba 0x17dc1c28a450b72 0x9ac2f485e70bf2)))) (q (q (q (w 0x8ae0f387a88207 0x118411588d90be9 0x1d4c2ac422b8be2 0x8ec3c488fd0042) (w 0x31406185588043 0x79c0c9878704d7 0x1cec49e42a18e06 0x8415089d30882)) (q (w 0xd42ee81030456 0xd40f985e101b2 0x8601a85dd14a2 0x40e36984d90d8d) (w 0x143a0f9c45b116d 0x1adc14b422b88b6 0x26fc12180390112 0x17d42f78ae300c6))) (q (q (w 0x35c26b8ab10b72 0x17c42f383370456 0x28ca06bc5f903e6 0xe14264876f081e) (w 0x1e3c21c4297844a 0x18c1d7808f091a 0x11141e182f700ba 0xe64494890f01e6)) (q (w 0x5fc26884d5050e 0x17dc06b81d502f6 0x116c0f985f1052e 0x17e42f385dd0be6) (w 0x35e19c8ae2811f 0x177a14bc57d137e 0x36401a85e9011e 0xd42ee85e114a2)))))) (q (q (q (q (q (w 0x29042dc408f8042 0x294401a827d04c6 0xd42f080350bba 0x24a047c08f0042) (w 0x29641f483930f1e 0x13c0e080591396 0x7cc09d85f10072 0x17e413185f312a2)) (q (w 0x8ec3c48ac30ab2 0xd42ee8021011e 0x8414380f301b2 0x13644a78260809f) (w 0x119c28785f90ed6 0x216c3c480f30ab2 0x17e452285b9046e 0x13c2f485f7070a))) (q (q (w 0x13e04780350bba 0x98c2dc8135135d 0xd42ee804f04fa 0x8601a85e10042) (w 0x1cd2027c1671129 0x23e30486b50d0a 0x8401a84a90bb9 0x17cc19b81588127)) (q (w 0x17c42fa80230bde 0x143c27084df14a2 0xf7440e40d98bee 0x8c4da85ef0277) (w 0x138426f85f10bea 0x54423385df0a1e 0x17740498021048a 0x6842fa4159806a)))) (q (q (q (w 0x143c27084df0be2 0x119c2f381590476 0xd42ee80210126 0xd42ee846701b2) (w 0x11344ac40218042 0x2c7c24b409389fe 0x842f540d9892a 0x2b6430a4021806a)) (q (w 0x5663d68760806b 0x564338838506f1 0x19bc33180c113c6 0xd426c84dd0ce6) (w 0x55c2f1866b07c2 0x19a201ac6150cd2 0x1984110415995b2 0xe14338813b1066))) (q (q (w 0x119433289e306f2 0x18bc2f180c10cd2 0x30440841c18cc6 0x75c09d849a83e7) (w 0x278c1bd834903e6 0x135c33786630182 0xd40ac81c10ce6 0x185423285e30cca)) (q (w 0xd6010862f0cd2 0x270209dc05b0a89 0x109c16281ad117e 0xcdc41383270856) (w 0xd433289330cda 0x18544e6866b08c2 0xb1442e41598042 0x7ce51f86148383))))) (q (q (q (q (w 0xeba110c1c10651 0xf54150c2f30762 0x106c07e42a7864a 0xae601080350cc2) (w 0xc9a15dc0211265 0x170a189c409058a 0x113428587211106 0xdf41cc89290e8a)) (q (w 0x19cc33683371196 0x19bc15d84df09ae 0x198433282b907ca 0x840ac80350bc6) (w 0xe1409089f48573 0x191c1f686630b86 0x155218ac67109be 0xb1c090835b0602))) (q (q (w 0xde411083db07aa 0x199c336833706ee 0xf9427287730cbe 0x19bc33183850182) (w 0x178c30a89cd062a 0x199433889330c5e 0x10fc12c82a6858f 0xd24179831d0936)) (q (w 0xf941bb83790442 0x5544f442218cc6 0x3041c28220854f 0x136c33786470cc6) (w 0x24cc163867309ae 0x1dcc4e682b90ce2 0x178c31786150cca 0xd60ac80350042)))) (q (q (q (w 0xcdc0accae30cc5 0x185433289cd0cda 0x88601086690042 0xd6215cc1210b85) (w 0x22ec0c482d102ce 0xb1e01a82210476 0x19ac23088d90cdd 0x191a18ac0210c2a)) (q (w 0xc540f984e1009e 0x843358221006a 0x10f2027c035046e 0x29840c980b5118e) (w 0x1e243968aa505f6 0x137c26b86470ce6 0x88401a88bb0576 0x198c1c2866f009e))) (q (q (w 0x8433282c70ce2 0x7ce26f86468043 0x8601a82370041 0xf9401a88bb154d) (w 0x8dc02782210042 0x3bc3964021806a 0x196427086c8806b 0x1efc19f404f957e)) (q (w 0x4640a187f70f52 0x1634027827b0536 0xa5c2f742218042 0x137434d42bb8bd2) (w 0x1fe434a42c78d3e 0x1aa431b86ad0d4e 0x8411e83070442 0xbee48a86e28443))))))))) (q (q (q (q (q (q (q (q (w 0x135c18ac4dd0d99 0x1cca18cc2210b1a 0x22dc36b4329870a 0xc1c23383190d92) (w 0x13c2c642218442 0x9ec11e829a8633 0xce40e08326867f 0x50c4df88d90b22)) (q (w 0xc1c2338021067e 0x70618c822107d6 0x2364233876f0d99 0x70618384670382) (w 0x10ac16289810359 0x165419c8325064e 0x136436b833f0286 0xc1c2fa80731062))) (q (q (w 0x70418c83eb0d92 0x88418384670042 0x1aa446c86ac8383 0x70618384670382) (w 0x219a110c23d1435 0x5cc2024319847a 0x8f414f834382fe 0x196c27086ca86ab)) (q (w 0xd74120875086bb 0x17821b1c37d070a 0x15ea1b6c5f109c2 0xf6c1b7c1210256) (w 0x25bc1c9c36d0fee 0xe4a1cac3630632 0x41b183950286 0x704010858d0632)))) (q (q (q (w 0x1a6c0348ae28633 0x9921cac6bd0b22 0x1d1c56b8ac502ae 0xc1c08c82bb07b6) (w 0x286c38e81bb0fee 0x70418c833f0286 0x123c1a142658042 0x99415dc7a913fa)) (q (w 0x70418c827b1436 0x996010823d0042 0x292a18cc4db0ca9 0xefe1ed8a490bf6) (w 0x1c821e6c9530001 0xe542c684e109b2 0xc1c14481d30fee 0x164403e8598872b))) (q (q (w 0x40c1b686010b06 0xdf418384670a1e 0x25bc1aa88cb07ba 0x90414d892d072a) (w 0x197203ec02104ca 0xa121aac4e109b2 0x84120829b00fa 0xdac072407d84ca)) (q (w 0x36a1b9c4b906e6 0x4a1cac0e51212 0xc6c02b82c3059e 0x43438a84990752) (w 0x2bc0568105021e 0x3641f08409072a 0xd1403d83730536 0x74c0be817f02e6))))) (q (q (q (q (w 0x21c44288197089e 0x436010823d0042 0x18f2087ca470bf1 0xe4a0cbc62d09c2) (w 0x25bc2c6835d070a 0x7040108001021a 0x166203ec26500fa 0x11c41ec81c509d2)) (q (w 0x1fdc2338103142e 0xdf4371840d0a1e 0x50c1e684670f2a 0x8403e8119027e) (w 0x1a6a03ec265060e 0xc086c6a3116e 0xdbc48f86e286e7 0x21c40e9817f0fee))) (q (q (w 0x90414d8a7d11a6 0xe5611e885e8727 0x29f41b789530219 0xe5411e81d30536) (w 0x1f41c9846710e2 0x436010830704ca 0xe4e2f884d90bf1 0x99403e83730219)) (q (w 0x193a03ec30708ce 0x1f4354830705ca 0x162c36d87f2821b 0x8419f86b112de) (w 0x1aa418384670d56 0x286a132c10d00fa 0x2b8c10e86a70576 0x80436d86950102)))) (q (q (q (w 0x704233827b0d56 0x1f42f5810d0c6e 0x841328143137e 0xc34a4081860e) (w 0x43413280810383 0x9a434d407d80fa 0x20636585f10b22 0x160c3268363102d)) (q (w 0xdb4270836f0cae 0x28b455d80811062 0xa7c4b7817f02e6 0x23da086c23310ce) (w 0x2040e286010c0a 0x20636385f10b22 0xf6a132c2f3075d 0x13c270864d06c6))) (q (q (w 0x46404084670a1e 0xc1c08681430fee 0x20603e80210466 0x4361b7897f0af9) (w 0x9a632a88630d99 0x119c13483551061 0x62c0674269860e 0x2060408268819f)) (q (w 0x1e2413d80c5122d 0x235c126818b8466 0x119c34180b303ce 0x26fc50d81bb0f12) (w 0x8cc13d829b0286 0x62c0f388d684d3 0x8cc13d87890166 0x91c4ad85708167)))))) (q (q (q (q (q (w 0xac4157800f1042 0x8cc3c480c50166 0x50c4df824d04d2 0x9ec50d829b0376) (w 0x1f4119830708ce 0x2d2a0c5c0810042 0x26f4086829f0006 0x2d2a123c23310be)) (q (w 0x5cc44a82fb12a6 0x217c4de810d02fe 0x2040c582470466 0x1c4a040c02100fa) (w 0x13840678263121a 0xa7a067c58b00d2 0x26f4067418b8382 0x1aa401082330c9e))) (q (q (w 0x204183846700fa 0x8450d818a819f 0x5cc06a82148317 0x8cc4de829b04f6) (w 0x5cc10c41c18042 0x70400180b3048f 0x19ec067818b0d2a 0x8403e82330102)) (q (w 0x17044ee865c80fb 0x25bc01040818b06 0x33e26f85f48167 0xe1420486e31589) (w 0xc9c1ed82c506fa 0x26fc000818b8356 0x4343fb84670376 0xa7c0b9817f10ce)))) (q (q (q (w 0x2ce01083070166 0x226c1628409017d 0x8042c580690bd6 0x1aac4b7817f02e6) (w 0xa7c0dd80b30c6e 0x1a6010830708ce 0x17e4059c12b0315 0x2cc2f040bf8b32)) (q (w 0x26fc05f88630b06 0x25bc0bf81730fee 0x119c14f81bb0002 0x2ce0348021060e) (w 0x2cc35883610c9d 0x28ca034c30700d2 0x2ce2f0829709be 0x294c1f483bd0c01))) (q (q (w 0x24e0d080930b2a 0x151c2cb8aa10da1 0xf6c180835f070a 0x24c192832707b2) (w 0x54c3fb830709be 0x2d6c28d80168127 0x3040e289db163a 0x19442c185c10cae)) (q (w 0x32c049862d0c92 0x428780b3060e 0x26fc09f811900fa 0xa640348143060e) (w 0x5fc0c540178042 0x26fc08c81ab02aa 0x6ec0a187f7060e 0x1a400b80210002))))) (q (q (q (q (w 0xe142a38478802f 0xed41dc83db1136 0x2dac36985d913b6 0x2cc04087f709b6) (w 0xa640dd850f0002 0x46403e8017050a 0xc1c0348143027e 0x5e18384670042)) (q (w 0x1104204840d08e9 0x55c162843d0d4e 0x226c179818702aa 0x80421681a90356) (w 0x17ac23386ab0db6 0x26fc00b86370b16 0xc1c03e80690286 0x136c36b40178042))) (q (q (w 0x135c32c406989be 0x5a034c0690cba 0xa7200bc021047a 0x1a8a040c279027e) (w 0x24e00185c911c2 0x5fc0b9818b1695 0x217c233829f0376 0x26f43fb827b047a)) (q (w 0x217c3fb810d0126 0x9ec4de89bf047a 0x1a5406a83348167 0xc1c13d8a7d0166) (w 0x844de8017047a 0xeb425385088167 0x18a4498825b0746 0x26fc23380bf9276)))) (q (q (q (w 0x24c14c81bb060e 0xa6c08c885f0fee 0x5c11e89bd0166 0xa049c02100fa) (w 0x6ec0498695017e 0x26fc059829b0532 0x5c233823d137a 0x5e03e8021060e)) (q (w 0x4a049c11d0b95 0x2ce10b88a90186 0x99c0958b6b0b05 0x218c35840bf88ce) (w 0x4140d340cb8c9e 0xdf44e580e50562 0xf641ed81870762 0x32c3fb80bf0352))) (q (q (w 0x5cc2338215145a 0x9fc14f81bb02fa 0x26fc42d8233027e 0x221424c40bf937a) (w 0xac41f484ff089a 0x2ca43d0843f087a 0x5e40b382d305e2 0x30c06980d102aa)) (q (w 0x32e42d8217042a 0x14ec1f889c10d69 0xc9418082f50a92 0x119c4df80d5807e) (w 0xd7c06a411d8fee 0x261401e83d907b6 0x103421082b705aa 0x3440bb81df030a))))))) (q (q (q (q (q (q (w 0x108c10c8a2d01a6 0x119c08c89bf10b6 0xfbc29d403d8fee 0xb6417a811d0a92) (w 0xfc19283270602 0xd7c3fb8467137e 0xc9402183d907b6 0x119c4df8423035a)) (q (w 0x32c01e81550fee 0x119c08c8285137e 0x5dc356403d868a 0xb2412886a709be) (w 0x3a4065889b03ae 0x162c34a85cb0402 0xf432785eb0d56 0x8cc14f8467068a))) (q (q (w 0x98c4de89bf10b6 0x5c18380bf050a 0x1a7201ec02100fa 0x110423b85931376) (w 0x1fdc0d48187087a 0x23aa01fc467137e 0x162c34a86a70402 0x2ca401f85eb0d56)) (q (w 0x86451680c302ee 0xfe0dd817308ce 0x216c119807d007a 0x8400b8307137a) (w 0xf401f8298807b 0x216c119807d060e 0xf60108017137a 0x64c52c8ad500ad)))) (q (q (q (w 0x9ec43b801301ee 0x216c11987891652 0xf6c554869c807f 0x10e3fb846708ee) (w 0x15fc31282e7102d 0x44439740438086 0x10e4e984410086 0x1b8c02180031699)) (q (w 0x5cc44a821901a6 0xa6408c81bb02fe 0x1e2442f803f0536 0x216c4de807b007a) (w 0x8403e80170466 0x4b409385a48007 0x4b409c859c802f 0x106c55d8a2c8043))) (q (q (w 0x4842cd403d82ce 0x4c42dc403f824e 0x195a01fc03f0b3a 0xc452844b118a) (w 0x278435f4043834a 0xb1416486cf0e22 0x195c287882f09be 0x16c202bc44b0d8e)) (q (w 0x10c02b407b8896 0xc452807b0406 0x112c34e4043834a 0xc452804300af) (w 0xa62021c27b034a 0x10c03ec29b1516 0x1afa021c1a50006 0x112c44080bf8592))))) (q (q (q (q (w 0x694001807b0197 0x77c01e837d00ae 0x10c547804304f6 0x10e11881a50006) (w 0x1f2068c2490be1 0xe441b4407d8006 0x119c021859d0bee 0x77a069c1a50006)) (q (w 0x1f453e80d3084a 0x69423380430462 0x10e0d28003007e 0x135428587d30ddd) (w 0xf6c1ec837d0762 0x5040dd817f0fee 0xc118829b0532 0x119c021827f034a))) (q (q (w 0x464118829a80fb 0x10e021827f00fa 0x27d203ec3870cc5 0x1f400185e3002e) (w 0x69400180430b4a 0x1b4c1dd85d28087 0xdf444988a480fb 0x5fc3ca81a50006)) (q (w 0xa6c14c811903a6 0xe1c35140d38462 0x29dc2d840d58b6e 0xe1c5a540e98b36) (w 0x27ea074c0d501d2 0x1e54088c1d30282 0x1fdc46083ae823b 0x85408580ff144a)))) (q (q (q (w 0x5fc0bc810113f6 0x4741be88ab1126 0x34c13c8231034a 0xa7a069c111137e) (w 0x1e54080c1d30282 0xc06988a50462 0xcdc03e40d3834a 0x3a406983d707b6)) (q (w 0x1f606981a50006 0x34e09581370b39 0x34c2be81270af1 0x1f401f810101a7) (w 0x1f60d280030462 0x27d2074c3870b59 0x178c00b85a5070e 0x694001804300fa))) (q (q (w 0x10e021807d0cc6 0xe7203ec3550631 0x2aec3a8895d083e 0x195a085c3e10203) (w 0x220208ec6c709c2 0x9440341378592 0x111c18a86d682a7 0xd5403e86cc82fb)) (q (w 0x194c27086bc80fb 0x6860a083228317 0x286a0d3ca2f0c99 0x2c4432641ab848e) (w 0x8060bf84048383 0xa24021423382ce 0x16c41c3869c848f 0x93647c869a8493)))))) (q (q (q (q (q (w 0x9462d183870c99 0x13ca133c1a50dbd 0x6840a842698406 0xa260508a648343) (w 0x268a0efc23903bd 0x8e401e429788c6 0xaee23087a2807b 0x2202169c23514c5)) (q (w 0x228a16ac5b7149a 0xb242f742e581e6 0xbee164865285cf 0xc562ca84df0b05) (w 0xc662d984df0b45 0xc8e2d784e10b45 0x1932192c2af0929 0x46c2ec43358f16))) (q (q (w 0x5fc169433f8bf2 0xd7e19d8ae286ab 0x16ba1b0cafd0ce9 0x1d721b1c69b0716) (w 0x794009436f82be 0x19341c2864e86e7 0x116423186be8753 0x5b43ba8316877b)) (q (w 0xf3623186a6862f 0x4342c580930bd5 0x1ac41c286a28127 0xf5626b86d2821b) (w 0x17521f1c11b0b95 0x1b121f8c5b30236 0x8c442c43fd88c6 0x98c0c3824e87ff)))) (q (q (q (w 0x33e06785e0849f 0x1b04202c4df0ca5 0x193c26f86ac8843 0x109e26f8656884b) (w 0xe14355442b8d9e 0x196a21cc6d10d3a 0x113e36a844589be 0x113c1c28b110751)) (q (w 0xea432d444f884a 0xd74270836288c3 0x73414f4335866a 0x11b627086a888d3) (w 0x27c51e44718c9e 0x148a23ac0c70022 0x842f1447780ea 0x1be440344a7802e))) (q (q (w 0x8b441644a983ce 0x12de0c68a7a896b 0x4842e180eb0069 0x24ec13040358bc6) (w 0x12f61b9825c8973 0x138e056813d01b5 0x20da15cc2b90bc5 0x79413044e78322)) (q (w 0x11ac14a44e9831e 0x57c036446b87b6 0x19ba036c8210146 0x143a275c66b09ba) (w 0x4b42dc446b88d6 0x17ba15cc2b9026a 0x1562276c669025a 0xd407584f1825a))))) (q (q (q (q (w 0x13c439640358572 0x10fc156801289e3 0x15da274c4e9031e 0x12f222ec56708ba) (w 0x2d2435144f39272 0x16bc26e85b289f3 0x1b0426e86bc89f7 0x293426d82fa8a07)) (q (w 0x19cc1dd85c28a0f 0x29e05280a68a23 0x14562bb84e10e61 0xd615c80ef0069) (w 0x45a077c17b036d 0x7943d2411781e6 0x9a40df451b81ea 0x18b2134c209037f))) (q (q (w 0x148e32285811316 0x165c32d898b0da1 0xabc00889868a67 0x12fc31745358562) (w 0x117c22c86c6897f 0x16ac09185ea8a77 0x4b433540d381a6 0x14f62f881238d52)) (q (w 0x170c2d2811b0bc5 0x1516092859a8a83 0x19a22a3c45f0cd5 0x75c3eb454988c6) (w 0x156e09388f68aaf 0x15be11f87ff13f5 0x11a22a2c11f0a89 0x47c2f54469847a)))) (q (q (q (w 0xae615c86650b96 0x19b22bdc3370be5 0x1bc1f0457d8e0e 0x167409785b880df) (w 0x236a097c5410a8a 0x5bc4b045418f06 0x15fe0b183588a8b 0x1e0c2a080eb0025)) (q (w 0x6ec13189d08a83 0x23dc32b458d8522 0x16fe09589da8b77 0x130a2e1c1cb0529) (w 0x163414a41f983f2 0x18dc09685de8b1b 0x63c0e689d08b8b 0x5ec38e45c784f6))) (q (q (w 0x24d402987028b9b 0x117e22f86ca8baf 0x17760af89e70431 0x57c038817f1455) (w 0x4c01281b88bff 0x2a5a302c1e50426 0xac41924609804a 0x182e44085e2864b)) (q (w 0x6fe56081bf0bbd 0x278c305460d86ee 0x184e164837a8c17 0x1a642f7889d0c75) (w 0x167444e85a08c4b 0x18e60318ae28c53 0x193631a87d50d31 0x2b8a32acae70b11)))))))) (q (q (q (q (q (q (w 0x1b04535865980ce 0x17d42ca869f0d9e 0x199e0e582928cbf 0x2162344c7050c4d) (w 0x34063468d82f6 0xc2d946a5800e 0x1ae655a86c08d6f 0x1ab2188c31101c9)) (q (w 0x1f343cb46c98896 0x86236bc6d5045a 0x63c0af82150c0a 0x14943f1866e8db7) (w 0x279c36d81bb039a 0x63c345836f02be 0x19bc09485f48db7 0xdbc0e781cd0b2a))) (q (q (w 0x73c32f46db8db6 0x57c4f38aa70aa6 0xfac34585dd0c12 0x8cc32f46df8db6) (w 0x197e36d83eb039e 0x16cc371ca29026d 0x280442d86c10dcb 0x63434581e50026)) (q (w 0x28a444046e98bea 0x1b0406186e48dd7 0x86c01288650ad2 0x57c2fa869f036e) (w 0x63434f865f0dd2 0x197e36d86df07d6 0x4b42ea88f50cdd 0x16ca2eac1190242)))) (q (q (q (w 0x216411b82390dae 0x1a7c1e483ff0cde 0x1a42fa86ad0baa 0x144c42c46d78cbe) (w 0x17541ff866f0ee2 0x17d436b80690d5a 0xffe32f868d0cbe 0x2a722eac34915c1)) (q (w 0x79c53d465f83ca 0x1b6e1c3844a8daf 0x85a2eac49d0ba9 0x10c33246df8472) (w 0x5c60b8888a8087 0x1b9610582a706f5 0x1a9a374c0030739 0x1bbe16282c90812))) (q (q (w 0x20ba37ac1dd1139 0x220237cc5e313c6 0x112425f46ff858a 0x193c3e585ca8893) (w 0x8e437d44bf8cca 0x1c1e0c7858c8df7 0xef2388c8651445 0x29c2389c53b07ca)) (q (w 0x9e454047158462 0x1c86220875e8e3b 0x1c9610c890909a9 0x8f42d481310d29) (w 0x2c6434a47278b92 0x48434a47318cc6 0x6860d085e90b92 0xa7414f82790e4d))))) (q (q (q (q (w 0x1cc408c81a103a6 0x1c9e13c825e8343 0x162434a812b0bd1 0x144c06d41a18342) (w 0x6c43f545138342 0x9414981bb0112 0x198c01b85130056 0x9e40828257020e)) (q (w 0x3fc1cd81a104c6 0x3fe3ad869c806f 0x150a082c0f30001 0xe3426b849f045e) (w 0xf5c1ec81e3071e 0x145c28c83b10a5a 0x7dc0ce811304ee 0x32404a829104c6))) (q (q (w 0x943508207052a 0x37410e8243016a 0x19d4301869701ca 0x3ec12286350342) (w 0x6c600083950cc6 0x186c07fc0ff0d41 0x4c07180750486 0x18d40d086770192)) (q (w 0x2b400083950cc6 0x1a5401c81050362 0x90c07f41b1827a 0x1dc012861b01c6) (w 0x4f431a81a10362 0x41ca86630072 0x1a540d0805681ff 0xf6a117c37d0363)))) (q (q (q (w 0xe36264829508de 0x1d0207fc22f01fd 0x198c0d0870509aa 0x98c2a88112845f) (w 0x5ec048832b0522 0x4f40d080e5043a 0xe5433180390d2a 0xdf407f81050002)) (q (w 0xb8401841058362 0x16402e80130586 0x3340bd81750112 0x2b40578039027a) (w 0x61402e88048063 0x8bc30d40898112 0xac04481cf02fe 0x1a7401880e30192))) (q (q (w 0x41ca813d0cee 0x6c41be80ff0072 0xc608280ad015e 0x4c161802d05e1) (w 0x5fc02c805d01c6 0xc4048808b02f6 0xdf408280af015a 0x4f433b80ff0362)) (q (w 0xa416840318072 0x106c33b80fc80b3 0x226225869480bb 0x3ba057c455116d) (w 0x2aec02cc2e300b2 0x15fc05786a30eca 0x32634d841b02c6 0x122c066c18f1395)))))) (q (q (q (q (w 0x32600080c907ca 0x237a02ec3e500b9 0x1a8c24e80fd89b2 0x98c11f827b09a2) (w 0x3fc4a8866281ff 0x186c02e869b0836 0x40d082630192 0x136403586a28193)) (q (w 0x17602e850f0d36 0x116c5828b07060d 0x1a6a02ec0c900ba 0x4a035c6a3015e) (w 0x32601480af81ea 0x604247840904ba 0x1e142928a1b00b6 0x19dc4fe8163039a))) (q (q (w 0x1ea207fc00104f6 0x89c3eb810583ae 0x9ec35086350b52 0x3fc2f480030002) (w 0x162207fc06b00ba 0x3d40e587230a8a 0x1c44247825d052a 0x1ef40d0818d02c6)) (q (w 0x684382830713fa 0x68433b858c8363 0x8bc382861a845f 0xc4a0d8c1a10362) (w 0x25e40dc817f00c6 0x1edc0d8422f82c6 0x198c03580010342 0x1ae02e80ff0e82)))) (w 0xf9402d83431435 0x1ff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12483739734),(1,1425561),(2,2332739578841320548247495283851295),(11,864774697848676383),(12,1012668200547274807223397834770),(16,83569393803297),(17,133606435250206),(23,138550948356126),(24,819741454113054806),(25,1139532212565377168),(26,7084391982655930638369),(27,6973711519314594701398),(29,954875284208885897),(30,1139547610426065079),(31,85772108308513),(33,105565397712943),(35,292766964819165209),(37,1121530462466408600),(39,133056611958907),(43,53332220231712),(44,977390532962934950),(45,15503999161),(46,9187573050422615482454),(47,138550948356208),(52,138554706968699),(53,8966171589141454528598),(54,8966135536155247370387),(55,1121530463339176129),(56,136904768684215),(61,684600475580104728),(62,138554170097787),(64,869297544232149145),(65,1139547607875936432),(68,62128313253920),(71,4132449016665912803372),(73,10470162465),(75,12470512452569527910470),(83,133605830647955),(85,35061062630343810759237657),(87,873801142450077830),(89,7158165463548002771082),(95,126451354099783),(100,7342677942478851661962),(101,69516813692556075310768153),(102,1135036313881764015),(103,133053390217246),(104,133056611442718),(105,10201727009),(106,1134990677303369817),(107,463924093771718670),(108,1099011914909302966),(116,8486186877131357364311),(119,101716570980494),(124,851278746333962378),(126,563013732679901244),(127,9335147005214604140731),(128,9335174031210079256728),(129,138554169581680),(130,1053945679448490035),(133,76473745663677370404896920),(134,138546787590233),(135,138548935098401),(136,136902150955153),(139,8117414171977022865548),(142,128655343706224),(145,1053947873034772511),(151,105563586494497),(155,463919145969508377),(157,1139547611231740130),(166,138554706346070),(167,1089995916877168823),(168,12886425686),(169,8965959893569615552647),(172,864747758673199118),(173,6457126128998823690272),(174,1324114368627269638),(184,1040455771018903687),(187,1094503917570941062),(190,138554707361915),(196,1121523314298642585),(197,1053968769125146726),(203,1053944579600900150),(208,704545),(211,128655343706198),(213,9334921798841802350742),(223,12215058455),(224,133053390217302),(227,136904834941030),(236,9003105606937009897651),(237,136355885326525),(239,1139547609419432119),(240,6789122479188201341073),(241,11289920815357093109778),(249,864793391291850816),(250,9150233632238431633438),(252,304569823507430897057442136082),(253,1139547611231355047),(254,15906463915),(256,127008761061542),(258,1094503917570801798),(272,1139516821147615385),(277,8188207151),(279,1040427732599423056),(281,127008761110705),(291,106115153797167),(292,83570400698457),(293,2434136767347830231678982132613144),(294,128653061865561),(295,851274346004963378),(296,837753100084912186),(306,120960373178443),(307,105562780344367),(308,819738698823688230),(309,824242854582894622),(311,999454),(313,15704498272),(315,307039355139028688265558638620),(324,103366643605651),(331,468430991934283823),(336,115459056443467),(339,127008760193063),(340,112434676561689027270869044),(346,14794739153262386675778),(348,12886179873),(349,481917598876090382),(355,133056611442774),(358,133605830877331),(360,13423403142),(361,9298280542513307066551),(362,76170812822610863387762719),(363,1135007169910759478),(367,1121502422369714342),(370,106115422896285),(371,126449676247070),(373,136903225057464),(378,1486246156249423882),(381,1035930174715650106),(382,8634067133876504051850),(387,1425454),(388,101167352111254),(389,119311240405195),(391,12886081569),(392,547232670896378396781732593800),(393,8560329672982002270222),(394,1089973374069727248),(395,1040432681274704047),(396,1089973374606598168),(401,1053944577587634200),(402,16376553667),(404,4464575989931483521055),(407,139104933011672),(408,73144218237098086350716953),(410,9150639005137525235801),(415,1134992876326101017),(418,1712272),(419,1053944579198673062),(422,75264192388990276721197106),(423,1522279351851835410),(426,9298280542510689738929),(427,56630755123222),(428,136904701427878),(430,1117021362931589240),(431,508963388580306958),(432,548886),(433,1053925883809448025),(435,819708464401399840),(436,53332219789342),(438,128655343706142),(439,1058448729051627695),(440,1044962120432017583),(441,7158178974346951868550),(454,36574175444400737622622240),(457,138554169581598),(466,436896998114123801),(468,102262702284858),(478,1884271),(479,9297861653862831292448),(480,139104530301141),(481,121509458231453),(485,15705358447),(486,15435948128),(490,138546720432240),(496,15705358563),(497,702614320642777113),(499,8929066404872709161106),(500,16242229475),(501,16242262243),(502,1139547057717362845),(504,8928926776787827171359),(510,138553901154415),(511,1089971726882660466),(512,8597223194669492920498),(514,1035930177131929702),(520,76473745623137275432468674),(521,1010195646232350740450671951938),(522,1621357445551800392),(523,1621361843598311496),(524,544971293066715168),(528,1089997566144110694),(530,133053390217312),(531,102262836715632),(533,133053390217328),(534,62127373279249),(540,16643915865),(546,1116994970424639603),(547,133056611459195),(548,1116998272919207993),(549,62128917250080),(551,1117025760978100313),(558,8634112134683976319087),(559,136355146301551),(560,136351924822074),(564,106114617442457),(565,36876406899304394916298784),(566,128651115626555),(568,128655343706208),(570,6936818041062578905222),(571,1058442681200550027),(579,71031291777372783406145558),(592,136355146317944),(595,105563317608481),(596,133603213631638),(597,1425519),(602,4464621029226963279897),(603,102816284008587),(604,56523849801488973494083598),(606,58639839069354975732777094),(607,7084387479603508609056),(615,16712106200),(625,55616380669045303061651592),(627,129207784300683),(628,581900129672843494267743715462),(629,1089999765570019392),(630,1035933474257379361),(631,9335174027360312295618),(632,7084207325725359611937),(633,58639839069354977142194310),(636,138554706452566),(637,1089999762885664792),(641,1089999768120156262),(643,9298194943326745714759),(648,9298023790046486437952),(650,8633913976300372017275),(652,1842027226665943074),(653,8633918500243380527242),(654,1769969632628015138),(655,1805998429646979106),(656,14499591248083033849922),(657,623978001565707162109170073632),(659,3219829),(661,10884029409635961733186),(664,15571148995),(665,74960263653489502656667680),(666,133603750527158),(667,124804368777350),(668,14315123807345938333762),(669,1917039),(670,128655746220065),(671,14942313105852063088706),(672,73449401725068867697614982),(673,15052993570294320398402),(674,1040428282691068039),(675,128655746261056),(676,126456723005504),(678,3187027),(681,7158165463547868733606),(682,307039356319737415769300418588),(683,806175123316138009),(684,80273610948638),(685,508960090381082649),(688,1058448728514674830),(689,277330306866276256178634063906),(691,1035908187906162790),(692,1089951383434608754),(694,136905574113463),(695,136903694753952),(696,80273610948720),(697,702641815480746012),(698,1116972981198831736),(699,1053922586415644778),(701,6510223390),(702,864776897878794299),(703,136904701427887),(710,58639802121816479986286624),(733,837722863179350048),(734,103366643826845),(735,53332488216593),(737,508942495779127313),(738,100059920646177),(739,9335110953875046621359),(742,139104933011633),(746,1094477526070108243),(747,1094478076094898315),(750,100617059385494),(765,563003285641101341),(767,1121515066753409163),(768,53332219781137),(770,480377259277109102104450097290),(772,824254950485975175),(773,8486367013419199496217),(774,819738700971434066),(776,106115221422217),(777,56630687973398),(779,123616834470152191827386402),(783,1139516821147631786),(785,463901001410535438),(786,1035927976698904626),(788,6715299437806151417880),(789,909408),(796,78621994311760),(806,69519949738127249054752782),(810,79170608947215),(812,463918595743932433),(815,842273747041968275),(819,508942496047562769),(830,2454419176951518759556780883542050),(836,73146432067095200283426848),(838,1089973376687415471),(850,10201784459),(859,133052584837144),(860,9298280542510689173606),(868,1089933789570465824),(875,1094477526070542475),(877,508960090045546521),(878,13429788191944845393964),(879,136901480038550),(880,62128917135430),(881,73145620410350460981207065),(882,69823804402924402805981206),(883,4058499894839557218321),(884,119311240331438),(885,73145620410341663747334169),(886,1117019159009239136),(887,1044926379458224199),(888,1094503917638443206),(889,106114683740217),(890,4243142982560129671199),(891,436897547735801887),(892,8486367018367001821209),(893,1121502972125511855),(894,15839617219),(895,896264710197075993),(896,828762948495417479),(897,1094478076094898346),(898,508942495779250208),(899,71031550081329405268262944),(900,544999333096513592),(901,1058439924568932382),(902,544971293066526745),(903,828762948562706567),(904,127008761045158),(905,16309313647),(906,106115490046127),(907,544988887064903712),(908,8965991420966902775942),(909,6862981522973755818122),(910,869297544165040273),(911,1139547611231568050),(912,1058456975657263213),(913,80273610948694),(914,9187523493234663153830),(915,869297543829495962),(916,86322065752122),(917,1134987379708313724),(918,864771402066083904),(919,80273610948704),(921,463919145969704991),(923,1040432131049119914),(927,819735405792378934),(928,1116998272918667321),(929,1040432131183337622),(930,139103053611202),(931,136351656386614),(932,136905573728433),(933,1116998272918749241),(934,1094503914618151051),(935,909342),(936,1139547611231617208),(938,136903694680231),(939,1139516821147631770),(940,103366643826827),(941,4464621008333423632416),(942,1058448728581857446),(943,1062978718233223343),(944,1139547611231699122),(947,16308363294),(948,15704383518),(951,8389550190),(954,15503745190),(955,436896997308817433),(956,783706608773414958),(957,15435948118),(958,1053905541636317280),(960,842269899086766219),(962,106114617491598),(964,842274297670213779),(966,56826413405872348616581134),(968,4612231017210057261081),(969,544983387358937113),(970,79171347480608),(971,544999332425170969),(972,517946946456313882),(973,842261651407437968),(975,544999333096251417),(978,8633918497494601515146),(979,128101225758776),(980,1053945679448522926),(981,55616491363022193669849224),(983,563012083009683516),(984,292764214899187734),(985,97311141625888),(986,98410049232918),(987,103908211359776),(988,6899884008967802126368),(989,8523413684425008275478),(992,128656552321195),(993,544999332425162777),(994,62129386684433),(995,129207784038539),(997,292766415130460189),(999,864757652734271518),(1000,1116999922856960055),(1003,252231819058208793),(1004,544965794837291033),(1005,517946396499173398),(1008,76471494575364247633920032),(1009,103908211294240),(1010,134698295296056),(1011,1139544860908855483),(1012,990902980709662867),(1014,869298093920878737),(1015,134698295427128),(1018,1103448436743397432),(1019,9664471121),(1021,136903694680169),(1024,684627416971264024),(1025,12953551008),(1027,1094477526070509718),(1028,43525498965730549813264398),(1029,1094477526070542490),(1030,851246854389030944),(1031,1139547611231781084),(1034,14564253830),(1035,508960090112655377),(1037,436899747228549145),(1039,121502545149984),(1040,1094498968359362743),(1041,1099011915513651410),(1043,62128917135374),(1044,76473524203656097062863002),(1045,53332219789329),(1047,436896997308620825),(1048,999471),(1049,139103993348301),(1050,9150688559029829476539),(1052,55012581810496695578968118),(1053,396364600662482969),(1054,495449290290896910),(1055,102815746965565),(1056,396364600662482975),(1057,544997684567400545),(1060,9150404799260976144438),(1063,106115221422225),(1064,138555110088899),(1065,999527),(1066,7748542322751646138400),(1067,128108608635078),(1068,1089973376754573487),(1069,12282175623),(1070,15503999174),(1071,869297544769020057),(1073,8389509179),(1074,127008760971407),(1075,1139516820946133145),(1076,16912449647),(1077,1094477525197996179),(1078,109407313256470),(1079,74959009283906837427200087),(1080,106114684551321),(1081,292766964886265885),(1082,292766964886249497),(1084,1134975282328567840),(1086,436897547735801881),(1087,119303521927200),(1088,396364600662286361),(1091,106115154460838),(1094,136904701657304),(1095,1121529913650503896),(1096,1135026411431272480),(1098,1094477526137757862),(1100,544971293066502169),(1102,391843957598208031),(1103,508963389251969098),(1104,8633995072433034772634),(1105,869297544366366874),(1106,16644243545),(1107,292764215570333721),(1108,101167352135815),(1111,562985691509030944),(1112,396364601467789343),(1113,136904768684185),(1114,999531),(1115,8389509227),(1121,1139540462862344379),(1124,396364601467592729),(1125,136904701575321),(1126,544983389170819097),(1127,7158129430352400441490),(1128,999537),(1130,76472675203001665288863776),(1131,1139547061408841916),(1132,7718420587),(1134,7718420539),(1137,139104932790485),(1139,1139544861848600780),(1141,4058747614811845287953),(1143,16913375453),(1144,436899747295928349),(1145,1135036313882042570),(1147,62128917282848),(1148,1053925882802675799),(1149,60479381282886),(1151,136904701575361),(1153,8744815161660094955674),(1155,1058466872805515403),(1156,14564253847),(1157,508960090112647193),(1159,138554908754137),(1160,4538426026516776935446),(1161,16913375433),(1164,1040455772226904199),(1165,74960485185552973719994464),(1166,73146875099735434166681735),(1170,4501298320399858393117),(1171,1044962122311344322),(1172,1121515617918664857),(1174,1121502421899804825),(1175,116009685147786),(1176,1089974476467519658),(1181,770176012641493006),(1183,436896997979717657),(1184,1139540460714811570),(1186,1058448728716075162),(1187,4612231007314452414493),(1188,100617059246230),(1189,563012083009585200),(1190,837769594638655542),(1192,508942496047685664),(1193,76171476923422911161360416),(1197,7718445163),(1199,126456051916854),(1201,1058449279075868826),(1202,105559626489920),(1203,1094503917571219669),(1204,8633913992245169733770),(1208,1094478076094660755),(1209,76472675500278829288685715),(1210,106115154436256),(1211,73450582312183234219262006),(1212,127005405601962),(1214,824257146489102432),(1218,873796744135131270),(1220,517972787932479526),(1222,1040432681274695830),(1223,6567734513308464062525),(1224,91812912316438),(1226,6752197464743073595478),(1227,74960485185533728843497504),(1228,139104596238397),(1230,75263602093174969877758000),(1231,4169256924873861890073),(1234,134706416558269),(1237,851242456342454304),(1238,1035927976296177703),(1241,4501528034771005661234),(1242,9335174031210683580598),(1243,129207784546474),(1244,508967235730268177),(1246,12953264273),(1248,62129655578721),(1249,432393948578234423),(1250,15435644958),(1251,495452589698662414),(1252,8486006737543637843982),(1253,138554237534378),(1255,8929021365024385925136),(1256,7158183480145401471146),(1257,1139547061408858300),(1258,824256600088977543),(1259,1135043461848514738),(1260,7158178970498392998043),(1263,127008760971398),(1264,1094503917571063974),(1265,126456722677824),(1266,1094503917638443174),(1267,12416573610),(1269,544988887064510481),(1271,101716571013262),(1272,508967235730153486),(1274,864744460675186720),(1275,1058470170803527855),(1276,129205167136943),(1277,136902151110816),(1278,139104597393596),(1281,96768768483463),(1282,6899875013318856024094),(1284,96218677125255),(1285,15906709713),(1286,96768768532615),(1288,9150404794861318774800),(1289,136905573728423),(1290,1135044011536875687),(1293,1139516821147680944),(1294,136905574121665),(1295,1094503917571219657),(1299,4464621033075656810534),(1300,1089954680358510679),(1301,96768768655499),(1302,1089973376754573478),(1304,129208119345182),(1306,15637799054),(1307,4169459615996366561297),(1308,127555698098265),(1309,128658095595687),(1314,563003285641371677),(1318,1135033558256771143),(1319,101167351849095),(1321,1062978719843827886),(1322,1117019159009239070),(1324,129758144053387),(1327,101167352135855),(1331,66526426882078),(1334,100617126535338),(1335,504450990779850802),(1337,136902151209135),(1338,8670843516337842946223),(1342,106115557187614),(1343,8670811983992216232071),(1345,1094477526137757831),(1347,128100688330769),(1348,999520),(1352,11745239175),(1353,128104850079910),(1356,1049434931854622862),(1357,9187451427393683931302),(1359,842274297670353043),(1361,1040432681274720431),(1363,127008761110662),(1366,1058472918978617519),(1367,544988887400505376),(1369,1135044011537268920),(1370,1135044011537260737),(1371,96768768688263),(1373,1139547611231748280),(1374,463924093771833369),(1380,391843957598109727),(1383,292766964886265881),(1384,292766964819157017),(1387,26391433494559),(1389,6442901527),(1391,1035876298645553174),(1392,1099011913835569335),(1393,56630687957006),(1398,1139539910891790493),(1399,134702188167317),(1400,128100688822369),(1401,123315045737123898500644930),(1402,837770698042949747),(1403,1139547611231649980),(1407,8188207211),(1409,499947942988881942),(1411,136904701657263),(1412,1121529913650503855),(1413,62129655382064),(1414,129758144340138),(1415,508960090112925727),(1417,96768768655375),(1418,106114617417881),(1421,33551270559020858906771487),(1422,53332153016342),(1425,15704383574),(1426,136903694819512),(1427,9187451442788793073848),(1429,15704383584),(1430,1121523314500059289),(1431,15704473696),(1434,544992186270933014),(1436,1058452027854938278),(1438,9664462929),(1439,1134992875521056829),(1440,128651250065504),(1454,1116954284601581623),(1456,7084094713191532593184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5c0d8c0030b51 0x3fc1f289d703ae 0xb861d5849a81ff 0x17a407f875b0cc5) (w 0x17435086350342 0x3fe30d800100d6 0x18d407f82270361 0x25e202ec05d0d42)) (q (w 0x3fe0c781630402 0x403583e500ba 0x198c3a0858c80bb 0x63c4e589b50b8e) (w 0x1ae00081a10cee 0x6c633181a1132d 0x13541be88170d29 0x5ec0bf85890362))) (q (q (w 0x6840dd81cf039a 0x1a6422b88b68403 0x1ac34d86a300ba 0x27f43fa86a085c7) (w 0x286c13d8083043a 0x1fbc4fe42f18002 0x1a843a0840f0f6e 0xb8c17886630342)) (q (w 0x17434c806b0402 0x279c0fd81b285e3 0x12b43b089fd04a6 0x198c0e581b08657) (w 0xb8c19582f08363 0x1ae000806b0402 0x17a456880370b51 0x251412d8263050e)))) (q (q (q (w 0x6c455d84d1091e 0x279c0e6817f0cc6 0x63c31a81cf0b12 0x402e806b07c2) (w 0x63c4ec8944806f 0x115c1fd41b18cee 0x284c24781b08403 0x1a64100840f0d42)) (q (w 0x63c0d9815507ba 0xdc0d9817507c2 0x403583e1031e 0x1cc2f4403780ba) (w 0x24a43a8406b8c36 0x198c0e186228363 0x156a100c61b0c6a 0x6ec50d86a30776))) (q (q (w 0x17a42e485a90c9a 0x213c34a81410286 0xfd422d80010402 0x1ac404806b0c36) (w 0x186c22d863502ae 0x1a7c22d876e80d7 0x186c035869900ba 0x9ec49d89308403)) (q (w 0x19540e282010d46 0x17430d845b0b12 0x80603586990002 0x8040a681d31435) (w 0x186c22d800100ba 0x1c12035c06b0d32 0x229c2d4414d8342 0x7c2100c6350342))))) (q (q (q (q (w 0xc10040a98152 0x186c03586630386 0x8740a6861a80d7 0x8f4134414d80d6) (w 0x18d402e869902ae 0x198c035821d0c36 0x1e7c34a405d829a 0x1a843eb850f0902)) (q (w 0x87430d845b0c6a 0x16a4035805d0d3e 0x534331806b047e 0x534331806b047a) (w 0x7240fc405d8bd2 0x6841be808880d7 0x17401b869e8113 0x113417b875e829b))) (q (q (w 0x272c46583e88393 0x1d04000805d031e 0x198c31a82230b52 0x13d4145899c83f3) (w 0x115422184d3093a 0x1d0410e81f90d36 0x11f427c86a30cc6 0x1a620fcc089029a)) (q (w 0x159436e89891196 0x270423c819f0c2e 0xf6c12582dd05b2 0xed41dc8459066e) (w 0x68433a86030d2e 0x224272821f044a 0x88c2d4814d03f2 0x23dc3a086630c6a)))) (q (q (q (w 0x67e2e481a10d2a 0x1a541a087fb08f5 0x72c14982770346 0x67c07d80310b12) (w 0x16a40fc84e50112 0x8743a08223043e 0x18d40d086030d2e 0xc63318001048a)) (q (w 0x22634d82c715fd 0xc40d086770e0e 0x174331814d08fa 0x256c34d40318002) (w 0xdc02e40fb829a 0x272c55683e8829b 0x23420cfc18f04f6 0x24c20d1c14d09f2))) (q (q (w 0x3ec0c7814d033e 0xc6000805d0062 0x5540008b3900b9 0x17401b80890062) (w 0x3ee53988d68113 0x17457f8037058d 0x1f8c49840378846 0x6840bd817f1576)) (q (w 0x6cc0dd80890cc6 0xc40aa8001031e 0x68c02e80370d36 0xc43a087068063) (w 0x22433180370d36 0x68433b800100ba 0x1f9c1d384988003 0x6000869c8063)))))) (q (q (q (q (q (w 0xde1bf83830a85 0x16c4336871d0005 0x49c09685930ba6 0x176355812b0242) (w 0x15c2044c11f0f95 0x6342ee411f81ee 0x7341188552829b 0x686343819f82be)) (q (w 0x56a0d1c1290525 0x164c2f98129043a 0xc240af80ef00ee 0x19b40a681e50ae2) (w 0x14ec46c414d8342 0x1b3c0a6818f0d8e 0x57c10d815f100e 0x28343db8474829b))) (q (q (w 0x5ec2f98125043a 0x534118866d0b62 0x68610a815b846e 0x9840d0816b023d) (w 0x17ca08fc14d0cbe 0x7342c9866d0346 0x6cc30280750376 0x98c08f82130372)) (q (w 0x181208fc14d0d0e 0x68610981b9009a 0x1a1c08f825b04be 0x56c52f411f829a) (w 0x20820fcc11f04a6 0x22540b6892f07c2 0x11d2100c18d031e 0x63401285710186)))) (q (q (q (w 0xf2c287421b829a 0xfac0db82330497 0x56c10086cf09ba 0x86c0c786c7029a) (w 0x92a0fcc11f03f2 0x1b3c26e81f902da 0x1b1c0a6815b0402 0x199208fc11f031e)) (q (w 0xe2c41d4017802e 0xec174808c829b 0x3041bd403b8586 0x7e605b87b082b7) (w 0x195a10dca290d91 0xbcc39042698896 0x6d40b9856084ef 0x3144ca4287831e))) (q (q (w 0xb6611187d68517 0x216070808501bd 0x70c4d5850d0f19 0xb8e24087c281bf) (w 0x1bea174c37d0895 0xa0e3498283039a 0x2aca178c1290ccd 0x57c14181e71526)) (q (w 0xdbc223850e8507 0x13cc1418ab302fe 0x94007818d009a 0xfac583820f0796) (w 0x243c3a4836f03ce 0xa0e10781e70bfe 0x117423289f70c31 0x27dc46c85768613))))) (q (q (q (q (w 0xc242b4853700fe 0x84c0f387750ace 0x79400982ad0a6e 0xcae00180c68613) (w 0x5fc1a6434183ca 0x6dc2bb84dd07be 0x1dd42b3834113ee 0x14dc109820f03ae)) (q (w 0x4c15681e70ad2 0x13ea184c30903ca 0x140c1638343826e 0xf2c1be850f01a2) (w 0xfac119817f09aa 0x84c0f385610e1e 0x83c18480c5149e 0xf240798112869b))) (q (q (w 0x22e045806104fa 0x21c13e83c9022d 0x21e0e9808b028e 0x17ac34a81370b55) (w 0x91c0ea408b8d4e 0x61404383070116 0xdf417582bd149e 0xbb42048ab305da)) (q (w 0xb400f821303ce 0xafc058820f069a 0x2c940f28309018a 0x1b8c34f401f841e) (w 0x21e36085f50b66 0x16ac2f58125002d 0x213c058c4a7002f 0xd5a08bc11901a6)))) (q (q (q (w 0x18742cf861b070e 0x3141a688310c42 0x238a092c0b50612 0x20cc04582c306fa) (w 0x4dc34e41478d62 0x112c2f985b10d7e 0x20cc16188e306fa 0xbae06a844a83ab)) (q (w 0x51e0a381d50da6 0x17e406a82d50d45 0x23e409b41d58d62 0x34428182c709f6) (w 0x49426b84dd028e 0x45c00f800b010e 0xc241f4820f018a 0x1df4353401f83ce))) (q (q (w 0x84c1ac801e810f 0x15e200fc309005a 0x135c2d9402d870e 0x24a406341178b6e) (w 0x51e12486aa824b 0x6141b582ef0739 0x10420c2c4d509a2 0x132c374804b0582)) (q (w 0x1c07b84f285ab 0xbbe183801f001e 0x79c55982831531 0x7c0c68213041e) (w 0x7c0c681b88507 0x11418d42138426 0x269427f821300a2 0x13542688345024a))))))) (q (q (q (q (q (q (w 0x7940f3817f039e 0x7c107800f000e 0x1bec183828305de 0x116183801f001e) (w 0x69400f80070681 0x2cfc149401f808a 0x19ca022c4730cda 0x2cf2028c6d30386)) (q (w 0x8e410c41258fee 0x83450a420f803e 0x512106c1e7041e 0x74c00f820f87da) (w 0xc14d82990356 0x6ae13d87150462 0x1ac4355897d0455 0x8ae0d58213848e))) (q (q (w 0x8ae1158715060d 0xc1a141c1cd14d9 0x8ac12982830426 0x63c21d41ab8356) (w 0x1cbc12387788427 0x22a410b87590512 0x1cc0d6422b8356 0xcac54f8187035b)) (q (w 0x29f412386a708ca 0x57c1158167060e 0x85c10a81551152 0x12520d5c2310356) (w 0x1bf40cd422b873e 0x8c451581b30aa6 0x6ac141c1cd02be 0x2164192855285df)))) (q (q (q (w 0x13fc0e6815f0462 0x6ac17787150613 0x2164428855285df 0xc6e0e6815f0462) (w 0x51a1a0c12707ad 0x115c2874345866e 0x194c26d86c4869b 0x6ac177831a86b3)) (q (w 0x4409f80c685df 0xc24142870f0432 0x7340af8283033e 0x25d417782350e2a) (w 0x1ba4038419f8356 0x114c0bc82bd0582 0xc06380a1042a 0xe72141c235033e))) (q (q (w 0x134416984af1226 0xa0c10c817900e2 0xa0e11a819f0006 0x162c2f580650575) (w 0x294c12386a90c9e 0x5e426882d3091e 0xc1c36f821902aa 0x19611a81ab033e)) (q (w 0x1aac35384db0699 0x91c15dc64f0d62 0x28410a816705a7 0xc1c1418065018e) (w 0x6ac14281110006 0x19611a8299033e 0x5940c2841b05a5 0xc0d5830700ca))))) (q (q (q (q (w 0xd32032c235033e 0x272c35586a700fa 0x123c12381950466 0x221c10c84d10d4a) (w 0x1940b9817f06aa 0x67c00181ab060e 0x17345164065846a 0x240c407418582e6)) (q (w 0x107c16a80f90926 0x1a94080804b064a 0x86451684ad1576 0x77c0cf800305be) (w 0x6ac0c2829904fe 0xea07cc065046a 0x1a940a2806100fe 0x8d414c827f053e))) (q (q (w 0x77c1ce82bd056e 0xee0cf80030356 0x13c35680870911 0x1b7c0eb82470356) (w 0xf40cf83070076 0x13fc0a78a530356 0x284c0fd849d0966 0x61414c80f902ca)) (q (w 0x8d40d5819f00ca 0x18612385ea8077 0x22c162816713c1 0x1aa4452869506f2) (w 0x193c287842509c2 0xec12386ab08b6 0x67c00181ab060e 0xec05c86948077)))) (q (q (q (w 0x91c03080030b56 0x86201dc19f060e 0x9c0a9401f803e 0x14dc157882080c3) (w 0x1fe14480658026 0xa4433887970b49 0x3e62ea88cc810f 0xb2406886eb09f5)) (q (w 0x95c4ec414f8006 0x22041538ad682a7 0x28a427d814f0a06 0xfac00182c701a2) (w 0x1cc06f414f860e 0x5f413d80fa81bf 0x28a448540fb809e 0x1b3c07d800309f6))) (q (q (w 0x3ee35680d1058e 0x1b3c18381c3029d 0x28d20a7c0fb09d6 0x2c1c26a85030c72) (w 0x28a41be83eb0486 0x53c37b83850daa 0x1b3c19b80fb09d6 0x3ee35682c701a2)) (q (w 0x1b1c3f187e10d51 0x3ec26e817d0a1a 0xdf4465824c829f 0x1aa457183db0a06) (w 0x120c2c0fb09ba 0x142c281845105fe 0xdf412683b11196 0x1a0430383db11ee)))))) (q (q (q (q (q (w 0x3ec26e86a90d8e 0x7c10a400582fa 0x656006851a803f 0xc163834301a1) (w 0x5e428184d506fa 0x8e400f815f02ce 0x4dc281419f809e 0x34427d836303f7)) (q (w 0xfac00182c7154e 0x3ec26e819f0d96 0x226427d4233800e 0x1a0c119801310b6) (w 0x174413d84eb04c6 0x13740cf86cb04fa 0x5f4027819501f6 0x16c0fd84fa832b))) (q (q (w 0xe140dd8553046e 0x34435482b9029e 0x1b2c0ca815f058e 0x9f434183eb033e) (w 0x3ec26e827b09d6 0x21d202dc04f02fa 0x9ec27582630446 0x5f4027827d0ba2)) (q (w 0x3ec26e805b0c7a 0x4d609a86a8829f 0x98c36582250522 0x9f42e8827b09d6) (w 0x16c31e804f02fa 0x140a0cac0fb09ba 0xb1c58380d10e66 0x65402d863d07d6)))) (q (q (q (w 0x16bc00180fb09ba 0x65607d84dd029e 0x1b1c30b833d006d 0x61434086070d66) (w 0xb1c1498291043e 0x13c13d84eb04c6 0x65402d863d02fa 0x61607d84dd0d52)) (q (w 0x6140cfc4190d95 0x18f413d84eb04c6 0x5f407d84dd00b6 0x28d44594185809e) (w 0xdf40a785af03f7 0x13740c28063032a 0x13ac131819f01f6 0x137402d863d04f6))) (q (q (w 0x16e027817d01f6 0xa09ac1350ba1 0x53c2d7813500b6 0x13c13e827b09d6) (w 0x16e0be80fb09ba 0x4d60b28239003d 0x120a7c50d146d 0x4840b2c6c7066e)) (q (w 0x230c1e489d30ba2 0xb1c02d804f02fa 0x3ec26e86a901a2 0x7c412c87e8830b) (w 0xf6c1c286ca832b 0x3cc2e88121000a 0xc34498819504ba 0x1b1c2288337078a))))) (q (q (q (q (w 0x1aa402d804f02fa 0xb1c06880fb09ba 0x274a0c2c185032b 0x614091819502ca) (w 0x344163805b02fa 0x59607d84dd0d52 0x1b1c19b800511ad 0x1aa4163805b02fa)) (q (w 0x13c0b281ab0246 0x1606880fb09ba 0x12a2027c201042d 0x3400380050656) (w 0x19aa02dc2570f4a 0x2a0c10e88730462 0x3d42e885770be2 0x202c13180f301ee))) (q (q (w 0x15da02dc00500b6 0x2a0c10b865f01ee 0x27ba068c257000a 0x3dc07a857700c2) (w 0x16c002825701a2 0x19ac56785ae81a3 0x87411882370be2 0x344254880b0402)) (q (w 0x16e002826300b6 0x201c03f806101dd 0x1c0c2eb804f02be 0x16c3d4800500b6) (w 0x16e2eb807e809f 0x14dc0b681990cbd 0x14497882107c2 0x634006832a80ff)))) (q (q (q (w 0x2a0c10b889500fe 0x85c03f86d7000a 0x1fe0028a83112a 0x15cc13d88730e59) (w 0x1ca407b872b0ab2 0x19c2068c263048a 0x198c11c808701f2 0x21e10e82910b4a)) (q (w 0x4bc04382910bc5 0x21e131821d04f6 0x46c14882310ce5 0x21c1c985d90b6e) (w 0x87402784d9000a 0x314079826300fe 0x1c0c405865f01a2 0x87402784d9000a))) (q (q (w 0x3bc0cc408780fe 0x184003807f0422 0xbf2068c087000a 0x6041b882d1057a) (w 0x1b405183e11052 0x95c03f818d00ca 0x21c00280d100b6 0x1b435287a480db)) (q (w 0x34402d808704ae 0x1b603f8237000a 0x16dc3398acf0725 0x98c11b806d0462) (w 0x136400280d100b6 0x13e03f821d009e 0x140278175100d 0x1384335404f80fe)))))))) (q (q (q (q (q (q (q (w 0x11b4230406d8c8e 0x1fe25d8151070a 0x127425684c506b9 0x1446483490932) (w 0x21e027836d00fa 0x874027832302a2 0x28c11c83348147 0xf82051c04f0076)) (q (w 0x34655d87610802 0x28c027807d000a 0xcd411680868147 0x1b41ae8323034e) (w 0x21e02780a30076 0x1f4002823b01a1 0xa051c087009e 0xf8404380d19546))) (q (q (w 0x4b4270864e81df 0x164207cc06d0246 0x3ba07dc58309c2 0x62a077c087046e) (w 0xdd405a82c90e86 0xc01d807f06ee 0xd24051835d010e 0x1407781a70936)) (q (w 0x13842e8404f809e 0x9fc3f640878b82 0xc8c04380fb0006 0x3e409381210256) (w 0x1f408c847106da 0x3be13e85bc8147 0x24c15c81d30539 0x3bc15c827b0232)))) (q (q (q (w 0x46c1c940ef8146 0x3e62e8823d0b5e 0x9e411e833f0b6d 0x46c26c80f88237) (w 0x3e6051827901de 0x74c2c881330d51 0x4cc358411b8ba2 0x13642ec81d30b32)) (q (w 0x9e407c829f0236 0x3e605180ef0232 0x3e414e81cd0f51 0x1ac207cc0a30232) (w 0x19cc1c9811b825a 0xe4a099c0f901de 0x4cc26c80ef0246 0x136439540ef81f2))) (q (q (w 0x46c33940f98aee 0x125208dc12309b2 0x11644f84123895a 0x59629889268267) (w 0x158a0bec3bd1391 0x9640d0418587de 0x53e19d814e832b 0x170a0cfc18f0369)) (q (w 0x17ec35441a18252 0xc1c2a28590834f 0x6ec08181c30396 0x8461f082e08357) (w 0x174413a82930356 0x3bc002866b0d9a 0x3dc07a80f901e6 0x84400241ab80fa))))) (q (q (q (q (w 0x16640e586d28423 0xc1a118c1bb0a8a 0x3e4108823100a2 0x19cc03e80f701ea) (w 0x6a2028c1ab09b2 0x1434022842900e6 0xb6c16e80968423 0x1ac2118c4170566)) (q (w 0x78c04c88b1006e 0x844182815d0416 0x40c1188479008a 0x1423e850d07ea) (w 0x3d407c8015048a 0x30425d869101ee 0x147c2a7852f0a32 0x9b428e855d0a52))) (q (q (w 0x3cc2ec829304e2 0x19cc30786bb00fa 0x29341bd403789b2 0x141f0849b0692) (w 0xdc02786450182 0x1914077800100a2 0xde02781ab09b2 0xfdc0c281c302b9)) (q (w 0x264458837b0712 0x15ac29481e30552 0x227428f851d0a5e 0x9b400080c11592) (w 0x89414a8291033a 0x183c35d80370db2 0x136433985d90c8a 0x1423e804f0356)))) (q (q (q (w 0x54079824501de 0x1f407b80f501f2 0xde08686d8802b 0x82c1fb844b0829) (w 0x157c2a7834f0132 0xee41ad853f056a 0x1ac4022c2db07ae 0xd2424c849d0982)) (q (w 0x1b6401b837706f2 0xd84077800508fa 0x1f407985d90182 0xba408140518d76) (w 0x3bc24d83e111fe 0x106c5264099800a 0x22c41bd837d09aa 0x30411f80990692))) (q (q (w 0x146358801500a2 0x135420d82c90d79 0x304458837b06fa 0xdf422586a88133) (w 0x126c1f088ff0206 0x136407780990692 0x26600a800500a2 0x904354824d0bf5)) (q (w 0x174400a80ef0132 0x1f4079805109b2 0x1b2c1c286a8802b 0x174400a81a70133) (w 0x3cc077805109b2 0xb5c31e401580fa 0xebc16087c080a3 0x97413081db106a)))))) (q (q (q (q (q (w 0x19cc11287b88357 0x3bc00284990356 0x1b64027805100fa 0xd2408688b08357) (w 0x14400a86d90356 0xa40db410d809e 0x2c1c51d857f01f2 0x40a0d5c07d031a)) (q (w 0x73c339859905e2 0x15fc52641e3839a 0x846060837b058a 0x126c1f081e30355) (w 0xd2410841ab800a 0x1c00487a50356 0x98412e8263021a 0x1f40278051002a))) (q (q (w 0xc1d285b68357 0xd241a980f9031a 0x78e358807d000a 0xc02a80d510a9) (w 0x6ac0f186b10f4a 0x14403e801504c2 0x40a108c0ef009e 0x15fc40a88cb05d6)) (q (w 0x78c24d83e10422 0x3bc13086b10356 0x13c028801500fa 0x262086c005021a) (w 0x2660d3837d11fe 0x23dc10f861715e5 0x1aa41488103163a 0x181c06080ef0526)))) (q (q (q (w 0x97413186810d66 0x1f40278051002a 0x69e08684d90cd6 0x1af424d83490c25) (w 0x1364060800507c2 0x2640278051021a 0x13640d388a30ba2 0x1f40778015021a)) (q (w 0x13c000804f00a2 0x2665a086b0802b 0x43636584d90db1 0x194200ac0150725) (w 0xdda0d3c6b309c2 0x138432441ab870a 0x12b403741e38d02 0x1be00a80050ec2))) (q (q (w 0xd7424c82270fc9 0xe1c0278197000a 0x205c08e42118692 0x3ee14f81d301f6) (w 0x13c0cb82111161 0xc8a108c4bb06da 0xe142388211047a 0x87e238823f06ba)) (q (w 0x1bc1ae838501f5 0x3ee0778471043e 0x3ec10fc27b1005 0xc412e40fb802a) (w 0x7340cc403184f6 0x1e1406484088463 0x286c3d481750302 0x14c15883e10462))))) (q (q (q (q (w 0x5430f827b04ba 0x5413d825d05c2 0x1141bc4053800a 0x4fc04384c11162) (w 0x78c0d3800508fa 0x842022c3850182 0x14c037835d070a 0x126424e8044810f)) (q (w 0x21c19188b10692 0x3ec0778005070a 0xd741b6804f032e 0x14c238805300de) (w 0xd240d58470808b 0x13c0cb836d0182 0x1314022807e80a7 0x8940298499093a))) (q (q (w 0x65c022806d000a 0xdf42674053809e 0x12b424c83491162 0x65c1b6805306ba) (w 0x14e00a804f000a 0x1be00a832f0009 0x5428483a704b9 0x6dc03b801280ff)) (q (w 0x165c0b18979031a 0x6ec0e181cb060e 0xd4c15786d10526 0x125c03f826307c2) (w 0x19c402980ef000a 0x1fe1be806f008a 0xb14164885d0d85 0x1234321834902b6)))) (q (q (q (w 0xdf403785f700fe 0x190a037c04f000a 0xd2402785f71162 0x90c306407f80de) (w 0x1d841f0841b1576 0x141a4806f00fe 0x54a037c015009e 0x16d400182930376)) (q (w 0x1fe131868f15a2 0xbe40cc8a3b1625 0xbcc36887b3104e 0x98c03f83af04c2) (w 0x114338805301de 0x1abc2fb804f0c86 0x1400a806f0e3e 0x165c0e78544810f))) (q (q (w 0x3d43688537029e 0x96c12e84410332 0x1d14043850b0eb2 0x11433880530586) (w 0x1c7c24c84b10d1e 0x1bc24d83e1002a 0x11444a04087800a 0x3ee45083ae8193)) (q (w 0x3bc064850100fe 0x13c32185f700a6 0x1c7c24c80450ce2 0xaf400a800500de) (w 0xe8c414406f810e 0x21e38485ea80ff 0x1bc1c280ef0895 0x1143a582250c7e))))))) (q (q (q (q (q (q (w 0x2d8403784bb009e 0x13c022874b01de 0x177a064c06f0976 0x1c2433241538f9e) (w 0xb740fb8184831b 0x70c26184c50522 0xa5444e814b037a 0x1aa0c2c0c10412)) (q (w 0x22742048095081a 0x15141688537052a 0x6842c58163039e 0x12ec12283850872) (w 0x61418384b7098a 0x1d1c262406b87ea 0x21c25d818d00d6 0x114077804f0192))) (q (q (w 0x126424d83e1093a 0x1ae002805300de 0xc0b787a70811 0x127426284bb114a) (w 0x14dc167806f0932 0xaf407d80f701ea 0x1424d83e100a6 0x1074204408780d6)) (q (w 0x21c224800302de 0x3dc07a8537059e 0x13c03582bd01f6 0x1bc25d8053008a) (w 0x1fc002849b07c2 0x1ae0298015000a 0x7fc33e407f873e 0x614148819d07e6)))) (q (q (q (w 0x304104814b052a 0xddc1c28664810f 0xfbc15440958182 0x57429485270a42) (w 0x7dc16182ff010e 0xdec148801b0592 0x3042728ac9113a 0x6e45883890702)) (q (w 0x25400d82a302b5 0x11400a80ef08fa 0xd441a482af00de 0x18da00dc00500d6) (w 0x12ec3a3808786ce 0x1bc077804f0036 0x5407788d48037 0x13c317807f00de))) (q (q (w 0x12ec0278747008a 0xd240ad409580de 0x1bb2064c09500d6 0xe1425d84390806) (w 0x32426182c5081a 0x14473849d091a 0x1fc035806f002a 0x254458801b057a)) (q (w 0x178a00dc06b0692 0x3bc00d8a6711aa 0x1fc0378045002a 0x12ec1128746802b) (w 0x6c30086368037 0x6e11284bb1422 0xc25b8a910025 0x14c0a9801b06a6))))) (q (q (q (q (w 0x11425d8449000a 0x1bc00a806b055e 0xe143a5401b809e 0x54c00d862f1162) (w 0x13c0358349002a 0x5603784bb008a 0x200dc44b0239 0x193a00ac04f002a)) (q (w 0x16aa022c6b109b6 0x1502027c03f07c6 0x27ec253405384fa 0x27ec00b406b8232) (w 0x1e200bc11900d6 0x17ca035c009001a 0x1bb448d405d80ba 0x17da037c6ab0d5e))) (q (q (w 0x2d74336407f82a6 0x1f5c2d240958c7e 0x1b42064c5e30c5e 0x3ee35780ef8896) (w 0x57c1b7817b1129 0x54e0a487aa8297 0x1b0a0adc0730be5 0x3042f7418588c6)) (q (w 0x137c320418d8c76 0x2104067419d8c5a 0x15fc37441a786fa 0xc620d5c2bd0582) (w 0x6ac49481cb9216 0xb2436080cf084a 0x1a2c1be81a7058a 0xe741ff8002834f)))) (q (q (q (w 0x21f20f1c2bd0582 0x24a42128319066e 0x190401d866f03c6 0x1a2c0e086cf034e) (w 0x72c32b41a786fa 0x1784325837d1252 0x72e21281a709be 0xb4454886010629)) (q (w 0x20cc37483e90356 0x10940e582bd0582 0x140d384df0bc2 0x1c6a0d3c37d00d2) (w 0x102416880070052 0x106c26a817502f6 0x113421e883307d2 0x1a400282bd05ee))) (q (q (w 0x137c34541ab834e 0x15fc21041cb8c96 0xe1c44082c50592 0x107c26a82430632) (w 0x1a426784b30586 0x33c0e581ab034e 0x10aa034c4250382 0xc641c381270896)) (q (w 0x10940e080cf0006 0x12141bb406980d2 0x6ae4a68644834f 0x5460a8803b0001) (w 0x1a400a83e103b1 0x16dc26d85a28383 0xf941fc83588397 0x76603e850d07ba)))))) (q (q (q (q (q (w 0x78e34984db0c95 0x72a0fbc50d1371 0x4b41ec41ff9036 0x195c19b81110c8e) (w 0xafc1e785bf0b06 0xec40178045057a 0x4841d8887e8423 0x192c10883c30b82)) (q (w 0x23ca118c02f008a 0x76626a840d03b2 0x8c41d0807d00d2 0x90c0ff81508463) (w 0x170409083b10462 0x11432582110786 0xf9447941ff805e 0x1f41d081ff0a0e))) (q (q (w 0x193a0ffc06902a2 0xec41f280a30b76 0x1a40ff84ad0456 0x6c2108c15105f6) (w 0x178441785a30486 0x54410883c50c9e 0x6c603481ff0c96 0x22c47b88f10ba5)) (q (w 0x8e42e680170192 0x24a4025821d047e 0xec41f2832f06fa 0xf24256822b064a) (w 0xe7c38f81d7078a 0x23dc363401780d2 0xec400b80a30d52 0x72a00bc1b109c2)))) (q (q (q (w 0x3541a0404b905e 0x6c426d83b10396 0x22e00b8045005e 0x223c283824303b1) (w 0x5c1d0807d02a2 0x17a064c08b00d2 0x24a41e3810f11ee 0x78c022808b0192)) (q (w 0xec40d884db002e 0x3044a481aa802f 0xc0178151016a 0x20bc0e5837d06f2) (w 0x141c017804502a2 0x1a43748b0902a2 0x22e03e83970732 0x3261ac8137005d))) (q (q (w 0x72c1be839d12ce 0x43e034807d0116 0x1f40878a1f0191 0xdf404581cb00d2) (w 0x12c0a8408b82a2 0x141a025c045005e 0x54402580c9911e 0x12e034807d0116)) (q (w 0x1f404580c902a1 0x18c19340c980d2 0x135402f8a35066e 0x324045850d0486) (w 0x12e022804b0006 0x22e0f680a5075d 0x9404682670525 0xcac50580b1020e))))) (q (q (q (q (w 0x10c10c8281075e 0xc1c045803b03d2 0x10c4219871f0366 0x60c1ce810106ca) (w 0xbb4266817f02f2 0x11344948af704c6 0xc9400b84cf101e 0x236034804b095a)) (q (w 0x26d4218808b0e3d 0x23455d880f0472 0x22e034804b002e 0x8e404583490c19) (w 0x1134494808d1576 0xdf40a88325101e 0x12c2568017099e 0x2874036408b80d2))) (q (q (w 0x7040cb841b008e 0x5c57b8263095a 0x22c05180690096 0x8e42b6810a808f) (w 0x12c2568323008e 0x472023c08b00d2 0x11c1218abb15e2 0x203c220808b08e2)) (q (w 0x5e00b80690096 0xddc1ba82c90319 0x5c0118a54808f 0x542011c36d019e) (w 0x8c2f9404b870a 0x17dc02584c08047 0x8e011849d002e 0xd4c27180a10932)))) (q (q (q (w 0x10dc24a404b819e 0x12c1d789e70046 0x280c2ac835301da 0xe41b680cf08ee) (w 0x2c415c802f0792 0xfa011c5eb039e 0x8c3f6846904fe 0x8e01781190bd6)) (q (w 0x12e13d827d025d 0x17d450289d910d5 0x17e41c984d70e16 0x9140e785e7034a) (w 0x9ec13e82b880d3 0x1a40e785e714ea 0x7ac50240698046 0x73c0348005002a))) (q (q (w 0x1fb405840238046 0x36a025c1190096 0x28404e825313ce 0x2b41e4897280d3) (w 0x12c0e782b9140a 0x73c02582210232 0x185c20984c88097 0x1ebc14783b707a6)) (q (w 0x17c407e84a50946 0x178c2f685db0bca 0x1c2c0d9408b8be6 0x90c0ba85f70116) (w 0x17e412281a5043a 0xd40348944811b 0xe40cf8077140a 0xd608c81cf08d2))))))))) (q (q (q (q (q (q (q (q (w 0x15fc2fb807f0115 0x9ac48488530bde 0x17e404684e301ca 0x2b400685eb0072) (w 0x1a608c84690572 0x17ac1318035140a 0xd60e780230096 0xa342f9857b1295)) (q (w 0x11a42f185f900d2 0x15642f885eb0232 0x179c53a807700ea 0x5d4188811280d3) (w 0x28140db80eb015a 0x73c01c80910bce 0x8c15c803500d2 0x4640e784690096))) (q (q (w 0x2c413c803e8047 0xa7405840358bd6 0x143a01ac0350232 0x744058404b800a) (w 0x2272011c023006a 0x75c00a4035844e 0x1c42045c89d00d3 0x1bcc3cc408d82c6)) (q (w 0x9fc40140a38fb6 0x3ae00b850e8193 0x1bda080c167003d 0x10fa083c379063e) (w 0x42e0c782b1055a 0x17ec369410f8e0e 0x6361f280a6825f 0x143a0d8c3390cb1)))) (q (q (q (w 0x1d4433841c18a8e 0x8741eb8aaf06fa 0xc2d241d9913a 0xce42c28077105e) (w 0x198c2f1806302b2 0xa44f089e30cd2 0x2512013c665004e 0x259457140298e32)) (q (w 0x26420acc66500c6 0x18bc4ef81d70182 0x1cb41a982cd0936 0x56433483e50f8e) (w 0x9e33185e3004e 0x1c620acc5cd0105 0x67c00a80051406 0xcbc33841e38f02))) (q (q (w 0x1b0c38b86a683ff 0x2448e42118d32 0x8ae16287768443 0x1a9a062c0c50441) (w 0x6bc18940e981d2 0x7340cf41af80c6 0x16ac3c986ae833f 0x89c2ab42218c6e)) (q (w 0x1c9c0c386e68463 0x116c0e28003028a 0x165405285f50c4e 0x55c35c41458d9e) (w 0xa6c105827b02af 0x1f5c113821d0daa 0x71601d8641016e 0x16cc11e861101b5))))) (q (q (q (q (w 0x75c3138145038a 0x36e04e80a10bea 0x5160a1823d03c1 0x74c1058a1b02ad) (w 0x1f5c10e82270daa 0x36c0a285b3016e 0x190431380a1013a 0x7c42fa81d70076)) (q (w 0x86c34f409d8076 0xfc2050c0030d9e 0x27405085f505ca 0x112c367409d8006) (w 0x143c00b86d50722 0x17d435b8467024e 0x2763568627013a 0x19bc11681390d11))) (q (q (w 0x2862d986cf013a 0x19ba06dc8310c4d 0x516313809d0e0a 0x7c0aa8ad70be9) (w 0x189c0e18145043a 0x5c04e866f0272 0xcc432041458d9e 0x28436a80db028a)) (q (w 0x19bc2d981390c4e 0x27600186ad013a 0x1582050c9851289 0x112a015c02b004a) (w 0x1ab42878017089e 0x63c02540db8d9e 0x8ba06dc09d01b6 0x4e6367809d066e)))) (q (q (q (w 0x10fc179889f0d9d 0x12c09c86c107d2 0x36e34f80db0d5a 0x16cc33789cf10e1) (w 0x464093812d0256 0x27635680db013a 0x1b3a06dc4870009 0x2762fa809d08b2)) (q (w 0x6ca09cc9e71545 0x5160c7816d02f6 0x1d42c2833b045d 0x11640a28a4f0026) (w 0x5b42b0866103ca 0x4e401d818f0cda 0x10340d74139831e 0xdc20a2c33b0f8a))) (q (q (w 0x5b451681810dfe 0x178c01d86630272 0xe1c33241578076 0x55e01d866302ae) (w 0xec30a81390d19 0x4e411b83168273 0xec30a81570b4a 0x5fc0c083168273)) (q (w 0x185409c816d13ca 0x140e041398076 0x19b20abc03b0272 0x4ca0bdc585150e) (w 0x5ec099c371058a 0x161433686150376 0x1840cd417b8076 0x5ec0d98a2b0e5a)))))) (q (q (q (q (q (w 0x5b40ab806b0272 0x4ca030c03b0c2a 0x6dc2c2866d02fe 0xec30a816d00c2) (w 0xec03385e280c3 0x18601d80610b0a 0x18401d81cf0c29 0x7a400a850e8267)) (q (w 0x28ac2a2872d0a8e 0x4e40ab80610266 0x18601d861502da 0x169433280b10db5) (w 0x4e64f0809c8267 0x143a010c0210b55 0x96400a81578a76 0x5ee13d8a7513a2))) (q (q (w 0xa6410e87e513f9 0x1f5c424864304f6 0x40eb8629047e 0xec13d8299043a) (w 0x66c10385de8337 0x8740bd875703ae 0x6fc13d829914ea 0x19c2c0417b8076)) (q (w 0x6be03385968337 0x9ec14c823d02f5 0x8241fb84c682f7 0x19fc24e85e71082) (w 0x5d412c840b0062 0x21bc34782ab043a 0xabc091800b001e 0x169c05d80110562)))) (q (q (q (w 0x413d8299047a 0xc601d817b0c66 0x1d5c0eb87d70bcd 0x8f42d389e70062) (w 0x18cc13d8299043a 0xc60e6817b0076 0x20c498818f11ad 0xc413d803b039a)) (q (w 0x165c09586ae8063 0x74c01940bb8bee 0xce13d88030106 0x9ec401879b04b9) (w 0xeba041c08303a6 0x9640068199086a 0x24c404181f10152 0xec0ac80331186))) (q (q (w 0x882019c03104f6 0x112c05f4083935a 0x22940df815986f2 0xc1c041821f0232) (w 0xec00080330062 0x41608282068107 0x212410f8119010d 0x5ee019803b0002)) (q (w 0x101a082c21d0209 0x24c44e9843310da 0x5d40c0810513ca 0xec13d81d30532) (w 0xc400088a5037e 0x5ec041803b0066 0x20c018820e8107 0xc13d88030066))))) (q (q (q (q (w 0x126c04e40338062 0x4160b480128107 0x2720bdc71f0139 0x125c04e40d981b2) (w 0x6ec0a286d08303 0x1b420a2c0750b2e 0x7342cb867105e2 0x98c0dc81b300ea)) (q (w 0x1a820e0c5f704be 0x9840eb820b0182 0x202c0aa86430bee 0x73455b41c18382) (w 0x7160dd81b28387 0x97c13181610526 0x4a4504859683a7 0x70c2fb867103a6))) (q (q (w 0x1a3c13081c10e32 0x5ac2b0804a8253 0x1dc0d185968383 0x19c40e285f70382) (w 0x98c0f8803b02d6 0x97c0048129030a 0x70e0c2850e8383 0x1a8406081cf01b5)) (q (w 0x1414385f700f2 0x79432181290386 0x22d206dc1c10aea 0x139c0e0c6cb000a) (w 0x98409483e901b6 0xac4c681f081b7 0xa1c130807900d6 0x58c0bf89e513ce)))) (q (q (q (w 0x63c06d8979039e 0x25e43688459028a 0xae0c780db050e 0x23442168277029d) (w 0x29d436881cd0ce2 0x17dc347802b04aa 0x2942ba80770b2e 0x19c206dc02b009a)) (q (w 0x233c0dd81cd0346 0xac34785f700d6 0x63c06d825b04c6 0x3d42ba40db8b2e) (w 0xac02680db00ee 0x5438c800481b7 0x1284094c00d0012 0x15d20a2c68f01b6))) (q (q (w 0x22d20a7c07700ea 0x36c3658033021a 0x70606d81c08347 0x20f41ec84930541) (w 0x82c361815510ca 0x79c32180c10362 0x18c45a801503ae 0xce4350845f0d96)) (q (w 0x2bbc06e41c38d5e 0xdf44528025003a 0xf6c2ba81490a12 0x13407982550746) (w 0x22d40e18015021a 0x17dc36586af0672 0x68c0e080bb0b2e 0x7606d8145029e))))))) (q (q (q (q (q (q (w 0x18ba012c86b0139 0x19cc0eb81e703b2 0x143c03684d9002a 0x7fa026c66b0bc6) (w 0x14444fa837d070a 0x151c33182b9009a 0x9c0fd404d8cca 0xe1c33885a50006)) (q (w 0x134332837d070a 0xae433289f50cc6 0x1b64a28306809b 0x2ee2d784d90b6d) (w 0x75c24a83490dc9 0x14400083930182 0x5400b81e70276 0x3044c8886481b7))) (q (q (w 0x2234265816481bb 0x21b420440db81b6 0x400181bf02ea 0x15fa09dc4d106fa) (w 0x134409d816300b2 0x36c247801703ce 0x123c267841b002a 0x11a02cc01501b6)) (q (w 0xd24197804786fa 0x36e0f380010246 0x12542678349008d 0x46a023c1e70002) (w 0xeba09dc11913f6 0x38c0a982f30212 0x29cc506882701c2 0x96407c806300ee)))) (q (q (q (w 0x6cc51581b704a6 0x112c1c380bb0006 0x132c0bc81030276 0x5c00a818302fe) (w 0x1af2070c3930132 0x38e1648a4d09b2 0x2ec12180e109a9 0x12441bc837d070e)) (q (w 0x30404c81eb008e 0x36c071839300a2 0x79c000805907c2 0x1692023c015002e) (w 0x44406940518042 0x24b204cc03f00b3 0x116423c40bb83a2 0x2e41c3810681b7))) (q (q (w 0x38e24c809c81c3 0x272081c3e50139 0x11f41f541098e32 0x4ee247809c8223) (w 0x2720a2c4930139 0x11f40f84149891a 0x54e256809c829f 0x2720c1c4b10139)) (q (w 0x79c04e41a386a6 0x70e23e81ee8383 0x2720e2c1eb0139 0x11f41f441d383d2) (w 0x786378809c83b3 0x2720f2c3c10139 0x11f44d241e792ee 0x7ae4b8809c83d3))))) (q (q (q (q (w 0x2720f7ca830139 0x11f455a41f190a2 0x7fe570809c83f7 0x272107cabb0139) (w 0x1d9c04e421b9612 0x5de0bb809c843f 0x2162110c8230139 0x11f4212422f88fa)) (q (w 0x8d6254809c8467 0x33a11ec2cd0139 0x11f422740cf88fa 0x29e053809c8483) (w 0x272123c5410139 0x48c04e424d8a6a 0x806100809c8247 0x27212ac9e50139))) (q (q (w 0x16c04e406580ca 0x95e23e83e680b7 0x45a002c47d0009 0x14c04e411788fa) (w 0x966447809c80a7 0x2720cec47d0339 0x63404e414b8296 0x9e013809c831b)) (q (w 0x272062c47d0189 0x1d3404e40298052 0x2a623e80a884c3 0x12a102c2050139) (w 0x13404e404b88fa 0x11e023809c809b 0x195a04ec7130139 0xcdc06d42678afa)))) (q (q (q (w 0x195c225864e81b7 0x9c6300858084d7 0x191213ac37d06cd 0x49c31b42778066) (w 0x143a13ec5a10bbe 0x46423441ab8356 0x9fc2e2862e84ff 0x200a13ec27d0006)) (q (w 0x19ea0a0c14104f2 0x3e005800f09e2 0x23da01fc03f0bd5 0x1042a582f50602) (w 0x17f437083270032 0x1164211827d0c62 0x118c0d54019866e 0x6431f40418c76))) (q (q (w 0x6631b8001017a 0x18ec09c817903c1 0x400c82c50592 0x18dc13e82748033) (w 0x1d1c13e8086817b 0x10e0218060810f 0x2192016c02d0b15 0x6cc0db818f0222)) (q (w 0x6ae19c893e8273 0x81a0f0c10b14e9 0x13c4397406980d2 0x9f6096866c84eb) (w 0x193a141c4710a1d 0x49c2d14285915e 0x7b400a42898bc2 0xc413986b083db)))))) (q (q (q (q (q (w 0xc42388b2e8063 0x9ce24e80e28063 0x19942f589ad03f1 0x1fba0fcc6370b56) (w 0xa8c370428d881a 0x40c07f428f854a 0x1a14147867881ff 0x42c05784e8851f)) (q (w 0x542057c16b09ce 0x2bc00b8445144e 0xfd40ec850d02aa 0x90458780ce82d7) (w 0x137c01d86470466 0x271c34a429b802e 0x18c0dd8b0b066e 0x15840d9844105e6))) (q (q (w 0xa6c0c7821313ee 0xfd40ec850d02d6 0x1ac4019866482d7 0x198c099866c8427) (w 0x47e08f86568267 0x8641498195107d 0x6ec14a821d042a 0x694030818f0366)) (q (w 0x47a030c16d0eea 0x101426f800502d6 0x8a413680aa82d7 0x12141ad808f0aaa) (w 0xcb4199837708fe 0x1aac37b83d70172 0x1ad40a3869d0b62 0xa3c0d2800309ae)))) (q (q (q (w 0x2ae09386b0811f 0x656002844d1619 0x55414c824f0365 0x14343ed820b043a) (w 0xec22c863f03ba 0x18fc06081508367 0x86a10ac03b08b2 0xef412282150366)) (q (w 0x106c12a41b38e9e 0x40c0b2888c842b 0x866023850e82cb 0x3aa007c011001d) (w 0x1c94204421b877a 0x59e20d823902ce 0x27e40c787551535 0x2ae05585f88453))) (q (q (w 0x602127c12900f9 0x540818255051a 0x81c10481d702aa 0x82604e850e8303) (w 0xc10c822901d5 0x3a434c425586fa 0x9b600b8a8881d3 0xb1408181630815)) (q (w 0x4940fb835f0422 0x8cc2c580670d56 0x9b4315850f08e2 0xc04981510bd6) (w 0x2b8c38b86c283ef 0x84438b81ae8423 0x4940498151035f 0x84438b85f68423))))) (q (q (q (q (w 0x846092809302a2 0xc10881030119 0x8dc117408d83ee 0x90446842118006) (w 0x24c09283db0872 0x49438b422f83ee 0x9b60a8809303ee 0x9b4368835d11a1)) (q (w 0x2522046c22f011a 0x232c1de422f816a 0x4941ed837d0a1e 0x7dc04680170126) (w 0x17ac0d5859c811b 0x5c49f8a888357 0xce454441f782a2 0x9220fbc01703ee))) (q (q (w 0xce428783db08b2 0x23400b81f70b56 0x8b425f41f78126 0x9cc3cb42498cca) (w 0x1f6411381d703ba 0xd24124803b0c6e 0x24fc32786af06ee 0x6ac05c81f7114a)) (q (w 0x4940a88093011a 0x6ac41585aa8357 0x23404981f7114a 0x162c01687948357) (w 0x544049808d0356 0x1ddc18f850e805b 0x2ee0a180ba8127 0x8e40388179003d)))) (q (q (q (w 0x79c11e872280e3 0x4240d1808282f3 0x40c10a81690ae2 0x5a600b81930d0e) (w 0xc1a0c9c0bf105d 0x99c56841ab8e86 0x74401641f78cda 0x17cc05b81f70146)) (q (w 0x2ec04640a38cae 0x7de4de802c816f 0x3b407380a30b62 0x249433640a381ea) (w 0x3b42e985f30146 0x3d432b81dd084e 0x87404440a38c7e 0x27c01d866d042e))) (q (q (w 0x3d432b85f3014a 0x1aaa073c0ed0ba6 0x1b4434e80c1166a 0x17cc07a850f002e) (w 0x39e073863f0d7e 0x174c2f981210d55 0x39e1de80e68243 0x29404f87430145)) (q (w 0x14ea051c4ab01ce 0x28e07380a3031a 0x294213818d0029 0x3d407380a30a1e) (w 0x10dc21786c68147 0x13dc1d883af05e6 0x2202073c18707ba 0x2fc00185b1028e)))))))) (q (q (q (q (q (q (w 0x39c1278169128a 0x17cc34e817b0da6 0x98c041809d004a 0x38c24e80a303d6) (w 0x44004800d0212 0x4a421741698346 0xebc17984370d8e 0x2740c3816903b6)) (q (w 0x940f580e307ba 0x4400481090106 0x2760d180a3001a 0x5a60d182090105) (w 0x1afc104899113bd 0x74c31f80c110a6 0x1a74004816903ae 0x219c0fb41698be6))) (q (q (w 0x87404a82270b62 0x18fc44e863f0da2 0x17cc34e81d703a6 0x2740b4805f002e) (w 0x5ee19486d080bf 0x87411680b30b61 0xec336800d0022 0x1afc0bd863f0e12)) (q (w 0x127402f80830206 0x17cc355869d0346 0x5a400b86d1023a 0x5ec31f405f813a) (w 0x38c11081d30d7e 0x5a400b811d00be 0x1a7435585f3013a 0x4bc2e9405f8346)))) (q (q (q (w 0x1aac02e885f0066 0x25411385b10386 0x1b44101805f043a 0x17cc0eb889d0872) (w 0x29bc34e409d8d3a 0xc0c295815c8167 0xf6c16582c90696 0x82c1bc88b107ae)) (q (w 0x3040eb86b5163a 0x70a08ec28f034a 0xf52097c05f00ba 0xc1c41884270066) (w 0x65208ec69d023a 0x4409483d5031e 0x57442981c682bb 0x19b411185b10006))) (q (q (w 0x17c35585f3023a 0x70c0eb809d0166 0x19b411185b11252 0x13441be812f023a) (w 0x274059821d09a6 0x75c02f80110406 0x143a08ec5f30d56 0x1aac34e85b101c2)) (q (w 0x4bc4a48002825f 0xdcc336815d884e 0x17cc08e863f0076 0x34008898500be) (w 0x6f4047411d8012 0x1742f9866d0972 0x2514183875702b6 0x44286812907aa))))) (q (q (q (q (w 0x1b202ec05f0146 0x17a036c53b08ce 0xa64336408f8386 0x6a410e82d90376) (w 0x17cc0ad80b30b62 0x3425e863f0006 0x119c0eb80090022 0x28c183825f030e)) (q (w 0x2c1c4d986be8253 0x1b1c0028111013a 0x47424e812912c6 0x12f431f805f03ae) (w 0x240518011001a 0x143a088c0a304ba 0x176051806d00ba 0xa1c24483dd01b9))) (q (q (w 0xc1c28783bd0a76 0x1b634e85f31062 0x88c26a89290b61 0x13fc277866d083e) (w 0x1b41ea819504f6 0x18fc04e80b3043a 0x4741b98253093a 0x24088805d03ae)) (q (w 0x17602f800d0022 0x26142f9815d00bd 0x19b4004800d0022 0x2602e808f0076) (w 0x361de84670355 0xec31f809307b5 0x4bc0a381270cda 0x1aac34e85f30b62)))) (q (q (q (w 0x23e060810680db 0x17cc0478b150cd9 0x1b400186ab0d3a 0x24e02f805d084e) (w 0x24c1be88cb0871 0x1741de842700da 0x2dc21c409380be 0x4844928b1b0cda)) (q (w 0x195c0ee80930ba6 0xc355869d0be6 0x17c02e842700da 0x18fc061800c8127) (w 0x109c03680090126 0x109c287805f00ba 0x14e2004c05f00ba 0x604287400d851e))) (q (q (w 0xef407f853a80bf 0x10e01d80428127 0x18ba01fc04f007d 0x143a027c63f0a46) (w 0x914075409d83da 0x83425b40a387fa 0x8ec38087890026 0x36c36940b38006)) (q (w 0xb440dd8371081a 0x19740518189062e 0x1a4c11d87010166 0x3aa051c0030d62) (w 0x2ec33940b390d2 0x49c09685990b6e 0x49c43c40b78256 0x1ac400185b701aa)))))) (q (q (q (w 0x2dc43c40db8bf2 0x11a06ec5f901aa 0x3340254111800a 0x2934420825503b2) (w 0x372025c64507fa 0x224435880db1196 0x36c05b80dd0096 0x1ac42fc86a30166)) (q (w 0x28c0b381d48097 0x26f4339404b8096 0x49c09685990b6e 0x28e35885f90256) (w 0x12c01b88790d61 0x16c10b40378146 0x81a025c1c103de 0x16e11284c50906))) (q (q (w 0x17ca051c1270e9d 0x4b42f040b384fa 0x118c43140b78c8e 0x1c8c3e8889c81b7) (w 0xaac42b853081bb 0x1c8a08ec0130a6e 0x1cbc0018801157a 0x48608e85670ab2)) (q (w 0x4a608e88530acd 0x48c0eb80dd0e7d 0x137407c801500ca 0x42c2bb82af0a6e) (w 0x156428781210026 0x37608e856708c6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491030),(1,1425561),(2,15704481907),(4,1204336),(6,1747451636638908488),(7,13087801377),(10,15704932475),(11,16711630971),(12,8670789432451457605655),(13,8633913963653236457504),(14,1116995523670302840),(15,1121499123901980838),(16,83567246057496),(17,842269347316768798),(18,842266599142613106),(19,1058451475145834560),(20,581890458266250536891381235826),(21,9150643509288452178040),(22,12483526800),(23,138550948356126),(24,128655813894240),(25,16980123835),(26,4464503909245218185241),(27,2064508),(29,1581239),(30,1139547610426065079),(31,10470228001),(32,1135033562418298934),(33,15503646784),(34,138550948356192),(35,136904902140018),(37,846779546632380530),(38,105563586183232),(39,76169411023215538387468320),(40,105563317084184),(41,76471716269595242729095282),(43,53332220231712),(44,1121502420624670753),(45,36574249190841887035416598),(46,12550561904),(47,69819930708281506969083926),(48,8671010148974031396896),(50,6899906522572792053874),(52,1053909936528351254),(53,9866182799),(54,10201546864),(55,9150620994039563845728),(56,136903694704823),(61,684600475580104728),(62,138554170097787),(63,1116998272918429726),(64,869297544232149145),(65,124258908258418),(66,65288783350142316842197135),(67,16644489270),(68,292766415130451997),(69,8633630217082751082527),(70,102265051619472),(71,33551270559020859578048543),(73,102816082182255),(74,1116998272918880313),(75,12470512452569527910470),(76,1121502420288675873),(78,1053944579601088622),(80,581890458266250536892253683846),(81,61029405171737),(83,124255217016946),(84,116010692010099),(85,138546786869273),(87,8670987630975894544551),(88,12886147105),(89,105560633253921),(91,864793389546553377),(93,1121502421832638609),(94,14564114486),(95,126451354099783),(98,6863013050369298194547),(100,139101174235293),(101,69516813692556075310768153),(102,1135036313881764015),(103,102262836715550),(104,1040432681274720409),(105,10201727009),(106,1134990677303369817),(107,463924093771718670),(108,1099002566376079474),(109,8389451835),(110,864793942591357062),(111,463043376430113058438271729695),(112,4095614081360493535257),(113,134154512908402),(115,37721104109835796436325292858070122556),(116,126454038577241),(117,16711630958),(119,1116958684795830304),(124,9298212935736029659259),(125,136347495628832),(126,563013732679901244),(127,1058472918575865970),(128,1121523313359126711),(129,129208120270962),(130,1040438177758855306),(131,33551270559020859577851926),(132,7158178972145177116786),(133,129205704024239),(134,1135043461243691128),(135,8670811983985437507616),(136,16712024187),(139,1134990677236408344),(141,9298212961023789637663),(142,127003392032902),(143,100617058910266),(144,95667310641286),(146,1179729),(148,80273610948730),(153,12886147136),(154,136901748514951),(155,463919145969508377),(156,8523238031952899784819),(157,134705409581170),(160,106115422724241),(162,124808731189362),(163,10201464921),(164,134705409843314),(165,1058448729051619442),(166,544983388365709337),(167,100067571810419),(168,1523798),(169,139104933027954),(171,1917050),(172,8485939171454599036950),(178,1121525515402666098),(179,16711999671),(181,8486340044054143656051),(184,1040455771018903687),(187,1058472918307094642),(188,68311208512080539250507830),(190,1035889492785446926),(192,69820004526785198222139414),(193,139104664330354),(194,136354877866095),(197,1053968769125146726),(201,8486006730396811911193),(203,1053944579600900150),(205,819734300642762767),(206,837769594504372278),(207,1058452027854938254),(208,508942495779119121),(209,14161174642),(211,4538417004474047815702),(214,495421800352890911),(215,614087778033275647753841803295),(216,463924093771833361),(217,75264303110016806465429563),(223,12215058455),(224,102816619585650),(226,102816350888050),(228,1139539912099848367),(229,1135009370880303128),(236,15436898419),(239,1139547609419432119),(240,1058449279075877039),(241,58639802126322833762140283),(242,139104060350578),(243,68311208710241123220471862),(244,134705007009907),(248,138555109695602),(249,864793391291850816),(250,9150233632238431633438),(251,106115355607193),(252,8486367065100608340015),(253,1135044010798751859),(254,15906463915),(255,1098993770350174322),(256,56524071293057989585592434),(258,1058472917166243954),(263,1139547610493157490),(264,102266863558771),(265,102812659482688),(268,136904902066286),(269,16711991482),(271,7651319838),(272,1099007517198532722),(276,1121525514328563887),(277,896269657999597593),(279,100617059246103),(280,806210857444040729),(281,102262836715616),(282,102816619348082),(286,124257096065138),(288,1116994970424598617),(291,58639839069350577887559794),(293,15705358458),(294,107214867447922),(296,837753100084912186),(298,1121480427506090073),(299,6899902032168378056819),(300,1121525515335434354),(304,1058448729051324530),(306,120960373178443),(308,837722862910914592),(309,102260487438368),(311,999454),(312,6715263414508838109215),(314,864771402066083873),(315,869297544634531894),(319,106114617384993),(321,128655343599712),(322,6862751798154295115808),(323,129205167054990),(324,837753100084658209),(325,824242854582894678),(331,468430991934283823),(339,127008760193063),(348,12886179873),(349,138553901662304),(360,13423403142),(369,37178933583177474428526617),(370,106115422896285),(371,126449676247070),(372,119304595709984),(387,1425454),(389,119311240405195),(391,12886081569),(395,1040432681274704047),(404,4464575989931483521055),(418,83569393999953),(419,1053944579198673062),(427,56630755123222),(428,1135033562417815654),(430,1117021362931589240),(435,819708464401399840),(436,53332219789342),(438,128655343706142),(454,36574175444400737622622240),(468,102262702284858),(478,1884271),(479,9297861653862831292448),(485,15705358447),(486,15435948128),(496,15705358563),(540,16643915865),(546,1116994970424639603),(548,1116998272919207993),(549,62128917250080),(560,136351924822074),(564,106114617442457),(565,36876406899304394916298784),(568,128655343706208),(571,1058442681200550027),(597,1425519),(602,4464621029226963279897),(603,102816284008587),(615,16712106200),(627,129207784300683),(630,1035933474257379361),(650,8633913976300372017275),(665,74960263653489502656667680),(669,1917039),(670,128655746220065),(676,126456723005504),(678,3187027),(684,80273610948638),(688,1058448728514674830),(691,1035908187906162790),(695,136903694753952),(696,80273610948720),(703,136904701427887),(735,53332488216593),(772,824254950485975175),(773,8486367013419199496217),(786,1035927976698904626),(789,909408),(877,508960090045546521),(887,1044926379458224199),(890,4243142982560129671199),(892,8486367018367001821209),(894,15839617219),(895,896264710197075993),(901,1058439924568932382),(902,544971293066526745),(904,127008761045158),(907,544988887064903712),(913,80273610948694),(919,80273610948704),(921,463919145969704991),(923,1040432131049119914),(930,139103053611202),(931,136351656386614),(933,1116998272918749241),(935,909342),(942,1058448728581857446),(948,15704383518),(951,8389550190),(955,436896997308817433),(957,15435948118),(960,842269899086766219),(968,4612231017210057261081),(969,544983387358937113),(970,79171347480608),(971,544999332425170969),(986,98410049232918),(989,8523413684425008275478),(1000,1116999922856960055),(1005,517946396499173398),(1010,134698295296056),(1021,136903694680169),(1030,851246854389030944),(1037,436899747228549145),(1039,121502545149984),(1043,62128917135374),(1049,139103993348301),(1052,55012581810496695578968118),(1056,396364600662482975),(1057,544997684567400545),(1065,999527),(1069,12282175623),(1073,8389509179),(1088,396364600662286361),(1102,391843957598208031),(1106,16644243545),(1115,8389509227),(1125,136904701575321),(1126,544983389170819097),(1128,999537),(1130,76472675203001665288863776),(1134,7718420539),(1137,139104932790485),(1139,1139544861848600780),(1141,4058747614811845287953),(1143,16913375453),(1147,62128917282848),(1149,60479381282886),(1155,1058466872805515403),(1160,4538426026516776935446),(1164,1040455772226904199),(1172,1121515617918664857),(1183,436896997979717657),(1184,1139540460714811570),(1186,1058448728716075162),(1187,4612231007314452414493),(1188,100617059246230),(1192,508942496047685664),(1193,76171476923422911161360416),(1199,126456051916854),(1204,8633913992245169733770),(1212,127005405601962),(1223,6567734513308464062525),(1228,139104596238397),(1231,4169256924873861890073),(1243,129207784546474),(1246,12953264273),(1249,432393948578234423),(1250,15435644958),(1258,824256600088977543),(1260,7158178970498392998043),(1263,127008760971398),(1265,126456722677824),(1267,12416573610),(1269,544988887064510481),(1274,864744460675186720),(1275,1058470170803527855),(1276,129205167136943),(1288,9150404794861318774800),(1293,1139516821147680944),(1304,129208119345182),(1308,127555698098265),(1314,563003285641371677),(1324,129758144053387),(1342,106115557187614),(1343,8670811983992216232071),(1348,999520),(1352,11745239175),(1359,842274297670353043),(1363,127008761110662),(1366,1058472918978617519),(1374,463924093771833369),(1389,6442901527),(1391,1035876298645553174),(1393,56630687957006),(1398,1139539910891790493),(1402,837770698042949747),(1409,499947942988881942),(1418,106114617417881),(1421,33551270559020858906771487),(1425,15704383574),(1427,9187451442788793073848),(1429,15704383584),(1430,1121523314500059289),(1434,544992186270933014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5d450d80f90a1d 0x42c06e81d1036e 0x1564033858700c6 0x474090856708c6) (w 0x210c2b840678026 0x1bf4347872f0882 0x19c0948515002e 0x19e08e85670026)) (q (w 0x1c8c57183370d0d 0x1cbc033811d0ace 0x64452c40678026 0xf411c810081bb) (w 0x3e603881de807b 0x1a9a017c141005d 0x2dc327410189da 0x16444de85ae816f))) (q (q (w 0x14f42f8812b024e 0x5cc0bf8408823b 0x6640e680808243 0x3cc12f81150092) (w 0x12aa024c13f04f2 0x12403e850f162a 0xec427283bb0ba2 0x4fc23480028093)) (q (w 0x1b3401981f70103 0x1f428740498092 0x2ec2df859080fb 0x1a6c1c286cb0006) (w 0x4741eb80490be2 0xc7c44040498092 0x1ed44a04115927e 0x28e410e86f504a2)))) (q (q (q (w 0x1d142ce81bf083e 0x16ac2d384fd03d2 0x3e42d085a902a6 0x51a08ec37d114a) (w 0xd141ec412388b2 0x3ac01980510253 0x4ae09188a50b56 0x4b60e489f9164d)) (q (w 0x2a40a780a504c9 0xc1c03980df104e 0x143c0888147025a 0xf4c07580330b4a) (w 0x4742ce81230256 0xdf40a984b301f2 0x16ac06a85a7114a 0x2961be88a5099e))) (q (q (w 0x143a054c09900a1 0x29427280d5822e 0x2a605485aa814b 0x2292052c1230149) (w 0x4a42d540df81d6 0x3a2054c8a50152 0x2a41e88ae304b2 0x11c114830700e6)) (q (w 0x16a41be80df0a1e 0x294452859d0b56 0x1c40a840738246 0x229403983870002) (w 0x1dbc01b40a586fa 0x1aac4cf83068153 0x84c31b84b3025a 0x5c26b80710d62))))) (q (q (q (q (w 0x19ec267850f0222 0x1cc452837d014a 0x4642b780b080e7 0x1ce452837d00e6) (w 0x7e414b823f0ff5 0x8a4183825901d2 0x1c431b850f008e 0x1cc452837d01be)) (q (w 0x1c609180a50d2a 0x1ce116881f11a9 0x1a54331876f0d46 0x3ea052c03b0d42) (w 0x24443cb40df80e2 0x37c07cc22d01d3 0x1b0a06fc0710086 0x1c407c80fb86ae))) (q (q (w 0x3e437c866481f3 0xda206fc03b01be 0xda42f540f980e2 0x29428780df0172) (w 0x69c10340a580e2 0x190c019844901bf 0x137c0df80010cb6 0x33c1718034822f)) (q (w 0x11240744035833a 0xdc08b80350066 0x40df850f09ae 0x8ca01ac071014a) (w 0x137c05580330512 0xd4058850f09ae 0x8b4235869c806b 0x143435086950cc6)))) (q (q (q (w 0x3842fb40a58076 0x11ac03640ab8ce2 0x294055850d045a 0x2ae01a803b00e2) (w 0x3a601d80430a91 0xde4264840d0ddd 0x8b4233830702da 0x17ac35783cd0172)) (q (w 0x1c405280e90156 0x45400040a5806a 0x1d3c0388035014a 0x43c10940ab806a) (w 0xc1c3ed864f0f22 0x18dc595822708ce 0x40df80ab0d5e 0x18aa052c035014a))) (q (q (w 0xd601a80a50146 0x482052c00702ed 0xd240ff40ab858a 0x8b44668797093a) (w 0x4760818710822f 0x5e2091c07101dd 0x704101810302e2 0x1c32094c15104c2)) (q (w 0x29142e480f3131e 0x7040388073006e 0xec331803502a2 0x1f9411040738246) (w 0x4ae11688cd0692 0x4be03880431462 0x8b4097838d0325 0x1c401a812300e6)))))) (q (q (q (q (q (w 0x17cc25a85ee827f 0x48c039812f027e 0xec038860b006a 0xd40918073025e) (w 0x704038801a80e7 0xd4039850f002a 0x2c8c094877a8037 0x6c074821f01c2)) (q (w 0x2464161401b806a 0x8f441981830e5e 0x19ec08180a50442 0x2961bc869480e7) (w 0x11c416480730d4d 0x1144668349014a 0x17ac05c81170a1e 0x1abc34a803500e2))) (q (q (w 0x18ac01d801b0cca 0x6e01d80b10036 0x18ba039c1030f75 0x8ac03940a584ee) (w 0x1c400d836681c3 0x24fc19b86d081d3 0x4ac36d81928207 0x28c456f411780e2)) (q (w 0xd40388103022e 0x40e00d81bf0002 0x1dda070c22701c1 0x2fc3bb411793c6) (w 0x1c407780e10896 0x6c01a81bf0002 0xd7428740bf81d2 0x143c045836c8247)))) (q (q (q (w 0x3a405f8123044e 0x78a045c01b0002 0x38407740bf839e 0x6fc000803500e2) (w 0x45a070c0e90036 0x4dc33440ef8066 0xb944a385ce822f 0x455e862503ae)) (q (w 0x3bc01b8227022e 0x40c07080fb0002 0x6c0df800100e2 0x1dda070c0e90116) (w 0xd40708a3105ce 0x386074801b0002 0xcc0eb84491139 0x4287810d002a))) (q (q (w 0x143c118801481df 0x3a4045801b01de 0x1a4287408b81c2 0x38404585f7044e) (w 0x22e00d81bf01d2 0x40458115043d 0x22e03880350036 0x1e4c0a683f70d4d)) (q (w 0x143c11381810992 0x1bfc03940e18d5e 0x89c0708b2b079a 0x22c35786370bd6) (w 0x401a8071037e 0x324017401b8036 0x16e405880d30a1e 0x4c409380a30232))))) (q (q (q (q (w 0x114544402f8036 0xfc06980c90282 0x6c01781190162 0xbe038807a8037) (w 0x8601080358b56 0x82022c3570b59 0x16c1bb40218036 0xd600d803480b7)) (q (w 0x8600d80210b49 0xd408c80c9007d 0x2c6c28740358042 0x167401d85a100e7) (w 0xce40a0857880f7 0x72c4a383db0b36 0x1ee2db85b500f6 0x5040e588d10b61))) (q (q (w 0x16ac03d803f01a6 0xd401085a900e2 0x1c402b401b8036 0x3ac00d40218d2a) (w 0x1c401e8158806b 0x19a02bc0b90036 0x15c01040118022 0xf409b86a680af)) (q (w 0x8400d807100ae 0x24082403d8152 0x112c343841b0812 0x241c0be801b00e2) (w 0xb141d88321063a 0x206c49f844b0692 0x2e4038837706f2 0x37a02bc01b0222)))) (q (q (q (w 0x15c10986370446 0xf401a84e50a1e 0x2a403880210172 0x8040d683068043) (w 0x5540638a9f030e 0x8e409a801f042e 0x40a881c10036 0x254400440358042)) (q (w 0x8d41318133018e 0x52c09a804b060e 0x8e42878047002e 0x59201ec0210036) (w 0x1c4065404b8836 0x143c023801b0096 0x15e01080350036 0x18dc03dc7330d4d))) (q (q (w 0x143c023804b00ae 0x6c01a803d0042 0x1164036402180e2 0x14ea010c0210a1a) (w 0x3e42f540358096 0x153400640218042 0x23ec1d98333012e 0x82006c3d707b6)) (q (w 0xcc07540218162 0x84054803d8036 0x12e025804680db 0x1b600d806d0a1e) (w 0x4038805715bd 0x84036803b037e 0x18dc03d85ea80af 0x4038806d00ae))))))) (q (q (q (q (q (q (w 0x6ca02bc0210076 0x119c1358307039a 0x1c429d81fb0066 0xd401080570036) (w 0x15a036c0570036 0xfa02bc06d077a 0x15c010801b00b2 0xfe025801a8043)) (q (w 0x16ac0288021005d 0xf406a402f8042 0x168458d8021005e 0x6c04c803b0b52) (w 0x1c42d5802f0b3a 0xfc039403d8042 0x16742d485a100e2 0xbc00d80990076))) (q (q (w 0x11401085ab007a 0x1c4017803b037e 0x200dc0210b52 0x143c120800500c2) (w 0xa010c01b0006 0xbe002801b00c2 0x3d407b816f0025 0x42c00e802b0ac2)) (q (w 0xbc3a5810e807b 0x904002801b0006 0x8401e83850cca 0xc28780050482) (w 0xbc0a840218036 0x112c119403d8002 0x6c001802f023e 0x16c0f9402f89be)))) (q (q (q (w 0x25201fc19d088a 0x27d4022c10f0896 0x29201fc005007e 0xfc060819d008a) (w 0x193a01fc4d7000a 0x116332874b021e 0x6c001802f007e 0xf426f80050042)) (q (w 0x2ac1bc402f8a1e 0x6c4a48737016a 0x1426f81a50e16 0xfc03f810e807f) (w 0xf401785e3019e 0xc010850f000a 0x72459640218036 0x5c26b810b006e))) (q (q (w 0xc010850f0222 0x84400d40218036 0xf60e78138805f 0x137c01b8aed016d) (w 0xae4287800509ae 0x8600d80030042 0xf201fc4590871 0xbc01f879502da)) (q (w 0x84315801b0006 0x201ec087005f 0x2c0c38b403f811e 0x1b42025c03f0ce2) (w 0xbc000838508b2 0x304010804b0042 0x12e0178001007a 0x2cac08787db0c9d))))) (q (q (q (q (w 0x30402586650e96 0xc0178001007a 0x2bd2017c0210036 0x6c11d816d003e) (w 0xf6465801a803f 0xdf458d404b817a 0x7c000804b007a 0xf61be803c803f)) (q (w 0x8400d801f0005 0x1d3c010862b005e 0xa2c4a4401f8042 0x8dc57a402f8036) (w 0x2cc355404b8036 0x7e00f802108b2 0x12a010c02f0001 0x1e42b0402f82be))) (q (q (w 0x63c05789490c12 0xbe273801b005e 0x12e32981b10b05 0xeb4143806b04ad) (w 0x12c028c18f13ee 0x139c010802f03b2 0x30c4a4404b83b2 0x314008801b0026)) (q (w 0x257a02bc4e70036 0x15240c28385007e 0x91426f80570a1e 0x76427380210096) (w 0x8600d8003003e 0xc327802f00a1 0xf340ec88dd0036 0x214a010c01f0042)))) (q (q (q (w 0x282017c65302d6 0x2bc4a483ad14fe 0x139c00d810b13ee 0x76400d8003005e) (w 0x196c1d48268805f 0xe14225805c807f 0x27dc1d6802b04ae 0x6c001803f031e)) (q (w 0x84017800103b2 0xc0178045003e 0x2374010801f0036 0x35a010c01f077a) (w 0x42015c5810336 0x2a442b8400b8016 0x86c01040098012 0x238c0964011803e))) (q (q (w 0x63c06689b71252 0x139c010800b0022 0x7c0ec801b0006 0x2c067850e8017) (w 0x2712008c01f077a 0x2c00889f705e6 0x7c0ec801b0006 0x1400f824a8017)) (q (w 0x2bb415c400b8016 0x135c26f8037016e 0x2c00d8003000a 0x118c27640118a1e) (w 0x2e005801f0022 0x7c00583cd0021 0x1bd4230826a8017 0x2ec14f821d010e)))))) (q (q (q (q (q (w 0x6c04681d10286 0x46005803b0002 0x4200fcb150035 0x9fc005801f155a) (w 0x55a008c00b0036 0x6c0018011000a 0x464de801a800b 0x2c58a8021805a)) (q (w 0xa017c01b0006 0x92a01fc01b04fe 0x76401d801100a2 0xdc26b801b0006) (w 0x2c002802f0066 0x7843b4850e800b 0xdc53e81cd09ae 0x6c001802f0066))) (q (q (w 0x172a002c0050016 0xd1a005c74b0112 0x58c0e78a91040a 0xbe00d8003000a) (w 0x14ca022c01b011a 0x1ac04e404b8e2e 0xf2428240518a76 0xdc025828480af)) (q (w 0xb4415e845100ae 0x49409d81bb0242 0x2a9c0688317040a 0x14021823710b6) (w 0x6c001816302a2 0x1408e4043805e 0x12e00d800302c6 0xebc15e814911cd)))) (q (q (q (w 0x1c078805505a2 0xf2402889690372 0xbc1878043000a 0xd1c0908711008a) (w 0x6c00181630096 0x1e025853b00fa 0xdf402787951385 0x15fc465820f058a)) (q (w 0x1c0b382430836 0xc002802f061e 0x19a003c1510036 0x6c00181cf08ee) (w 0x10e0d88596805f 0xc3c09281af03e9 0x1a9c475858a808b 0xbc09280450bd6))) (q (q (w 0x252442d80c3077a 0x1c0a8801b0006 0x660608018805f 0x116003804502a1) (w 0x1d2c2c581a10d55 0xbc02286650bd6 0x10cc05383ae808b 0x13e00281a303fa)) (q (w 0x26c04f82e90109 0x140d1801b075e 0x209a028c8f70762 0x18c15c805105e6) (w 0x142c02789e7036a 0x4c00488f70762 0x2a4412681cf08ee 0xae400d8003008a))))) (q (q (q (q (w 0x13e0178281000a 0x13c327800b0bd5 0x2e0178005009a 0x2440ba830b01c9) (w 0x7944138063036e 0xe400181cf000a 0xe6179801b027a 0x1427f843101b1)) (q (w 0x13401c8008809b 0x4f408981a3075e 0x11dc00980ed015a 0x2a44002824d039e) (w 0xf2400d8003008a 0x1274037800b005e 0x44c1d7804d00ae 0xf2409e80ed015a))) (q (q (w 0x11dc00981a30016 0xc02281cf1522 0xbc12680070036 0x6144314009800a) (w 0x2cd41ac400b8cb6 0x2c1c281070a1e 0x2102005c03702a2 0x2c4f18671070a)) (q (w 0x54400280190082 0x2e004802f000e 0x17dc17383850019 0x14005821f0bda) (w 0x2401b800702a2 0x2dc06d81008017 0x2401b80070016 0x86c00380090576)))) (q (q (q (w 0x1c1258009800e 0xd7459a818a8017 0x8bc1e581510a1e 0x1c004801b0006) (w 0x1c00483cb0506 0x62c1948196801b 0x240a8800b06ba 0x143a005c00d000e)) (q (w 0x241e5800b06da 0x241e58283000e 0x5c125400b800e 0x1e00580070012) (w 0x8d2004c00500c9 0x12dc4ea80090186 0x6c00180050382 0x14049850e8013))) (q (q (w 0x2e003801b0006 0x55428482530371 0x75c2df820b0762 0x55409d8710801b) (w 0x2fc2cb820b001a 0xe14347801d021a 0x6c00180050e8e 0x540eb80090002)) (q (w 0x27ac2c040138096 0xa9c1bc40178c86 0x165c006820b0276 0x75c002801d021a) (w 0x26641eb400d802a 0x4ec2c28a110522 0x1eea00cc005002a 0xdc00c8379058a)))))))) (q (q (q (q (q (w 0x16442c28a1109b2 0xc00b800d13d6 0x12c00480010036 0x36003800b0026) (w 0x18cc05f80771071 0x1a3c00e80be8027 0x1dc03a8108802f 0x1eea00cc005017e)) (q (w 0x6415882ab0fa2 0x6c001800d0026 0x2c00a81c50012 0x3600380050096) (w 0x3043a3801304e1 0x2c00a81c5001a 0x400d8003000a 0x2e003804b0012))) (q (q (w 0x3600a801903e9 0xc00585e704de 0x12c00480010036 0x2b6c02f400b800e) (w 0x1abc59586370e96 0x24002804b0016 0x1407f400b800e 0xd200ec01b0006)) (q (w 0x74023850f000a 0x2e00380050016 0x760048b350001 0x143c00980f50049) (w 0x6c0018005031e 0x431d802b08c6 0x1e040f340138012 0x4c1f081cf1522)))) (q (q (q (w 0xc002863b0056 0x1c00480010036 0x10c36140138016 0x27ac00e858e804b) (w 0x760048001004a 0x5c12d880d004d 0x143c00e8019017e 0x14085818f077a)) (q (w 0x304005801b0006 0x1c00480010026 0x27ac59a858e803b 0x9600080c1004a) (w 0x5c00c8b350cfd 0xf2c2878015004a 0xc00980c1003a 0x2400580010036))) (q (q (w 0x43c0014015800e 0x1fc137800d0036 0xc00a85e70bc6 0x1c00480010036) (w 0x143c0878068801b 0x18dc3a583cd15b6 0x6c001800d0cca 0x3600380090016)) (q (w 0x141de825502b1 0x304006800b0036 0x1c00480010026 0x561e582188027) (w 0x4c10f825506d1 0x4e00680050036 0x2104088837d0451 0x18dc1e682c90a1e))))) (q (q (q (q (w 0x3400985eb0d4e 0x400d80030016 0x39a004c0070012 0xdc131849d01fa) (w 0x46c29d81a301c6 0x42402982470a7a 0x1d744bc827513be 0x58c0e78a910f02)) (q (w 0x3cc007830f0046 0x1c00280090572 0x20a005c01b0006 0x42401481a307c2) (w 0x73c548878104ea 0xc3c00780f30016 0x1400380090572 0x84003c01b0006))) (q (q (w 0x2e00880068013 0x7c004803312a6 0xec000801b0006 0x12c0184001800e) (w 0x1c00d80030002 0xc401e83be8003 0x2ec016803301fe 0xc002801f0002)) (q (w 0x6a000c0070036 0x2600480070102 0x3740a288ef120d 0x5844a2807909ce) (w 0x67c0e6875d13b2 0x1c0198005031e 0x24005801b0006 0x1241e588b68017)))) (q (q (w 0x140f8800b0062 0xdc00d80030002 0x3600380090066 0x6c001810b0015) (w 0x400680150012 0x3803f000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h39 h59 h64 h84 h86 h90 h95 h109 h111 h120 h123 h125 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1311 u154 154),Z2624,Z3990⟩,⟨(R Z377 u136 136),(R (R Z1547 u86 86) u90 90),Z2919,Z4093⟩,⟨Z701,(R u34 Z1910 34),Z3222,Z701⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2226,Z3901,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z117 65),Z1398,(R (R Z2694 u114 114) u120 120),Z4028⟩,⟨(R u65 Z446 65),Z1659,Z2968,(R Z4122 u107 107)⟩,⟨Z781,(R u39 Z1965 39),Z3493,Z781⟩,⟨(R u18 Z1093 18),(R u111 (R u109 Z2304 109) 111),Z3923,(R u18 Z1093 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1439,Z2753,Z4047⟩,⟨Z531,(R u98 Z1739 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4155⟩,⟨Z817,Z2031,Z3639,Z817⟩,⟨Z1190,(R u109 Z2361 109),Z3945,Z1190⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1499 u95 95) u125 125),(R u63 Z2821 63),Z4066⟩,⟨Z615,(R u98 Z1826 98),(R u63 Z3139 63),Z615⟩,⟨(R u84 Z949 84),(R u34 Z2131 34),Z3813,(R u84 Z949 84)⟩,⟨Z1254,Z2511,(R Z3965 u79 79),Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2645 u119 119) u123 123),(R Z4009 u120 120)⟩,⟨Z400,Z1606,(R (R Z2934 u59 59) u185 185),Z4097⟩,⟨Z710,(R u34 Z1923 34),(R (R Z3226 u125 125) u128 128),Z710⟩,⟨Z1025,Z2231,(R Z3907 u107 107),Z1025⟩⟩,⟨⟨(R u65 Z127 65),Z1406,Z2709,Z4032⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),Z2990,(R Z4136 u112 112)⟩,⟨Z785,(R (R (R u39 Z1984 39) u47 47) u167 167),Z3500,Z785⟩,⟨(R (R Z1153 u31 31) u151 151),(R u111 (R u109 Z2313 109) 111),(R Z3929 u107 107),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z226 65),Z1456,Z2776,Z4051⟩,⟨(R (R Z564 u79 79) u107 107),(R u39 Z1763 39),(R (R (R Z3096 u59 59) u64 64) u188 188),Z4159⟩,⟨(R (R Z827 u79 79) u112 112),Z2064,Z3665,(R (R Z827 u79 79) u112 112)⟩,⟨Z1197,(R u109 Z2365 109),(R Z3950 u107 107),Z1197⟩⟩,⟨⟨(R u39 Z310 39),Z1503,Z2863,Z4073⟩,⟨Z621,(R u98 Z1836 98),Z3185,Z621⟩,⟨(R u84 Z953 84),(R u98 Z2154 98),Z3843,(R u84 Z953 84)⟩,⟨Z1277,(R (R Z2538 u81 81) u114 114),(R (R Z3970 u79 79) u107 107),Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1375,Z2653,Z4017⟩,⟨Z404,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2948,Z4101⟩,⟨Z719,(R u98 Z1942 98),Z3317,Z719⟩,⟨Z1065,Z2242,Z3913,Z1065⟩⟩,⟨⟨Z139,(R u84 Z1425 84),Z2732,Z4036⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 (R u65 Z1695 65) 98),Z2997,(R Z4140 u112 112)⟩,⟨Z790,(R u39 Z2015 39),Z3582,Z790⟩,⟨(R Z1176 u95 95),Z2329,(R Z3936 u120 120),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1470 u31 31) u157 157),(R (R (R Z2802 u86 86) u114 114) u120 120),Z4057⟩,⟨Z596,(R (R Z1794 u103 103) u107 107),(R (R Z3119 u123 123) u128 128),(R Z4163 u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2096 109),Z3706,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1216,Z2446,Z3956,Z1216⟩⟩,⟨⟨(R u39 Z318 39),Z1514,(R (R Z2880 u64 64) u184 184),Z4077⟩,⟨(R u109 Z653 109),Z1850,Z3196,(R u109 Z653 109)⟩,⟨Z963,(R u98 Z2161 98),Z3854,Z963⟩,⟨(R (R Z1285 u81 81) u90 90),(R u34 (R u18 Z2560 18) 34),(R Z3976 u79 79),(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1392 u95 95) u123 123),Z2681,Z4021⟩,⟨(R u1 Z426 1),(R (R Z1654 u95 95) u128 128),(R (R Z2961 u123 123) u125 125),(R Z4118 u107 107)⟩,⟨Z777,(R u98 Z1950 98),Z3328,Z777⟩,⟨(R (R Z1072 u81 81) u86 86),Z2269,Z3917,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1429 84),(R (R Z2747 u119 119) u125 125),Z4042⟩,⟨Z519,(R u98 Z1731 98),(R (R Z3017 u90 90) u114 114),Z4149⟩,⟨Z796,(R u39 Z2020 39),Z3632,Z796⟩,⟨(R (R Z1181 u95 95) u119 119),Z2344,(R Z3940 u79 79),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z275,Z1490,(R u63 (R u39 Z2814 39) 63),Z4062⟩,⟨Z610,(R u34 Z1801 34),(R u63 Z3126 63),Z4167⟩,⟨Z936,(R u34 Z2119 34),Z3756,Z936⟩,⟨Z1236,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3960,Z1236⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1529,(R (R Z2884 u64 64) u184 184),(R Z4085 u112 112)⟩,⟨(R Z665 u79 79),(R u109 Z1887 109),(R (R Z3201 u64 64) u190 190),(R Z665 u79 79)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3895,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u18 Z1297 18),(R (R Z2615 u59 59) u179 179),(R Z3980 u79 79),(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1341,(R (R Z2641 u119 119) u123 123),(R Z3995 u107 107)⟩,⟨(R Z378 u136 136),(R (R Z1548 u86 86) u90 90),Z2922,Z4094⟩,⟨Z702,(R u34 Z1916 34),Z3223,Z702⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2228,Z3902,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z118 65),Z1400,Z2700,Z4029⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),Z2977,(R Z4123 u107 107)⟩,⟨Z782,(R (R (R u39 Z1979 39) u47 47) u167 167),Z3495,Z782⟩,⟨(R u18 Z1094 18),(R u111 (R u109 Z2306 109) 111),Z3924,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u84 Z1440 84),Z2755,Z4048⟩,⟨Z541,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R (R Z3093 u59 59) u64 64) u188 188),Z4156⟩,⟨Z820,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3641,Z820⟩,⟨Z1191,(R u109 Z2362 109),Z3946,Z1191⟩⟩,⟨⟨Z300,Z1500,(R u63 (R u39 Z2823 39) 63),(R Z4068 u107 107)⟩,⟨Z616,(R u98 Z1827 98),(R Z3149 u45 45),Z616⟩,⟨(R u84 Z950 84),(R u34 Z2134 34),Z3816,(R u84 Z950 84)⟩,⟨Z1260,Z2513,(R Z3966 u79 79),Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2646 u119 119) u123 123),Z4011⟩,⟨Z401,Z1617,(R (R Z2938 u59 59) u185 185),Z4098⟩,⟨Z713,(R u98 Z1932 98),(R (R Z3227 u125 125) u128 128),Z713⟩,⟨Z1038,Z2233,(R Z3909 u112 112),Z1038⟩⟩,⟨⟨(R u65 Z128 65),Z1407,Z2720,Z4033⟩,⟨Z471,(R u98 (R u65 Z1689 65) 98),Z2991,(R (R Z4137 u112 112) u120 120)⟩,⟨Z786,Z2011,Z3506,Z786⟩,⟨(R (R Z1154 u31 31) u151 151),(R u111 (R u109 Z2315 109) 111),(R Z3931 u112 112),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z227 65),Z1465,Z2778,Z4052⟩,⟨Z565,(R u39 Z1764 39),Z3111,Z4160⟩,⟨(R u18 (R u1 Z833 1) 18),Z2067,Z3670,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1202,Z2374,(R Z3952 u112 112),Z1202⟩⟩,⟨⟨Z314,Z1504,Z2869,Z4074⟩,⟨Z650,(R u98 Z1837 98),Z3186,Z650⟩,⟨Z960,(R u98 Z2157 98),Z3847,Z960⟩,⟨Z1280,(R (R Z2539 u81 81) u114 114),(R (R Z3972 u79 79) u112 112),Z1280⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1381,Z2664,Z4018⟩,⟨Z405,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2958,Z4102⟩,⟨Z720,(R u98 Z1943 98),Z3324,Z720⟩,⟨Z1069,Z2247,(R Z3914 u120 120),Z1069⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1426,Z2733,Z4037⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 Z1720 34),Z3003,Z4143⟩,⟨Z792,(R u39 Z2016 39),Z3585,Z792⟩,⟨(R (R Z1177 u95 95) u119 119),Z2341,Z3937,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1478,(R (R (R Z2805 u86 86) u114 114) u120 120),Z4059⟩,⟨Z598,(R (R Z1798 u103 103) u107 107),(R (R Z3120 u123 123) u128 128),(R Z4164 u120 120)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u109 Z2109 109),Z3726,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u84 Z1225 84),Z2448,(R Z3957 u120 120),(R u84 Z1225 84)⟩⟩,⟨⟨(R u39 Z320 39),Z1515,(R (R Z2881 u64 64) u184 184),Z4078⟩,⟨(R u109 Z654 109),Z1852,(R (R Z3198 u64 64) u190 190),(R u109 Z654 109)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z2163 98),Z3866,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u34 (R u18 Z2561 18) 34),(R (R Z3977 u79 79) u120 120),(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1393 u95 95) u123 123),(R u84 Z2682 84),(R Z4023 u107 107)⟩,⟨(R u65 Z437 65),(R (R Z1655 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),(R Z4119 u107 107)⟩,⟨Z778,Z1955,Z3359,Z778⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2270 u107 107) u112 112),Z3918,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z186 84),Z1430,(R (R Z2748 u119 119) u125 125),Z4044⟩,⟨Z522,(R u98 Z1732 98),Z3071,Z4151⟩,⟨Z797,(R u39 Z2021 39),Z3633,Z797⟩,⟨Z1182,Z2345,Z3941,Z1182⟩⟩,⟨⟨Z282,(R (R Z1495 u95 95) u125 125),(R u63 Z2815 63),Z4063⟩,⟨Z612,(R u34 Z1802 34),(R u63 Z3128 63),Z612⟩,⟨(R Z938 u20 20),(R u34 Z2122 34),Z3774,(R Z938 u20 20)⟩,⟨Z1247,(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z3961 u79 79),Z1247⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1530,(R (R Z2885 u64 64) u184 184),(R Z4086 u112 112)⟩,⟨Z671,(R u109 Z1898 109),(R (R Z3203 u64 64) u190 190),Z671⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3896,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R u18 Z1299 18),(R (R Z2616 u59 59) u179 179),Z3981,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2642 u119 119) u123 123),(R Z3999 u112 112)⟩,⟨Z384,(R (R Z1551 u86 86) u90 90),Z2931,(R Z4095 u120 120)⟩,⟨Z703,(R u34 Z1917 34),(R (R Z3224 u125 125) u128 128),Z703⟩,⟨(R u84 Z1021 84),Z2229,Z3903,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z125 65),Z1401,Z2701,(R Z4030 u120 120)⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),Z2978,(R Z4133 u112 112)⟩,⟨Z783,(R (R (R u39 Z1982 39) u47 47) u167 167),Z3496,Z783⟩,⟨Z1129,(R u109 Z2307 109),Z3925,Z1129⟩⟩,⟨⟨(R u65 Z221 65),Z1447,Z2767,Z4049⟩,⟨Z546,Z1746,(R (R (R Z3094 u59 59) u64 64) u188 188),Z4157⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3644,(R (R Z825 u79 79) u112 112)⟩,⟨Z1192,(R u109 Z2363 109),Z3947,Z1192⟩⟩,⟨⟨Z308,Z1501,(R u63 Z2824 63),(R Z4070 u112 112)⟩,⟨Z617,(R u98 Z1828 98),Z3177,Z617⟩,⟨(R u84 Z951 84),(R u98 Z2145 98),Z3817,(R u84 Z951 84)⟩,⟨Z1273,Z2525,(R Z3967 u79 79),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1369,Z2647,Z4013⟩,⟨Z402,Z1620,Z2946,Z4099⟩,⟨Z714,(R u98 Z1937 98),(R u63 Z3238 63),Z714⟩,⟨Z1063,Z2235,Z3910,Z1063⟩⟩,⟨⟨(R u65 Z129 65),Z1413,(R Z2722 u181 181),Z4034⟩,⟨Z486,(R u98 (R u65 Z1692 65) 98),Z2992,(R Z4138 u112 112)⟩,⟨Z787,(R u39 Z2013 39),Z3553,Z787⟩,⟨(R (R Z1155 u31 31) u151 151),(R u111 (R u109 Z2317 109) 111),Z3934,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1468 u31 31) u157 157),Z2787,(R Z4054 u107 107)⟩,⟨Z594,Z1770,Z3117,Z4161⟩,⟨(R u18 (R u1 Z836 1) 18),Z2080,Z3697,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u84 Z1213 84),Z2375,Z3953,(R u84 Z1213 84)⟩⟩,⟨⟨(R u39 Z315 39),Z1512,Z2875,(R Z4075 u120 120)⟩,⟨(R u109 Z651 109),(R u98 Z1839 98),Z3187,(R u109 Z651 109)⟩,⟨Z961,(R u98 Z2158 98),Z3848,Z961⟩,⟨(R (R Z1282 u81 81) u90 90),(R u34 (R u18 Z2551 18) 34),(R Z3973 u79 79),(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1389 u95 95) u123 123),(R Z2670 u20 20),Z4019⟩,⟨Z406,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R Z2959 u123 123) u125 125),(R (R Z4115 u107 107) u112 112)⟩,⟨Z721,(R u98 Z1944 98),Z3325,Z721⟩,⟨(R (R Z1070 u81 81) u86 86),Z2249,Z3915,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z172,Z1427,Z2736,(R Z4039 u107 107)⟩,⟨Z512,(R u34 (R Z1729 u2 2) 34),(R (R Z3015 u90 90) u114 114),(R Z4145 u120 120)⟩,⟨Z793,(R u39 Z2018 39),Z3602,Z793⟩,⟨(R (R Z1179 u95 95) u119 119),Z2342,Z3938,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1479,(R u63 Z2808 63),Z4060⟩,⟨Z604,Z1799,(R (R Z3122 u123 123) u128 128),Z4165⟩,⟨Z917,(R Z2114 u107 107),Z3745,Z917⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3958,(R (R Z1232 u86 86) u120 120)⟩⟩,⟨⟨Z329,Z1516,(R Z2882 u184 184),(R Z4081 u107 107)⟩,⟨(R u109 Z663 109),(R Z1877 u45 45),(R (R Z3199 u64 64) u190 190),(R u109 Z663 109)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3868,(R u84 (R u82 Z998 82) 84)⟩,⟨(R u18 Z1290 18),Z2594,(R Z3978 u79 79),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1394,(R u84 Z2683 84),(R Z4025 u112 112)⟩,⟨(R u65 Z440 65),(R (R Z1656 u95 95) u128 128),Z2965,(R (R Z4120 u107 107) u120 120)⟩,⟨Z779,(R u39 Z1959 39),Z3488,Z779⟩,⟨(R u18 Z1087 18),(R (R Z2271 u107 107) u112 112),(R Z3919 u79 79),(R u18 Z1087 18)⟩⟩,⟨⟨Z194,(R u84 Z1437 84),(R (R Z2750 u119 119) u125 125),Z4045⟩,⟨Z525,(R u98 Z1735 98),Z3087,Z4153⟩,⟨Z814,Z2025,Z3635,Z814⟩,⟨Z1184,Z2348,Z3943,Z1184⟩⟩,⟨⟨Z288,(R (R Z1496 u95 95) u125 125),(R u63 Z2817 63),Z4064⟩,⟨Z613,(R u34 Z1813 34),(R u63 Z3135 63),Z613⟩,⟨(R Z940 u20 20),(R u34 Z2125 34),Z3794,(R Z940 u20 20)⟩,⟨Z1248,Z2488,(R Z3963 u79 79),Z1248⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1536,Z2912,Z4089⟩,⟨(R Z695 u142 142),(R Z1901 u103 103),Z3220,(R Z695 u142 142)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2223,(R Z3897 u79 79),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R u18 Z1303 18),(R (R Z2619 u59 59) u179 179),Z3983,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2643 u119 119),Z4007⟩,⟨Z393,(R (R Z1552 u86 86) u90 90),(R (R Z2933 u59 59) u185 185),(R Z4096 u120 120)⟩,⟨Z705,(R u34 Z1922 34),(R (R Z3225 u125 125) u128 128),Z705⟩,⟨Z1023,Z2230,Z3905,Z1023⟩⟩,⟨⟨(R u65 Z126 65),Z1404,Z2708,Z4031⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1668 1) 34),Z2989,(R Z4135 u112 112)⟩,⟨Z784,(R (R (R u39 Z1983 39) u47 47) u167 167),Z3498,Z784⟩,⟨(R (R Z1151 u31 31) u151 151),(R u109 Z2309 109),Z3927,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z225 65),Z1454,Z2768,Z4050⟩,⟨(R (R Z560 u79 79) u107 107),(R u39 Z1751 39),(R (R Z3095 u59 59) u188 188),(R Z4158 u120 120)⟩,⟨(R (R Z826 u79 79) u112 112),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3661,(R (R Z826 u79 79) u112 112)⟩,⟨Z1196,(R u109 Z2364 109),Z3948,Z1196⟩⟩,⟨⟨(R u39 Z309 39),Z1502,(R u63 (R u39 Z2826 39) 63),Z4071⟩,⟨Z618,(R u98 Z1829 98),Z3184,Z618⟩,⟨(R u84 Z952 84),(R u98 Z2151 98),Z3823,(R u84 Z952 84)⟩,⟨Z1274,(R (R Z2537 u81 81) u114 114),(R Z3968 u79 79),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1370,Z2652,Z4015⟩,⟨Z403,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2947,Z4100⟩,⟨Z716,(R u98 Z1938 98),(R (R (R u63 (R (R (R Z3247 u31 31) u47 47) u59 59) 63) u64 64) u191 191),Z716⟩,⟨Z1064,Z2240,Z3912,Z1064⟩⟩,⟨⟨(R u65 Z130 65),(R Z1418 u20 20),(R Z2726 u181 181),Z4035⟩,⟨Z498,(R u98 (R u65 Z1694 65) 98),Z2994,(R Z4139 u112 112)⟩,⟨Z789,(R u39 Z2014 39),Z3559,Z789⟩,⟨Z1161,(R (R u109 Z2327 109) u125 125),Z3935,Z1161⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1469 u31 31) u157 157),(R (R (R Z2801 u86 86) u114 114) u120 120),(R Z4056 u112 112)⟩,⟨Z595,Z1782,(R (R Z3118 u123 123) u128 128),(R Z4162 u120 120)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2089 u45 45),Z3703,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u84 Z1214 84),(R Z2381 u112 112),Z3955,(R u84 Z1214 84)⟩⟩,⟨⟨Z317,Z1513,Z2878,Z4076⟩,⟨Z652,(R u98 Z1840 98),Z3194,Z652⟩,⟨Z962,(R u98 Z2160 98),Z3849,Z962⟩,⟨(R (R Z1283 u81 81) u90 90),(R u34 (R u18 Z2557 18) 34),(R Z3975 u79 79),(R (R Z1283 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1390 u95 95) u123 123),(R Z2671 u20 20),Z4020⟩,⟨(R u1 Z421 1),Z1644,(R (R Z2960 u123 123) u125 125),(R Z4116 u107 107)⟩,⟨Z722,(R u98 Z1948 98),Z3327,Z722⟩,⟨(R (R Z1071 u81 81) u86 86),Z2265,Z3916,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z175 84),(R u84 Z1428 84),Z2745,(R Z4041 u112 112)⟩,⟨Z518,(R u98 Z1730 98),(R (R Z3016 u90 90) u114 114),Z4147⟩,⟨Z795,(R u39 Z2019 39),Z3613,Z795⟩,⟨(R (R Z1180 u95 95) u119 119),Z2343,Z3939,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z244,Z1481,(R u63 Z2811 63),(R Z4061 u120 120)⟩,⟨Z606,(R u34 Z1800 34),(R u63 Z3125 63),Z4166⟩,⟨Z935,Z2117,Z3747,Z935⟩,⟨Z1235,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3959,Z1235⟩⟩,⟨⟨Z332,Z1525,(R (R Z2883 u64 64) u184 184),(R Z4082 u107 107)⟩,⟨(R u109 Z664 109),(R u109 Z1886 109),(R (R Z3200 u64 64) u190 190),(R u109 Z664 109)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3871,(R u84 (R u82 Z999 82) 84)⟩,⟨(R u18 Z1293 18),Z2604,(R Z3979 u79 79),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1395,(R u84 Z2693 84),Z4026⟩,⟨(R u65 Z443 65),(R (R Z1657 u95 95) u128 128),Z2966,(R Z4121 u107 107)⟩,⟨Z780,(R u39 Z1964 39),Z3489,Z780⟩,⟨(R u18 Z1089 18),(R u111 (R u109 Z2303 109) 111),Z3922,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z200 1),(R u84 Z1438 84),(R (R Z2752 u119 119) u125 125),(R Z4046 u120 120)⟩,⟨Z530,(R u98 Z1736 98),Z3091,(R Z4154 u120 120)⟩,⟨Z815,Z2028,Z3637,Z815⟩,⟨Z1186,(R Z2354 u45 45),Z3944,Z1186⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1497 u95 95) u125 125),(R u63 (R u39 Z2820 39) 63),Z4065⟩,⟨Z614,(R u34 Z1814 34),(R u63 Z3137 63),Z614⟩,⟨(R u84 Z948 84),(R u34 Z2128 34),Z3799,(R u84 Z948 84)⟩,⟨Z1251,Z2499,(R Z3964 u79 79),Z1251⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1542,Z2918,Z4092⟩,⟨Z700,Z1905,Z3221,Z700⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2224,Z3900,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u18 Z1306 18),(R (R Z2620 u59 59) u179 179),Z3985,(R u18 Z1306 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
