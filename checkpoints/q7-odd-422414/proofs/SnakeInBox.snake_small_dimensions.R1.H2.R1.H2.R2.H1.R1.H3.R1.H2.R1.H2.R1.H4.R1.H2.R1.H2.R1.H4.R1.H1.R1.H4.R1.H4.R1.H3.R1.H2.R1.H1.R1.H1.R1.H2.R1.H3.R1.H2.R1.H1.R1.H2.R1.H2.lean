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
private def s2082668 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 30790016974870) (lf 127558852821190) (lf 105565330604086)) (node (lf 114909770817677) (lf 105565801365660) (lf 2007157) (lf 133056342933606)) (node (lf 103914386186389) (lf 1053954476615417994) (lf 3326245) (lf 103914386186389)) (node (lf 1400875) (lf 66526426882121) (lf 10201251864) (lf 1400875))) (node (node (lf 13355835527) (lf 35737953542169) (lf 1908937) (lf 12483076154)) (node (lf 14161436819) (lf 1597507) (lf 66528238960696) (lf 14161436819)) (node (lf 53328528793625) (lf 8707854109071898132620) (lf 3277139) (lf 53328528793625)) (node (lf 1433647) (lf 14832787659) (lf 10469769244) (lf 1433647))) (node (node (lf 10403045515) (lf 67624059232299) (lf 16980484331) (lf 704579)) (node (lf 83573018345606) (lf 116561924391106) (lf 8255266875) (lf 83573018345606)) (node (lf 88521156264080) (lf 1728595) (lf 3309941) (lf 88521156264080)) (node (lf 12953460911) (lf 14832738461) (lf 827422) (lf 12953460911))) (node (node (lf 25840603750411) (lf 1548349) (lf 15570960560) (lf 15435874390)) (node (lf 7969822190145161560200) (lf 15638012103) (lf 139104597410012) (lf 7969822190145161560200)) (node (lf 15503646887) (lf 14832836821) (lf 13087408144) (lf 15503646887)) (node (lf 133603213631667) (lf 133056343859394) (lf 16643981347) (lf 133603213631667)))) (node (node (node (lf 1204363) (lf 101717107859607) (lf 127008761233574) (lf 12214599734)) (node (lf 7674638256168252850312) (lf 1581121) (lf 112434528969722038816768052) (lf 136355146301546)) (node (lf 8117288054694580748428) (lf 7315529805) (lf 3211577) (lf 8117288054694580748428)) (node (lf 58827026554891) (lf 66526963769417) (lf 133051108442136) (lf 58827026554891))) (node (node (lf 1188989885655097350) (lf 12953526455) (lf 4501501009324950700074) (lf 136351925076026)) (node (lf 116558702747794) (lf 811075) (lf 136905641238745) (lf 116558702747794)) (node (lf 35736342732825) (lf 60478508843022) (lf 3293533) (lf 35736342732825)) (node (lf 495421800352890894) (lf 1663131) (lf 133051376877596) (lf 495421800352890894))) (node (node (lf 13624500363) (lf 270248416591036442) (lf 138554371817676) (lf 1597541)) (node (lf 119307280507029) (lf 6912794631) (lf 68727732084797) (lf 119307280507029)) (node (lf 352291) (lf 16309199059) (lf 3219847) (lf 352291)) (node (lf 12953460911) (lf 1135028616360984732) (lf 16643981342) (lf 12953460911))) (node (node (lf 96216999387271) (lf 68723839311931) (lf 67627817787443) (lf 16912449622)) (node (lf 10537361555) (lf 14027399305) (lf 1007727) (lf 10537361555)) (node (lf 127005338427527) (lf 14832803989) (lf 126453501706256) (lf 127005338427527)) (node (lf 133053390700723) (lf 893029) (lf 105564793733166) (lf 133053390700723)))) (node (node (node (lf 4764803079) (lf 101167352037526) (lf 16712016103) (lf 133053121708086)) (node (lf 5570224147) (lf 35738154893344) (lf 139104664576213) (lf 138555109113976)) (node (lf 8117414157133615890572) (lf 15906480331) (lf 3178821) (lf 8117414157133615890572)) (node (lf 129205167022219) (lf 103972048137830297449857048) (lf 10469269532) (lf 129205167022219))) (node (node (lf 1138699) (lf 16711622839) (lf 130307900137643) (lf 12885606464)) (node (lf 47832447000599) (lf 1859779) (lf 136905574121656) (lf 47832447000599)) (node (lf 53330676293661) (lf 6510223437) (lf 3342691) (lf 53330676293661)) (node (lf 96768768688270) (lf 53332555767837) (lf 11677319198) (lf 96768768688270))) (node (node (lf 112710479126669) (lf 103916399648939) (lf 909415) (lf 16241279043)) (node (lf 119307817394325) (lf 5436416071) (lf 563017031416119356) (lf 119307817394325)) (node (lf 1368103) (lf 5973385299) (lf 85771570872336) (lf 1368103)) (node (lf 1450129) (lf 53332488618016) (lf 12482723875) (lf 1450129))) (node (node (lf 44533509398541) (lf 35738221912093) (lf 134706483716307) (lf 16241279072)) (node (lf 12550627475) (lf 1663051) (lf 3285391) (lf 12550627475)) (node (lf 1368201) (lf 48384350666774) (lf 138548129792016) (lf 1368201)) (node (lf 4094074931) (lf 57731273252903) (lf 11677728814) (lf 4094074931)))) (node (node (node (lf 11208302727) (lf 66524279136309) (lf 16712016103) (lf 12482797626)) (node (lf 12013723795) (lf 106115490054320) (lf 138555110105300) (lf 12013723795)) (node (lf 35736342749213) (lf 14027432077) (lf 3293509) (lf 35736342749213)) (node (lf 4094042157) (lf 119311240331416) (lf 105563585773596) (lf 4094042157))) (node (node (lf 9597722763) (lf 136902151184537) (lf 129758144315562) (lf 128655746220096)) (node (lf 47830836371463) (lf 1745091) (lf 8389615723) (lf 47830836371463)) (node (lf 88521223381137) (lf 6510223377) (lf 3309933) (lf 88521223381137)) (node (lf 35737416622125) (lf 12839492372788570325020) (lf 548894) (lf 35737416622125))) (node (node (lf 1140973575) (lf 103366643826858) (lf 15906709681) (lf 16912449603)) (node (lf 7969714099905612644488) (lf 7047159881) (lf 139104664527069) (lf 7969714099905612644488)) (node (lf 12282355879) (lf 6241820693) (lf 100065222246416) (lf 12282355879)) (node (lf 32439284424723) (lf 106994141352965631956762658) (lf 786467) (lf 32439284424723))) (node (node (lf 79724190736521) (lf 106115557187741) (lf 134156727894226) (lf 16241279077)) (node (lf 2213753419977885646860) (lf 15772262603) (lf 3178789) (lf 2213753419977885646860)) (node (lf 1908913) (lf 66526426882133) (lf 100065759117336) (lf 1908913)) (node (lf 4094074901) (lf 495452590436827174) (lf 133052584837166) (lf 4094074901))))) (node (node (node (node (lf 1138823) (lf 30790016876566) (lf 127558852821158) (lf 12214362166)) (node (lf 6493974569610265067656) (lf 138551351550138) (lf 68727597867123) (lf 136354877866086)) (node (lf 121508719763613) (lf 1679437) (lf 3211559) (lf 121508719763613)) (node (lf 32438747504683) (lf 66526426882073) (lf 10201333784) (lf 32438747504683))) (node (node (lf 11208417415) (lf 66524816023605) (lf 16712016073) (lf 126456320278586)) (node (lf 46731190542357) (lf 581699) (lf 66528238829624) (lf 46731190542357)) (node (lf 35736342749201) (lf 5436432455) (lf 3342675) (lf 35736342749201)) (node (lf 495422350444281894) (lf 14832787611) (lf 10469810204) (lf 495422350444281894))) (node (node (lf 11476787339) (lf 67624059232283) (lf 15906726093) (lf 1597526)) (node (lf 100065692762246) (lf 1630279) (lf 13946297033705831350330) (lf 100065692762246)) (node (lf 105563922071704) (lf 63227757764691) (lf 3342709) (lf 105563922071704)) (node (lf 11879702673) (lf 16980353181) (lf 15435874334) (lf 11879702673))) (node (node (lf 25840603750407) (lf 35738222026805) (lf 129757943038128) (lf 15704342614)) (node (lf 1269787) (lf 13490512009) (lf 139104597409980) (lf 1269787)) (node (lf 15503515783) (lf 16443449557) (lf 9664380944) (lf 15503515783)) (node (lf 133602945163411) (lf 133056612294850) (lf 16912449571) (lf 133602945163411)))) (node (node (node (lf 1597579) (lf 100617327796375) (lf 1908841) (lf 12214640694)) (node (lf 7674638256168252833928) (lf 35738222010417) (lf 112434676543674628493180980) (lf 138554169589866)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 3277113) (lf 8117414157133615939732)) (node (lf 102816082649227) (lf 53332287234073) (lf 136349643374616) (lf 102816082649227))) (node (node (lf 84122371432583) (lf 106115288719513) (lf 4058770143806306730026) (lf 138550948364346)) (node (lf 1237015) (lf 1630403) (lf 136905641238713) (lf 1237015)) (node (lf 53328528777241) (lf 60478508810254) (lf 3318163) (lf 53328528777241)) (node (lf 96218744414351) (lf 120960373571738) (lf 136349911810076) (lf 96218744414351))) (node (node (lf 7453250302387237781643) (lf 549472143847866410) (lf 7449960551) (lf 15436636262)) (node (lf 88520954929289) (lf 127007083520135) (lf 68727731888189) (lf 88520954929289)) (node (lf 417827) (lf 16309182611) (lf 3277179) (lf 417827)) (node (lf 11879702673) (lf 53332555800657) (lf 16912449566) (lf 11879702673))) (node (node (lf 79174434898054) (lf 68723570860061) (lf 64329148424243) (lf 827488)) (node (lf 102814874558603) (lf 15638143177) (lf 999534) (lf 102814874558603)) (node (lf 127005875298439) (lf 16443416725) (lf 128652524994576) (lf 127005875298439)) (node (lf 133053122240658) (lf 958565) (lf 11677491246) (lf 133053122240658)))) (node (node (node (lf 4765048839) (lf 100617260679318) (lf 15638257865) (lf 136351656640566)) (node (lf 5570453523) (lf 35738154827808) (lf 139104933028053) (lf 5570453523)) (node (lf 1318945) (lf 13758980237) (lf 3195205) (lf 1318945)) (node (lf 102266259726474) (lf 136903762026649) (lf 95667980976156) (lf 102266259726474))) (node (node (lf 1812045835) (lf 136901614297241) (lf 129207851638955) (lf 12885688384)) (node (lf 30238650327059) (lf 11953940565911115726914) (lf 136905573990584) (lf 30238650327059)) (node (lf 53328528744465) (lf 5436448785) (lf 3211625) (lf 53328528744465)) (node (lf 96768768655502) (lf 68725987057741) (lf 12214255646) (lf 96768768655502))) (node (node (lf 112159850864778) (lf 103916399648923) (lf 7449927727) (lf 16241942642)) (node (lf 119307280490633) (lf 5973286983) (lf 563017031415988284) (lf 119307280490633)) (node (lf 56628540203047) (lf 6241820755) (lf 9663922192) (lf 56628540203047)) (node (lf 12953460881) (lf 53332220182560) (lf 12885426211) (lf 12953460881))) (node (node (lf 2951623176328392572936) (lf 68723839311917) (lf 134706483716275) (lf 16643981408)) (node (lf 12550627467) (lf 7181279307) (lf 3326211) (lf 12550627467)) (node (lf 1908903) (lf 47834259308566) (lf 85772107743256) (lf 1908903)) (node (lf 7852171315) (lf 495453140528414790) (lf 11677769774) (lf 7852171315)))) (node (node (node (lf 13355786375) (lf 35737953558553) (lf 15638257865) (lf 13087752250)) (node (lf 14161207443) (lf 106115490054304) (lf 2039929) (lf 14161207443)) (node (lf 53328528793629) (lf 15906611405) (lf 3342661) (lf 53328528793629)) (node (lf 3288702989) (lf 1810643) (lf 10469531676) (lf 3288702989))) (node (node (lf 10403029131) (lf 16711622809) (lf 129207784521898) (lf 133053792796736)) (node (lf 47832447049751) (lf 1679561) (lf 8389615675) (lf 47832447049751)) (node (lf 106113677893785) (lf 14027432081) (lf 3285391) (lf 106113677893785)) (node (lf 26941189365777) (lf 16980353237) (lf 1597470) (lf 26941189365777))) (node (node (lf 25840603766799) (lf 103366643826842) (lf 15839592656) (lf 16913031292)) (node (lf 7969822190145161576596) (lf 5973286921) (lf 139104664527037) (lf 7969822190145161576596)) (node (lf 11745419399) (lf 14564368595) (lf 102264245534736) (lf 11745419399)) (node (lf 63225878470707) (lf 106994141370980030466244642) (lf 15435874339) (lf 63225878470707))) (node (node (lf 114908697059469) (lf 139101174472891) (lf 134156727894194) (lf 16643981413)) (node (lf 103914654638235) (lf 13758980235) (lf 3195173) (lf 103914654638235)) (node (lf 1908921) (lf 53332287348809) (lf 102264782405656) (lf 1908921)) (node (lf 7852236853) (lf 128108608643271) (lf 136351119769646) (lf 7852236853))))) (node (node (node (node (lf 1204359) (lf 30239925518358) (lf 1044962122311188646) (lf 13087719478)) (node (lf 7674566190327676371080) (lf 138551150198940) (lf 68727597867093) (lf 138553901154406)) (node (lf 121508719730837) (lf 6241755211) (lf 3162419) (lf 121508719730837)) (node (lf 58827026571307) (lf 66526963769429) (lf 126454038577176) (lf 58827026571307))) (node (node (lf 13355901063) (lf 66524816023577) (lf 1925227) (lf 128655343566906)) (node (lf 86321931657363) (lf 614467) (lf 544999333566283832) (lf 86321931657363)) (node (lf 53328528793617) (lf 7449747527) (lf 3211609) (lf 53328528793617)) (node (lf 495422350444281870) (lf 1728715) (lf 126454307012636) (lf 495422350444281870))) (node (node (lf 13624270987) (lf 67623924949035) (lf 139104127639757) (lf 786499)) (node (lf 1253401) (lf 5839069255) (lf 2072701) (lf 1253401)) (node (lf 105563922071696) (lf 63227757748243) (lf 3252619) (lf 105563922071696)) (node (lf 1450159) (lf 139103053717661) (lf 15704342558) (lf 1450159))) (node (node (lf 3154370575) (lf 35738222026797) (lf 1990771) (lf 16241279062)) (node (lf 32437673631771) (lf 14564335817) (lf 139104597278908) (lf 32437673631771)) (node (lf 100617059360903) (lf 14564368533) (lf 9664462864) (lf 100617059360903)) (node (lf 133603213598867) (lf 827491) (lf 100067235512366) (lf 133603213598867)))) (node (node (node (lf 1597587) (lf 101167352135846) (lf 1621353597059760200) (lf 126456051843126)) (node (lf 1204243) (lf 35737953509409) (lf 139104933028083) (lf 136355683172466)) (node (lf 8117414157133615939724) (lf 6241755149) (lf 3277117) (lf 8117414157133615939724)) (node (lf 129205167055019) (lf 66526963769369) (lf 138548666662936) (lf 129205167055019))) (node (node (lf 10268844169) (lf 136902151184567) (lf 130307900334283) (lf 12885450816)) (node (lf 30238650343447) (lf 1663171) (lf 136905641107641) (lf 30238650343447)) (node (lf 35736342732817) (lf 60478106157070) (lf 3162467) (lf 35736342732817)) (node (lf 792729753094504590) (lf 1810525) (lf 138548935098396) (lf 792729753094504590))) (node (node (lf 86321394720907) (lf 549472143847866394) (lf 909419) (lf 15704342595)) (node (lf 119307817394327) (lf 109964519030918) (lf 68727329235005) (lf 119307817394327)) (node (lf 811043) (lf 1089987672217763986) (lf 3309947) (lf 811043)) (node (lf 12953460881) (lf 53332488683600) (lf 11677319203) (lf 12953460881))) (node (node (lf 95667109314694) (lf 35738221977629) (lf 67627683307571) (lf 15435874400)) (node (lf 10537361547) (lf 14564270217) (lf 3162371) (lf 10537361547)) (node (lf 1450151) (lf 48384350765126) (lf 133050571571216) (lf 1450151)) (node (lf 133053390676114) (lf 1892455) (lf 13087653934) (lf 133053390676114)))) (node (node (node (lf 9597689991) (lf 1515577) (lf 1908967) (lf 138550679928886)) (node (lf 12013707411) (lf 35737886392352) (lf 136355885498580) (lf 12013707411)) (node (lf 18144022470681) (lf 14832771277) (lf 3227973) (lf 18144022470681)) (node (lf 128654538793098) (lf 136903761928345) (lf 100066027552796) (lf 128654538793098))) (node (node (lf 5033287691) (lf 12953526425) (lf 129758144512202) (lf 12885729344)) (node (lf 47830836371475) (lf 1646787) (lf 136904768684216) (lf 47830836371475)) (node (lf 53330676293657) (lf 6510223433) (lf 3309929) (lf 53330676293657)) (node (lf 96218677297294) (lf 53332555702301) (lf 12482723870) (lf 96218677297294))) (node (node (lf 112160656171146) (lf 103916399583387) (lf 909359) (lf 16643981379)) (node (lf 119309428072601) (lf 7047028807) (lf 563017030879117372) (lf 119309428072601)) (node (lf 56628003266567) (lf 7852466261) (lf 9663963152) (lf 56628003266567)) (node (lf 1466419) (lf 1859683) (lf 1597475) (lf 1466419))) (node (node (lf 2951695242168969052172) (lf 68723839311901) (lf 134706483585203) (lf 16912449632)) (node (lf 837755303000948874) (lf 7181262859) (lf 3350935) (lf 837755303000948874)) (node (lf 1515697) (lf 1777753) (lf 10200793112) (lf 1515697)) (node (lf 4094107701) (lf 495453140528414758) (lf 126455514972206) (lf 4094107701)))) (node (node (node (lf 10134610055) (lf 66524816023607) (lf 16712016073) (lf 12482953274)) (node (lf 12013756563) (lf 106115489988768) (lf 66528305946681) (lf 12013756563)) (node (lf 18144022437905) (lf 14832738445) (lf 3162443) (lf 18144022437905)) (node (lf 7315267629) (lf 1810635) (lf 13087506460) (lf 7315267629))) (node (node (lf 11476770955) (lf 1531963) (lf 1941613) (lf 136352327729216)) (node (lf 100615582834835) (lf 1745097) (lf 8255332459) (lf 100615582834835)) (node (lf 106113677893777) (lf 14027399313) (lf 3195253) (lf 106113677893777)) (node (lf 35737416622097) (lf 14832803997) (lf 704542) (lf 35737416622097))) (node (node (lf 2080514063) (lf 103366643761306) (lf 15839592624) (lf 786518)) (node (lf 7969822186296669536392) (lf 14027399367) (lf 139104664395965) (lf 7969822186296669536392)) (node (lf 15503581351) (lf 14832804051) (lf 105562780467216) (lf 15503581351)) (node (lf 92487031319405306755432466) (lf 133606435250403) (lf 15704342563) (lf 92487031319405306755432466))) (node (node (lf 88520417992841) (lf 139100906021021) (lf 134156727763122) (lf 16912449637)) (node (lf 121506840682651) (lf 129206375243915) (lf 3260709) (lf 121506840682651)) (node (lf 1908873) (lf 66526963769431) (lf 105563317338136) (lf 1908873)) (node (lf 1499191) (lf 128108608643239) (lf 138550143057966) (lf 1499191))))) (node (node (node (node (lf 1597575) (lf 101717107957911) (lf 127558852591782) (lf 12214517814)) (node (lf 7674638247921714299016) (lf 138551351550108) (lf 68727597867061) (lf 133056611369066)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 3277107) (lf 6936696433977169445004)) (node (lf 58827831894059) (lf 53332287332377) (lf 128653061865496) (lf 58827831894059))) (node (node (lf 13356032135) (lf 11511308765289750364184) (lf 61030211084387) (lf 133053390143546)) (node (lf 117108525703317) (lf 680003) (lf 66527433523256) (lf 117108525703317)) (node (lf 53330676293663) (lf 60478508843078) (lf 3244381) (lf 53330676293663)) (node (lf 495422350444249102) (lf 1728667) (lf 128653330300956) (lf 495422350444249102))) (node (node (lf 11476885643) (lf 67623924949019) (lf 16980484301) (lf 1597536)) (node (lf 3246879176145877778452) (lf 6912925767) (lf 68727732084829) (lf 3246879176145877778452)) (node (lf 319523) (lf 12470512450370236071954) (lf 3187075) (lf 319523)) (node (lf 106114751783057) (lf 139103053652125) (lf 16241279006) (lf 106114751783057))) (node (node (lf 96216999387275) (lf 35738222026781) (lf 67627817787475) (lf 16643981398)) (node (lf 102814874558611) (lf 15638077641) (lf 139104060407996) (lf 102814874558611)) (node (lf 127005875364007) (lf 16443482325) (lf 9664503824) (lf 127005875364007)) (node (lf 102266796662930) (lf 860261) (lf 102266258800686) (lf 102266796662930)))) (node (node (node (lf 106662426919046) (lf 101167352135830) (lf 1621361843598295112) (lf 128655075131446)) (node (lf 3422740499) (lf 35738154893360) (lf 136905641320661) (lf 138554706460786)) (node (lf 8117414155484147122316) (lf 14027432139) (lf 3350935) (lf 8117414155484147122316)) (node (lf 129204361715851) (lf 103972048106303450790821912) (lf 10469228572) (lf 129204361715851))) (node (node (lf 900803498022609030) (lf 12416639129) (lf 130307900334251) (lf 13087801408)) (node (lf 47830836387863) (lf 1728707) (lf 136905574121688) (lf 47830836387863)) (node (lf 53328528777233) (lf 1712209) (lf 3260771) (lf 53328528777233)) (node (lf 96768768688294) (lf 68725987057749) (lf 286750) (lf 96768768688294))) (node (node (lf 112710479093899) (lf 549472143847800858) (lf 7449960495) (lf 15705071722)) (node (lf 119307280507017) (lf 1646665) (lf 563017031416119388) (lf 119307280507017)) (node (lf 1315106070263595042) (lf 1744981) (lf 83572547584016) (lf 1315106070263595042)) (node (lf 1581233) (lf 53332488683552) (lf 12214255651) (lf 1581233))) (node (node (lf 1187857) (lf 68723839311925) (lf 549502933931933746) (lf 15704342624)) (node (lf 12550643867) (lf 8560262142083443769480) (lf 3187075) (lf 12550643867)) (node (lf 1515687) (lf 48384350765078) (lf 136349106503696) (lf 1515687)) (node (lf 3825639475) (lf 57731273482311) (lf 11677646894) (lf 3825639475)))) (node (node (node (lf 10134560903) (lf 35737953558581) (lf 136904835915977) (lf 105565599039546)) (node (lf 10403111059) (lf 106115557171361) (lf 138554908754132) (lf 10403111059)) (node (lf 18144022470673) (lf 15906513101) (lf 3260741) (lf 18144022470673)) (node (lf 128655344099466) (lf 136354006204616) (lf 102265050841116) (lf 128655344099466))) (node (node (lf 5033385995) (lf 16711688377) (lf 129758144512170) (lf 126456722931776)) (node (lf 30238650327047) (lf 1679555) (lf 8389615731) (lf 30238650327047)) (node (lf 53330676293649) (lf 5436416017) (lf 3342697) (lf 53330676293649)) (node (lf 1450033) (lf 68725987057693) (lf 12885426206) (lf 1450033))) (node (node (lf 1171471) (lf 102816351084699) (lf 15906709713) (lf 16644595832)) (node (lf 6789122479188201341064) (lf 7047094345) (lf 563013732344234044) (lf 6789122479188201341064)) (node (lf 10847144907794593103878) (lf 7852499029) (lf 95667175669776) (lf 10847144907794593103878)) (node (lf 32439284441139) (lf 63229100089443) (lf 704547) (lf 32439284441139))) (node (node (lf 2951695242168969052168) (lf 95509714816837451367415836) (lf 133605898215603) (lf 15704342629)) (node (lf 1286173) (lf 12175328511995280900106) (lf 3211529) (lf 1286173)) (node (lf 1450121) (lf 53332287348821) (lf 95667712540696) (lf 1450121)) (node (lf 7852204085) (lf 495453140528185382) (lf 128654538260526) (lf 7852204085)))) (node (node (node (lf 11208351879) (lf 66524279136281) (lf 2040041) (lf 12483035194)) (node (lf 14161240211) (lf 106115221553312) (lf 66528238960728) (lf 14161240211)) (node (lf 35736342749209) (lf 15906480269) (lf 3162451) (lf 35736342749209)) (node (lf 4094009357) (lf 1810587) (lf 10469687324) (lf 4094009357))) (node (node (lf 13624254603) (lf 67624059232307) (lf 13429720636300764741676) (lf 138551351017536)) (node (lf 100615582834823) (lf 1745101) (lf 8255332411) (lf 100615582834823)) (node (lf 106113677861009) (lf 114912656949392) (lf 3277173) (lf 106113677861009)) (node (lf 35737416605713) (lf 16980353229) (lf 786462) (lf 35737416605713))) (node (node (lf 3154255887) (lf 102816283967642) (lf 15839396016) (lf 827478)) (node (lf 7969822190145161576584) (lf 14564270279) (lf 139104127525053) (lf 7969822190145161576584)) (node (lf 12282290311) (lf 16443416787) (lf 9664225296) (lf 12282290311)) (node (lf 102816619585683) (lf 128658297348290) (lf 16241279011) (lf 102816619585683))) (node (node (lf 114909770817679) (lf 139101174472861) (lf 133605831098546) (lf 128658296356966)) (node (lf 86322065875085) (lf 15772246155) (lf 3309861) (lf 86322065875085)) (node (lf 1044936280432230536) (lf 53332287348761) (lf 13087473688) (lf 1044936280432230536)) (node (lf 30790016974886) (lf 128108608413863) (lf 102266795671606) (lf 30790016974886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa52349c2e50581 0x54c1fc4695837a 0x1a661ee84008d2f 0x83a34dc12707a5) (w 0x1a7e109869d82de 0x1a8615682b10869 0xf4a351c30f0d25 0x6340da46a5826e)) (q (w 0x1aa60c0825c8d4f 0x1aae05f81650421 0x10d2356c32f07a5 0x78412c46af88e2) (w 0x1ace1be84a28d63 0x1ad62d8818d0b69 0x127a35bc2150945 0x4cc1e946b98816))) (q (q (w 0x1af60c381a48d77 0x1afe09381230ac9 0x3a360c37d07a5 0x151c28246c383ca) (w 0x1b16220845a8a0b 0x10d2363c48d08f9 0x9e431546c98882 0x9f430b46cb8c7e)) (q (w 0x12ba365c6cb04fe 0x190c00746cd883a 0x3a4076800e8d9f 0x187c13e86748da3) (w 0x3bc30d86d08da7 0x1b5e32d800e8dab 0x3a36cc62f001d 0x186c00746db8c8e)))) (q (q (q (w 0xacc27a851a8dbb 0x3407a46df8a02 0x152428940f58016 0x30a370c2b30a4a) (w 0x181400746e3812e 0x181c10e86668dcb 0x59c10946e78c62 0x1bae1df82c08dd3)) (q (w 0x1824303837d0c25 0x18cc10e86728ddb 0x152427d46ef8c12 0x134a284c14f0a12) (w 0x13c428346f1896e 0xaca278c4fd03ba 0x13d428046f38a22 0x1040da44f5829e))) (q (q (w 0x1bd624684b28a03 0x12d237bc0f304b9 0x9ec12d46f982e6 0x96c02382588df7) (w 0x17c40c586da8dfb 0x1c060c681ae8dff 0x11ea381c1c90531 0xf7421b4705891a)) (q (w 0x1c2620886848e0f 0x12ba385c1c90bf9 0x1044330470d891a 0x1c46223845e8e1f) (w 0x1c4e0ae8415080d 0x2a238ac4110be9 0x17ba082c369020a 0x59c203471786e2))))) (q (q (q (q (w 0x1c6e22885c28e33 0x16d238ec44d0b89 0x12dc25d85c703c2 0x99c2d6471f8b96) (w 0x12dc275472184d2 0x16a413386268e47 0x1c9e22a85e88e4b 0x1ca615582b10811)) (q (w 0x89a395c4110e35 0x1cb633d85098a12 0x14060c5850104b9 0x18c2397c5ed001d) (w 0x1144330473186e2 0x171c1eb85c48e67 0x1cde0c581b08e6b 0x6ca39cc17308c1))) (q (q (w 0x1cf60ac873b8382 0x1cfe05e81df041d 0x1d0617282eb08c1 0x1d0e2f7837d0bf5) (w 0x1d162f8844f0cdd 0x80a3a3c4830945 0x9d414847498162 0x1d361c184a28e97)) (q (w 0x20a3a7c0ef0281 0x11223a8c03d0086 0x1d4e230845d062e 0x6a23aac38d0945) (w 0x65412f47578302 0x1d6e2a384ec8eb3 0x1d760a7800109f2 0x12820c2c1850312)))) (q (q (q (w 0x6dc22f41898816 0x13bc27680008ebf 0x13be0ea820489db 0x92a3aac21f0ea9) (w 0x86c101476183b6 0x1d960db82928ec7 0xa423b3c1d50401 0x1dae12d876984c2)) (q (w 0xa523b6c1510405 0x8742c5476f836e 0x61c2fd47718436 0x8742f447738c52) (w 0x98435447758bca 0x1dde10f84a28d53 0x1de602180450875 0x10da3bdc21d0529))) (q (q (w 0x99c148477d8882 0x120413084e48eff 0x1e0e22084e08f03 0x195a3c2c21d0b6d) (w 0x1baa3c3c62f043a 0x54c0d346eb8776 0x1e2e05682008f13 0x76c100478d843e)) (q (w 0x1e4624084e48f1f 0xa623c9c35f0699 0x104c22d47958452 0x1e6613082928f2f) (w 0x151c28f479b84ba 0x128a3cec5110a3f 0x151c28e479f8902 0x1e8620584a68a3b)))))) (q (q (q (q (q (w 0x12823d1c27b09c9 0x87c31e47a58902 0x116c0bc845e8f4f 0xd8c17682c08f53) (w 0x1eb624b84ae8f57 0x97a3d7c05f0349 0x102c25a47b183aa 0x12bc0bd84b28f67)) (q (w 0x1ede0bc84b48f6b 0x14423dcc57f001d 0x1d6e15980010eb6 0x75e0eb81d90eb9) (w 0xa6a0ecc4dd0931 0x84a3aec29d02ea 0x78412f47bb83c2 0x1b7e36f814e8f7b))) (q (q (w 0x13823dfc48109a5 0x123427047c186c6 0x1f160a982048f87 0xb323e3c4dd050d) (w 0xd9c23c47c985be 0x1f3613382928f97 0x8023e7c37f079d 0x1f462f285fb0eea)) (q (w 0x7cc23484f1029d 0x13c61d683ce83e7 0x101a3e9c1e108fd 0x11e23eac2e705ba) (w 0x11d424a47d787ba 0x1f6e18d84488fb3 0x11823eec1cf08b9 0x4ec14d47df8822)))) (q (q (q (w 0x6dc20584608fc3 0x8943f1c295094e 0x1f9e19c83d28fcb 0x1fa6057837f06e1) (w 0x10d23f5c45509d5 0x78423d47ed888a 0x1fc617f843a8fdf 0x6440f347f387ba)) (q (w 0x241ee87f308fe 0x1fd605883708fe7 0x15da3fbc3390651 0xb1c1b883930162) (w 0x123c3da83750bde 0xdc23fcc5f50bca 0xb1c3a187fb8176 0x1fe42f785f10b62))) (q (q (w 0x1fce2f287f30bea 0x1ef23fcc7fb0b61 0x105420147fd8322 0xf74400c1610fff) (w 0x201619a83d29007 0xfca403c1cd053d 0xd841d548098816 0x13c41d5480b8f6a)) (q (w 0x203e2f88743101b 0x16c41de811b0b25 0x203e40785f10756 0x15dc408c7e90b61) (w 0x123c3da83930be2 0x204e40185f5058e 0x143c291834706d9 0x2e405a800109e6))))) (q (q (q (q (w 0x16c41b885cd0bd6 0x1d0c2f782c70062 0x17d41a784650be2 0x1fcc2f788131006) (w 0x148e16383708173 0x123c23e809d1015 0x17362f680b9001e 0x46c3f9c3b7079d)) (q (w 0x1d0c36885930b62 0x12442fe85f10bda 0x3c407809d08fa 0x17362e685ed0172) (w 0x17d4405c45109d5 0x1b0c2f384bb101f 0x11e424885fd08fe 0x2e42e685ed085a))) (q (q (w 0x204e0b984088173 0x2e416688158802 0x2e62f685cd085a 0x17bc16388110be1) (w 0x123c3da83930aee 0x8bc10845cd8bea 0x1f8240bc15f1023 0x146c159481984f2)) (q (w 0x13aa40dc3310a37 0x2fc40b481d8976 0x16c43f48577102f 0x207e2f782c70bca) (w 0x207a3f0c27f0fc1 0x17bc16387430ff2 0x17d405c85cd0be2 0x207e3fd85e48ff3)))) (q (q (q (w 0x100a3ffc1630ffd 0xf743ff4821804e 0x10ea05cc0b90ff2 0x4d414847f987aa) (w 0x209619783d09047 0xa42413c235053d 0x4d41e748298232 0x20b619783cc9057)) (q (w 0xa623bbc3830eed 0x1204267482f839e 0x9c01282109063 0x20d61ba83ce9067) (w 0xb0241bc0af06e1 0x17b405c88398886 0x20ee163836c8173 0xacc29685470a21))) (q (q (w 0x20f61a482c08a23 0x209a41fc1750421 0x155c2bb884183a6 0x49c09281210bd2) (w 0x110c41e48438226 0x10240128212908b 0x100c0b784b4908f 0x212e1ee88498832)) (q (w 0xb3228ac5150565 0x21362008403004e 0x2112427c411095d 0xf4a05cc0b90bda) (w 0x46c1e74845826a 0x214e37587c290a3 0x11e228cc5190565 0x4a414848558932))))))) (q (q (q (q (q (q (w 0x117a42cc22510af 0x103c1f9485b8676 0x2026404845a90bb 0xcec2ab805d0655) (w 0xb1c2288809065e 0x10d41ea85ef0b62 0x1e74159480985f2 0x17b440482c08f3b)) (q (w 0x802404c5f50172 0x1734404485f8176 0x20261dd84e08b9b 0x16c4430c84307a5) (w 0x1d0c3d4832f10c7 0x17362e680b90be2 0x1fea432c3ad07a1 0xbc41934867858e))) (q (q (w 0x21ae13c825a90d3 0x64a436c40b08b9 0xbe4160486f84a2 0x21343a186b890e3) (w 0x17c424785fb0bda 0x17341ee84790902 0xf7421a85ed10e2 0x116a2e6c5cd0172)) (q (w 0x89414846b98822 0x21d610d829490e7 0x21de10780230419 0x2a21f0c2b107c1) (w 0xaac1664879812a 0xd36157834c859b 0x1a8a180c2ad0601 0xabc3c946a3855a)))) (q (q (q (w 0x1f2615587c88f27 0x10320ecc36703b1 0xfac245440d87ce 0xbde15282f68917) (w 0x1222207c3e7081d 0x52c0ee448987d6 0x10fe1f4843e83bb 0x55a1a3c2a7068d)) (q (w 0x5341ec4157828e 0x5360a683da87b3 0x7ca1edc5e10e59 0x5240c241f387d6) (w 0x1cb61bf87f4830b 0x53a000c4f30001 0x13ec0a744f389f2 0x13ee27e814e89f3))) (q (q (w 0xaca0a7c4ff029d 0x145c15944fd8a26 0x13fe2a584c28567 0x14b2261c54d0985) (w 0x152429e45138a8e 0x13e62a484f88a2f 0x145227ec54909f9 0x14ec29745158a8a)) (q (w 0x13ee29d84fa8a5b 0x14a2159c53b0565 0x14ac28c45298a56 0x628780008a33) (w 0x5321ecc2a907b1 0xf941ec414d8552 0x5361f2814c8553 0x1f621ecc2b107bd))))) (q (q (q (q (w 0xac400743e586be 0x14ae2ea800e8a1f 0x3a297c2a1001d 0x16ec007453b8c92) (w 0x1516325800e8a7b 0x3a2a3c653001d 0x195c00745498b3a 0x1536327800e8a97)) (q (w 0x7ca2cec561001d 0x4943f341f38296 0xe041bc85188c93 0x21ee02381948fb3) (w 0xdba43ec2690525 0x2c41b7487f8176 0x1f663ec814e9103 0x11fa1aec35d0f95))) (q (q (w 0x13aa1afc47b06be 0x112422d47cb889a 0x221625c84ea9107 0x213a443c27309e9) (w 0x5ac1084889891e 0x223613a82929117 0x8323b7c76f08bd 0x1d9423043fd87fa)) (q (w 0x5ac397488f8822 0x22460f080f3041a 0x139a449c2f10651 0x1304275489584f6) (w 0x22661a0836e912f 0xcaa44dc0af06dd 0x16622880590592 0x42a164c3831135)))) (q (q (q (w 0x7c007489d814e 0x60008536913f 0x128a29bc83b0be9 0x14e241dc2910f02) (w 0x103221fc43f0a32 0x228627c85398a66 0x13aa451c34106d9 0x12fc27548a5897a)) (q (w 0x22a624987b4914f 0x1382455c2150e95 0x104442648ad8926 0x22c60ea825a915f) (w 0xa6a459c49509c1 0x17a42bb827f0456 0xf3a45ac1270242 0xf1c16048b78262))) (q (q (w 0x9fc27383c5878a 0x46c09385930bd2 0x58440848b98bda 0x1f061b087c09023) (w 0x9fc14e48bb9166 0x22fe2098400917b 0x164a421c8430b61 0x22d6089811b116a)) (q (w 0x230617082dd08b5 0x230e22f82e708b9 0x2152462c1d308c1 0xf7421a48c787ba) (w 0x129c0fb848a9193 0x44c1e941f7893e 0xc1c18283269197 0x11740e8833e919b)))))) (q (q (q (q (q (w 0x22cc15e82bf08b6 0x1384240849f0816 0x2441a348cf8bf6 0x1a62048c36d06e2) (w 0xc02468c0b90826 0x230434c48d38622 0x124417c82c1082a 0x17b422084e11192)) (q (w 0xb0c451885491ab 0x17bc05c88d1057a 0x17dc46a83dd0e86 0x1e7404848d7889a) (w 0x236619283350f3b 0x14842e682cf0565 0x17cc1b680910682 0x173246dc5f90bd6))) (q (q (w 0x23762f682c10692 0xd2c46fc2cb0e5d 0xaf420988550d32 0x232402482f911ba) (w 0xf7446a88d70e0e 0x235e22685f7075a 0x233e2fe8441119d 0x127a470c743075a)) (q (w 0x13f429988e3881a 0xecc2f585f311cb 0x1d0c43148e78906 0x17e43a188e7066a) (w 0x17dc46b88e10bf6 0x202c2fa84eb089a 0x110446a88b290c7 0x218c1a783af0bfa)))) (q (q (q (w 0x17d4275844d0bee 0xee2431c3ad1016 0x239228ac5150a4e 0xbe421a45278906) (w 0xd417b48d78886 0xdb201ac32b064e 0xcd419885270686 0xc9e1e68451064a)) (q (w 0x17cc22685f7119e 0x13ac23285fb0bd6 0x1b12293c8630bde 0x17f43758413105a) (w 0x113419385f50bee 0x17ac2f985ed08a2 0x149c43185ef0bf6 0x1144472432789d6))) (q (q (w 0x231a293c331066a 0xc94293834f1146 0x149c24288d88a4f 0x17ec2f585f30662) (w 0x17dc46a85fd0bde 0x17d419385f9089a 0xbe446e448588a2 0x1a6446884131192)) (q (w 0x218c24283cc8a4f 0x20b616188a2890b 0x231c2e684411181 0x149c242835d105a) (w 0x11342fa85f707ba 0xc9c2fc85ef08a2 0x49c148432789d6 0x231c15e85cc86bb))))) (q (q (q (q (w 0xc9e3a18326890b 0x218e07982ff0755 0xcbc467c4410f51 0x1d0c2d8886111b3) (w 0x12f42fb84b70bfa 0xdba470c3270bf2 0x64446f48e788ce 0xf74464843b0172)) (q (w 0xbfc46f88dc91d3 0xd2c2f388e905f2 0x23542fe84850976 0xb2c20448d58a4e) (w 0x235419348df82d6 0x234446448d591c2 0x17bc24283a1105a 0xb8420143a18e86))) (q (q (w 0xe7446442e18812 0x12161ee847909b2 0xe84242882d0a4d 0x23843a185ef11aa) (w 0x12161d487588743 0xeac07886b71121 0x78423e8481090a 0x75413d87d08a4f)) (q (w 0xc04188848509ce 0x11f412984e4890b 0xcc41a988e50902 0xdbc1e983cf066a) (w 0xeac07785930236 0x149c2f280bb090a 0x17f41f685eb0be6 0x17dc26085e70972)))) (q (q (q (w 0x1d0c47083a10b62 0x12162fd83270bde 0x210c2f487750521 0x9740f0826104f6) (w 0x3cc1d5804904be 0x179c25c85fd090a 0x23841d085f70982 0x302242c5fb064e)) (q (w 0x5843dd820d045e 0x78412f81950006 0x139423a825a8a4f 0x149c43f85e48bf7) (w 0xd041a583a70b62 0x23843a185ef090a 0xe842fb84c10bce 0x21442d84485864e))) (q (q (w 0x1ade02483008a4f 0x137623e84dd04b5 0x164c1d687430a4d 0x12e42fe84850786) (w 0xe8619383a10bee 0x1b12242c2150521 0x207a293c32f0842 0x16c429383d3116a)) (q (w 0x13042fe85f70b9a 0x17d416385e70976 0x22d429383d28b27 0xf7c2e682bd0932) (w 0x17b40f087d308fa 0x1d0c47083a10b26 0x207c2d883270bde 0x17d416387430b62)))))))) (q (q (q (q (q (q (q (w 0x96a193c5ef0742 0x1abc3c1452781de 0x228c19345938882 0x17bc1d085f5058e) (w 0x7ac12f43278e86 0xb9417586c48743 0x1d0e075825c8d5f 0x127426947758322)) (q (w 0x1f4634c85f4893b 0x207e15d84131105 0x832416c4471165 0x104c362484383c2) (w 0x1e063c0829090a3 0x17c2441c6b704bd 0xef41604327864e 0x209444743bd8782))) (q (q (w 0x147628e86f2911f 0x74c22f4035806a 0x22ce22384e09123 0x12ca45ac1ed0425) (w 0x2d41b948d186ea 0xdd434d40b5868a 0x101c16187e8868b 0x12d411d816f0aee)) (q (w 0x16c42f785f10822 0xb7c42648d5864e 0xe4c16048e18802 0x15dc475c39511d3) (w 0x116c2218717015e 0x17bc2f6832f064a 0x218238bc41106ea 0x1c5c275486186ea)))) (q (q (q (w 0x235419385f110c2 0x8e414f47178b62 0x1c5e38b880e90c3 0x104442783670f59) (w 0xd8418a8692901f 0xaf420e87ac8d27 0x116c45c86ac8f5b 0xdd422084110d5e)) (q (w 0x235611c84b49173 0x1c5e38b87cb0bed 0x217628c853510b9 0x17ba3f6c2f90fd9) (w 0x179420382c30e5a 0x8ec118816f0aee 0x23b61938419096a 0x8c42bb872d0bc9))) (q (q (w 0x1fb416048ef8476 0x17b445484b50846 0x17bc16388ef0bee 0x17c447685f507c2) (w 0x7aa454c5fd064e 0x23b612c825d013a 0x17e425b84bd1151 0x22e419348a98e2e)) (q (w 0xe543f688e89173 0xf8416388370aee 0x17b42f788b90bea 0x17dc4548375064e) (w 0x1c5c25b84bd0bfa 0x22a62fc85f10b62 0x1f7a45cc1df0425 0x8c425a48e9865e))))) (q (q (q (q (w 0x11740ba84b491e3 0x1b12479c441083e 0x114438a48f58816 0xfee1fd84348e2b) (w 0x1f2247bc32f08c1 0xf7447048f9804a 0xd2c23f48fb8bda 0x17b405c885291fb)) (q (w 0x222e05f888a91ff 0x12c2480c3010755 0x78412d49038462 0x241e25c87ca920b) (w 0x232429b49098bee 0x2e446e834105f2 0x22142fb40b98b9a 0xc9c17587150172))) (q (q (w 0x2e62f788a906ea 0xe542bb88370b61 0xdd445183750b9a 0x2e447d85f5058e) (w 0x24242f788a9064e 0xb1c47740b98bfa 0xbac25888fb0bea 0x12342f885ef11fe)) (q (w 0x14de45480b9064e 0x155c2e6c1d108c1 0x10441e6832f0672 0x1c5619383750be2) (w 0x17a411d88230aed 0x10442588215046e 0x1c541d684e504c2 0x22a405c848d0be2)))) (q (q (q (w 0x228c23c4715864e 0x1c542fa83df058e 0x2e424685370bde 0xc9c45485ed06ea) (w 0xb0c16387d08173 0x17d442585f687bf 0x53229bc451089a 0x5d423045118a22)) (q (w 0xdfc11d85768e2b 0x12d438a832f079a 0x17c405c841f0bde 0xdec01a47d1864e) (w 0x12d438a832f11b6 0xebc1d985ef07be 0x12e42fb841f0fa2 0x17cc2fe85370e2e))) (q (q (w 0xc9c45484650bd6 0x1ed201ac0b90be2 0x22a405c83df891a 0x1f0a01ac327006a) (w 0xd2437582c1088e 0xc9e24084b08173 0xb0229bc37f1101 0xa7a2f9c6eb115a)) (q (w 0x1f041cb417782ee 0x1bc22fbc4410d5e 0x9ec12c46f18906 0x14642a084888e2b) (w 0x1f4607987fc8e2f 0xb02440c34908f1 0x1f0622086af0f82 0xc463d483110891)))))) (q (q (q (q (q (w 0x97a224c4150fb9 0xb0c1b848a383ca 0x20b615f882c9153 0x1064456c23b0969) (w 0x14642a081f691b7 0x150620c890283ef 0x83246ec6c304b5 0x136425748ef83aa)) (q (w 0x12c426d829891f7 0x116a47fc1cf046e 0x12d2481c2c10636 0x12a422d4909846e) (w 0x1f72485c44709c2 0xa6247fc41f11fe 0xd8c24b490d836e 0xa7a488c4b1121f))) (q (q (w 0xf541fa48cb9196 0xc4e18980529227 0x2456011809b001d 0x183a48bc19104b9) (w 0x6040d24919889a 0x24763f985949237 0x184a48fc37f07a5 0x63412f4921844a)) (q (w 0x24961ee843a9247 0x6c2493c4bb0bfd 0x9bc14849298eca 0x6e4279492b8446) (w 0x98c1108290925b 0x1c4619d8710925f 0x1562498c1b9029d 0x72c1e689338672)))) (q (q (q (w 0x11542f283750e82 0x3bc12e49358c12 0x156409a87e6926f 0x1d040e481cb0c02) (w 0x181447585790c12 0x11542f282bb06ea 0xecc1d788e49273 0x182c301860908a2)) (q (w 0x120c49a82cf06ea 0x1b1430a89390c26 0x183c34c861105ca 0xb7c228860d089a) (w 0xd6c23c48e585d6 0x1144306493586c6 0x24ee0b981ae9273 0x179249ec0690365))) (q (q (w 0x114430684550e26 0x25060e581b0927f 0x18024a1c18d04b9 0x6f443e49458d4a) (w 0x25261ee8934928f 0xcec0e489450ab1 0x110c35c845d065e 0x182422a85e506ea)) (q (w 0x183c228860d0822 0x72c0d94945889a 0x10bc0da494b867e 0x84013894b0d72) (w 0x10444a282cd109a 0x183c49f88e50c0a 0x1794228860d089a 0xce435246b988aa))))) (q (q (q (q (w 0x7240e586010ab2 0x17941ba8461128b 0xcbc1a2494b88aa 0x128c10a88ca929b) (w 0x1844241894d0c02 0x114430683751292 0x1e0c30a86b90c26 0x1814160836106c6)) (q (w 0x72c197844d0c1e 0x1794472894b067e 0x57420146b988aa 0x1ae635c85b29197) (w 0x6cc472c0210f91 0xdd435c894507fe 0x1794228860d127e 0x110c22f43ff88aa))) (q (q (w 0x17944a2844d0c1e 0xfec22e46b988aa 0x24fc35c830f128a 0x11542f283ff0886) (w 0x113430784510c1a 0x13c21fdc60906ea 0x79412d43ff8226 0x9f4073810a8d73)) (q (w 0x238417582c0927f 0x23f24a2c3dd1292 0x252e30286e50d86 0x9624a6c15d035d) (w 0x19c24a7c25d013a 0x12ec25b861f03c2 0x254e097858e92a3 0x1022214c1870851)))) (q (q (q (w 0xc3c19f49558eda 0x256604c800e92af 0xfe24adc1e708fd 0x59c108495d87ae) (w 0x9a412d861c92bf 0x544102496184c2 0x4b609687cc92c7 0xa524b2c1930875)) (q (w 0xf0c2cf49678dce 0x25ae0a9854492d3 0x1ec610281810f61 0x10224b6c15307ed) (w 0xb024b7c01f0042 0x54447749718e82 0x25ce0a9866c91df 0x100a4bac47d0ce1))) (q (q (w 0x6f414949778822 0x20e63a0883892f3 0x1fba4bdc3d708dd 0x107422d47ef891a) (w 0x9441cd84e492fb 0x2840f383a50876 0x25fe246847b08f2 0x17c16383390655)) (q (w 0x17c03285529303 0x42414f82869307 0x25ce4b98608930b 0x18cc2db81250ab9) (w 0x26260ba84b0930f 0x235c16084230e82 0x1ed423c82af126a 0x2636098858e9317))))))) (q (q (q (q (q (q (w 0x18ea4c7c0650b6d 0x227a4c8c56d038e 0x227e0d881af0082 0x12524c9c25d129e) (w 0x265627384e306ce 0x265e0b280bf0425 0x266623d835f0931 0x97c4cdc0f1113d)) (q (w 0x267e19c83d0933b 0xb8416649a1876e 0x26961ee84089347 0x269e31b82c70c61) (w 0x6ba4d4c3dd0805 0x10224d5c17502de 0xce436049ad8586 0x26c60f58258935f))) (q (q (w 0x26ce0ba816f0359 0x96a4dac44108b9 0x123427149b783d6 0x26ee163860c9373) (w 0x14a4dec4410329 0x41e083810b063a 0x26aa18ec18d0875 0x8dc14f49bf831a)) (q (w 0x1ae404f847c9383 0x1ae61db858e813f 0x270e4b781690365 0x9724e2c15b1279) (w 0x1a40d649c7850e 0x6ca0d6c1c302b6 0x25644e4c01d0046 0x2736108820d1397)))) (q (q (q (w 0x12c24e7c6eb09cd 0xd8c37c49d182e6 0x1cb24e8c9d1092e 0x16cc2e185bd058e) (w 0x8ec11887130aea 0x154c0de85b10b7e 0x117418b833f05ba 0x16f2255c1b70956)) (q (w 0x274e2df84810d66 0xa524eac17508b9 0x12ae4e985c90956 0x274e0d98043032d) (w 0x275e0ba816f1356 0x24da4ecc47307c1 0x9ec14c493784fa 0x27760b6846093b7))) (q (q (w 0xcac16d80110051 0x4619c807707a6 0x50203bc41108b9 0x20ac2db42db8786) (w 0x13644ea482b8aea 0x275620f87b5096a 0xeb411b823b1055 0x116a415c3750b7e)) (q (w 0x1a4c41584b109b2 0x20ae20f85bb13aa 0x15d24eac23713b5 0x208c2ba49df8e5a) (w 0x8dc11d82610b6e 0x107c25884e5042a 0x7e418386de93c3 0xf4c1e7819906b2))))) (q (q (q (q (w 0x4d41488295018e 0x15d4167821b0162 0x111c47582c10b7a 0x17042dc85af0b76) (w 0x1172063c5b306ea 0x163c0988293036e 0x31c273826104fa 0x6dc3568462818f)) (q (w 0x9f42c781310526 0x25c20fcc4e704c2 0x1cd423742cf8b76 0x8342e181d506b3) (w 0x12f4167816d0806 0x110422385c507c6 0x7e42e3841f0b76 0x31c256848106ea))) (q (q (w 0x20ac4f0848d0926 0x73c4ed40c7883e 0x12b406385b703f3 0x31e2df882b13c2) (w 0x111c160833d0955 0x16fc09a845d08c2 0x8ec0ba85b70aea 0x12d42498215046e)) (q (w 0x16ec20f80c70f6a 0x170c0ed8358818f 0x5bc11884030b66 0x16ec47984b507c6) (w 0x171c25f8481083e 0x1ed406385b5091a 0xd6622084e2859f 0x85411b88230b6d)))) (q (q (q (w 0x23ac2ba85bf0962 0x13942708261088e 0x1cd421444ab8b76 0x7142e185b10896) (w 0x11844ee8403087a 0x12ac24683e308b6 0x16ec36285c50982 0x1a942df44298b6a)) (q (w 0x154c2db832f06ea 0x12ae21481d1039e 0x16dc352c2370961 0x15d42df8493108a) (w 0x117422388eb0582 0xcbc1ba85bb0956 0xb3c063842905ca 0x1f3a063c82b083e))) (q (q (w 0xcf416042cf826a 0xbac16f86988853 0x100c0bc81b28957 0x64c0ae89a28e6b) (w 0x20ae002804907ba 0x21340f3817b0421 0x14f41658027004a 0x1241ee85bb1056)) (q (w 0x16fc06e89de804f 0x25141a4847906d6 0xf742dd82f90582 0x21340bd85bd0586) (w 0x16cc165801b004a 0x16ec01381e10d86 0x14f2013c04907ba 0xd7c43882cb0696)))))) (q (q (q (q (q (w 0x16ec024802708fe 0xbfc29e402787ba 0x2152422c34b1057 0xaf416588450882) (w 0x9e1ee8027086e 0x14f2422c0050599 0x9c17f88450ffe 0x6cc0c9402787ba)) (q (w 0xf743ff82cc908b 0x260c0db808692e3 0x16c422a81a90346 0x6043bc818f007a) (w 0xb8c16e80270876 0xf744b882e102a2 0x27426c83aa85c7 0xd2c23c847f10aa))) (q (q (w 0xaf416582e30a7a 0xf7401388c912e2 0xf7416f8848804f 0xf742dd88af004e) (w 0xf744094027804e 0x9e01382e38d32 0x25c62da84bb0b95 0x277631483830af5)) (q (w 0x277e30983830af1 0x27863dc83830a95 0x160a4f1c22d0969 0x19ca4f2c37d0706) (w 0x279e4f2858b06fe 0x27a632e838d0b01 0x27ae0e08229053d 0x27b623a80a103d9)))) (q (q (q (w 0x199a4f7c2c707ed 0x161a4f3c9e713d2 0x19c24f8c66f06fe 0x6ba4f9c58906fe) (w 0x2640f649f58086 0x6ca4fbc211041a 0xc7c02949f593ea 0x27ee01385c693f3)) (q (w 0x1d4c25883631071 0x5cc0d94839896a 0x107c3a949fd82f2 0xdd425a89e693ff) (w 0x280e0ae83d89403 0x1afc2a981370b7d 0x1afe072824c826f 0x113c2754a0584d6))) (q (q (w 0x1af622786bc940f 0x99c504c1310525 0xf8e15883e29417 0xc4a48ac2af1229) (w 0x4dc4c3403f807e 0x210609f88408627 0x20224c3c9e513d1 0xfac38b48098922)) (q (w 0x2e615780b88e2f 0x25724f2c1310fe5 0x79404f495d8896 0x27a609a8872813f) (w 0x16b224cc27b0931 0x22d2506c6750236 0x9d426948b582ca 0xf7441082cc941f))))) (q (q (q (q (w 0xce42b848218d32 0x284e19c85509423 0x1a1250ac9d3035d 0x11c44f4a17858e) (w 0x286e02481929433 0x287e21b8a1d886a 0x1c1e3838a1b1191 0x138a051c0a30dbd)) (q (w 0x10442584a1b8f3e 0x268e4d184089443 0x19a2511c2ff0871 0x1392512c6650906) (w 0x289e25184810786 0x1392514c15913e9 0xc7c02a4a2b8dd6 0x28b600686dc80ab))) (q (q (w 0xe62517c91113c5 0x25c12d4a318e82 0x28d643d825a9467 0x1e5251bc4411129) (w 0x10bc22e4795839e 0x28ee3d084609473 0x3a51ec37d0b7d 0x5b44214a3f81e6)) (q (w 0x290e0ac81ae9483 0x29160e0829904a2 0x1c0a286c4fb0a19 0x6344c94a47846e) (w 0x292e079825e9493 0x44c09788070aa5 0x290a526c1310b6e 0x1a40da4a43838a)))) (q (q (q (w 0x294609e829c949f 0x7844218023041d 0x29564f383ce94a7 0x50252bc0bf01b9) (w 0x108c1604a59839a 0xb9c17284b494b7 0x29760f0849685cf 0x6ba52fc1650369)) (q (w 0x25c12f4a618f6e 0x29960ef820f14c7 0x1d1a193c32708dd 0x59c10647478706) (w 0x29a60b0821094cf 0x16fa535c1611345 0x7044a64a6d876e 0x293411a857494df))) (q (q (w 0x293613c858f0256 0x2092538c77900d5 0x163c13d85cb076e 0x20962df8a4d04f2) (w 0x16f4539c37d079d 0x2094230841f0b92 0x163c13d85cb076e 0x16fc52681cf04f2)) (q (w 0x171c01385c4904b 0x12d2526c4b70972 0x243c25a4835906a 0x29de20c8a758962) (w 0x6345374a79846e 0x1d2610f874894df 0xf44186819f0dbd 0xdec1bb80750526))))))))) (q (q (q (q (q (q (q (q (w 0x17419c819f8c92 0x8bc0ac82108dbf 0x73c0ad81ae94f7 0x1184223833e94fb) (w 0x113c33f4a7f88ba 0x136c3ee4a8188a6 0x1f76417841f0962 0xb02541c48d0961)) (q (w 0xb1c3f44a858676 0x5440c081ae950f 0x12fc25e86249513 0x2ec05685809517) (w 0x16d4057861c951b 0x2bc3034a8f8af6 0x1592546ca8d0af2 0x1a0a08ec11d0242))) (q (q (w 0x3d2548c61302a6 0x179a07ac0070daa 0xc4c4bc45e78fd6 0xcb2549c6330aca) (w 0x114c1638a9580ca 0x2a6605d8202952f 0x2a6e25c82ff0cdd 0xa4254ec1810345)) (q (w 0x2a8610d8a9f823e 0x2422551c15f0421 0x1940d34aa58832 0x114c2754aa788aa) (w 0x1dc20888389553 0x16fc05d865c9557 0xf3c24088d0955b 0x71c14e4aaf89a6)))) (q (q (q (w 0xabc15c88549563 0x78423e48558562 0xb1c228832a9567 0x22462208890956b) (w 0x2ade3038a8d0f1d 0x16f255cc15b0365 0x1d2c2cf4abb80b6 0x2afe1d78518957b)) (q (w 0x221a560c73309d5 0x63449b488784de 0xecc1d7851a9587 0x20161c48804958b) (w 0x27da55fc3b3157d 0x1b9c1484ac788ca 0xf4c16b849e9593 0x29c1a642d78712))) (q (q (w 0x2b2e07986ce869b 0x1bda10cc21909e9 0x63c0d84acd8322 0x1cde0338736959f) (w 0x167a4b7c96f1345 0x12741e74ad1876e 0xa4440284f5158a 0x2894268449d9256)) (q (w 0x2b560db887c95a7 0x2b223b0c7610cc9 0x2b5e318812704d2 0xf7456cc15d12ed) (w 0x2b7625d8ac095b7 0x1d843318ad715b6 0x18c413484bb0c0e 0x2a842c047618302))))) (q (q (q (q (w 0x1d8432e4adf8c0e 0x1c3c3a947618b7a 0x2b5c56e81c507da 0x16f432e8425098a) (w 0x1d8630e876115af 0x16f456ec35d0cb9 0x18c43738ae184d2 0x2b761348adc95c7)) (q (w 0x23ac22182f90871 0x107c25a4ae58c86 0x86c2c08ae515cf 0x2b8c3318ae1042a) (w 0x1182570c6310c0e 0x2b5c5704ae3838a 0x10ea3b0c61d0ec2 0xd2c1d286cf031e))) (q (q (w 0xf740e4847f1386 0x1d84399844d0cc6 0x2b5e09d8826874b 0x274e0ae89d31299) (w 0xe9630e83a51039 0x2b5c570c6bf0b3d 0x2a241024ae58976 0x12ec5728a8d0496)) (q (w 0x18740e4860703b6 0x85455b4a898cca 0x1874332829915ae 0x984135859f0392) (w 0x2b5a544c61d1512 0x2a242de4ab78382 0xe963b083a51513 0x4842cf8ab70b01)))) (q (q (q (w 0x279c1e94ae58236 0x279c2514ae98cba 0x2bb6093865c95d7 0xb02276c0b709d9) (w 0xcec19e88eb1112 0x12ec50248898fbe 0x199c56d8662940b 0x804399821f089a)) (q (w 0x2adc54685810c0e 0x2942577ca050b3e 0x2bbc2de4a51838e 0xe940ea84bb09d6) (w 0x1d8454487610c3a 0x1d8620f8a82874b 0xa44544c2150dce 0x26d2578c63115df))) (q (q (w 0x11343314af3882a 0xf1257bc44115eb 0x198257cc4e71186 0x198c50a844b02ba) (w 0x190c57c8afb8882 0x2bc413081c515f3 0x2bc257ec3a50cd2 0x2bc61d2866904c2)) (q (w 0x110457fc8970cc5 0xe94334861d09ce 0x2bc41d286690786 0xe1428d4afd95fa) (w 0x1234373835c9603 0x2c1646883ce9607 0x1392583c8c30dd5 0x2c0e318865d1606)))))) (q (q (q (q (q (w 0x99c581839b08f9 0x2b22581c6310b3e 0x167c1338b03091a 0x187457e8af10c62) (w 0x2bc62de83a50cd2 0x120424687550ccd 0x1d5632e85810c0e 0x2bf6275823f0401)) (q (w 0x1992581c44507b1 0x2bec2704b09914e 0x136c20f845c9617 0xdd446d4af995f2) (w 0x2c3e2258660961b 0xa443738af91615 0x2be631883a50cd2 0x19a2585c44100ed))) (q (q (w 0x19a427383a515ee 0x2bde57c8261074a 0x12d2584cb090c39 0x111c588c41f11d6) (w 0x2bdc5844b138476 0x93257bcaf1038a 0x99c35f4b15897e 0x16f43188af70b3e)) (q (w 0x2bc433281db097e 0x18c235fc61d0c0e 0x2b243184af78eca 0x2bdc57c8ae0962f) (w 0x7542de861d09d2 0x10645814ae18d7e 0x28454188eb08f2 0x1f0c0f3823b0f6a)))) (q (q (q (w 0x190c5848b17091a 0xe9435f8ae10cd2 0x43c09c89f895c3 0x2404e80950216) (w 0x139c23989ed12b6 0x99c2cf81e909ca 0x187435f8ae104c2 0x7a631883a50cd2)) (q (w 0x7540ed8af10cc9 0x16f235fc6070c3a 0x1e3c33249ed95be 0x19a43aa84e493f3) (w 0x7a431889ed04c2 0x2a3410d89f9074a 0x181c30e81e90b02 0x19720f4c5bd0c62))) (q (q (w 0x12342598375079e 0x2c543324755875a 0xa4410a86e70eaa 0xf0c2cf80e50c62) (w 0x99c4b447558b7a 0x1afc0f486310eaa 0x2bb41d286690c3a 0x42a0f4c6310b7a)) (q (w 0x12043c146bf814a 0x27b626086628eab 0x275a4fcc48d09c9 0x2baa56fc17b136a) (w 0x2adc14c82150f22 0x199c1d2866904fe 0x2bec57f479183d2 0x2b8630e84e10f06))))) (q (q (q (q (w 0x1394240823515d5 0x8541d286690cce 0x2ba2575c1e90532 0x28540b98461065e) (w 0x2b7c14f81130f06 0x2bb60f483a50cd2 0x2952578c643160d 0x199252ac65d075a)) (q (w 0x66c0394af7897e 0x16400882190052 0x102c33087330942 0x120426d845d0892) (w 0xce42eb865f15c2 0x2b94324838900ba 0xed427e851b09ee 0x19241c4838507a2))) (q (q (w 0xa7c09f85630672 0x197c32080c5046a 0x2bb2008c66915ca 0x279c10f84a30902) (w 0x2bac2cf80110b02 0x7a40e086070f22 0x16f4333865d074a 0xa626f8af08023)) (q (w 0x295401482350531 0x7a400881c115ca 0x16f432e83a50cd2 0xa620c8a828023) (w 0xe9433488ff0021 0x2b54334401183d2 0x1c3c41c807680b3 0x17ba039c6610c86)))) (q (q (q (w 0xc6c160419b88aa 0x66a0f4c45f0e82 0x2074334419b8022 0x93a1d2c19b0c3a) (w 0x2cc27644f78976 0x1c3e0a683f489db 0x16f23c8c14d07f1 0x18c432e86e706ba)) (q (w 0x26d420e885294ab 0x2b5632181b70882 0xe54475844510a5 0x86c37a858115c3) (w 0x199456a828f042a 0x2aa426084bf0cc6 0x181c30e864314aa 0x18c41d280110bde))) (q (q (w 0x66e0cd84ea95ab 0x2202572c1270b79 0x54417082c10922 0x22061ee897e85c3) (w 0x130425f86630cca 0x2b543308a550336 0x122a52ac3a50c3a 0x11042734ad586ae)) (q (w 0x13043318aeb8786 0x167c13083a50336 0x18c430e8a5504ce 0x2bb63ea879694ab) (w 0x2a1646188091509 0x2be62208af188be 0x6dc32181bb0ac6 0x18603085bc8377))))))) (q (q (q (q (q (q (w 0x2bee20581cf1369 0x6ec0eb80630b79 0x19040d481a300c2 0x9140a985d70cbe) (w 0x130425f86630cca 0x442f783a509d2 0x7fa030c6070c3a 0x442f7860702a6)) (q (w 0x1c3a030c19b00c2 0x6ec031c2190a62 0x198c2eb865f0346 0x18a0d1c1530cca) (w 0x2bec03081a30306 0x181c2eb865f02a6 0x29541d280110bde 0x130433184e90cce))) (q (q (w 0x18630e819b097e 0x1df2031c0650bdd 0xf7427481a90302 0x12fc33284c10cc6) (w 0x16f403183a50bde 0x66c30e80610cc2 0xf743f682e10022 0x198c33280610cc2)) (q (w 0x190c0cd84c1097e 0x1a92008c3a50c3a 0x23fc00840618832 0x117a008ca55074a) (w 0x2a342de40638882 0x66e1b081e88307 0x68e23c834b03cd 0x16f43348add0c39)))) (q (q (q (w 0x2fc1ee89a28377 0x11340b3895f0cc6 0x187440e80110e66 0x199c1128581042a) (w 0x21f40dc849c83af 0x24c20f4c2690976 0x7a42f74219957e 0x19042de812703ae)) (q (w 0x19a432e85d70cbe 0x75e33381bb0c3a 0x67427a82d71589 0x12ec378887d09a2) (w 0x197c320812704d2 0x199c30e865d0bae 0x75c51285bd0cca 0x19a433381bb0446))) (q (q (w 0x75e20f84608377 0x91627e8525071d 0x10a216bc21506b9 0x16430e42e18676) (w 0x1cc1f68ac080b3 0x12ec02c8291042a 0x6ec30e866904d2 0x1ce4e486ce80b3)) (q (w 0x257c10689f51395 0x16431841bb82ce 0x16632e863115ca 0x27321c7c1c515bd) (w 0x10a60ac83a593ea 0xe3c3218525838a 0x230c4e745318022 0x21f619183d28e1f))))) (q (q (q (q (w 0x17ca298c53100b1 0x5644fb49cb91ae 0x295605e86ce939b 0xf12560c1791505) (w 0x1bd454189f905d6 0x14c629885ee95bb 0x28761f08a1d0ef9 0x25a256fc7990c61)) (q (w 0x187456f84e71416 0x16422086310cba 0x6f456f4969836e 0x1244160833b0ac6) (w 0x273c14083c50f06 0x190c4b480631186 0x14c402c84410c62 0x110429881a1143a))) (q (q (w 0xcf43cb43c580b2 0x1c1e22087068f2f 0x1c1c33284bf0fd5 0x14c40d0861d078a) (w 0xeb4272405980b2 0xd5424543c584c2 0x281a1aac4a1094e 0x198c30e848b8982)) (q (w 0x104c19e846092d3 0x14c402c89689417 0x14c619d85f280b3 0x12d22f9c89d0581) (w 0x105e1198417072a 0x18c432e8ae500b1 0x22761ba86f480b3 0x23f24b4c26909ed)))) (q (q (q (w 0x20e422e48fd83c6 0x4411480589073 0x1eba50ec059100e 0x2b7e31f87af837a) (w 0x185457fc21d0521 0x11343434b038c7e 0x2c560a884ee9613 0xa4c10b81bf029d)) (q (w 0x2b1455f88870522 0x1a4419c8b1787a2 0x195433d85e10c7a 0x1f9c1be837b0dda) (w 0x6f43bd4b198226 0xa4c35481a49637 0x1c0b283a48d53 0x2c7e50883d2963b))) (q (q (w 0x1e643a1c18b0e85 0x2c8e32b84289643 0xf4427584cb0525 0xd40de833908aa) (w 0x152a591c37d1646 0x6dc39f86ab1642 0x1a0c1618406964b 0xce422a8ab50656)) (q (w 0xd402d817902da 0x1a442e48b23164a 0x2c643f3837d0c7a 0xf3a591c113028a) (w 0x13362518291099a 0x44c2ac8b25843a 0x2c9e1be855d0ae2 0x2ca658e8a290b39)))))) (q (q (q (q (q (w 0x2cae42187230ad9 0xf4c197846102e6 0x2ca6594855708aa 0x1cfc3558b210b39) (w 0x11545954b21836e 0x2ca4590855702da 0x1cfc2ae8113028a 0x15c42b7837d164e)) (q (w 0x26bc31e45579646 0x2c8e593856e9643 0x155e2ab822f1632 0x24761be8b251239) (w 0x165258cc0670dc9 0xa1c12d4b2793ca 0xf4c19787e29657 0x247430a821d0fc7))) (q (q (w 0x241c344491d86fa 0x70c1438993031a 0x241e48e86910cae 0x2cb608985570272) (w 0x1664597c37d0fe5 0x1222598c63f0c7a 0xc2426a84d7096e 0x24c427a85190a86)) (q (w 0xf443a581b9042e 0x27941bd83770526 0x16ac30983b704ea 0x195433d85e10d22) (w 0x2cc45968035123a 0x12262ab81390226 0x62c03381590369 0x1cfc4f28549165b)))) (q (q (q (w 0x2cb436b4b338d56 0x1aac39f837d1666 0x62c0338928965b 0x1a442d5854b04ea) (w 0x24a639f86ab165a 0x83412f81510ead 0x2cb625b849c8eaf 0x784599c7230b51)) (q (w 0xd403284550eae 0x11545298b32966b 0x163c59a80f30a92 0x2cce49480350e7e) (w 0x205c14389170a8d 0x2cd60c885c4922f 0x2cce1be89e51665 0x1b5a59bc191138d))) (q (q (w 0x1a2c59b8b39902e 0x1a3c2758b3b897a 0x19422a875703c2 0x172c49480350e7e) (w 0x10ec3454b3d9666 0x5ac27583e1097a 0x1a3c107821104ae 0x1b5c22a8a53017e)) (q (w 0x2ccc59e80f30752 0x2cce49480350e7e 0x1a2459ec44f1109 0xd4529800f0ffa) (w 0x1c8a59fc6910cae 0x1c8a5a0c689089e 0x8440b5868308a6 0x2cdc5a04b43817e))))) (q (q (q (q (w 0x2cfc3468b430a96 0x1a4449480350e7e 0x24a608981391666 0x28fe32b8a53147d) (w 0x10401d8765010d 0x2fc1e8854b065e 0x1a2201dc1130196 0xf8421d82c712ba)) (q (w 0x152c0b583a90d06 0x95c07981510d1a 0x28fc01d820f0422 0x16ac1db82751252) (w 0x4e40898b330d22 0x44c2448b310e7e 0x12262ab81390077 0x2cc41be82150999))) (q (q (w 0x13343f1863e899b 0x16aa266c21506fa 0x18f43f1c6910e96 0x1224494c215099a) (w 0x122608985570272 0x16fc05d87670ed5 0x18cc30486ef01de 0x16c54081a68aaf)) (q (w 0x5440b08191037a 0x1cfc10686db0dfe 0x1d9e12f822f102e 0xa4c185819d0fb1) (w 0x268a185c92b09a2 0xd433686ab02ce 0x11bc1ea845508a2 0x19c4241822f09d6)))) (q (q (q (w 0x1d9c0ea81e112a2 0x18cc2df85650ce6 0x19d4089855701de 0x1bbc3a5492b8912) (w 0x24ae4958144947f 0x19d43198a3f0b41 0xc2c436849e947f 0x134c26881b7087a)) (q (w 0x254433884830526 0x19ac595830b83c2 0x168413a86450bb2 0x1b6a269c6750c66) (w 0x83c436c0bf01e6 0x19ac1858b3f8e7e 0x168413a86450bb2 0x28fc26988ab0cea))) (q (q (w 0x19d449581390b42 0x44c24486330ce6 0xfee1fd8ae68617 0x1c5c268843d08bd) (w 0xdc419782a705a2 0xecc0db83d310fe 0xdca244c0bb075e 0x176a495c2a3054e)) (q (w 0x2afc225814f0822 0xfa40ce892b087e 0x12cc25a848109a2 0x85c244837506f6) (w 0xecc1d783fb0176 0x126c2758293155e 0xf4c1928370829f 0x52c23744898176)))))))) (q (q (q (q (q (q (q (w 0x2b1421f84f5084e 0x120426883e9033a 0x12241ba837b0966 0xfec05d82171256) (w 0x13ac1d983af0526 0x53e1ae814f155e 0x10fa1fdc1bd0349 0x135c1e8819d0612)) (q (w 0x176e19781d6833b 0x2d0614981b707a6 0x2d045a1c37515cd 0x2d0e5a183ce9683) (w 0x53c5a0cb410996 0xeaa0a7c30b0226 0xdbc0878341007e 0x4e4573837501a2))) (q (q (w 0x53c130830b0176 0xd40c689fe807f 0x89c14a81b70d2a 0x126c06284fb0a16) (w 0xfc2ac85cf0c16 0x984139826f04ba 0xc2c09c8113029e 0x34618484ce807f)) (q (w 0x243a01fc0ef007d 0x1c6c25884b5004e 0xc2c275871d0e56 0x21a41d5414f807e) (w 0xce41ba84b308ea 0x1ad44c183fa844f 0xf4c113825f0302 0x170c0778339058e)))) (q (q (q (w 0x12dc52685c50b8e 0x154c0a784e90972 0xc2c089823d007e 0xfe185823b0272) (w 0x12d20a7c50d04ed 0xf4c113c3750e12 0x44c508805d156a 0x172c09c85710616)) (q (w 0xfe185823b007e 0x12c406681730421 0x9de119826f8966 0x78413b890f15cd) (w 0x33437c43098466 0x8cc184820f041a 0xfe01f83098616 0x12cc06e848f10f1))) (q (q (w 0xa4c10b893087f7 0x16442ca85190522 0xedc1d784cb0b46 0xa9c1b883cf05a2) (w 0x2c9a285c3d306de 0x1154275850b0176 0x2b9c1ba88eb0606 0x1c12b81ad006a)) (q (w 0x2abc25c864e8a17 0x143c1db82750876 0x7ac28585490d86 0x2761d4809d04ae) (w 0x272285c275155d 0xfc0a2811301e6 0x12dc343450d8616 0xa1c12c45918972))))) (q (q (q (q (w 0x16941ee85a690d3 0xedc2758451089a 0xfa40ce4b279686 0x107c41c43e989ae) (w 0x1a5a5a2c1b709af 0xd42d28b47858e 0x16542d3818d07ba 0x13a425c8b43076e)) (q (w 0x2c9e23f83d5164e 0x11444878a210b49 0x2d0c1db84eb15ce 0x2d2e0e884d69693) (w 0x2d2425b8547000e 0x11c1d380f1164e 0x10fc4184b2790d2 0xddc22683310966))) (q (q (w 0xf3c2d1837506f6 0x2abc13a82731256 0x9ce05d84eb07a2 0xc2c089850d164d) (w 0xf3a21fc03f028a 0x941fd4227844e 0x11cc20184090952 0x143438484b08a1b)) (q (w 0x293c01a81530d0a 0x75412b820502a2 0xb1c42e450d8056 0xcd4198837708a2) (w 0x126c1e883cf044e 0x1a2a113c67d0cb2 0x1144226868507ba 0x217646d83d89063)))) (q (q (q (w 0xdec28c84c3084a 0x130e33e8659047a 0xdc45a4c2c70e11 0x101a261c4b50986) (w 0xdc41618a1702c6 0x13ac26183750952 0x89c1d883b51062 0x143423f847d07aa)) (q (w 0x58e05d85ad08ca 0x2b9c342890f1441 0x5fa113c4eb08a2 0x5440a981b70e12) (w 0xd403281a9034a 0x13a425e868b031a 0x18544348181044e 0x6342fe42278d1e))) (q (q (w 0x130e22684550d16 0x58e0b181eb044d 0xe9c07886d70056 0x44c21f861501e6) (w 0x89e01f81450616 0x89a21fc74b0b29 0x1c6a113c30b0476 0x23aa286c71d004e)) (q (w 0x10e423984b30886 0x17142dd82570876 0x21a434b86b49063 0xb1c418847f07aa) (w 0x12e452685c50b86 0x172c11e850d09d6 0x12c439584ea9063 0x20c42e384b70f7e)))))) (q (q (q (q (q (w 0x9d453683a9074e 0x22ac395c5cb0b1e 0x89c2e5858f0b66 0x89e01f830b0226) (w 0x6923dfc261155d 0x20c603282010516 0x9740c0818d006a 0x1c5c0ce4a6d84c2)) (q (w 0xf3c19a833106ee 0x85c0cec29307a2 0x169c53682910e2f 0x75405d859b0b46) (w 0x166e25c84e91656 0xddc259848107d1 0xa4c1e7837506f6 0x168e13a83e99256))) (q (q (w 0x119413984b90b36 0x271a2cdc0bb0936 0x168c2d44b4d831a 0x166c13984b9096e) (w 0x72c44442738176 0x5442d280350e52 0x13ac102845108aa 0x166e05d8b2b03aa)) (q (w 0x268c0e5842d00ed 0x5442d285a7006a 0x814228844d08aa 0x1405083ab09d6) (w 0x2ec59581eb03aa 0x634527459b8b36 0x54c44485a4949f 0x5440db8a4f006a)))) (q (q (q (w 0x152400382050526 0x2cac59b81d503ca 0x132c2d385a90176 0xedc2cd84b9096e) (w 0x514113811304e6 0x142a139c30b007e 0x262a285c595076e 0xbe41d5847508ee)) (q (w 0xfa405583fb11d6 0x79437280070056 0x9d41db8b2b166e 0x184425c860f0b2a) (w 0x44c139850b096e 0xfc0a282270616 0x166e0ea885e84e7 0x9cc10a8b2b087e))) (q (q (w 0x9ce113803f0226 0x9d4275888f0e35 0x12d221fc1130b1e 0x23ac160888f8846) (w 0x11d41d582f9149f 0x107c2584475891e 0x2cac23ac475169f 0x171c25c85c50b76)) (q (w 0xfc185843f096e 0x163a5a8c273044e 0x44c5a882150e96 0x9cc35c8273007e) (w 0x130c4e34273807e 0x2ec4184b5189d6 0x2d4e0e189c49063 0x20c42fe818b0dae))))) (q (q (q (q (w 0x60425e868f03ca 0x984536825d0d16 0x17f60ea80bb09d2 0x1a3c0f289c50dad) (w 0x62c0e1868b097a 0x22c45364b55831a 0xdec1b848b184c2 0x24c414942c5858a)) (q (w 0xa1c12e8b55006a 0x2cac2fe8291042e 0xb1428c85e30cfa 0x19645a183b1076a) (w 0xdee05d85ad0cfa 0xdec10a859b1655 0x18545a88113028a 0xc2c01f822704e6))) (q (q (w 0xd2113c2730b96 0x152435582738fd6 0x8cc55745fd8e7e 0x3cc2fe8275076e) (w 0x2caa2fec1130466 0xac52b4a6d83c2 0x297415c836b001e 0x295e119873f0966)) (q (w 0x19c0c589d10369 0x3344af854493a3 0x1aac4e88a5708a2 0x8cc39f8455006a) (w 0x2cac536814509d6 0x294c2a445fd8bfa 0x205c2a34aaf8b52 0x2d56119873f03c2)))) (q (q (q (w 0x83c05583b707d1 0x3cc557827516aa 0x12e4119873f0226 0x1a1a557c5fd096e) (w 0x12dc5578a6d122e 0x8cc39f85fd0972 0x1cfc0798b388bfb 0x2d4448bc5fd0466)) (q (w 0xc2c01f82270bfa 0x245c536868f1676 0x89c119873f0bfa 0x217a01fc30b007e) (w 0x2c3431b4227842a 0xce402e8ab507a6 0x44c09c85b70aba 0x13aa48bc1450bfb))) (q (q (w 0x72c3ef4aaf8e4e 0xf44228832f0c6e 0xedc0898aaf09d6 0xdc2586c63f0b32) (w 0x8544d3847311a2 0xea442f89250876 0x23460ea80bb04ae 0x1b64003822708e9)) (q (w 0x7540f288d1166e 0x1a5c01a44758b6e 0xf740c68637134e 0xe9c23f886907aa) (w 0x18e431d84751656 0x2c3427484b9096e 0xc2c30085fd122e 0xfe184803f0c7e))))))) (q (q (q (q (q (q (w 0x12d420388e50369 0x814208818d02a2 0x113401a866d0cde 0x13ac10a845508a2) (w 0x16fc05d81d50402 0x7143a943098c12 0x19bc225866d0822 0xd40c6847589d6)) (q (w 0x97c12d826112f2 0x44c0a2830901de 0xfc2b286330616 0x97c58a81ae8613) (w 0x6dc01a85fd831a 0x3bc458829312f2 0x19bc55685bf028a 0x159418484e90972))) (q (q (w 0x182433a86330226 0x1fc4a04309807e 0x10440e5818d08c2 0x1144226866d0cde) (w 0x1a5e3f5803509d6 0x54c16385130f21 0x222410b866d125a 0x19ac14981b70e96)) (q (w 0x19c413a86470bb2 0x3cc0d686c28f23 0x12dc3388647138e 0x19d425c866f031a) (w 0xd40c68869035b 0x12e425b866f0f22 0x4e42d0869709d2 0xc2c08986090612)))) (q (q (q (w 0xc2601f86750c66 0x83c07580bf0db5 0xe923b3c73f0ece 0x9dc0ac890f0f6e) (w 0x1d9c0f087eb006a 0xfc32386330b7e 0x514184830b0466 0x51213bc03f0aca)) (q (w 0x9dc4a885bf0ece 0xfc33a86330aca 0x9de18583090466 0xd435589d10db5) (w 0x8cc39f81e10fd6 0x83c4368b2a8ecf 0x4e4119873f0ece 0x3cc52986da8ecf))) (q (q (w 0x12dc4a88b2b0ce2 0x19d413b81390ece 0xc2c119873f007e 0xdd4552403f8612) (w 0x44c3df8a4684ef 0x169453785a68613 0xc22185c451089a 0x4ec11c830b076e)) (q (w 0x1a14385894c8613 0x68418484c308a2 0x100a184c27309d6 0x6ba185ca2108e6) (w 0x1bb41e744c384a2 0xf3c1be856e8e17 0x284c36047b7933e 0x284436047bf8b56))))) (q (q (q (q (w 0x1efc1db886d8d22 0x234608988b18f6e 0xc26184813f0276 0x75a26bc1cf09ad) (w 0x107c46a41d7839e 0x102246ac3cf06ea 0xb0c1ba83dd0df2 0x2ad419583d30b4a)) (q (w 0x284c2d385a900ba 0x12e425b83b70aa2 0x9dc34248e589d2 0x284402e8ab507a6) (w 0x44c46a88e50ae2 0x8e4184813f0276 0x1ae44cf855284ef 0x4ec08982770b96))) (q (q (w 0x4fc09d88d1027e 0xd2184c03f04ef 0x1ae602b805b0e7a 0x1c02185c4110615) (w 0xd4337873d8382 0x234627587eb089a 0x17c40a9830b0cd9 0x12e4337873d02a2)) (q (w 0x19b239ec15111a2 0x114401a866f14de 0x12dc27587eb089a 0x1c0a39ec73d0ce2) (w 0x812261c1c90986 0x182405d86750e7a 0x11e239ec1d50b7e 0xd0406e88c706d6)))) (q (q (q (w 0x6c1b8837306ea 0x268c20482c3004a 0x130c01a401b87ba 0x231e0a881530987) (w 0x6c46ac4b90cdd 0x130a00dc67511a2 0x6c33884b70fd6 0x8140a888c70cda)) (q (w 0x182405d86750e7a 0x75411381d50b7e 0x267200dc6090b7e 0xd4337818d0392) (w 0x191c27587eb089a 0x130e1ee8976844f 0xfe417881810ff1 0x54c1638a970352))) (q (q (w 0x1be425488e08e7b 0x191c1ee84c31316 0xd4437083908ff3 0xcdc199837106e6) (w 0x19c21a8cab5058e 0xd4425b866d0ff2 0x17411384b90cde 0x191433580c50936)) (q (w 0xd4630480bb0cea 0x6340e4899b0755 0xdcc01a82f10682 0x191c163873d065a) (w 0xe462b2805d0176 0xd7c1d3849904b5 0x19b41ee847f08f6 0x13a425c866f0722)))))) (q (q (q (q (w 0x89a1c8c675044e 0xd441c88671096e 0x16fc30485650cea 0xfc09f83090036) (w 0xd2113c03f046a 0x254411587eb148a 0x1d143ab43918cea 0x1ae412f81910dfe)) (q (w 0x2fc36d8159167e 0x8ac106873f041e 0x15942df82270722 0xfe01f813f0612) (w 0x2d0a113c419080d 0xfc0898309875a 0xeb4089899e8d73 0x87410046e1807e))) (q (q (w 0x185434888c78176 0x1b8459148d18c7e 0x241c59846e18d72 0x44c35c86e10272) (w 0x247459848e584e6 0x12e425b8716920f 0x184c13a88e50522 0x241c32a867b0b56)) (q (w 0x4e435c8b3111a2 0xfc1d681130dc2 0x23ac44746b983aa 0x514370c3c1077a) (w 0xdd44f247178b76 0x81405583fb11a3 0x14f435a802b02a6 0x170c0f289c7166e)))) (q (q (q (w 0x12dc52685c50b8e 0x1cac2c7843f0972 0xeb411e87170272 0x16dc2e581d5007e) (w 0x1722015c6b90b66 0x1ae401583fb94e6 0xae01f83ad0226 0x10fe08180fd04b5)) (q (w 0x1f1c259837507fd 0xac21f839f04b6 0x1f2c34443ff807e 0x1fac01a818d0d6b) (w 0x1ae6483868d096e 0x2cc435c891d0d21 0x11f412f811307fe 0xe6c1cf825b0f8e))) (q (q (w 0xae01f802b087e 0xaa1ffc4b90c29 0xe7c59546b98476 0x217c385443f887e) (w 0x85401f83ad0226 0x1ae601586b903aa 0xeb4089823b07f5 0xfc015843f0d72)) (w 0x57 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,13318846477486608433158),(8,12483739734),(13,623980117370530101522951045207),(19,133606435250206),(20,1139547611231740088),(21,623979815139075187970052726871),(26,1425454),(29,343045835818860992655483332441116320211031),(31,9298149907882778501207),(42,130302598029450),(44,12886425686),(48,136905574113473),(49,139103993200816),(57,6494042126903478927446),(59,136905037242544),(72,12470512452569527910470),(78,12505133101256608593350342935778710382728597200421781487484959),(79,1099011912359174291),(81,16616891588724640790027769954500288533),(90,517961790601289747),(92,1139547611231576264),(99,16980582430),(104,4612235521359776194637),(122,107214867226682),(130,121508719665298),(131,56825417187140972093505674),(142,79167052046361),(150,292766414593564689),(155,9664208929),(166,194621209395299),(167,307039355139028688265558638620),(171,1324114368627269638),(177,56998293768630561959699090760206651539866529795792460631219071740862229905439),(187,106115221422217),(193,100065759379479),(194,264949393987766175309473398790),(196,128101225758776),(205,995414828620726448),(206,11419319741545964501228017914599404471852951044128),(207,9135466937891829281239810894720436752733215793166),(209,9003105606937009897651),(214,5111642645619193322438276953366624),(221,8523269561548874842287),(235,16711811265),(236,136355885326525),(238,11289920815357093109778),(244,20771641853318679109707976815784771616),(249,4538425995178212163602),(251,20605488388510002600252167781001789506),(252,139101174456504),(268,170157800778040553344717729201773397532706),(275,136904701427878),(290,2434136767347830231678982132613144),(311,9187577528183787102361),(313,1425530),(315,76169447921195741166182487),(340,194621209362531),(345,14794739153262386675778),(354,53332153016342),(356,544983389170819097),(358,13423403142),(359,436899747228819481),(363,833219261740056607),(365,1139532212565377168),(368,116562259886225),(369,133606435250374),(371,136903225057464),(379,1486246156249423882),(384,128656552321162),(388,1121517815598948384),(389,9187573050422750240934),(392,138554170278091),(393,12886081569),(398,1058470170803527855),(403,75264192388990276721197106),(418,977334450822586399),(419,1522279351851835410),(422,8929174477518729814162),(424,2810232848323730435067035469178719612457705489),(426,112434676561689027270869044),(428,139104597401788),(430,436884902009831455),(431,133605831123122),(445,12656163607786791153640181842133406485588153598356380767748127),(455,139100704678063),(456,76169447921207837539377248),(464,8929066404872709161106),(466,7158165463547868733606),(478,121509458231453),(482,139104596238397),(492,15705358563),(493,74957828291419568188260376),(495,139104933011672),(496,16242229475),(497,16242262243),(498,136355885244595),(500,338951812232721435739230918589338391674902),(510,8597223194669492920498),(511,1135007169910759478),(518,197919140266056),(519,197920146923592),(523,1121523314298642585),(532,873799495061995695),(543,9298154414232929976481),(548,15839584449),(570,9298280538111434768480),(578,101709188136992),(580,33551270559020858906771487),(581,7181131823),(588,9150688559029829476539),(590,170161456641824131067344672765601839857696),(597,1094503917571219657),(609,1121529913650503846),(614,5111781296414971834888599043235872),(617,41874576552913639922248684234984841248),(619,1135044008315723960),(622,76473524203656097062863002),(630,117570471175457090184601610),(631,98409981984790),(632,121502545149984),(633,1747451634491162658),(634,1842027226665943074),(635,562982942729912346),(636,1769969632628015138),(637,1805998429646979106),(638,14499591248083033849922),(639,14757953772949051621434),(640,846779546028261515),(642,3186995),(644,297135834677153679078179749912),(645,41375953782829905470567902559160680480),(646,16308363294),(647,124804368777350),(648,282282369181081207639739269186),(649,3187043),(650,307039356319737415769300418588),(651,3219829),(652,14942313105852063088706),(653,15052993570294320398402),(654,12212194982943049449538),(655,3187027),(657,56630755123222),(658,106664977424559),(659,103366643826845),(660,3318109),(661,80273610948643),(662,3285347),(663,80273610948675),(664,76473745632138427104772241),(667,436896998114123801),(668,215511326310472),(669,80273610948709),(670,80273610948638),(672,136905574113463),(674,1035908187906162790),(675,1089951383434608754),(676,702641815480746012),(677,1116972981198831736),(678,1053922586415644778),(683,614076294824792143568011190304),(712,133056611459195),(713,9335147005213866090698),(717,806192165813674015),(718,657604719695413264),(721,338951812232721435739230918589336512602134),(742,15570960529),(749,16711549009),(755,102266259324986),(761,4462635252792845092617313580171417),(763,139104865837273),(765,76473524199153047258488986),(766,71031291777372783406145558),(804,53332219781137),(841,121510599205058),(842,292764765259038737),(843,9187320810358092808288),(844,1094503917638443206),(845,436897547735801887),(846,100617260687510),(847,12282380438),(848,15839617219),(849,119311240405195),(850,136905574121665),(851,1058448728514674830),(852,463036122395363842618812530702),(853,828762948495417479),(854,114905475383328),(855,139103993274569),(856,1094478076094898346),(857,544999333096513592),(858,136355146317944),(859,128656552321195),(861,436897547735474193),(862,481917598943272974),(863,66497856775238581778325651),(864,544988887064903712),(865,8965991420966902775942),(866,139103993397456),(867,1139547611231568050),(868,139103993348298),(869,851266649557827642),(870,136905573990601),(871,80273610948694),(872,106663165255814),(873,851266649558089786),(874,86322065752122),(875,1134987379708313724),(876,864771402066083904),(877,80273610948704),(878,837749804301860922),(879,136129065422557340740153045025876571578385),(880,9187473950889982795929),(881,100065961238662),(882,819735405792378934),(883,1116998272918667321),(884,1040432131183337622),(885,139103053611202),(886,136351656386614),(887,1116998272918749241),(888,563016481593065532),(889,14315123807345938333762),(890,1139547611231617208),(891,103366643761291),(892,136903694680231),(893,1139516821147631770),(894,103366643826827),(895,6899852479376994861102),(896,1058448728581857446),(897,106115490054319),(898,1139547611231699122),(899,9335147005214604083374),(900,1135044010932404326),(902,1139547611231748312),(903,1139540461117472944),(904,139101979672721),(905,15503769775),(906,1139516821147631786),(908,1044962120432017583),(909,15435948062),(910,15704383518),(911,1135007723424800798),(912,1134992872366907451),(913,8389550190),(914,8929061886975671803965),(915,105564794118208),(916,15503745190),(918,436896997308817433),(919,783706608773414958),(920,864739511664902166),(921,15435948118),(922,1040455770481934478),(923,842269899086766219),(924,13960085671),(925,106114617491598),(926,581865067724589254096365805582),(927,842274297670213779),(928,14564270256),(929,846779546028187787),(930,128654538301536),(931,4612231017210057261081),(932,544983387358937113),(933,562985691307573277),(934,544999332425170969),(935,842261651407437968),(936,6494024117452704669832),(937,138554170474672),(938,139103993299061),(939,463045192032744552135454482446),(940,8633918497494601515146),(941,2028448957264014187361744988487686),(942,12953551008),(943,15839395889),(944,139104933011640),(945,292764214899187734),(946,97311141625888),(947,41875732662641658382291989379656138848),(948,103908211359776),(949,6899884008967802126368),(950,91812979466262),(951,1062963865631260704),(952,1116976274834137143),(953,9150422825756194070571),(954,1058449279075721355),(955,544999332425162777),(956,129207784038539),(957,544971292731113504),(958,139103993348266),(959,292766415130460189),(960,9335043357540847386656),(961,139104597401820),(962,864757652734271518),(963,1116999922856960055),(964,4058747597217511890958),(965,252231819058208793),(966,544965794837291033),(967,517946396499173398),(968,186337897966423315015767609146376231960480307592036381),(969,134706416476306),(970,12953551031),(971,129757875871889),(972,103908211294240),(973,6899847980170783096864),(974,2312442309423725647719788750356546),(975,134698295296056),(976,128101225529400),(977,1139544860908855483),(978,134698295427128),(979,9150449786876590481433),(980,1933520),(981,1103501219409182857),(982,1135044011537137865),(983,495431696293117969),(984,6899775868149443117078),(985,136903694680169),(986,16712106200),(987,9150233632238767628320),(988,684627416971264024),(989,1094477526070509718),(990,1094477526070542490),(991,74959156848829684705919004),(992,1139539912905294018),(993,1139547611231781084),(994,463901001544753174),(996,14564253830),(997,999531),(998,292766414593589277),(999,436899747228549145),(1000,1094503914618151051),(1001,1094498968359362743),(1002,127007620407462),(1003,1099011915513651410),(1004,2454419176951518759556780883542050),(1005,138554371817693),(1006,139104932602040),(1007,136904701509808),(1008,1139516820946133145),(1009,76171476923409714874089504),(1010,7674390518600959262745),(1011,53332219789329),(1012,436896997308620825),(1013,999471),(1014,139103993348301),(1015,9335174031210079281335),(1016,129207784259723),(1017,563003285641101341),(1018,396364600662482969),(1019,495449290290896910),(1020,9187573052624927653984),(1021,396364600662482975),(1022,8966176068551893532811),(1023,15503999111),(1024,15503999159),(1025,133606435250359),(1026,66526963638304),(1027,106115221422225),(1028,139104530301141),(1029,999527),(1030,7748542322751646138400),(1031,9298280542513240187096),(1032,127005875183766),(1033,128108608635078),(1034,15503999174),(1035,12282175623),(1036,869297544769020057),(1037,123314123386402266510065730),(1038,8389509179),(1039,1135035764461666505),(1040,1094503917638443208),(1041,436884902009831449),(1042,106115557187614),(1043,106114684551321),(1044,292766964886265885),(1045,1058457522661277726),(1046,1139547061408727245),(1047,12953551032),(1048,2231280477615814722042217193881631),(1049,109413756493959),(1050,9187523484982486728736),(1051,396364600662286361),(1052,9298280537013198717104),(1053,76472675203001665288863776),(1054,1094490721619607746),(1055,100617193570454),(1056,12953264273),(1057,1094477526137757862),(1058,6862981522973755818122),(1059,8523413676186859257991),(1060,136904701657304),(1061,1121529913650503896),(1062,1044962122311205058),(1063,136905574113496),(1064,1139539913844850889),(1065,9335174031210750476482),(1066,138555110088899),(1067,292766964886249497),(1068,544971293066502169),(1069,129756130836625),(1070,1121524965311185049),(1071,391843957598208031),(1072,1121502421899804825),(1073,1058466872805515403),(1074,121502545084448),(1075,463919145969704991),(1076,9298023807094353117340),(1077,869297544366366874),(1078,76171476869368720516636704),(1079,851278747542053002),(1080,1058462474289348802),(1081,544971293066526745),(1082,292764215570333721),(1083,101167352135815),(1084,116560246309013),(1085,128654538793115),(1086,436897547400306720),(1087,396364601467789343),(1088,9335174031210683621558),(1089,8633995072433034772634),(1090,8389509227),(1091,15089999657227778498594),(1092,75264598429068667330437265),(1093,1040432681274515591),(1094,562985690770702365),(1095,136903694819512),(1096,1139539912301224081),(1097,111607812849678),(1098,1139540462862344379),(1099,7382851643),(1100,116004383023126),(1101,396364601467592729),(1102,1139547611231354969),(1103,7158129430352400441490),(1104,31738066351074601230237730),(1105,1094477525197996179),(1106,7718420587),(1107,7718420539),(1108,109407313256470),(1109,833234654902616093),(1110,136904768684185),(1111,1121523315976503490),(1112,76171476923422911161360416),(1113,139104597278925),(1114,73146875099735434166681735),(1115,436899747295928349),(1116,842273746773524627),(1117,9335169527061367455961),(1118,1139516820409286813),(1119,127008761258182),(1120,15839338695),(1121,15839338672),(1122,127557309046929),(1123,4464503914743112024095),(1124,1094504467595583690),(1125,127558852821167),(1126,60479381282886),(1127,16980467920),(1128,977349845126225949),(1129,130307833028746),(1130,128651250065504),(1131,15772434637),(1132,16980467793),(1133,136904701575321),(1134,73449401725068866288173190),(1135,1040455772226904199),(1136,1044962122311344322),(1137,13282200732404309229640),(1139,4538426026516776935446),(1140,136904701247569),(1141,1121515617918664857),(1142,1089974476467519658),(1143,101167351095335),(1144,136904768684215),(1145,139104932946136),(1146,139103993200745),(1147,15570698321),(1148,14564253847),(1149,9335174027911947329752),(1150,133605830877331),(1151,16980582593),(1152,8634067133876504051850),(1153,8560284662281073656002),(1154,1094478076094898330),(1156,136904768684225),(1157,9335174018565091754189),(1158,106115490054193),(1159,138554908754137),(1160,9298280542513307263160),(1161,1022377595532795942),(1162,116009685147786),(1164,128655075172406),(1165,770176012641493006),(1166,623976791680553264061052624928),(1167,436896997979717657),(1168,9150404751430072582169),(1169,1058448728716075162),(1170,1094503917571096746),(1171,837769594638655542),(1172,623996740285030741561938993184),(1173,5839020054),(1174,117269494144196338226946082),(1175,292766414929133593),(1176,122105197422654854925770786),(1177,819734303528853558),(1178,133605831155925),(1179,139100771664029),(1180,126456051916854),(1181,128104917229738),(1182,792729752825897095),(1183,76472675500278829288685715),(1185,1058449279075868826),(1186,8966176092743431454914),(1187,4611978784841914384401),(1188,1094503917571219669),(1189,73450582312183234219262006),(1190,127005405601962),(1191,103366643761299),(1192,824257146489102432),(1193,702614870398582801),(1194,8523413684425008275478),(1195,114912589840528),(1196,873796744135131270),(1197,8966135548799832473746),(1198,517972787932479526),(1199,1040432681274695830),(1200,6567734513308464062525),(1201,91812912316438),(1202,8670987639222433071242),(1203,74960485185533728843497504),(1204,562985691508981786),(1205,69518621698681120282239015),(1206,4058752127206894788655),(1207,127008760971407),(1208,138550948356126),(1209,1035927976296177703),(1210,1098993769745629280),(1211,136904701657254),(1212,292766964282294289),(1213,4501528034771005661234),(1214,136905037054153),(1215,9335174031210683580598),(1216,4058747620309873319953),(1217,9664061455),(1218,5111711970866040685487522242003084),(1219,10201538649),(1220,136905574121649),(1222,702614872546091038),(1223,105557411618831),(1224,8929021365024385925136),(1225,7158183480145401471146),(1226,1139547061408858300),(1227,824256600088977543),(1228,1135043461848514738),(1229,7158178970498392998043),(1231,53332488224785),(1232,563003281882980369),(1233,127008760971398),(1234,1094503917571063974),(1235,126456722677824),(1236,1094503917638443174),(1237,12416573610),(1238,127008760971335),(1239,544988887064510481),(1240,8929070911221921038482),(1241,101716571013262),(1242,139103993397424),(1243,8929070911221920907410),(1244,1139547611231781052),(1245,1035927975692394550),(1246,1139541009530970250),(1247,129205167136943),(1248,136902151110816),(1249,1040455770549117063),(1250,96768768483463),(1251,9298023807093816131738),(1252,96768768532615),(1253,76473745632152722500812994),(1254,1089973376754573487),(1255,1139540461520175292),(1257,1053969318881394863),(1258,1139547607875936432),(1259,128655344214191),(1260,134705611301043),(1261,1139516821147680944),(1262,9150422813659485626426),(1263,9150404799260976144438),(1264,74959009283906837427200087),(1265,1121523865061171383),(1266,563003285641371677),(1267,16644243545),(1268,544988885588344857),(1269,106115154436256),(1270,128651115544635),(1271,495453140528324646),(1272,1053925882802675799),(1273,1089954680358510679),(1274,96768768655499),(1275,1089973376754573478),(1276,1139547611231649980),(1277,129208119345182),(1278,15637799054),(1279,138555177124016),(1280,127555698098265),(1281,128658095595687),(1282,562982392370028573),(1283,8188157999),(1284,436884902009765917),(1285,127007083331729),(1286,1134992876326101023),(1287,4612235521359776063517),(1288,1134986279256858705),(1289,702640713217220636),(1290,1053944579198673062),(1291,1135033558256771143),(1292,7158129430351393734795),(1293,9335115454171306459192),(1294,102265319989334),(1295,1062978719843827886),(1296,136905574113464),(1297,129758144053387),(1298,1135040155125456982),(1299,9334899264346762444856),(1300,100617126535307),(1301,1139544859566686396),(1302,878304191180750906),(1303,76171514204269011489194167),(1304,119311240134808),(1305,846779546229465235),(1306,8633923006042299809963),(1307,1139539913106530491),(1308,1058473471016042667),(1309,936845487637200952),(1310,66526426882078),(1311,76171477085573392427122720),(1312,1094477526137757873),(1313,12282355882),(1315,136902151209135),(1316,8670843516337842946223),(1317,102816283967627),(1318,127001982623774),(1319,9187433423991565910169),(1320,869298093920854161),(1321,1094477526137757831),(1322,6752197464743073595478),(1323,5111783779548679231942298262708362),(1324,869292045667369112),(1325,1121524414548639938),(1326,9298262511619103187123),(1327,824254950485901447),(1328,9187451427393683931302),(1329,842270998262898835),(1330,842274297670353043),(1331,1040432681274720431),(1332,127005942538390),(1333,127008761110662),(1334,76171292618135405923106970),(1336,1058470166910853254),(1337,544988887400505376),(1338,1135044011537268920),(1339,1135044011537260728),(1340,1135044011537260737),(1341,100617059246230),(1342,106114617524359),(1343,1139538262496772240),(1344,128658296397871),(1345,1139547611231748280),(1346,76473524271209542187352209),(1347,463924093771833369),(1348,9335146981571814932537),(1349,128655343706227),(1350,100065758928919),(1351,102264782405655),(1352,9150620988537844391975),(1353,864770299735277615),(1354,495436645638987807),(1355,463918595341410335),(1356,391843957598109727),(1357,914307148803956832),(1358,770176012641493030),(1359,292766964886265881),(1360,292766964819157017),(1361,101167351906439),(1362,136904701575361),(1363,26391433494559),(1364,8188125231),(1365,9298280536463442903216),(1366,6442901527),(1367,105564794208320),(1368,869298093920878737),(1369,1099011913835569335),(1370,56630687957006),(1371,106114617417881),(1372,96768768458887),(1373,47282154250255),(1374,5755947148234163945504),(1375,122408351372412926619615298),(1376,1139547611231355057),(1377,1139539910891790493),(1378,123315045737123898500644930),(1379,837770698042949747),(1380,74960485185533728843595808),(1381,842258352268427350),(1382,129205234262155),(1383,1058442681200525451),(1384,702630267856855126),(1385,623994924424153867723857379388),(1386,13724936101522781741108),(1387,106114684526745),(1388,136904701657263),(1389,1121529913650503855),(1390,76473745663655377353769117),(1391,76169410743952772562239505),(1392,76473745663677919288377497),(1393,15570960559),(1394,53332085841953),(1395,16711876792),(1396,1116976276243611680),(1397,139103993036957),(1398,129757875871910),(1399,626471109206313434541332070432),(1400,9335147005761876787345),(1401,139103993389232),(1402,15704383574),(1403,133049162055739),(1404,9335147005212120973457),(1405,139103993077865),(1406,4058558448232722522134),(1407,544971293066715168),(1408,1010195645752699359689353789506),(1409,76169411005169252497326112),(1410,9187577528178015174688),(1411,1139540462929461424),(1412,133056611369071),(1413,1139547610694869168),(1415,126451287154774),(1416,1121508470421913753),(1417,1139547610828783769),(1419,170157800778008366903696309316274280988689),(1420,55012581810496695578968118),(1421,4464404830053214715921),(1422,828762948562706567),(1423,9297807599672186568736),(1424,74960484802728310205579281),(1426,37783396411920546150146080),(1427,188591534015339481140309202614431898372004813071900704),(1428,254561786412881780228870776590939415904272),(1430,170161290366630200330950537246035797098528),(1431,4612231007314452414493),(1432,623996740284900104736480952352),(1433,188591442671487147958897042823464713310313705302925344),(1434,842267147891458078),(1435,76170997470230224758325387),(1438,8389484591),(1440,75262421235847371136966688),(1442,1135044008315650097),(1443,4058747620859629199407),(1444,9298280537558256115783),(1445,1135044008315650193),(1446,76170997470230226033410202),(1447,16712106168),(1449,11745239175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c121fdc36714b9 0xfec1d681130466 0x1eda015c03f0056 0xfc09c86b9875a) (w 0x512385c02b0226 0x24a4015870b0076 0x10fc015870b0226 0x125a015c277007e)) (q (w 0x130c4078a2106c2 0x5440a987450cda 0x16c0de8205034a 0xee05d81d50be2) (w 0x63433784b908e9 0x9742b281810076 0x19d4081813901fa 0xfc01585bf0c66))) (q (q (w 0x6b43c885f08077 0x1a5c27484b9096e 0x19d408981450b42 0xea0d6c02b0c66) (w 0x1bfa01dc1ad0476 0x84412e803502ca 0x33408180fd0fd6 0x8cc3b384b3028a)) (q (w 0x18240ef895107f6 0xfc01586750076 0x44c2ab8a3e8077 0x1dd433740fd8056) (w 0x11bc40b84270db6 0x19cc24184cf09d6 0x134a081c3ad0206 0x25443388103073e)))) (q (q (q (w 0x19cc07e81e103be 0x19d408981d50076 0xfc21f803f0056 0x6e1c8801a8077) (w 0x19cc0ec86f112e9 0xe6c33a83ad06a2 0xe7c12d82610b7e 0x1bfc22a875681fb)) (q (w 0xa5c07e873f102e 0x17400d825f04b6 0xec09f8565073e 0x6e01f802b0b7e) (w 0x1732015c21b0521 0x144160403b883e 0x1dc44908578807f 0x1dc43d3857c81fb))) (q (q (w 0x2a3405885748207 0x9de20884b4835b 0x1faa110c2211261 0x11140294297896e) (w 0x240528195021e 0x14e4fc84e703d6 0x7ac43c809901b9 0x8ec3da86f50926)) (q (w 0x8ec06e410f805a 0x1ab42304351805a 0xfee22284388723 0x972213c4530f11) (w 0x2c6c2a9443f9236 0x1104344446f8b92 0x133e117820e88eb 0x3bc029c05304b5))))) (q (q (q (q (w 0x51449b83c304fa 0x43c06a8b4e8aaf 0xeaa34bc139091a 0xb1c4ae46ff8142) (w 0x1b942a281530e17 0x3432788150a8e 0x23ac00382ab0016 0x1a5c1f18447021e)) (q (w 0x110400d80350272 0xac447546978036 0x43c395c4790e2f 0x12343e1839b077e) (w 0x12a4351845a8e8b 0xe4c37584e10756 0x3c4050810f072a 0x1a5c3a281eb001a))) (q (q (w 0x1a5e00d85570272 0x10bc06a802907b1 0x11f41d3825f07be 0x96206ac48d0e0a) (w 0xb5c5a746a3946a 0xb5e351826109b6 0x7422b8179010d 0xb41a884b50dc6)) (q (w 0x219c2a243518476 0x1c15584010dca 0xd441ba88eb0952 0x15427284930152) (w 0x1bf4217839f01e2 0xd46222825904b6 0x6c3b3c44105ad 0xe7c12d46978d2e)))) (q (q (q (w 0x74422e477189ce 0x155c34b8789883e 0x23ac08746978036 0x12f431c87a7888a) (w 0x54c31b80290c76 0x75442f8205042a 0x1f1e30080bb0c5e 0x1cf447588db0c6d)) (q (w 0x18ec25e8639088a 0x4e400d87c701aa 0x1f1e4c786010c5e 0x1f2608787c9044d) (w 0x1a5c3f587c70f11 0x6c01a855708aa 0x12f43d3866e8d2f 0x1e9e32380290ce2))) (q (q (w 0x1d140f580050f91 0x5440a9866d0f4e 0x75442f8205042a 0x19b23a2c609155a) (w 0x111439e88eb11b6 0x35433884bd0cde 0x1d1403286090c8e 0x1fac3c4801b0272)) (q (w 0xd42ab84550d2e 0x35600d80c70036 0x1eba34bc4bd0fd5 0x2c4c3c447458302) (w 0x15bc10e85588f4f 0x12421881948f8f 0x96c27383e50756 0xf0c13e80ef09ca)))))) (q (q (q (q (q (w 0x10540bf47c9926e 0x544548802d03a2 0x7541008205042a 0x282c160480f8c26) (w 0x11ec0db834907b2 0x98426d829308fa 0x12f4346880f0d46 0x172434480bb0fd6)) (q (w 0x110401a86570c26 0xf941d5480f888e 0x12427883e589ca 0x23da472c25d032a) (w 0x127c0e883d30816 0x23941cf84e50902 0x20f2472c37d0d46 0x10541ec8479055e))) (q (q (w 0xcbc34d483d8842 0x184441e8461120f 0x183c0e884eb097a 0x98426d8aff0b66) (w 0x111c407837d11ca 0x203e01a84550882 0x1bac10287971521 0x195c3b884e703aa)) (q (w 0x2ad434149178c26 0x117c22e832f082a 0x245c1308293036e 0x184c2e480650176) (w 0x246e1308afe922f 0x24861be821d1436 0x744494c90708bd 0x245c1be89210b66)))) (q (q (q (w 0x250601a8113101e 0x238c233840d03ed 0xb1c19884fd0a66 0xdc41e983cf06a6) (w 0x20141be87eb10fe 0x16dc31e86010176 0x44c4a086350c5a 0x26f24a0c035098a)) (q (w 0x1dc63b882590dfa 0x8040ea829104c2 0x18cc30486ef0176 0x1f240a289410b7e) (w 0x35600d811301aa 0xeac024843111a5 0x13944fc84e70f26 0x24dc1e1827d01de))) (q (q (w 0x151c0a8870a8f27 0x2c327817f0a8a 0x1e9c20f81d11002 0x7841f1802d102e) (w 0x8cc39f84410d46 0x234c26d826e91a7 0x8cc527426f8466 0x151c34b854c91a7)) (q (w 0xac4003800b086a 0xe741df836711a6 0x1cfc27384e31372 0x9bc3c443678466) (w 0x64425e863884df 0x3cc0f0825d0c76 0x2fc551439d8dfa 0x19ba49bc23311a7))))) (q (q (q (q (w 0x9743388191114a 0x1b6c37e80f303c2 0x2506119873f126e 0x1cfc3c9826f0289) (w 0x9be00d80d50466 0x3a4bacb1308b9 0x7840af84950572 0x153224ac20f0422)) (q (w 0x13ac220898b897a 0x2fc28787d30a8e 0x13942738455092a 0x1cfc1cf83a701e6) (w 0x1bac19e8086892b 0xf940e8803d0086 0x65400580438092 0x7844ca802d0882))) (q (q (w 0xd424a825d04b6 0x13ac4c58546810f 0x143c22a87d30876 0xea412a825310ee) (w 0x1d5a24ac3a701e6 0x148c2e1498b80ca 0x262c2e4837d02c2 0x784421820f0156)) (q (w 0x137c44c8862933b 0x1514385854c9133 0x1c2c23a49bd8a8e 0xe424e8c68d0d06) (w 0x17121c8c9d106fa 0x1c2e2e385c30e16 0x5840b9839108b9 0xe46108815102da)))) (q (q (q (w 0x274634684bd08e9 0xdbc16384670d01 0x28d61be849f06e2 0x28d434684bd0d11) (w 0xa4c0db817f0816 0xdf42914a458fd6 0xf8c5358a4494df 0x10541f0877c948b)) (q (w 0x291414981b702fe 0x32c05f820b148b 0x98412883910156 0x1c2a548c1130036) (w 0x262c29e819102c2 0x83443b825f02a2 0x125422a899d1522 0x1cfc00d8035010e))) (q (q (w 0xe7446986d88e17 0x110451148d38e7e 0x1b6425e86391523 0x267440b82510c76) (w 0x13ac46984951316 0xd438585b70e4e 0x6c13787c9028a 0x972385c0d50e7e)) (q (w 0x1b6c37e80f30086 0x1cfc323802d102e 0x12f4548866e8087 0x94433887eb11a7) (w 0x205c4c586db03c2 0x16fc22a8043092a 0x35401a873f0e16 0x6c13787c9028a))))))) (q (q (q (q (q (q (w 0x21e2021c0d5045e 0xb4c12240d586d6 0xf4c18283af048b 0xce4194832b07a2) (w 0x19a42b1845504df 0x44c06286410cbe 0xd44c1849b0086 0x1992169c0430cba)) (q (w 0xdd43f9436b896e 0x167c11d866915ce 0xb4c09c865d0e17 0x1a524cec0430226) (w 0x44c31885630dce 0x19a43738abc9523 0x2a4409c8aa38c62 0xd40218113133a))) (q (q (w 0x9722abc557133b 0x512029c27d00a6 0x2c6c3334a918f92 0x2a4255ec6070ac6) (w 0x2c4a2abc99d0aae 0x190c3d34a918c8e 0xd541f782a8960b 0x253c0f584650856)) (q (w 0xc417a8195065a 0x13d428984ed0a86 0x2cc22a818509e6 0x1a8c0ea8201016e) (w 0x2c02018c03500ca 0x9b414840b38662 0x10f422086630062 0x19042eb8607098a)))) (q (q (q (w 0xd414a81b90cbe 0xc632181d10e1e 0x2de1da83b10a35 0x2ce1e880b3079d) (w 0x16f42cf87690061 0xc631886670dce 0x26742ab8139160a 0x5120c2c0430226)) (q (w 0xb4c119873f0f26 0x1c8c33242a9830a 0xfbe5298aca85a7 0x1cfc33482d314da) (w 0xd422a81390466 0xaa40c28043160a 0x11543a2825c8553 0x6f408980ef0f32))) (q (q (w 0xd42b18631028a 0xfbc4c5442b8086 0x7843a582150e7e 0x9d41db86f10cca) (w 0xd422a86670cd2 0x13d440280b287df 0x2ce149826d04e2 0x1a8c0f088a50cc9)) (q (w 0x190c38784410cc6 0x13b601a81b708aa 0x144e03186970cc5 0x12c25e82ff0cc5) (w 0x144c040807f09d6 0x1d5c0f082510cca 0x205c39f86cf01e6 0x6dc276804b845e))))) (q (q (q (q (w 0x197c32081130166 0x4e42cf84550bae 0x20601a85bd00ca 0x9c427a8805016d) (w 0x1462276c29304da 0xed41368931100a 0x1a5c33245438762 0x110433186a303c2)) (q (w 0x6dc025803509ce 0xfbc04083ad09da 0x4e42cf85bd00ca 0x18c433384550856) (w 0x190432f85d70cba 0x10c01a81850226 0x1ce410840438552 0x187a025c22f03a2))) (q (q (w 0x20633a8565128e 0x6920c2c217033d 0x10ae4bc82a98482 0x2ec19c82c5162d) (w 0x18842ad862b0aaf 0x1a5e2ff85d10c32 0x15c456f824112f1 0x1a5c22a87eb0976)) (q (w 0x1faa040c0590102 0x20742e546978976 0x16d43a2c4550e73 0x1a523a5c1130102) (w 0x156c19c81bd030a 0x187c2e886190c42 0x10aa0c2c9830bfe 0x22042b4442b837a)))) (q (q (q (w 0x10ac2b5856d0e7a 0x260c27584c1097e 0x253e2468782928f 0x130425f860f0c22) (w 0xf0c22a894709d6 0x44c0a2899d830a 0x1d2c063874b00b2 0x25b23a5c043006a)) (q (w 0x22ac1f4496d858e 0xedc13a84eb0972 0x18ac2cb80bb08aa 0x20821f4c5ff0b6a) (w 0x1cf438486851416 0x12fc0db868b0d1e 0x1fac14984bb0982 0x115439c8a0b80ca))) (q (q (w 0x22ac28547398e42 0x1ce430a85950976 0x104441a43e987d2 0x85427a8623016e) (w 0x17440d3829502a6 0x188a285c6210c32 0x2dc0a983d111d2 0x6dc14584f51532)) (q (w 0x174413682710a16 0x2ec16286210c32 0xddc40d450b80ca 0x13d405b83cf07a2) (w 0xa4c14881b9042e 0x165c05d82c50a16 0x16d42e886190c42 0x8fc418450b8bfe)))))) (q (q (q (q (q (w 0x2274343423f8482 0x194163873d0ff6 0x1a1c444867e8e73 0xcec38b481b8c9e) (w 0x1a04031897f0dea 0x1ce440d87179616 0xa4c14881b7042a 0x1fac26084bf047e)) (q (w 0xcbc55a4739818e 0x183c38b80631037 0x85427584c1097e 0xa4c38bc291036e) (w 0x16cc2ca806504ce 0xfa422a850b0e72 0x20d609c80350226 0x115439c82671415))) (q (q (w 0x18242df861f0b42 0x4e401a8113106a 0x1d2e02180590e96 0x10ac2b7823f15fd) (w 0x1922215c98309d6 0x182441ac5590dda 0x61444ec4550856 0x11ba0c2c0590226)) (q (w 0xd40c285b30226 0x2bfa0c2c74b0086 0x17242d985b504ce 0x24c0f9446f8b1e) (w 0x217c0dc84a310fe 0x1fac1be821d052a 0x2c0c34841f38c52 0x7cc39087eb0976)))) (q (q (q (w 0x1a3454280629157 0x1e1c536c68908ea 0xa4c0db8291043a 0x1fac25f823f0982) (w 0x22ae0f988ab08aa 0x1154542cafd0521 0x2ec45586ef0c3e 0x2b2e27a80b69157)) (q (w 0xa4c1e782230372 0x165413388050522 0x18242ff86130dda 0x22ac30585cf0c06) (w 0x4e423788ab80b2 0xd4089874b030a 0x1cf431b41858086 0x18fc31d86391102))) (q (q (w 0x11be25d84bf0982 0x17c2db860109d6 0xd40898b210e4e 0x18cc02c855d0c2e) (w 0x2aba3a5c043030a 0x1804393898f08de 0x1d5431c446f8b6e 0x2abc16384c111c6)) (q (w 0xeb41d885190a6a 0xf4c1e7830705a2 0x18f4598837d0ff6 0x1664316863508de) (w 0x1d2c09c85b70c02 0x44c0c286330c2e 0x6160218059006a 0x2b9a237c17313ed))))) (q (q (q (q (w 0x61419c8233068a 0x10c2da80430ab6 0x8cc4688ae6868b 0x9b413885088e97) (w 0x27ba3aac293052a 0x10444fb862302a2 0x8cc25a86f50816 0x11e448986229103)) (q (w 0x2a0c05c8a210816 0x10441f040b9891a 0x12f431289b50efa 0x6a40c080b90c4e) (w 0x3341ca821102a2 0x179c3aa81b71102 0x44c062874b0c56 0x1744119849b03fa))) (q (q (w 0x115409c85970c42 0xd1401a85b500ca 0x2e60c2804300b2 0x15c2066c23315cd) (w 0x196433e85e30dbe 0x44c149826904c6 0x6f440e8570868b 0x1c841494345868a)) (q (w 0x1d2e2ed8ab48bcf 0x1a1438484171041 0x1304347868b0e96 0x19427584bb097e) (w 0xd1409c85e7036e 0xd1601a84550226 0x177c32886790dbd 0x98413189f90ada)))) (q (q (q (w 0x29fa36fc293114e 0x6dc0668395083e 0x44c0a283c30dbe 0x2e41a2803508aa) (w 0x3360218059030a 0x12341cd83bf0e55 0x98439289f90dea 0x1b7e1198293114e)) (q (w 0x1a02395c2330ec1 0x18c03b832f156a 0x130439586870882 0x6dc03284eb097e) (w 0xd1406681390dbe 0x16401a811308aa 0x33605c81850086 0x2e406680c70e89))) (q (q (w 0x7bc28440b9806a 0x1684072824d0522 0x6e40de85650272 0x31425d82690526) (w 0x176433581fd0226 0x98456e8670819b 0x5140de8293114e 0xd1632381130aca)) (q (w 0x1bd4031833b11d5 0x12fc26086710cde 0x99c14981b709d6 0x19d41a281390b42) (w 0xd40898455019a 0x191c0c282330936 0x16fc02180b90c3e 0x5844fb40b98172)))))))) (q (q (q (q (q (q (q (w 0x156c19c869a819b 0x13d405b83ce868b 0xa4c13682710a13 0xdf42a183ce8dbf) (w 0xa4411185088a87 0x1b7c0dc85430a13 0x20141a281390b2e 0x174430c862106fa)) (q (w 0xd1602c81130c52 0x13aa36fc4550069 0xa4c4c182a98552 0x1ab4031472b8226) (w 0x1fac260856b0e97 0x15bc1be81e90ae2 0x6f42af85550ace 0x164089872b036e))) (q (q (w 0x10c01a80b9068a 0x194154455f8dbe 0x1e844da472b8526 0xdf427584c10b4e) (w 0x1c84133828b0b56 0x20244384721836e 0x11d434484391186 0x12fc26081810d1a)) (q (w 0x281412682490d22 0x39414883db03de 0x14220f7c6570b56 0x178c2d6824d900a) (w 0x11d61be86590cfa 0x242284c0630b4d 0x24c428f85190546 0xf9c24f4761925a)))) (q (q (q (w 0x39412447a187d6 0x1e843b081490296 0xc1c40285090762 0xf3c34d8223065e) (w 0x11d41be81b70522 0x13ac25d84bf0982 0x6dc0dc872103de 0x1b7c2af81390e56)) (q (w 0xd408980c5068a 0x6140fe804300b2 0x115415441498172 0x52e089829300ca) (w 0x19d43388af90cdd 0x13ac25d84bf0982 0x52c0db81bd0aca 0x524323861f08aa))) (q (q (w 0x154a0a4c043006a 0x44c0a5c5c9135e 0x10c02c80b90292 0x4e43e6858e83df) (w 0x5242da811303de 0xdf412641ef8086 0x16bc2dc85c104ce 0x154c09c858f0b92)) (q (w 0x16d40f781b9037a 0x10c02c80350226 0x5242df81490172 0x52657086f48173) (w 0x130431f863b0c72 0x1c9c27584bb097e 0x185c31781850466 0x19220c2c0430172))))) (q (q (q (q (w 0x23d40fb41ef86fa 0xf4c1da83b1065e 0x130431f8639079e 0x166427584bb097e) (w 0x20140f7855d0272 0x61431e837d0e4e 0x18b431a80590226 0x10c05c86170c66)) (q (w 0x255a021c0b90b6e 0x110421c80631186 0x61609382928173 0xaac2004249837a) (w 0x10bc1f142a98562 0xf3c2658290868b 0xf0c35f879288eb 0x198c59986888a13))) (q (q (w 0x35c1b288788abf 0x155c36b436581be 0x14bc295853b0d9e 0x155e093859d0dca) (w 0x49c20f87651071 0x18545a084ea8d7f 0x9740ea81811062 0x115435f826104b6)) (q (w 0x3bc0038127006a 0xcac122869a8ec3 0x158c1378668848b 0x115409386410cbe) (w 0x98435f426f80ca 0x155c00680a5020e 0xc24086410781de 0x1afc130825d007a)))) (q (q (q (w 0x9bc3b081070016 0x49c02180c50936 0x15ba083c0ef006a 0x15c2137c12712f2) (w 0xdf43f38559164a 0x132c3f54309824e 0x15bc348826f133e 0xc2655e81270612)) (q (w 0x41e01a8127020e 0x3bc3e483c300a5 0x41c11d830880a7 0x14e01a812700a6) (w 0x41e0a8841f02fd 0x41c184c7b10351 0x49c05d86a9036e 0x1c5a286a8820f))) (q (q (w 0x343724557824e 0x6dc5a287510ec3 0x1d823d8c25d087e 0x9840c28b450016) (w 0xb408385570f62 0x155e077806508aa 0x1d8603284550349 0x1d823e6c6431689)) (q (w 0x1aa2410c25d0302 0x115409385570f9a 0x8ec077803500ca 0x1e4c052893e8aaf) (w 0x6722abc5570786 0x1a4410b81850432 0xb1432a867b0bc2 0x2ec463885f1062)))))) (q (q (q (q (q (w 0x128a10cc455024e 0xf3a3e6c28b0992 0x21c60938931157e 0x21c643882230521) (w 0x1fac40281a50f9a 0x180c30a86ed0c26 0x109410c860b0b9e 0x7ac0c0819508ca)) (q (w 0x49c12d825d03aa 0x3bc01a806508aa 0x86600280030f92 0x12dc25c8abf0339) (w 0x19ec2f086911262 0x24ac148821d042e 0x2ec3f582c50526 0x2014438419d824e))) (q (q (w 0x18543768613030a 0x67430585cf0c06 0xd4093821904c2 0xa2c42f42178f92) (w 0x98412d86a903aa 0x19422a8127033a 0x96c3ba86c28433 0x98443881849103)) (q (w 0x184430788551102 0x1fac40284b70972 0x180c30a86ed0c26 0x85c10c860b0b9e) (w 0x1f240778035024e 0x1d041cb42178aae 0x2ac06b80df014e 0xa540ea81b70402)))) (q (q (q (w 0xb43b4812704b6 0x49c10b86070dce 0x10c029855701de 0xcec1de85f28433) (w 0x190c0778461067a 0x85c0bd81750ed2 0x10c0298219042a 0x1dd44ff4053824e)) (q (w 0x1d840db81bd0b3a 0x1cfc12e8181102e 0x85e01a80ef0466 0x16740c2800b1689) (w 0x85c1308249126e 0x1e4c01a82330e7e 0x244210bc2330e7e 0x6dc3a88a57083e))) (q (q (w 0x78412e81810ec2 0xb422a82331316 0xab421d89fe8433 0xeaa1cbc00f0a1e) (w 0xb9c1de8985069a 0x134041808b008a 0x6140db83970016 0x1cfc3c9826104a2)) (q (w 0x205c22a898b03c2 0x864016823301de 0x8cc39f8793042e 0x2ca210bc0ef006a) (w 0x6dc0de856f06fa 0x13ac26587b68433 0x1cfc4368219030a 0xd422a8127045e))))) (q (q (q (q (w 0x221c56242198f92 0xce440283d10492 0x175c2b186670cd2 0x49c10c86410cbe) (w 0x14c10b87c9006a 0x29cc34642198086 0x61427584b70996 0x151a1a6c455024e)) (q (w 0xd340db8751052e 0x1dd4452868a869b 0x9741a6868f0dae 0xd3622a898b03c2) (w 0x2cb21cbc7230d19 0x151c297852b0a76 0x134483808a8a5f 0x49c1cb837d0a5e))) (q (q (w 0xe5e0dc81b708aa 0xef416080a71309 0x134045833b067a 0x6dc1cb86d70016) (w 0x7841a68261030a 0x8bc40b873f1316 0x3bc01a8455005a 0x784169434d8f92)) (q (w 0x19a411784551316 0x85c3e48219069a 0xd402180ef00a6 0x132c4cf855080a7) (w 0x85e093829304ea 0x154405d83b70b45 0x85a10cc1270ab2 0x13ac25c8219037a)))) (q (q (q (w 0x7d4149421788aa 0x19f40de8695033e 0x15c450886590bc6 0x1d9a0cfc065024e) (w 0x7d64fc84e703d6 0x107c05c82d708b9 0x94c12a8293036e 0x3c40cf81f504c2)) (q (w 0x67e01a8127073e 0x41c25a82ed14fd 0x6f42ac8571083e 0x1e6441041f5836e) (w 0x115410b819f03ea 0x8ec093803500ca 0xed41d88244833f 0x158c2cf8339133e))) (q (q (w 0x3140cf86410cbe 0xd40328455024e 0x2c9a0cfc49b00a6 0x27609384c5013a) (w 0x7d612a825310d1 0x49c30a81630dad 0x58e07880f3074e 0x139c0f5835105ad)) (q (w 0x3c41cf816313f2 0x276079809d005a 0x3c06b82b90151 0x1c3d341638dc6) (w 0xb404e828702c6 0x14c02180f301e2 0x1c5a2409d833e 0xb408387b1087e))))))) (q (q (q (q (q (q (w 0xa1c262806508aa 0xdec2754107898a 0x7aa0b1c1270c2a 0x35c04c841f1506) (w 0x43e087839310f2 0x1e240e889b505ad 0x58c016810f083e 0x1154021809d020e)) (q (w 0x8ec0cf8053006a 0x274582870a813b 0x2760298127033e 0x41e0938aff04dd) (w 0x231c33d85e11595 0x139c22086a303aa 0x41c130826d04e2 0xe7c05d82c51256))) (q (q (w 0xd43df87b71162 0x1a42087c835024e 0x24740ce85ab04ea 0x248448b4163824e) (w 0x49c01a8163101e 0xcbc407875e82c7 0xf3c34d891d09da 0x180c2ca86ed0c26)) (q (w 0x43c0b1860b0b9e 0x43e04e8053024e 0x15542b385430add 0x1aa408387bf037a) (w 0x115409380bb1256 0xf3a083c03500ca 0x1bb430981bd09da 0x173c30185950ab2)))) (q (q (q (w 0x49c01a81070c16 0x1aa40db8928820f 0x1bb4309891d101e 0x49c087810702c6) (w 0x14c01a806508aa 0x13b44cf4107813a 0x167c0188563037a 0x197c2eb8aa30cce)) (q (w 0x49c04e81070c82 0x1d52018c053006a 0x14ac29d809d837a 0xd92083c5490b3a) (w 0x2fc43b82110032 0x49c07981068033 0x167413a8248820f 0x6dc4ff410f8a92))) (q (q (w 0x9740c08b370ec2 0xd40fe849b020e 0x43e08786d682c7 0xd4087828702c5) (w 0x107c0058974821f 0x6dc0de859d02c7 0x8cc39f80350ec2 0x58a0cec25d0302)) (q (w 0x9240c2859d036e 0x41c087819d04c2 0x126c0fe8035018a 0xc411980190e7e) (w 0x1532083c04300a6 0x12dc25e86d70d92 0x143c3e9854709d6 0x1cfc1d380f30752))))) (q (q (q (q (w 0xadc1e483aa821f 0x58e15782b9055a 0x1d440bc891111e1 0x3c4e38233005a) (w 0x262c0f0873f02c6 0x8cc22a8019021e 0x67e00587a6833b 0x9741b38441032a)) (q (w 0x1543c44217806a 0x6dc0cf806d0106 0x85c1308185005a 0x64083810f033a) (w 0xd422a80430466 0x43a041c03100a6 0x13343f141078032 0x41e0938107042a))) (q (q (w 0x21c1be86490b39 0xd400c84950a96 0x41c11780f101e6 0x41e01a84550086) (w 0x1a42087c1271161 0x43c599855f110a 0x1cfc00c800f166e 0xd422a81270086)) (q (w 0xc4041810702c6 0x9d41ae410f80a6 0x85426685ab0d22 0x14c0418127021e) (w 0x12435c83e4821f 0x9744ca8441032a 0xd422a898b03c2 0x2e42b54163824e)))) (q (q (q (w 0x15b40db87eb097a 0x9841288249030a 0x11544c581e102c6 0xb45224163806a) (w 0x9441c880ab0416 0x7840b1808704c2 0x115409380191316 0x41c087822f006a)) (q (w 0xc402980430106 0x115416986688107 0x7f4093809c810f 0x2743d38562813b) (w 0x3cc4c581e1010e 0x8cc39f80190d9e 0x197c22a80c50936 0x21e2cf86430bae))) (q (q (w 0x3cc07888170d9d 0x49c27680b2813b 0x9341ba80de8167 0x190422b817f0416) (w 0x382083c5d70cbe 0x41c27088bb01aa 0x1d44375825d04c2 0x1994289802d067a)) (q (w 0x644c586cf03c2 0x27432181270e7e 0x158c0dc81b708aa 0x21c33380b3037a) (w 0x190432f85d70b3e 0x167c04383ef045e 0x10c02980310106 0x296a018c127006a)))))) (q (q (q (q (q (w 0x23ac25a84b30926 0x1b941348a0a80a7 0x49c00380f50dae 0x5c371408388aa) (w 0x3fc47580db01c2 0x217423f401780a2 0x21e25981e7092e 0x21c06981d10115)) (q (w 0x29c52783210886 0x2c42043c2830222 0xe9c00b80870676 0x3a41cf83a90106) (w 0x164093808101da 0x8ec02180350062 0x1b944b589bc802f 0xab44b2895b102a))) (q (q (w 0xabc155800b001a 0x20e01a82b1000e 0x296a043c2830219 0xa0c25a810b014e) (w 0x1b84043805111d6 0x10c04080170476 0x1640418035024e 0x49c4ce40178062)) (q (w 0x2ce11d8052813b 0x20c00b87a70139 0x5e0188059006a 0x3a04ec2331621) (w 0x8cc02940ed902e 0x12d437a846e80a7 0x7b40b98a8281eb 0x424064820f0422)))) (q (q (q (w 0x3d440b800f009e 0x35a027c3c70466 0x29405e821102e2 0x207436b404f809e) (w 0x1c005800d0dba 0x274064c03508aa 0xc7c18c87a8813b 0x1b4404e83c1010e)) (q (w 0x13a043c0c9102e 0x14c40b86d10466 0x1b7444b854c809f 0x2c00682ad12ca) (w 0x21c02782b1000e 0xd4021801708aa 0xfa404040178062 0x13e02c8127006a))) (q (q (w 0x16542ac826712f1 0x20622a8127128e 0x165413387170ea9 0x20439c860b0b9e) (w 0x13c22a80650a16 0x1640938035018a 0x13e00b849b0062 0x18ac2cb82750d7d)) (q (w 0x179a040c2330192 0x49c0648081168a 0xa0427340818466 0x21e02983bf088e) (w 0x276043800b1459 0x2c15689650c9d 0x13ac26080870562 0x640408455013a))))) (q (q (q (q (w 0x10c00b804f0466 0x17fa00bc031006a 0x2c0a027c12703e6 0x13ac25d8691047e) (w 0x1852040c455024e 0x173c301861303d2 0xd402780810c16 0xa4a040c059024e)) (q (w 0x21e3f58127047e 0x2a1204ec65714d9 0x12fc260809d043a 0x2ec04381b709d6) (w 0x139a043c1270856 0x130430784410f32 0x183a064c12709d6 0x12fc260861115f2))) (q (q (w 0x6dc0de85590fd6 0x115404380830192 0x16401a804f0786 0x227402740818102) (w 0x49c01a80811156 0x1dcc344404f80b2 0x1fac26583ce8103 0x1faa041c127030a)) (q (w 0x20c438837d0f9a 0x20e093880506fa 0x120424f840b0b99 0xcbc19c84e50ab6) (w 0x9841e7869b075a 0xdf40c2862b024e 0x174430c86210106 0x53c0fd84a2810f)))) (q (q (q (w 0x174409385430516 0x6e41be86210c32 0x102c1ab849e8193 0xcbc19884610a32) (w 0x88c49883cf0d36 0x6dc093880506fa 0x21c06480ff8522 0x186431086290106)) (q (w 0xf6a041c1270ba2 0xa4c14a826504c6 0x21e0fe80c5024e 0x1fac25f84c10139) (w 0x15bc0db86970d22 0x118204ec035037a 0x27404340c9882a 0xd2043c0350106))) (q (q (w 0xf3a04ec1270e56 0x13ac25f84a315aa 0x178c33e84fb0a7e 0x9a41458a2706fa) (w 0x49c130872104c6 0x3fa083c1b906fa 0x49c2f1867d0cb2 0xdb416388e281ff)) (q (w 0x2dc1dc835306ae 0x14cc34d83cf0662 0x24c427c84f50a52 0x20140dc837d0446) (w 0x43e0938291024e 0x15542ee8af90bbd 0x1d2c32641118baa 0x43c3a5867682c7))))))))) (q (q (q (q (q (q (q (q (w 0x12ec07f811102c6 0x41c3f584bf0982 0xdf404e81b7037a 0x13c36f8083010e) (w 0xd40188059002e 0x21dc0074017824e 0xc2c1a240318dfa 0x19b4208840300ee)) (q (w 0x6dc102815102a6 0x217c3398293042a 0x13a405d88c71062 0x1f22027c18103aa) (w 0x25440ef86750f26 0x97402786090107 0x3bc32e803504b6 0x19b444486ee809f))) (q (q (w 0x15940db873d0522 0x191c30489790526 0x1d5a043c06509d2 0x21c4a8809d845e) (w 0x12dc25c86710cde 0x3bc02782610da6 0x9cc274823d0cba 0x13e01a801700ca)) (q (w 0x3c40c089f91361 0x21e35481a5073e 0x21c0db8a910e1d 0x7543b840878c8e) (w 0xd40438673118e 0x2a4a043c0170c12 0x12dc25c82750f22 0x18240438a3f0cea)))) (q (q (q (w 0x168401a806509d2 0x11043374087802e 0x7843388995097a 0x1b6c05f84ce81ff) (w 0x3fc12d86fd01e2 0x13a413a86751282 0x64433740ff8b42 0x3cc338825d097a)) (q (w 0x6401886db03c2 0x3fc24286470e7e 0x21e00b8043010e 0x13a425b84b90f21) (w 0x3fc3d3867481ff 0x25e42b282910dde 0x3fe13086470c12 0x14c33782fb07f5))) (q (q (w 0x78433a8671097a 0x3cc4c5825112a2 0x8cc39f80190db6 0x14e2748647006a) (w 0x19c2083c1f509a5 0x262c12881e111a6 0x205c39f86db092a 0x14c3398107045e)) (q (w 0x13c2d0808701fe 0x5c32e80350086 0x19ba027c27309d2 0x12dc25c86710986) (w 0x14c284867480a7 0x1bbc100405381de 0x5440a9866d00a6 0x10c12d81d5040a))))) (q (q (q (q (w 0x14e30480ef006a 0x2ec03281530611 0x3fe11d87f8810f 0x249454d87ff0d85) (w 0xf7407f899904a2 0x19c433780870cda 0x1b4c13e84b70972 0x191c30480bb00a6)) (q (w 0x3bc274823d0cba 0x9cc02781190b42 0x1b6a029c035002e 0x19bc05f80bd0ffa) (w 0x12dc25c84cf0ce2 0x14c041825b0da6 0x13c08c85a101de 0x13e00b823d04e6))) (q (q (w 0x14e12588ef0351 0x9841338aeb0b41 0x12ec33a84c10cde 0x6f457c85648107) (w 0xa4a043c647036e 0x12ec33a80870106 0x130433784bf0ce2 0x21e1ee8a6a8107)) (q (w 0x4dc22081d115e1 0x19bc33886750106 0x9cc26084bf0976 0x191c01a804f0c3e) (w 0x5bc2014017802e 0x4c4446404f82f6 0x3fe47088488107 0x972083c02d01ad)))) (q (q (q (w 0x20c2c780ef153a 0x20e2041c5cb08aa 0x54c041410f8476 0x172c3f58a4d0b86) (w 0x5c2d885b50b66 0x163c09882948107 0x4462e487c9043a 0x44209bc4bd0b8d)) (q (w 0x16d400b85b3018e 0x1712041c0170106 0x1faa088c5cb167a 0x1cfc2dd80310e3e) (w 0x77c07640318466 0x4443ba80ef04b6 0x17241be89e50b1e 0xc42de85bb0b96))) (q (q (w 0x3b60f086a28063 0x113c07688a50b8d 0x2b3429e41638b8a 0x8cc39f87930032) (w 0x2fc05e853c8033 0x1ac40f08191099e 0x6142208994830b 0xc40b18019033b)) (q (w 0x16d402180170b62 0x263200cc0170106 0x31c2e488e50f92 0x16f40de85530222) (w 0x20e22a85b08063 0x102c0874163802e 0x170c0a982c707ee 0x2b9a087c5bb004e)))))) (q (q (q (q (q (w 0x110c42d419f8476 0x7a6475819e83cf 0x7b600b81e70b76 0xcbc1e684c70945) (w 0x1fac253840b08c2 0x7ce2e4821d06fa 0x16cc2de85cb03da 0x16c40de85530062)) (q (w 0x273a0f6c1b7002e 0x7b40318441067a 0x16d42dd85530062 0x16c400c81bd036e) (w 0xdf42534031802e 0xa2c24e41ed843a 0x102c3a941f5851a 0x17241be81f5094e))) (q (q (w 0x6dc2e284b913fe 0x16e42d785bd0372 0x171a0fac5cb0b82 0x172c0fa8185052e) (w 0x5c2d880190b6a 0x1d4437b41858062 0x77c40b802d0a7a 0x154c063819d0d46)) (q (w 0x6140de81b70b6a 0x10c00b85b10062 0xce455a40198032 0x10e2a989830063) (w 0x13ac25b810f0b8d 0x16f408885cb021f 0x170c0e88042830b 0x58c0c284eb149a)))) (q (q (q (w 0x16f42d985cb0b62 0x8741474043802e 0x16cc13080430b92 0x58c0874043802e) (w 0x4442de85b30b96 0x10c0db80170b62 0x172c02181b703e6 0x5c2d885bd0b66)) (q (w 0x1a4c08440438032 0x446504858e821f 0x163c2e4813115fd 0xe402a41638b66) (w 0xe622f808b0112 0x31c130827d02c5 0x6400b85b5002e 0x297410640438086))) (q (q (w 0x20e4258839302da 0x156119841f033e 0x58e00b80430b76 0x1c7c25c8b3504bd) (w 0x14f422a84eb0b96 0x8bc40b873f01de 0xdf42e589e50b1e 0x16c40b185bd0b92)) (q (w 0x932021c043002e 0x17241be81110372 0x17042c78131018e 0x9842de85af0b72) (w 0x5c2d8804304fa 0x6600b85b50032 0x16c2021c1611085 0x44600c80170e8a))))) (q (q (q (q (w 0x17142e384411371 0x58e2758897097e 0xeb41e188b70b1d 0x17141be844109ce) (w 0x58c2e484eb0982 0x16400b85b108aa 0x58e0888019047a 0x170c0c2c3d5168d)) (q (w 0x17142e3802712fe 0x16cc27584c1097e 0x6411e805908aa 0x67600b85b10222) (w 0x12fc2e281490b8d 0x67411984eb0982 0x6408884550b76 0xa3a0a4c0170b62))) (q (q (w 0x129c20589b5036e 0x87427584c10b8a 0x6762e4837d0b66 0x83c1d580bd1055) (w 0x205c4ec84710da2 0xf0c50f8783045e 0xa0422080270b76 0x12fc2e285c7047a)) (q (w 0x5240ce84eb0982 0x16400b85b108aa 0x58c1308019047a 0xab44b240198222) (w 0x16fa013c2b10016 0x17a200bc0170032 0x13bc38240199552 0x18f41be83708223)))) (q (q (q (w 0x18c405d89a70222 0x12e425e863f0c76 0x16dc31c83d90032 0x662f4863702a6) (w 0x2ca088caa90c6d 0x18f40c287ed0c5e 0x18cc4d3837106fa 0x16dc05d863708a6)) (q (w 0x1f12059c6310c02 0x61423f41498176 0xdcc1a0814903aa 0x18ec31880bb134e) (w 0x444059863f096e 0x114c2db86330032 0x5c30086370bd2 0xa602780288033))) (q (q (w 0x6427584bd0c76 0x2ce00b85e9089e 0xf8c246823b1441 0x5c31c80190166) (w 0x52616188148167 0x18042db80bb06e2 0x18cc31e863106fa 0x61650385e882c7)) (q (w 0x67627e853903ed 0xf4c1e783310762 0x1f242cc811b058a 0x11940c284c10c2e) (w 0x2ec1be816307c6 0x1314059863d0c62 0x1804319862d0c6a 0x18e400c83ed0b6e))))))) (q (q (q (q (q (q (w 0x5c0c240b3802e 0x52419641638972 0xbc41d683aa8293 0x7d619483cd03e7) (w 0x18e405981630c7d 0x13bc12c40b3802e 0x18bc20c80fe82c7 0x2aba07fc0170032)) (q (w 0xb0c19541f7802e 0x1b140b6832f080e 0x12dc31f8411136a 0x3fc1ee863b03ee) (w 0x263c39380b30032 0x127a07fc0170bd2 0xf4c233832f11ea 0x2ec1be811b06de))) (q (q (w 0x185c3e486310b32 0x1c1a10bc63d097e 0x16dc10b863b047a 0x8663198aaf0c02) (w 0x46c1b8887d0291 0x86430b87c90b32 0xf7431880bb06fa 0x180431982170c76)) (q (w 0x17a44c787270b6e 0x7d210bcaaf0c7a 0xc8c23f843b04ae 0xdc40a4834105e2) (w 0x52631883dd06de 0x5220fac1511359 0x185c31880bb06fa 0x18fc25b84bb0c76)))) (q (q (q (w 0x3fc31e8aaf042e 0x17a43198727131e 0x6400b85b70c02 0x420740198166) (w 0xfcc17a833502aa 0x2a5c55a80b512ba 0x18c422983d7058e 0x126c319862d0ba6)) (q (w 0x5c2f4898f0b6e 0x2ce55a86308003 0x17a207fc98f0bd1 0x1fbc31f41118222) (w 0x44426084b90c2e 0x18dc00c80010c76 0x600b83d90c72 0xcd40aa83430eb5))) (q (q (w 0x25741b682f505e6 0xdf454b8ab5016a 0x16dc4c78631058e 0x17a431685d30c6a) (w 0x1f4c1d3809c816b 0x2aa4260861703c2 0x18cc05a863b01fe 0x431e801907b2)) (q (w 0x18dc2f484530c72 0x11045a54001802e 0x2604178855d086a 0x276229862f152e) (w 0x17a42db82330c66 0x18dc31880170032 0x2d61f080170002 0x157419780ab0095))))) (q (q (q (q (w 0x114c4c0832b06e2 0x263c025c2c70bd2 0x18f431b85e906fa 0x6431980b50c62) (w 0x11cc25840b5802e 0xfcc0a8840b041a 0x114c04e83d507f2 0x16dc31982c70466)) (q (w 0x6400b85e90c62 0xdf40258636813b 0x2744c7863d0c66 0x6431b8001016a) (w 0x5c31880170bd2 0x12e08d85988003 0x89a04ec1b7154d 0x222c20b82cd02c2))) (q (q (w 0x2d600c80010466 0x18e422788a50c75 0x185a07fc0170bd2 0x3fc0c284c10086) (w 0x5c31c80010032 0x10e2021c019045e 0xe740c880ab1132 0x1cfc36c8a6905fe)) (q (w 0x12fc25b86170c7e 0x400c888b03ee 0x18c41be863b0086 0x5c31980b50c7a) (w 0x29aa00bc019045e 0x5c1ee80191116 0x6411780430002 0x189c26086868003)))) (q (q (q (w 0x12f433140179516 0x7e400b40198cca 0x8d401a80010fd6 0x12f434540438002) (w 0x10c13984b7016b 0x4461be886681ff 0x3fc34388850d1d 0x10e021803508aa)) (q (w 0x3fe34588ff0d11 0x7e20a4c23513b5 0x73c14f4155846a 0x15aa0fbc235030b) (w 0x156a10bc67f1302 0x85c26086231302 0x4fc2758011042f 0x1f8210cc45503ee))) (q (q (w 0x86401a4223846a 0x5b420142198002 0x18a42608688847f 0x91411c86f4848b) (w 0x16d2124c37506fa 0x1542125c5c50982 0x672126c11b024a 0x2ec495837105a2)) (q (w 0x1efc49983070762 0x9143d083d3079e 0x7dc089813f11fe 0x88c00882490496) (w 0x10c232800104e6 0x55410c83ed098a 0x61400040438002 0x8660008235033b)))))) (q (q (q (q (q (w 0x284a111c4bb0c49 0x9261e98a110fe6 0x8e409d8285105d 0x98e00082190086) (w 0x4fc13188b10021 0x410c81130276 0x12e431542638086 0x130430742658982)) (q (w 0x2214331426f8bfe 0x864140c01b0cd2 0x98c021803508aa 0x98e11a88188087) (w 0xa0e2e284b90b95 0x19bc01a848b0c3d 0x40aa828b8086 0xa3600d865c82ab))) (q (q (w 0x10c145821902aa 0x55611581848087 0x17142b581ef0cc5 0x32c0bf41ef8d12) (w 0x32e0b08811082a 0x9cc26082170c39 0x23fc0f784550196 0x8ac01a8155027e)) (q (w 0x40e780010086 0x55609f88068197 0x7be12689530aa5 0x85e312881d0d15) (w 0x115410b82650fd5 0x61c0294217806a 0x32e065821680a7 0x73c1158281053d)))) (q (q (q (w 0x8ac01a845503f2 0x32e06580010086 0x14c130890d0d79 0x159402f80538982) (w 0xa7a02fc22b02aa 0x7e40e7822b051a 0x8ac01a805f0c3e 0x84202fc66f0002)) (q (w 0x32c02f415582da 0x10e01a84550086 0xeaa02fc4bf0b8d 0x1e0c416804708e2) (w 0x10cc375833f0326 0x9c05c80631186 0x73c2208a1f11fe 0x2e609d8284804f))) (q (q (w 0x2e414c81cf0001 0x10c0ce813f004e 0x110422440278002 0x12fc25d868e8087) (w 0x18ac25b86268173 0x8d401340b98172 0x4ec14e40278002 0x26842b140cb84f2)) (q (w 0x44c420859f0cd2 0x52414f801b0196 0x52414f801b0cba 0x9c00081cf046a) (w 0x6e08b85a08003 0x9e09381210af9 0x45e09381350ae9 0x58420c8a8313ed))))) (q (q (q (q (w 0x48408d85728293 0x15d4095858e830f 0x110450d4187830e 0x5cc41e89f68327) (w 0x117c230806309b6 0x1c4435681cf04f6 0x279c0e7829f0282 0xa620cec1a10002)) (q (w 0x40ce829b14b2 0x67611487dd0342 0x67209bc1370b89 0x6760d08001030e) (w 0x6760ce827f0f29 0xf4c0fcc37f0c61 0xb041a78514842f 0x74447b87110842))) (q (q (w 0xcc419c83350aba 0x18b426283d3079e 0x16dc013862f0c6a 0x15f407b81f90002) (w 0x7e60d08001033a 0x74447b817d0071 0x85c19783390aba 0x15f401381f90286)) (q (w 0x684000819d0b6e 0x50e56886688073 0x158a0bec3b70b55 0xdfc334419d8672) (w 0x5f434841f98b1a 0x73409e89c082fb 0xf4c19781d6842f 0xdd420f89e283af)))) (q (q (q (w 0x12ec314421983ae 0x11e424084d1093e 0xd041d58311085a 0x67450880ab06de) (w 0x3ec09e821113ee 0xa7c21e840b02e6 0x9840e7845f08c2 0xcbc3ca82790452)) (q (w 0x279c1e783ad07a6 0x6760d080010432 0x8660e6813d053d 0x40eb841f1401) (w 0x28d20ebc2290342 0x105410888430156 0x8a4462840b02e6 0x5f419788b109d6))) (q (q (w 0xf3c1e984550286 0x279c3ca819d050a 0x50e0d0800103ae 0x4ce09281330ae9) (w 0x4cc2a981210a9d 0x50c0c382190267 0x50e0d080010452 0x18ea0cec37f0b09)) (q (w 0xb0c4d3863905c6 0x2abc41b84b9096e 0x18fc2db837f0342 0x401c81430afa) (w 0xe40a186310342 0x50e13282228073 0x1bd449a84230731 0x20da0ebc3d91506)))))))) (q (q (q (q (q (q (w 0x743dd4223858e 0x164405a868e8457 0x9940a1868a816b 0x188c260867e8287) (w 0x99609e8a1c849b 0x1872140c3390ad9 0x5544ed428b93da 0xa3620a875282ab)) (q (w 0x2bdc30e428f839e 0xb4e0bc8402856f 0xe216bc4b70cd1 0xedc50942898512) (w 0x27c433142e39422 0xbd61db86f085e7 0x6b217dc32f1475 0x99402c41ad83fa))) (q (q (w 0xbfe04c8a3284cb 0x1eba07ac23101e9 0x48c34a430988aa 0xc46228896c8617) (w 0x28ba0a4c2310291 0x23fc26b4319845a 0x14e2278052863f 0xc862c68a17106d)) (q (w 0x3bc43543238b96 0xd0e16385c2867f 0x156a1a2c2c70c45 0xd462b6834d897e) (w 0x16241abc4bf0af5 0x161c260857a86bb 0xd9e157847886cb 0x16b21bdc9dd0c39)))) (q (q (q (w 0x19021c8c5cb022a 0xe0c2c343979256 0x564380439d8cc6 0x18741be861e8773) (w 0x59c39481ba8783 0xf1e58786628377 0x19a21e6c4510cd9 0x6c2df43238646)) (q (w 0x19a200dc1ef0aca 0x1a420f7c67506fa 0x16821eac68d096e 0x8a406643db822a) (w 0x162408a85a8819b 0xfa6228868487cb 0x16d21f7c2291399 0x12fc311405f80be))) (q (q (w 0x12fc33843f78d02 0x12fc31443f98c3e 0x100e1e0862887f7 0xdec12284c10739) (w 0x103e0e0829e86f7 0x187c215c4c10cdd 0x113e0338ace887f 0x115e01381170b6d)) (q (w 0x119e0f0869d0f75 0x292a237c4c7079d 0x4e406b448b8316 0x12c2db4495814a) (w 0x125e0c787f08097 0x63424ec1df04bd 0x26c0ac88b88967 0x12f431d44c38fa6))))) (q (q (q (q (w 0x49c2c744c78c72 0x170a025c04b0262 0x14f2265c637024e 0x1252266c6d9024e) (w 0xab400744cf805a 0x134e259818d0876 0x135e2a2844b0a99 0x2c1a276c1c51451)) (q (w 0x114431144ef89be 0x1426226867e89f3 0x16221b5c36b0cd1 0x19fa285c587097a) (w 0xd12289c681097a 0x14221a2ca170976 0x5d40d9450988a2 0x3c40ef87588a2b))) (q (q (w 0x60e0d681828a53 0xac4157800d12b5 0x40e0818600835b 0x4cc2c1811d0b7d) (w 0x19bc0938638823b 0x16da295c5c50267 0x14be2cc857d022a 0x18e2299c11f0ae5)) (q (w 0x114431b4539889a 0x150e0ea878a8a77 0x14ca2aac41f11e1 0x8d420745338232) (w 0xc5618a845a881f 0x18cc2d081190b7d 0x1134337404b8096 0x116e242895e8233)))) (q (q (q (w 0xf622abc4411185 0x4a42c7406180c2 0x4a629785330aea 0x24f2297c74311b9) (w 0x574113453382d2 0x1656073800e8abf 0x1652297c7430a5e 0x9844c940eb81d6)) (q (w 0x267a2cac291036e 0x165414a459d824a 0x182409385b28b2b 0x9ec11a87028b47) (w 0x16c60ba8ac08b5f 0x173e48280470d61 0x6d22e8c44d0d11 0x77c105800f003a))) (q (q (w 0x175600e8a5e8ba7 0x24222eec1b10069 0xac41b345df883e 0x123422382c106cf) (w 0x20dc2db45e78f86 0x2a340c185b28be7 0x17ca30ec36f0307 0xb1c1b945f3934e)) (q (w 0x170c42f860c8c4b 0x217c2bc46878cc2 0x2aec2b146978aea 0x1aa602e8ab48d3b) (w 0xe1e1c3838b0a35 0xe2e0db8151154d 0x302356c1751399 0x32235cc0030012)))))) (q (q (q (w 0x42c446bd836e 0x1b461db8a0e8d7f 0x2862369ca790d01 0x34c04546dd8012) (w 0x1a32069c0510212 0x1e043a646e193d2 0x1bc634686e3844a 0x84237bc18d0c4d)) (q (w 0x6340ac820d0ba6 0x14043cc863a8ba7 0x26ac2e981b70382 0x63432983b902b2) (w 0x18ec09185c68a03 0xee40e181c10ada 0x27cc11143b98a02 0x1a042e9c5890a03))) (w 0x77c00789c3102e 0x1c1e2e3818b0ca6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425561),(8,12483739734),(11,133056611958907),(12,133056611442774),(13,10470162465),(19,864774697848676383),(20,1139547611231740130),(21,292766964819165209),(24,463924093771718670),(26,1425454),(28,100611824025647),(29,16711811217),(31,7822320313841489158285),(33,139103993389249),(37,12886179873),(39,15503999161),(41,58337460022442542435262478),(42,9298280516122008019097),(44,12886425686),(47,133053390217246),(48,1121530463339176129),(49,139103993200816),(57,6494042126903478927446),(59,136905037242544),(64,9150639005139001606187),(65,11677851678),(67,1094503917570941062),(72,12470512452569527910470),(78,97309933486111),(79,1099011912359174291),(81,16616891588724640790027769954500288533),(89,864747758673199118),(90,138554707361915),(91,123314123386407213708361757),(92,138554706968699),(99,16980582430),(100,15503851696),(101,869297544232149145),(102,1089998116370202807),(104,4612235521359776194637),(105,36558171682014199202284711022618157201),(106,134702188167317),(117,873801142584434822),(118,8966171565502290649262),(122,1139547609419432119),(126,1116992773347090489),(127,1053948423999258730),(129,9150449851754151936057),(130,121508719665298),(131,6789122479188201341073),(135,537329150581987266542282375308),(136,4464575989931483521055),(139,83569393803297),(140,15704383584),(142,10201727009),(148,105563586494497),(150,292766414593564689),(153,1053947873034772511),(155,133056611442718),(161,138554170097787),(164,1139547610426065079),(165,9150233632238431633438),(166,194621209395299),(167,307039355139028688265558638620),(170,9334921798841802350742),(171,1324114368627269638),(177,6936818038307289350166),(187,106115221422217),(190,9298275991627162722397),(193,12215058455),(194,12953518240),(195,85772108308513),(196,128101225758776),(201,9335110950571679088696),(205,995414828620726448),(206,8486186877131357364311),(207,16711876761),(209,9003105606937009897651),(214,133603750527158),(221,1040432681274704047),(235,76473745663677370404896920),(236,136355885326525),(238,11289920815357093109778),(243,129206375022737),(244,136902889455769),(246,4464580493531110973495),(247,138546787590233),(249,115459056443467),(250,127008760193063),(251,12953321625),(252,1134990677303369817),(267,136902150955153),(268,106115221397649),(272,1000285777286411089550051131417),(273,463919145969508377),(275,136904701427878),(277,8965959893569615552647),(287,127558852821169),(290,1117021362931589240),(292,9297861653862831292448),(293,128655343706142),(294,1053968769125146726),(305,106115422724249),(306,102265118662742),(311,1053944579600900150),(313,1425530),(315,136904701575352),(320,1089950282312065105),(321,138554169581598),(324,106115153797167),(325,128655343706198),(326,138554170466480),(327,138554170466497),(331,8389550127),(340,15571148995),(345,14794739153262386675778),(347,133053390217302),(354,53332153016342),(356,544983389170819097),(358,13423403142),(359,436899747228819481),(361,127008761061542),(363,138546720432214),(365,1139532212565377168),(368,116562259886225),(369,9297861653862831333457),(371,136903225057464),(377,128653061865561),(378,4612231017210728382493),(379,1486246156249423882),(381,792700060776931384),(383,103366643605651),(384,128656552321162),(388,35737282363409),(389,292764765259030545),(392,468430991934283823),(393,12886081569),(394,129757943144653),(396,9298280542513307066551),(398,1058470170803527855),(399,136902218358968),(400,76170812822610863387762719),(401,1135033560136122456),(403,75264192388990276721197106),(415,106115422896285),(417,126449676247070),(418,9298194943326745714759),(419,1522279351851835410),(422,837748703783444496),(424,1089973374069727248),(426,112434676561689027270869044),(427,837753101829955608),(428,139104597401788),(430,1089973374606598168),(431,133605831123122),(434,1053944577587634200),(435,16376553667),(437,138554706452566),(445,9150639005137525235801),(451,123314123386405014953541657),(453,97317986623519),(455,139100704678063),(456,1134992876326101017),(459,548886),(462,1053925883809448025),(464,8929066404872709161106),(466,7158165463547868733606),(476,8929282580404474601586),(478,121509458231453),(480,102262702284858),(482,139104596238397),(483,128658296397910),(486,15435948128),(490,1135043461780562040),(492,15705358563),(493,702614320642777113),(495,139104933011672),(496,16242229475),(497,16242262243),(498,8928926776787827171359),(500,138553901154415),(503,1089977225179488431),(507,1089997566144110694),(508,133053390217312),(509,1116994970424639603),(510,8597223194669492920498),(511,1135007169910759478),(513,136351924822074),(518,197919140266056),(519,106114617442457),(523,1121523314298642585),(531,463901001410535438),(532,873799495061995695),(533,128651115626555),(543,128655343706208),(548,15839584449),(551,1058442681200550027),(555,105563317608481),(557,69822218379288215059660832),(563,133603213631638),(567,4612240025509494980640),(570,37783470198896840988360736),(578,101709188136992),(580,33551270559020858906771487),(581,102816284008587),(586,55616380669045303061651592),(587,129207784300683),(588,9150688559029829476539),(590,842273747041992851),(597,1094503917571219657),(601,8670811988390866796691),(609,8966135536155247370387),(611,1089999765570019392),(613,1035933474257379361),(614,7084207325725359611937),(615,6789108968389319221393),(617,581900129672843494267743715462),(619,8634112134683976319087),(622,76473524203656097062863002),(630,12282355851),(631,1139532214780272816),(632,121502545149984),(633,1747451634491162658),(634,1842027226665943074),(635,562982942729912346),(636,126456320352314),(637,1805998429646979106),(638,14499591248083033849922),(639,14757953772949051621434),(640,73145620410350460981207065),(642,3186995),(644,15705358447),(645,1089999762885664792),(646,16308363294),(647,124804368777350),(648,282282369181081207639739269186),(649,1089999768120156262),(650,101716570980494),(651,3219829),(652,14942313105852063088706),(653,15052993570294320398402),(654,12212194982943049449538),(655,3187027),(657,56630755123222),(658,106664977424559),(659,103366643826845),(660,8633918500243380527242),(661,128655746220065),(662,3285347),(663,73449401725068867697614982),(664,76473745632138427104772241),(665,1040428282691068039),(667,436896998114123801),(668,128655746261056),(669,126456723005504),(670,80273610948638),(672,136905574113463),(673,806175123316138009),(674,1035908187906162790),(675,1089951383434608754),(676,702641815480746012),(677,1116972981198831736),(678,1053922586415644778),(682,16711876791),(683,139103993143472),(687,136904701427887),(712,133056611459195),(713,9335147005213866090698),(714,58639802121816479986286624),(717,806192165813674015),(718,53332488216593),(721,100059920646177),(727,1139516821147607193),(728,139104933011633),(742,15570960529),(743,1094478076094898315),(744,136355146301551),(745,8928908741497859006495),(746,824254950485975175),(749,16711549009),(750,96768432914478),(751,16711876801),(755,9335174031209676832968),(761,8486367013419199496217),(763,139104865837273),(765,76473524199153047258488986),(766,71031291777372783406145558),(782,819738700971434066),(786,56630687973398),(804,53332219781137),(835,1035927976698904626),(841,121510599205058),(842,292764765259038737),(843,6715299437806151417880),(844,1094503917638443206),(845,436897547735801887),(846,79170608947215),(847,12282380438),(848,15839617219),(849,1053945679448522926),(850,136905574121665),(851,1058448728514674830),(852,463918595743932433),(853,828762948495417479),(854,1089973376687415471),(855,139103993274569),(856,1094478076094898346),(857,544999333096513592),(858,136355146317944),(859,128656552321195),(860,10201784459),(861,436897547735474193),(862,15503851569),(863,133052584837144),(864,544988887064903712),(865,8965991420966902775942),(866,139103993397456),(867,1139547611231568050),(868,139103993348298),(869,851266649557827642),(870,136905573990601),(871,80273610948694),(872,4612235521360111607837),(873,9298280542510689173606),(874,86322065752122),(875,1134987379708313724),(876,864771402066083904),(877,80273610948704),(878,873795096478441611),(879,1425519),(880,74962329553702372451516441),(881,76472675203001115532853273),(882,819735405792378934),(883,1116998272918667321),(884,1040432131183337622),(885,139103053611202),(886,136351656386614),(887,1116998272918749241),(888,5132063721131487333410692451794969),(889,14315123807345938333762),(890,1139547611231617208),(891,8929282573806599028794),(892,136903694680231),(893,1139516821147631770),(894,103366643826827),(895,990902980709662867),(896,1058448728581857446),(897,106115490054319),(898,1139547611231699122),(899,40213731160109020086562675890466996311),(900,1135044010932404326),(902,1139547611231748312),(903,1139540461117472944),(905,15503769775),(906,1139516821147631786),(908,1044962120432017583),(909,15435948062),(910,15704383518),(913,8389550190),(914,8929061886975671803965),(916,15503745190),(918,436896997308817433),(919,783706608773414958),(920,864739511664902166),(921,15435948118),(922,1040455770481934478),(923,842269899086766219),(925,106114617491598),(927,842274297670213779),(928,14564270256),(931,4612231017210057261081),(932,544983387358937113),(933,9335110943972998709280),(934,544999332425170969),(935,842261651407437968),(937,138554170474672),(940,8633918497494601515146),(942,12953551008),(945,292764214899187734),(946,97311141625888),(948,103908211359776),(949,6899884008967802126368),(950,91812979466262),(951,1062963865631260704),(955,544999332425162777),(956,129207784038539),(957,544971292731113504),(958,139103993348266),(959,292766415130460189),(961,139104597401820),(962,864757652734271518),(963,1116999922856960055),(965,252231819058208793),(966,544965794837291033),(967,517946396499173398),(970,12953551031),(971,129757875871889),(972,103908211294240),(973,6899847980170783096864),(974,2312442309423725647719788750356546),(975,134698295296056),(977,1139544860908855483),(978,134698295427128),(980,1933520),(981,1103501219409182857),(982,1135044011537137865),(985,136903694680169),(986,16712106200),(988,684627416971264024),(989,1094477526070509718),(990,1094477526070542490),(992,1139539912905294018),(995,9150404794861318774800),(996,1139547057717362845),(997,999531),(999,436899747228549145),(1000,1094503914618151051),(1001,1094498968359362743),(1002,127007620407462),(1003,1099011915513651410),(1004,2454419176951518759556780883542050),(1005,138554371817693),(1007,136904701509808),(1010,7674390518600959262745),(1011,53332219789329),(1012,436896997308620825),(1013,999471),(1014,139103993348301),(1017,563003285641101341),(1018,396364600662482969),(1019,495449290290896910),(1021,396364600662482975),(1024,15503999159),(1025,133606435250359),(1026,66526963638304),(1028,139104530301141),(1029,999527),(1030,7748542322751646138400),(1033,128108608635078),(1034,15503999174),(1035,12282175623),(1037,114905878028302),(1038,8389509179),(1039,1135035764461666505),(1041,436884902009831449),(1042,106115557187614),(1043,106114684551321),(1044,292766964886265885),(1049,109413756493959),(1051,396364600662286361),(1052,9298280537013198717104),(1053,76472675203001665288863776),(1055,100617193570454),(1056,12953264273),(1057,1094477526137757862),(1058,6862981522973755818122),(1059,8523413676186859257991),(1060,136904701657304),(1061,1121529913650503896),(1062,1044962122311205058),(1063,136905574113496),(1064,1139539913844850889),(1065,9335174031210750476482),(1066,138555110088899),(1067,292766964886249497),(1068,544971293066502169),(1071,391843957598208031),(1072,1121502421899804825),(1073,1058466872805515403),(1074,121502545084448),(1075,463919145969704991),(1077,869297544366366874),(1079,851278747542053002),(1081,544971293066526745),(1082,292764215570333721),(1083,101167352135815),(1085,128654538793115),(1087,396364601467789343),(1088,601709890642780653209114591366),(1089,8633995072433034772634),(1090,8389509227),(1091,15089999657227778498594),(1095,136903694819512),(1096,1139539912301224081),(1097,111607812849678),(1098,1139540462862344379),(1101,396364601467592729),(1103,7158129430352400441490),(1104,31738066351074601230237730),(1105,1094477525197996179),(1106,7718420587),(1107,7718420539),(1108,109407313256470),(1110,136904768684185),(1111,1121523315976503490),(1112,76171476923422911161360416),(1113,139104597278925),(1114,73146875099735434166681735),(1118,1139516820409286813),(1119,127008761258182),(1120,15839338695),(1124,1094504467595583690),(1125,127558852821167),(1126,60479381282886),(1127,16980467920),(1130,128651250065504),(1131,15772434637),(1132,16980467793),(1133,136904701575321),(1135,1040455772226904199),(1136,1044962122311344322),(1137,13282200732404309229640),(1139,4538426026516776935446),(1140,136904701247569),(1141,1121515617918664857),(1142,1089974476467519658),(1144,136904768684215),(1145,139104932946136),(1147,15570698321),(1148,14564253847),(1149,9335174027911947329752),(1150,133605830877331),(1151,16980582593),(1152,8634067133876504051850),(1153,8560284662281073656002),(1154,1094478076094898330),(1155,941305654340493343),(1157,9335174018565091754189),(1159,138554908754137),(1162,116009685147786),(1164,128655075172406),(1165,851246854389030944),(1167,436896997979717657),(1169,1058448728716075162),(1171,837769594638655542),(1175,292766414929133593),(1180,126456051916854),(1181,128104917229738),(1185,1058449279075868826),(1186,8966176092743431454914),(1188,1094503917571219669),(1189,73450582312183234219262006),(1190,127005405601962),(1191,1139547611231772892),(1194,8523413684425008275478),(1195,114912589840528),(1196,873796744135131270),(1199,1040432681274695830),(1200,6567734513308464062525),(1201,91812912316438),(1203,74960485185533728843497504),(1204,562985691508981786),(1207,127008760971407),(1208,138550948356126),(1209,1035927976296177703),(1211,136904701657254),(1213,4501528034771005661234),(1214,136905037054153),(1219,10201538649),(1220,136905574121649),(1224,8929021365024385925136),(1225,7158183480145401471146),(1226,1139547061408858300),(1227,824256600088977543),(1228,1135043461848514738),(1229,7158178970498392998043),(1231,53332488224785),(1233,127008760971398),(1234,1094503917571063974),(1235,126456722677824),(1236,1094503917638443174),(1237,12416573610),(1239,544988887064510481),(1241,101716571013262),(1242,139103993397424),(1243,8929070911221920907410),(1245,1035927975692394550),(1247,129205167136943),(1250,96768768483463),(1252,96768768532615),(1253,76473745632152722500812994),(1254,1089973376754573487),(1255,1139540461520175292),(1256,9335169527061433770104),(1257,1053969318881394863),(1258,1139547607875936432),(1259,128655344214191),(1261,1139516821147680944),(1263,9150404799260976144438),(1264,74959009283906837427200087),(1266,563003285641371677),(1267,16644243545),(1268,544988885588344857),(1269,106115154436256),(1272,1053925882802675799),(1273,1089954680358510679),(1274,96768768655499),(1275,1089973376754573478),(1276,1139547611231649980),(1277,129208119345182),(1278,15637799054),(1279,138555177124016),(1281,128658095595687),(1286,1134992876326101023),(1288,1134986279256858705),(1289,702640713217220636),(1290,1053944579198673062),(1291,1135033558256771143),(1296,136905574113464),(1297,129758144053387),(1298,1135040155125456982),(1301,1139544859566686396),(1304,119311240134808),(1307,1139539913106530491),(1308,1058473471016042667),(1309,936845487637200952),(1310,66526426882078),(1312,1094477526137757873),(1313,12282355882),(1315,136902151209135),(1316,8670843516337842946223),(1317,102816283967627),(1320,869298093920854161),(1321,1094477526137757831),(1322,6752197464743073595478),(1328,9187451427393683931302),(1329,842270998262898835),(1330,842274297670353043),(1331,1040432681274720431),(1332,127005942538390),(1333,127008761110662),(1335,544992186270933014),(1336,1058470166910853254),(1337,544988887400505376),(1338,1135044011537268920),(1339,1135044011537260728),(1340,1135044011537260737),(1341,100617059246230),(1342,106114617524359),(1344,128658296397871),(1345,1139547611231748280),(1347,463924093771833369),(1348,9335146981571814932537),(1351,102264782405655),(1354,495436645638987807),(1356,391843957598109727),(1359,292766964886265881),(1360,292766964819157017),(1362,136904701575361),(1363,26391433494559),(1365,9298280536463442903216),(1366,6442901527),(1368,869298093920878737),(1369,1099011913835569335),(1370,56630687957006),(1371,106114617417881),(1372,96768768458887),(1375,122408351372412926619615298),(1377,1139539910891790493),(1378,123315045737123898500644930),(1379,837770698042949747),(1380,74960485185533728843595808),(1385,623994924424153867723857379388),(1387,106114684526745),(1388,136904701657263),(1389,1121529913650503855),(1393,15570960559),(1394,53332085841953),(1396,1116976276243611680),(1398,129757875871910),(1399,626471109206313434541332070432),(1401,139103993389232),(1402,15704383574),(1405,139103993077865),(1407,544971293066715168),(1412,133056611369071),(1420,55012581810496695578968118),(1421,4464404830053214715921),(1422,828762948562706567),(1423,9297807599672186568736),(1431,4612231007314452414493),(1438,8389484591),(1444,9298280537558256115783),(1446,76170997470230226033410202),(1449,11745239175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174a385c9f3106d 0x25bc2a38681017a 0x19940d98213003a 0x71438381590b8e) (w 0x290c1f1818b0cca 0x22f431d42138772 0x44c08d81270b52 0x8c437885888773)) (q (w 0xfbc31d89cd045e 0x19c41dc86650786 0x174e10980b90b8e 0x18ec39284851399) (w 0x2e433883b907de 0x1ab410985c70ba6 0xf8c40042138426 0x20dc16384410d02))) (q (q (w 0x171c000858913e6 0x2aca1dcc2130cca 0x77c53143ef8682 0x174e0f08a4a890b) (w 0x18ca1f7c48107dd 0x3ac44040398072 0x1bc60b5884681d7 0x1c1e10281f506e5)) (q (w 0x425a82e70731 0x1c5e00083988e23 0x11740e281750e21 0xcf42984711883e) (w 0xb1c203866c8a63 0x2624230471f8586 0x269c3f44721883e 0xb0c41b47258b6e)))) (q (q (q (w 0x1cae20882a88e4f 0x1cc2081c0fd0205 0x2a406c4731934e 0x1cf6350864e8e73) (w 0x272a3a1c8fb08c5 0x23cc1f147458882 0x1d4620f870d1092 0x16823aaca8109d5)) (q (w 0x1d5e319861f0efe 0x1d6e22086a1139d 0x23b23afc11f10e9 0x8c42144761885e) (w 0x16560c685948853 0x1d9e42682dd0801 0x1c0a39ac96f0e69 0x23e425a47718452))) (q (q (w 0x26ac14f47738422 0xd23bac18d0392 0x253234ac6950b2a 0x1e060c6877f838a) (w 0x8d42c0812b0cb9 0x2b9432e47898b3e 0x46c32e47918c62 0x99613285bd0b3e)) (q (w 0xa7414f82790f11 0x1e440898265039a 0x197409285bc84cb 0x259a132c2650ac6) (w 0x259c318478991d6 0x1e4e07780108f23 0x146a03dc07b021d 0xe1425b848301a2))))) (q (q (q (q (w 0xf3c1e881dd0712 0x13cc27a83ad0a0a 0x7c40cc810b029e 0x30c046829104c2) (w 0x743338201052a 0x36410a823b0156 0x19042eb865f01c2 0x3dc11e860704ca)) (q (w 0x23600882630c62 0x1340ba82e10115 0x190c061800f01be 0x1e4c04680a5014e) (w 0x34609c865d005a 0xb8404582ef007d 0x8406f817502f6 0x23405380d1003a))) (q (q (w 0xb432e81390c86 0x34c3c4403f8f26 0xf3c19783ad03a2 0x4e4132864307a6) (w 0x4413186310cba 0x22a046c3750f26 0xb82045c0510676 0x28ec09c807b014e)) (q (w 0x22c47586670dce 0x98c01681390c86 0xfc1ba87930022 0x1ec0db808c80f7) (w 0x241c044403f807e 0xb432e813903a2 0x16f400882630c62 0x2194085407b807e)))) (q (q (q (w 0x224197829104c2 0x994070821502ea 0x18c4016865d0272 0xfc3c9801104c6) (w 0xb82045c07b06ea 0x23604580a70c86 0x3c160802505dd 0x5e4026805101be)) (q (w 0x234044808502ea 0xdd404580a7014a 0x4e4321803f00f6 0xda4054402d805a) (w 0xaf41728738807f 0x1460168580809b 0x145403dc0210599 0x3c4007408585be))) (q (q (w 0x1a8a045c0210113 0x42c0408d83aa 0x2a61d3847e814f 0x2532053c21f014d) (w 0x3460c6815d05a6 0x142069c01909d5 0x7aa028c59f0436 0x1a7421340a18142)) (q (w 0x386132877a81bf 0xf4a07bc18d0ef9 0xb7403d410b85f6 0x57406481b3080a) (w 0x1f2c331410f882a 0x53e00880f70032 0x104432188e1109d 0x1eb445742d38cce)))))) (q (q (q (q (q (w 0xb763338643095a 0xb4c16e890f04ed 0x1e42169c667029e 0x126c13281b70392) (w 0x440c6894d05bb 0x126c37384a085bf 0xb7c16e828c85cb 0x1d4a169c14f05a6)) (q (w 0xb760e4818d0312 0x1d4c14f807f14e1 0x6c453e89ab08c2 0x197216fc1c91276) (w 0x98413c859f05ea 0xb7c16e82150532 0xb7633480110392 0x6343a9840b05c9))) (q (q (w 0x16543a942df8022 0x99432182df1276 0x126c37386310022 0xb7c0db80e085bf) (w 0x199430382dd0c62 0xf1c27540e1829e 0xbc4399832885bb 0x118402b843b065e)) (q (w 0xb7e49d81b113fe 0xb7e16f818d05b9 0x53c1b58011038a 0x386070866705a6) (w 0x120c33382df0021 0xb4c07081c50cd2 0x386332814f06d6 0x3841f1878107c1)))) (q (q (q (w 0x1a4c3a840e18022 0x1b1422084e7132a 0x1e641f183e1082a 0x6dc31882650c86) (w 0x53e1f183e115e6 0x53c47f827b1329 0x53e1f180110882 0xf84476842f0891)) (q (w 0x199a169c01107c6 0x112453c843d15a6 0x19a41f082d304c2 0x19a2169c14f06d6) (w 0xeaa16fc36b15a6 0x1d041cc835b01de 0x288442781750476 0x135426883ad0902))) (q (q (w 0x10b414382df0cce 0x19a41f083e3087a 0x29da16fc26106d6 0x2bfc333807702ea) (w 0xf84132826105be 0x2c6c2b142df8c62 0x128c4c3802d05cb 0x87407085ef04ca)) (q (w 0x289416986310c0e 0x1974368859f029e 0xb4c318836b0cd2 0x158a177c14f144a) (w 0xf8c13286430d2a 0xbd600882d30c62 0xbd40e8876100ed 0xb4c16f83e307c2))))) (q (q (q (q (w 0x199c0088607029e 0x199c53b821505de 0x53e0a783e105de 0xa4c14a827500a1) (w 0x208a028c60704ca 0x160410d8387110e 0xecc1db859f005a 0x181c32085d70cbe)) (q (w 0x3843f585ee805b 0x158c2988ac885a7 0x139c31882610612 0x9943218011146e) (w 0xb7e0c084410bde 0xb8432e899f0ac5 0x1df416f83ad0776 0x190c169801906d6))) (q (q (w 0x53e0a780e104ca 0x53c27588cf06d5 0x34c07085ef08aa 0x34e07085ef08aa) (w 0xcbc070c26515d1 0x5ec11a88ff08c2 0x4413d81cf0532 0x1e8c1d1847c829f)) (q (w 0xce406c80e085a7 0x197401f81450e82 0x542b183c30dd6 0x1b3c4e48ab900d2) (w 0x27c0e289930316 0x13204fc64309ca 0xeaa026c2e9028a 0x1cc02640e18bf6)))) (q (q (q (w 0x279c07080ef01e2 0x118417084a30602 0x111c26c82c10842 0x62c24884810cce) (w 0x190c0e28993031a 0x1b9c04f81c50e1e 0x53c00880d30c86 0x1ed43498720809b)) (q (w 0x13424689f900e7 0xd7a026c0d30c86 0x24ec1ec82c104a2 0x27e23080c90842) (w 0x18c4069826515dd 0x1360268261029e 0xb92070c2650ed1 0x994321876f05c2))) (q (q (w 0x6dc170846085bf 0xb9658d82950ac6 0xb7c22382c10842 0x123424886670dce) (w 0x34c30382650c86 0x1342f7814f0c62 0x99432182e485bf 0xc6c32182c10842)) (q (w 0xeec2f784e309ca 0x1cc33342e589ca 0x87417242e98c86 0x18c407084e505d2) (w 0xb7c5448607029e 0x136026814f01a6 0x7740a6852d0a0d 0x7fc10183f5011e))))))) (q (q (q (q (q (q (w 0x684053408f82a6 0x29e303841f0cce 0x114c2508487011d 0x119411e8607014e) (w 0x102c026866901a6 0x1984008841f0cce 0x19842298885082a 0x23e0268669082a)) (q (w 0x12e4212841505b9 0x24ea053c04d0cd2 0x29c331818d038a 0x23e008808f006a) (w 0x19a40e28b3d0bdd 0x8fa053c663009a 0x23c069866107ba 0x74406f40a7814e))) (q (q (w 0x6dc0e285ef014e 0x14434e40a78c0e 0x181c0268669084e 0x1a6c01683d080a3) (w 0x1974026866904ca 0x158c230832f0b7a 0x29c0478051037a 0xa6411b89e6805b)) (q (w 0xedc2cf827915ae 0x118419783d107a6 0x99401686310cba 0x23c008804d0cd2) (w 0xf743b3402d814e 0x198423086430ea6 0x13404780a7005a 0x39c143402d81a6)))) (q (q (q (w 0x1b0c367877504be 0x1184227815b00fe 0x6340d881af1492 0x34c026808f0ea6) (w 0xb42f780a70c86 0x1b7403540518022 0x21941d540df8362 0x1de402284770cba)) (q (w 0x99406f89230d86 0x7c0288461065e 0x1d4c0c681af0362 0x190c069804d011e) (w 0x4401685ef014e 0x6cc3ea807a8023 0xe92016ca030e26 0x1160ac81c10452))) (q (q (w 0x1f4a026c1230525 0x210c0b3891507b2 0x25ea028c18b031a 0x1fec308407b897a) (w 0x9c319408f8b8e 0x29e26f87da804f 0x217c251846b06dd 0x1fd2069c383015a)) (q (w 0x2bfc34640df8706 0x39e05d837281c3 0x6920a7c0e50b51 0x90414941bd89d2) (w 0x1d8a0dec065037a 0x102c0f641ff815a 0x6c40b686a683db 0x2fc52a423f831a))))) (q (q (q (q (w 0xa1e2ab875a84cb 0x36a16ec21b0f15 0x1dda03ec0dd00fa 0x14441f942df88d2) (w 0x13a419583350662 0x66e349819a85cb 0x81c174c41f14e9 0xc742f642ef83c2)) (q (w 0x153217ac4d708a6 0x143c036831d114a 0x1ca42a282f50a8e 0xab4287820b03c2) (w 0x30217ac1df001e 0xc260ef82fb8002 0x12f41eb8179064d 0xc2418e81b30a9a))) (q (q (w 0x81c0ea87290a8a 0x7842a3850f0416 0xbd40ef800f055a 0xc26111850a85eb) (w 0xc9e09b85130032 0x81c17a81c51639 0x197411185828657 0xc9a1adc66d0b7e)) (q (w 0x1abc3aa43278d8a 0xdd41738327006a 0xbac2038a7505d6 0xcac012820b03c2) (w 0x223c17a80bf040e 0x140433242e7840e 0xbae34085c70b12 0x160c2df811f004d)))) (q (q (q (w 0xdfc291402788ae 0x17d42f885770bde 0xbd405f832b0fd6 0xc84334411f8156) (w 0xc8633a85cb03f2 0x27c411143278e8a 0x4dc28980190a16 0x47c25b84bd064e)) (q (w 0x2fc173800705d6 0x47e0f082f507c2 0xb9e33882970ce9 0x941058227023d) (w 0xdfc2a7402585ea 0x163425b8588823f 0xbae06382ee844f 0x131c0c080f30f35))) (q (q (w 0xc4a177c4eb034a 0x1ec2b442f591fe 0xbbc02d856b0ada 0x23fc0db81d105ea) (w 0x111c19d846280b7 0xbb406787ab005e 0x16c01a402f82fe 0x12c4240802f038a)) (q (w 0x7840ea841f0aaa 0x9400580030416 0x290a017c2eb040e 0x2a04017405b8316) (w 0x25dc012805b006a 0xbe10581e107c6 0xf8417e87c104ed 0x6443be84410872)))))) (q (q (q (q (q (w 0x9400581e1005e 0x81c0f082e9040e 0xbe3e48140804b 0xa640aa81cd004a) (w 0x1dc411480010536 0xa24173405b84f6 0x290c01a805b03c2 0x10da02dc79504a2)) (q (w 0xa24397407b831a 0x83c37e82ff0db6 0x6a2067c05b10ee 0x29940c0815580ca) (w 0xa24336845305f6 0x33c0b08035104a 0x8340a8887702b2 0x16e114805b041e))) (q (q (w 0x6bc1d286a1032d 0x7040ac822913ea 0xe920bfc05b019f 0x56411489cd06ce) (w 0x1dc4103c4db0382 0xe920bfc05b02fe 0x56411489cd10aa 0x4841e7420b8382)) (q (w 0x188c25d868485cf 0x16c0bf820a85d3 0x3409d80c082ff 0x81c1428b1d0422) (w 0x7040ac80cf008a 0x27ac0bf822d0ee2 0x3418f404580b6 0x8b402280010182)))) (q (q (q (w 0xc642478a30819f 0x8440b988f10962 0x8b40228001019e 0x33c003831e819f) (w 0x33e47f81cf045a 0x3320bfc2890b7d 0x187c029866f1006 0x16c01a817f00ca)) (q (w 0x279c1ad8229008a 0xa2402280cf0002 0x28c2022c045006a 0x14e510827706c6) (w 0x8aa012c0250421 0xabc3e940cd803e 0xbfc067c00f0a1e 0x18f43a6857c82ff))) (q (q (w 0xfbc16442078522 0x4dc385850a8417 0x18ea108c001058e 0x80c0ff821513b6) (w 0x8ae27481a7036e 0x142a116c2551335 0xc5c16381e90e5a 0x107c230845d0a26)) (q (w 0x19c430881c515b2 0x194c1f182130032 0x144c163808e850b 0x19c41be81c5021e) (w 0x1a341f182130032 0x13bc371408f850a 0x6428584c7132a 0x194c00080450772))))) (q (q (q (q (w 0xa1624d808f016a 0x6403b82110a25 0x1de04780b50772 0xa143e480450095) (w 0x2d400b80770d1a 0xdf441d4077811e 0x7d441b4285843a 0x844032822b0a26)) (q (w 0x4dc4f9850b0306 0x1dc30880010032 0xd400b80b507c6 0x7d45534077811e) (w 0x142c1088513106e 0x400c813713e6 0x1dc0db803507c6 0x10042894077811e))) (q (q (w 0x2bc1b882c3058e 0x111c0f4850b05e6 0x193c05a83e309ce 0x23e20f8077097a) (w 0xdd42b581d10e85 0xf441e7832f0672 0x23a0e8c41f075a 0x12f405a81d10f32)) (q (w 0x1dc25e866f00ee 0xaf42498a2a83a3 0x19bc1d68a728423 0x1dc25e80b509ca) (w 0xa260e584608457 0x102c2b585870002 0x127c1978339044a 0x1a241be83d30946)))) (q (q (q (w 0x19bc2408077097a 0x1dc25e86890456 0x7460e88799057b 0x144c1ba88db05e5) (w 0x12f43378ab507a6 0x9410642eb80ee 0x8360048528804b 0x400c8309026d)) (q (w 0x5cc28984b506ea 0x8c4012815902c2 0x88c28942ed802e 0x4dc285839d05df) (w 0xf8c000801914d6 0x1dc25e82ed0d12 0x216428542f58006 0x193c17a800f102e))) (q (q (w 0x169c13d84c704c2 0x12f4176868904fa 0x2d400b820d00ee 0x13c177850a841b) (w 0xdf40db83a5045e 0x4dc337804b03a2 0x1a2410681590032 0x9f432783e305da)) (q (w 0x1dc25e827b098e 0x215a0e8c017016a 0x9ec26382610436 0x2d400b827d0b4e) (w 0x1dc25e81d10c1e 0x4c6098866e841b 0x984344821d0522 0x9f42d3827b098e)))))))) (q (q (q (q (q (q (q (w 0x7443078017016a 0x144a176c077097a 0x6456c813710ce 0xbb40e8860f07c6) (w 0x161c0008077097a 0xbb603b84bd041a 0x1a2400c833905d5 0x9842b5866f15fe)) (q (w 0x2d400b827b098e 0x1dc25e81d10c1e 0x642ed82ea85df 0xbd657f868885d7) (w 0x9ec263826105d6 0x12f40e181d10c1e 0xbbc00b80b500ee 0x161c4fe88ac85d7))) (q (q (w 0x15c1768375041a 0xbd403b84bd05d6 0x183c13d84c704c2 0x2d403b84bd03a2) (w 0x4c42d341d1802e 0x4c40e880008263 0x9ec263820d0b0e 0x1dc25e801704fa)) (q (w 0x8c40124131816a 0x23fc4ca415f82be 0x1bfa0e8c131016a 0x142a106c1eb04ae) (w 0x1c0c2d7821501a6 0x6409880170d46 0x164407f80b5026e 0xc02069c077097a)))) (q (q (q (w 0x23b40f5820d0012 0x169c08d822a841b 0x34c10683c309b2 0x2d40e8844701fe) (w 0x19bc09880170b22 0x4dc03b84bd0c1e 0x126c15e40d38032 0x4cc26380190262)) (q (w 0x4dc03b84bd01a6 0x3fc039868881ff 0x193c00b820d09b2 0x111c0988077097a) (w 0x23c3444073816a 0x1cc12d839f050a 0x640988017016a 0x4cc263860f0cde))) (q (q (w 0x4dc03b84bd01a6 0x2654388897c80e7 0x23e27386eb0776 0x4c432780b500e6) (w 0x2d2039c077097a 0x12f4098864f011e 0x4c415e408f80ee 0x16c09984c70032)) (q (w 0x12f409b801700e6 0x5b43a0401980ee 0x8c42aa82c1004a 0x2d422380190422) (w 0x1dc25e864f002e 0x5e04780730262 0x119a00cc051041d 0x24001801705f6))))) (q (q (q (q (w 0xeaa02dc2550eb2 0x8a431c407383b2 0x171452982151052 0x3cc07885a70a9a) (w 0x16c3de826101de 0x3cc2a6405b802e 0x5c529820f090a 0x3344d9407784aa)) (q (w 0x1dc07980f10a9a 0x1de02d801704aa 0x171431c8a9f0b0d 0x14410a8229045e) (w 0x16c03b84670f7a 0x145202dc01704c2 0x5643dd817f019a 0x16c35885cf0032))) (q (q (w 0x6602d86a3002e 0x121202dc5cf02fd 0xf642878167032a 0x1de00b89150fa6) (w 0x1dc0c5800905f5 0x5c529820f1086 0x210c10780770ba6 0x1b6203bc01714a6)) (q (w 0x14f42a4827b1052 0x8f436a80f30dae 0x82c31e408f84c2 0x15f43188231040e) (w 0x16da05ac2150522 0x9ec09480b50522 0x18fa05ac261042a 0x163408a82910452)))) (q (q (q (w 0x5c05a82830b5a 0x1dc10a80190972 0x23c05f80ef04c2 0x5c35887bd090a) (w 0x1dc10a80190972 0x82428a8194811f 0x5c066800300ee 0xaec48040b5811e)) (q (w 0x13740bd8719059a 0x33c261809b07b2 0x16c12a80770316 0x26e0478017016a) (w 0x95404d86b90eb1 0x5c05a805b011e 0x302047c077045e 0x2a7c141409b8696))) (q (q (w 0x23c114858d0c7e 0x2d402d8261045e 0x85400c84b9002e 0x5bc3dd401980ee) (w 0x6603b80170032 0x1de30b84c10c71 0x1641be842b0805 0x128c122408f8936)) (q (w 0xd0423e8481091a 0x92c0a180171136 0xd9402c80b58032 0xdea066c2150032) (w 0x6402280cd0462 0x1c141fe83d8819b 0x50c00b80d39506 0x2d2066c0cd0032)))))) (q (q (q (q (q (w 0xd94145837b044a 0x3340228077048a 0x8cc06940b58032 0x2d400c8143002e) (w 0x2d45338000819b 0x130430f40d387b2 0x3fe03b8133024e 0x4a62ad84c10ad5)) (q (w 0x34e05a822f01a5 0x2ac16386e90499 0x114047836f06da 0x33412280b50002) (w 0x34c145847f0682 0x169a00cc019002e 0x2ac205ac5970982 0x2d4094800104fe))) (q (q (w 0x48408d812506ca 0x44c21f824b01fe 0x9f429340cd8286 0x12c0e6829c81a7) (w 0x12c13d81130036 0xa0a07fc0cd01a6 0x169c11a8587022a 0x8d41c8858c822b)) (q (w 0x12e408a411b84f2 0x33413c80ff0236 0x15ac097866e822b 0x19d208dc5a7039a) (w 0x16b40e68571025e 0x45414f811b0972 0x33407f811304f2 0xa740e086a2822b)))) (q (q (q (w 0x4560668113022a 0x18fc14181270ce9 0xa0a08dc11501fe 0x46c25c80ff0266) (w 0x12e436b40ff822a 0x123423c41158a9a 0x4be4e883d48237 0x2382098c4551529)) (q (w 0x8dc18f41338552 0x5fe1548766826f 0x43a0e8c3e71141 0x6340d8410f838a) (w 0x8263f9866e840f 0xf64054420b86ea 0x1a241058277041b 0x9d41488215043a))) (q (q (w 0x18e434585a70c1e 0x3bc07f8019002e 0x83400b420b8286 0xfb43848752841b) (w 0x82c25c81b7041a 0xa5410a8276841b 0xdca108c4b90c7e 0xf6423f8341142e)) (q (w 0x6430a80bb002e 0xf4c16880b68453 0xdd41b88675079e 0x9b427a82290422) (w 0x2ec106829304e2 0x196431f80ff0022 0x19f42f180ef0b5a 0x6410584b90c2a))))) (q (q (q (q (w 0xfc40e840b78286 0x24c43f83730702 0x141c29f81dd06aa 0x2ec54c885f09f6) (w 0xa440cc826d0022 0x2dc348821d052a 0x16b430a85e30cfa 0x6410584b90c7e)) (q (w 0x8f407f801708ca 0x1a4205bc14301de 0xfc420641dd83de 0x14841a38093040a) (w 0xd4c28c82b30a6a 0x24e16a83cf076a 0x11f4240849f0cea 0x7741b783710682))) (q (q (w 0x3fc00b84650d22 0x3bc2d680bb072e 0xf62105c67d0286 0x5c106c47f051e) (w 0xdd45a484b48423 0x8441a0887f06e6 0x2dc10580bb046e 0x1064163867e8417)) (q (w 0x21fc1b98375096a 0xd0410642118176 0x5c10584b90422 0xbcc3f9420d816e) (w 0x3fc10682390cde 0x82c25c85a7016e 0x19ba05bc14301de 0x824106c68906fa)))) (q (q (q (w 0x82c25c85a7016e 0x2de0a180ef01fe 0x1ada105c3ff0c1d 0x76424c83ab057e) (w 0x1daa0ecc25b04be 0x11f40ec863f043a 0x82c0a180ff002e 0x21fa0ecc6910032)) (q (w 0x1a440ec834103de 0x76600c820b016e 0x157c08a80210365 0x50c0c58ad91406) (w 0xb0c2af8a168423 0x842114c0bb06e6 0x5c23f83d9038a 0x8441a082288423))) (q (q (w 0x76400180050eb2 0x6410580b704be 0x14dc2c642118286 0xd2c08a818b0002) (w 0x19d40a180170682 0x1240fc880c8453 0x8a433a87590002 0x50c05b825f0422)) (q (w 0x12607f80190416 0x157c16687d5103d 0x11fc1ec804902ba 0x50c12f82110452) (w 0x76400c820b016e 0x2a941064049802e 0x1a220ecc20906ea 0x6dc148821d13fe))))))) (q (q (q (q (q (q (w 0x96c13086390526 0x641058143016e 0x82602484b901fe 0x19fc23f83410c49) (w 0x12e405d801707b2 0x76400c820b0092 0x12e4104886b0b4e 0x50c07f80b70092)) (q (w 0x6400880190416 0x2de46a86748093 0x76634484b90d21 0x1882024c0490505) (w 0xdba104c6770982 0x130430c420d86fa 0x123403042118c9a 0x18602480170e0a))) (q (q (w 0x91423e821f0f3d 0xdfc00c826f002e 0x64137887f0682 0xd92114c49b0496) (w 0xdf421f8229046a 0x61421f8237048a 0x8ae13d875c830b 0x96a0c2c049030a)) (q (w 0x65211cc27b05a6 0x22c20342558382 0x1a8c0b7817b0e76 0xac41ec825513b6) (w 0x1c5413d825b008e 0x9ec12d80a90092 0xdc2023c0170092 0x2d424f887f0126)))) (q (q (q (w 0x82400b84650276 0x22e1be80bb0422 0x184122837d0451 0x12040454093808e) (w 0xd9443f834108fa 0x3fc00b837d0126 0x92c00c826f030a 0x10fc0238061048a)) (q (w 0x83421f4047808e 0x9bc12580bb0682 0x11c04740618032 0x18423e84810946) (w 0x11c03b8017043a 0x1ed2030c01904de 0x11f41a0887f06ea 0x92c0308245091a))) (q (q (w 0x12400c801704de 0x1241ef801680c3 0x13941d1825a8117 0xb404f408f8092) (w 0xabc4f38001038a 0x24e05388b307b2 0x23c049839b09c1 0x184024801708f6)) (q (w 0x1a0a047c3750116 0x39c16182c7102a 0x23c23886130682 0x5c1ba808b0b92) (w 0x21fc309408b8032 0x22c1a080190b92 0x2a0c11d861c811f 0x23c38283d90832))))) (q (q (q (q (w 0x6400b83410116 0x6dc116408b8092 0x2a842c580010526 0x1ea2047c2610cae) (w 0x136c04783ab061e 0x11c31e806101fe 0x11f42e480190c26 0x5c024808b0d8e)) (q (w 0x24c22384e68127 0x124432b82c10dd6 0x22c02486c708fa 0x220c1d54093802e) (w 0x29e1cf84dc813f 0x143c35182cb0e25 0x27c07980f1011e 0x18f403080ff014e))) (q (q (w 0x172400c8613008e 0x11fc1ec80490d8e 0x24c15d80170116 0x23e35985be8117) (w 0x111c20a81c508b9 0xb041ec80010127 0x11fc02381030562 0x5c024847d0922)) (q (w 0x2a6045849b0032 0x18ca05ac7850b65 0x7c40e841858d66 0x1284251829105b2) (w 0xa5442f81470372 0xd20e8c0bb0406 0x24e1f681d10126 0x61404986ed0945)))) (q (q (q (w 0xb04054808f0936 0x120402380ff0032 0x124423f83d90562 0x5c024808b08fa) (w 0x5a40c48406811f 0x128c24d89e70002 0xb2c045847d0902 0x27c07980f10a1e)) (q (w 0x11fc1ec80610576 0x101a049c08f002e 0x40c00081690836 0x3c428782cb0126) (w 0x23c15d809f01e6 0x126c03080470032 0x5c23f83d90116 0x1840248017014e))) (q (q (w 0x1f62049c39b011f 0xa440cc83eb03f6 0x80c0a3829503a2 0xdf4319409f8176) (w 0xd52053c0bb06de 0x140c28b84fd07ce 0xb04181809f02ae 0xa4400982c703e2)) (q (w 0x131454c885f06e6 0x21fc1c083790176 0x4c15180e68027 0x12407f8465014e) (w 0xd04157808b008e 0x4e00b808f0692 0x126c376879f1165 0x12400c80130582)))))) (q (q (q (q (q (w 0x23c1a482af0116 0x20ea009c093002e 0x24c045804901fe 0x1bb402380190c02) (w 0x27e045849b0032 0x19b4209876d080d 0x39c05d82c3058e 0x27c009808f0682)) (q (w 0x27c43f808b06fa 0x16da009c08f0682 0x3fc0098a3d1076 0x24c04580470092) (w 0x126c10e86ec8027 0x12432486088093 0x12610e849b0f8e 0x42458b53001d))) (q (q (w 0x18405a80490696 0x11c24d8103002e 0x22c009808f055e 0xdf437740498032) (w 0x2d4024860110fe 0x6404783410026 0x44045849b008e 0x12ec30f40138032)) (q (w 0x1cac55540198cea 0x61c1ed8582808f 0x18613e852e8093 0x1aa045c16d107d) (w 0x1722047c0050012 0x11443414093816a 0x183405d85c2813f 0x17fc25f8610814f)))) (q (q (q (w 0xafc2af87168153 0x1c4448540b58576 0x1f0422082bf077e 0x3fe00b80b90ca6) (w 0x186c05c87c1002d 0xd420a3c0ff097e 0x2d41668b530c92 0xafc3f6871707c2)) (q (w 0x16d41fc81470576 0x2e400b80ff097e 0x8442240b586ea 0x5d420382cd0006) (w 0xf8420c84b502de 0xbe422284390fda 0x2d405c80170576 0x186c25f865281ff))) (q (q (w 0xb1c2af83f6828f 0xd741bf88370586 0xb0421184b50476 0x2d405c87b50926) (w 0xadc02f814701fe 0x23641e940b587f2 0xd741bf812101ff 0x17c05c80170002)) (q (w 0x2d605a83f9056e 0xa2a0a3c46d06dd 0x1dc21f8365059e 0x23fc38687c1072a) (w 0xaec15a83ad016a 0x249c30a4157883a 0x61625d863e82db 0x62620e833d0b99))))) (q (q (q (q (w 0x6661b086931205 0x123c1e4831b0629 0x2d40cc84af077a 0x1140084199883e) (w 0xd9c375405980b2 0xf640d141d1891a 0x15ea0d1c0b50026 0x186a0f8c58d0976)) (q (w 0x156a0fdc65b0976 0x25c400c859d0312 0x62630d8199075a 0x6240abc15703a1) (w 0x55c05a4189816a 0x7463f481f082af 0xeb40f881f905cd 0x644b881890976))) (q (q (w 0x10740cc418982ae 0x8ec25a815703f6 0xe540cc42098312 0x55c0fd81890412) (w 0x2ec53d816c82af 0x44b880590156 0x1fa40f8837506e2 0xd144b8801900b2)) (q (w 0x2d438b8adb00b2 0x6260a18393072a 0x666174822312e1 0x7c41ba83991292) (w 0x82605a81430312 0x50c10484ab0331 0xdd40c481f1016a 0x156c25d85708313)))) (q (q (q (w 0x6260c480588333 0x644b881d100b1 0x744425834483a3 0x2d40a1818900b2) (w 0x7440c4819e83a3 0x6240ab894e8313 0x1a9403b41d1816a 0x68c13784190056)) (q (w 0x55c4fc8261091a 0x74406680b50312 0x8c42a081d680ef 0x624246836500ee) (w 0x179a03bc1d1016a 0x1ed403b83950726 0x55c05a8189091a 0xdb416380a680ef))) (q (q (w 0xcd456240b586de 0x13aa0abc3cf07a6 0x87c42f4189802e 0x7460ea80128347) (w 0x1942ee41d790be 0xb4230420980ae 0xd420a88cb038a 0x1f92016c4550a12)) (q (w 0x73c064420d8706 0x84613f875c8193 0x92114c07709d5 0xc9434d425582c2) (w 0xab421d426d86e2 0x1654138c18d0562 0x18cc096861e84eb 0xce435442778b42))))))))) (q (q (q (q (q (q (q (q (w 0xa1629c84ea84fb 0x1a43f480010af9 0x15c05983390aba 0x269c31b86310b6e) (w 0x18cc00f8021134a 0x10407486d88517 0xa7e361892281d3 0x13ac30b80630309)) (q (w 0x1ac19780f10396 0x10405986d900da 0xfb4145853b00ae 0x72c031863e80db) (w 0x13ac000855d0976 0x2cc2be832f0672 0x269c29d86330fd2 0xcbc36240b387da))) (q (q (w 0x5341f98ab50816 0x109431f84ff0a5a 0x5361f689a70a76 0x15740008067053d) (w 0x2ad43e783390afa 0x18cc145862f00ae 0x13ac0a683b7030b 0x12c03680b30c2e)) (q (w 0x16dc23280570b32 0x1b61f6853b0c66 0xce420585cd0ab9 0xebc55a82e5065e) (w 0x185c07586cb030a 0x18bc212846500ae 0x18cc145862d0c6a 0x3fa059c3ed134e)))) (q (q (q (w 0x1dc31f863d06fa 0x18cc059823d0976 0x13ac145806d01d2 0x13aa059c3ed0a76) (w 0x1802075c3ed0a76 0x1cc405580bb14f6 0x3ac03b863d06fa 0x9c0008067053e)) (q (w 0x1b407480b30626 0xa2c31783ed0c66 0x2ec4b1406d8b6e 0x11fc30089a303aa) (w 0x1de436c834b11fa 0xa2c036863707ba 0x2752036c6310b6e 0x271436140b38b62))) (q (q (w 0x1cdc1038013002e 0x3ae19c86ba81d3 0x22d20a6c37d06d9 0x3c424e4185800a) (w 0x1cb2145c43b0a1e 0x2fc0c242b38586 0x6760ce866c830b 0x150a15ac1c1040d)) (q (w 0x4dc45842b7843e 0xa644ed866504f2 0x18443298201042a 0x199215dc1cf008a) (w 0x184415d82bd8176 0x19c408985c7008a 0x54c36942bb83aa 0xa6c102827b057f))))) (q (q (q (q (w 0x1e2c10f82150d1a 0xa6e0228611015a 0x162411a817701ad 0x7542fc82bb0536) (w 0x35e04a80990b8e 0x41e09f8235020d 0x73410289db057d 0x1e2c10a821f0d1a)) (q (w 0x35c0838589015a 0x18442fc8099012a 0x7ac2e381d5008a 0xcfc1f24095808a) (w 0x27cc1e740ad8b8e 0x41e4f9866481af 0x1c5437d8a3710f5 0xf3c1d683b70d1e))) (q (q (w 0x40568671020e 0x25419f85a9012a 0xcbc4488280812b 0x1dc346838d07a6) (w 0x48427580170172 0x2542e386bf08aa 0x1d7204ac6710bf2 0x1a3a056c27f027a)) (q (w 0x120413084c906b2 0x13ac00b84a313d2 0x17e4112838d08aa 0x41e04a863b0b12) (w 0xcbc0a8809d0fbd 0xb0c20883d3080e 0xdfc11188370d02 0x4d42fc86650b8e)))) (q (q (q (w 0x1a342c480950c76 0x2560008671020e 0x18ea04ec9430c4d 0x7435341078526) (w 0x72408340238046 0xdfc3324107836e 0x4ec2e385890c92 0x254528856d053a)) (q (w 0x98413585a90392 0x2544b4863b09ee 0x41c04a41358ce2 0x9841438b08820f) (w 0x9ae0e2809482ef 0x4d4347824f02ee 0x224c21a417789d6 0x27f420a805707c2))) (q (q (w 0xcbc00b84e9012a 0x5c22089b500c6 0x2540bb81c5049f 0x184209ac1350d1e) (w 0x5de04a8213057a 0x62209ac1350c4d 0x60409a829b831a 0x1dfc04a42bb812a)) (q (w 0xafe4d58094857b 0xcb425a84590411 0x1a343fd82f106ea 0x29bc163843b00f6) (w 0xafc15e868107c2 0x13ac10981770c22 0xaec33880950312 0x41c127407b8cca)))))) (q (q (q (q (q (w 0x189c27580b90482 0x209a03dc07b026a 0x4942c4863b1322 0x2540898121024e) (w 0xdd42788108820f 0x2ac24a807d00f2 0x19c4083807b01c6 0x19c2a380a50272)) (q (w 0x189a03cc09500d2 0x8140ea82471246 0x13ac00b82130c22 0x6c40d7815100f2) (w 0x41c03d80e3012a 0x90c07040798ce2 0x63403ec62700ee 0x13ac1d280170c22))) (q (q (w 0x1ec04a86530356 0x1842052c671020e 0x194c10980e900fa 0x1e405284eb012a) (w 0x1ec09c88270c76 0x13aa03cc671020e 0x91c37b407d82ee 0x26ac2758201002e)) (q (w 0x85403e822f0c22 0x41c03d809500f2 0xafa03cc56d0ce2 0x39431380950536) (w 0x1f6338810700f6 0x13ac052c5fd002d 0x151c39f86110176 0x25439b80e316a6)))) (q (q (q (w 0x1ec07286270cca 0x16a403e8671020e 0x147203cc56d00f2 0xc1403ec2f706ee) (w 0xca41e883d3006e 0x199414082c500ba 0x13ac00b8177084a 0x19e4328807900de)) (q (w 0xde338810700f6 0xf4c019830d00f9 0x17403a832907a2 0x72c2b640338672) (w 0x109433282c50066 0x19e4328801702ee 0x19c4083807b012a 0xdc019c4eb036e))) (q (q (w 0x5c121809c806f 0x13ac13080e3012a 0x1d60a7862680df 0xac14080ad0c75) (w 0x189c07283d30b52 0x184433289f31286 0x38c04a80170426 0x1624338810700f6)) (q (w 0x1ec037803709d6 0x1842037c671020e 0x25432984290056 0xdc2c48671020e) (w 0x19c4015c6e10066 0x1bc13080370b12 0x9ec13f807480f3 0x1ec03780790c76))))) (q (q (q (q (w 0x13aa037c671020e 0x199203ac06f0172 0x9e42d483b701ae 0x1a3c338810700ea) (w 0x128a03ac03700de 0x1a341c684eb08de 0x1d414c8a47042a 0x16243388107012a)) (q (w 0x1bc3478033006e 0x5c4a180b88067 0x1ec071809509d6 0x1be0378671020e) (w 0x18ec03782610055 0x19c401b85890066 0x1dfc20a8a388057 0x11443404033821e))) (q (q (w 0xcc04a40378056 0x9ac0158b09006e 0xde0e280328057 0x1c62015c02b0b8d) (w 0x59c4fb817b0e4e 0x16dc02286310f02 0xdfc319406f808a 0x1be022863100de)) (q (w 0x1142f487810d59 0x1d411781ba80eb 0x1142f4806f0afa 0x5e40bd81ba80df) (w 0x17a403781671352 0x5c142406f808a 0x1aa03ac04500de 0x5ec38c802109da)))) (q (q (q (w 0x6ea03cc0450bd2 0x1142f48079038a 0x1e40e281b280f3 0x1e602285e902ce) (w 0x1e402281c30bd1 0x78c00984ea80f7 0x27d429986d90a72 0x1bc03a807900f6)) (q (w 0x1be02285e902ce 0x1d61ee88d71289 0xb0c03cc9a50055 0x1f608b858280f7) (w 0x5ec230807f0e9d 0x25613d8299053a 0x1c4c41b82c70d0d 0x1a5c11b878b13be))) (q (q (w 0xa6410a801103aa 0x16ca04ec04504f6 0x1b0c010809d0402 0x85404a86fb03aa) (w 0x9ec14c89930316 0x5bc0d980450306 0x1562010c27b0532 0x1742b7409580ba)) (q (w 0xa6411a8020813b 0xfc4252402184f6 0x12042dd87fb0406 0x95c20482390c96) (w 0x195c155821502de 0x46c003800b13c2 0x2c400682b1055e 0x9ec14c82350afe))))))) (q (q (q (q (q (q (w 0x11401086050022 0x7543c585ba815b 0x15fc4d580ad0df6 0x9ec14c8215046a) (w 0x70401080450c0a 0x23c07789b68043 0x11840d9807f0282 0xa7411a817b02de)) (q (w 0x9ec02281c10532 0x49433940218042 0xb6a03fc5c90ade 0x9ec3ae89d5039a) (w 0x1d743a7825a815b 0x2c64ea81cd04f6 0x240ca84310755 0x2c40f580a104ae))) (q (q (w 0x2cc056889511da 0x286010827b008a 0x114c0d4818102c5 0x1140c140ad82a6) (w 0x23604682008163 0x9ec341821f0326 0x4405089e70a46 0x2ce0588021008a)) (q (w 0x16142ba80650159 0x8401a827b0166 0x88c2d940ad8162 0x15e4050801113ce) (w 0x2b602280ad0c1a 0x18241e9832f0191 0x444ef822b0226 0x2c605680a1008a)))) (q (q (q (w 0x1012046c2150119 0x23b44ca842f1152 0x5bc0bd808d1352 0x11413d81cd0532) (w 0x8400889e70306 0x2c405680450142 0x234010802e811b 0x413d875d0142)) (q (w 0x2664015402f8042 0x28623f802a811b 0xaa056c4651329 0x7140d740b188f6) (w 0x81405d86668167 0x184c2e4825f03aa 0x2ce05987bd02a2 0x62206bc1b7035d))) (q (q (w 0x15ba070c1650d4e 0x17240708069009a 0x1140b2863d01ae 0x2cc04f826103d6) (w 0x13aa06bc25d000a 0x70c05240e1813e 0x172403586670176 0x2cc0708017047e)) (q (w 0x35c2a581df0c26 0x1a2400b87ca814b 0xf84052849701af 0x6343bf825f0166) (w 0x2ce0e28a48814b 0x38632b80a504a6 0x6dc0e0804d0c79 0x195c2e4808f113e))))) (q (q (q (q (w 0x38412c8261014a 0x152a026c56f031a 0x104026806901e2 0x1b0c00b404d814a) (w 0x1ad400480050026 0x152a002c657009a 0x1f2a004c06900ce 0x134344802f03b2)) (q (w 0x35e02680d681c3 0x1fdc1e8847703e5 0x814341815112de 0x78430980bb04fa) (w 0x15c3e5801303aa 0xce433385d10d12 0x35406c40578ce6 0xdd44f3801d002a))) (q (q (w 0xf4c2a5814509ca 0x1040778253073e 0x1f2c02b801303b2 0x172434486730672) (w 0x38406b807f0ade 0x1602680050012 0x1632004c8a30055 0x1c1a00ac5870972)) (q (w 0x2ec0ea84790682 0xa410580110506 0xa6009807703c2 0xa442484a90265) (w 0x5bc45484068053 0xdd400880010306 0x2142af40418962 0x784258804102ba)))) (q (q (q (w 0x4c014847300ee 0xa423987b50832 0xdd405a40298026 0x4408d834107be) (w 0x12e433f404183c2 0x52026c2c7142e 0xdc41ba837f033e 0xa0c10580bb016e)) (q (w 0xa41ec8041009a 0x4c03b81e10022 0x10603e857c8053 0x1360c382170239) (w 0x2ca02bc1c710c1 0x81203fc64b04c2 0x1ccc0ea860d014e 0x3c11689230966))) (q (q (w 0x6bc00f877902a2 0xf840e28a49040e 0x113433f818d0c96 0x2162288455006a) (w 0x29243bc822d053d 0x6340d78207003e 0x41406e8584814f 0x5c416e80c30336)) (q (w 0x75423b860d10c6 0x248c45187bd053e 0x81c00f8a49045a 0x192c05389ab035e) (w 0x1134228867f031a 0x7e0428455006a 0x72c14981230ad1 0xd403f801f036e)))))) (q (q (q (q (q (w 0x1134228867f08aa 0x2bc1bf826c803f 0x192c117852480ff 0x1ccc1e6807f0b0a) (w 0x21622a803508a2 0xaa053c4790055 0xf7401540b388fa 0x356361802a816b)) (q (w 0xaa06bc46507c5 0x11dc01540d988e6 0x38e246802a81c3 0xaa082c4910055) (w 0x78401541078696 0x45e247802a8213 0xf82091c1e50055 0x1f4c015413588ca))) (q (q (w 0x50634c802a8273 0xaa0a2c8090055 0x164c015414f9192 0x58e4a5802a82a7) (w 0xaa0bbca410055 0x2154015417994a6 0x62e559802a8313 0xaa0c9ca830055)) (q (w 0x1bd401541a990a6 0x6be286802a8357 0xaa097c465025d 0x1f5c0154087810e) (w 0x2e623280b88363 0xaa0d9c46507f1 0x23f401541bb88ce 0x17e232805e839b)))) (q (q (q (w 0xaa0d6c1ad0055 0x46c01541df8f7a 0x7861b3802a8237 0xaa028c0510055) (w 0x241401541e39352 0x33e067802a83cb 0xe8202dc05b0055 0x119400b41eb88ca)) (q (w 0x7ce2328226802f 0xaa04dc09b0055 0x212c015406180c2 0x3b6076802a8413) (w 0xaa054c4650151 0x11940c2406d80da 0x84e14f802a830b 0xaa10bc7d10055))) (q (q (w 0xa4015407580ea 0x23fc0e480468053 0x9c40f582128057 0x19242ac4047831a) (w 0x8ae0178614844f 0x1822116c9bb0fd1 0x8d62bc85b30242 0x103a0b6c16d09d5)) (q (w 0x168c30042398226 0x8d611a80010472 0x4f609e82790eb9 0x1742120c8c1117d) (w 0x247a121c4eb094e 0x13343234247865e 0x16fa127c0070016 0x214430a4187830e))))) (q (q (q (q (w 0x1e741a783af0582 0x20141e98307065e 0x8d4301860b14e6 0x2d446b80110c0a) (w 0x51412082c084a7 0x90605a88d70882 0x212430986ed04a5 0x1d630280b500ea)) (q (w 0x94e306845102d9 0x1abc366425780ea 0x96e22081a901c6 0x72c30081bd0bc9) (w 0x18c2ac81b703a6 0x202c1e9832f0672 0x183412b825b0dda 0x17fc302823500ea))) (q (q (w 0x5cc0a040638c12 0xb0c163860d00f2 0xa22031c01100c6 0x1d61978a110e12) (w 0x1e601b80d7021d 0x43e08c837d0ba1 0x5062b98a13123d 0x15920dec03900dd)) (q (w 0xce448f411f823e 0x7460e88200846b 0x95e003800d0181 0x13aa12dc4cd0db5) (w 0x10fc275425f816e 0x16d4090857a84d7 0x19b4225825e84f7 0x276c135425f8cde)))) (q (q (q (w 0x19bc336844b04be 0x9fe147825f8392 0x97c13f89db13a5 0x8601089d70392) (w 0x8405b87cb0cdd 0x2ce24080b28043 0x18cc2df897303fd 0x19020ffc6090b06)) (q (w 0x39e15382a301ce 0xaa098c1310bd5 0x984143402b846e 0x87414a8aff036e) (w 0x39e07385b884bf 0x53615382a30299 0x34213fc40b0f49 0x71421440d1816a))) (q (q (w 0x39e07386030542 0x39c15282a30261 0x53432040e78b72 0x39c32a41318c8a) (w 0x22426940e78262 0x2260b2849704e2 0x4c633a802f0c65 0x273a0a6c2e108bd)) (q (w 0xa4c0a8826115da 0x8340974165834e 0x247c19787df08be 0x2bcc33481f30cea) (w 0x6840008017096e 0x69e0908674825f 0x107c05a81331091 0xa0601484ea8267)))))))) (q (q (q (q (q (q (w 0x101a127c00d049d 0x106411881610ee6 0x4dc15c839882c3 0x4de0e785df0e82) (w 0x26fc0c686f914c1 0x23605a808c839f 0x2c20d3c1a70b95 0x4c05a81e304fe)) (q (w 0x80410181d502a2 0x6460c8877c8163 0x414081cf0451 0x67433041e386ea) (w 0x80e01b8000833b 0x19b213fc119079a 0x17401b88cf1036 0x13ac00c843f0aca))) (q (q (w 0x402c85bf04fe 0x2ad4360868284ff 0xa1601b810e8507 0x9141fd8441029d) (w 0xa1419484eb05e2 0x1674324817d0506 0x17242b7809d0672 0x9fc000801b00b2)) (q (w 0x2ac133845a813b 0x6c1e9406f80de 0x16404e827f06fa 0xdc40378558829f) (w 0x114419285690ff6 0x904094406f8342 0x1584275834d0332 0x6860558a7a8333)))) (q (q (q (w 0xb1c3fd83710ab2 0x154c03781990ad2 0x53c50983390ab6 0x6c02c809d06fa) (w 0x154a04ec27f0002 0x284c19c855b00de 0x1640cf837507a6 0x27413f80010036)) (q (w 0x1be04e807709d6 0x2762df82350ae9 0xae3f5802b0069 0x1d5c0db821500a5) (w 0x247c336802b04ee 0x16402e8077156a 0x6fc05180f880a7 0x99c096892f00e2))) (q (q (w 0xf34275407181ce 0x1c4319802b0147 0x1764335861f01ca 0x14c19c83370666) (w 0xdc2c3402b80ee 0x1154226819d006a 0xce427583d3156a 0x1dc02e802b0b06)) (q (w 0x16400d806f013a 0xac0a085a08057 0xae037801b00b2 0x14e31982250ead) (w 0x7540ed80b30e99 0x114304878d043e 0x19cc1b7834100a6 0xac4f3891f0c3e))))) (q (q (q (q (w 0x6c037809d015e 0x6cc120405380b2 0x19b42758019087e 0x191c1b88523064a) (w 0x14c19c8059015e 0x279c00d8059013a 0x160a029c06f0056 0xac4f380530fce)) (q (w 0x4a2015c06f0036 0x238c27584810f06 0x15bc1b88a6f064a 0x14e1e9833500b2) (w 0x15a4133876511d1 0x1dc47f880b0aba 0xec428c853500a6 0xcc41e783ad05c6))) (q (q (w 0x154405783d3066a 0x153c2ad85530ace 0x1bc0158565023e 0x6e07380590036) (w 0xae396832509d5 0x15a029c0c70b95 0x2142754057827e 0x23c40b9802480bb)) (q (w 0x734367406f8462 0x210400d407182c6 0x27605d826c810b 0x1462059c0d70811) (w 0x39c37940c781ce 0x3960738abe81af 0x792073c0e702ad 0x3bc0ef40f984c2)))) (q (q (q (w 0x4a605884ea823f 0x6f201cc0450071 0x1240c3412d808a 0x4fe090891e8093) (w 0x8f402c81a106e1 0x8940f7858d0002 0x8a20a0c0450c7e 0x1f94348414f847a)) (q (w 0xfa40a74157865e 0xb343848718829f 0x18ac0a783ed082e 0x196c11986ab00aa) (w 0x15c31f40558002 0x48409385710b1a 0xe2c203414f824a 0xb0c16387090fbe))) (q (q (w 0x4fc41b8321065e 0xd4000858d03f2 0x61e33485cb0cea 0xfb40a78075123d) (w 0x19a42c681f90646 0x5c01441998b96 0x1fec1ba819e837b 0x6620dfc615142e)) (q (w 0x76e33a818711b6 0x76c1ba807507a5 0x53c0cc81bf07da 0x19d42e58669030e) (w 0x1540b0832080eb 0x55c09f405580ea 0x77433480010b1a 0x247a03ac675024e)))))) (q (q (q (q (w 0x55c022863f024e 0x18fc09386690b1a 0x77453d814f808a 0x11431f80750cea) (w 0x3a0abc5cb00aa 0x1aac31580bd0e6e 0x129c10a814102ae 0x28440e584610816)) (q (w 0x1a4432d83d3065e 0x18fc03a814f024e 0x19d402a81dd008a 0x5063348a170b96) (w 0x1b5c4fa81cb163d 0x18fc09380bd017e 0x5040b38a7b008a 0x11431f8075029e))) (q (q (w 0x1540ee86750b96 0x2fe13684ea80eb 0x28440e581ed08c1 0x185433a8669065e) (w 0xf4c02a869100ea 0x1540ee8675024e 0x210450841418b96 0x19d455b8a0d07a6)) (q (w 0x48410f810a829f 0x18fc0e4814f0b1a 0x1a4433a85cb0282 0x1d430a805503ba) (w 0x217c23680b08283 0x87c09f802b06de 0x2ec33a80010b1a 0x1a442e586690282)))) (q (q (w 0x1d430a805503ba 0xac53786848057 0x1a4403a86150176 0x19a42e5867500aa) (w 0x1560de84ea8057 0x4240bc805b041d 0x128c235820080b7 0x8c0594075843a)) (w 0x8e0b5895f1066 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(2,1116995523670302840),(4,842266599142613106),(8,1491030),(9,15704932475),(10,1135035759159369752),(11,15704481907),(12,138550948356192),(13,12483526800),(15,1035930726082027551),(16,128655813894240),(17,69822365993791350706856051),(18,1121499123901980838),(19,12886147105),(20,136904902140018),(21,2064508),(22,1917039),(23,16980123835),(24,463924093771718670),(25,129208119853231),(26,1425454),(27,15772475567),(28,12281446447),(29,16711811217),(31,121506505072786),(32,105563317084184),(33,139103993389249),(34,1581239),(35,581888342461598770553766887558),(36,10470228001),(37,12886179873),(38,1121502420288675873),(39,15503999161),(40,56524071293057989585592434),(41,16711122974),(42,16712024174),(43,1121502421832638609),(44,1523798),(45,846779546632380530),(46,1035928527796969503),(47,102262836715550),(48,76471716269595242729095282),(49,8670807484237389152287),(54,1058451475145834560),(55,136903694704823),(56,68311208512080539250507830),(57,9150688557930921828506),(58,36574249190841887035416598),(59,16711630971),(60,15503581299),(61,1058472917166080071),(62,83567246057496),(63,4095614081360493535257),(64,9150639005139001606187),(65,11677851678),(66,106115355607193),(67,1058472918307094642),(68,8670987630975894544551),(69,12282372246),(70,9298276035065321767026),(71,9866182799),(72,12470512452569527910470),(73,1116998272918429726),(74,819734300642762767),(77,950343094393421938),(78,33551270559020859578048543),(79,136354877866095),(80,124258908258418),(81,15436038240),(82,9150643509288452178040),(83,134155586912370),(84,837769594504372278),(86,1139547061005811827),(88,69820004526785198222139414),(90,129208120270962),(91,138554169581664),(92,138550948356211),(95,36875816562961089808293910),(99,1824012830304206920),(100,15503851713),(101,869297544232149145),(102,128655343706145),(103,6899906522572792053874),(104,1058472918575865970),(105,139100771729565),(106,7158178972145177116786),(107,1747451636638908488),(108,134705409581170),(111,544983388365709337),(112,124808731189362),(113,139104933027954),(114,14942425704640249831496),(115,15053106169082507100192),(116,58639802126322833762140283),(117,53332219731985),(118,8633923006042635354226),(122,1139547609419432119),(123,1139539913509134511),(124,842273745967923261),(126,1116992773347090489),(127,1139539904851279904),(129,1116998272919207993),(130,139104664330354),(131,14161174642),(132,102816619585650),(133,6493798902832893984800),(135,1117021357898145879),(136,4464575989931483521055),(138,9298212935736029659259),(139,136905641074802),(140,15704383584),(141,1139547610090717298),(142,10201727009),(143,842273747042017394),(145,102816350888050),(148,69819930708281506969083926),(150,15503646784),(151,69821959890664761049079840),(152,102812659482688),(153,136904970133618),(154,15436898419),(155,16711688344),(156,1017928977057505394),(158,106115422724241),(159,436896997979709465),(161,138554170097787),(162,139104060350578),(163,4538417004474047815702),(164,1139547610426065079),(165,9150233632238431633438),(166,1062966073312542865),(169,9335110968169905864818),(170,495421800352890911),(175,136901748514951),(176,16711999671),(177,68311208710241123220471862),(178,42041622587351361385476402934351921166),(182,1135009372893462582),(187,842274297670410354),(188,842274297670066290),(190,9298275991627162722397),(191,127558852821201),(193,12215058455),(194,6863013050369298194547),(196,138555109695602),(197,1098993770350174322),(200,1139539913509134475),(201,1139547610493157490),(205,121510599082160),(206,126454038577241),(207,16711876761),(208,100617059246103),(209,4464503909245218185241),(211,138546786869273),(212,9335174027360043810930),(213,1139547609419415666),(214,107214867447922),(215,7651319838),(216,1099007517198532722),(217,102262836715616),(221,102816619348082),(222,16712024187),(230,124257096065138),(231,1121525514328563887),(232,1053909936528351254),(235,8633630217082751082527),(236,1135043461243691128),(240,16376160370),(241,1121480427506090073),(242,846779546565034098),(243,129206375022737),(244,136902889455769),(245,6899902032168378056819),(248,1135009370880303128),(249,1134990677236408344),(250,127008760193063),(251,12953321625),(252,1134990677303369817),(253,138551552852091),(255,8486367065100608340015),(257,15772475545),(259,1058448728581857422),(260,1121525515335434354),(261,1135035761172635702),(262,7674390518051203448857),(264,139101174235293),(265,581890458266250536891381235826),(267,1058448729051324530),(268,106115221397649),(272,1000285777286411089550051131417),(273,463919145969508377),(275,6715263414508838109215),(276,16711630958),(277,869297544634531894),(278,69519949679581004057272345),(284,106114617384993),(287,129205167054990),(288,1139539913844736114),(289,9150638969949931634744),(290,1117021362931589240),(291,941305654273114137),(292,9297861653862831292448),(293,128655343706142),(294,1053968769125146726),(295,13087801377),(297,1135033562418298934),(298,1121523313359126711),(299,13087473815),(301,864771402066083873),(303,9335110913734281191456),(305,106115422724249),(306,824242854582894678),(309,128655343599712),(310,33551270559020859577851926),(311,1053944579600900150),(312,129205704024239),(313,1425530),(314,8670811983985437507616),(317,837753100084658209),(318,463924093771833361),(320,136904902066286),(323,139103993036976),(325,71031845229238989714702470),(326,138554170466480),(331,8389550127),(340,15571148995),(345,896269657999597593),(346,1058452027854938254),(347,806210857444040729),(356,544983389170819097),(363,138546720432214),(367,37178933583177474428526617),(368,116562259886225),(372,1135033562417815654),(377,128653061865561),(389,292764765259030545),(392,468430991934283823),(393,12886081569),(398,1058470170803527855),(415,106115422896285),(417,126449676247070),(418,9298194943326745714759),(427,837753101829955608),(434,1053944577587634200),(455,139100704678063),(480,102262702284858),(482,139104596238397),(486,15435948128),(492,15705358563),(543,128655343706208),(570,37783470198896840988360736),(580,33551270559020858906771487),(581,102816284008587),(587,129207784300683),(613,1035933474257379361),(615,6789108968389319221393),(630,12282355851),(632,121502545149984),(634,1842027226665943074),(636,126456320352314),(644,15705358447),(647,124804368777350),(650,101716570980494),(655,3187027),(657,56630755123222),(661,128655746220065),(668,128655746261056),(669,126456723005504),(670,80273610948638),(674,1035908187906162790),(678,1053922586415644778),(683,139103993143472),(714,71031550081329405268262944),(717,806192165813674015),(718,53332488216593),(744,136355146301551),(746,824254950485975175),(761,8486367013419199496217),(763,139104865837273),(835,1035927976698904626),(847,12282380438),(851,1058448728514674830),(857,544999333096513592),(860,10201784459),(862,15503851569),(868,139103993348298),(871,80273610948694),(877,80273610948704),(879,1425519),(881,76472675203001115532853273),(882,819735405792378934),(885,139103053611202),(886,136351656386614),(887,1116998272918749241),(888,1040455771018903687),(896,1058448728581857446),(909,15435948062),(910,15704383518),(911,1044926379458224199),(913,8389550190),(914,8486367018367001821209),(915,896264710197075993),(918,436896997308817433),(921,15435948118),(922,127008761045158),(923,842269899086766219),(926,15839289450),(928,14564270256),(931,4612231017210057261081),(932,544983387358937113),(933,9335110943972998709280),(934,544999332425170969),(943,292764215570325529),(946,97311141625888),(951,1062963865631260704),(957,544971292731113504),(958,139103993348266),(960,129208119943343),(961,139104597401820),(963,1116999922856960055),(967,517946396499173398),(971,129757875871889),(975,134698295296056),(985,136903694680169),(988,684627416971264024),(992,1139539912905294018),(995,9150404794861318774800),(997,999531),(1010,7674390518600959262745),(1014,139103993348301),(1021,396364600662482975),(1024,15503999159),(1029,999527),(1033,128108608635078),(1035,12282175623),(1038,8389509179),(1041,436884902009831449),(1042,106115557187614),(1051,396364600662286361),(1052,9298280537013198717104),(1053,76472675203001665288863776),(1056,12953264273),(1071,391843957598208031),(1073,1058466872805515403),(1075,463919145969704991),(1079,851278747542053002),(1081,544971293066526745),(1090,8389509227),(1107,7718420539),(1112,76171476923422911161360416),(1126,60479381282886),(1127,16980467920),(1131,15772434637),(1132,16980467793),(1133,136904701575321),(1135,1040455772226904199),(1139,4538426026516776935446),(1141,1121515617918664857),(1145,139104932946136),(1147,15570698321),(1164,128655075172406),(1165,851246854389030944),(1167,436896997979717657),(1169,1058448728716075162),(1175,292766414929133593),(1180,126456051916854),(1194,8523413684425008275478),(1195,114912589840528),(1196,873796744135131270),(1199,1040432681274695830),(1200,6567734513308464062525),(1208,138550948356126),(1227,824256600088977543),(1229,7158178970498392998043),(1235,126456722677824),(1237,12416573610),(1239,544988887064510481),(1242,139103993397424),(1247,129205167136943),(1257,1053969318881394863),(1266,563003285641371677),(1267,16644243545),(1268,544988885588344857),(1277,129208119345182),(1278,15637799054),(1290,1053944579198673062),(1297,129758144053387),(1313,12282355882),(1316,8670843516337842946223),(1330,842274297670353043),(1331,1040432681274720431),(1332,127005942538390),(1335,544992186270933014),(1341,100617059246230),(1347,463924093771833369),(1351,102264782405655),(1366,6442901527),(1370,56630687957006),(1371,106114617417881),(1377,1139539910891790493),(1379,837770698042949747),(1393,15570960559),(1401,139103993389232),(1402,15704383574),(1405,139103993077865),(1420,55012581810496695578968118),(1431,4612231007314452414493),(1446,76170997470230226033410202),(1449,11745239175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x71c38d80330e39 0x4840628027023a 0x16d2041c1210106 0x2072059c617024e) (w 0x204c15440c588a2 0x49e007850f0556 0x43dc8a870d9d 0x49c2a2853d0db6)) (q (w 0x49c40585448283 0x12043c386b2824f 0x143c3648196829f 0x49c0fd800f055a) (w 0xbc0a74157801e 0x195c36d80a70d9e 0x454067811b0dca 0x9c42a68127097a))) (q (q (w 0x3c157850f02ae 0x63c51140a78282 0x46e19787e4822b 0x49e0a4823104a9) (w 0x3d20a0c1cb0add 0x4f44b840f580de 0x53e28484ea8293 0x187a0abc4cb0cd9)) (q (w 0xa5c01a40b38166 0x15ac420858682d7 0x14ac2e281250242 0x6540e080ca824b) (w 0x3bc12e810d007a 0x1b7a01ec13b04f2 0xf40a184eb156e 0xeb426283b70b4e)))) (q (q (q (w 0x32e09d81f6807b 0xf4345802f010a 0x15c2ce856a807b 0x198c1be86890002) (w 0x4941e7803d0b8a 0xc9441b403d807a 0x23cc0164085923e 0x6f2086c9e706ea)) (q (w 0xdd44f384eb11e6 0x4362c181f9021a 0x13aa092c04d0081 0x434262813b83e6) (w 0xd403c819c821b 0x160a0a1c45508a2 0x50c0864125824a 0x50e11489e6821b))) (q (q (w 0x153c0c3c32f0075 0x15d42c1859d07a2 0x672092c9e7024a 0x4941e58ab50412) (w 0xa40e7803500ca 0x16041ba814309d6 0x4344f385750b06 0x67409982f2824b)) (q (w 0x4340928451089a 0x1bc02c410d93ce 0x279c086837f0022 0x1c8c015410d86ea) (w 0x12dc4798674824b 0xdd408684eb037a 0x8dc3d9418f93ce 0x8240ce81ff0622))))) (q (q (q (q (w 0x13ac01481cf006a 0xdd40a1806f0c12 0x43432e818f13ce 0x67401b82f2821b) (w 0x1154228844d006a 0x13c441d410d821a 0x63e3348143844a 0x63a0cac86f0d3d)) (q (w 0x199c32e86310e46 0x236448f418f808a 0xac3398017032f 0x239c3a64199896e) (w 0x6640dfc225033b 0x1a0a0ccc10d025a 0x4340df81db8a46 0x6fc3928632837f))) (q (q (w 0x2bca0ccc0450332 0x654056408b8116 0x11040c880f70efa 0x2ac547808b026a) (w 0x12dc25f802b0332 0x4340c784eb002e 0x2b60a382008117 0x18a4309802f0206)) (q (w 0x51e25f81830022 0x2a402f82df0345 0xbc081819c80bf 0x12dc015814700be) (w 0x22c008818309d6 0x9ec0d9405f821a 0x12dc25f81a7005e 0x17e02f802709d6)))) (q (q (q (w 0x115401a818d1485 0x1dba045c05915ea 0x2a648f8441065e 0x51e31e807f0b91) (w 0x1140a382470419 0x14ea0a3c05f0116 0x1c7a0c7c045025a 0x59c1b884a70816)) (q (w 0x2bc1128455006a 0x51c2df8673079a 0x17c086808b031e 0x51e04285c88117) (w 0x51c10f80850b65 0x43402f808b0022 0x22c0428010828f 0x29220c8c10d00be))) (q (q (w 0x16542db88250392 0x115401a878f0b6a 0x6442d985bb0e3a 0x22c0c1805f028e) (w 0x1d1c13a8130828f 0x115401a878f0c3e 0x19cc3048119043e 0x22c0088183028e)) (q (w 0x71c019408b80be 0x115408c83cd006a 0x22c0418027023a 0xc043405f80be) (w 0x12041a0818a8007 0x21e11282c90e9a 0x1a0a045c6570481 0x17240458147950e)))))) (q (q (q (q (q (w 0xce40a041918cce 0x1a0c0b3891f142a 0x50633382451016 0x4fc0d2832f0d79) (w 0x50401a808100ca 0x644122880b0d06 0x20602f86670b92 0x39a0cac0b51001)) (q (w 0xa4c0dc892f09ea 0x2d439a40e784d2 0xd40a0819982ce 0x12ec405868301ce) (w 0x43431480810056 0x18f42f0867b00be 0x14545334081808a 0x39e084800502ce))) (q (q (w 0x50614982211045 0x31c0a0826101d9 0xcc419a83cf0762 0x1a0c0738035027e) (w 0x34c00985ab1016 0x18f42f0867b0322 0x42433385c9008a 0xd41308140818f)) (q (w 0x47c077818d03ca 0xf3c19a817d01ca 0x18f42f0867b123e 0x34e0158667008a) (w 0x39407780f90281 0x4fc19a83cf02fa 0x202c34180e7006a 0x31c01580d303b2)))) (q (q (q (w 0x178431e85c90102 0x17c08686670cf6 0x1bc40384081808a 0x85c08481fd016a) (w 0x2584439407180b2 0xac4f2859f01de 0x164084810d0286 0x204022863100be)) (q (w 0xd043cf81b0818f 0x4b44fd82250592 0xf0c3c140d3821a 0xb84251801b0902) (w 0x110439e81450ede 0x2040868225084a 0x11408685f300be 0x17c04080c701a6))) (q (q (w 0x27a426486b281cb 0x18da073c4eb044a 0xac0738617018a 0x11402f80d301ca) (w 0xaa069c0c70102 0x2a611280e70152 0xe4036823f0069 0x11402f80d30152)) (q (w 0x4fa01cc0c70102 0x92c08680a98236 0x34e27580130212 0xe4069812d0be5) (w 0x17c0868081018e 0x1c43994039808a 0x63c0d7807f15ea 0xb0201cc05f0072))))) (q (q (q (q (w 0x1fb408286db11be 0x2d400181b1039a 0xdc432e40038c8e 0xb1c001866c80e3) (w 0xb241a08071087e 0x2bc04384eb0032 0x197402f810d0b7e 0x11401c86330ce6)) (q (w 0x4640ca83cc8007 0x9c02f80390006 0x2d44aa4003808a 0x1c611586008073) (w 0x902040c2b30071 0x17c543860d035a 0xc008816d0b66 0x21c13784ea810f))) (q (q (w 0x233c01540878006 0x13ac48f84bb065e 0x97c01540c78c52 0x4406380d381ce) (w 0xaa063c0870006 0x51c27584bb0482 0x202072c6290b92 0x269c3964081843e)) (q (w 0x3b457d84a681db 0x2c207cc21f0102 0xd143964105843e 0x39427580f9020a) (w 0x60c008810d018e 0x21c001805f035a 0x39612284ea818f 0x87c27581d70495)))) (q (q (q (w 0x4404380c701ca 0x1b8c01540878006 0x4408684f101ce 0x5fc06440c78c26) (w 0x180411680b5082a 0x442d9805f018e 0x2a400840c78006 0x3a2038c4c500e2)) (q (w 0x1c410540a98386 0x184c2d984eb018e 0x1c60438003021a 0x232040c0810115) (w 0x76a045c0810b36 0x43407e808b01a6 0xc0c1801100be 0x17c040408b80e2))) (q (q (w 0x1c400181830022 0x1cb40a8807a8103 0x20404681d5040a 0xc0c1801100be) (w 0xbc076407b80e2 0x23611186368103 0x75419f8b2f0b49 0x2340088a870d0e)) (q (w 0x44040802b043e 0x434045807b03b6 0x21c00181830022 0xd0c396407b80e2) (w 0x4402f807b13f6 0x217a03dc0710006 0xbc0ea80818206 0x4427581d90026))))))) (q (q (q (q (q (q (w 0x13ac15b80128117 0x1c404380030116 0x744275408780f6 0x1ec04385c9043e) (w 0x1c6001818300e2 0x440388085035d 0x1c6086805f0006 0x1d2406f83f10cd9)) (q (w 0x13ac10f80b1094e 0x1c9c01c407b8ce6 0x87c03d8119079a 0x1c433986090b7e) (w 0x4402f810d0306 0x8440a440038006 0x163c013811d09d6 0x4ac09080830226))) (q (q (w 0xdc01a40398006 0x642758455079a 0x12408e8211027a 0xc01c8113004e) (w 0x2dc0178026806f 0xdc08c84eb019a 0x9ca001c0030072 0x43405f403792be)) (q (w 0xe600185830b02 0x8e533802312b1 0x4bc22081b702c9 0x1ae4011803500ca) (w 0x1f42ba857f14d2 0x1612011c35709d2 0x1604086805f8a46 0x1e5c37540658006)))) (q (q (q (w 0xc2c41d854f0882 0x8c10a89bf006a 0x43401c835700ca 0x1f42ba858b0afe) (w 0x1d41b740238006 0xe401181f280cb 0x160408680650af2 0x8e00185750b16)) (q (w 0x15fc53782410b09 0xc2c1858b0b02 0x2994219807280cb 0x1ee409c818b012e) (w 0x5e402d820f0136 0x16e10b81090006 0x7c402d821508e9 0x43401c80650056))) (q (q (w 0xc03e85830aea 0x2c42c240398046 0x40c13684eb14de 0x43401180390af2) (w 0x160c2ba85810b16 0x3fa011c0030afa 0xc2c1807d021a 0xda01cc0030afa)) (q (w 0x120c251805d042a 0xc2c5810d03e6 0x1740cc8272806f 0x16c0dd81f080b7) (w 0x60c01c802b006e 0x15f42ba80230156 0x10c2c240238006 0x16042c5818314de))))) (q (q (q (q (w 0xc0118583008a 0xe624484ea806f 0x10e2ba80450af2 0x16140e9803302d5) (w 0x7cc021811d1016 0x160401b858d0b06 0xce011810d0006 0x15cc19c813d0a9d)) (q (w 0x10c0f88b2f07a6 0x862021c58d0b16 0x2d4024811d009e 0x4f40f8880b0b0a) (w 0xcc0218049023a 0x8c2c0810d0b06 0x161a011c003006e 0x8c00b80338f96))) (q (q (w 0x8c01940378006 0x2042bc40338006 0xd9400981d50212 0x8c2c085750066) (w 0xd92019c003006e 0xcc2758015005e 0x161c22680030046 0x42001c0030046)) (q (w 0x1ba00ac00302c2 0xc02a87ed0f82 0x4d432180590022 0xb5c2754015802a) (w 0x8a40014015802a 0x1fb43e080f48047 0xce0018127026a 0x3415680a70515)))) (q (q (q (w 0x6f40af80330016 0x494011800309d6 0xc0cb81bc8067 0x182410d80ac806f) (w 0x131427580370262 0x5405780330046 0xd200ac125021a 0x29940c0805102aa)) (q (w 0x9410781510182 0x424001823102be 0x8e00a801100b2 0x5cc12b81931071) (w 0x1dc01281bb02ee 0x54001823109d6 0xb1c099860c804b 0x2bc001810d06e2))) (q (q (w 0x1d040db875e8067 0x12c425a81170732 0x4fa01ac003083e 0xd40ba817b11ee) (w 0xa4099808d0066 0x8c001802509d6 0x19b2019c10d002a 0x4cc019860910ce)) (q (w 0x9400a84eb0052 0x5608680030046 0x8e00a80790dbd 0x1ccc1e6807f0a75) (w 0x8e00a8023004b 0xc016c1330059 0x540128023002a 0xf4c0c38552802b)))))) (q (q (q (q (q (w 0x16fc001810d01d6 0x147c06b4015802a 0x23341d783350122 0x52011c3cf07a6) (w 0xbc1144015804e 0x4cc01440258006 0xc09b8014804f 0x9e0138002802b)) (q (w 0xcbc19c803b0a9d 0x54001810d07a6 0xce00a85830082 0x5401980250275) (w 0x1142c085790912 0xcc2ba8003009a 0x9600a810d0b06 0x15e408680270071))) (q (q (w 0x13402285750b02 0x160c01280330006 0x1140c1805f002a 0x542c0810d0066) (w 0x3cc0b4800e8007 0x1405286a701e2 0x56087837d04e2 0x9600180790001)) (q (w 0xa013c09d0021 0x29ea019c37511b6 0x2b1a01ac00304ca 0xa01bc003045e) (w 0xd400840398406 0xde0ac8036806b 0x29ec2ea806b0d4d 0xc01b818d0112)))) (q (q (q (w 0x9f42ad4037892e 0x23c0f5403b8c46 0x63418e83a9047e 0xdc09a803b0083) (w 0xee09a8497006a 0xc00780bd14f5 0xab4053843a801f 0x614007800d801a)) (q (w 0x24e2007c4970006 0x14ec04f837d004e 0x12fc00784eb004f 0x125c01a803b047a) (w 0xc0008025026a 0xde01b80408077 0x229c00180010c3e 0x9401d83cd026a))) (q (q (w 0x202c3a580b88077 0x10e31186290782 0x11c04c816f099d 0x1a40448923169a) (w 0x3dc10387011336 0x125c001818d04e2 0x10c30f40478396 0x9401388a68087)) (q (w 0x3c0218497006a 0x4d401d81cb008e 0x28c0018001004a 0x72c0238043097e) (w 0xc0008025026a 0x9c40f440278076 0xd609a88d70006 0xc62ac80950061))))) (q (q (q (q (w 0x13ac228864b03d1 0xa01dc0770006 0x1c006404383d2 0x235c01a803a800f) (w 0x4d40018001004e 0x3c000400d804a 0x3e01281350006 0xdf43bd81b70215)) (q (w 0x16dc2df85c90126 0x164006800f0b66 0x235c2dd8042801f 0x9409a800d001e) (w 0x340238036801b 0x9409a80030002 0x5c012814e801b 0x2b0c025400d801a))) (q (q (w 0x12dc25f802b0166 0x340018001002e 0x1144265400f89d6 0x360068025001e) (w 0x9400683cd001d 0x3e55b8002801b 0x6c00bc8410005 0x40068ab7004f)) (q (w 0x8e400040358006 0x1040a740378006 0x409a8045002e 0xbc01584b70006) (w 0x360068025006a 0x13b452180bd014d 0x960018a7b102e 0x53201ac1c513a5)))) (q (q (q (w 0xd201dc1450396 0xd600180010072 0x2020c27d0add 0x13aa012c003004a) (w 0x640514047835e 0x3ec08080da8033 0x54c03583ab003a 0xa1c08a895713fa)) (q (w 0x11044678557136a 0x42fb81c5071e 0x3400d83c30006 0x12605d8062803b) (w 0x400684410075 0x940d6801d0006 0x27c40e401d801a 0x29bc174403b8c52))) (q (q (w 0xec1be826d09d6 0x1fea01dc02b00b2 0xec4d3863d06fa 0x164006804904a6) (w 0x9600e8025006a 0x17241a1837d0045 0x3401281af0b82 0x74015803500b2)) (q (w 0x2cc0628156804b 0x740158035004a 0x6601a801d0032 0xe5447584450351) (w 0xc07181ab03c2 0x2c003401d801a 0x8ec00e40078562 0x1d9422f400b8006)))))))) (q (q (q (q (q (q (w 0x110c1e98269065e 0x23ac275853b09f2 0x1c03b800306ea 0xd400c800b0056) (w 0x2c0cf80028017 0x79c021400b8032 0x1c00180010396 0x2c4058156800f)) (q (w 0x28c00c8077006a 0x2e01a801900ee 0x93200cc035029e 0x164275824514de) (w 0xc00081a10a12 0x142413580350016 0x9ba00ec0350016 0x64122824d0222))) (q (q (w 0x7401a800b00b2 0x6412584ea8033 0x9ac01a800b0a12 0x6601a800b0a12) (w 0xd40058077029d 0x34067400b8032 0x6405e81ba8033 0x34084848b132e)) (q (w 0x14e200cc0030002 0xcbc571401d8072 0x87412183d30816 0x5400e89190ba2) (w 0x44001800109d6 0x5600580390032 0x54427282510369 0x7542ce8205075a)))) (q (q (q (w 0x54406c8734803b 0x2a42b78205003a 0xdf432b800503b2 0xc000800d0dda) (w 0x4c0ea80190022 0x26bc2ac40258072 0x7d41b840358c26 0x15bc00e820501b2)) (q (w 0x754006800503b2 0xf141e7401d8026 0x3642ae87c70522 0x255201dc00d0026) (w 0xac01d83710586 0x15ac2ae87c70972 0x401a801d135e 0xe400c80110006))) (q (q (w 0x760058015004a 0x181405480691631 0x195c00280a8804b 0x1a403380d4800b) (w 0x255201ac00d0152 0xd415882ab0f0e 0xc000801d004a 0x5400981230032)) (q (w 0x76005800d0072 0x2ec3768025044d 0x540098123003a 0x440018001001a) (w 0x5600580390032 0x52a00ec00d008d 0x7401dc013006a 0xc00080150b76))))) (q (q (q (q (w 0x2c01c80190022 0x1bbc5568128802b 0x5433981190c12 0x2c00c800d0072) (w 0xc3c08000802b 0x13ac006802c8087 0x3400a80430052 0x29bc00840158016)) (q (w 0x3c400440298032 0x340c684eb004a 0xc422880030002 0x2600c80110c1a) (w 0x70c5a9873702c5 0x1834018800907b2 0x440018001001a 0x2600a800b0032))) (q (q (w 0x1a0a00fc01f0a75 0xa42b440258082 0x640088025135e 0x96448d806c8053) (w 0xa401a80a9000a 0x9c40c6801f09d6 0x540018001001a 0x6400880090176)) (q (w 0x29bc2b440298016 0x4405d8025135e 0xd4537864a804b 0x13ac0098025000a) (w 0x2405d80290a12 0x5400880030002 0x2002c00b0032 0x7401d800304ea)))) (q (q (q (w 0x142dd85b70126 0x6400880030002 0x9d40e840058016 0x1bbc1e68aad09d6) (w 0x400286330c12 0x2c00c80150006 0xce40038568800b 0x78c1b883d3058e)) (q (w 0x54001800d003e 0x4400480bb000a 0xa02003c00b0032 0x3400380098a12) (w 0x14a003c005002a 0x17041a181e30046 0x340018007035e 0x2c00c80150022))) (q (q (w 0xdd40e74007800a 0xb1c27587fb037a 0x16fc3368609079a 0x400a8005000e) (w 0x2c00c80110006 0x1c04030828c800b 0xc4c0ae81c316a6 0x34002804b049e)) (q (w 0x1e00180010016 0x84c08383d90141 0x2d4c39b825b01aa 0x93c07780070386) (w 0x2c002804b0626 0x160018001001a 0x5c0024007804e 0x1c01788b10017)))))) (q (q (q (w 0x440018001001e 0x82008c005008a 0xc00080110072 0xcc1244011800a) (w 0x6c01780d10042 0x34007801100ae 0x3e00280030002 0x1c00280cb0005)) (q (w 0xfc0cd80dc800f 0x30c24b80e110c6 0x56c0b8892300d6 0x70404787011336) (w 0x63415a89ab04c6 0x40028045001a 0x2e003800b0006 0x8401e85091109))) (q (q (w 0x3c00681890016 0xbc01580030002 0x2a008c005000e 0x1c001800104e2) (w 0x3400780110012 0x5006e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2641 u119 119) u123 123),Z4035⟩,⟨Z394,(R (R Z1547 u86 86) u90 90),Z2965,Z4155⟩,⟨Z703,(R Z1901 u103 103),Z3496,Z703⟩,⟨Z1023,Z2231,(R Z3929 u107 107),Z1023⟩⟩,⟨⟨(R u65 Z127 65),Z1406,(R u120 (R u84 Z2692 84) 120),Z4057⟩,⟨(R u65 Z452 65),Z1659,(R (R (R Z3093 u59 59) u64 64) u188 188),(R u65 Z452 65)⟩,⟨Z784,Z1955,Z3703,Z784⟩,⟨Z1129,(R u109 Z2307 109),(R Z3952 u112 112),Z1129⟩⟩,⟨⟨(R u65 Z231 65),Z1456,(R u120 Z2781 120),(R Z4081 u107 107)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3139 63),(R (R Z560 u79 79) u107 107)⟩,⟨(R (R Z825 u79 79) u112 112),Z2064,Z3848,(R (R Z825 u79 79) u112 112)⟩,⟨(R u84 Z1213 84),(R u109 Z2364 109),(R Z3973 u79 79),(R u84 Z1213 84)⟩⟩,⟨⟨Z314,Z1500,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z4118 u107 107)⟩,⟨Z617,(R u98 Z1828 98),(R (R Z3224 u125 125) u128 128),Z617⟩,⟨(R u84 Z952 84),(R u98 Z2154 98),Z3905,(R u84 Z952 84)⟩,⟨Z1274,(R (R Z2538 u81 81) u114 114),Z4013,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1375,(R (R Z2646 u119 119) u123 123),(R Z4041 u112 112)⟩,⟨Z404,Z1606,Z2989,Z4160⟩,⟨Z719,(R u34 Z1917 34),Z3582,Z719⟩,⟨Z1039,Z2240,Z3937,Z1039⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u84 Z1425 84),(R Z2722 u181 181),Z4063⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R u1 Z1669 1) 34),Z3111,(R (R Z510 u66 66) u90 90)⟩,⟨Z789,(R (R (R u39 Z1982 39) u47 47) u167 167),Z3747,Z789⟩,⟨(R (R Z1155 u31 31) u151 151),(R u111 (R u109 Z2317 109) 111),Z3958,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1468 u31 31) u157 157),(R (R Z2804 u86 86) u114 114),Z4089⟩,⟨Z595,(R u39 Z1765 39),Z3184,Z595⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z2096 109),Z3868,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u120 Z1217 120),(R Z2381 u112 112),(R Z3979 u79 79),(R u120 Z1217 120)⟩⟩,⟨⟨Z332,Z1504,Z2919,(R Z4123 u107 107)⟩,⟨(R u109 Z651 109),(R u98 Z1838 98),(R u63 Z3238 63),(R u109 Z651 109)⟩,⟨Z962,(R u98 Z2161 98),Z3912,Z962⟩,⟨(R (R Z1283 u81 81) u90 90),(R u34 (R u18 Z2560 18) 34),Z4019,(R (R Z1283 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1392 u95 95) u123 123),(R u120 Z2678 120),Z4047⟩,⟨(R u1 Z421 1),(R (R (R Z1629 u31 31) u64 64) u160 160),Z2997,Z4167⟩,⟨Z723,(R u98 Z1937 98),Z3632,Z723⟩,⟨Z1069,Z2249,Z3941,Z1069⟩⟩,⟨⟨Z194,(R u84 Z1429 84),Z2736,(R Z4068 u107 107)⟩,⟨Z522,(R u98 (R u65 Z1695 65) 98),(R (R Z3119 u123 123) u128 128),Z522⟩,⟨Z793,(R u39 Z2013 39),Z3774,Z793⟩,⟨(R (R Z1179 u95 95) u119 119),Z2342,(R Z3963 u79 79),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z288,Z1478,(R u63 (R u39 Z2823 39) 63),Z4097⟩,⟨Z604,(R u34 Z1800 34),(R (R Z3199 u64 64) u190 190),Z604⟩,⟨Z917,(R u34 Z2119 34),Z3896,Z917⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3985,(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨Z369,Z1514,Z2946,(R Z4138 u112 112)⟩,⟨(R u109 Z663 109),Z1852,Z3324,(R u109 Z663 109)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3917,(R u84 (R u82 Z999 82) 84)⟩,⟨(R u18 Z1293 18),Z2604,(R Z4025 u112 112),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1398,(R u84 Z2682 84),Z4051⟩,⟨(R u65 Z446 65),(R (R Z1654 u95 95) u128 128),(R (R Z3017 u90 90) u114 114),(R u65 Z446 65)⟩,⟨Z780,(R u98 Z1944 98),Z3639,Z780⟩,⟨(R u18 Z1087 18),(R (R Z2271 u107 107) u112 112),Z3946,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1439,(R (R Z2750 u119 119) u125 125),Z4074⟩,⟨Z530,(R u98 Z1732 98),(R u63 Z3126 63),Z530⟩,⟨Z814,(R u39 Z2020 39),Z3816,Z814⟩,⟨Z1184,(R Z2354 u45 45),(R Z3967 u79 79),Z1184⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1495 u95 95) u125 125),(R u120 Z2898 120),Z4101⟩,⟨Z613,(R u34 Z1813 34),Z3220,Z613⟩,⟨(R u84 Z948 84),(R u34 Z2135 34),Z3901,(R u84 Z948 84)⟩,⟨Z1247,Z2512,(R Z3999 u112 112),Z1247⟩⟩,⟨⟨Z380,Z1529,(R (R Z2959 u123 123) u125 125),Z4147⟩,⟨(R Z692 u142 142),(R u109 Z1886 109),Z3488,(R Z692 u142 142)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2226,Z3923,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u18 Z1305 18),(R (R Z2620 u59 59) u179 179),Z4031,(R u18 Z1305 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2642 u119 119) u123 123),Z4036⟩,⟨Z400,(R (R Z1548 u86 86) u90 90),Z2966,Z4156⟩,⟨Z713,Z1905,Z3500,Z713⟩,⟨Z1025,Z2233,(R Z3931 u112 112),Z1025⟩⟩,⟨⟨(R u65 Z128 65),Z1407,(R u84 Z2693 84),Z4059⟩,⟨Z472,(R u34 (R u1 Z1663 1) 34),(R (R (R Z3094 u59 59) u64 64) u188 188),Z472⟩,⟨Z785,(R u39 Z1959 39),Z3706,Z785⟩,⟨(R (R Z1151 u31 31) u151 151),(R u109 Z2309 109),Z3953,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z232 65),Z1457,(R u120 Z2782 120),(R Z4082 u107 107)⟩,⟨(R (R Z564 u79 79) u107 107),Z1746,(R Z3149 u45 45),(R (R Z564 u79 79) u107 107)⟩,⟨(R (R Z826 u79 79) u112 112),Z2067,Z3849,(R (R Z826 u79 79) u112 112)⟩,⟨(R u84 Z1214 84),(R u109 Z2365 109),(R Z3975 u79 79),(R u84 Z1214 84)⟩⟩,⟨⟨Z317,Z1501,(R (R u120 Z2911 120) u128 128),(R Z4119 u107 107)⟩,⟨Z618,(R u98 Z1829 98),(R (R Z3225 u125 125) u128 128),Z618⟩,⟨(R u84 Z953 84),(R u98 Z2157 98),(R Z3907 u107 107),(R u84 Z953 84)⟩,⟨Z1277,(R (R Z2539 u81 81) u114 114),Z4015,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1381,Z2647,Z4042⟩,⟨Z405,Z1617,Z2990,Z4161⟩,⟨Z720,(R u34 Z1922 34),Z3585,Z720⟩,⟨Z1063,Z2241,Z3938,Z1063⟩⟩,⟨⟨Z172,Z1426,(R Z2723 u181 181),Z4064⟩,⟨Z512,(R u98 (R u65 Z1689 65) 98),Z3112,Z512⟩,⟨Z790,(R (R (R u39 Z1983 39) u47 47) u167 167),Z3756,Z790⟩,⟨Z1167,(R (R u109 Z2327 109) u125 125),Z3959,Z1167⟩⟩,⟨⟨Z244,(R (R Z1469 u31 31) u157 157),(R u63 Z2817 63),Z4092⟩,⟨Z596,Z1782,Z3187,Z596⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2109 109),Z3870,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u120 Z1218 120),Z2446,(R Z3980 u79 79),(R u120 Z1218 120)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1510,Z2922,(R Z4133 u112 112)⟩,⟨Z652,(R u98 Z1839 98),(R (R (R u63 (R (R (R Z3247 u31 31) u47 47) u59 59) 63) u64 64) u191 191),Z652⟩,⟨Z963,(R u98 Z2163 98),Z3913,Z963⟩,⟨(R (R Z1285 u81 81) u90 90),(R u34 (R u18 Z2561 18) 34),Z4020,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1393 u95 95) u123 123),(R u120 Z2679 120),Z4048⟩,⟨(R u1 Z426 1),(R (R (R Z1630 u31 31) u64 64) u160 160),Z3003,(R u1 Z426 1)⟩,⟨Z777,(R u98 Z1938 98),Z3633,Z777⟩,⟨(R (R Z1070 u81 81) u86 86),Z2265,Z3943,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z199 1),Z1430,Z2745,(R Z4070 u112 112)⟩,⟨Z524,(R u34 (R Z1729 u2 2) 34),(R (R Z3120 u123 123) u128 128),Z524⟩,⟨Z795,(R u39 Z2015 39),Z3794,Z795⟩,⟨(R (R Z1180 u95 95) u119 119),Z2343,(R Z3964 u79 79),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1479,(R u63 Z2824 63),Z4098⟩,⟨Z606,(R u34 Z1801 34),(R (R Z3200 u64 64) u190 190),Z606⟩,⟨Z935,(R u34 Z2122 34),(R Z3897 u79 79),Z935⟩,⟨(R u120 Z1228 120),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3987,(R u120 Z1228 120)⟩⟩,⟨⟨(R Z375 u136 136),Z1515,Z2947,(R Z4139 u112 112)⟩,⟨(R u109 Z664 109),(R u39 Z1855 39),Z3327,(R u109 Z664 109)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3918,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u18 Z1297 18),(R (R Z2615 u59 59) u179 179),Z4026,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1400,(R u84 Z2683 84),Z4052⟩,⟨(R u65 Z447 65),(R (R Z1655 u95 95) u128 128),Z3071,(R u65 Z447 65)⟩,⟨Z781,(R u98 Z1948 98),Z3641,Z781⟩,⟨(R u18 Z1088 18),(R u111 (R u109 Z2303 109) 111),Z3947,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u84 Z1440 84),(R (R Z2752 u119 119) u125 125),Z4076⟩,⟨Z531,(R u98 Z1735 98),(R u63 Z3128 63),Z531⟩,⟨Z815,(R u120 Z2053 120),Z3823,Z815⟩,⟨Z1185,(R u109 Z2361 109),(R Z3968 u79 79),Z1185⟩⟩,⟨⟨Z308,(R (R Z1496 u95 95) u125 125),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4102⟩,⟨Z614,(R u34 Z1814 34),Z3221,Z614⟩,⟨(R u84 Z949 84),(R u98 Z2145 98),Z3902,(R u84 Z949 84)⟩,⟨Z1248,Z2513,Z4005,Z1248⟩⟩,⟨⟨Z383,Z1530,(R (R Z2960 u123 123) u125 125),Z4149⟩,⟨Z700,(R u109 Z1887 109),Z3489,Z700⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2228,Z3924,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u18 Z1306 18),Z2623,Z4032,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2643 u119 119),Z4037⟩,⟨Z401,(R (R Z1551 u86 86) u90 90),Z2977,Z4157⟩,⟨Z716,(R u34 Z1910 34),Z3553,Z716⟩,⟨Z1027,Z2235,Z3934,Z1027⟩⟩,⟨⟨(R u65 Z129 65),Z1413,Z2700,Z4060⟩,⟨Z486,(R u34 (R u1 Z1666 1) 34),(R (R Z3095 u59 59) u188 188),Z486⟩,⟨Z786,(R u39 Z1964 39),Z3726,Z786⟩,⟨(R (R Z1153 u31 31) u151 151),(R u111 (R u109 Z2313 109) 111),Z3955,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z233 65),Z1465,Z2787,(R Z4085 u112 112)⟩,⟨Z565,(R u39 Z1751 39),Z3177,Z565⟩,⟨(R (R Z827 u79 79) u112 112),Z2080,Z3854,(R (R Z827 u79 79) u112 112)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2374,(R Z3976 u79 79),(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R u39 Z320 39),Z1502,Z2912,(R Z4121 u107 107)⟩,⟨Z621,(R u98 Z1836 98),(R (R Z3226 u125 125) u128 128),Z621⟩,⟨Z960,(R u98 Z2158 98),(R Z3909 u112 112),Z960⟩,⟨Z1280,(R u34 (R u18 Z2551 18) 34),Z4017,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1389 u95 95) u123 123),(R (R Z2670 u20 20) u56 56),Z4044⟩,⟨Z406,Z1623,Z2992,Z4165⟩,⟨Z721,(R u34 Z1923 34),Z3602,Z721⟩,⟨Z1064,Z2242,Z3939,Z1064⟩⟩,⟨⟨(R u84 Z184 84),Z1427,Z2732,Z4065⟩,⟨Z518,(R u98 (R u65 Z1692 65) 98),Z3113,Z518⟩,⟨Z791,(R (R (R u39 Z1984 39) u47 47) u167 167),Z3765,Z791⟩,⟨(R Z1176 u95 95),Z2329,Z3960,(R Z1176 u95 95)⟩⟩,⟨⟨Z275,(R (R Z1470 u31 31) u157 157),(R u63 (R u39 Z2820 39) 63),Z4093⟩,⟨Z598,(R (R Z1794 u103 103) u107 107),Z3196,Z598⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2114 u107 107),Z3871,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u84 Z1225 84),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3981,(R u84 Z1225 84)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1512,Z2931,(R Z4135 u112 112)⟩,⟨(R u109 Z653 109),(R u98 Z1840 98),Z3317,(R u109 Z653 109)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3915,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2594,Z4021,(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1394,(R u120 (R u84 Z2680 84) 120),Z4049⟩,⟨(R u65 Z440 65),(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R Z3015 u90 90) u114 114),(R u65 Z440 65)⟩,⟨Z778,(R u98 Z1942 98),Z3635,Z778⟩,⟨(R (R Z1072 u81 81) u86 86),Z2269,Z3944,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z207 1),(R u84 Z1437 84),(R (R Z2747 u119 119) u125 125),Z4071⟩,⟨Z525,(R u98 Z1730 98),(R (R Z3122 u123 123) u128 128),Z525⟩,⟨Z796,(R u39 Z2016 39),Z3799,Z796⟩,⟨(R (R Z1181 u95 95) u119 119),Z2344,(R Z3965 u79 79),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1481,(R u63 (R u39 Z2826 39) 63),Z4099⟩,⟨Z610,(R u34 Z1802 34),(R (R Z3201 u64 64) u190 190),Z610⟩,⟨Z936,(R u34 Z2131 34),Z3898,Z936⟩,⟨Z1235,Z2488,Z3990,Z1235⟩⟩,⟨⟨(R Z377 u136 136),Z1516,Z2948,(R Z4140 u112 112)⟩,⟨(R Z665 u79 79),(R u39 Z1868 39),Z3328,(R Z665 u79 79)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2223,(R Z3919 u79 79),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R u18 Z1299 18),(R (R Z2616 u59 59) u179 179),Z4028,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1401,(R u120 Z2690 120),(R Z4054 u107 107)⟩,⟨(R u65 Z449 65),(R (R Z1656 u95 95) u128 128),Z3087,(R u65 Z449 65)⟩,⟨Z782,(R u98 Z1949 98),Z3661,Z782⟩,⟨(R u18 Z1089 18),(R u111 (R u109 Z2304 109) 111),Z3948,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1447,Z2753,Z4077⟩,⟨Z541,(R u98 Z1736 98),(R u63 Z3135 63),Z541⟩,⟨Z817,(R u120 Z2056 120),Z3843,Z817⟩,⟨Z1190,(R u109 Z2362 109),(R (R Z3970 u79 79) u107 107),Z1190⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1497 u95 95) u125 125),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R (R Z4115 u107 107) u112 112)⟩,⟨Z615,(R u98 Z1826 98),Z3222,Z615⟩,⟨(R u84 Z950 84),(R u98 Z2148 98),Z3903,(R u84 Z950 84)⟩,⟨Z1260,Z2525,Z4007,Z1260⟩⟩,⟨⟨Z384,Z1536,(R (R Z2961 u123 123) u125 125),Z4151⟩,⟨Z701,Z1888,Z3493,Z701⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2229,Z3925,(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1341,Z2624,Z4033,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1370,(R (R Z2645 u119 119) u123 123),(R Z4039 u107 107)⟩,⟨Z402,(R (R Z1552 u86 86) u90 90),Z2978,Z4159⟩,⟨Z718,(R u34 Z1916 34),Z3559,Z718⟩,⟨Z1038,Z2236,Z3935,Z1038⟩⟩,⟨⟨(R u65 Z130 65),(R Z1418 u20 20),Z2701,Z4062⟩,⟨Z498,(R u34 (R u1 Z1668 1) 34),(R (R (R Z3096 u59 59) u64 64) u188 188),Z498⟩,⟨Z787,(R (R (R u39 Z1979 39) u47 47) u167 167),Z3745,Z787⟩,⟨(R (R Z1154 u31 31) u151 151),(R u111 (R u109 Z2315 109) 111),Z3956,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z237 65),Z1466,(R u120 Z2793 120),(R Z4086 u112 112)⟩,⟨(R Z588 u140 140),(R u39 Z1763 39),Z3183,(R Z588 u140 140)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2089 u45 45),Z3866,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1216,Z2375,(R Z3978 u79 79),Z1216⟩⟩,⟨⟨Z329,Z1503,Z2918,(R Z4122 u107 107)⟩,⟨Z650,(R u98 Z1837 98),(R (R Z3227 u125 125) u128 128),Z650⟩,⟨Z961,(R u98 Z2160 98),Z3910,Z961⟩,⟨(R (R Z1282 u81 81) u90 90),(R u34 (R u18 Z2557 18) 34),Z4018,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1390 u95 95) u123 123),(R (R Z2673 u20 20) u56 56),Z4045⟩,⟨(R u1 Z420 1),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2994,Z4166⟩,⟨Z722,(R u98 Z1932 98),Z3613,Z722⟩,⟨Z1065,Z2247,(R Z3940 u79 79),Z1065⟩⟩,⟨⟨(R Z189 u66 66),(R u84 Z1428 84),Z2733,Z4066⟩,⟨Z519,(R u98 (R u65 Z1694 65) 98),(R (R Z3118 u123 123) u128 128),Z519⟩,⟨Z792,Z2011,Z3771,Z792⟩,⟨(R (R Z1177 u95 95) u119 119),Z2341,(R Z3961 u79 79),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z282,(R (R Z1471 u31 31) u157 157),(R u63 Z2821 63),Z4094⟩,⟨Z600,Z1799,(R (R Z3198 u64 64) u190 190),Z600⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2117,Z3895,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3983,(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨Z353,Z1513,(R (R Z2934 u59 59) u185 185),(R Z4136 u112 112)⟩,⟨(R u109 Z654 109),Z1850,Z3318,(R u109 Z654 109)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3916,(R u84 (R u82 Z998 82) 84)⟩,⟨(R u18 Z1290 18),Z2597,(R Z4023 u107 107),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1395,Z2681,Z4050⟩,⟨(R u65 Z443 65),Z1644,(R (R Z3016 u90 90) u114 114),(R u65 Z443 65)⟩,⟨Z779,(R u98 Z1943 98),Z3637,Z779⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2270 u107 107) u112 112),Z3945,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z212 1),(R u84 Z1438 84),(R (R Z2748 u119 119) u125 125),Z4073⟩,⟨Z529,(R u98 Z1731 98),(R u63 Z3125 63),Z529⟩,⟨Z797,(R u39 Z2018 39),Z3800,Z797⟩,⟨Z1182,Z2345,(R Z3966 u79 79),Z1182⟩⟩,⟨⟨Z300,Z1490,(R u120 Z2897 120),Z4100⟩,⟨Z612,(R u34 Z1811 34),(R (R Z3203 u64 64) u190 190),Z612⟩,⟨(R Z940 u20 20),(R u34 Z2134 34),Z3900,(R Z940 u20 20)⟩,⟨Z1236,Z2499,(R Z3995 u107 107),Z1236⟩⟩,⟨⟨(R Z378 u136 136),Z1525,Z2958,Z4143⟩,⟨Z671,(R Z1877 u45 45),Z3352,Z671⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2224,Z3922,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R u18 Z1303 18),(R (R Z2619 u59 59) u179 179),Z4029,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1404,(R u120 (R u84 Z2691 84) 120),(R Z4056 u112 112)⟩,⟨(R u65 Z450 65),(R (R Z1657 u95 95) u128 128),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u65 Z450 65)⟩,⟨Z783,(R u98 Z1950 98),Z3697,Z783⟩,⟨(R u18 Z1093 18),(R u111 (R u109 Z2306 109) 111),(R Z3950 u107 107),(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1454,(R Z2776 u56 56),Z4078⟩,⟨Z546,(R u98 Z1739 98),(R u63 Z3137 63),Z546⟩,⟨Z820,(R (R Z2059 u103 103) u112 112),Z3847,Z820⟩,⟨Z1196,(R u109 Z2363 109),(R (R Z3972 u79 79) u112 112),Z1196⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1499 u95 95) u125 125),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z4116 u107 107)⟩,⟨Z616,(R u98 Z1827 98),Z3223,Z616⟩,⟨(R u84 Z951 84),(R u98 Z2151 98),Z3904,(R u84 Z951 84)⟩,⟨Z1273,(R (R Z2537 u81 81) u114 114),Z4011,Z1273⟩⟩,⟨⟨Z388,Z1542,(R (R Z2964 u123 123) u125 125),Z4153⟩,⟨Z702,(R u109 Z1898 109),Z3495,Z702⟩,⟨(R u84 Z1021 84),Z2230,Z3927,(R u84 Z1021 84)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z2630,Z4034,(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
