import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2076578 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136902151184567) (lf 133605898215603) (lf 9518817198302440800262)) (node (lf 12013707411) (lf 56630687883271) (lf 8657969217) (lf 12013707411)) (node (lf 180238) (lf 5973385299) (lf 100065759117336) (lf 180238)) (node (lf 792729753094504590) (lf 4353927054535982596166) (lf 12482797626) (lf 792729753094504590))) (node (node (lf 11208417415) (lf 103916399648923) (lf 8121147479) (lf 11208417415)) (node (lf 5838659603) (lf 7181279307) (lf 3211577) (lf 5838659603)) (node (lf 10847144912192639614982) (lf 396364601467912214) (lf 105563585773596) (lf 10847144912192639614982)) (node (lf 132504104607919) (lf 132506789404873) (lf 128655746220096) (lf 132504104607919))) (node (node (lf 11476787339) (lf 12685107357) (lf 136905641107641) (lf 11476787339)) (node (lf 7969822186296669536392) (lf 14832738445) (lf 3195235) (lf 7969822186296669536392)) (node (lf 1450121) (lf 6241804315) (lf 704547) (lf 1450121)) (node (lf 133053390700723) (lf 129758144512170) (lf 16643981379) (lf 133053390700723))) (node (node (lf 9731956871) (lf 614467) (lf 16443482301) (lf 9731956871)) (node (lf 88521223397525) (lf 12396716465226405969936) (lf 100065222246416) (lf 88521223397525)) (node (lf 128655344099466) (lf 53332555800657) (lf 131953073193006) (lf 128655344099466)) (node (lf 101167352135846) (lf 13503521126143666995246) (lf 16107044965) (lf 101167352135846)))) (node (node (node (lf 1204363) (lf 12953526425) (lf 1099011914909499570) (lf 1204363)) (node (lf 14161207443) (lf 15503777927) (lf 3195139) (lf 14161207443)) (node (lf 106113677893777) (lf 14564368595) (lf 13087473688) (lf 106113677893777)) (node (lf 96218677297294) (lf 128108608643271) (lf 12483076154) (lf 96218677297294))) (node (node (lf 84122371432583) (lf 103366643826858) (lf 7986896951) (lf 84122371432583)) (node (lf 100615582834835) (lf 13758980235) (lf 3195205) (lf 100615582834835)) (node (lf 12282290311) (lf 1777753) (lf 10469769244) (lf 12282290311)) (node (lf 132504104607889) (lf 136905372803273) (lf 704579) (lf 132504104607889))) (node (node (lf 13624500363) (lf 35738222010417) (lf 136905573990584) (lf 13624500363)) (node (lf 3959660571) (lf 1712327) (lf 3211631) (lf 3959660571)) (node (lf 1908873) (lf 67076383981594) (lf 16241279011) (lf 1908873)) (node (lf 7852236853) (lf 13429734148748914294828) (lf 15435874390) (lf 7852236853))) (node (node (lf 783705509597364358) (lf 1663171) (lf 15839494332) (lf 783705509597364358)) (node (lf 103914386186381) (lf 14027399313) (lf 13087408144) (lf 103914386186381)) (node (lf 26941189349415) (lf 1859683) (lf 105565330604086) (lf 26941189349415)) (node (lf 1515577) (lf 132507057660081) (lf 131956831289446) (lf 1515577)))) (node (node (node (lf 1543626759) (lf 1531963) (lf 13724918087123332661300) (lf 1543626759)) (node (lf 86321931657363) (lf 5973352521) (lf 3178789) (lf 86321931657363)) (node (lf 105563922071696) (lf 16443449557) (lf 126454038577176) (lf 105563922071696)) (node (lf 62126769446959) (lf 127558852821158) (lf 133053390143546) (lf 62126769446959))) (node (node (lf 1138699) (lf 1548349) (lf 2039929) (lf 1138699)) (node (lf 100065759912070) (lf 5436448843) (lf 3342661) (lf 100065759912070)) (node (lf 127005875364007) (lf 53332287348761) (lf 131951865233436) (lf 127005875364007)) (node (lf 63225878454323) (lf 1925227) (lf 1597541) (lf 63225878454323))) (node (node (lf 112159850864778) (lf 70373106712624) (lf 8255332459) (lf 112159850864778)) (node (lf 221195) (lf 1663119) (lf 3342709) (lf 221195)) (node (lf 32438747488267) (lf 6510321749) (lf 105564793733166) (lf 32438747488267)) (node (lf 65424767508503) (lf 16175177933) (lf 16643981398) (lf 65424767508503))) (node (node (lf 7674638247921714299016) (lf 1679555) (lf 1007735) (lf 7674638247921714299016)) (node (lf 8117288054694580748428) (lf 1080978823225868432) (lf 126453501706256) (lf 8117288054694580748428)) (node (lf 216198623455920142) (lf 133606435250403) (lf 12214599734) (lf 216198623455920142)) (node (lf 66524816023607) (lf 132506722107568) (lf 133056611369066) (lf 66524816023607)))) (node (node (node (lf 4765048839) (lf 549472143847866394) (lf 16712114389) (lf 4765048839)) (node (lf 3691192343) (lf 14564335817) (lf 3326245) (lf 3691192343)) (node (lf 1368103) (lf 48934106587159) (lf 136349643374616) (lf 1368103)) (node (lf 12953460911) (lf 1908841) (lf 12885606464) (lf 12953460911))) (node (node (lf 10403029131) (lf 35738221912093) (lf 4722911483303528431672) (lf 10403029131)) (node (lf 119307817394327) (lf 13758980237) (lf 3211601) (lf 119307817394327)) (node (lf 1515687) (lf 136903762026649) (lf 12214255651) (lf 1515687)) (node (lf 133603213631667) (lf 130307900334251) (lf 16107044931) (lf 133603213631667))) (node (node (lf 3154239499) (lf 106115489988768) (lf 8255266875) (lf 3154239499)) (node (lf 102814874558603) (lf 62128917192781) (lf 83572547584016) (lf 102814874558603)) (node (lf 129204361715851) (lf 53332555702301) (lf 11677728814) (lf 129204361715851)) (node (lf 531454995955236886) (lf 7584210991) (lf 16107044960) (lf 531454995955236886))) (node (node (lf 5570224147) (lf 1745101) (lf 8658034801) (lf 5570224147)) (node (lf 8117414157133615890572) (lf 5839151123) (lf 136349106503696) (lf 8117414157133615890572)) (node (lf 495421800352890894) (lf 827491) (lf 131953610063926) (lf 495421800352890894)) (node (lf 66524816023577) (lf 4501537042520552914994) (lf 136355683172466) (lf 66524816023577))))) (node (node (node (node (lf 1138823) (lf 12416639129) (lf 134156727894226) (lf 1138823)) (node (lf 14161191059) (lf 12027736542807803314182) (lf 8657838145) (lf 14161191059)) (node (lf 1745010702) (lf 6241820755) (lf 102264782405656) (lf 1745010702)) (node (lf 96768768688294) (lf 4353927054535982596134) (lf 13087752250) (lf 96768768688294))) (node (node (lf 13355901063) (lf 103916399583387) (lf 8121147447) (lf 13355901063)) (node (lf 3691175943) (lf 7181262859) (lf 3277117) (lf 3691175943)) (node (lf 12282355879) (lf 531473140380483606) (lf 10469531676) (lf 12282355879)) (node (lf 12953460881) (lf 16175145191) (lf 131954281152576) (lf 12953460881))) (node (node (lf 13624270987) (lf 12953559197) (lf 136904835801273) (lf 13624270987)) (node (lf 7969822190145161576584) (lf 15906480269) (lf 3309923) (lf 7969822190145161576584)) (node (lf 1908913) (lf 8255152155) (lf 786467) (lf 1908913)) (node (lf 133053122240658) (lf 129758144315562) (lf 16644595832) (lf 133053122240658))) (node (node (lf 11745239183) (lf 680003) (lf 16376496348) (lf 11745239183)) (node (lf 103914654638235) (lf 16174948557) (lf 102264245534736) (lf 103914654638235)) (node (lf 1053944579064422538) (lf 70375254491224) (lf 133052584837166) (lf 1053944579064422538)) (node (lf 101167352135830) (lf 1974385) (lf 16241279077) (lf 101167352135830)))) (node (node (node (lf 1597579) (lf 16711688377) (lf 133605831098546) (lf 1597579)) (node (lf 12013756563) (lf 1035937878814244998) (lf 3293443) (lf 12013756563)) (node (lf 106113677861009) (lf 14832804051) (lf 10201251864) (lf 106113677861009)) (node (lf 1450033) (lf 128108608643239) (lf 126456320278586) (lf 1450033))) (node (node (lf 10268778631) (lf 103366643826842) (lf 7986798679) (lf 10268778631)) (node (lf 100615582834823) (lf 15772246155) (lf 3227973) (lf 100615582834823)) (node (lf 15503646887) (lf 53332287348821) (lf 10469810204) (lf 15503646887)) (node (lf 1080969475564880016) (lf 16712081641) (lf 1597526) (lf 1080969475564880016))) (node (node (lf 86321394720907) (lf 576496490458316848) (lf 1121530463204868280) (lf 86321394720907)) (node (lf 237595) (lf 14027382927) (lf 3285391) (lf 237595)) (node (lf 1044936280432230536) (lf 67076383916058) (lf 16643981347) (lf 1044936280432230536)) (node (lf 1499191) (lf 16175177963) (lf 15704342614) (lf 1499191))) (node (node (lf 1187857) (lf 1728707) (lf 1056891) (lf 1187857)) (node (lf 121506840682645) (lf 16174948497) (lf 9664380944) (lf 121506840682645)) (node (lf 26941189316623) (lf 63229100089443) (lf 12214362166) (lf 26941189316623)) (node (lf 35737953558581) (lf 132506990739664) (lf 133056342933606) (lf 35737953558581)))) (node (node (node (lf 2617368583) (lf 33539064487979) (lf 16712114419) (lf 2617368583)) (node (lf 116558434312338) (lf 7047094345) (lf 3195173) (lf 116558434312338)) (node (lf 319523) (lf 14564368533) (lf 128653061865496) (lf 319523)) (node (lf 62125695688721) (lf 1044962122311188646) (lf 136351925076026) (lf 62125695688721))) (node (node (lf 2885804043) (lf 35738222026805) (lf 66528440164409) (lf 2885804043)) (node (lf 100065692762246) (lf 7315497035) (lf 3162439) (lf 100065692762246)) (node (lf 127005338427527) (lf 66526426882073) (lf 133051376877596) (lf 127005338427527)) (node (lf 32439284424723) (lf 4501501009324950700074) (lf 15436636262) (lf 32439284424723))) (node (node (lf 112160656171146) (lf 869298094524989600) (lf 1007731) (lf 112160656171146)) (node (lf 483355) (lf 1630351) (lf 3252619) (lf 483355)) (node (lf 58827831894059) (lf 6510321741) (lf 11677491246) (lf 58827831894059)) (node (lf 531455546046693414) (lf 131957302051020) (lf 827488) (lf 531455546046693414))) (node (node (lf 7674638256168252850316) (lf 1745091) (lf 1007727) (lf 7674638256168252850316)) (node (lf 8117414157133615939732) (lf 1728595) (lf 128652524994576) (lf 8117414157133615939732)) (node (lf 495422350444281894) (lf 128658297348290) (lf 12214640694) (lf 495422350444281894)) (node (lf 66524279136281) (lf 1990771) (lf 136355146301546) (lf 66524279136281)))) (node (node (node (lf 10134560903) (lf 549472143847800858) (lf 136355885498580) (lf 10134560903)) (node (lf 5838675991) (lf 15638077641) (lf 3162407) (lf 5838675991)) (node (lf 30239724199943) (lf 65426915254295) (lf 95667980976156) (lf 30239724199943)) (node (lf 11879702673) (lf 66528037642343) (lf 12885688384) (lf 11879702673))) (node (node (lf 11476770955) (lf 11658617006051033448476) (lf 4722911483302723125304) (lf 11476770955)) (node (lf 119307817394325) (lf 14832771277) (lf 3244369) (lf 119307817394325)) (node (lf 1368201) (lf 136903761928345) (lf 12482723875) (lf 1368201)) (node (lf 133602945163411) (lf 130307900137643) (lf 16107724912) (lf 133602945163411))) (node (node (lf 3154239495) (lf 106115221553312) (lf 1007675) (lf 3154239495)) (node (lf 85772310036618) (lf 53331750395921) (lf 85771570872336) (lf 85772310036618)) (node (lf 129205167022219) (lf 14832803997) (lf 11677769774) (lf 129205167022219)) (node (lf 101717107957911) (lf 7449960551) (lf 16241279072) (lf 101717107957911))) (node (node (lf 3422773267) (lf 116561924391106) (lf 8658034785) (lf 3422773267)) (node (lf 1812127759) (lf 7718199315) (lf 85772107743256) (lf 1812127759)) (node (lf 97318524510375) (lf 893029) (lf 133053121708086) (lf 97318524510375)) (node (lf 11511308765289750364184) (lf 4501537041969656250418) (lf 11511308765289750364184) (lf 11511308765289750364184))))) (node (node (node (node (lf 1204359) (lf 16711622839) (lf 134156727894194) (lf 1204359)) (node (lf 10403111059) (lf 15503794375) (lf 3162371) (lf 10403111059)) (node (lf 88521223381137) (lf 7852433491) (lf 105563317338136) (lf 88521223381137)) (node (lf 96768768688270) (lf 4353927054535982366758) (lf 12482953274) (lf 96768768688270))) (node (node (lf 13356032135) (lf 102816351084699) (lf 7986896999) (lf 13356032135)) (node (lf 5838659591) (lf 12175328511995280900106) (lf 3350935) (lf 5838659591)) (node (lf 11745419399) (lf 531473140380385302) (lf 13087506460) (lf 11745419399)) (node (lf 16174817457) (lf 136904835915977) (lf 133053792796736) (lf 16174817457))) (node (node (lf 11476885643) (lf 105565801365660) (lf 136905574121688) (lf 11476885643)) (node (lf 7969822190145161560200) (lf 8707854109071898132620) (lf 3342691) (lf 7969822190145161560200)) (node (lf 1515657) (lf 8255070235) (lf 15704342563) (lf 1515657)) (node (lf 133053390676114) (lf 129207784521898) (lf 786518) (lf 133053390676114))) (node (node (lf 11745222795) (lf 811075) (lf 16376496316) (lf 11745222795)) (node (lf 121506840682651) (lf 14027432081) (lf 105562780467216) (lf 121506840682651)) (node (lf 4094009387) (lf 70375254491216) (lf 136351119769646) (lf 4094009387)) (node (lf 101167352037526) (lf 62129856716849) (lf 16643981413) (lf 101167352037526)))) (node (node (node (lf 1597587) (lf 136902151184537) (lf 2007157) (lf 1597587)) (node (lf 14161240211) (lf 1646665) (lf 3326211) (lf 14161240211)) (node (lf 88521156264080) (lf 16443416787) (lf 10201333784) (lf 88521156264080)) (node (lf 35737416622125) (lf 128108608413863) (lf 128655343566906) (lf 35737416622125))) (node (node (lf 10268844169) (lf 103366643761306) (lf 7986798647) (lf 10268844169)) (node (lf 83573018345606) (lf 1053954476615417994) (lf 3260741) (lf 83573018345606)) (node (lf 15503515783) (lf 53332287348809) (lf 126454307012636) (lf 15503515783)) (node (lf 1466419) (lf 16175145161) (lf 786499) (lf 1466419))) (node (node (lf 112710479093899) (lf 70373106745400) (lf 136904768684216) (lf 112710479093899)) (node (lf 3959660571) (lf 1712271) (lf 3277173) (lf 3959660571)) (node (lf 1400875) (lf 67075712827418) (lf 100067235512366) (lf 1400875)) (node (lf 31339772796967) (lf 132507057873101) (lf 16107044950) (lf 31339772796967))) (node (node (lf 6493974569610265067656) (lf 1859779) (lf 1056887) (lf 6493974569610265067656)) (node (lf 121508719763613) (lf 132505178579089) (lf 9664462864) (lf 121508719763613)) (node (lf 61026184060943) (lf 106993846205060452603936802) (lf 13087719478) (lf 61026184060943)) (node (lf 66524279136309) (lf 132506990739632) (lf 136354877866086) (lf 66524279136309)))) (node (node (node (lf 4764852231) (lf 33539064422427) (lf 136905641320661) (lf 4764852231)) (node (lf 116558702747794) (lf 14564270279) (lf 3260709) (lf 116558702747794)) (node (lf 811043) (lf 16443482325) (lf 131951596797976) (lf 811043)) (node (lf 62126769446957) (lf 127558852591782) (lf 12885450816) (lf 62126769446957))) (node (node (lf 5033287691) (lf 35738222026797) (lf 4722911483303528562776) (lf 5033287691)) (node (lf 1253401) (lf 6241787981) (lf 3211591) (lf 1253401)) (node (lf 127005875298439) (lf 66526963769429) (lf 136349911810076) (lf 127005875298439)) (node (lf 63225878470707) (lf 4501501008774590709802) (lf 15704342595) (lf 63225878470707))) (node (node (lf 1171471) (lf 106115490054320) (lf 8255332411) (lf 1171471)) (node (lf 3959644171) (lf 114362766901390) (lf 3187075) (lf 3959644171)) (node (lf 102816082649227) (lf 6510321693) (lf 13087653934) (lf 102816082649227)) (node (lf 531455546046693398) (lf 7584211051) (lf 15435874400) (lf 531455546046693398))) (node (node (lf 7674638256168252850312) (lf 1679561) (lf 974959) (lf 7674638256168252850312)) (node (lf 8117414157133615939724) (lf 5839167571) (lf 131951059927056) (lf 8117414157133615939724)) (node (lf 495422350444281870) (lf 133056343859394) (lf 126456051843126) (lf 495422350444281870)) (node (lf 35737953542169) (lf 4501537042520553046098) (lf 133057014022256) (lf 35737953542169)))) (node (node (node (lf 10134610055) (lf 549471593488007194) (lf 8121147507) (lf 10134610055)) (node (lf 47832447000599) (lf 15638143177) (lf 3211559) (lf 47832447000599)) (node (lf 56628540203047) (lf 47834326425623) (lf 100066027552796) (lf 56628540203047)) (node (lf 16174686383) (lf 66528037642313) (lf 12885729344) (lf 16174686383))) (node (node (lf 13624254603) (lf 106115557187741) (lf 4722911482203211497528) (lf 13624254603)) (node (lf 119309428072601) (lf 15906513101) (lf 3318163) (lf 119309428072601)) (node (lf 1908903) (lf 136354006204616) (lf 12885426211) (lf 1908903)) (node (lf 133603213598867) (lf 129207851638955) (lf 16241279043) (lf 133603213598867))) (node (node (lf 9731956875) (lf 1597507) (lf 16443613405) (lf 9731956875)) (node (lf 102264984453258) (lf 62128917192777) (lf 9663963152) (lf 102264984453258)) (node (lf 102266259726474) (lf 14832738461) (lf 126455514972206) (lf 102266259726474)) (node (lf 101717107859607) (lf 7449960495) (lf 16643981408) (lf 101717107859607))) (node (node (lf 5570256915) (lf 1630279) (lf 8658034753) (lf 5570256915)) (node (lf 213014) (lf 116562394103954) (lf 10200834072) (lf 213014)) (node (lf 97318524510351) (lf 958565) (lf 136351656640566) (lf 97318524510351)) (node (lf 12953526455) (lf 134706483716307) (lf 12953526455) (lf 12953526455))))) (node (node (node (node (lf 1597575) (lf 136901614297241) (lf 134156727763122) (lf 1597575)) (node (lf 12013723795) (lf 13490512007) (lf 3187075) (lf 12013723795)) (node (lf 106113677893785) (lf 7852499029) (lf 10201096216) (lf 106113677893785)) (node (lf 96768768655502) (lf 4353927053985891008550) (lf 12483035194) (lf 96768768655502))) (node (node (lf 7305658333200028598407) (lf 846779546229620890) (lf 7986896983) (lf 7305658333200028598407)) (node (lf 5838921751) (lf 15772262603) (lf 3178821) (lf 5838921751)) (node (lf 15503581351) (lf 531472590289027094) (lf 10469687324) (lf 15503581351)) (node (lf 16174686353) (lf 16712016103) (lf 136352327729216) (lf 16174686353))) (node (node (lf 13624369291) (lf 1581121) (lf 136905574121656) (lf 13624369291)) (node (lf 1269787) (lf 1712331) (lf 3342701) (lf 1269787)) (node (lf 1908921) (lf 67076383981642) (lf 16107044899) (lf 1908921)) (node (lf 7852171315) (lf 1941613) (lf 827478) (lf 7852171315))) (node (node (lf 11745222791) (lf 1630403) (lf 16376365244) (lf 11745222791)) (node (lf 86322065875085) (lf 16174948553) (lf 9664225296) (lf 86322065875085)) (node (lf 1433647) (lf 70375254458448) (lf 102266795671606) (lf 1433647)) (node (lf 100617260679318) (lf 132507057856721) (lf 128658296356966) (lf 100617260679318)))) (node (node (node (lf 106662426919046) (lf 16711622809) (lf 13724904574675183108148) (lf 106662426919046)) (node (lf 14161436819) (lf 5436416071) (lf 3350935) (lf 14161436819)) (node (lf 105563922071704) (lf 14832836821) (lf 10201374744) (lf 105563922071704)) (node (lf 35737416622097) (lf 127558852821190) (lf 131953878499386) (lf 35737416622097))) (node (node (lf 13490135177) (lf 102816283967642) (lf 7986667575) (lf 13490135177)) (node (lf 100065759912082) (lf 1679437) (lf 3293509) (lf 100065759912082)) (node (lf 100617059360903) (lf 66526963769431) (lf 128653330300956) (lf 100617059360903)) (node (lf 32439284441139) (lf 16712016073) (lf 1597536) (lf 32439284441139))) (node (node (lf 112710479126669) (lf 70373106745392) (lf 1121530463204868280) (lf 112710479126669)) (node (lf 221203) (lf 1663175) (lf 3309941) (lf 221203)) (node (lf 32438747504683) (lf 1810525) (lf 102266258800686) (lf 32438747504683)) (node (lf 31339772698647) (lf 15906726093) (lf 16241279062) (lf 31339772698647))) (node (node (lf 7674566190327676371080) (lf 11953940565911115726914) (lf 1056879) (lf 7674566190327676371080)) (node (lf 6936696433977169445004) (lf 132505178546321) (lf 9664503824) (lf 6936696433977169445004)) (node (lf 61026049810447) (lf 106994141370980030466244642) (lf 12214517814) (lf 61026049810447)) (node (lf 35737953558553) (lf 132506990543024) (lf 131957099724906) (lf 35737953558553)))) (node (node (node (lf 4764917767) (lf 549472143847866410) (lf 16443662549) (lf 4764917767)) (node (lf 1237015) (lf 15638012103) (lf 3309861) (lf 1237015)) (node (lf 1315106070263595042) (lf 16443416725) (lf 133051108442136) (lf 1315106070263595042)) (node (lf 62126769446929) (lf 127008761233574) (lf 13087801408) (lf 62126769446929))) (node (node (lf 5033517067) (lf 35738222026781) (lf 4722911483303528562744) (lf 5033517067)) (node (lf 119307280507029) (lf 14832738507) (lf 3342667) (lf 119307280507029)) (node (lf 1450151) (lf 66526963769369) (lf 11677319203) (lf 1450151)) (node (lf 102816619585683) (lf 130307900334283) (lf 15705071722) (lf 102816619585683))) (node (node (lf 3154255887) (lf 106115490054304) (lf 1007723) (lf 3154255887)) (node (lf 102814874558611) (lf 1712209) (lf 3219847) (lf 102814874558611)) (node (lf 129205167055019) (lf 53332555767837) (lf 11677646894) (lf 129205167055019)) (node (lf 531455546046595094) (lf 7584211047) (lf 15704342624) (lf 531455546046595094))) (node (node (lf 1812127763) (lf 1745097) (lf 70376932425838) (lf 1812127763)) (node (lf 8117414155484147122316) (lf 7718232147) (lf 133050571571216) (lf 8117414155484147122316)) (node (lf 495422350444249102) (lf 133056612294850) (lf 128655075131446) (lf 495422350444249102)) (node (lf 66524816023605) (lf 4501537042520553046066) (lf 136355548954736) (lf 66524816023605)))) (node (node (node (lf 11208351879) (lf 103916399648939) (lf 8121147495) (lf 11208351879)) (node (lf 3691175955) (lf 1663051) (lf 3326247) (lf 3691175955)) (node (lf 10846928735012479320070) (lf 531473140380483654) (lf 102265050841116) (lf 10846928735012479320070)) (node (lf 106114751783057) (lf 136905372803303) (lf 126456722931776) (lf 106114751783057))) (node (node (lf 10403045515) (lf 12953559227) (lf 136905641238745) (lf 10403045515)) (node (lf 6789122479188201341064) (lf 15906611405) (lf 3162467) (lf 6789122479188201341064)) (node (lf 1515697) (lf 119311240331416) (lf 1597475) (lf 1515697)) (node (lf 102266796662930) (lf 129758144512202) (lf 16241942642) (lf 102266796662930))) (node (node (lf 96216999387271) (lf 581699) (lf 16443613373) (lf 96216999387271)) (node (lf 1286173) (lf 62128917192721) (lf 95667175669776) (lf 1286173)) (node (lf 128654538793098) (lf 121510263619740) (lf 128654538260526) (lf 128654538793098)) (node (lf 100617327796375) (lf 7449927727) (lf 15704342629) (lf 100617327796375))) (node (node (lf 10403094675) (lf 56630687899719) (lf 8657969249) (lf 10403094675)) (node (lf 213006) (lf 133055068520594) (lf 95667712540696) (lf 213006)) (node (lf 96218744414351) (lf 1892455) (lf 105565599039546) (lf 96218744414351)) (node (lf 106115288719513) (lf 134706483716275) (lf 106115288719513) (lf 106115288719513))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64e0c981970aa1 0x64c26f819109c9 0x17ee14c827a8327 0x17f62f483d90ab9) (w 0x17f41eb83df0ac1 0x17fe02b81748bfb 0x3f2300c18f04a1 0x18162c9860381a6)) (q (w 0x8aa034c04100d1 0xdc41c74607818e 0x182e22d84768c13 0x79c306c13903c5) (w 0x18460f881d28c1f 0xefa309c1190705 0x185e134861584da 0x5ca30cc1570311))) (q (q (w 0xb5c1b3461b823a 0x187e063822c8c3b 0x180a310c19104a1 0x2a40f14623814e) (w 0x189e04b81e28c4b 0x1722314c2df06cd 0x17a2315c41f0842 0x1742316c3d507b6)) (q (w 0x18be31585ed0856 0x155a318c0d301fd 0x15f2319c5650842 0x15ba31ac421085e) (w 0x18de31a85d10846 0x3a31cc32f06cd 0x8c4303463b837a 0x18f604c81008c0f)))) (q (q (q (w 0xe4231fc3cb07d5 0x104c20346418262 0x19161e583be8c87 0x191e12182410afd) (w 0x3a324c2410455 0x9042c3464b8b56 0x15fc24185868c9b 0x19462cb800e8c9f)) (q (w 0x3a329c5af001d 0x21405946558b06 0x166421785688caf 0x196e2b6800e8cb3) (w 0x16642b781f10ba1 0x197e09881e68cbb 0x15c42b7832f0af9 0x166c0f885dc8cc3))) (q (q (w 0x135c24946638ae2 0x1772250c1170942 0x78a332c5c50842 0x6642ab4667840e) (w 0x19ae253826e8cd3 0x19b62c284210b25 0x123e08b848f0931 0x112224cc03f0311)) (q (w 0x4f4226466f8826 0x8ac02282288ce3 0x19d60ab81828ce7 0x169233bc1570785) (w 0x95233cc599084e 0x104c202467b8342 0x19fe1b883c08cfb 0x1722340c4130889))))) (q (q (q (q (w 0x1772341c5cd073e 0x169a342c47908fe 0x1772343c59b08f6 0x1a1e343848308fa) (w 0x1a2609383a30729 0x1a2e2b8847b0af9 0xa2a346c1430899 0x116c2c6468f84ce)) (q (w 0xf5c2dd469188ae 0x4c40c446938b66 0x162c11b852c8d2b 0x99c13683968d2f) (w 0x179425081fa8d33 0x55424c822c83f7 0x12862aa800e8933 0x14a234dc36b0bad))) (q (q (w 0x11ec2f6469d8196 0x4f41f8469f8baa 0xf6c1eb85ee8d43 0x1a960cc81868d47) (w 0x10942e746a78246 0x32429646a98856 0x11ec2fb46ab8b16 0x78a342c6850bb2)) (q (w 0xfc2356c0a9036e 0x1582357c299053a 0x157a358c5ef07ba 0x1ac635883d907aa) (w 0x1ace2ab832f0ac9 0x1ad62ac83dd0bad 0x1ade13b827905e1 0x121235cc1b50431)))) (q (q (q (w 0x424886bb89aa 0xc4c04a46bd822e 0x121c24280008d7f 0x121e1b583b2890b) (w 0x932360c1f303ad 0x62c12746c38cba 0x1b1e0d681d48d8b 0x75a364c2310499)) (q (w 0x62c12846cb8232 0x7bc0f885188d9b 0x164c0a985648d9f 0x1b4e173827a8da3) (w 0x10e02080430789 0x94236ac11d02ed 0xf2c1e046d783e2 0x1b6e0da81d28db3))) (q (q (w 0x170a36ec3cb08c5 0x75236fc59703e2 0x15c27646e18132 0x1b9620684668dc7) (w 0x1432373c1370309 0x7f412a46e98d82 0x1bb61f483d28dd7 0xfaa377c19b030d)) (q (w 0x8c412746f18742 0x1bd618a84688de7 0x119a37bc23f08cd 0x63c27a46f98832) (w 0x59c0c886fb8ac2 0x1bee0c986fa8dfb 0x78a37fc40d086d 0x7cc2d34701835a)))))) (q (q (q (q (q (w 0x1c161cd84368e07 0x1c1e1f5814307dd 0xe0a384c29504f5 0x1c361cc870b823a) (w 0x1122387c1b507f1 0x3a388c445028e 0x103421c47138a12 0x435d84a68e2b)) (q (w 0x6cc35e44a784de 0x6e40f341af835e 0x1c5e0dc822e8d77 0x172238cc31108c5) (w 0x334293471b823a 0x1c7e0dc860e8e3b 0x93a390c3150805 0x11ac1264723846e))) (q (q (w 0x11ac19883628e4b 0x153402b84e08e4f 0x1cae06380fc8e53 0x102a396c09b01f9) (w 0x324396472f8372 0x1cce23e824c8e63 0x10d239ac48108ed 0x6941f64737881a)) (q (w 0x1cee1cf83f08e73 0xd2a39ec10704ad 0xbd4253473f81a6 0xcdc21d42f585f2) (w 0x1b9c0c442f98736 0x123425284b68dcf 0x11da152c001054a 0xf3c1df44b7883e)))) (q (q (q (w 0x34c1a64741854e 0xe3c09e83968e87 0xdc415583c48e8b 0x102c0ad81be8e8f) (w 0x1d1e00483710e8e 0x3f23a4c6c7080d 0x8ac2a7474b8196 0x1d3e1e585608e9b)) (q (w 0xb523a8c3250aad 0x1d4e2ac805d0c3a 0x1d4c26f86290e9d 0x156420a87110652) (w 0xb6c17a83228eab 0xa043a984df06ce 0x14dc2a9875104fe 0x157421680310ab6))) (q (q (w 0x1acc2ab80a70ab2 0x1d3a16dc5590eaa 0x156416d874f88fe 0x1d1c2a685550516) (w 0xce439684fe85b7 0x3f23a3c4150e22 0xd541b14751814e 0x1d560ad87168ea7)) (q (w 0x1d5e09583a30721 0xdc43acc4170805 0x1d76305854e8eb7 0x17f23afc417080d) (w 0x157421584770796 0x68c12d476188b6 0x153c3b085568ec7 0xd3c1b147618eaa))))) (q (q (q (q (w 0xb6c3ad87608ecb 0x1d1e063874685b7 0x1acc16b83670ab1 0x155c16a85590e8e) (w 0x155414582db007e 0x1d3c2ac42db8eb6 0x1d6216dc2db0e8f 0x8ba16dc2db076e)) (q (w 0x1d3e31d840b0772 0x155a3acc2090ec5 0x1d3c2a7875b8c46 0x22c3af474f8aaa) (w 0x155416d800f0e9e 0x1d8631d815c8e9f 0x1d3c2a681bb0ebd 0xb6e2aa82db001e))) (q (q (w 0x146a3a7c6030a9d 0x1d9e1aa875f8482 0x1d3c1b1876988ce 0xc3c2ac84ff0136) (w 0x155c38883290672 0x7a4399476b882a 0x8f4094855103c2 0x8a4117823101b6)) (q (w 0xc39781b90772 0x80c0f2476d800a 0x26c27f876f8252 0x1dba3a7c74f012e) (w 0x1db43a7476f8156 0x1da61a787688e9f 0xd8a3b6c23d0e79 0x1d6c2a784170ed2)))) (q (q (q (w 0x1564359874f0a9a 0x9ba3a7c5650aae 0x90c39e44b18962 0xb6c3b5874e8e7b) (w 0xb5c1b242db8e8e 0x1d3e1f384448e8f 0x11da1c0c39b0701 0x82412d475b8856)) (q (w 0x1dae0f484368ed3 0xb523b8c1a504a9 0xf3c13d428b8516 0xb6e2aa82db0ee7) (w 0x1dd62ae842b0aad 0x11dc22d871f0a9d 0xc8c04b80a70a9a 0xc2418687110d66))) (q (q (w 0x11fc2ab83cf04f6 0x158416d82f30aaa 0x7923bac7750bfa 0x1dd42ac4777827e) (w 0x1de635983628eeb 0x11323bac3cb0ee9 0x1dee1d383910272 0xe9c3bec12b0721)) (q (w 0x9ec18487108eff 0x9ba3c0c3cf0826 0x1e0416d44ab8956 0xa241cb47818aaa) (w 0x18cc359831e8f07 0x9f416d82f30aae 0x1dd41b887810e8a 0xe7c22242db8ab2))))))) (q (q (q (q (q (q (w 0x1e0620984628eeb 0x26407e47858eca 0x1e262fe84768f0f 0x57400180410515) (w 0xadc15d83c3043e 0x104c3c08465080e 0x1e2e2aa827b05b6 0x1532257c4af04dd)) (q (w 0x11e421a478d83ca 0x11923c7c39b083e 0x1d7439b8407043e 0x107c23c82a70786) (w 0x15842ae86b30736 0x1e2c2ac85650bfa 0x1cde16d855504f6 0x153a3aec3ab07d5))) (q (q (w 0x1d7e06980cb0ebe 0x9ec16d82e30e0d 0xd8a39bc7370aaa 0x29c0ea478b8652) (w 0x1cfe22d873e8f23 0xb6c3c0830f0e21 0x15623c9c737082a 0x1d94231479588f6)) (q (w 0x15942ac86b30f2a 0x1cdc20b82db0f26 0x1d1414487608e6f 0x102c33f80490aaa) (w 0x1cdc16d8371077e 0x1cde1cf83ea85b7 0x9423b0c0c7045d 0x840f0479383de)))) (q (q (q (w 0x9b41ba479583c6 0x206040809486eb 0xbfa17ec26b05f9 0x9a415642ff84d6) (w 0x1bee12386fa855b 0xd9a207c37d081d 0xdf420847978906 0x47e089811e86fb)) (q (w 0x4821bdc37b0791 0x97c14141138226 0xa0e08a836c8243 0x18a208ac11506dd) (w 0x152c0fd436d88fe 0xa9613082a483f7 0xbd21b7c48306c5 0x11ec17c42f584c6))) (q (q (w 0xf26217847685f3 0x2208c48b0001 0x1224000448b891a 0x122624881168003) (w 0x45a246c493022d 0x125c08b4491892a 0x124e254826e822f 0xf82137c4ad04dd)) (q (w 0x135425f43e18992 0x125e26a84b2892b 0x130224dc4d50935 0x135c00044a989ae) (w 0x123626b848c8003 0x12aa249c4d70925 0x132c24844ab89a6 0x9be265826e8923))))) (q (q (q (q (w 0x12ba208c4bd0821 0x129424f44ad897a 0x122e252848a893f 0x452141c2650505) (w 0xde4141411584ca 0x4561bc81148507 0x3a1b9c26d06e5 0x14fc007437984da)) (q (w 0x97612e800e894b 0x1bb2257c5b1001d 0x16cc00744b3857a 0x12fe2df800e897b) (w 0x3a260c5bb001d 0x170c00744c98a4a 0x134e2db800e8997 0x184226ac4e9001d))) (q (q (w 0x107c17c44d78846 0x13a61ed847685f3 0x1c1a292c45708ed 0x1140af453f87a2) (w 0x18460af822e8b63 0x1d42376c0d30431 0xc2c39047998196 0x1014186840a8e43)) (q (w 0x1e7621584e88f37 0x11da3cfc6b108ed 0x7e412647a18842 0x1ac4292855e8f47) (w 0x1e9e04482fc8f4b 0x7923d4c08f05f9 0x51c0f247ab826a 0x1ebe36683ee8f5b)))) (q (q (q (w 0x1ec611585b10451 0x1cb23d9c05501fd 0xe2c0f047b58196 0x29c080438b888e) (w 0x1ee622c84768f6f 0x1eee13e8097064d 0x11da3dec0cd0691 0x25c07e47bf88a6)) (q (w 0x1f0e12084668f83 0x189a3e2c01f001d 0x10341fa47c7835a 0x11da3e5c3690f93) (w 0x7a412847cd88a2 0x1f4622a84768f9f 0x1c423e9c2f707e9 0x26c08047d58832))) (q (q (w 0x1f6621384768faf 0x1f6e20c83d308c5 0x118a3eec0c70ea1 0xadc1df47df8836) (w 0xe8c36283ec856f 0x11a411882430aa2 0xd5428d834f07a2 0xd3c3b384688d8b)) (q (w 0xd6c1ae827a8ecf 0x1c623f1c4690fc3 0x50c1f54719861e 0xfbc14d83ec8fcb) (w 0x1fa61b883be8fcf 0x78a3f5c12b03c9 0xa5c1c847ed8406 0xa7431f4297872e)))))) (q (q (q (q (q (w 0x36411647ef8532 0x8aa3f9c15b0fe3 0x16c4115472b8e56 0x1fd60dc81e08b63) (w 0x9523fbc1e90499 0x7140f347f98402 0x1ff619483668ff7 0xefa3ffc0c701fd)) (q (w 0xe941c74801879a 0xcec19c827a9007 0xc3c15d85fa900b 0xfb409f844c8bf7) (w 0x836106844c900f 0x8a4116808b0385 0x187e22f861e9013 0x79a405c4530fb1))) (q (q (w 0xa0c3e4480d836e 0xfd41b4877a8f93 0x814226480f881a 0x201a409c3a71023) (w 0x1112403c3cb0756 0xdba407c3a5101e 0x81422348158652 0x20662098710902f)) (q (w 0x8aa3d5c0ab0f55 0xf3c3c2481b8372 0x100c3d484048f0b 0x45424a84888f53) (w 0x207e2068446903b 0x9ea410c2f7063d 0x1742504823854e 0xdd41df482580c2)))) (q (q (q (w 0xfec0e3837c904f 0x12a43e441c787ea 0xdfc2b083e10eea 0x130c14181c687c3) (w 0x9be13784ad099a 0x13a2254c7db04f5 0x5c09044cd88a2 0xcf23bac323063e)) (q (w 0x1f261e587ef0e32 0x15723edc2a71001 0x65424744e989d2 0x209e14f88269003) (w 0x1b4a414c10904ad 0x1c6413d46d385c6 0xfc2415c3cb0fde 0x9e419e482d827e))) (q (q (w 0x1d442a6482f84ea 0x20ce1d187389063 0xabc3ea880f04f5 0x11dc2fe83d704de) (w 0x114c2a9855b0aaa 0xcac1d884310ac2 0x109c1b18329065a 0x109c3cf42af85ee)) (q (w 0xabc3bc480f88a6 0x209a157c557101e 0x114c23b834707c2 0xf2c1f183b10ac6) (w 0x109c1b183290d66 0xf862ab856305ee 0x71c15084ad099d 0x1dec2ae836b068e))))) (q (q (q (q (w 0xcbc359832d0656 0x157c1bb83630652 0x114c17b82af07c2 0x156c2aa8563084e) (w 0x1f52150c5570aa6 0xabe20187a90612 0x10ac209855d06e2 0x1aca1a3c5570c66)) (q (w 0xd8c1f0c3291032 0x1d32150c5590542 0x1d36063875f01a6 0xe523bcc1350f05) (w 0x1d32407c1350512 0x18f42a7854d036e 0xe5231ec0ff0c62 0x414079474d826e))) (q (q (w 0x3fc27f875f0122 0x57231ec0550c7a 0x209e1df83c10556 0x1e243b3c3cb0ece) (w 0x1dd241bc375106b 0x156c41cc66b092e 0x20ee17b84270aa6 0x20ec41ec2dd06cd)) (q (w 0x15841bf835106a6 0x156415085630aae 0x20943ff863c9077 0x109c137463d80aa) (w 0x1ffe20683f884df 0x20961b382dd1071 0x20ec3b387cb0db9 0x15641508453069e)))) (q (q (q (w 0x158c2ab82f7084e 0x15641508453106e 0x1f2e2b18557084e 0xfc441bc1370721) (w 0x114c3cf861d0746 0x158c2ab84270ab2 0x13a42aa87cb06ee 0x109c22987cb0abe)) (q (w 0x1132274c5630aae 0x20d23cfc3a7041e 0xa842ac842708a6 0x157c1b581c68f97) (w 0x1e7c2ae83750f96 0xcc425684ff099e 0xca419786b3065a 0x155c21382f709d2))) (q (q (w 0x156c1a9835108a6 0x158c15085590aa6 0x133e1428802838f 0xa1414b813d071d) (w 0x2092274c37105b6 0x18fa274c4e905e6 0xff416d83ad05ce 0xff61a787670dba)) (q (w 0x154c2ad837f09d1 0xff42b0835106a6 0x13a62ac82a1038e 0xc74052811f070d) (w 0xc761a0875101fa 0x122c14f80d10699 0x9f414080a105aa 0x45418e831f0646)))))))) (q (q (q (q (q (q (q (w 0x19ac31e849f092a 0xb5c16e84df0962 0x154c2ad836706da 0x71c1f9834f0a6e) (w 0xd5428d835106a6 0x1532140c5590542 0x153c04b80a70e3e 0xa041a1845b01fa)) (q (w 0xd1c274855d0bfa 0xff42b083b10aae 0xa062ac82a1038e 0x153414fc3a7102d) (w 0x155c319842f0826 0xd1e29f827a863b 0x3f43a880970f19 0x119c3af8137027e))) (q (q (w 0xa143a643fd869e 0xfc41fe841704f6 0x20c2142c3a30aaa 0x105c233875f0256) (w 0xb9c164827b072a 0x155c1a78555050a 0xc743d286c50746 0xa162ac82a1038e)) (q (w 0x155c142879d0ab9 0xa06140855f08ae 0x156414083e1038d 0xa0613c83d2838f) (w 0xc8a142c1c9086d 0x18bc23b42a185ee 0xf8631d822a863b 0xff6213809b0541)))) (q (q (q (w 0xeac24fc1a507e1 0x13a6105844689bf 0x159424184df0aa1 0x137e23f856108f6) (w 0x82c27fc311088d 0xeac39c83d104f6 0x120c2a885550532 0x11fc2b0847b0aca)) (q (w 0x117c12a451b89be 0xfa4105844f0a6f 0x137c28d83ab0e72 0x11ec2b284830aa2) (w 0xfa62ac847f0ac2 0x6941058537088d 0x118c2fd8444889f 0x118c21f83ea89bf))) (q (q (w 0xfa40e3451b87a2 0xeac2278738838f 0x84044800e87d3 0x14de3a9851c889f) (w 0x14fe1aa82410a39 0xf0a2a7c4570aed 0xd541b7455382b2 0x156e0a681748aab)) (q (w 0xd922aec1f90af9 0x55c117455f86aa 0x15960a681848ac3 0x93a319c33106cd) (w 0x634244463d8322 0x33c06884108d8b 0x8cc0fa824c8ebf 0x1d9e0c6811683eb))))) (q (q (q (q (w 0x15323c6c4250fa1 0x15dc35783dd033a 0x1e7614c829d0c7e 0x1534031836d09c1) (w 0x10c413747a587b2 0x1f7c17b835106a6 0x1e9416a83b70ade 0xd3c23985730ad6)) (q (w 0x15ec1ea857707ae 0x15d42bb8609071e 0x1e742bc83d707aa 0xa7414682770652) (w 0x1e2a137c299052a 0x9be2b8826f08de 0xf542bc874d07e1 0xe8c2bb83db0aea))) (q (q (w 0xf6c2ba83d50af2 0xadc36e428d8aee 0x1f241cf843f06ea 0x15b431f83cb1056) (w 0xc2420142b7851a 0xa9c415479d8622 0x18c42b347c98ada 0xc4418484070c76)) (q (w 0x5f41e147cb8ada 0x1f2c13d83cd07de 0xb5402a806500ce 0x15d41ef854d0f92) (w 0xadc146826f0ada 0x1e743ed827a8f93 0x15b415b87c906e2 0x138215bc28d04de)))) (q (q (q (w 0xb5403185710c52 0xf642a6846f054e 0x1e963d285708c53 0xb5438c83bb0dcd) (w 0x9ec1ec854d0f4a 0x15b413783290c52 0xa3615b8579051a 0x61a15bc2410459)) (q (w 0x55c116405f80be 0x1e961ba83c48c53 0x1ff23e4c3710f39 0x1f2e2b882d708de) (w 0xc2417e428d851a 0x9f419488208fbf 0x1ff62b78475051a 0xf5c2bc82e3068d))) (q (q (w 0xd1e13c856d0aea 0xb8c1e6838907d5 0x20842b743898fb6 0xf3613e83710af6) (w 0x10fc401c1270721 0x20bc410857b0f52 0x9e413e84750652 0x11d41e6828d0ade)) (q (w 0xe242bc83d90a9a 0xa34194826f068e 0xa9601a82a4868f 0x15e21c4c7fd0af5) (w 0x1f242ba83d71056 0x15b4137827b0712 0x5840c44347868e 0xafc39b833c8713)))))) (q (q (q (q (q (w 0x15b418785fb04f6 0x15d41ea857904de 0xf361a3857707b6 0x62c3fec3a307e1) (w 0xf542bc846f049e 0xd1c2bb83db0aea 0x20961698186902f 0xe360d083f1071a)) (q (w 0x9ec18883cd08cd 0x205c118856d04de 0xf6c2ba838d0ad2 0xf742a683d50af2) (w 0x20bc14683470aee 0xe7c0ce83f084df 0x1f2c13783db0aea 0xf542bc83dd0a9a))) (q (q (w 0x15c2137c3470aee 0x6f4115428d8a6e 0x3d403f80f8868f 0x18402e865a81f3) (w 0xf360938182871b 0x1536116808b0451 0x3fa150c4270541 0x54c1d9456d8196)) (q (w 0x205e08c81768f97 0xe5a418c3990705 0x7400748358d96 0x21c007483b810e) (w 0x21060df840a907f 0x792421c1650d79 0x54c2eb48458262 0x176417584ec908f)))) (q (q (q (w 0x161a424c191031e 0x5741e24847908e 0x213614e83949097 0xd7a427c65d04a1) (w 0x54c10b4851857e 0x21560c8817490a7 0x149a42bc1e90c41 0x4742ea48598e46)) (q (w 0x1dec09c84fe90b7 0x274360485d8722 0x217e14a868e8d83 0x1ea21f5c3a907d5) (w 0x104c15748618826 0x216e42d8570855f 0xc8a431c481049d 0x111a432c0a7085e))) (q (q (w 0xfc3e24867827e 0x8b42a681850306 0x21a617b83f88f8b 0x11a423283150835) (w 0x21b6144802690d7 0xe42437c371072d 0x4e40c1487186e2 0x9f41cb4873827e)) (q (w 0x1bd637a841a90eb 0x21de09f81390301 0x21e62c383550a3d 0x8aa43dc3cb07d9) (w 0x104c232487d8386 0x30c35f80be90ff 0x220615f83d28d7f 0x3bc07982c100a1))))) (q (q (q (q (w 0x3ce0ab83c481df 0x101a160c15710e5 0x119a441c347011a 0x17a442c4651102) (w 0x840c3405f824a 0x222641f8887803a 0xd7a445c1e503c2 0xaee18a87e10576)) (q (w 0x94218ac13d088d 0x51c1f6435f8906 0x61c0208160911b 0x4fc09c8873111f) (w 0x224e11f82549123 0xaee23282bb08d1 0x1ef244ac39f07d9 0x120c23b47bd88b6))) (q (q (w 0x22661058892912f 0x1e4a44dc2f707f5 0xbbc13d489d8906 0xa7414a8608913f) (w 0x228e1d383909143 0x61a452c3d908ed 0x372453c3910286 0x8040f048a9808e)) (q (w 0x1ace35985589157 0x1432456c2010899 0x1772457c32f0666 0x22c645785190662) (w 0xcde2e283370a15 0x144a458c8b10ba2 0x60a459c5d70662 0x66412a40418082)))) (q (q (q (w 0x78404381c4916b 0x22e609188b783ca 0x61a45dc12303c9 0x4f40c340418082) (w 0x113445848bd8286 0x49c1b948bf8652 0x8b40aa883e9183 0xf402948c38456)) (q (w 0x12c402c848a807b 0x9d413c833e918b 0xdde1368376918f 0x1d62227c26b089d) (w 0x22bc19b47598216 0x22be17383ea866f 0x1f2a410c4271041 0x11ec3d147cb88b2))) (q (q (w 0x232623d83668f47 0x20d2465c47d0f5d 0x1405848358846 0x6f444140af815e) (w 0x1f2e1ee87ca8163 0x133242ac3d910a9 0x120431044cd884a 0x1fee09787fa9107)) (q (w 0x60a00cc019023d 0x740f2411f911e 0x233e1d5844c919b 0x102a468c4130629) (w 0x20ec0f048d3811a 0x235639087a89077 0xefc46bc04902b9 0x19fc46b87e891b3))))))) (q (q (q (q (q (q (w 0x236e09b88b691af 0xd3246ec39f088d 0xa842e248df85ee 0x48c0f048e18bb6) (w 0x2396091804091c7 0x60a029c2c300a5 0x21411548e78246 0x1bae0d286ea91d3)) (q (w 0x952475c0230159 0x1244251417b82f6 0x128e10588b48923 0xdd2476c09d0541) (w 0x6e411448ef8256 0x1fd401081e291e3 0xa0420d48f38372 0x1122140c88510d6))) (q (q (w 0x113220dc419061e 0x68c08648f5875e 0x23e61d7827a91ef 0x1132466c01f1199) (w 0xb5214dc29b0532 0x4bc0c44287850e 0x23f604281e291f7 0x23f411348ff845e)) (q (w 0x207c1fb4227836e 0x23f609881e0903f 0xfc2480c1371125 0x217438447478e8e) (w 0x22ea384c39f0ef6 0xf742f3485d8406 0x15c0bb490387be 0x111c22f8738920b)))) (q (q (q (w 0x111a3b8c7710756 0x116410d49078826 0x1ae622a86b89213 0x142a485c23f0451) (w 0xd92486c0a70132 0xd54329490f88f6 0x5840c249118992 0x147a00fc003003e)) (q (w 0x26c2b749138196 0x11da486c90d0a02 0x15c36a491588f6 0x245e02b856c8dab) (w 0xccc1fe49198a3e 0x15f408e85ec9237 0xf740a985fe923b 0x247e17583f08bff))) (q (q (w 0x2486005800d01b9 0x210a491c0a703ad 0x210e0bb81730066 0x762492c12903c9) (w 0x14a203bc0770366 0x15c08049278ada 0x1c3e17b870e9253 0x9ea495c6d30c7d)) (q (w 0x10bc2e7492d899e 0x64c2d144298852 0x50403741938dfa 0x67c12c414180e6) (w 0x22d60fe88b48dfb 0x1732497c1b9080d 0xb2425683f1073a 0xe6409c8395022e))))) (q (q (q (q (w 0x103421c843d0c56 0xd3c1a9835108ce 0x171c2d4847d03d2 0x9441b1818b0a82) (w 0x11f40f48231046a 0x2d419b85c5049a 0x1cb423e81e903ea 0x7dc12541f581a6)) (q (w 0x61a19bc46d0466 0x120c3794125824a 0x3fa21ec5c5073b 0x2072315c0d300ae) (w 0x93240ec455046a 0x1342498c1f70466 0xcd40e4840f1002 0x726126843b086e))) (q (q (w 0x1e0a19ac3f3116d 0x50c320440f8266 0x5d400981128f07 0x7b4247401382e6) (w 0x24ce06b864a8227 0x9ea49ac0d70455 0x126c0094937852e 0x7a444140138912)) (q (w 0x10741b885ce9273 0xe0a49dc5d10c5e 0x661cd83810032 0xe060fb84890936) (w 0x6541c0839b0391 0x19c1c441958322 0xe0609388a28393 0xa9c1e1449b86e2)))) (q (q (q (w 0x173c0da86ec9147 0x102c3cd82fc927b 0x86c02a8564927f 0x1540c3456581fe) (w 0x41e08387689283 0x41a3b4c88f0799 0x1c7410c41078332 0x250e0518484911f)) (q (w 0x180a4a2c63708ed 0x21c42e44947921a 0x17341ea83d70b96 0x25260ce8143026e) (w 0x65c48383ab0b99 0x93412781e90cba 0xe8c43d494b8b32 0xf6c09385c8929b))) (q (q (w 0x253e1e585cb023e 0x25460c382d3072d 0x172c2e4812706e2 0x254e2e683d507ae) (w 0x20124aac18b0739 0x112443f8467057e 0x9440f4865d0826 0x16ac0c5895512af)) (q (w 0x252a4aac5990906 0x252e2cc84830462 0x9ec1d686d307e1 0x11a44acc41707a2) (w 0x3024adc5ab08ce 0xbc44884090f4e 0x11741e5811f1182 0x1f8407586af0fce)))))) (q (q (q (q (q (w 0x252c2d5895b06b6 0x171408284eb12aa 0x17340cb895681d7 0x13ac241894b01d6) (w 0x16642d581050b8a 0x118c20b86d281d7 0x253c1f787e70fc2 0x10264a489530b56)) (q (w 0x47a3d3c9550b89 0x241c402813d079e 0x15924a4c20f0e22 0x1614118845b01a6) (w 0x244059494b8f4e 0xbc00f80c3018a 0x9ec08f88910d5e 0x11a420b83d10796))) (q (q (w 0x1d1a00fc5ab08ce 0xf2c241811f027a 0xd3c3f087e70b8a 0xa5a00fc5ab003e) (w 0x1c142e4812706e2 0xbe2d583cf04f6 0xbc3a3c7b90b95 0x104c2e88637082e)) (q (w 0x16142e68469081a 0x119c209865d08ce 0xbe2cc85cd0902 0x1664240887f1289) (w 0x11744a489448f73 0x1204017845b0f72 0x1e9c4a5801f0b9a 0x16142d580eb0812)))) (q (q (q (w 0x218c2e6401f8b32 0x149c2cc8237033a 0xbe0c58585003e 0x8dc075c45b0ac9) (w 0x16142cc85270192 0x161200fc01f005e 0x47a017c90d0c06 0x7c0174409827a)) (q (w 0xbe23e8476803f 0xe42182c30506f9 0xca41b6445d8286 0x17223d3c4eb0acb) (w 0x201422647b987b6 0x83c1e888638756 0x6d400f85ce928b 0x7e2b78585035a))) (q (q (w 0x872376c45b0dd9 0x27c05184850066 0x34c22d80fd01fe 0x15042e385a90912) (w 0x15bc37682350466 0x7e2c2801f0b32 0xce22a81b5111d 0x2242051c41308cd)) (q (w 0x251a447c14710f6 0x252600f8585020e 0x3ae2c280c901d5 0x15bc10487870a15) (w 0x16144a485270192 0x1c123c3c01f04aa 0x3aa382c40d08f2 0x25243c385270462))))) (q (q (q (q (w 0x241a00fc01f0332 0xf7c23b40eb874e 0x1f2a4a4c42d0f0f 0x1f6c384494b86d2) (w 0x862304c3710c12 0x75a03bc1b300ee 0x73c08041b3921a 0x1c260da8216839f)) (q (w 0x247a4a7c1a9123d 0x250a4a9c5cd0d06 0xda4157409f813e 0x104c22383990706) (w 0x15bc21683df023a 0x255643d85cc9287 0x15bc2e284831291 0x7c2ab858508b6))) (q (q (w 0xf2c46b49578b32 0xf742e685cb11af 0x256e00f855707b2 0x25762e284830499) (w 0x85c10d80d5035d 0x16a4125818d02d2 0x120c2c285410b8e 0x155c2b7811b0b8a)) (q (w 0x5a412540d5803e 0x166432e895c8237 0x64444a85cc82d3 0xecc0b983c70316) (w 0xda41b885cb02a6 0x19fa125c5c9055e 0x53440285cb079e 0x85c337850b10a6)))) (q (q (q (w 0x3540f481ef039a 0x256c125856f0b56 0x161400f85570b92 0x73620c86d281ab) (w 0xf2c39b824b89be 0xf642e686830767 0xfea33fc5c90b56 0x134414183f7060a)) (q (w 0x7ac244848f092a 0xc1408d81d2860b 0x6d44298217029e 0x171c06a85cf0852) (w 0x155c2b785850a82 0x10c42e28483003e 0x46e1b882ae81ab 0x116422a85cb0b9e))) (q (q (w 0x255c2e4816901aa 0x6ba06ac5990b0a 0x84c0bc801100b2 0xf7c08e84d703ae) (w 0xe844954169846a 0xf2c234835b0fc2 0xf641ee85cd0b96 0x172423b83058b56)) (q (w 0x15042e385a902d2 0x120c00f85570ade 0x8dc29382310b8a 0x17442cc858501aa) (w 0x161422d865d0c6e 0xe8644e850a82d3 0x17342228191100a 0xdcc1c183cb0732))))))))) (q (q (q (q (q (q (q (q (w 0xd6c1ae87a906d2 0x16ac209887f0146 0xf7c216837f0b8a 0xc1c1a44445823a) (w 0x104403c83f906fa 0x13440a882150022 0x45c247817302ee 0x6d436d81d90492)) (q (w 0xf7c08e84450b9e 0x15042e385a9085a 0x149c11982350462 0x172a10ac431046e) (w 0x1ea41b483710f96 0x21fc05183c706b6 0x172a124c5c90826 0x11dc183c3dd0cfe))) (q (q (w 0x120c10a82490852 0x8dc29382310b8a 0x166406a816908b6 0x7c2ab856f0b0a) (w 0x954121871c81ab 0x62c07d81d703d2 0x86c0b4c17302f2 0x255210ac11d07be)) (q (w 0xe140c583990736 0xf7c008801702ee 0x5dc0c5887a86fb 0xe641cd80150b9a) (w 0x131408a8383070e 0x6bc1be81d70226 0x172c10a8151029e 0xf7c2a085c70b52)))) (q (q (q (w 0x5a44844015823a 0xdf435e411382a6 0x7640a8814f03da 0x171c2d4821703a6) (w 0x520b4c11d0a82 0x44c2e58169036a 0x561ef811d00ee 0x173c01982430609)) (q (w 0x155c2b7858512b6 0x172423b80d5003e 0x155c2b78585002a 0x11ec31b80d5003e) (w 0x161422d85c50ba2 0x24f41058942802b 0xe9c27440338ade 0x44e20985c900ef))) (q (q (w 0x9dc13c87210951 0x354019811282d3 0x542c2801f0aae 0xcc21484768067) (w 0x7c2ab83d90ade 0x541f485cd08fe 0x1042019c5c501aa 0x241a089c05b00b2)) (q (w 0x172408e820b1062 0x173c157811b06d2 0x11c422c84550b96 0xfa42e683d90066) (w 0x155c2b78585002a 0x174200ac0d5003e 0x23c0df4033922a 0x85623f847683db))))) (q (q (q (q (w 0xf7c01983e90b9a 0x7c2ab856f085a 0x21aa182c0d50b8a 0x256c2e685cb0796) (w 0x7c2ab83d907ba 0x172401980150462 0xce2e28637060a 0xdf643f88810145)) (q (w 0xfa400a82310236 0xc142e4803301aa 0xc141838214802b 0xfa42e6801f0aae) (w 0x7e2e280d50066 0x15bc00f80150851 0xfba00ac58508b6 0x105c49b401f8796))) (q (q (w 0x8c435c403386e2 0x85644b85c481ab 0x93a182c2ed113d 0x25c30143838906) (w 0x16141eb85c9108a 0x1044444385802a 0xe1e098884503c2 0x1f42222c19d111d)) (q (w 0x222a24ac5cf083a 0x135e09184d18082 0x5422285ab033a 0x120c366467f8b9a) (w 0xfbc3f382ba8d07 0x1b3610280148d7b 0x21ea36dc7c103c5 0x1aa423b47218756)))) (q (q (q (w 0x1e740dd82fc8fa3 0x101433788818806 0x80c28548898826 0x7d600a858503ea) (w 0x120c317860b0b09 0x7d42e8488f8b8a 0x227620e85ce83eb 0xc7244fc0a90c95)) (q (w 0x161422c831d8906 0x7d42cc490987aa 0x207424e801883eb 0x93c0fb8235091a) (w 0x15042e3889704a2 0x120c00a81cb0b0a 0x24c440040198762 0x11540ca8115098a))) (q (q (w 0x17243178019063a 0x72c2c285410b8e 0xec42e880150906 0x173c22a82148033) (w 0xe1c3c183711276 0x16142d583850032 0x6600a85570b8a 0xdb208ac9090b89)) (q (w 0x66c27582510866 0x16ac1c3818b0e8e 0xf542e884830b0a 0x172c08a80150b96) (w 0x17142cc81f50032 0x225a00cc5570cfe 0x50c4834115870a 0x1aa422a8114832b)))))) (q (q (q (q (q (w 0x17242c281950b9e 0x28c14e87e0822b 0x61a0fac66f120e 0x48c44543858246) (w 0x10e1c285ab0086 0x10ce209831509a1 0x16ac08a804306ea 0x22da021c6cd002a)) (q (w 0x1b3402181310936 0x173a021c0150b8a 0x16140ca81158f1a 0x5222ac5c907aa) (w 0x16ac22a84331172 0x66c3d34433802a 0x4c41c388b70cde 0x10c2e586cd0866))) (q (q (w 0x16ac2ab867f0032 0x16642e28483002a 0x10e0f486828033 0x10e021814710f5) (w 0x1732219c1470ef9 0x7a402184558c42 0x1662021c5c50906 0xd3c487448d887a)) (q (w 0x18fc16b848d08d2 0x62c1e585c50286 0x13ac0c7848c893b 0x1b7420b827b05da) (w 0x1f9c15d82450fc2 0x17442d5849d003e 0xbb600c83cb0b32 0xbb41ba88d90db1)))) (q (q (q (w 0xbb61e5801902ce 0x12362d587e110b1 0x236a177c2ef0de1 0x59c46b80150086) (w 0x63c17584ea8087 0x7c3f382bb087a 0x16ac1e582ed0086 0x10f2021c5990032)) (q (w 0xf6444742ed8322 0x642cc80430b9a 0x119c1e78032887b 0x8dc29387e108d2) (w 0x4ac14b824f0462 0x64424185850b56 0x12542e6801506e2 0x10c2e683d9087a))) (q (q (w 0x16642e284830b0a 0x1712019c5d10032 0xf742c28459063a 0x116410a40438b96) (w 0xdea10ac3dd0b0a 0xc763e583b50566 0xcdc1c182350025 0x72c2a085c7042a)) (q (w 0x54c1ee85d10b8a 0x85600a837f0b0a 0xfb41c883c71295 0x161419bc3a30256) (w 0x172c10a818b002a 0xf7400942158086 0x8cc11a819102a6 0x1734241837f0c7a))))) (q (q (q (q (w 0x15042c280150396 0x172c02182150b8e 0x642e285990066 0x120c379887e8027) (w 0x120c2c281150796 0x62c39040338b92 0xce2e483df0066 0x10e2d5820503e9)) (q (w 0x8c411b85270fa2 0x11641ef8015049e 0x1fdc44442158b0a 0x131c1bd443d802a) (w 0x1f2c1da848f0566 0x173c1b588530362 0xf8c2a085c7087a 0x16140a9845907be))) (q (q (w 0xc720d8c215031a 0x10c26385cf06d6 0x8dc1198527091e 0x8540c681b10462) (w 0x172c1b9845902a6 0x171c2e483df0066 0x120c00a85850a82 0x16ac369403387c6)) (q (w 0xf2c31f84df0832 0x10e019839f0b56 0x1614127818b066d 0x1dfa0d8c5cb002a) (w 0x149c124821586ee 0x6c41188249846e 0x1614019837f0086 0xce00a85c50906)))) (q (q (q (w 0x4c01982ed0b99 0x452021c0190b32 0xe0c11b852703ea 0x120c2c285ab040a) (w 0xf642e480150b8a 0x6c601985cd0322 0x204c159c2950729 0x11a424683a50256)) (q (w 0xcfa176c585002a 0x1064402812b0566 0x8142d58447089a 0x9ec3f086f88567) (w 0xbb41e782b3074a 0x16ac12782370a4e 0x171424180150b0a 0xbb60c883828567))) (q (q (w 0x64402182b30361 0x166400980330b9a 0x6441ce40438032 0x104c0b487a88363) (w 0x16ac2e48373022a 0xbb208ac5cd07b2 0x6c408a837f0492 0x120c00a80330b9a)) (q (w 0x4c02185850b8a 0x1f8a009c5990032 0x44c3b3401985de 0x10e1ef83068067) (w 0x45631686a30bcd 0x5a621084270bf1 0x1b5a0d8c34110c9 0x15c3db4249831e))))))) (q (q (q (q (q (q (w 0x53408c81708567 0x31c04b822d03ca 0x93c07f81010462 0x1342176c18f02e3) (w 0xbb2177c007025e 0x5543f842ed80ae 0xc761d1891e860f 0xcde29a87990af9)) (q (w 0x1f021bdc1b90db5 0xeac2bc439d818e 0x97c1318326876b 0x5ac0c381c6887b) (w 0x5ae0c580550232 0x17f2246c18f049d 0x1e7c1d5811502ae 0x1256137848f889a))) (q (q (w 0xc6e1b1831b01f9 0x12fa11dc4910475 0x10ac21385eb0f56 0x127603286e68923) (w 0x131621784270af5 0x1e42263c7510a39 0x66c02f44df885e 0x18b63ff844880bf)) (q (w 0x62218dc0cb0635 0x1e64294467f80ce 0x1a8e3cc85308d07 0x1e643db805709b5) (w 0xd8c19784f88d9b 0x1be63a585348de3 0x1252390c6830ae1 0x15c0c781750f6e)))) (q (q (q (w 0xe9c1ca4495829a 0x1d9e19782a08e8f 0x7523bec5a70b4a 0x8aa3c1c0a703e2) (w 0x15d2076c0ed01ca 0x1c923c6c42f0856 0xa7419f472583de 0x1e462248447061e)) (q (w 0x1e9e1d583a70bf9 0xbac1d581a707e1 0x1b3c2ae85008f97 0x1b3c38185048abb) (w 0xe160cd83848d9f 0x1c0e0918777030d 0x70a304c39f0c11 0x90406b80e50146))) (q (q (w 0x1f4643484f68eef 0x123c24a83c909c1 0x2412247c1c7041e 0x15ec27b811d0df6) (w 0x113433785eb0756 0x11cc229820f0f3e 0x142247c1c7091e 0x2440af80f7079e)) (q (w 0x28c23481c30012 0x123e247822c80a3 0x12561948241020a 0x70c04080870181) (w 0x83c388866f0832 0xacc27247e3805a 0x1254400c5690fe3 0x12560e381050eee))))) (q (q (q (q (w 0xca424a87e30221 0x15ec08d8576892b 0x1ddc3a88536903b 0x9042474853818e) (w 0x3443081c2891f 0xce402887e104da 0x414116848f0676 0x1d9423440518482)) (q (w 0x28c428887e891f 0x57c1e7848e8ecb 0x34004880510a3 0x1f8c19c87650386) (w 0xf3c4514859845a 0x9b41b988051113 0x104c48387a9074e 0xf641e4488b8672))) (q (q (w 0x14fc299853108a6 0x1f2c445836306aa 0x216410f87e3017a 0x125442980510222) (w 0x4143f84051838e 0x1fc63cc8520892b 0x14424ac569092a 0xacc2764051838e)) (q (w 0x1a0c2b8810510a7 0x71c02886838ae2 0x304003865680a3 0x11341d7814904f6) (w 0x1a416a4859841e 0x2014178800704ce 0xf3c1dd88590676 0x38420c815f0796)))) (q (q (q (w 0x8a4339846908ce 0x90408280ed0456 0xb410780c080d3 0xc6618c834881c3) (w 0x36c042807f01c1 0xca403fc22b0ce6 0x114c22b85f08777 0x17f41e0847710b3)) (q (w 0x1c443cf845f06ea 0x208a447c2230f96 0x302411c3bf04d2 0xc00480b3012a) (w 0xdd41d7882302be 0x1e7c226841908be 0x8bc016820f0e22 0xca41dd8819111e))) (q (q (w 0xeee22988a48183 0x1312451c7f10ad1 0x30619480c11032 0x201442887510ae1) (w 0x34063822900fe 0x1fe115867301b6 0xd9c13d82d70589 0x57c00580490076)) (q (w 0x117c1ba83af1046 0x1e7c226841908c2 0x223c117820f0e22 0x30403f87211032) (w 0x1fe02880690222 0xe9c402878506e5 0xb1633e890704da 0x155429983bb0a61)))))) (q (q (q (q (q (w 0x12540e387cb058a 0x1fc39080bd038e 0x14403481110182 0x1fc217828c80ff) (w 0x14403481110182 0x21643f984be80a3 0x1e9c23b807f88a6 0x6e412086ad0ede)) (q (w 0xca4146c207089a 0x166c17684ec858b 0xb16162805085db 0x10ac21388130bd5) (w 0x1440dc8329058a 0xd9c16f87d0858b 0xeec48284f48777 0xeee0e381930bfa))) (q (q (w 0xeec230c61d07e1 0x4dc03f8447081a 0x4643f58129027a 0x1ab414680b903ca) (w 0x6b40828241040e 0x1fcc10a428d8372 0x10ac21384910bd6 0x6e41ddc2070d5a)) (q (w 0x71c14682ec8923 0x12441628105040e 0x19c2146c0510482 0xb160f181e10172) (w 0xa360288207051a 0x12fc411800b0ee5 0xdd423b845310b2 0x1dbc40983af0f4e)))) (q (q (q (w 0x106422681b90d5a 0xbb610383290892 0xd8c1aa88690a65 0xa8425f449190b2) (w 0x208c1e7827b0016 0xebc2488375012e 0x1ab43b7881301c2 0x103422681b9035a)) (q (w 0x81c22484190102 0x2c488836281c3 0x124441183cf100a 0x4a41ba8315081a) (w 0x6e40d686ad0fd6 0x79407083390676 0x38607080b9040e 0x6e42ed81ad0c59))) (q (q (w 0x194c154828a8923 0x7942d787eb0252 0x124419d880505ca 0x15b402a80fd012e) (w 0x176c34e82f708a6 0xbb407085af0a52 0xa3408882070d5a 0xc6a070c0510372)) (q (w 0x109c2ed853306aa 0x1440dc828d01c2 0x1460288207058a 0x15c2070c4831001) (w 0x38608280e110a6 0x1f8413d83d108d1 0x112422684190752 0x1f84369851a851b))))) (q (q (q (q (w 0xa3419d8339100a 0x11fc2d185970553 0x1762248c2070906 0x16bc2cd84810552) (w 0x90407082070922 0x11fc3e585a281c3 0x1f2c2ec42a98906 0xaa42cd84810923)) (q (w 0x71c02880e10222 0x3860f4860080a3 0x8b2154c20702e1 0x15c0c787770ab6) (w 0x15c15482410086 0x71c08284eb031e 0x27c33542a98906 0x15b418082b100b2))) (q (q (w 0xd8c14883490696 0x32c1aa80fd06ca 0xa9c10f83c2813f 0xce44028765079e) (w 0x115c2e785cb0cde 0x16a404f85ab08a6 0x149c2e285410b8e 0x2f43f142a78ade)) (q (w 0x2f62e28483054e 0xc04158805b1189 0xd241a5856d05f6 0xd541b283630522) (w 0x173c153c4530196 0x149c08880bd0372 0x171c2d481c70552 0x17142cc84830a82)))) (q (q (q (w 0x1e2c33740bd80a2 0x171c2d482a70b9e 0x83c1aa81c70a82 0x1a62e280690a4e) (w 0x2f403482070589 0x1442e285990906 0x1a63c185ec80a3 0xf2c3f482c71195)) (q (w 0x13e427a84f303e2 0xf7c1ee80691252 0x13da034c0a707b2 0x1a449484f90ece) (w 0xa5a034c0a708ee 0xdc432d8823025a 0x3941ad886b068e 0x15dc1e587f308d2))) (q (q (w 0xf7c1ee85790aea 0x1a423b824107b2 0x18d40d68687038e 0x1e0c15984f880d3) (w 0x1b4c3f287e6817b 0x119423484170fc2 0x1c1b685790796 0x15dc0de87f30cb6)) (q (w 0x2f427086610af6 0x71c034845308ae 0x20041208635035a 0x1a60288105038e) (w 0x1e0c05ec7990a69 0x45a072c635035a 0x188412781f70472 0x198429b41178322)))))))) (q (q (q (q (q (q (q (w 0x39634380e5025b 0x228a11cc7990ad1 0x1a6028806901ca 0x3860c780e102e1) (w 0x3962fb83cb0be5 0x13e4070c05701c1 0x13d41e584f2852f 0xf641ee80e10553)) (q (w 0x11dc3b7807e858b 0x21ac0b481c7058a 0xf2c2d042fb8482 0xd6e1ec83dd0b46) (w 0xd8c1a786e507f1 0x169419782f708a6 0x90417d81690b4e 0x12e417042fb820a))) (q (q (w 0xa4c2568493022e 0xd64233840d086a 0xd8c1b3834f06ae 0xd5e15583c2822f) (w 0x3a1acc7530a5d 0xf0c13682ab0ede 0xa9c2fc43c18782 0x17042f2854b0a6a)) (q (w 0x16d42a282a68927 0x12562f8852f0bbe 0xaac16a827d1041 0x244416b80550a66) (w 0xd8c1b3817106aa 0x12b63a9853282e3 0x5c41aa81910a61 0xf2c101876f06c6)))) (q (q (q (w 0x6e4249832f036e 0xa3c1b5883882e3 0x14cc17b882107f6 0xd4c1a885230a56) (w 0x12541b1836706aa 0x87c1e0449590b2 0xcbc24a817110d6 0x6dc0d681c70926)) (q (w 0x16921e0c1b902d2 0x14f42ca8521054e 0xbec0e383c10b3a 0x6b403481b9036e) (w 0xdb2034c0510d0e 0xa2441a42fb865e 0x17dc26080a703e2 0xf641ad85fd0af2))) (q (q (w 0x39422987348783 0xdb42fa44b98bf2 0xb7c2bc452b89ee 0xcbc36b836709c2) (w 0x168a25cc6350972 0xbee2d384e505f6 0x64c49f83c10972 0x57c1d883cb0772)) (q (w 0x8ac114867301ae 0x414076824108d2 0xbac4654193838e 0xd6619783588783) (w 0xf2c25cc6a30af1 0xf741ec83590a8b 0x1fa4167874486b3 0x7c429b42cf86e2))))) (q (q (q (q (w 0xcdc19783591196 0x71c1ec84b905d6 0x29c167877c86b3 0x15a41ad859f0b42) (w 0x71c1ef83dd06b2 0x1b5c0b58100859f 0x12e60f8862082d7 0x115c25c85450a5d)) (q (w 0x14dc31a879908ee 0x12e42984545865e 0x14dc0f887990782 0x71c19b832f0a8a) (w 0x44416788a3066f 0x1a402886870326 0xb3e09583728327 0x14aa1abc15b06ad))) (q (q (w 0xa5c19782c50f7e 0xee449f82fb02d2 0x11a406b815f0796 0x90411582290ce6) (w 0x3b60e3810501da 0x102a14bc31901f9 0x19cc06d808d0772 0x8ba162c22b0452)) (q (w 0x80c1dc81e3073a 0xb16162845f080a 0x115c14bc29706c5 0xd5424982c50be6) (w 0xb160e385350196 0x80c3b786ad0995 0xa5c22b85f306ae 0x14d41aa80cb058a)))) (q (q (q (w 0x3f41a08322858b 0xcbc21082fb86c6 0x14de3f680970633 0x7a2a2c71508c9) (w 0x1676175855b834e 0x64c07685370589 0x1a6028868700d2 0x1762076c4570bad)) (q (w 0x64e35a83d90796 0x71c08280e109d9 0xf642ce85d8858b 0x176c3df85378d6a) (w 0x1fb22dac1c70372 0x44434e85b50f82 0x166c3328683058a 0x14434381c700d2))) (q (q (w 0x166412484ea80d3 0x11561e58454858b 0x1c1a2dac2d9094d 0x115431085cd05d6) (w 0x149c04f84570b96 0x15bc32e82c5020a 0x16642a085c70b52 0x1a1c03485c50ba2)) (q (w 0x13aa162c1c700a2 0x1a1c034859901c2 0x115616281c700a2 0x149c2efc0cb0f81) (w 0x173c0dc87ed020a 0x11540828527054e 0x171c2a085c5058a 0x14434380690b52)))))) (q (q (q (q (q (w 0x69c1f64051838e 0xf3c40240698756 0xe9c3d4837304da 0x83c38889070672) (w 0x1efc27b42c58826 0x1a64a2806888ab 0x15e20b5c16b03ad 0x2ac492462d8ea2)) (q (w 0x17ba341c2070ce3 0x1762372c5f50f9a 0x56c14047158c42 0xc5c0404721845a) (w 0x1dce01f80da8ecf 0x5da3bbc2310919 0x73e0c78601039e 0x5d40fb81650475))) (q (q (w 0x18060c78601049e 0x9242e8477d8afa 0x1e162d789448f07 0x151c2f082a70be9) (w 0x14722a3c5310b72 0x205c0f245b98ada 0x69c35081e48bc3 0x1e9c22646a18406)) (q (w 0x116c14b47c1841e 0x1edc2b347cd81a6 0x180c27147d18c62 0x71c3948057014e) (w 0x1f4600987d10fcb 0xf2c39b47e980a2 0x1e6428f480185d6 0xd5426348178ace)))) (q (q (q (w 0x120c40b87cd01a6 0x20d63118586898f 0x4c26388398ae2 0x1443f48105098f) (w 0x188c31584e08fd3 0x214e0b680fe90a3 0x4c2bf86230ad1 0x1b4a3f4c0510fd2)) (q (w 0x18fc20c82c70c2a 0xe7c46e83cb0c2b 0xf742c7858b0b1a 0x1782434c3d907be) (w 0x21a42f0c101012e 0x138c0c78057040e 0x223e02881c70fd2 0x19bc19c82450ec9))) (q (q (w 0x14ec10382a70b22 0x41428f85890b02 0x1fa402881c7111e 0x23741cf8614911f) (w 0x13d427884f30552 0xf74451c62b0c2b 0x81c0e383d907be 0x5cc10983f8918b)) (q (w 0x109c17b88b70232 0x119c27b8173881a 0x116c12782310146 0x13dc20988dc8427) (w 0x11dc215842709e2 0x1f341a782130df6 0x81c0e3805708b6 0xce413687a88427))))) (q (q (q (q (w 0x2366337841303ea 0x4c46282130c61 0x84e44787e900a2 0x14c4400c8010a5d) (w 0x93a34bc2370d2e 0xf74069869710a6 0x1a5e0e383d907be 0x28c23381730a65)) (q (w 0x5ce22d824f0462 0xbac39d875b0a59 0x5cc0c581910a62 0x116c3e6834f06aa) (w 0x84c082869702e7 0x81c0288013038e 0x19ba109c88f0fd2 0x73439b473b8aca))) (q (q (w 0x64c2ec85d511ba 0x1d6e2d783d907be 0x63c2f0c0570bc1 0xfba429c20709da) (w 0x21240c885d90f0a 0x14a411b824f0316 0x71c3ad8853020a 0x84c2c387e9040e)) (q (w 0x80c45b421380a2 0x162c2c688d70256 0xf7c1ee87858b1e 0x1802429c1c707b2) (w 0x138c088805701be 0x223e2c4853b038e 0x223c082887906c5 0x4c2c9832f10a6)))) (q (q (q (w 0x214e10987e900a2 0x22da447c16d0c61 0x18ac27a48c58256 0x13c446b88c491b7) (w 0xf6446d862b09e6 0x1f3c0e383dd07be 0x71c42987e9111e 0xe8c31f47e980a2)) (q (w 0xcbc2aa48db85d6 0x123a2aac5f70a62 0x14bc197848f8796 0x93c11882370a6a) (w 0x71c1ee83d90aaa 0x214c3f48105111e 0x1440e380130426 0x1fa631584f88aab))) (q (q (w 0x14d2484c45b0f42 0x116c3e683550f42 0x214c2aa8909020a 0x84c0288013038e) (w 0x214e31584ec8aab 0x14a2487c587038e 0x161c48781050e46 0x212400f472380a2)) (q (w 0x1ad42ec87230316 0x116c23b81c707b2 0x1442aa86650b0e 0x16bc03442138426) (w 0x193c0e388530aab 0x12042ec868700a2 0x1392109c2130906 0xd543e6464f8c56))))))) (q (q (q (q (q (q (w 0x193c08285210e47 0x15fc2cd8013038e 0x193a082c0510426 0x1442bf81c70f96) (w 0x84c2cd847f0b46 0x22da028c1050d0e 0x7a40f2410591de 0x5de0bb82510232)) (q (w 0x70c26a80070c11 0x1fcc11580ef0122 0x13cc3a880c70482 0x15c27584f509e2) (w 0xf741ef83d90e52 0xe7c22640ef838e 0x71c3db80428427 0x10c13787c08087))) (q (q (w 0x19cc1bc404381de 0x3be0dc88f3127e 0x1ac43f987ab0981 0x1852279c6ad0bfa) (w 0xf74021820701c2 0x71c02883d907be 0x53415b40438906 0x23620bac0c702ea)) (q (w 0x63c0ba42b78482 0x13da304c05701fe 0x225a30ac45311b2 0x182427584e1085e) (w 0x83c30a464f838e 0x9040e386090c9e 0x193e0c783828c13 0x1ffa429c48301c1)))) (q (q (q (w 0xd3c0f18467035a 0xbdc07e8297012e 0x18541dd84768fff 0x13ac10386ad01de) (w 0x10c30488530482 0x15da021c483038e 0x1edc3308579091e 0x15c1ee83d90906)) (q (w 0x123c3c1856e891f 0x123e24187770906 0xd3c12082a908d1 0x13ac27c832f06c6) (w 0xf64241848f0c13 0x214c0e3448f87ba 0x10c429848e8c2b 0xf641ee8609038e))) (q (q (w 0x123e0218483038e 0x73e02b8483039d 0x73c2b985390ef9 0x15c06f82110906) (w 0x115c25c82a8839f 0x7c412084770a8a 0x13ac27084f9065e 0x73e2418637039e)) (q (w 0x1152154c1c710a6 0x90410186ad01de 0xaa427584f90842 0x71c021848f039e) (w 0xacc2dc40438906 0x73e02181c700ae 0x73c154c6cd09c1 0x149a0e7c043038e))))) (q (q (q (q (w 0x73c159c4eb122e 0x202a0e7c043038e 0x1f7c49744558906 0x13dc247c4130cde) (w 0x139c10386ad054e 0xd5437884ef09ba 0x71c30a84eb09b6 0x10e02181cf0906)) (q (w 0x120c1b183290f81 0x9b4133838e839f 0x1ac419d83cf04f6 0x1f2c3d387c10bfa) (w 0x90423484670832 0x18820e7c1cf069e 0x7a449144dd8906 0x13be42b88d889cf))) (q (q (w 0x1d440ec807b1085 0x7ac0c88483049e 0xca43cf407b89ba 0x7ae15b85e283b3) (w 0x15222a2c2b70b79 0x7ac2a2807b056e 0x137444b81e908a6 0x33c2da41eb823a)) (q (w 0xcac196829706ca 0xcae10788d8856f 0x114c2bd84dd8482 0x15ac29c8573056e) (w 0x120c0f582b786c6 0x3f20f5c05900b6 0x7ac44b85458686 0x120c15b41eb8202)))) (q (q (q (w 0x12c4196883c856f 0x122c15b835306a2 0x294050848300b2 0x29c2b585390ae6) (w 0xadc0ba80fe856f 0x208a0bac19103d6 0x17d41d484190796 0x113422483750be2)) (q (w 0x115c273824111b2 0x120c44b878b08a6 0x225c1a1875083d7 0x7ae1bf811d03d6) (w 0x5d40f587cb0af1 0x7ae3cf85ea82eb 0xca415bc54506c5 0x115c229881c865b))) (q (q (w 0x139e0e788968753 0xcb4120832b03d5 0x5d424184e708a6 0x11da0f5c1c7039e) (w 0x7ac05385750752 0x73c24181c702ea 0x71c12084ee82eb 0x73e0ba84c50906)) (q (w 0x7ae1a7853f0145 0x10bc3e581cf0af1 0xf6444b417582ea 0x114c26e85ce839f) (w 0x73c3e585cc8657 0x13c03741cf8656 0xb43cf880505ca 0x73c2d5842d0b92)))))) (q (q (q (q (w 0xcae02a856f038e 0xcb62e681a712a5 0x64408081d104a1 0xcac0e7842d065a) (w 0x120c0e381750ade 0xf643e586a282eb 0xce43b241cf838e 0x1f8c06041d18cde)) (q (w 0xd0c1b180c18652 0x73c24188970ea2 0xd54060836e839f 0x30624181cf0a3a) (w 0x131428e81eb0635 0x200429641cf885e 0x73c06041eb8a62 0x10c02881750906))) (q (q (w 0x104c40a87108183 0x16a424182a70b9e 0x149c1aa85410b8e 0x71c02881750182) (w 0x90400c40c18086 0x17dc2f685f30796 0x5b41af81f10dbe 0x71c1ec83df07ba)) (q (w 0x1ee053807a8033 0xb4164814300e9 0x24741b883970722 0x17942a5807b0232) (w 0x12e42f985f90b82 0x120c44b845708a6 0x17ca03ac05b00aa 0xbac44b84570ab6)))) (q (q (q (w 0x1d603a832f0bee 0x29c07e81b106c5 0x120c0e3801900ea 0x28419140198f6e) (w 0xa4c25882f50916 0xd44233840d086a 0xd8c1b3834f06a6 0x16c02c824100eb)) (q (w 0x14e42b98483038e 0x34403a407b8ad6 0x5d608080a501fe 0x19842be807b0482) (w 0x642b985390ad6 0x18dc021848300a2 0x120c0b540198182 0xd94158834a80f7))) (q (w 0xa1411d41b186a6 0x173448f8399049a 0x9440c58191031a 0x171c2a085d10cba) (w 0x120c0e380df0032 0x30431b80430422 0x33 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(9,12886425686),(10,12483739734),(12,475425499083051564962551701569),(15,132506923434160),(23,549505682912428097),(25,2028404388097315963414624241598479),(30,112163810410637),(32,96768768655499),(33,58035339207496225224663105),(40,105564794527897),(41,130302598029450),(47,11745239175),(52,1121528811386773649),(58,2096444293340709103995061795428574773217673222),(59,136905574113473),(61,36574359911828829730430998),(63,73146948904716231641186427),(64,116560246309013),(79,2596450516863723903036167702200349),(81,136905506914492),(87,12215058583),(88,1099011912359174291),(94,1116978477548625975),(96,616552174903362913467483562049),(106,851243555451494426),(112,6899906512672287744017),(114,1117023007769755754),(117,136905507004600),(118,15704481888),(119,8965964399369474465938),(121,1058470170803527855),(124,8117414157133615882380),(130,1089995916877168823),(131,106114617417881),(137,14942159963120948363279),(138,131957100691567),(139,17174071651047088979927546227376116794652186877968),(141,136905507037415),(143,1053944579198673062),(144,1468229558448218118),(146,96768768458887),(150,9150404801462616727606),(160,936836693155233932),(180,136355683164247),(181,38690090871194465218256918),(184,22655918336831520433207202109891052003339849441327),(185,22746693450743871321126236561321191124139434795055),(186,255913610026942029296272191824777193996302),(187,453131393819546643773136429070),(189,7121289990348647784615),(201,1067448776648294447),(202,136905506619569),(215,2028404386284037923462672724082694),(216,576527829022908442),(217,6715299454848581689382),(227,1425454),(228,8633913992245169700999),(230,1121531013564604610),(232,9187573026783250055321),(236,136904701059161),(245,75261388308245189239816220),(246,116010960470195),(250,9187573030082053603485),(253,74957828291419568188260376),(262,1121523865061171353),(265,1121528813870317752),(266,1121529363827581111),(275,6936818046012461760659),(284,864791189852258333),(285,30225396254380090575831068),(292,4722911454162376318993),(293,9187564045975496040642),(302,80273610948675),(311,119309226336310),(320,1117025764602888380),(321,194620672491619),(323,936859786657513607),(325,69520909383212929630978182),(326,75264524574538378887233693),(331,4722915975356673089562),(333,136903225057464),(335,136905574113463),(336,63227824889878),(338,32039338462675541940101126),(339,316947410364156971155751976989),(340,6715317483542822641680),(342,128656552321162),(343,16712098018),(345,85771571347503),(347,576528378778812438),(349,1062964424447901884),(352,129205167136943),(354,136905507053721),(359,128658095661223),(365,8966176081197418266670),(374,5050783036198919633243806997856345),(375,828762948562706567),(380,4464621029226963206169),(381,4722897960957895172118),(382,14228807826),(383,16242073746),(386,1085484072456175761),(387,846779546028187787),(394,136905573728423),(396,576527279267176470),(398,132506654736529),(410,837770698042949747),(411,41209759698730543792444786078856699969),(419,1094478076094660755),(427,129758144192651),(428,41209759698730543792444786628612513857),(429,1067458672252682287),(431,53330676482096),(438,62128917250065),(441,15705358563),(442,16242229475),(443,16242262243),(444,124804368777350),(445,1094477526137757722),(446,1121529913986072764),(448,136904701657263),(449,53330676514864),(450,100617059180686),(451,8523269561548874842287),(452,8633913992245169733770),(453,75264635322574957228515506),(454,819735406262214710),(462,1269911),(464,5608247094854921150512),(473,9187564045425740406978),(474,1121524412534620214),(477,5050919211114693488032109070049367),(480,8892393572762777034808),(484,576527829895405623),(486,127005405601962),(496,73449401725068866288173190),(500,16712081601),(501,1121528814205796553),(510,63227824889881),(516,1053970418393022639),(519,127008761045127),(520,14942159955973048975366),(525,136904030462136),(532,16241319991),(537,127008761127095),(542,64877025058838),(546,132503634911407),(551,116009685147786),(554,517974436797407297),(558,127008761061542),(560,8892375575407167807576),(578,14351864145614343323654),(579,36876480744838482845556778),(580,1747451634491162658),(582,576496490458243089),(583,9187573026233494462610),(584,136898929360992),(585,74962329742870602922598447),(586,40213893342616941883354180076058329135),(587,3187015),(588,846779546028261515),(589,1121529913650503855),(590,11745443979),(591,132506722107585),(592,783706608773414958),(593,136902151209135),(594,80273610948643),(595,2028448957264014187361744988487686),(596,75264487762129319485833410),(597,14647165200672710262850),(598,8928926763593688162392),(599,80273610948709),(601,130307833077937),(603,576527830633791591),(604,4722911480551326539823),(606,1035908187906162790),(607,1089951383434608754),(608,1080944184179867760),(611,864793395251609665),(612,702641815480746012),(613,1116972981198831736),(614,70376462573671),(615,136904701657289),(616,7158165463547868733606),(617,1053922586415644778),(618,657604719695413264),(619,873799495061995695),(623,47832514355250),(628,136905574121665),(633,39880653429598154733880453280750764143),(639,1121523865128444088),(653,9187564037178396377293),(658,70376663924843),(661,8929305074758480306264),(667,783706057205350447),(671,6973711533054597242934),(675,73148867226472363785461807),(678,103366643761299),(679,128655075270710),(681,1062978718233125003),(682,1121528808635244640),(686,1116992773347090489),(687,70375254392861),(688,1058448728716075162),(690,119304595709969),(694,237582),(718,16175161489),(728,8633923006042299809963),(751,1237021),(752,6789226038333284933649),(765,121510599205058),(766,131956831797359),(767,481917598943272977),(768,174244678668269404202550894514179991019534),(769,483350),(770,136351925075990),(771,102816283074587),(773,70376663924795),(774,100617260687510),(775,12282380438),(776,8633918497494601515146),(777,6161744005855139651682),(779,15839617219),(780,1058448728514674830),(781,4058747597217511890986),(782,114907555831896),(783,1103512213384413211),(784,576522879072927791),(785,5838954551),(786,828762948696744083),(787,101167352135703),(788,1058449279075868826),(789,3959808017),(790,1080963973643952154),(791,16644882551),(792,483342),(793,576514084456497177),(794,136351656632407),(795,16644489335),(796,576527279267176528),(797,8965991420966902775942),(798,576522879072960559),(799,132506923630800),(800,1044962122311065775),(801,136905506832562),(802,132506923581642),(803,103914385440826),(804,102816283861146),(805,80273610948694),(806,103914385702970),(807,436884902009757713),(808,864771402066083904),(809,80273610948704),(810,837749804301860922),(811,100065961238662),(812,105565331054656),(813,819735405792378934),(814,1116998272918667321),(815,1040432131183337622),(816,136351656386614),(817,1116998272918749241),(818,16643973216),(819,1121496924475826326),(820,106114751053870),(821,14315123807345938333762),(822,136351925067834),(823,136905506881720),(824,101167351931015),(825,103366643826827),(826,1058448728581857446),(827,1062978718233223343),(828,133053792837696),(829,1085473625686343855),(830,136905506963634),(831,96218677297287),(832,136905507012824),(833,136901479833735),(834,16644964481),(835,16644571265),(836,132506654916783),(837,136351656714294),(838,136903694680241),(839,126457260597382),(840,15704998011),(841,131956831969391),(842,1040432130981970062),(843,5050780557597909287504816686768187),(844,15503745190),(845,1053905541636317280),(846,10469769243),(847,136354877939814),(848,8892267492866079768721),(850,106114617491598),(851,106115154436238),(852,16241320039),(853,1035930179346415643),(854,842274297670213779),(855,132505715417264),(856,131957100232815),(857,136351119515694),(858,128654538301536),(859,131955691233424),(860,517946946456313882),(861,1094477526070509718),(862,1085497265589026992),(863,55616491363022193669849224),(864,4464643538426188316697),(865,74960485185556819997106236),(866,117269494144196338226946082),(867,806209208243904534),(868,103912439291960),(869,752166012715458582),(870,702640712545919023),(871,1116998270905163831),(872,9150422825756194070571),(873,132505379938498),(874,4058747597217511890961),(875,576527277119430704),(876,132506923581610),(877,101167352135706),(878,134156593750236),(880,531455546046693401),(881,79171280035855),(882,73148867577753135123136622),(883,11745443982),(884,45943645788899282629476374),(885,132504104698039),(886,4027015218),(887,96218408689806),(889,103912439291952),(890,1117027414004564156),(891,134155184119995),(892,136349911810070),(893,1080959577744744497),(894,869298093920878737),(895,9039481123398356893752),(896,101167351906355),(897,100617059221646),(898,9039449596551362306104),(899,16175169744),(900,4501523500931586908202),(901,35667370430758769427669039),(902,70424282919606135317520431),(903,36876591452328369815248951),(904,16712106200),(905,684627416971264024),(906,8855013668913808867375),(907,1094477526070542490),(908,15839469781),(909,1035875196986581031),(910,85767678812187),(911,133603213631638),(912,74962330121205961467314315),(913,576514084456325149),(914,553978492321456153),(915,553996086655246361),(916,819750799357165583),(917,103366643826710),(918,5838684185),(919,1094498968359362743),(920,47832715468825),(921,66524816048184),(922,549504033309442113),(923,1121528814205984976),(924,132506990739649),(925,9187573024579461586961),(926,106115221397657),(927,6174621755),(928,15772434637),(929,67075712827451),(930,15503999174),(931,136904701427878),(932,73753441059932999191552022),(933,237590),(934,127558852591793),(935,9187577559523492823249),(936,5838921754),(937,70375254458397),(938,8966176068551893532811),(939,132506655146167),(940,12953264273),(941,9187307306703754362927),(942,136905372827856),(943,1823994135250690054),(944,102816283967515),(945,106115221422225),(947,134702188167317),(948,8634116660276386717862),(949,6825871834553210798184),(950,869297544769020057),(951,12282175623),(952,136905372475576),(953,85772310036623),(954,98531808189609219535290440),(956,127008761110663),(957,136904701657304),(959,136904701657271),(960,136905507045596),(962,460569009390564881520894197818),(963,576527830432407599),(964,8855473078960982540406),(966,126456051982423),(967,544999334170386520),(968,1121530462466408600),(969,576496490122706969),(970,101167352135815),(971,53332220182593),(972,5838921757),(973,133605831123122),(974,133605831155925),(975,136904701575321),(976,576527830633791575),(977,544988885588344857),(978,1090000317876617386),(980,134156727894228),(981,1040432681274515591),(982,128105386918038),(983,8892393607397863071800),(984,1053945679448522926),(985,1171482),(986,5838708761),(987,5838921742),(988,126451287154774),(989,896299346894184530),(990,50583038287901),(991,70376663965806),(993,134155184070813),(994,7158183480145401471146),(995,101167351095319),(996,1094503917571219669),(997,16712081553),(998,576514084792098875),(999,101713416036400),(1000,864793395251757200),(1001,4501537042520553046103),(1002,16711876821),(1003,5838675982),(1004,576527830231138391),(1005,132506923581645),(1006,10402586679),(1008,121509458231453),(1010,6863008546219310637071),(1011,132506990485680),(1012,1116971880478629935),(1013,127005942538390),(1014,100617260572822),(1015,132506923507913),(1016,864776896201097271),(1017,1058449279075721355),(1018,1094477526137757862),(1019,101713416036412),(1020,1121502422705299632),(1021,73146875099735434166681735),(1022,132506654998704),(1023,31240590317437339426811362927083970586),(1025,127558852821167),(1026,1121515617918664857),(1027,136905372819672),(1028,1089974476467519658),(1029,70376462598231),(1030,842273746773524627),(1031,127558852468871),(1032,136904768684215),(1033,136904701575351),(1034,119303521927233),(1035,837769596718735418),(1036,16712098008),(1037,1094478076094898330),(1039,616564264050608348550455377970),(1040,63227824889926),(1041,1062978719844040904),(1042,109413219557542),(1043,1062978719843827886),(1044,869298094524833937),(1045,1085496717376848066),(1046,132506722107577),(1047,16644776141),(1048,8596714223584733315110),(1049,132506990731457),(1050,102261024546871),(1051,127558852821169),(1052,102266795982935),(1053,58639691477378641496760458),(1055,873796744135131270),(1056,8966135548799832473746),(1058,1040432681274695830),(1059,1053944573828915243),(1060,941305103041044527),(1061,8670987639222433071242),(1062,1040450824424702118),(1063,74960485185556819997106224),(1064,819734302857584687),(1066,508942495175229454),(1068,16242262139),(1069,1035927976296177703),(1070,100617059246230),(1071,126458401448070),(1072,136905506963668),(1073,9187564028380759654553),(1074,48384350765111),(1075,136905574121649),(1076,9187316319400566931503),(1077,136355684122812),(1078,8523143442064859005063),(1079,1094503917571063974),(1080,1094503917638443174),(1081,12416573610),(1082,127008760971335),(1083,101716571013262),(1084,102265051127866),(1085,132506923630768),(1086,8929070911221920907410),(1087,136905507045564),(1088,9003105606939090280627),(1089,62126769504303),(1090,134156526633148),(1091,96768768532615),(1092,15772262570),(1093,9187573042726168772761),(1094,132506990354608),(1095,61026855165999),(1096,128655344214191),(1097,106115422945456),(1098,1121528814205984944),(1099,549504033108009025),(1100,136902151200944),(1101,4501537041969656291378),(1102,133049028108374),(1103,6752197464743073595478),(1104,1094503917571219657),(1105,616549755464988404509378568239),(1106,576527830432489519),(1107,1040455770481934478),(1108,111612913737874),(1109,1121502422369714342),(1110,1121523865061171383),(1111,136905372827849),(1112,16644243545),(1113,1053925882802675799),(1114,106115490046127),(1115,1089973376754573478),(1116,1089973376754573487),(1117,101167352111254),(1118,15637799054),(1119,127555698098265),(1120,128658095595687),(1121,58639839069350577686372486),(1122,1089998115900424375),(1123,14564303000),(1124,66526963761232),(1125,8892393607397393309752),(1126,101167351849095),(1127,136905372663992),(1128,136905506619559),(1129,1094498966211616915),(1130,134156727894237),(1131,8966203116541158310062),(1132,9187573026783250063513),(1133,132506923622545),(1134,1121530463808970936),(1135,549502382296875034),(1136,133047350132758),(1137,101167352135855),(1138,100617126535307),(1139,100617126535338),(1140,846779546229465235),(1141,109411608748178),(1142,517962341498150937),(1144,1094478076094898346),(1145,1094477526137757831),(1146,136903694819512),(1147,869292045667369112),(1148,1121524414548639938),(1149,824254950485901447),(1150,1040432681274720431),(1151,6899911046516069187731),(1152,106115422945447),(1153,128658296397871),(1154,495422350444249105),(1155,136905507012792),(1156,74958714054921468464554031),(1157,106115422896298),(1158,12215058455),(1161,102265050841115),(1163,3154354193),(1164,837755296490577937),(1165,66528171712537),(1167,132506721845393),(1168,13087752347),(1171,10469769230),(1172,3154296849),(1174,9187519004480321978562),(1175,1099011913835569335),(1177,6899789433930282745942),(1178,846779546229514387),(1180,101712409403439),(1183,133605830836370),(1184,96768768655375),(1186,1121528814272790681),(1187,12215058491),(1188,576527829425381423),(1190,132506923622576),(1191,132506721984657),(1192,1040455770549117094),(1196,9039999103334188859568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076578,get4 s2076578 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076578 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcda0c6c48306b1 0xf020c6c18d0906 0x27c22b85cb0796 0x197429386210b9a) (w 0x171c2a0856f0ba2 0x30400c818d0b52 0x660218483038e 0xf6412087cb09e5)) (q (w 0x24fa04fc207038e 0x3060dc88f306f2 0x90403f87ff097d 0xeec0c6c0d9018e) (w 0x81c35680d90c96 0xba43f041cf8482 0x1fc44b42858282 0x1a0c04f83bb0482))) (q (q (w 0x27e10386ad0482 0x12c02e828501e9 0x73c04f85ab0c96 0x120c12088d90d06) (w 0x8ba04fc2070d5a 0x177c3f541cf85da 0xf740f582070bfa 0x1f2c0e383df07b2)) (q (w 0x1440218019013e 0x14cc065829683d7 0x189a149c7d9050b 0x109c1b180fd05da) (w 0x14ca142c207050a 0xac644b842706aa 0xa160638483050a 0xf3c1ba88051025)))) (q (q (q (w 0x2c0238357078a 0x81c35680db008a 0xbb442c828485db 0xac42418292850b) (w 0x12b40ad81ce8527 0x21643418453097e 0x120c142829308e2 0x149a0e7c2070d5a)) (q (w 0x16a42e38541054e 0x123c0e782858b9e 0x81c356809f03d6 0x10c24181c700a2) (w 0x80c060409f8032 0x21b20e7c0d901ae 0xa40558061026a 0xa4e06c893283d7))) (q (q (w 0x39c1b382d700dd 0x18406180bf0652 0x35c0c680290156 0x636241820302d2) (w 0x73c0c6876f0525 0x5d407d82a0831b 0x1294257832f0ffe 0x5a426584bf04ba)) (q (w 0x1c84175806e81f7 0x12e120804b00ba 0x1fc02580fb0c95 0x80c3b781b9036e) (w 0x634120822b005a 0xf14140404b8906 0x7841ca822106ea 0xbac16481370286))))) (q (q (q (q (w 0xdec016806f00da 0x1740228039008e 0x80c06386ad01b6 0x10c00c809f0096) (w 0xc4c040403980a2 0x2ac3ca80c3017e 0x1d5416740298052 0x11e0dc87f5127e)) (q (w 0x97425284af054d 0x1b606084c9097e 0xcbc04b87010929 0x71c0b484930632) (w 0x5c4117406f8906 0xa14037835702b6 0x1ab4014806d008e 0x80c0258483038e))) (q (q (w 0x10c028809f0072 0x1406e40198032 0xdc435840298006 0x1740a040398bfa) (w 0x39c40280dd05ca 0xb405f80c30122 0x10e01486571242 0x10a023c7cd0ca9)) (q (w 0x11a021c7d1041e 0x11a2023c0070016 0x11c425834f07a6 0x2c006826904e2) (w 0x106447c404784da 0x2014025c44d0892 0x1543db838c80bb 0x4c02e804f0282)))) (q (q (q (w 0x1f8402780f080df 0xb4062833b100a 0x1952037c06f0122 0x2c006865b0c46) (w 0x1064224407f800e 0xba4172827b100a 0x83c009807f00de 0x6402887d10086)) (q (w 0x13c40280c48087 0xb604880f1005a 0x218a027c03f0515 0x22a4027406f840e) (w 0xa6014892101ba 0x17fa027c08b0c49 0x135432a85b7031e 0x2c00682691096))) (q (q (w 0x17203fc26d000e 0x4f445b405d840e 0x1b6a040c44d0cde 0x31c040888b038a) (w 0x81c02780dd008a 0x79446881c4809f 0x13407880b703c6 0x81c040876f001e)) (q (w 0x4ec05f404d86ba 0x13404880a903ca 0x1fc02e804f0123 0xb4026407f840e) (w 0x81c02e835d009e 0x1304118863c805b 0x2c24187cb008e 0xb40e38007001a)))))) (q (q (q (q (q (w 0x4c02881c700fe 0x242016c0430032 0xb42634043840e 0x228c43440478032) (w 0x71c1ec83df07ba 0x2464271404d840e 0x74422a8532809f 0x1fe1038231046e)) (q (w 0x1fc327872309b5 0x120c0e3804d009e 0x71c34b8868809b 0x2054337407f8906) (w 0x32c14b84530b22 0x5cc241851f10f2 0x120c0e3804d00fe 0x4c0168047040e))) (q (q (w 0x7c403d402d8032 0x11e2b38593014e 0x15e42ba88db0aed 0xf641ef83dd0c46) (w 0x4c31b804710a2 0x120c023860b038e 0xb82023c6370026 0x872026c4ab0976)) (q (w 0x18c40d6847302de 0x7a4301809703c6 0x1e140e380d306be 0x71c1ec83df07ba) (w 0x223c00c802d008e 0xf641ef83dd0f0a 0x640168047038e 0x15c2b6860080f7)))) (q (q (q (w 0x16403a407f8906 0x160429d807580b6 0x59442a832f0b12 0x120c0e380df0476) (w 0x24611885890a76 0x7dc04881170a3d 0x1604241823106be 0x14ec2c4807f065e)) (q (w 0x246241824f038e 0x1a8204fc48305f5 0x2442c780b785d6 0x14ec0e3807f09c6) (w 0xcbc04f80970b12 0x163c05b84e280ff 0x25c03f8191031e 0x19b42c9832f013e))) (q (q (w 0x1b442f9407f838e 0x9440e581fa8123 0xe0c24182350466 0xcc318409f816a) (w 0x3f410d80a10466 0x39436880d308b6 0x6442fb82eb07de 0x17942a5809f0316)) (q (w 0x71c24189090b82 0xcc210860a8067 0x4c241807b00fe 0x6600c802d008e) (w 0x1faa016c2670e89 0x19cc329403383d2 0x17542ed87ab0372 0x11e356842b084e))))) (q (q (q (q (w 0x1d6c3cf844108c9 0x71c1ef85d50326 0x1ee2ee84770462 0x1edc02b855509d9) (w 0x1ec24085d900ff 0x17740e38571085e 0x11da03dc0190b8a 0x71c00c82070eb6)) (q (w 0xd74171851a813f 0x1be103828d00de 0x15542768057124e 0x11c04f84810bb2) (w 0x16bc0e3807b040e 0x642e285dd0462 0x11dc1ec8490808f 0x10bc0e3848d09da))) (q (q (w 0x176403f85c480f7 0x17740e3807b0902 0x642e28571008e 0x123c3ec85da808f) (w 0x1ab42e281c70eb6 0x11c00c85dd040e 0x249c120806e80f7 0x17642aa84ed00ae)) (q (w 0x16bc0e3807b0902 0x11e02380190bba 0x8aa037c47d0971 0x11f40b5407b8fba) (w 0x27e0d3831c80ff 0x15c433180a700fd 0x1fe21084310032 0x13b40e3847d01c1)))) (q (q (q (w 0x642e2804700fe 0x194c0db893480ff 0x14dc23b40b58fe6 0x108423e81c700fe) (w 0x11e00c85c5008e 0x1fe2d7820f03e9 0x24a4276859d0e29 0x71c2b88663014e)) (q (w 0x2de22b85d708d6 0x2d405fc0ab0fd9 0x193403f80b70372 0x175c22985db0422) (w 0x74203fc01908ae 0x114c2ed80b7041e 0x6402385c500fe 0x64400f85d8816b))) (q (q (w 0x36a05bc18b1092 0x1fb411586730152 0x114c2ed80b50372 0x6402385c500fe) (w 0x115c2eb80b70de6 0x11c2358019038e 0x17142b88835008f 0x4ac014407f8032)) (q (w 0xb0c45b804301f2 0x9d41ae8469057a 0x16bc10381f500ba 0x119446b86f48053) (w 0x1ad40c985d90baa 0x199423b83d907be 0x14401480438d0e 0x1fc00c8047038e))))))) (q (q (q (q (q (q (w 0x78c054893e8053 0x176315858680a3 0x176403fc4810c79 0x71c02e84ed0aaa) (w 0x10c2948587046e 0x6402381c70052 0x40c02d81ae8053 0x86c10c8151029e)) (q (w 0x16b42a185d3038e 0x8c4023858701a6 0x17142b880a70052 0x1f1c10c40438032) (w 0x161c069820301fa 0xa41188019008e 0x1f1c08140298086 0x116c01440438432))) (q (q (w 0x6600c80470b0e 0xa60a381390721 0x1742023c2c510fd 0x233a02ec169113a) (w 0xcbc21d40b5841e 0x30622b85ee816f 0x1e342e4842d0add 0x172421385ea8187)) (q (w 0x10343e940dd8d52 0x100c0f6840481bf 0x3961d5890681c3 0x208a073c20f120d) (w 0x167a078c27b079e 0xada07cc5691292 0x1fc207dc5a7065e 0x3ec2b480470c8e)))) (q (q (q (w 0x29c22d84530b4a 0x166407c85690b36 0x1392023c0190aa2 0x168c2cb805700d2) (w 0x1edc2b4406988fe 0x166c343859900d2 0x11e00c8551008e 0x165c3ed8805100d)) (q (w 0xf7432c852480d3 0x3e600c85510b42 0x11dc1ec809f0b45 0x154402b84e50cb2) (w 0x169408d80fa8207 0x15a42cc80a708a6 0x15a43db859881f7 0x11c07c80fb0206))) (q (q (w 0x39a07cc0190b36 0x4dc44a40e7873e 0x3ee1cf8391128a 0x39c07d83b306ed) (w 0x1a1c23f85a3073e 0x165c2cd804701f2 0xc540f040478032 0x1e1c2a840e7840e)) (q (w 0x3ee1ff844681f3 0x15441ef87bf0b49 0x40e2cf85990856 0x167c2cc842b01f1) (w 0x104c07340f98032 0x78c04b82b6822f 0x4ee22d857f0372 0x45c2d3832f0406))))) (q (q (q (q (w 0x3e422d857f0372 0x11c2cd85990206 0xce43d440f98032 0x1c1a081c66f0826) (w 0x39c20c89450da6 0x167c1b5889a81cf 0x6b42cc846d08d6 0x166c23f85a301ce)) (q (w 0x165c02380f90d0e 0x104c44041178032 0xdcc08b85a50cde 0x168c07382070b42) (w 0x3e4343859b08fe 0x45e00c8597008e 0x21fc0dc87e10489 0xf2c1ba88af0f02))) (q (q (w 0x168c073811700d2 0x166c07c868708fe 0x1a602380190b2e 0xe2a073c3550a41) (w 0x3e61fd840d035a 0x45e1cb87bb03c9 0x1a410380eb0429 0x3e41fa40eb808e)) (q (w 0x114c17b877f06d2 0x166410385a50cf2 0x3e41b8810281f3 0x11c00c80eb040e) (w 0xa8c1a640eb80d2 0x149207cc45701a2 0x16841ee85990842 0x3ac2d386870aa2)))) (q (q (q (w 0xdc0bc41038032 0x1d7c2088113069a 0x6b41fd82830986 0x5c04b80a103c6) (w 0x45c41082a10232 0x5e22982f706fe 0xaac32886ad104d 0x14f400b835b077e)) (q (w 0x16641d885510b2a 0x1f1c1fd40178f56 0xda422982f70542 0x16641978421002e) (w 0x40c10185a50b4e 0x166c075804700d2 0x22942d140178032 0x4ec02881b911ae))) (q (q (w 0x108410183710aa2 0x40c00b8599065e 0x1a407586870b4e 0x5e00c859b008e) (w 0x662e784510b95 0x20da01bc1a304b1 0x115c2f940478286 0x1a622b85e680a3)) (q (w 0x3ae2c781530bdd 0x1612081c7e90b25 0x24040f241138e3a 0x205c3f28630822f) (w 0x5c3ac82090e7a 0x1b34096413b802a 0xd9c16f82a8825b 0x1b342bc414f8a8e)))))) (q (q (q (q (q (w 0xa9a0a7c14f08fe 0x171c2e685cf08fe 0x53c29385410b52 0x1cf40e8820d0652) (w 0x1a14096414f847e 0x50c0a782b3038e 0x71c09d8893034a 0x5c3ac82090e7a)) (q (w 0x1a743a885c4825b 0x1cf4096813b8ae2 0xa5a096c0170412 0x14c20a7c7cd1226) (w 0x54623f84f5122e 0x136a0b2c2b30aad 0x53c43c83550c56 0x5ac22d804e82d7))) (q (q (w 0x7fc449873d009f 0x40e23d810282df 0x44c02b845b0085 0x40c0b784eb0b0a) (w 0x71c44982550462 0x7fc39e81a507d2 0x10e00b8759025a 0x1644271873b0b1d)) (q (w 0x40e0b5845308b6 0x4dc45680b903c9 0x8fc44982570286 0x1d640ff873d0206) (w 0x1c841ce81e48207 0x224c03680ef026e 0x40c02786ad047e 0x7fc39e87590ede)))) (q (q (q (w 0x5440218017025a 0x4b40ff873d0eb2 0x5940e38043002e 0x4b40ff873d0eb2) (w 0x245c2764043802e 0x7fc39e85290eb2 0x10c2ac8017025a 0x10e3c88466802f)) (q (w 0x13e229845b0b21 0x140a036c6030a05 0x1e4405140ef88b6 0x116c2b341038826) (w 0xcc404d82fa825b 0x169c209829e82a3 0x10ac33c859f0842 0x5c282859902a2))) (q (q (w 0x109c295416582ce 0x24a4275416b8662 0x24120b5c16b02df 0x26c0f284eb0232) (w 0x40c0b58171812e 0x40e0c58167002e 0x40c0b8815102dd 0x178426c41038316)) (q (w 0x95c0c581090206 0x5c10087710ff2 0xda081c24302ce 0x24a427c416b8212) (w 0x90c04d842102d6 0x5ae121816a82e3 0x13ac1b686eb0b99 0x90c0b8816b82d6))))) (q (q (q (q (w 0x5c60b380171162 0x5c40a8824302d5 0x5ae0b380171162 0x1464210807502e9) (w 0x143c27e850b0a0e 0x5c08188b102d6 0x22da03ac24302ce 0x40e09583a7120e)) (q (w 0x3f4089842b0d55 0x104c18a81e5012e 0x80411f810301ba 0x5ae47b82568227) (w 0x80408981718ff2 0x5ce3a585268227 0x14620bac6f90842 0x149a0bcc4210136))) (q (q (w 0x5d40bc818d8ea6 0x59c00b81131162 0x1b60a8806c8227 0x13ec0778355029d) (w 0x634036814f8136 0x5ac12a41759162 0x5ae0ba823f03fa 0x53c0b3801700d9)) (q (w 0xca40c68167002e 0x5ac100823f0102 0x59c00b80750226 0x44c0b5820102e2) (w 0x1b603a8167002e 0x14c403ac3cb1065 0x1722089c52d0a5e 0x25c3f585110136)))) (q (q (q (w 0x59c00b81130e96 0x7f41ec83dd07be 0x21c475411380da 0x17f40f281e1072a) (w 0x9540d281370286 0x7f40b380170486 0x594036c11300da 0x53e04d86028227)) (q (w 0x5962e684210bed 0x20a20b5c0570fad 0xebc19f41718486 0x5d6483866f0f3a) (w 0x17aa0bcc3cb104d 0x17e20c6c41d083e 0x6360c685ed084a 0x64e2fa841d0bed))) (q (q (w 0x6be11e810904a5 0x11720e5c45b0b1d 0x42c3b141cf8256 0x22b405c811683a3) (w 0x2e60ff823f04ae 0x7b613482ab001d 0x7d628a83310b99 0x7ee26d82df0a61)) (q (w 0x17320ffc8b30b95 0x1612106c5e90856 0x149a10ac5030662 0x23a210cc4fb0662) (w 0x108c3604087810e 0x886229870e8437 0x40a040c2050101 0x11ec21c4103840a)))))))) (q (q (q (q (q (q (q (w 0x88621782208467 0x1b5a11bc47d0491 0xd5426d423b88fa 0x9161358402847b) (w 0x19d2124c43d0b51 0x6dc00742538246 0x1614197858684b3 0x4c434c838684bb)) (q (w 0x17c41ed85ea84cf 0xa063dc85ca84e3 0x162a141c32f0f1d 0xe1a142c58d07b6) (w 0x162a146c1fd0332 0xf5c2c5429788b6 0xcbc2ec429f8b1e 0x164a151c5f70b9a))) (q (q (w 0x7a417c425d84ba 0x161c22c85d6854f 0xac61b486128553 0x2032159c1f91105) (w 0x1fd215bc1b70c1a 0x8bc01f812310ee 0x168215ec1b902aa 0x96411542c388ae)) (q (w 0xb3e22d8654858b 0xb861b383e504a1 0x11da171c45b0afd 0x90416242e185c2) (w 0xba622d859285cb 0xbb62cf83db0b41 0xbd625e83db09a5 0x239a17cc19d11c9)))) (q (q (q (w 0x22c46942fb833a 0xc6609781c8862b 0x1f3a18dc13f030d 0x10cc462431d8df6) (w 0xcb60aa86e68657 0x9b4135800d1081 0xd0e3678568866f 0x1f9a1a5c3ab1021)) (q (w 0x120c2d143578796 0x11ec2eb435988fe 0x8440e381530122 0xd6e23d806c82a7) (w 0x138203bc07706e5 0xf821afc4f1023a 0x35c007436f860e 0x23c440d804506f7))) (q (q (w 0x35e06b83788707 0xdba1c3c1270e8d 0x35a183c30706f6 0x8c43e240d781b2) (w 0x15e21b7c24d0316 0x9421bdc5e9023a 0x115c289436f86de 0x55c0cc87c48717)) (q (w 0x4fc0ca438d847e 0x206c02288f0873b 0x48c43981e48753 0x3c00e81888767) (w 0x23ea1ddc1b703be 0xfa42fa43c1803a 0x9b412243d388fe 0xc9613e8324848b))))) (q (q (q (q (w 0x13aa1f0c0970201 0x8fc40443e580ae 0x10760cc88988823 0x40220fc46d06cd) (w 0x6442d2443580aa 0x10a42bd846d00da 0x204c2bd44398bb6 0xca40b480dd0852)) (q (w 0x22e221dc5cf02d3 0x11b403681c71126 0x6642ed84290af6 0x176c236806d038e) (w 0x1694214857b0402 0x10f4146818c887b 0x169403681c70b7e 0x176c214857b08da))) (q (q (w 0x7840aa81c4831b 0x10a42bd81310d2a 0x71606e80650012 0x78441f8289070d) (w 0x16fc0e280dd0262 0x15ec45d84290af6 0x10a42bd82050852 0xa3609f88b8838b)) (q (w 0x2b20e2c1c500b9 0x118221ec0030012 0xe7c0d385db08da 0x173c0b4805d01ba) (w 0xc0c03e84a68883 0x12d4067800080fb 0xc842a485bd0242 0x40402d805900fa)))) (q (q (q (w 0x15242de85e301fa 0xd8c0e28563012e 0x11b41b382d905ba 0x11042fa85db02d2) (w 0x13da000c5cf0d52 0x158c04b80011252 0xe7c48f4001838a 0x13dc0c580dd00ba)) (q (w 0x6340e28563031e 0x16e20f85da80b3 0xf2c1e883771259 0x1cdc46e82130622) (w 0x11b412881e90b7e 0x16c16b805d031a 0x16621d805901ba 0x634236803304a1))) (q (q (w 0x7142b184390002 0x10a42bd80590bea 0xce23b800181ba 0x24a02cc47908ed) (w 0x3dc07a83130176 0x364004822d0076 0x4e427f827a8077 0x16e1d38391099e)) (q (w 0x54203ec3d90e69 0xca430e409388fe 0x173c0a885168177 0x176c067c001002e) (w 0x11ec1e985f881b3 0x7841dd81e481eb 0x186207bc1570246 0x5541d94121825e)))))) (q (q (q (q (q (w 0x19fc032800e82d3 0x6dc042822e831b 0x84e0db88fe838b 0x92a117c1130b35) (w 0x165c343824b8756 0xcfa16cc59b06b2 0xb643ae4303802e 0xb66343859b06b2)) (q (w 0x12042ec875d0d0d 0xcfa188c2d90906 0x4fc00b844d0536 0xc4e1d583ed033a) (w 0x12042ec85af0495 0x1a1c16c83110906 0x175442486d48497 0x13b40c38395038e))) (q (q (w 0x15c448f82cd0592 0x11bc2238139040a 0xf9c1e584b30d0e 0x166c24085d90496) (w 0x17642d78687039a 0xfc20e6c59b0902 0x2d216cc3ab10ce 0xc862d78311900a)) (q (w 0x4fc2ed88bf07f9 0xeac16c83f10826 0x73419085c50a1a 0x166c24085d907a2) (w 0x1d220e6c24b0d0e 0x1abc04e827b0612 0x4fc10287110ad2 0x11b4483841303d2)))) (q (q (q (w 0x92c1d5859707a2 0x73434383590906 0xc841fe85a48643 0x73424185990662) (w 0xf442cb83110a0a 0x92c0e683590906 0x1cb428a41cd8d0e 0xc463da85148497)) (q (w 0x15a2190c3ab1059 0xd0a1acc505013a 0x185c2db43438aba 0x1dec40383768723) (w 0x11321d9c3ab0d02 0x11da190c3ab0642 0x9cc18943d3839a 0x1d3c06f85aa84e7))) (q (q (w 0x16fc212836b08a2 0xf2c1f385b70d02 0x1b4a06fc5b304e6 0xc841d980df0faa) (w 0x9ce1ed85d681bf 0xaee1e586170575 0xdba189c20509ad 0x82c0e6432182ae)) (q (w 0x934303872c87cf 0xfbe17583ee87db 0x107e0ab819d0799 0x142a21cc2410a4d) (w 0x15bc23680170f26 0xc6c483443b82ce 0x49c1c383a705a6 0x10ec0e386370883))))) (q (q (q (q (w 0x10ee2b784290186 0x104c34080bb05b1 0x15bc48384288177 0x11562cc86370416) (w 0x18dc06183a70876 0xe3c14a83028877 0x1a021c7c3a70ef6 0x64422a4461874e)) (q (w 0x62c18186af0b9a 0x10ec0e38461074e 0x30c31b856f0852 0x64405d85cc88ab) (w 0x10542e284e90b32 0x15bc214846d08aa 0x30c31b83a70876 0x20941c34415838e))) (q (q (w 0x105424d83811182 0x15bc21486370186 0xe3a1c3c43b0316 0x16621c7c77b0f3a) (w 0x155c11f81cd0c7a 0x105600a82310882 0x59c1be8371071d 0x126c1be438f87c6)) (q (w 0x10541f1838f038e 0x10561c38476871f 0x115c2e583d500b1 0xe3c1c385cb0ba2) (w 0xa4023889280b3 0x1bc2cc402986e2 0xe3c2e8856f0052 0xa62ab801500b2)))) (q (q (q (w 0x11e093845d0799 0xdc4014806f82ae 0xdba014c01500b2 0x1660e685990cba) (w 0x16ac0ab82af071a 0x734427436f802a 0x4fc0ca838f8b32 0x1742214c18b0332)) (q (w 0x22640f488850e0a 0xe1c00a8893047e 0x1bfc442443b87c6 0x19741cd86c907c6) (w 0x16640e683870ba2 0x17241b784290876 0x23440c1443b8052 0x19f4442821f10e6))) (q (q (w 0x65c1c744418826 0x110421d41978b32 0x541f1836f0852 0x50c483819686df) (w 0x66c27588730332 0xa41b7837302ae 0x234402c4197802a 0x60c09c85ab071a)) (q (w 0xdbc1b98157032e 0x5ca02cc029002a 0x11fc2af41098212 0x24343a5417385be) (w 0x96c0d7810b0a4e 0x19ba0cbc0150346 0xfcc3d241af900a 0x1db42b6852684b7))))))) (q (q (q (q (q (q (w 0xf9400a8101121a 0x4020cbc1970aae 0x5c1d0436f921a 0x16640c8856f0b8a) (w 0x155a0c8c557032e 0x65e0c881e91106 0x65c2cc823f006d 0x8244868109002a)) (q (w 0xde0cb85990322 0x2432084c16f0aad 0x64401b81090412 0x173a01bc1970b32) (w 0x1642e741098f7e 0x2224025416f806e 0x5401b85ab02ae 0x6461ea84768097))) (q (q (w 0x12a0cbc5cb0032 0x7a42d58889100a 0x15bc0f7850b0cba 0xfcc0cb81570b32) (w 0xdc00a8387039a 0x15430c404b82de 0x4cc33f41ef81fe 0x65c2d583208267)) (q (w 0x16640b783f30096 0x5401b8387039a 0x11441ea84148097 0x10742e8416f8b96) (w 0xe3600a803708f2 0x6ca0b7c04b02de 0x1bf412a810b03d2 0xdc1c3856f033e)))) (q (q (q (w 0xa9c2e8410b8096 0x142c0cc84a304aa 0x13ac0b98527020e 0x173c01485c90216) (w 0x8fc025816f006e 0x42e2e2804b002a 0x1eca02cc059006d 0x164208416f818e)) (q (w 0xdc025810b02ae 0x19a40c1404b802a 0x5401b816702ae 0x95202cc04b0232) (w 0x11e41cd81990ed6 0x19f444285d1081a 0xdcc2e483e3070e 0xa601b80590052))) (q (q (w 0xa411281990301 0x12c08c8015006e 0xe340cb402982de 0xa602c83870052) (w 0x7a410486e10a15 0xe1c2b7819904aa 0xdc014822b035a 0xa600a823f002a)) (q (w 0x7341c383d50a49 0x1bcc40440598052 0x73409f8143120e 0x60c0c580290b32) (w 0x12c08c801502ae 0x12e01b80590b96 0x172c025865d0641 0xa40e6859900b2))))) (q (q (q (q (w 0xa62d58015006e 0x61c1f882cb0725 0xde0ce83a3024e 0x15ba025c1570db1) (w 0xa0424340598476 0x642e585cf0b92 0x53443583c7006e 0x16640d0823f0f8a)) (q (w 0x173402585ab00b2 0x16621880150052 0x2542085c47b0b89 0x16602c818b024e) (w 0x1640b7c28108ed 0x12c00c83870216 0x16600a80290b9a 0xfa40e6838702dd))) (q (q (w 0x17441c080290b9a 0x54025801900b2 0xdd200cc0290b9a 0x5400c8377083e) (w 0xeca00cc0290b9a 0xf2c234886b0bf6 0xddc1ba83a30c7e 0x7342d586f30097)) (q (w 0x17344a6818b0b32 0x1661bb83750052 0x1641f4823f10d5 0x17341bb80150796) (w 0x7c439940598052 0x5be11b84ea8217 0xf742e582e70575 0x173400c8557082a)))) (q (q (q (w 0x157c21c41738052 0x5cc2e282d7002a 0x4220b9c5cf08a6 0x127c2e64197870e) (w 0x213c2cc419f8052 0x6cc02d877a8367 0x17242e587db033e 0x62c0cb83df07ba)) (q (w 0xa42e685ab07e2 0x5cc02c80190aae 0x16601485cd0746 0x1642e483df0211) (w 0x16600c8557070e 0x57c004804510f9 0x8fc43588090796 0x6402c81cd07d2))) (q (q (w 0x6601485cd002a 0x17442e288b11191 0x8241f483f105ae 0x8fc0d28255028e) (w 0x11601485cd002a 0x192c02cc0670249 0x2c40ce87c502aa 0x6744ac405b8b56)) (q (w 0x16c0ce86bd0b56 0x173400a80190b56 0x17ec16c40158052 0x2ec2e2405b8e22) (w 0x6436181cd0756 0x8c40228599039a 0x5600a80290b9a 0x16ac3d7830502dd)))))) (q (q (q (q (q (w 0x62c18283f08163 0xeb411b825109d6 0x2c41e880bb84f6 0x104c20b85d10cba) (w 0xa42e6856f0b56 0x1142cc81cd0032 0x2ea058c0150aae 0x119423382bf0b56)) (q (w 0x1ff438d40bb8aae 0x8ec16b818b03a6 0x171420381ad06ca 0x119c1a780bb0616) (w 0x16c2e840bb8aae 0x7c405d405b8b56 0x1664364846700b6 0x173400c8045039a))) (q (q (w 0x16e2b783870052 0x16c0f480e50cb9 0x6401485cd0162 0x186a00ac015008a) (w 0x1ca4080401987be 0xc0401a84a68053 0x6c43de873f00f2 0x32407e80ff0022)) (q (w 0x461b283630522 0x14c2022c24707a5 0x5ec113405b8622 0x1304033831a80f3) (w 0x48c45d8169036e 0xc6a058c12303ce 0x2c40ee8097086a 0x42609181e10177)))) (q (q (q (w 0x6640e6824f0b45 0x4240ef81830316 0xeea084c0b10462 0x8b40ef8189007e) (w 0xfe2dd81090452 0x45423b41098162 0x87c0ab80bb11fa 0x1cba092c109039a)) (q (w 0x1fd4098844f06e6 0x4920b4c15502ae 0x17d422881930d4e 0x17bc05880bb02d2) (w 0x1342092c10902ae 0x16ec092817f02fa 0x20ea092c1090176 0x16ec0aa80bb02fe))) (q (q (w 0x4541e9416f8162 0x64c0c38199039e 0x5a42fa845106ee 0x55c2f780b10176) (w 0xf4a0b7c10902de 0x4bc08a84c100f2 0x554092816f0262 0x5a42fa84510326)) (q (w 0x55c2f780b10176 0x71426040798212 0x2ec05888f302d2 0x20fa092c6e50213) (w 0x4c41cb81e10512 0x16ec1bb8125022a 0x49605881090176 0x55c0e283c10981))))) (q (q (q (q (w 0x734092416f8162 0x17d42e6842702de 0x20fc47141098212 0x49605d80b10b76) (w 0x664251821f0301 0x494010801d03c2 0x42403c80bb0162 0x1e40aa803e80f3)) (q (w 0x7c42bf403f8162 0x34c2c740798b26 0x2ee14c82f08163 0xf12084c0a70b9d) (w 0x2162092c2ab02b2 0x5be02782410fe6 0x5ce00f81430c7d 0x55c0c281370c31))) (q (q (w 0x5bc07b880882f7 0x21cc2b685330482 0x13c42c81570b7e 0x5be02a817a81ef) (w 0x13e027885901ee 0x36207bc0ab113d 0x1dca027c46b009e 0x114c027408b8116)) (q (w 0xf6c1e58390809f 0x5f625e869305ea 0x2b20bfc05507c1 0x64e0db8181802e) (w 0x11441b58143103d 0x64c079818709a6 0x6b434c84bd0d52 0x12fc1bc81df03b6)))) (q (q (q (w 0x6dc00782690372 0x13c23b417f82fe 0x7340ce80dd022a 0xbbc3528377039e) (w 0x23340ef81b90c32 0x187a0c9c1db02fe 0x1fbc1f580fd02be 0x1b8c08041978356)) (q (w 0x13d20d5c06d033f 0x136427681b38126 0xfa4080805707ca 0x65c0e9c0dd038e) (w 0x7760e68788832f 0x13c0cb81a3034e 0xa74223829b0296 0x6e414e839501ba))) (q (q (w 0x8c00d81df012e 0x5fc05581db0326 0xfe200dc1db11ea 0x112420680fd0682) (w 0xb541568279067e 0x23841b1836705ae 0x8c4668097035a 0x13c0ed80ab0036)) (q (w 0x52e0dc817f01ba 0x44c1a5873503e9 0xca4027890301ba 0x44c34d85d48227) (w 0xca4224840d07ee 0x76c05581ad0296 0x6e4027817f01ba 0x224c0d181d28227))))))))) (q (q (q (q (q (q (q (q (w 0x5fc0558097039a 0x52e0dc819303b6 0x6e40a5811301b1 0xd540fd40d98326) (w 0x504470836706c6 0xf140878053058e 0xca40e6821f0482 0x1b7437b846708c6)) (q (w 0x3c420d84190892 0x2334003809706ea 0x3640ed80ab0036 0x64c0e3817f0372) (w 0x5fc01181df0e8e 0x621380008037 0x2b201ec2b90079 0xa842e640d9900a))) (q (q (w 0x43e0fa85d881e3 0xc0c3c882790951 0xd7401d4113887e 0x50623f806c8077) (w 0x2e406c803b0219 0x2c0018143115a 0x68c11f82571126 0x76c00d81b71126)) (q (w 0xc24c81808077 0x2e60db81df0036 0x2e410f849d0301 0x6e0db801b0006) (w 0x158c2ab86b30541 0x25c01d86850356 0x1bac12a81170346 0x6e411f88b503fa)))) (q (q (q (w 0x194c0a084a08077 0xfa433980870982 0x78c3ca8123047e 0x2e601d82011156) (w 0x194c250835b0995 0x78c05c8673010e 0x48c11f803b0f2a 0xee0fe803b03c2)) (q (w 0x60c268861702c1 0x66409181fd0082 0x91426840418076 0x66409181fd1172) (w 0xec02088b508be 0x4dc1ce88b68083 0x171439885288173 0x173206cc5870a1a))) (q (q (w 0x364036847f00b6 0x90c0208017038e 0xec1f480b904aa 0x26c2e2405b8402) (w 0x161c28680b98c06 0x16c00b868500da 0x36601d8041038e 0xec05cc0b90b0d)) (q (w 0x43602080170a1a 0x90c29a87310ba1 0x11ec2c985190dd6 0x16c06c810d00da) (w 0x10400b803b038e 0x54c23d85868077 0x8143fa40418122 0xffc224405b8262))))) (q (q (q (q (w 0x13b423d84f880db 0x6e00d81e48123 0x9601280230d75 0x3c1bc826b0e5d) (w 0x782043c08701b3 0x4a4102801b8036 0x45e0b481e2821b 0x11ac09587f70fe9)) (q (w 0x5062d088590462 0xdcc3088009127d 0x8fc111814110b2 0x52e23587f68283) (w 0x4ac0e28373127d 0x16840a587f503c6 0x8c442c8141047e 0x216409187f48283))) (q (q (w 0x50411188730282 0x7f412685a08297 0x1c7c38b816903d2 0x11ac11881410296) (w 0x1cb42e5414190b2 0x23c408b82030a26 0x21640a0881b018e 0x21a08bc1410f62)) (q (w 0x115c08b40878752 0x15fc22c85a0822f 0x45e08b86908283 0x73207ac0f50399) (w 0x104c201414b8076 0x5861f481cc82a7 0x8ba0b4c00702f9 0x120c170414b8296)))) (q (q (q (w 0x91c0e6824e82fb 0x64e011885e82ff 0xdca0b4c00b02d1 0x47410d4197874e) (w 0x6ae22b85b6834f 0x1e64297824100f5 0x115c08b854f0d22 0x7160c5894080f7)) (q (w 0x1ee08b807b0029 0x45e08b81b90d21 0xc1a0e9c8bd10f5 0x1e42b341db8482) (w 0x461aa801080f3 0x1fd20f3c8830bb1 0x7d60918253027e 0xc4c0f0814301f5))) (q (q (w 0x3ee091826d040a 0xbec26883b91119 0x7ee0ce826d0246 0x1da20fec1110d7d) (w 0x622100c3731182 0x2124127418d831a 0x88e01d81cd0b36 0x2a441f81590319)) (q (w 0x89e42288fd0262 0x52117c0a70ae9 0x1c32009c0130076 0x83c0d7423786d2) (w 0x1e6409641af84ea 0x147c027801301f6 0x3bc00b81af0fc2 0x11c4235858702a2)))))) (q (q (q (q (q (w 0x104c46a85830026 0x4b20d7c45b009e 0x11c423982970e16 0xb5c3cb82228477) (w 0x8c40c0801d05aa 0x52c0dd83290146 0x8ec0f281930076 0x50c1dc8183038e)) (q (w 0x5d41b483b70c86 0xe6414e833f0612 0x9143c083cf100a 0x1c441d3813d0886) (w 0x64e0278413035e 0x3bc096872505c5 0xf3c40280a30462 0x82c20982450e22))) (q (q (w 0x64c4838781040a 0x4b6348804f035e 0x22c114419385d2 0x34c28f408b845a) (w 0x6943fe41af8196 0x8a60a780128447 0x6a116c1470729 0x6744a6423b8256)) (q (w 0x170c0d587a0848f 0x1fd20d5c1cd0b56 0x1482095c12b045a 0x7cc0fc851d0076) (w 0x17400d8012845b 0x81c3d5424f8002 0x8b611684fa84a7 0x226212bc63b0ac1)))) (q (q (q (w 0x228413d4275873a 0xbb423b427b8f92 0x166c198836c8523 0x1414407839f0b46) (w 0x167c21085a704a6 0xec272803b0856 0x71c02d838884a7 0x21bc12980610296)) (q (w 0x169c2cf81350512 0x166421086790856 0x232202dc03b0ca2 0xec0a54253865e) (w 0x14140d680be8533 0x53401d872d043a 0x19fc2bf82e301a6 0x2fe01d8651025e))) (q (q (w 0x2fc14dc299038d 0x4860338120817f 0x166405f86510536 0x1de414842a78076) (w 0xec16181cd06ee 0xae618d88f28523 0xa4609780670522 0xae609780670571)) (q (w 0x2fc15382910535 0xec2cc865100b6 0x9c0a281e480b7 0x2fe197831e804f) (w 0x13b20a2c03b03b9 0x77627584d902a2 0xdda08bc117009d 0x4ae14487790256))))) (q (q (q (q (w 0x15c494809702ed 0x18bc48181dd031e 0x7340e380170256 0xc002805b0076) (w 0x67401f4177821a 0xec0e681dd06da 0x22c431788f311c2 0xec0e687cf012e)) (q (w 0x4bc0c387030316 0x63c055885c831f 0x1de415c8376831f 0x4340bb8067031e) (w 0x5de001800500b6 0x14542e683fd0be9 0x7341d1847707b2 0x22c402781c70076))) (q (q (w 0x203c090805d002e 0x5dc09a828910de 0x6c1cf831c831f 0x73409a880f031e) (w 0xc002805b0076 0x7720c7c1770242 0x18bc0e381dd9252 0x6e40e6860f012e)) (q (w 0x63c01d8017021a 0x1442148c1770242 0x1e1c2e485eb07fa 0x22c401d81cd009e) (w 0x63c08682910c5e 0x5dc09081c7002e 0x3a409f80728243 0x1c5c47880db01c6)))) (q (q (q (w 0x1400182d5077a 0x9601288f300c2 0xb5c175836703cd 0x24fc4588373004a) (w 0x23cc0dc801703d2 0x1402d803b039a 0x960e381210006 0x94027862f0289)) (q (w 0xad41a8804c80e7 0x20841b3836304fe 0x141c28b88b10a1a 0x734285850f0a22) (w 0xf8c090806b0076 0x246c3c385ea809b 0x1ac3c385c880d7 0x13c317803b039a))) (q (q (w 0x5442ee406b809a 0x1cc026806b0ba2 0x18bc0e3803b039a 0x17d2012c017004a) (w 0x17403e809f01e2 0x4ac458886f009e 0xa240f58027012e 0x16c0e38025026a)) (q (w 0x4840308003000a 0x960908061070a 0x241c1464027821a 0x61c0138143027e) (w 0x92a026c067025e 0x1340a240618162 0x203a035c027025a 0x7340a84073873e))))))) (q (q (q (q (q (q (w 0x9c11440e38076 0x4c341806081d3 0x44a078c073004e 0x1c0a387ab0392) (w 0x1cc013880f074a 0xa2409a886f0006 0x4d403681e0821b 0x16c49c810d0ef2)) (q (w 0x1340e38003000a 0x184009405b81e2 0x13434181c7114a 0x4b402d80130002) (w 0xec0e68073004e 0x16e00287fa809b 0x180c28180e30b0d 0x9c009804d01ba))) (q (q (w 0x3940f280970d06 0x162a030c2050252 0x4c215851101d2 0x184026868300d6) (w 0x19c4077404d804e 0x1860c981e903f2 0xefc1e181fb02b9 0x1ae00180270796)) (q (w 0x1ac036c2c702e5 0xc18c406b822e 0x38e22d858680e7 0xe641cd880f052d) (w 0x1ae0c9806b0396 0x18407180b70025 0x7340c982e300d6 0x13401284710076)))) (q (q (q (w 0x186044871e804b 0x1ae0dc872f127e 0x1462042c085056d 0x11c42e885dd02a2) (w 0x1ccc3a5822c816f 0xb940e68413016e 0x2a411881c70532 0x1c7c40d8561012e)) (q (w 0x9401d892f010a 0x1ac13681b900f6 0x602030c0610012 0x1841bc871f057a) (w 0x186027802500d6 0x9416781bb0c1d 0x3ba042c04f00c2 0xb8c0c980170566))) (q (q (w 0x2de0e3803b00c2 0x5c072c15101dd 0x3a600980e308e2 0x21407480650e05) (w 0x216030803b039a 0x56409282b10311 0xe6c238847300ca 0xb3c05480e481df)) (q (w 0x214012847101de 0x38c07480130326 0xec0e68061022e 0x396155855281c7) (w 0x20fc04481fb0815 0xf2c30b80e5059e 0xa5c07480e30396 0x13c0428025039a))))) (q (q (q (q (w 0x9601d8061022e 0x2542042c3710ead 0x2dc09180e3839e 0x941b880850396) (w 0x9608b804f00c2 0x16a030c0650659 0x55434a405b8156 0x143410d85dc810b)) (q (w 0x90447840b78ae2 0x33c07a85da81cb 0x3d401940cf8bb6 0x7430c4033809e) (w 0xdc2fa40e98042 0x55c1bb85f107aa 0x42407e40ef819e 0x47c13881310af6))) (q (q (w 0x173a078c0cf003e 0xca406f85f9065e 0x4261ab82ba81eb 0x3c416b80f506cd) (w 0x67406740f18bb6 0x176a078c0f101eb 0x3bc13840338066 0x9c2077c0cf02ae)) (q (w 0xf34168837501e6 0xcc06780ef030a 0x2112077c0d30b22 0x29c28b857b0406) (w 0x43606780970136 0xe5207ac0f501dd 0x5ec09b814305a6 0xf542f880d30b22)))) (q (q (q (w 0xcc06780f50bea 0x6742fa40f581de 0x3d4089c5eb07ae 0x3be01980cf01de) (w 0x3d60198113019d 0x44e0c282d10789 0x3d4089815701e1 0xdd413883d70bea)) (q (w 0xcc23780cf0bd6 0x43407e403381de 0xce07780330b9e 0x1d32067c109003d) (w 0x21cc47e40ef8286 0x165c0db818c81e3 0x3c401d81570262 0xa8401940f182ae))) (q (q (w 0x3d601d85990136 0xca419988130b4d 0x3d601d859901ea 0xec2a880f10519) (w 0x3c4101826681e3 0xec2a880f50a0a 0x50c0a3826681e3 0x1544078813110e2)) (q (w 0xddc19540f18076 0x73c44340f581e2 0x87c11287ad1186 0x1904098859701ea) (w 0xec2a880f106ee 0x3d421988fc81eb 0xec2a880f106ee 0x3c42a88377008e)))))) (q (q (q (q (q (w 0xf8432f40478076 0x19c03286510376 0x3d6023803b0aa2 0x112a084c19d04cd) (w 0xb7c31c85a70aca 0xec27281cd0b36 0x4fc47e83ff0b32 0x11c2d181cf0286)) (q (w 0x154409880f5030e 0x3d40c3819d0076 0x3d601d85510262 0x1541c4831b0fe9) (w 0x4240c885a2821b 0x61c2d081cd027e 0x11c08681550282 0x3d402a86950262))) (q (q (w 0x108401d80f10aa2 0x73a078c03b0b32 0x11c07885a701f6 0x4c407a8055030e) (w 0x1542023c03b0aa2 0x3c6023803b0336 0x11c0788063030d 0x11e01d85510262)) (q (w 0x19aa078c40907e1 0x145207ac35106a6 0x11ec23f851907d2 0x15401d836e81f7) (w 0x8fc12a8139030e 0x66411f82550412 0x9b413480f2821b 0x15e423f85708227)))) (q (q (q (w 0x48607d850c822f 0x67c49481b309b1 0x24341f481c70002 0x9d401d810d002a) (w 0x86a000c8990346 0x15c26c84f906be 0x2da095c03b0202 0x7a426f40b790b6)) (q (w 0x4ae09581a304aa 0x4ac2bc80930a01 0x2dc31b823f035a 0x408681c7121a) (w 0x2434395803b002a 0x15e205bc03b047e 0x2432095c515013a 0x1ba42b841378076))) (q (q (w 0x71c31b85dd10b6 0x4dc086803b0002 0x540d381c68283 0x9520a2c10d0076) (w 0x8fc0d4894f028e 0x13e40a284f082bb 0x5ac05b800102ba 0x43401d8015038e)) (q (w 0x15c0ae84d8828b 0x2dc0e381450202 0x140205bc137021a 0x50400a868b02a2) (w 0x2dc01d80010c6e 0xec0868028816f 0x5431b80928053 0x5742bc80010a02))))) (q (q (q (q (w 0xec2b8803b0052 0x1ec2014c03b121a 0x4de4a680938d8e 0xe4a049c1e90125) (w 0x202443583b9064a 0x4e40a3809310e2 0xec11f81a304aa 0x43400a88b1121a)) (q (w 0x2dc01d80010c6e 0x7a409b40938052 0x43411f81a504aa 0x2dc014803b0c6e) (w 0x187411141378002 0x4dc04e850d01f6 0xec00080151162 0xd8a014c029016e))) (q (q (w 0x77205bc36d047a 0x71c48686850c6e 0x43401d80010052 0x43400b40018126) (w 0x11fc42340018002 0x71c02083e901d6 0x732014c167039a 0xa601480418002)) (q (w 0x732049c1210399 0x240af40eb834a 0x73401d88090386 0x1a141be81c106fa) (w 0x3ac0b381cd0076 0x1a2c26f801481d7 0x7a40d6803b07d2 0x3ee07581cd04aa)))) (q (q (q (w 0x95407d820b0d09 0x164a075c0eb039a 0x85a07dc58708f6 0x6b407582310052) (w 0x8fc1f480fb08d6 0x54a090c0eb039a 0x704047841300ee 0xec342823f037e)) (q (w 0x3ac090808f839a 0x486384803281d7 0xca00cc18b0031 0x5c1b741378816) (w 0xec0b3809100ae 0xa2a02bc1cd07d2 0x14c01e80030016 0x264080805500e2))) (q (q (w 0x7340e881710126 0x27c1d681470292 0x6a44a783ef05d6 0xec1f4868b00ae) (w 0x16c4485400b839a 0x163c23f8586807b 0x14c423f852880a7 0x175423f85e880af)) (q (w 0xf4069805280e3 0x2c0e6816701d6 0x11ac02981b5043a 0x2c1be80330052) (w 0x7340b380eb007a 0xec0058116807b 0xf601e8091839a 0x1de33e841300ed)))))))) (q (q (q (q (q (q (w 0xa423580530242 0x8fc118800b01d6 0xa604881cd007a 0x2e014800b0d09) (w 0x1a32014c6430065 0x23b4049403d87ce 0xcc01e80170652 0x5408b8167032a)) (q (w 0x5841f381cd0076 0xec35c8116807b 0x90c02b80cd0462 0x14c1f3803d04aa) (w 0xf60b081cd0002 0xabc483823700e1 0x11b401e80330236 0xec005811708de))) (q (q (w 0xf60b083e7039a 0xf434280750399 0x6406740718016 0x1a7c0e6803b0d16) (w 0x1a1436c814d00e2 0x5e200cc00b007a 0x59c0e68019047e 0x6601e86850016)) (q (w 0x1d6294847b0a69 0x11bc23688310e71 0x474342800b0796 0xec01e868b0d3e) (w 0x1c400c8369039a 0x19ec02084448017 0x73400581c70d0a 0x2c25181c68033)))) (q (q (q (w 0x3ea00cc1cd0032 0x73400c823f0c62 0x74c342403d80aa 0xf601e800b038e) (w 0xec020c7510029 0x33401d8117039a 0x8fc029824300ae 0x14e0e683e90032)) (q (w 0x2c0e38199007a 0x33403a400b839a 0x1d440e680190486 0xf60e6803b002a) (w 0x23c03b80d50065 0x2c00c803d07d2 0xfa402b80cd039a 0x73400c8243007a))) (q (q (w 0x1a2c1f481168017 0x2e00581cd0076 0x8fc005805301f5 0x11dc005c1cd0032) (w 0x15b412085348033 0x19c26580550a9a 0x216201ec49d0dce 0x24002807b0c76)) (q (w 0x2c07383628013 0x81c33740538b36 0xcbc19885a70a0a 0x166c2cc80530652) (w 0x14e2cc85210472 0xca02bc063002d 0x100c0194063880a 0x1d6203803280e3))))) (q (q (q (q (w 0xca03bc3710065 0xfcc1bb408f8c76 0x24e1ff80328123 0x94204cc4010065) (w 0x2c1b3409f8016 0x33e0058362819b 0xca06ac4130065 0x2c21b40eb882e)) (q (w 0x45e1f982fe81f7 0xca08dc00b06c9 0x6f4019411d8372 0x5060dd80328243) (w 0xdd20a2c00b0499 0x1aec019414987e6 0x54e00583c8829b 0xca0aec2db0065))) (q (q (w 0x1ea4019415f8f36 0x59e3ce803282c3 0xca0b5c00b0999 0x1fd40194171868e) (w 0x5de497803282e7 0xca0c0c9070065 0x24fc01940a38146 0x63e00581b0830b)) (q (w 0x17201cc0390065 0x2c0a8405d87e6 0x6461f9880882a3 0xca06ec3f301b9) (w 0x2c25b40e181c2 0x5d60ba80328327 0x4120ccc8d10065 0xfcc45c410587e6)))) (q (q (q (w 0x67e18a80328337 0xca0d1c3830065 0xe7401941a5866e 0x6a6005880a834f) (w 0xca0d8c3f30519 0x91401941b390c2 0x6e64388032836b 0xfb20ddc00b0c65)) (q (w 0x2c19041bd8016 0x460058010837f 0x13a025c3f30095 0x364019404f87e6) (w 0x70638f803281b3 0x2162043c0870065 0xfcc12741c387e6 0x72e0ed80328393))) (q (q (w 0xca0e6c8190065 0x39401941d183ea 0x74e13d803281cb 0xca02dc3f300b5) (w 0x1ac01941db84ae 0x2e00580b680d7 0xca05bc1950065 0x109400c403380a6)) (q (w 0x6561aa85dc80a7 0x71a0eec04f0031 0xf542bc41e187ba 0x21e406741e78aee) (w 0xd5406741eb8b0e 0x7ee28d882a83eb 0x82600a826f0351 0x34407f803511bd)))))) (q (q (q (q (q (w 0x33c14780f5090a 0xa8405080a51192 0x86e0618018842f 0x14d207dc40d01f5) (w 0x46e08d8253032a 0x4da0cac2951099 0xc5c3b380950106 0x25616b80cc8107)) (q (w 0x24210ec2f70ee9 0x52c023422382ae 0x4cc111840e808f 0x7c4197817c8267) (w 0x88e13985d483e3 0x89600988b10645 0x2b402680270c5e 0x8a604482f3012e))) (q (q (w 0x9ac11480ab001d 0xbcc11242298112 0xe5c1bc8027009a 0x894301866c844b) (w 0xde402680270156 0x22404b8229072e 0x1941c240ab889e 0x1ada112c43d002e)) (q (w 0x22417e822505f2 0x896055843d002e 0x77e0ef83730309 0x5c032822505a9) (w 0x622112c0ab087a 0xaac024869503be 0x10f400b8065044a 0x12604481170156)))) (q (q (q (w 0x5a055c427064d 0x224447e4085810a 0x4c40ac88a70132 0x26600b82d30d2a) (w 0x1a3c04c82d30109 0x2b417e811704ee 0x21602480890046 0x8c042826b001d)) (q (w 0xb52024c0890092 0xef407040858d6e 0xab400b867f01d2 0x8400180af010a) (w 0x124059801d0046 0xbf41868279022e 0x67444340038112 0x2cc0578003002e))) (q (q (w 0x5a001c0890092 0x2cc057800300be 0x102001c0490112 0x90c2c385290192) (w 0x68401d85711126 0x7608688910cf6 0xec2b881530029 0x175c00e85d907aa)) (q (w 0x42a00ec10d0552 0x137c0d6822b0462 0x16a405382488043 0x10621785a88047) (w 0x12613182610e85 0x216131825f017d 0x3ea024c45b0091 0x116c00c40898732))))) (q (q (q (q (w 0x1be03b806e8133 0x2b6131826507f5 0x61a011c0410045 0x1dc3ab4041833a) (w 0x1d2c1208522815f 0x8c2b58027010e 0x8c2b581c1012e 0x21c0248580810f)) (q (w 0xb12043c0ad0093 0x2ac2d440ad8fe6 0x2ce024826304be 0x124131825f0155) (w 0x2ce04b80b28157 0x141c04286670b81 0x2ac043809b035a 0x12405985a9084e))) (q (q (w 0x126011856b0b5a 0x21604f81c50201 0x8c2b580250091 0x126000859a8047) (w 0x102043c19f01b5 0xfc2c74041824e 0x2ae09881ee807f 0x2ce0ad8129001d)) (q (w 0x60419c819702c1 0x2fe10781cd01aa 0x5c10788bd0301 0x1f8431881ea8193) (w 0x19d40d983b908c6 0xce419d81b50306 0x73406a81990652 0x2fc10780c900aa)))) (q (q (q (w 0x243205fc1a7002e 0x1bb2064c09703ca 0xcfc1848029035a 0xca41d7823103d6) (w 0x10c05b88930486 0x82c0e680d50302 0x65c0c04043817e 0xb2416c40b782ea)) (q (w 0x65419f830f0952 0x6d40e688c7072a 0x2dc09c814701aa 0x59c0d940b7817e) (w 0x36c05b837281b7 0x39c39340b7839a 0x1f0c0a2859b0a0a 0x30c01c8019025a))) (q (q (w 0x7a41028873002a 0x6d40e9882b0086 0xee405f88c701aa 0x8c406d80b70e32) (w 0x39e0e6830f0146 0x1fc28a87250769 0x4b43e1811d0066 0xc3c05182310086)) (q (w 0x60c0ae81810052 0x20ac0d380e70332 0x3540da80bf118e 0x2dc06d87190772) (w 0x3a613b81cd0612 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581243),(1,1728663),(4,1053948977983152251),(5,702640714291093592),(8,36875927283946383437217821),(9,1523798),(10,1491030),(11,1425561),(12,8188248174),(13,1121499123901980838),(14,128655813894240),(15,132506923434160),(16,56522964209142004489584695),(17,67),(18,1499259),(19,12550856839),(20,136903291977842),(22,15503999171),(23,549505682912428097),(25,105563586183232),(27,132506655146159),(28,1080988716816547951),(29,1581239),(30,1116995523670524024),(31,1080964527627829306),(32,132506654728334),(33,16711688306),(34,67078129041473),(35,127006479409216),(36,12550144064),(37,1085492317786701939),(38,16711606407),(39,1007731),(40,136355146326136),(41,67077927714919),(43,10268844175),(44,11812593799),(45,6863013050369298194547),(46,16643973235),(47,11745239175),(48,12550791307),(49,134155586650226),(52,128658296496230),(53,124257364795506),(54,16175161547),(55,1058472918575865970),(56,134155586912370),(57,1053944579668435079),(58,134154512908402),(59,129208120270962),(60,9150449853955188408377),(61,15704932475),(62,549504033309073455),(63,62126769537071),(64,136903694696631),(65,1103506163989913714),(66,788221198617477142),(67,1017899288095703154),(68,1103510009931546680),(69,846779545692635279),(71,7158178972145177116786),(72,15705333875),(73,134705409581170),(74,14026547288),(76,7919747131),(79,4362534960),(81,136903963148402),(85,8671010148974031396890),(86,581890458303198084178522620038),(87,1085496718316200050),(88,131953878499355),(89,71031550081333810429223058),(90,136905372663961),(91,16712024178),(92,12483035161),(93,1080983221607956624),(94,1116978477548625975),(95,16711360626),(96,131957099815024),(97,15436529783),(100,101166211072023),(102,6510280784),(103,6510313560),(106,16712114290),(107,1022419930287661190),(108,6899906522572792053874),(109,136904366039154),(110,15436013683),(111,16712081624),(112,1099002566376079474),(113,1040455771018879142),(114,842273747042017394),(115,136903493361778),(116,136903492853874),(117,16443416690),(118,15704481888),(119,15503769777),(120,8892384600202501554351),(121,1058470170803527855),(122,14315123814493904764994),(123,824242854582894678),(124,7181320203),(129,136904701329591),(130,1022419382344015987),(131,106114617417881),(132,1085494516138827951),(135,131951596798041),(137,129205704024239),(138,131957100691567),(141,1116978476005122128),(142,102816619585650),(143,1053944579198673062),(144,102816350888050),(146,129207784300683),(149,8855256894083166822423),(150,16711630971),(153,1040434330004938867),(155,124258908258418),(157,12215091296),(160,100617327632498),(164,15436898419),(165,105565397712943),(166,842273746773524594),(167,5838954521),(168,64877696311321),(174,8670915580528077717550),(175,124259109585010),(178,136355548946544),(179,124259378307186),(180,126456924618863),(181,7718396007),(183,129205167054863),(184,846779544618819698),(185,842274297670320242),(187,1098993770350174322),(188,1085496717980680366),(189,129205167054990),(190,36876591438807675395645496),(191,4362567728),(192,136904768422002),(194,124256760512626),(198,873794546387173522),(199,67076719484954),(200,846779546498056307),(201,67078330368103),(204,136901547057266),(205,837770698043023475),(209,58639839069354975934070898),(210,107214867447922),(211,16711557234),(212,7718420567),(213,1117021363536134254),(215,12483526683),(216,837770147884556403),(218,16376160370),(220,1058473471284396146),(221,53332153073689),(222,6899883972134162595865),(223,8670843515787280916536),(224,102816619348082),(225,15704481907),(227,1425454),(228,828762947891159155),(229,7158178969947428929650),(230,16711876722),(231,127008761110705),(232,1058448729051619442),(233,8671010165468115255410),(236,136904701059161),(237,581890458266250536891381235826),(238,7919788142),(240,11677851755),(243,1080992565644091446),(246,129206240559238),(248,302093943945616691093421170743),(250,6510280733),(253,75264524660121067404787906),(254,475424591429361582716839133320),(255,128653061865561),(256,1053967119858139311),(260,119309226369078),(262,131956831346800),(265,842274297670353043),(266,837753100084912186),(267,20273181392038444674096899143229784098),(268,702645111263797276),(269,126456052007022),(270,98531808248163711339651144),(272,522480784532529207),(273,128658296397920),(275,581901641088376937585229111430),(279,1035927976699158551),(281,4464643554371925901368),(285,1121523313359126711),(291,132506923622575),(300,7158178974346951868550),(301,1058472369826644083),(302,136351924822074),(307,1040432681274704047),(320,128658296397910),(321,4464634545523806445655),(322,1053968769125048378),(323,936859786657513607),(329,842259452384034902),(332,12281446447),(335,1080990366889271354),(336,63227824889878),(337,136355548889177),(338,32039338462675541940101126),(342,128656552321162),(352,129205167136943),(359,837749804301860987),(374,1053968769527701568),(378,8634112134683976319087),(380,132503433502859),(381,132503433502890),(397,101716570980494),(410,837770698042949747),(417,1116998272919207993),(428,7084369463005371957271),(441,15705358563),(444,124804368777350),(445,8855473083357954695207),(448,136904701657263),(453,128653062004760),(486,127005405601962),(510,63227824889881),(578,14351864145614343323654),(580,1747451634491162658),(587,3187015),(606,1035908187906162790),(613,1116972981198831736),(616,7158165463547868733606),(671,6973711533054597242934),(769,483350),(770,136351925075990),(785,5838954551),(788,1058449279075868826),(790,1080963973643952154),(791,16644882551),(792,483342),(794,136351656632407),(802,132506923581642),(804,102816283861146),(805,80273610948694),(809,80273610948704),(813,819735405792378934),(815,1040432131183337622),(816,136351656386614),(827,1062978718233223343),(836,132506654916783),(841,131956831969391),(842,1040432130981970062),(844,15503745190),(858,128654538301536),(866,117269494144196338226946082),(867,806209208243904534),(869,752166012715458582),(873,132505379938498),(883,11745443982),(887,96218408689806),(899,16175169744),(904,16712106200),(905,684627416971264024),(908,15839469781),(918,5838684185),(928,15772434637),(933,237590),(936,5838921754),(939,132506655146167),(944,102816283967515),(951,12282175623),(972,5838921757),(975,136904701575321),(977,544988885588344857),(987,5838921742),(1006,10402586679),(1013,127005942538390),(1025,127558852821167),(1026,1121515617918664857),(1032,136904768684215),(1040,63227824889926),(1045,1085496717376848066),(1047,16644776141),(1052,102266795982935),(1061,8670987639222433071242),(1070,100617059246230),(1074,48384350765111),(1082,127008760971335),(1085,132506923630768),(1089,62126769504303),(1090,134156526633148),(1096,128655344214191),(1112,16644243545),(1118,15637799054),(1123,14564303000),(1125,8892393607397393309752),(1135,549502382296875034),(1150,1040432681274720431),(1158,12215058455),(1187,12215058491),(1190,132506923622576),(1192,1040455770549117094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076578 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x14542ec820d02a1 0x5dc0a5801300fe 0x57401c80e90436 0x8c407381990306) (w 0xc2438c80a30772 0x36c0218277061e 0x2dc41581d3034e 0x3540da80bf118e)) (q (w 0x4ac0eb4039839a 0xa203fc37b0af2 0xc8c0ea82f3035a 0x1fc44183590ad2) (w 0xa7a014c0c3002a 0xb040968019128e 0x8140618029038e 0xcfc14e818103d2))) (q (q (w 0x2dc41581d30072 0x35419488c7036a 0xa602180bf039a 0xe607982d102f5) (w 0x1dc0dc808900c5 0x75c0d6811900f6 0x27a021c42303aa 0x29c022810102da)) (q (w 0x1ee05382a0808b 0x814408813d0035 0x2260b787b680ff 0x121204fc1150031) (w 0x8c00840a38046 0x2de01180f48023 0x42011c023042d 0x844009401188b6)))) (q (q (q (w 0x30e1498012817f 0x7c2023c03b008d 0x109c00c40db8842 0x3a605381e681cf) (w 0x14a079c3d50a5d 0x1a540a44053809e 0x3d60ac812500ca 0x54207dc0dd0031)) (q (w 0x40621885cd02ca 0x58a085c3df038d 0x6a4325410d9096 0x3c1bc802c822f) (w 0x4660128018805b 0x12f40e383df00a5 0x5443894053805a 0x10b432980170c96))) (q (q (w 0x14c08680d90cb6 0x12f4007826906f2 0x40d54053805a 0x62086c1130052) (w 0x192c215810d059e 0x14c007802d097a 0x14e007802d02d2 0x45c007802d02d1)) (q (w 0x2441c0402d80a6 0x40c102823a80a7 0x4c400d83348207 0x20603f80808037) (w 0x62086c0d30afd 0x9c03941138c5e 0x45e0d4850a80e7 0x7fa094c2210a15))))) (q (q (q (q (w 0xf641ea81c70c52 0x3f406f80c7021e 0x45c0948215121a 0x140428688b10652) (w 0x3f40658218821f 0x854087890d0482 0x204280850d0252 0x103406a83291162)) (q (w 0xca445887111162 0x5403f80128103 0xca445880810662 0x3540d485c481ab) (w 0x43c01488b0821f 0x17140a78080821f 0xca403f408181aa 0x35404085871162))) (q (q (w 0x71c04481fe80ff 0x17142ec83d907aa 0x15c4458832901be 0x43c040858700fe) (w 0x1740ee407f81aa 0x2b43ab82808103 0x30c2d582410096 0x7d4293404b8026)) (q (w 0x173400980270096 0xec2cc81f902fa 0x1742e885c508e6 0xf2c16b88ca8097) (w 0x1fc150405d8376 0x1fc040804b0136 0x232c16480ee8097 0x1912056c94d0796)))) (q (q (q (w 0x2b44658149058e 0xa8400a40ad8796 0x1cb2061c90d00fe 0x12c06140d5821a) (w 0x30e12081a28097 0x149c3a580970381 0x4c2d580270186 0x1084302410d8096)) (q (w 0x9400c810d0136 0x1d2c0618534821f 0x64035826d0842 0x9404d810f004e) (w 0x232a086c10d0096 0x181204ac3cb012a 0x9c061410f8136 0x1d2c29a810f0187))) (q (q (w 0x26e2e185d10136 0x356009803b01a9 0x422057c0af0201 0x53c2c6410f9122) (w 0x404009810f03c2 0x1fc23a817d015e 0x172057c47303f2 0x53c142405d83f2)) (q (w 0x5f4009810100ba 0x2bc23981f908ea 0x43404d80d500fe 0xbcc0bb405d8096) (w 0x32c1198349081a 0x8c43d140af86aa 0x7e405785270346 0x1ac136803b0b32)))))) (q (q (q (q (q (w 0x7e408e81bc815f 0x11d401380af0197 0x55c17640af88e6 0xcc02381c701ca) (w 0xec02e80af0532 0x1fc025810d0136 0x17608e810e8067 0x12c06580330171)) (q (w 0xcc2cd85dd0b8a 0x18d40a840338076 0x18b204dc033002a 0xb3445e40af8162) (w 0x71a00fc01f10f6 0xd143a840b18072 0x161a05cc09d0646 0x542b8809d0c06))) (q (q (w 0x1dc02280b0813b 0x6fc0e34045802a 0x16bc02285d507be 0x18d400c80490ae2) (w 0x1f740104045802a 0x11435a801d0b36 0x7cc05c8019013a 0x1fc04d85dd0ae2)) (q (w 0xcc00a86350096 0x860218018803b 0x7403f82a10a15 0x31c36386488067) (w 0x30c280834301fa 0x142401986030a06 0x13ec28585190842 0x1452019c01d0e96)))) (q (q (q (w 0x66c0bc81c700fa 0x142c28c8421020a 0x2cc12d4043803a 0x9c0db87eb03da) (w 0x7a406481e30086 0x9400e80970a12 0x2b428a4043921a 0x108403f804302fa)) (q (w 0x74282850b0a32 0x71a021c90d004a 0x8d40bf81230d8a 0x140c27e850f0912) (w 0x42c2884045823a 0xc43898135025e 0x50400c80450146 0x7a40fb80c903c6))) (q (q (w 0x25c28c842109fa 0x142c05280a1121a 0x25428a4031803a 0x1fc021803102fa) (w 0x141428585190842 0xcc4868025003a 0x142a012c01d0a1a 0x140c01d85010c46)) (q (w 0x7401280318002 0x14340118820804b 0x142c27e850f00fe 0x7401281c30a32) (w 0x1464210802e8047 0x941c585050a16 0x17432f402f803a 0x14440198097121a))))) (q (q (q (q (w 0xf541ed81e10a2a 0x740128513005e 0x7600e80310046 0x5406e80238206) (w 0x7401481dd084e 0xbe3658084804b 0x1fc00983fd0051 0x84c3254031803a)) (q (w 0xf7c0e38157024a 0x13414082050b92 0x52400e807f07fa 0x8e01880250046) (w 0x8c03f83fd0029 0x2da011c01d0052 0x2084147821d092e 0x143c03f80cf019a))) (q (q (w 0x8c28584270a1a 0x3e4051402586fe 0x7ec13f8513016e 0xd3c16b80df1042) (w 0x33c06680a1014a 0x13f4287801d0542 0x142c17b850d0a12 0x8c012851100fe)) (q (w 0xd3401a80fe804b 0xb7405b80a301a2 0x33c06680a1014a 0xbdc01285150542) (w 0x13f4287807f009e 0xa4011850b0a1a 0x72400c401d803a 0x7400b82070262)))) (q (q (q (w 0x1e7c00e40238102 0x8c0738014804b 0x237c15280fe8047 0x13c0114031831e) (w 0x7407b885c8047 0x7410183348067 0xd40ab82fa806b 0xcd40f4817c806b)) (q (w 0x10e23a847304ba 0x55c05582590ec1 0xd401f80430266 0x4c434c804701ea) (w 0x254201ac01d002e 0x244071403f8286 0x5c09880350087 0x1ec2b34035803a))) (q (q (w 0x12600a825d008b 0x12e067853f0321 0x55c01e832f0112 0x5400e80170092) (w 0xda026c023006a 0x5c026805d8122 0xf542f9407b803a 0x3a415082a3065e)) (q (w 0x54026807b00fb 0x89a01ac023006a 0x4c434c801d0406 0x2440d88950809b) (w 0x5c02d8131009a 0x198203dc01d0422 0x20605f807f8c46 0x17400e8247002d))))))) (q (q (q (q (q (q (w 0xf3202ec01d002e 0x103407784630772 0xda441083f504fa 0x21443a8820810b) (w 0xbdc067834f024e 0x7400b8081017e 0xd403d847508e6 0x1ec02e807d0046)) (q (w 0xd60118035017e 0x5c2c381330099 0x16c026405d803a 0x7400b805d0422) (w 0x7400b81310086 0x161c04082a08087 0x29c00e80170112 0x1762026c5c50ae2))) (q (q (w 0x2442eb83d5006e 0x5c01a8043009a 0x6a011c023003a 0x7200dc01d040e) (w 0x55c025403583b2 0x5401a80450112 0x2242b840358036 0x6c00a80350b0e)) (q (w 0xd600e80170046 0x188c00d82090049 0x8c01a801b002a 0x8c029801d002e) (w 0x5200dc01d002e 0x1b432240238066 0xf12012c01b0292 0x1c0068269005a)))) (q (q (q (w 0x74101819a800f 0xc201ac0390067 0x29c05080a50a72 0x12403f80d30542) (w 0x494011804f0762 0x5c00d8149006a 0xa7c00c4031803a 0x22f201bc04f01ba)) (q (w 0x83c318844d00aa 0x10e00e8017003a 0xdc02187411009 0x5240128125000e) (w 0xc400e80170036 0xd409280231072 0x7400b801b0292 0x52400e80170072))) (q (q (w 0x5ac2ea40078036 0x6c07d40258bae 0x5a018c0070386 0x8a019c01d0066) (w 0x55401e402380c2 0xca419780b50996 0xa8400e885d0152 0x8c039885d012e)) (q (w 0xcc012801d002e 0x3c2011c0070036 0xf6c2f94025833a 0xf6c2bb40338bda) (w 0xca01ac22f014e 0x74194832f016a 0x6c01880070446 0xd41508023002a))))) (q (q (q (q (w 0x6c01180150062 0x6c06e809f000e 0x15d2003c0070386 0x147200dc57907ae) (w 0x14e42b885670022 0x4c07e80a70ae6 0x80c0844011835e 0x3cc2984023803a)) (q (w 0xbec054802c8063 0x7442e876f05f2 0x5fc0c584d0805b 0xce00e82030246) (w 0x8c40e780931109 0xcc47e8267044e 0x11c00382030ede 0x5c01181310d32))) (q (q (w 0x18bc08c4023803a 0x56400740338046 0x1dbc09180a9031a 0x1a4c08a801d10ba) (w 0x7400b802d0066 0x8e00380290046 0x164c03c80a70041 0x4c31a80070ace)) (q (w 0x8600986350132 0x49c123819d023d 0x15fc2c980db015e 0x7400b85870ace) (w 0x8c01084730026 0x1041698688805b 0x49c01f88028067 0x1c0f3803580ee)))) (q (q (q (w 0xd60038034806f 0xf542f980db0b41 0xcc01b80350c5a 0x11cc009801d002e) (w 0x175a01ec0d30042 0xcc2ec803507aa 0x7400b802d007a 0xba010c0230042)) (q (w 0x159c2bf8079014e 0x4c31a801d002e 0x38407586d2805b 0x67400f8201004a) (w 0x64a00fc007034a 0x6e2ba857d0036 0x7400b801f0c46 0xb422d80210026))) (q (q (w 0x4e00380290046 0x7e01b87990061 0x41c009803b0021 0x46009801d002e) (w 0xc6c054806501b1 0x4c40138173029a 0x2f2009c007003a 0x540678661065e)) (q (w 0x7401980168043 0x5c02b86ee8047 0x7c00a4025803a 0x1c008801300de) (w 0x18d400c801d002e 0x5c0088013002a 0x2a00fc023003a 0x7c0608051065e)))))) (q (q (q (q (w 0x1bc00a8127004a 0x7400b80110026 0x162005c0070046 0x7e0e5828901de) (w 0x1c00581270d32 0x2e008801d002e 0x2e00580070051 0x1c03581d106e5)) (q (w 0x23422f80748047 0x3c0ed808f0cee 0x5ec03382d10116 0x1c136837302ae) (w 0x6ac007402580c2 0x117c383402785ea 0x5c40af80630da6 0x164013800d0242))) (q (q (w 0x1c01c8061033a 0xab405d8286805b 0x3144178167067a 0x7f400180710106) (w 0x17c015813f0222 0xe4007805900ce 0x7400b80070022 0xbcc432801a8007)) (q (w 0x46c010813706c2 0x6ac00180090242 0xe4043802d022a 0x8c00a8061004a) (w 0x4400e8017000e 0xe00380290016 0x5ec03380d703b5 0x142004c26d06e6)))) (q (q (q (w 0x44c03480c10506 0x45400a8885081a 0x19c0ce86e7043e 0xa40c2802700b2) (w 0x8c03080090072 0x1c008800b0006 0x72a005c01d002e 0x1c0058005001a)) (q (w 0x7400b80110006 0x44009813a8007 0x7c001801d002e 0x16bc008801d002e) (w 0x62002c0070006 0x2e01c80ed0446 0x4400e8017004a 0x171400285d50856))) (q (w 0x24005400d8006 0x1754215800d00c2 0x7400b8007000a 0x400185c50022) (w 0x22 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h16 h31 h45 h79 h84 h95 h103 h109 h119 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2076578 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1427,Z2958,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z440 65),Z1766,(R u63 Z3273 63),(R u65 Z440 65)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z2119 34),Z3923,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R Z1176 u95 95),(R Z2615 u179 179),Z4051,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z128 65),Z1479,(R u63 Z3024 63),(R u65 Z128 65)⟩,⟨(R u15 Z525 15),(R u45 Z1860 45),Z3582,(R u15 Z525 15)⟩,⟨(R Z941 u20 20),(R (R Z2192 u47 47) u171 171),Z3946,(R Z941 u20 20)⟩,⟨Z1217,Z2679,Z4074,Z1217⟩⟩,⟨⟨(R u65 Z232 65),(R u126 Z1536 126),Z3113,(R u65 Z232 65)⟩,⟨Z615,(R u98 Z1949 98),Z3767,Z615⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u45 Z2283 45),(R Z3995 u107 107),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z2748 u119 119) u125 125),Z4099,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨(R u103 Z333 103),(R u34 (R u1 Z1666 1) 34),(R u126 Z3222 126),(R u103 Z333 103)⟩,⟨Z698,(R Z2034 u39 39),Z3901,Z698⟩,⟨(R (R Z1074 u81 81) u86 86),Z2446,Z4030,(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2829 u39 39),Z4145,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u84 Z1437 84),(R Z2963 u125 125),(R u65 Z28 65)⟩,⟨(R u65 Z447 65),(R u103 Z1791 103),Z3319,(R u65 Z447 65)⟩,⟨Z817,(R u98 Z2145 98),Z3927,Z817⟩,⟨(R (R Z1181 u95 95) u119 119),Z2623,Z4057,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z172,(R (R Z1495 u95 95) u125 125),(R u63 Z3031 63),Z172⟩,⟨Z541,(R u103 Z1882 103),Z3633,Z541⟩,⟨(R u84 Z951 84),Z2223,(R Z3952 u112 112),(R u84 Z951 84)⟩,⟨Z1228,Z2690,(R Z4081 u107 107),Z1228⟩⟩,⟨⟨(R u65 Z239 65),Z1617,(R (R Z3120 u123 123) u128 128),(R u65 Z239 65)⟩,⟨(R u15 Z621 15),(R u111 (R u103 Z1989 103) 111),Z3820,(R u15 Z621 15)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R (R u45 Z2299 45) u47 47) u173 173),Z4011,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u18 Z1306 18),(R Z2779 u62 62),(R Z4118 u107 107),(R u18 Z1306 18)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 (R u65 Z1692 65) 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R Z347 u79 79)⟩,⟨Z705,(R u103 Z2044 103),Z3905,Z705⟩,⟨Z1130,Z2488,Z4035,Z1130⟩,⟨Z1394,Z2901,Z4154,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1447,(R Z2991 u62 62),(R u1 Z99 1)⟩,⟨Z486,(R u34 Z1810 34),Z3488,Z486⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z2157 98),Z3934,(R (R Z827 u79 79) u112 112)⟩,⟨Z1191,(R (R Z2642 u119 119) u123 123),Z4062,Z1191⟩⟩,⟨⟨Z194,Z1500,Z3071,Z194⟩,⟨(R (R Z563 u79 79) u107 107),(R u34 Z1906 34),Z3641,(R (R Z563 u79 79) u107 107)⟩,⟨Z961,Z2230,Z3957,Z961⟩,⟨Z1242,Z2700,Z4089,Z1242⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R (R Z1631 u16 16) u31 31) u160 160),(R u63 Z3135 63),(R (R Z296 u66 66) u86 86)⟩,⟨(R u45 (R u15 Z633 15) 45),(R u111 (R u103 Z1999 103) 111),Z3849,(R u45 (R u15 Z633 15) 45)⟩,⟨Z1037,(R u45 Z2330 45),Z4019,Z1037⟩,⟨Z1351,(R u126 Z2793 126),(R Z4122 u107 107),Z1351⟩⟩,⟨⟨Z402,(R u98 Z1731 98),(R u63 Z3237 63),Z402⟩,⟨Z719,(R Z2063 u112 112),Z3912,Z719⟩,⟨(R (R Z1150 u31 31) u151 151),Z2525,(R Z4041 u112 112),(R (R Z1150 u31 31) u151 151)⟩,⟨Z1401,(R (R Z2910 u119 119) u128 128),Z4159,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1470 u31 31) u157 157),(R u126 Z3003 126),(R u1 Z104 1)⟩,⟨(R u15 Z518 15),(R u98 Z1836 98),Z3496,(R u15 Z518 15)⟩,⟨Z917,Z2174,Z3938,Z917⟩,⟨(R u84 Z1213 84),Z2647,(R Z4068 u107 107),(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z225 65),Z1514,(R Z3094 u188 188),(R u65 Z225 65)⟩,⟨Z598,(R u98 Z1938 98),Z3690,Z598⟩,⟨(R u84 (R u82 Z998 82) 84),Z2265,Z3983,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1274,Z2733,Z4095,Z1274⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1656 u95 95) u128 128),(R u63 Z3139 63),(R u15 Z314 15)⟩,⟨Z652,Z2025,Z3895,Z652⟩,⟨Z1065,Z2344,(R Z4025 u112 112),Z1065⟩,⟨(R (R Z1367 u31 31) u155 155),(R u63 Z2815 63),(R Z4137 u112 112),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1739 98),(R u63 Z3269 63),(R u1 Z421 1)⟩,⟨Z723,(R u45 Z2077 45),Z3916,Z723⟩,⟨(R (R Z1155 u31 31) u151 151),(R u34 (R u18 Z2551 18) 34),Z4046,(R (R Z1155 u31 31) u151 151)⟩,⟨Z1413,(R Z2935 u185 185),Z4165,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 Z1428 84),(R (R Z2959 u123 123) u125 125),(R u65 Z24 65)⟩,⟨(R u65 Z441 65),(R Z1769 u39 39),(R u63 Z3274 63),(R u65 Z441 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 Z2122 34),Z3924,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2616 u179 179),Z4052,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),Z1481,(R u63 Z3025 63),(R u65 Z129 65)⟩,⟨(R u15 Z529 15),(R u45 Z1872 45),Z3602,(R u15 Z529 15)⟩,⟨(R u84 Z948 84),(R (R Z2193 u47 47) u171 171),Z3947,(R u84 Z948 84)⟩,⟨(R u84 Z1225 84),(R u84 Z2680 84),Z4075,(R u84 Z1225 84)⟩⟩,⟨⟨(R u65 Z233 65),(R u126 Z1542 126),Z3117,(R u65 Z233 65)⟩,⟨Z616,(R u98 Z1950 98),Z3773,Z616⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u45 Z2286 45),(R Z3999 u112 112),(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2750 u119 119) u125 125),Z4100,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u103 Z336 103),(R u34 (R u1 Z1668 1) 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u103 Z336 103)⟩,⟨Z700,(R u103 Z2040 103),Z3902,Z700⟩,⟨(R Z1075 u81 81),(R (R (R Z2458 u16 16) u47 47) u176 176),Z4031,(R Z1075 u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2859,Z4147,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u84 Z1438 84),(R (R Z2964 u123 123) u125 125),(R u65 Z30 65)⟩,⟨(R u65 Z449 65),(R Z1796 u107 107),Z3325,(R u65 Z449 65)⟩,⟨Z820,(R u98 Z2148 98),(R Z3929 u107 107),Z820⟩,⟨Z1182,Z2624,Z4059,Z1182⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1496 u95 95) u125 125),(R u63 Z3035 63),(R u84 Z175 84)⟩,⟨Z546,(R u103 Z1894 103),Z3635,Z546⟩,⟨(R u84 Z952 84),Z2224,Z3953,(R u84 Z952 84)⟩,⟨(R Z1232 u86 86),(R u84 Z2691 84),(R Z4082 u107 107),(R Z1232 u86 86)⟩⟩,⟨⟨Z275,(R (R Z1628 u31 31) u160 160),(R Z3121 u123 123),Z275⟩,⟨(R u45 (R u15 Z622 15) 45),(R u103 Z1991 103),Z3823,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u84 Z1021 84),(R (R (R u45 Z2300 45) u47 47) u173 173),Z4013,(R u84 Z1021 84)⟩,⟨Z1341,(R u126 Z2781 126),(R Z4119 u107 107),Z1341⟩⟩,⟨⟨Z353,(R u98 (R u65 Z1694 65) 98),(R u63 Z3232 63),Z353⟩,⟨Z710,(R u103 Z2047 103),(R Z3907 u107 107),Z710⟩,⟨Z1135,Z2499,Z4036,Z1135⟩,⟨Z1395,(R (R Z2906 u119 119) u128 128),Z4155,Z1395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1452,(R u126 Z2992 126),(R u1 Z100 1)⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 Z1811 34),Z3489,(R (R Z509 u66 66) u90 90)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2158 98),Z3935,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1192,(R Z2643 u119 119),Z4063,Z1192⟩⟩,⟨⟨(R u1 Z206 1),Z1501,Z3081,(R u1 Z206 1)⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 Z1911 34),Z3642,(R (R Z564 u79 79) u107 107)⟩,⟨Z962,Z2233,Z3958,Z962⟩,⟨Z1247,(R Z2722 u181 181),Z4092,Z1247⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z1653 u95 95),(R u63 (R u45 Z3136 45) 63),(R (R Z298 u66 66) u86 86)⟩,⟨(R u45 (R u15 Z634 15) 45),(R u111 (R u103 Z2002 103) 111),Z3854,(R u45 (R u15 Z634 15) 45)⟩,⟨Z1038,(R u45 Z2331 45),Z4020,Z1038⟩,⟨(R (R Z1363 u31 31) u155 155),(R (R Z2802 u86 86) u114 114),(R Z4133 u112 112),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨Z403,(R u98 Z1732 98),(R u63 Z3238 63),Z403⟩,⟨Z720,Z2064,Z3913,Z720⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z2537 u81 81) u114 114),Z4042,(R (R Z1151 u31 31) u151 151)⟩,⟨Z1404,Z2912,Z4160,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1471 u31 31) u157 157),(R (R Z3015 u90 90) u114 114),(R u65 Z116 65)⟩,⟨(R u15 Z519 15),(R u98 Z1837 98),Z3498,(R u15 Z519 15)⟩,⟨Z934,Z2180,Z3943,Z934⟩,⟨(R u84 Z1214 84),Z2652,(R Z4070 u112 112),(R u84 Z1214 84)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1525 u62 62),(R Z3096 u188 188),(R u65 Z226 65)⟩,⟨Z604,(R u98 Z1942 98),Z3691,Z604⟩,⟨(R u84 (R u82 Z999 82) 84),Z2269,Z3985,(R u84 (R u82 Z999 82) 84)⟩,⟨Z1277,Z2736,Z4096,Z1277⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1657 u95 95) u128 128),(R u63 (R u45 Z3140 45) 63),(R u15 Z317 15)⟩,⟨(R (R Z666 u79 79) u109 109),Z2026,Z3896,(R (R Z666 u79 79) u109 109)⟩,⟨Z1069,(R u126 Z2374 126),Z4026,Z1069⟩,⟨Z1370,(R u63 Z2817 63),(R Z4138 u112 112),Z1370⟩⟩,⟨⟨(R u1 Z423 1),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3270 63),(R u1 Z423 1)⟩,⟨(R u15 Z735 15),(R u45 Z2083 45),Z3918,(R u15 Z735 15)⟩,⟨Z1156,(R u34 (R u18 Z2560 18) 34),Z4047,Z1156⟩,⟨(R Z1418 u20 20),(R Z2938 u185 185),(R Z1418 u20 20),(R Z1418 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u84 Z1429 84),(R (R Z2960 u123 123) u125 125),(R u65 Z25 65)⟩,⟨(R u65 Z443 65),(R u103 Z1778 103),Z3317,(R u65 Z443 65)⟩,⟨Z814,(R u34 Z2125 34),Z3925,Z814⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2619 u179 179),(R Z4054 u107 107),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),Z1490,(R u63 Z3029 63),(R u65 Z130 65)⟩,⟨(R u15 Z530 15),(R Z1875 u39 39),Z3613,(R u15 Z530 15)⟩,⟨(R u84 Z949 84),(R (R Z2195 u47 47) u171 171),Z3948,(R u84 Z949 84)⟩,⟨(R u84 Z1226 84),Z2681,Z4076,(R u84 Z1226 84)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1547 u86 86) u90 90),(R (R Z3118 u123 123) u128 128),(R u65 Z237 65)⟩,⟨Z617,Z1955,Z3774,Z617⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u45 Z2295 45),Z4007,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2752 u119 119) u125 125),(R (R Z4115 u107 107) u112 112),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u103 Z342 103),(R u34 (R u1 Z1669 1) 34),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u103 Z342 103)⟩,⟨Z701,(R u103 Z2041 103),Z3903,Z701⟩,⟨(R u18 Z1081 18),(R (R (R Z2459 u16 16) u47 47) u176 176),Z4032,(R u18 Z1081 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2869,Z4149,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1439,Z2965,(R u65 Z32 65)⟩,⟨(R u65 Z450 65),Z1799,Z3327,(R u65 Z450 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z2151 98),(R Z3931 u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1184,Z2630,Z4060,Z1184⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1497 u95 95) u125 125),(R u63 Z3036 63),(R u84 Z184 84)⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1903 u109 109),Z3637,(R (R Z560 u79 79) u107 107)⟩,⟨(R u84 Z953 84),Z2228,Z3955,(R u84 Z953 84)⟩,⟨Z1235,(R u84 Z2692 84),(R Z4085 u112 112),Z1235⟩⟩,⟨⟨Z282,(R (R (R Z1629 u16 16) u31 31) u160 160),(R (R Z3122 u123 123) u128 128),Z282⟩,⟨(R u45 Z628 45),(R u111 (R u103 Z1993 103) 111),Z3847,(R u45 Z628 45)⟩,⟨Z1023,(R (R (R u45 Z2302 45) u47 47) u173 173),Z4017,Z1023⟩,⟨Z1343,Z2782,(R Z4120 u107 107),Z1343⟩⟩,⟨⟨Z400,(R u98 (R u65 Z1695 65) 98),(R u63 Z3233 63),Z400⟩,⟨Z713,Z2053,(R Z3909 u112 112),Z713⟩,⟨Z1139,Z2511,Z4037,Z1139⟩,⟨Z1398,(R (R Z2907 u119 119) u128 128),Z4156,Z1398⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1455,Z2994,(R u1 Z101 1)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1827 98),Z3493,(R (R Z510 u66 66) u90 90)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2160 98),Z3936,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1197,(R (R Z2645 u119 119) u123 123),Z4065,Z1197⟩⟩,⟨⟨(R u1 Z207 1),Z1502,(R Z3092 u188 188),(R u1 Z207 1)⟩,⟨Z565,(R u34 Z1916 34),Z3644,Z565⟩,⟨Z963,Z2235,Z3959,Z963⟩,⟨Z1248,(R Z2726 u181 181),Z4093,Z1248⟩⟩,⟨⟨Z300,(R (R Z1654 u95 95) u128 128),(R u63 Z3137 63),Z300⟩,⟨(R u45 Z638 45),(R (R u103 Z2007 103) u119 119),Z3866,(R u45 Z638 45)⟩,⟨Z1063,(R u45 Z2333 45),Z4021,Z1063⟩,⟨(R (R Z1364 u31 31) u155 155),(R u63 Z2808 63),(R Z4135 u112 112),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨Z404,(R u98 Z1735 98),(R u63 Z3241 63),Z404⟩,⟨Z721,(R u45 Z2065 45),Z3914,Z721⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z2538 u81 81) u114 114),Z4044,(R (R Z1153 u31 31) u151 151)⟩,⟨Z1406,(R Z2933 u185 185),Z4162,Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1473 u31 31) u157 157),(R u63 Z3019 63),(R u65 Z125 65)⟩,⟨Z522,(R u98 Z1839 98),Z3500,Z522⟩,⟨Z935,Z2185,Z3944,Z935⟩,⟨(R u84 Z1215 84),Z2664,Z4071,(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z227 65),Z1529,(R Z3097 u188 188),(R u65 Z227 65)⟩,⟨Z610,(R u98 Z1943 98),Z3756,Z610⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2270 u107 107) u112 112),Z3987,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1280,Z2745,Z4097,Z1280⟩⟩,⟨⟨(R u103 Z330 103),Z1659,(R u126 Z3220 126),(R u103 Z330 103)⟩,⟨(R (R Z670 u79 79) u109 109),Z2028,Z3898,(R (R Z670 u79 79) u109 109)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u126 Z2375 126),Z4028,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1375,(R u63 Z2821 63),(R Z4139 u112 112),Z1375⟩⟩,⟨⟨(R u1 Z424 1),Z1746,(R u63 Z3271 63),(R u1 Z424 1)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R Z2112 u107 107) u109 109),Z3920,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1158,(R u34 (R u18 Z2561 18) 34),Z4048,Z1158⟩,⟨(R u84 Z1425 84),Z2946,(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1430,(R (R Z2961 u123 123) u125 125),(R u65 Z27 65)⟩,⟨(R u65 Z446 65),(R u103 Z1779 103),Z3318,(R u65 Z446 65)⟩,⟨Z815,(R u34 Z2134 34),Z3926,Z815⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2620 u179 179),(R Z4056 u112 112),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z139,(R Z1494 u95 95),(R u63 Z3030 63),Z139⟩,⟨(R u15 Z531 15),(R u103 Z1881 103),Z3632,(R u15 Z531 15)⟩,⟨(R u84 Z950 84),(R (R Z2196 u47 47) u171 171),(R Z3950 u107 107),(R u84 Z950 84)⟩,⟨(R u84 Z1227 84),(R u84 Z2682 84),Z4077,(R u84 Z1227 84)⟩⟩,⟨⟨(R u65 Z238 65),Z1606,(R (R Z3119 u123 123) u128 128),(R u65 Z238 65)⟩,⟨Z618,(R u111 (R u103 Z1986 103) 111),Z3817,Z618⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R (R u45 Z2297 45) u47 47) u173 173),Z4009,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u18 Z1297 18),Z2753,(R Z4116 u107 107),(R u18 Z1297 18)⟩⟩,⟨⟨(R u103 Z345 103),(R u98 (R u65 Z1689 65) 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u103 Z345 103)⟩,⟨Z702,(R u103 Z2043 103),Z3904,Z702⟩,⟨Z1129,(R (R (R Z2460 u16 16) u47 47) u176 176),Z4034,Z1129⟩,⟨(R (R Z1393 u95 95) u123 123),Z2897,Z4153,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u84 Z1440 84),(R Z2990 u62 62),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u65 Z452 65),(R u34 Z1800 34),Z3328,(R u65 Z452 65)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z2154 98),Z3932,(R (R Z826 u79 79) u112 112)⟩,⟨Z1190,(R (R Z2641 u119 119) u123 123),Z4061,Z1190⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1499 u95 95) u125 125),(R u63 Z3037 63),(R u84 Z187 84)⟩,⟨(R (R Z561 u79 79) u107 107),Z1905,Z3639,(R (R Z561 u79 79) u107 107)⟩,⟨Z960,Z2229,Z3956,Z960⟩,⟨Z1236,(R u84 Z2693 84),(R Z4086 u112 112),Z1236⟩⟩,⟨⟨Z288,(R (R (R Z1630 u16 16) u31 31) u160 160),(R Z3123 u128 128),Z288⟩,⟨(R u45 (R u15 Z631 15) 45),(R u111 (R u103 Z1995 103) 111),Z3848,(R u45 (R u15 Z631 15) 45)⟩,⟨Z1025,Z2329,Z4018,Z1025⟩,⟨Z1349,(R u126 Z2787 126),(R Z4121 u107 107),Z1349⟩⟩,⟨⟨Z401,(R u34 (R Z1729 u2 2) 34),(R u63 Z3234 63),Z401⟩,⟨Z718,Z2056,Z3910,Z718⟩,⟨Z1145,Z2513,(R Z4039 u107 107),Z1145⟩,⟨Z1400,(R (R Z2909 u119 119) u128 128),Z4158,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1469 u31 31) u157 157),(R u126 Z2997 126),(R u1 Z103 1)⟩,⟨Z512,(R u98 Z1828 98),Z3495,Z512⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u98 Z2163 98),Z3937,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1202,(R (R Z2646 u119 119) u123 123),Z4066,Z1202⟩⟩,⟨⟨(R u1 Z213 1),Z1503,(R Z3093 u188 188),(R u1 Z213 1)⟩,⟨Z595,(R u98 Z1936 98),Z3670,Z595⟩,⟨(R u84 (R u82 Z997 82) 84),Z2242,Z3981,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1273,Z2732,Z4094,Z1273⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1655 u95 95) u128 128),(R u63 (R u45 Z3138 45) 63),(R u15 Z308 15)⟩,⟨Z650,Z2011,Z3868,Z650⟩,⟨Z1064,Z2342,(R Z4023 u107 107),Z1064⟩,⟨(R (R Z1366 u31 31) u155 155),(R u63 Z2811 63),(R Z4136 u112 112),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1736 98),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R u1 Z417 1)⟩,⟨Z722,(R u45 Z2076 45),Z3915,Z722⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R Z2539 u81 81) u114 114),Z4045,(R (R Z1154 u31 31) u151 151)⟩,⟨Z1407,(R Z2934 u185 185),Z4163,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1478,(R u63 Z3023 63),(R u65 Z126 65)⟩,⟨(R u15 Z524 15),Z1852,Z3506,(R u15 Z524 15)⟩,⟨(R Z938 u20 20),(R (R Z2191 u47 47) u171 171),Z3945,(R Z938 u20 20)⟩,⟨Z1216,Z2678,Z4073,Z1216⟩⟩,⟨⟨(R u65 Z231 65),(R u126 Z1530 126),Z3111,(R u65 Z231 65)⟩,⟨Z612,(R u98 Z1948 98),Z3765,Z612⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2271 u107 107) u112 112),Z3990,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2747 u119 119) u125 125),Z4098,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z332,(R u34 (R u1 Z1663 1) 34),(R u126 Z3221 126),Z332⟩,⟨Z671,Z2031,Z3900,Z671⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2377 u109 109) u112 112),Z4029,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1381,(R u63 Z2824 63),Z4143,Z1381⟩⟩,⟨⟨(R u65 Z437 65),Z1754,(R u63 Z3272 63),(R u65 Z437 65)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R Z2116 u107 107) u109 109),Z3922,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1167,Z2594,Z4050,Z1167⟩,⟨Z1426,Z2947,Z1426,Z1426⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
