import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (lf 90119) (lf 11879686315) (lf 66526426882073) (lf 3309929)) (node (lf 113811198713999) (lf 7852236853) (lf 128108608413863) (lf 119858981978166)) (node (lf 48929945346069) (lf 4094124061) (lf 16309182643) (lf 48929945346069)) (node (lf 12081004712) (lf 14832738445) (lf 3522847) (lf 12081004712))) (node (node (lf 10134610055) (lf 97318524510351) (lf 9150562459341049888920) (lf 3424633)) (node (lf 5570224147) (lf 1396146674501828630) (lf 132506789404873) (lf 1917034)) (node (lf 6107144219) (lf 12027736550504451858438) (lf 13872528070710125199448) (lf 6107144219)) (node (lf 127005875364007) (lf 63228026216531) (lf 3408183) (lf 127005875364007))) (node (node (lf 10403029131) (lf 97318524493969) (lf 14832853197) (lf 102264245534736)) (node (lf 99516071190675) (lf 66524279021593) (lf 15906726091) (lf 136354072559706)) (node (lf 981886983818403978) (lf 7047159881) (lf 1925307) (lf 981886983818403978)) (node (lf 12416589993) (lf 1089990970819895442) (lf 3162443) (lf 12416589993))) (node (node (lf 774704907479523466) (lf 100617462112403) (lf 1769632) (lf 128653061865496)) (node (lf 3691175943) (lf 33539064487963) (lf 13577380161132188991536) (lf 3691175943)) (node (lf 1288081172622163982) (lf 113813212455051) (lf 3187075) (lf 1288081172622163982)) (node (lf 102816082665643) (lf 12617996333166656897094) (lf 3359067) (lf 102816082665643)))) (node (node (node (lf 1204359) (lf 12685025453) (lf 14564384969) (lf 3457387)) (node (lf 927820697673220230) (lf 12148170901) (lf 127558852591782) (lf 1523770)) (node (lf 119307280490633) (lf 1679561) (lf 8121131123) (lf 119307280490633)) (node (lf 56628540153895) (lf 43435743043599) (lf 3211559) (lf 56628540153895))) (node (node (lf 13355901063) (lf 96768768688294) (lf 12765570287955624935450) (lf 3219847)) (node (lf 10134659219) (lf 101717107957911) (lf 136905372803273) (lf 117661569302606)) (node (lf 6107127827) (lf 127008023060679) (lf 136905641238745) (lf 6107127827)) (node (lf 1035923583082487942) (lf 12470404365078758055954) (lf 3522871) (lf 1035923583082487942))) (node (node (lf 13624270987) (lf 132503030800529) (lf 14832803997) (lf 119856431841296)) (node (lf 954848893111279762) (lf 136901614297269) (lf 1062978719843958954) (lf 131957099724906)) (node (lf 85837127663781805736280076) (lf 15638143177) (lf 7852630109) (lf 85837127663781805736280076)) (node (lf 15637881001) (lf 7852433491) (lf 3490127) (lf 15637881001))) (node (node (lf 3154255887) (lf 102816619585683) (lf 194620672491619) (lf 113260167282716)) (node (lf 118207768879251) (lf 1414163272303001626) (lf 16175169712) (lf 118207768879251)) (node (lf 2214830105) (lf 129206509461643) (lf 3326211) (lf 2214830105)) (node (lf 129205167055019) (lf 119311441748167) (lf 3490139) (lf 129205167055019)))) (node (node (node (lf 1543626759) (lf 15906218125) (lf 136903762043033) (lf 3375473)) (node (lf 97316511015049) (lf 16443187381) (lf 62129454243913) (lf 126456320278586)) (node (lf 6789122479188201341064) (lf 1630279) (lf 136905641320661) (lf 6789122479188201341064)) (node (lf 56628540137479) (lf 113813011087502) (lf 3408175) (lf 56628540137479))) (node (node (lf 756688309946753158) (lf 1450033) (lf 14832853195) (lf 3359103)) (node (lf 12013723795) (lf 101167352135830) (lf 1117020816129196200) (lf 133054732320846)) (node (lf 102814874558611) (lf 127008023044231) (lf 136905574121656) (lf 102814874558611)) (node (lf 3825541159) (lf 118211795902611) (lf 3522875) (lf 3825541159))) (node (node (lf 7453250302387237781643) (lf 32439284441139) (lf 6376087631) (lf 133050571571216)) (node (lf 1237015) (lf 136901614280857) (lf 13429734148749316948012) (lf 136355683172466)) (node (lf 8117414157133615939724) (lf 50033081294923) (lf 1711438234930479164) (lf 8117414157133615939724)) (node (lf 58827026571307) (lf 14295916693) (lf 3293523) (lf 58827026571307))) (node (node (lf 5301723147) (lf 1089971177462849682) (lf 15705358563) (lf 128653330300956)) (node (lf 118209782145171) (lf 12685107371) (lf 64329148424243) (lf 118209782145171)) (node (lf 10805813401) (lf 1679437) (lf 3547567) (lf 10805813401)) (node (lf 1053937981860438154) (lf 118761685926086) (lf 3514795) (lf 1053937981860438154)))) (node (node (node (lf 4764917767) (lf 1360113478899417102) (lf 16711885001) (lf 3506547)) (node (lf 792721505079378056) (lf 1499191) (lf 66528037642313) (lf 1687630)) (node (lf 7969822190145161576584) (lf 47834057990151) (lf 134706416484532) (lf 7969822190145161576584)) (node (lf 127005338443943) (lf 113813011087502) (lf 3522863) (lf 127005338443943))) (node (node (lf 2885902347) (lf 62125695688745) (lf 6241869901) (lf 3473791)) (node (lf 14161436819) (lf 1515577) (lf 1630362445917470794) (lf 126458467762266)) (node (lf 120409073868947) (lf 598087) (lf 1990891) (lf 120409073868947)) (node (lf 11879653543) (lf 133605092909203) (lf 3195205) (lf 11879653543))) (node (node (lf 95118293049483) (lf 63225610002451) (lf 778319) (lf 1245208)) (node (lf 5838675991) (lf 1116994424628740248) (lf 131957302050988) (lf 5838675991)) (node (lf 2214780943) (lf 58829979607051) (lf 1056889) (lf 2214780943)) (node (lf 58827831861259) (lf 14832803989) (lf 3424599) (lf 58827831861259))) (node (node (lf 96216999387275) (lf 4094074931) (lf 1612345848116297798) (lf 102266795671606)) (node (lf 963870386017198226) (lf 846779546229620890) (lf 1666395090623021106) (lf 963870386017198226)) (node (lf 160532187676712) (lf 7315496973) (lf 3408159) (lf 160532187676712)) (node (lf 4094009387) (lf 118211594469526) (lf 3424615) (lf 4094009387))))) (node (node (node (node (lf 155655) (lf 12684992683) (lf 14564384981) (lf 3342697)) (node (lf 113811198697611) (lf 7852171285) (lf 127558852821190) (lf 126456051843126)) (node (lf 48932092846103) (lf 103916399665309) (lf 133605898215603) (lf 48932092846103)) (node (lf 1368103) (lf 15906480269) (lf 3178789) (lf 1368103))) (node (node (lf 11208351879) (lf 97318524477583) (lf 50033349713947) (lf 3449251)) (node (lf 3422773267) (lf 1396146674501730326) (lf 132506789404841) (lf 1966192)) (node (lf 50029725442067) (lf 118211393167559) (lf 13872528070710125199416) (lf 50029725442067)) (node (lf 127005338427527) (lf 50033618214931) (lf 3424567) (lf 127005338427527))) (node (node (lf 11476770955) (lf 132503030849705) (lf 14832853149) (lf 1179664)) (node (lf 99516339626131) (lf 11511025036863824265240) (lf 15906726059) (lf 128658296356966)) (node (lf 981886983751221386) (lf 14564270279) (lf 1794235) (lf 981886983751221386)) (node (lf 11879653513) (lf 1089990970954113170) (lf 3342667) (lf 11879653513))) (node (node (lf 918828891648401546) (lf 133602945179827) (lf 14765719712) (lf 100066027552796)) (node (lf 5838659591) (lf 33539064422427) (lf 132507057856689) (lf 5838659591)) (node (lf 1288081172622131214) (lf 120410282221707) (lf 3195139) (lf 1288081172622131214)) (node (lf 96218878664843) (lf 12617996333166656897046) (lf 3391835) (lf 96218878664843)))) (node (node (node (lf 1204363) (lf 11879686285) (lf 16711885015) (lf 3539307)) (node (lf 2214731791) (lf 16443154611) (lf 127008761233574) (lf 113262180548666)) (node (lf 101715631349897) (lf 1745097) (lf 7852679253) (lf 101715631349897)) (node (lf 30239724199943) (lf 12322848423038629232654) (lf 3309863) (lf 30239724199943))) (node (node (lf 13356032135) (lf 96768768688270) (lf 12765570287405265141786) (lf 3375485)) (node (lf 12013707411) (lf 101717107859607) (lf 136905372803241) (lf 119860592590926)) (node (lf 3959644171) (lf 127008023109831) (lf 136905641238713) (lf 3959644171)) (node (lf 1035927981128999046) (lf 12470512451469814947858) (lf 3211577) (lf 1035927981128999046))) (node (node (lf 11476885643) (lf 797232803100295312) (lf 14832738461) (lf 126453501706256)) (node (lf 954862087250813074) (lf 101717107875993) (lf 1941613) (lf 136355146301546)) (node (lf 6936696433977169445004) (lf 14564270217) (lf 7852630077) (lf 6936696433977169445004)) (node (lf 15637749897) (lf 14564368595) (lf 3539279) (lf 15637749897))) (node (node (lf 5301739535) (lf 133603213631667) (lf 194621209362531) (lf 117658213859356)) (node (lf 100615582834823) (lf 1414163272302936090) (lf 16175136944) (lf 100615582834823)) (node (lf 2214830097) (lf 981897982156300426) (lf 3449251) (lf 2214830097)) (node (lf 129204361715851) (lf 119311441748119) (lf 3539291) (lf 129204361715851)))) (node (node (node (lf 2617368583) (lf 1433647) (lf 16711885013) (lf 3482023)) (node (lf 97317584773263) (lf 16443220149) (lf 62129454243881) (lf 128655343566906)) (node (lf 7969714099905612644488) (lf 47834058006599) (lf 136905641320629) (lf 7969714099905612644488)) (node (lf 10847144907794660253702) (lf 113813011087502) (lf 3440943) (lf 10847144907794660253702))) (node (node (lf 900812294115631238) (lf 26941189365777) (lf 990912328639266970) (lf 3383707)) (node (lf 14161207443) (lf 828762948696850582) (lf 1117024664621220008) (lf 136353267253326)) (node (lf 120407060603027) (lf 963883583378350214) (lf 136905573990584) (lf 120407060603027)) (node (lf 7046766631) (lf 133604958691475) (lf 3350935) (lf 7046766631))) (node (node (lf 86321394720907) (lf 63225610018867) (lf 778331) (lf 136349106503696)) (node (lf 1677910035) (lf 136901614182553) (lf 132507057873101) (lf 1677910035)) (node (lf 8117414155484147122316) (lf 58829979639883) (lf 1711438234930348092) (lf 8117414155484147122316)) (node (lf 58827831877675) (lf 14832836821) (lf 3342675) (lf 58827831877675))) (node (node (lf 3154239495) (lf 1089973376486105234) (lf 16242229475) (lf 133051376877596)) (node (lf 118209782145159) (lf 12550824107) (lf 1666395641519816786) (lf 118209782145159)) (node (lf 10805813393) (lf 6241755211) (lf 3383707) (lf 10805813393)) (node (lf 1053944578930204810) (lf 972895731106496662) (lf 3162467) (lf 1053944578930204810)))) (node (node (node (lf 9597689991) (lf 1360113478899384334) (lf 14564270233) (lf 3539315)) (node (lf 792721505079361672) (lf 31339772698647) (lf 13282160193960348811304) (lf 1753174)) (node (lf 7969822190145161560200) (lf 56630151012359) (lf 136355885252788) (lf 7969822190145161560200)) (node (lf 100616656707719) (lf 7583948817) (lf 3162419) (lf 100616656707719))) (node (node (lf 5033385995) (lf 62125695688721) (lf 6241869853) (lf 3506559)) (node (lf 7748434236364146507923) (lf 66524279136309) (lf 1630362445917470762) (lf 128657491050586)) (node (lf 120409073868939) (lf 5973286983) (lf 1990875) (lf 120409073868939)) (node (lf 12416524455) (lf 1089990970954121427) (lf 3227973) (lf 12416524455))) (node (node (lf 112710479093899) (lf 11289668611578937106450) (lf 1802456) (lf 117657945423896)) (node (lf 47832447000599) (lf 1116994424628641944) (lf 130307833036972) (lf 47832447000599)) (node (lf 1812127759) (lf 12175328513094859710474) (lf 1056881) (lf 1812127759)) (node (lf 10994520702001000833034) (lf 16443416725) (lf 3473751) (lf 10994520702001000833034))) (node (node (lf 113809185431691) (lf 7852171315) (lf 1612345848116297766) (lf 1490998)) (node (lf 963870386017198214) (lf 1548349) (lf 16443662563) (lf 963870386017198214)) (node (lf 1417385) (lf 14832738507) (lf 3440927) (lf 1417385)) (node (lf 7315234859) (lf 1777753) (lf 3457383) (lf 7315234859))))) (node (node (node (node (lf 141838208024582) (lf 11611234445) (lf 136903762043093) (lf 3391851)) (node (lf 113811198697607) (lf 12416622771) (lf 127558852821158) (lf 128655075131446)) (node (lf 101715631349911) (lf 103916399599773) (lf 1099011914909499570) (lf 101715631349911)) (node (lf 30239724216359) (lf 1062970472097464460) (lf 3195173) (lf 30239724216359))) (node (node (lf 13355835527) (lf 96218744414351) (lf 12765570287955625001034) (lf 3506553)) (node (lf 5570256915) (lf 1396146124410372118) (lf 136904835915977) (lf 1982578)) (node (lf 50031738724379) (lf 127007486189767) (lf 13872528070710125068344) (lf 50031738724379)) (node (lf 127005875298439) (lf 63227757748243) (lf 3473719) (lf 127005875298439))) (node (node (lf 10403045515) (lf 132503030849681) (lf 121510733455517) (lf 113259361976336)) (node (lf 99516339658901) (lf 11511308765289616048152) (lf 130307900137643) (lf 133056342933606)) (node (lf 51131384569883) (lf 15638012103) (lf 133056612221114) (lf 51131384569883)) (node (lf 15637815465) (lf 5973385299) (lf 3440975) (lf 15637815465))) (node (node (lf 918828892453707914) (lf 102816485367955) (lf 1859683) (lf 102265050841116)) (node (lf 5838921751) (lf 32439015923739) (lf 16175169768) (lf 5838921751)) (node (lf 1288081172219478030) (lf 129207314800843) (lf 3260675) (lf 1288081172219478030)) (node (lf 129204361732267) (lf 12617996333166656798742) (lf 3440987) (lf 129204361732267)))) (node (node (node (lf 9799024774) (lf 15906250925) (lf 14564384921) (lf 3260781)) (node (lf 3288473615) (lf 12685090997) (lf 1908841) (lf 117660227125306)) (node (lf 119309428072601) (lf 1745101) (lf 7852679221) (lf 119309428072601)) (node (lf 56628540203047) (lf 113813078204559) (lf 3309867) (lf 56628540203047))) (node (node (lf 7305658333200028598407) (lf 96768768655502) (lf 121510733439179) (lf 3391869)) (node (lf 14161191059) (lf 100617327796375) (lf 136904835670185) (lf 126457662455886)) (node (lf 6107127819) (lf 118211393151111) (lf 136904835801273) (lf 6107127819)) (node (lf 1035927981531652230) (lf 120410953392339) (lf 3391803) (lf 1035927981531652230))) (node (node (lf 13624369291) (lf 1080961228892078224) (lf 995415378645057692) (lf 128652524994576)) (node (lf 954862087519248530) (lf 136901614297257) (lf 7584194667) (lf 133057014022256)) (node (lf 8117288054694580748428) (lf 1044953874296258696) (lf 7852499005) (lf 8117288054694580748428)) (node (lf 1400875) (lf 14832804051) (lf 3162451) (lf 1400875))) (node (node (lf 43433863553039) (lf 133602945163411) (lf 194621209395299) (lf 119857237147676)) (node (lf 118207768879239) (lf 1414162721943142426) (lf 1990771) (lf 118207768879239)) (node (lf 2214797329) (lf 1053955576194228362) (lf 3482023) (lf 2214797329)) (node (lf 837765199746654346) (lf 119311441649815) (lf 3244381) (lf 837765199746654346)))) (node (node (node (lf 4764852231) (lf 25841409253391) (lf 14564368537) (lf 3391859)) (node (lf 792713258540826760) (lf 16443154581) (lf 66527500755017) (lf 131953878499386)) (node (lf 7969822190145161576596) (lf 56630687899719) (lf 136905641074869) (lf 7969822190145161576596)) (node (lf 10847144912192706764806) (lf 13893189774) (lf 3457327) (lf 10847144912192706764806))) (node (node (lf 900812294652502150) (lf 62125695688749) (lf 1810525) (lf 3408255)) (node (lf 12013756563) (lf 101167352037526) (lf 1925227) (lf 119861129461846)) (node (lf 102814874558603) (lf 1035941177416278150) (lf 1121530463204868280) (lf 102814874558603)) (node (lf 7046832169) (lf 133605361377491) (lf 3547567) (lf 7046832169))) (node (node (lf 95117487743115) (lf 32439284424723) (lf 6376054863) (lf 100065759117336)) (node (lf 1677910023) (lf 833265998702641304) (lf 132507057873069) (lf 1677910023)) (node (lf 8117414157133615890572) (lf 50033081278475) (lf 1711438234393477180) (lf 8117414157133615890572)) (node (lf 58827831894059) (lf 16443449557) (lf 3359063) (lf 58827831894059))) (node (node (lf 5301723143) (lf 1482805) (lf 16242262243) (lf 1425454)) (node (lf 819738705199775878) (lf 12550824091) (lf 1666395641519816754) (lf 819738705199775878)) (node (lf 10805780625) (lf 761933) (lf 3391773) (lf 10805780625)) (node (lf 1417261) (lf 118761685926038) (lf 3309923) (lf 1417261)))) (node (node (node (lf 11208302727) (lf 1360112928808026126) (lf 16711884953) (lf 3252619)) (node (lf 1812127763) (lf 30239992635415) (lf 13282196226605859799080) (lf 1785946)) (node (lf 1269787) (lf 12027664488512367419398) (lf 2039929) (lf 1269787)) (node (lf 127005875314855) (lf 1728595) (lf 3277107) (lf 127005875314855))) (node (node (lf 5033517067) (lf 97318524526737) (lf 12839352759550854397980) (lf 3539327)) (node (lf 15944596496403) (lf 66524279136297) (lf 1630362445917274154) (lf 131956025983066)) (node (lf 981870491076804746) (lf 7047028807) (lf 1990843) (lf 981870491076804746)) (node (lf 11342766217) (lf 981902380739747986) (lf 3211591) (lf 11342766217))) (node (node (lf 95118293082253) (lf 11289920813158069854226) (lf 14765719712) (lf 119856968712216)) (node (lf 3691175955) (lf 1116994424494424216) (lf 1974385) (lf 3691175955)) (node (lf 1288047087359016974) (lf 120410416455883) (lf 8658034801) (lf 1288047087359016974)) (node (lf 10994736874783114616842) (lf 1761367) (lf 3490135) (lf 10994736874783114616842))) (node (node (lf 96216999387271) (lf 4094107701) (lf 1612345848116068390) (lf 113261912113206)) (node (lf 963870385950048390) (lf 4094124085) (lf 16443662547) (lf 963870385950048390)) (node (lf 1482921) (lf 15906480331) (lf 3473695) (lf 1482921)) (node (lf 4094042157) (lf 66526426882121) (lf 3506535) (lf 4094042157))))) (node (node (node (node (lf 1138823) (lf 15906218155) (lf 119311441764505) (lf 3441003)) (node (lf 783705509597364358) (lf 12685058227) (lf 1044962122311188646) (lf 131953610063926)) (node (lf 119307817394325) (lf 178126521466952) (lf 2007157) (lf 119307817394325)) (node (lf 56628003282983) (lf 1695823) (lf 3309861) (lf 56628003282983))) (node (node (lf 11208417415) (lf 792729753094504590) (lf 12765570287955625000986) (lf 3187075)) (node (lf 5570453523) (lf 101717107957927) (lf 136904835915945) (lf 2031736)) (node (lf 3959644179) (lf 113812943986823) (lf 13872528070709319761976) (lf 3959644179)) (node (lf 819750800968704134) (lf 63228026183699) (lf 3506487) (lf 819750800968704134))) (node (node (lf 11476787339) (lf 132503030833297) (lf 121510733389981) (lf 117657408552976)) (node (lf 117108525703317) (lf 101717107974297) (lf 15772442795) (lf 136354877866086)) (node (lf 85837127663781805736280084) (lf 13490512009) (lf 8657805373) (lf 85837127663781805736280084)) (node (lf 12416524425) (lf 6241820755) (lf 3457359) (lf 12416524425))) (node (node (lf 1171471) (lf 133602810945683) (lf 63229100089443) (lf 1277980)) (node (lf 100615582834835) (lf 1414163272303001642) (lf 132506990739632) (lf 100615582834835)) (node (lf 1318945) (lf 120410416439435) (lf 3293443) (lf 1318945)) (node (lf 102816082649227) (lf 12617996332616565440534) (lf 3473755) (lf 102816082649227)))) (node (node (node (lf 1105927) (lf 15906349229) (lf 136903762043081) (lf 3285391)) (node (lf 88520417992841) (lf 12416622741) (lf 66528037642343) (lf 119859250413626)) (node (lf 119309428007049) (lf 14228750536) (lf 8121131061) (lf 119309428007049)) (node (lf 56628003266567) (lf 13893189830) (lf 3326251) (lf 56628003266567))) (node (node (lf 110511187435657) (lf 96218677297294) (lf 121510733439131) (lf 3416479)) (node (lf 10403111059) (lf 101167352135846) (lf 1080992019110232232) (lf 128656685744206)) (node (lf 6107389979) (lf 127007486173319) (lf 136905574121688) (lf 6107389979)) (node (lf 3288670247) (lf 133605092925651) (lf 3506491) (lf 3288670247))) (node (node (lf 13624500363) (lf 1466419) (lf 6376087639) (lf 131951059927056)) (node (lf 954862087519273109) (lf 136901614297241) (lf 7315742765) (lf 136355548954736)) (node (lf 8117414157133615939732) (lf 1663051) (lf 1711438234930479196) (lf 8117414157133615939732)) (node (lf 32438747504683) (lf 16443416787) (lf 3277139) (lf 32438747504683))) (node (node (lf 3154239499) (lf 837769598330101906) (lf 133606435250403) (lf 126454307012636)) (node (lf 118209782161559) (lf 12685107379) (lf 64329148555315) (lf 118209782161559)) (node (lf 88521223381137) (lf 1053962173263995018) (lf 3514795) (lf 88521223381137)) (node (lf 1053944579064430763) (lf 118211661586583) (lf 3318163) (lf 1053944579064430763)))) (node (node (node (lf 2617434119) (lf 1360113478899417126) (lf 136903762026649) (lf 3424627)) (node (lf 792721505079378060) (lf 9002857885867424759956) (lf 66527500754985) (lf 136351925076026)) (node (lf 7969822186296669536392) (lf 56630687948871) (lf 136355885498580) (lf 7969822186296669536392)) (node (lf 100617059377319) (lf 13893157006) (lf 3506479) (lf 100617059377319))) (node (node (lf 5033287691) (lf 26941189333009) (lf 6241869909) (lf 3441023)) (node (lf 14161240211) (lf 100617260679318) (lf 59930564976683) (lf 126458199326806)) (node (lf 120407060603019) (lf 1035945575462789254) (lf 136904768684216) (lf 120407060603019)) (node (lf 7046897705) (lf 120410953375891) (lf 3178821) (lf 7046897705))) (node (node (lf 112709673787531) (lf 63225878470707) (lf 778327) (lf 102264782405656)) (node (lf 3691192343) (lf 1116994424628740264) (lf 132507057627309) (lf 3691192343)) (node (lf 2214813719) (lf 58829174300683) (lf 25636634718) (lf 2214813719)) (node (lf 58827026554891) (lf 16443482325) (lf 3408215) (lf 58827026554891))) (node (node (lf 5301985295) (lf 3825639475) (lf 1892455) (lf 136351119769646)) (node (lf 963853893275631750) (lf 12550758555) (lf 1666395641519685682) (lf 963853893275631750)) (node (lf 88521156264080) (lf 7315628109) (lf 3522845) (lf 88521156264080)) (node (lf 3288703019) (lf 118761685827734) (lf 3342691) (lf 3288703019)))) (node (node (node (lf 13355786375) (lf 97318524510375) (lf 136903761928345) (lf 3375481)) (node (lf 3422740499) (lf 1396146674501828646) (lf 136905372803303) (lf 1884262)) (node (lf 3959660571) (lf 12027736546106405347334) (lf 66528305946681) (lf 3959660571)) (node (lf 100617059360903) (lf 50033618231379) (lf 3309875) (lf 100617059360903))) (node (node (lf 9597722763) (lf 132503030849709) (lf 14832853205) (lf 100065222246416)) (node (lf 86321931657363) (lf 66524279136281) (lf 1630361895557480490) (lf 133055537627226)) (node (lf 981886983818403986) (lf 860233) (lf 1925339) (lf 981886983818403986)) (node (lf 15637749927) (lf 1089988771796639890) (lf 3342663) (lf 15637749927))) (node (node (lf 112710479126669) (lf 102816619602099) (lf 1802400) (lf 126454038577176)) (node (lf 5838659603) (lf 1531963) (lf 62129722695729) (lf 5838659603)) (node (lf 1288081172622163990) (lf 129206509478091) (lf 3162371) (lf 1288081172622163990)) (node (lf 10994736881380184383498) (lf 47834326425623) (lf 3539287) (lf 10994736881380184383498))) (node (node (lf 113809185431687) (lf 7852204085) (lf 1612345298024710182) (lf 117659958689846)) (node (lf 1253401) (lf 4094124077) (lf 16309313715) (lf 1253401)) (node (lf 1482925) (lf 15906611405) (lf 3490079) (lf 1482925)) (node (lf 7315365933) (lf 48934106505241) (lf 3178857) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b4e321823b0ce9 0x164a36ac0690431 0x4bc0af45938c46 0x1b6604083948daf) (w 0xe5a310c6230c41 0x11bc24146db8042 0x1b7e24785208dbb 0x15ce2b986310aad)) (q (w 0x17ea318c6330c61 0x1b8e23f86e18ada 0x155c318c6310c3d 0xe3a373c6df0dcb) (w 0x6fc25946e98656 0xc3c1b0800c8dd7 0x1892376c323065a 0x1141ca46258ade))) (q (q (w 0x1bc61af83948ddf 0xe5a2c0c5710b01 0x7a411746f380fe 0x1bde0c682168deb) (w 0xe5a37cc19f0569 0x18ec2ab46fb8046 0x1bfe2bf856f0dfb 0xe5a380c3110731)) (q (w 0x1c1603387038622 0x862383c12f02c1 0xcac35c470983aa 0x189c2cd470b8d6a) (w 0x166e0bc825d0b06 0x1c361a284810961 0x154228dc2910a35 0x143e2ac850f05fa)))) (q (q (q (w 0x16ea387c28504dd 0x10f418385ed0c3a 0x16ee0d08484887b 0x19d433d869f093e) (w 0x11822f6c6a70d46 0x1074230461d8836 0x171e30985c68e23 0x168a2e4c5f10b91)) (q (w 0x4dc006456b8ad6 0x18cc2f041338266 0x1c4e2b785ae8bc3 0x15e42d6c62f0b59) (w 0x1c4e38985e88e2b 0x1c5e09881350019 0x155a2f0c5e10c55 0x15b42ca46378c6e))) (q (q (w 0x504005813e8e33 0x50622b869a827f 0x169a312c6250a49 0x188c2ec45a78ade) (w 0xf9438dc57b0bb3 0x187c31985d48e3b 0x18ce2b5857a8bab 0x155c2ca86130c71)) (q (w 0x166238fc21b0b2b 0x18942ee45998ae2 0x17162ec85c48c4b 0x18b2390c1a1056d) (w 0x15bc2bf47238c5e 0x16ac31485848adf 0x16dc183472582f2 0x1ca61db83f48e4f))))) (q (q (q (q (w 0x175c395c62f0bc5 0x572397c4270e5b 0x1564353415d8c66 0x1cce19583968e63) (w 0xe5a39ac0e9022d 0x164c2d147378106 0xe3c02480868b27 0xdec18745a3872e)) (q (w 0x58a39cc45f071e 0xd841ca473b8e3a 0x1cfe0d084888e7b 0x13c3a0c1a1045d) (w 0x20c1cb8395066e 0x1a741d086a48e87 0x1d1e2a1853d0e8b 0x1d2629f85390e89))) (q (q (w 0x8aa066c2890199 0x13923a5c08303ce 0xec41fa474d89ae 0x18ea203c4070e9f) (w 0x15fe2bf863b8be2 0xac23a8c6ff02c5 0x13aa3a9c0e704d2 0xcbc1cb47558692)) (q (w 0xc040ea82ea8eaf 0xb6c0be82d88eb3 0xb6e311861685b3 0xe5a30bc4cb09d1) (w 0xcb4016475b865a 0x1d760148396805b 0x157a2c9c5930439 0x142c1875f8c4e)))) (q (q (q (w 0x7440eb876182f2 0x185631786148ec7 0x123b2c1d50439 0xe522afc5610abe) (w 0xac1cb456186ce 0x1da628484f68ecf 0x16423b5c20103e5 0x75433b45918c5e)) (q (w 0x2bc00646778d2e 0x16c23b7c0210edb 0x14242a945718ae2 0x1dc60c6847e8b63) (w 0xe3a2b6c56d0b49 0x1dce18785a58646 0xafc06b815d0541 0x184c304415d84ae))) (q (q (w 0x80c104822a8c13 0x1dd60dc822a8c27 0xba22b6c56d0bf5 0x18bc30245fb84ae) (w 0x1de62b882e68eef 0x13aa2c8c5910c09 0x189c2e646058462 0x170631385c08b9b)) (q (w 0xc3a15fc2bf0d4d 0xfe41fa83230806 0xd7400683b70ef7 0x1df6229869d06ce) (w 0x3422983670d39 0x114c34e477f81e2 0x5043bf877c8f03 0x1dfe22c86988efb)))))) (q (q (q (q (q (w 0xc8c1fb477d8efa 0xf3422d47838812 0x1dec18787858796 0xd743c047878f06) (w 0xfe41e58409061e 0x9c0a0802b07ee 0x1df622c86990efa 0x1e2601580230722)) (q (w 0x1dfa3c5c39b0d45 0x188c2fc47898f12 0x188e19583988bf3 0xfa4187844108b5) (w 0x1a641c783ad0646 0x1e3e220830e8f1b 0xe3c02283230866 0x10fc22d4791872a))) (q (q (w 0x2040d447938806 0xe5415881770376 0x10cc09980b508be 0x1dec195840d0882) (w 0x3407883f907ea 0x1a743c687930f22 0x1e2422c869908a6 0x199a3bec1410efa)) (q (w 0xf4c18747898602 0x10cc22087728f23 0x13ac26c47738f26 0x110403083850a7e) (w 0x1e4c3b9830f0266 0x20419184530d3a 0x6fc1ca838f0106 0x6b40d5817b0372)))) (q (q (q (w 0x1860a086e90efa 0x184011802b0721 0x1e0c34c40618efe 0xe162d28698835b) (w 0x1840a0878d0f01 0x1e4c187406188b2 0xc8c229869d06ba 0x1dce3bf80610282)) (q (w 0x1a8c3bec39b0c85 0x100c1ae830e8f1b 0xedc1f884590d32 0x1e043b980610282) (w 0x1e4e0308049001a 0x1a741db840907e1 0x1dcc0a0879308a6 0x1860308049001a))) (q (q (w 0x1dcc22c83970d31 0x5fc126406180c2 0x8c3b983968f27 0x12c2030c77f00c2) (w 0x1dce27284e9038a 0x1e562018409061d 0xb23cbc32d07f1 0xc3c00683f70696)) (q (w 0xd9c1d683b70dda 0xd74030877b06ba 0xc3a016c4590d32 0xb40a046ed8832) (w 0x1e541f9402d8f02 0xb41c6842d0282 0x502016c78106ba 0xd74016845b0f2a))))) (q (q (q (q (w 0x5ec16e402d8f02 0xb6016877e871b 0x1a221f9c79508b5 0xe3c34c477b83aa) (w 0xc3a3ccc02d08b2 0xa4428c479b879a 0x6b23cec52f0a6e 0x1104187814108b2)) (q (w 0x5020d6c69d087e 0x57433d479f87d2 0x5a429d82b70d4a 0x103420586590d4e) (w 0x4e405a83f50d12 0x340a08667016e 0x19c01280450266 0x1e640168061072a))) (q (q (w 0x1e3a030c11d0d3a 0x1843bf4133887e 0x10cc3cf845a80c3 0xb434e8061035a) (w 0x1492016c4530f32 0x10b41c240618802 0xc3c1c3832307e2 0x5762208795087e)) (q (w 0x6b634f84670d41 0xe420aec15d0efd 0xa41f8879506ba 0x1a643b780af001a) (w 0x10cc1ae83f2870b 0xb422c8699070a 0xd8c1f9438582ba 0xd8e1c2815d0866)))) (q (q (q (w 0x11641f9c3950d31 0xe141b1804d008a 0xfac0ae845a86c7 0xa8a016c363005a) (w 0x1e020aec47d0ada 0x724257402d805a 0x12f21b1c52f0a66 0xb40a043858c12)) (q (w 0xac40dd81a8805b 0x102c2304141856e 0x143af85b6885b 0xe6c35e443f860e) (w 0x1084230456d8c92 0xcca2dbc309061a 0xe0404a475f8686 0x115c06c815e8edf))) (q (q (w 0x1e0631785788eff 0x14242ab86310a49 0x18c639586348a4b 0xfd23c7c557084a) (w 0xdfc26d47998816 0x1e8626684b88f3f 0xd1e00f83470069 0x127c27541c7838e)) (q (w 0x178e3c085e28f47 0x1e0609784290dae 0xe7e1d1839f087d 0x1e9620d8415061d) (w 0x10a2376c4130dd9 0x1e7a3d3c3530242 0x1ea627584e5041a 0xfe23d5c11f02bd))))))) (q (q (q (q (q (q (w 0x1dd411747ad8656 0xe5c01185a28eeb 0x13602686ee8f5f 0x15fe2ab857f02c1) (w 0xd6c2b485b30b85 0x169c2ee46ef800a 0x1bfc0af45a78542 0x1ece03587508f63)) (q (w 0x58a1c9c0670725 0x57a3dac3e30e36 0x128c242471d8e3a 0x18ec2ee47b7833a) (w 0x1b5a31dc3e50aae 0x18d42ab46ff8dfe 0x18b6316862f0c6b 0xe5231dc0e50c75))) (q (q (w 0x17c42ee47b980f6 0x1eee0ba84608bbb 0xbb43dec5710c79 0x16d42d447bf8aae) (w 0x155c150863d0b53 0x1f0e0ba80868f83 0x1f161f8802907e9 0x1f1e1ca8025071d)) (q (w 0xba23e4c2cf0a65 0x59c22f47cb8602 0x1f3e1fd845a8f9b 0xfc23e8c5a90549) (w 0xcda3e2c7c5066a 0xd8a3e9c38f0f8e 0x102c22d47d58816 0xac401381a88faf)))) (q (q (q (w 0x4bc3df47d9855e 0x1f76072815e8fb7 0x11e23efc37f08b5 0x70415a47e1891e) (w 0x1f960ce84848fc7 0x120c242802b0665 0x1fa6197848a8fcf 0x1bae24186eb0915)) (q (w 0xbb23f5c49f0a5d 0xd7c3e947ed825e 0x12ba3f8c30f0fdf 0x18e42ab47f3837e) (w 0x11fc0d9849c8c73 0x102c3e247f588f2 0x17a62f885e88fef 0xa822f8c7bd0aad))) (q (q (w 0x100c3e247bd81ca 0x17c62f882e88ff3 0x109a3fdc3fb08c1 0x1182318c5570c62) (w 0xfc23fec45f07a6 0x127c27247ff8656 0x200e03581609003 0x1b7a066c0ab0199)) (q (w 0x3a420346df8aba 0x1b5e22986d6880f 0x1ce2402c44908b5 0x159c00247398612) (w 0x15a62b480048acf 0x122b1c5630009 0x160c0bc40058aca 0x160e2c281788acb))))) (q (q (q (q (w 0xc1a0bcc58702f1 0x18f42ab43078b72 0x15d631785748aaf 0x17ca2bbc5b50aed) (w 0x18a42b145858c4e 0x160e31485828ac7 0x1832183c629060d 0x183c00245878c1e)) (q (w 0x16d62f785d0800b 0x163a2b3c5ef0acd 0x16cc2b4458f8b66 0x16ce0df870c8ad3) (w 0x1e022dcc4570fb9 0x1c3a145d188a6 0x17ce22b863a8bdf 0xe2a306c37b08b5))) (q (q (w 0x171c21583e702b6 0x18dc31c872b0bb2 0x12c4275460f8c6a 0x189e26d820d02f6) (w 0x4943e546298ee6 0x18ee154870e8c5f 0x117a00ec01d0351 0x1cac31a463d886a)) (q (w 0x1c3e1a9878e8e1b 0x5023a1c37f09d1 0x1f4a3c0c0090166 0x17141c5478f86ba) (w 0x1f2e09085b88b8b 0xe3c3eec04906dd 0x83426d4807872e 0xe52404c4e509d6)))) (q (q (q (w 0x1784214480b869e 0xc0421d81250aaa 0x203628887ea8bc3 0xef2407c43b0f4d) (w 0x5cc22f48118166 0x122240ac44b1027 0x4843bf48178306 0x206e24f87a89033)) (q (w 0xfe240ec1b9055d 0x1cb41f1481f8662 0xe8420080d9084e 0x10942f485fc9043) (w 0x17f61a9831708f2 0x1240038337072d 0x109a412c36f1047 0x18be2a9862f09e2))) (q (q (w 0x32278c4f10aa5 0x1ac2bf48278046 0x10ec092862e8aff 0x20a618b84788c5f) (w 0x20ae090843b084d 0x17923c0c0b90f01 0x13342a7482d85b6 0xfc405983c0905f)) (q (w 0x1284241483187ee 0x20d61a284e49067 0x207a1b6c37d06d9 0x1424417481f81e6) (w 0x122c1a28484905f 0x20e618b83e0906f 0x20ee18583291061 0x128618484a11011)))))) (q (q (q (q (q (w 0xc3a41ec26b055d 0x69a222c447088a 0x111e24284830056 0xadc15a828504e5) (w 0xca420783f6907f 0x210e26984e49083 0xc3a422c4a9061d 0x120a202c40f080a)) (q (w 0xd0c3f34847894a 0x105c18748498906 0xf5c3ce4417883e 0x212e24f87eb083f) (w 0x213618584a90f39 0x69a427c5190a65 0x121c01381bb0556 0xaae194853707ee))) (q (q (w 0xca631b82db09e5 0xada243c1c109d5 0x123423e44f384d2 0x214e164853290a3) (w 0x215625382cd0a6d 0x146242bc37b0fad 0x20e242cc4af02fa 0x144c42948398742)) (q (w 0x216e06b815e90a7 0x18ba42ec35f071d 0x55c213462f8602 0x217e195848282af) (w 0x21861c783430fa5 0x14ca431c46708f1 0x1b6c1fb48658a2a 0x17041ad46db865a)))) (q (q (q (w 0x7c08b45c18e4e 0x20c2393c3370052 0xe3a433c30b0646 0x62423d4869864a) (w 0x3940b14189892e 0x21ae1888478892f 0x1b5a3c8c37b0f21 0xda41ca486d8b02)) (q (w 0xee407883f490df 0x21ce1be84e490e3 0xe5a3f7c3090fdd 0x1f7619586e90fba) (w 0x189a43ac0e50dad 0x4bc213462786fa 0x21ce439880890ef 0x2022313c6270ee5))) (q (q (w 0x14ec29c8807068a 0xdec3cd48798612 0x1b9637285268f37 0x202212dc59d04b5) (w 0xd7423c887b891a 0x21f61cb83950622 0x1fa20ecc1d9097d 0xd3c3e3487f834a)) (q (w 0x220e1e583c09103 0xcac1fb80b30ffd 0x2dc05787ac910b 0x120c1a486ea910f) (w 0x211e19288469113 0x14c2445c1b9034d 0xf8a446c4a7059a 0xe841f0488f8742))))) (q (q (q (q (w 0x3641d087b49123 0x109439683e68f6b 0x1c4e38982ea9127 0x213244ac431071d) (w 0xd0c403489789da 0x226e1eb830e9133 0x139244ec57105d5 0x122a44fc30f06fe)) (q (w 0x120a3d7c32b0f5e 0xf5428c48a1893e 0x229614985309147 0xaba453c125084d) (w 0x2cc00648a985de 0xcb41fb48ab804e 0x22be0418394915b 0x22c6093812b0ad1))) (q (q (w 0x22ce094812d0acd 0x11262258449061d 0x88c44548b588b6 0x1f4116488b8046) (w 0x22de11f822a80fb 0xef21ccc0830731 0x6ac11748b98796 0xe8439747758eea)) (q (w 0x1dac117472f9122 0x36439d48bb845a 0x22f642186ec8e77 0x204245fc1990909) (w 0x171441c48118796 0x1cb41f045c5862e 0x20543d2472d8856 0x30c098814e9183)))) (q (q (q (w 0x23160df81aa9187 0x1d62463c1990451 0x114c0b04759824a 0x60c11748c98242) (w 0xcb403f83909197 0x107e20f852e919b 0x21663ce885906c5 0xfda29ac5070a69)) (q (w 0xfda467c3f11156 0x2c400648d19106 0xfd41a1833491a7 0x7e43b048d587f2) (w 0x23660d082b491af 0x120c24581bf034d 0x1e5c1e583f691b7 0x164425e48dd865a))) (q (q (w 0x1646195848a897b 0xac246fc32b11b5 0x6a40be81bb04e6 0x23441fc48e1907e) (w 0x63c0c3876091a3 0x238e11d8640830f 0x13da472c25709ed 0x166410b44f78c2a)) (q (w 0x239e12b829e842f 0xfda474c3e9072d 0x20fa475c349068a 0x122a476c8e10046) (w 0xe5a477c023004a 0x1212404c809068a 0xbf417348f1893e 0xdec1b748f384a2)))))))) (q (q (q (q (q (q (q (w 0x23de1a2833691eb 0x51a47cc343066d 0x13d205ec123017a 0x12a4272412388ce) (w 0x23f61cd864091f7 0x191603b80690c89 0x1d422cac5950439 0x63438f48ff80ee)) (q (w 0x240607283e28e3f 0x240e345811f0cd1 0x1a623bcc7790aad 0x159c2c6490580ee) (w 0x11441341db83b6 0x9c2413c22b0452 0xf02483c2f90a7a 0x602217c42f079a))) (q (q (w 0xe6c34c490983c2 0x1a72486c6431217 0x81c274490f86a6 0xa1415382d69223) (w 0x20dc19942d78376 0x1a7c18b869a9227 0x7040dd8228922b 0x2466188848a922f)) (q (w 0x22ea48dc3cd0779 0x178248ec22f03ca 0x1e5423045e186a6 0x24860cf82b6923f) (w 0x2342491c4810a5d 0x2c448348d18a7a 0x119c341492585f2 0xd541a8839e924f)))) (q (q (q (w 0x24a61c0806286a3 0x24ae184830b0899 0x68c116492d88be 0x11d4242492f91de) (w 0x8b2498c5410a7a 0x11ca499c021004e 0x1fca239c4c90a72 0x24d629885330692)) (q (w 0xf5418587f30a6d 0x11823f9c9350a32 0x11c0f9493782ce 0x6ec0bd8917045a) (w 0x123c27049398382 0x139e24f84e69277 0x13aa49ec4ab09d5 0x121c29b493f8486))) (q (q (w 0x25061a98428890f 0xf0441880090669 0x25161a484b29287 0x12ea4a3c52d0392) (w 0xd0c36e494983aa 0x129c24246dd8692 0xccc00483bc9297 0xcdc1bd88068667)) (q (w 0x1b8c31c494d8fa6 0xe8444946e388ce 0x1a5c20086569127 0x253e01588ce8d2f) (w 0x1f124a8c28b055d 0x8a24a9c3f1068a 0x2c41394955808e 0x8b24abc2b5055e))))) (q (q (q (q (w 0x1e94230495592aa 0x22a6454895692b3 0x256e0e281bf0459 0x20224aec8f7072d) (w 0xdbc1ca48098612 0x5a442d495f8612 0x163e2c785c290b7 0x25622e1c44308bd)) (q (w 0xfac40849618896 0x10be05b842e9023 0x16c2461c3031185 0x115c48045b18ab2) (w 0x223e227888e9203 0x24824b1c1e5116d 0x11443d3492181e6 0x20ae229882a8f4f))) (q (q (w 0x203a401c4591005 0x114c383480f88a2 0x20e622888388e0f 0x20624b2c40f1075) (w 0x115c24b481982d2 0x1ce61868738892f 0x1b9a410c44f1041 0x156429246e78aba)) (q (w 0x1e3e184878e8a4b 0x1ed2396c44f0e59 0x115c39d47b588a6 0x17f622a85fc88af) (w 0x3ea307c4590c1d 0x224207cc0f90012 0x103c43340fb889e 0x22462a188d08e77)))) (q (q (q (w 0x1c3a417c55d105d 0x113c397470f88a2 0x171622a85c48e5f 0x20fa449c44f1125) (w 0x142431248d1833e 0x119c23d462581f6 0x25a61b2839492cf 0x25ae01584811189)) (q (w 0x8a44aa820703e5 0x25be18484da92db 0xfda236c5f708d9 0x8415a4971866a) (w 0x25be4b784b092e7 0x9b40c081e30019 0x133425d497584c6 0x25e64af833692ef))) (q (q (w 0x11d24bdc04f0729 0x20dc259497d898e 0xc4439f44b3890a 0x16ac161497f891a) (w 0x1e4422f42c38b06 0x14c414582b08b57 0x1b1424786d09303 0x1b46489848a8d8b)) (q (w 0x12fa489c3530855 0xd943e3498386a6 0x2616057813c86cb 0x2524c3c38300c9) (w 0x10c422d49898102 0x262e2a084748863 0x1e524c6c0ef0561 0x684259498f8896)))))) (q (q (q (q (q (w 0x264e12f81809323 0x2162064c0c9052d 0x119c414499587ae 0x265e11083949053) (w 0x15a24ccc48f0a45 0x914115499b81aa 0x267e01482b4933b 0x9c0cd89930561)) (q (w 0x268617982b6804f 0x25ca4d1c401111d 0x97c28c49738046 0x67c11749a584d6) (w 0xbe405782b0934f 0x87c27549a984d2 0x25be4b784ea9357 0xaba4d6c0f10561))) (q (q (w 0x11c4bd49af8342 0xad40ce899292f7 0x18b42d849b18562 0x128c275462d8ab2) (w 0x26d609c88269367 0x26de29888a30a6d 0x324dcc2570541 0xe5c36d89bb8092)) (q (w 0x26f61f880b3071e 0x26fe16482cd0301 0x19b24e0c261055d 0x58438389c3823e) (w 0x75425e8708938b 0x111e24f8446897b 0x15ea4e3c5990e11 0x270a4e4c4f505b6)))) (q (q (q (w 0x35c32d49c3825e 0x6340ae465b81ca 0x253e003894e82bb 0x1a324e5c1210cc9) (w 0x19fa346c65701b2 0x195632d865501b2 0x155a32dc18d11cd 0x3941514217842e)) (q (w 0x6c413f81788cff 0x3a4076800c84ff 0xb4416480f481db 0x145a4e6c00b000e) (w 0xe8447249cf87aa 0x1b4e36986a291cb 0x1c24342818d0d85 0x13344a446c38436))) (q (q (w 0xe360bf838c93a3 0x255a389c7130851 0x17d423549d389da 0x1fa60d187e893ab) (w 0x256e242895b0965 0x1ee24ebc06712d1 0x182425d47b986ce 0x276e041822a93b3)) (q (w 0x22aa190c5bf0641 0x4ac2af45bf86ce 0x277624f85309157 0x252a4efc41d0a65) (w 0x22742ab494b8332 0x278611f8180913b 0x132c40049e38486 0x2306460846093cb))))) (q (q (q (q (w 0x10a24f3c1830549 0x157a25bc555096e 0x1e94231455f81c2 0x231601188c493d3) (w 0x13aa4f5c17508c5 0x95c2f849ed8952 0x26662ae899893df 0x11ec23f833d0939)) (q (w 0x27c61bf830e88ff 0xa923aac4e90eaa 0x22aa4f9c21d02b6 0x27d62b288ab824e) (w 0x27cc17f818b030a 0x16643df82e711e6 0xbfe2ab85710b52 0x1bb22afc0dd0abd))) (q (q (w 0x23ce230845f0882 0x1de24f9c6ed08c1 0x112c4f9477983aa 0x159a4fbc45f0897) (w 0x1d524fcc07300de 0x914274475587a6 0x13ac26b884493f7 0x754173484589d2)) (q (w 0x255449988d293fb 0x27fe0d088d9055e 0x1fca323c0690c8d 0x13e23f9c9350516) (w 0x7cc114493588ce 0x7243f24a0192aa 0x18d43bb84be8fcb 0x180c23f4a0388ce)))) (q (q (q (w 0xa1c14682ae88ff 0x281e2218812940b 0x27da504c0770e0d 0x65c4ab4a0b82e6) (w 0x283e0ba845e941b 0x602508c06b092d 0x1222509c303060a 0x185c3674a158622)) (q (w 0x83c10484e68c2f 0x19d44828750841f 0x2866042822e942f 0xa5a50dc3a11055) (w 0x129c2444a1d820e 0x28861eb89a4943f 0x288e0f0823d0455 0x285215fc2bf0cb1))) (q (q (w 0x1dc0b14a158306 0x65c1164a2581b2 0xdcc3774a278482 0xc7e2de831e8ddf) (w 0xdb2514c4ab09c9 0x3321b6c04f098a 0x10d40a940cd87b6 0x28ae2c088c8898b)) (q (w 0x240e47f89030f61 0x14da516c19d12ad 0x3943404a2f893e 0x4a421f46b58d6a) (w 0x28ce2b788c89463 0x4f600380090279 0x532066c0cd0235 0x19dc365411b80be))))))) (q (q (q (q (q (q (w 0x164e2c982a48cef 0x3251ac9a50a65 0x60251bc471034a 0x141c4724a3985a2) (w 0x760de801c9477 0xb1251ec51313b9 0x60c48c42c58e4a 0x1a240ea87da8e4b)) (q (w 0x1fb23edc24f04d6 0x55c44747ed83aa 0xd6421541578742 0x8040c04919825a) (w 0x29060c68966947f 0x17aa211c42309f1 0x7543644a2b9456 0x28ac40746c98d2a))) (q (q (w 0x238e4718694901f 0x1f74374837d09d1 0x290e03d83969457 0xfda522c0550129) (w 0x4bc3204a479112 0x58c0af80690c92 0x292e079800c9493 0x4dc2194a4d81e2)) (q (w 0x1b3629286cc826f 0x1ba2523c32b148d 0x1bac3ff883b0b7e 0x16fe259832b1112) (w 0x1b3a375c17d1459 0xfb43af46cd8d9a 0x484347475f8052 0xac0d447ff8cca)))) (q (q (q (w 0x1eac36b866c945b 0x6740e28484949f 0x846108898694a3 0x2462369c2130da5) (w 0xb244c0491988a6 0x15762ae893a9303 0x2892460c16f1181 0x116447f445588aa)) (q (w 0x116622c857e91ff 0x21f20abc44f02ad 0x11444a0444f92d2 0x15fe2ac862488a3) (w 0x1f6a312c2471089 0x1334326445388a6 0x81c0c047db89c2 0x24ee06c87aa90fb))) (q (q (w 0x18124a0ca2108b5 0x8ec3264605893e 0x10824c3c1d50d92 0x25623fec4610ffa) (w 0x1ae2220ca0f0882 0x28961f2888f062e 0x1ff2529c56f1389 0x16de2db84611132)) (q (w 0x96a3fec2690019 0x1494362425b800a 0x47c3bf46c58dca 0x25be4b784e89133) (w 0x1b32437c08310dd 0x24ec33746c58d8a 0x197e35b86910cbe 0x11ca35bc39b0c95))))) (q (q (q (q (w 0x5f450646cd932e 0x291c0df85be9277 0xba20dfc85f0b22 0x11622dfc301023e) (w 0x253c15b4459825e 0x16240018194929f 0x9e40d785830b36 0x1fb4175821d03fa)) (q (w 0x1672001c1d50e12 0xa0c12e84d10b0e 0x15542a981cf06f2 0xbac0a48147017a) (w 0x198418085bf0876 0x1c6400140bd8ce2 0x4bc2bc857d0b5a 0x7f640e87d88293))) (q (q (w 0x2822141c18312cd 0x26b21bcc0770292 0x65c4aa44d184d2 0x155613689ac8aa7) (w 0xe5a2bec0f10e51 0x3c40a0458392f2 0x2e441f458784d2 0x14e43504589856e)) (q (w 0x1a2c37f86aa8b37 0x1a7448986988b3b 0x20c2b046618d42 0xf6e1ed81528e53) (w 0xf0418583cb12e1 0x1fb603c899c8fb3 0x1a8240ec3a11269 0x244e34f86a50dc6)))) (q (q (q (w 0x154a3ecc7d911a9 0xdf43b945538486 0x2356403838f0612 0x24d612181970451) (w 0x1a623c0c78111c1 0x119c4c148e1922a 0xfec1fa49158d32 0x25e61ae86ec92e3)) (q (w 0x265e0cf80851175 0x2446e83c10f2d 0x237603d81768f2f 0x141420584030a35) (w 0x102443344038aaa 0x1556078800c8a37 0x2912433c15302ed 0x283603d8181048e))) (q (q (w 0x1eba442c8850019 0x1baa3d7ca2b0126 0x222c27446eb8fca 0x164439987dd06fa) (w 0xd7c3ca4a458dd2 0x1ba41bd87dc8f2b 0x26564ca83628fbb 0x13ac1a681c30061)) (q (w 0x295624f8848948f 0x127c24281b91279 0xebc3fb4447888e 0x1dd21d7c40b101a) (w 0xb42b947f783ce 0xafe15f867a8ae7 0x1564092870d08a1 0x1a7433386a10d32)))))) (q (q (q (q (q (w 0x203601686a70d12 0x2032291c5590a45 0x203629c853d086a 0xb43618a530b2d) (w 0x5da49ec689120a 0x19d411f82451472 0x13a42998231127a 0x11343e287df09fa)) (q (w 0x20341d7881b0956 0x24ac29e85390f52 0x156c2f044fd82ce 0x1a743508699099a) (w 0x178601686a30cce 0x19a433684510ce1 0x16b439582eb0602 0xb44e18a4f0af2))) (q (q (w 0x203629c85e08cdb 0x5d42c0885b0cad 0xe6c3d386410bd6 0x1a4c33286950242) (w 0x203433c868f0d16 0x14f429c843509fa 0x16cc15b44fd805a 0x16ce1fa83f70a02)) (q (w 0xfd40068501129d 0x1aea280c8711496 0x19dc0ea8559017a 0x5da05ec9c30cea) (w 0x16b439180bd0fda 0x19b42bc81cd0aea 0x16cc06880ef149e 0xa6429e853909da)))) (q (q (q (w 0xb426e81670a02 0x18940778176817b 0x12ac19a818107ee 0x1c1d7881b10a6) (w 0x1ea405e85390f52 0x13f4280892b0a72 0x14f4344880d086a 0x1ac32440bd88c2)) (q (w 0x167401686ff0ea2 0xb443b4335805a 0x13f636b85e3075f 0x12a406887310669) (w 0x5cc3d4844911d6 0x1a8219ac46102ce 0x190a280c5d106a6 0xebc2f585811006))) (q (q (w 0x140406883f5073a 0x5cc34c856d025e 0x2f419a843502ce 0xcd623085390a7a) (w 0x1cc432080d10f65 0x59c0b988eb0952 0xb422484610f52 0x11840b988fc8a03)) (q (w 0xcd434585010d2a 0x2f629e8539017a 0x190a19ac02d0df9 0x1d644018675048a) (w 0x16042b8812f0cce 0x1a8409784510bd6 0x10243aa84490d3a 0x14e405e8699086a))))) (q (q (q (q (w 0x102422485e08a03 0x140628080bd0a72 0x19622b6c02d0e19 0x11242bac66702d2) (w 0x2f4280840d0812 0x4941808712817b 0x14061a98409805a 0x2f629e80bd0d11)) (q (w 0x16522cec5130fd5 0x18ea2cac02d031a 0xb3c4c645b38162 0x17862ad86a28ba3) (w 0x1e8231dc17308c1 0x1f0433d464186a6 0x1fe2336c02d057e 0x1b41c54677879a))) (q (q (w 0x1a64350864306a6 0x20ac3344693805a 0x1f60d1807c8cd3 0x1a56029805d03e1) (w 0x122a37ec199143d 0x32198c3310346 0xf5c1b1470d83ce 0x18de01686368e27)) (q (w 0xac2318c02d0c61 0x19dc4a147599022 0x20ea33bc0bd0f8a 0x15523d3c449131e) (w 0x57a2aac2b71242 0xb40b1415f805a 0xf8601683e082c7 0x5920b0c02d02c1)))) (q (q (q (w 0xb42144165805a 0x109e01684268853 0xf92212c02d0849 0xb41f343e5805a) (w 0xf8e01683e287cf 0xe2a215c02d0855 0xb43a8438b805a 0x149601685248ea3)) (q (w 0x155a3d5c02d0f55 0xb431a4557805a 0x18e601686388c6b 0x1ec23dfc02d0f7d) (w 0xb431747b1805a 0x1f0601688a68c5f 0xca2371c02d0dc5 0xb43734329805a))) (q (q (w 0x1f1601689c48dcf 0x17c2316c02d0c59 0xb425b45f1805a 0x1de60168778896f) (w 0x280a17fc02d05fd 0xb410b47ed805a 0x1c7e016871e842f 0x22723fcc02d142d)) (q (w 0xb43d9480d805a 0x204601689ee8f67 0x2892362c02d0d89 0xb4527485b805a) (w 0x22760168a4890ef 0x1b9232fc02d0cbd 0xb448146e5805a 0x23f60168912914f))))))))) (q (q (q (q (q (q (q (q (w 0x1c72330c02d0cc1 0xb437f471d805a 0x1bfe01089a6805b 0x2092481ca330669) (w 0x209627487d306fa 0x3442f5858102bd 0xd3c42b87870852 0xc4403384568f0f)) (q (w 0x1c72489c38f072a 0x4cc33b471d81b2 0x24f62ee83e48cef 0x250e205897910c1) (w 0x19622d3c5a707c5 0x1a6c33d85a701b6 0x1d663ac85048b4f 0x253e03383970c89))) (q (q (w 0x169c2ed82e50709 0x14141ce83e10e5a 0x132c0c082850592 0x13ac272820d0382) (w 0x10741fd82b90a5a 0x1022172c40b0d36 0x160443a44098876 0x36c1f285a78bbe)) (q (w 0x271c2e5472d82ce 0x8fc33a869300da 0x189442286430462 0x19ec3ac82630302) (w 0xb9429884ab0e5a 0xfec34c88e106a6 0x196434e840b0d36 0xb9623886a1083a)))) (q (q (q (w 0xe5c2e5c02b133d 0x1d64136800d12e6 0x1a4e0ea86f68c4b 0x28642ef86750b32) (w 0xc4419b802b07ca 0x9bc0bf824a8e5b 0x164a137c009010a 0x8fc33a81d5031a)) (q (w 0x9bc00682670302 0x19c33d8689049e 0xe742d383e284cf 0xe5c04982670a0a) (w 0x189433d80db0e5a 0x8c43b584ab0a5a 0x2184412882310e6 0xfec238869f05ca))) (q (q (w 0x1a74205869b0832 0x1a8420e865902ce 0x59c48942678d12 0xa8c50a83e484df) (w 0x182c30385a90bb2 0x29541a984650972 0x19ec06d826f0d32 0x132c26b81810592)) (q (w 0x13ac43982b90382 0x99c24f89dd1002 0x10741fd86590d42 0x102c34d853d0a72) (w 0x117c376853b0d3a 0xd4c03684bc84cf 0x190c43084cb0d32 0x92443984e50cea))))) (q (q (q (q (w 0x1a8434481810486 0x1b627582310d3a 0x602124c74d0dd9 0x13ac03684850372) (w 0x14e429e84fb0492 0x14a4289840b0a76 0x5b422b406d84ce 0x1b6036845a8493)) (q (w 0x36433d82cf0cb1 0x104c22d426781ca 0x5b4321406d80da 0x1b603686a484df) (w 0x14bc272851113e1 0xd3c3e9869885cb 0x23d2204c4090a02 0x12f64a687d3000e))) (q (q (w 0xe2c23e80671195 0x11442f385c70dc2 0x75433a88e106a6 0x1a240928409039a) (w 0x1a6434f86a10cce 0x206c24684bd0813 0x112429c853d05ca 0x1a7403684350d4a)) (q (w 0x12a429c87a8897b 0x12f603686a5097a 0x1a7429c853d0811 0x112443084e5091a) (w 0x10643c886a5086a 0x1b4376837f1002 0xc8c5234409897a 0x11240b981710952)))) (q (q (q (w 0x1e6c1f844bd8816 0x4843c343f1871e 0x5dc074800c89af 0x32280c6d90106) (w 0x19ec43880ef11ba 0xfd42808675031a 0x17e4213847d073a 0x23242bc857b0e56)) (q (w 0x19c33381670242 0x135c36d8461072a 0xfc4188869f0cce 0x24ac172848d093e) (w 0x118436d8167097a 0x1a94204840b017a 0xb9634e806d086a 0x602204c71b07cd))) (q (q (w 0x27b447d81c1041a 0x12a429785370a26 0x1a9417281330832 0x4cc22d406d80da) (w 0x8e01181aa85cb 0x109a172c94305c9 0x8aa25ec5790e56 0x19a226bc229118a)) (q (w 0x140635486ab0742 0x164e0af86d71395 0x113622d87430899 0x1e9a2d3c06b02c5) (w 0xa4416a45e78886 0xb244a885328c0f 0x1bfc4c586d08c4b 0x23644ff89570402)))))) (q (q (q (q (q (w 0x1d5423046698342 0x9844d6471b88be 0x1d36078874e8e5b 0x14da3a7c0f31159) (w 0x23ac257476b87da 0x1e9e08f81608f0f 0x2772456c1c11275 0x3da462c2c912a2)) (q (w 0x10fa465c0070016 0x235a052c3c7014a 0x27401c80170362 0x58c0b0821b0432) (w 0x10fe13e85810b32 0x1e8a46bc3b70f59 0x139a106c801041a 0x16042ab44d589aa))) (q (q (w 0x18aa475c16511bb 0x258422f48f58ae6 0x25862d4867e92a3 0x1efa1a5c34b0069) (w 0x15ac33f498d83aa 0x8ec36a467f8af6 0x44e0b781128477 0x3236ac88f0d39)) (q (w 0x19624cfca190106 0x1ac32149a782da 0x271611f878a935b 0xe5a4e3c53d0d11) (w 0x67c3fe49cb844a 0x1824f7c2b50562 0x1864d185090baa 0x2ea2eac1a10915)))) (q (q (q (w 0x18c2067c3bb019e 0x10240b249a38742 0x27c61d0842a8813 0x10aa501c4670d95) (w 0x119c2fe45e38bc6 0x127c45e87ea8bfb 0x285e3708862942b 0x117c33381731359)) (q (w 0x171421284350876 0x20e42eb872b0742 0x106420987f10d32 0x22f424f869f07f6) (w 0x1784036853f0d3a 0x1716398840b0d36 0x4bc1d7854705d5 0x15042398689039a))) (q (q (w 0x15c439585c5069e 0x1a6441c85df0bae 0x127c1d0869f0fe2 0x14fc45e84d30d3a) (w 0x104c20c83fb00da 0x1cc4376840b0d36 0x218c34f45478bc2 0x21cc188848d093e)) (q (w 0x19c34c8395072e 0x59c32187b50b4e 0x206433389f7102a 0x177c2ed85810dc2) (w 0xfec03680d9111e 0x107432c840b0d36 0x1a842f087310dda 0xd7448945c58a8e))))) (q (q (q (q (w 0x199c40a86428bb7 0x1c7422b811f00d6 0x29542a188e10d12 0x1a6c1fd85db0d32) (w 0x11d420e86590816 0x59c03684ed0a8e 0x171434e813308be 0x178439886ed0832)) (q (w 0x115c20f845a88af 0x1cc42f0806d09da 0xc4406c88928a8f 0x24c0ba83970cb2) (w 0x1a7421a846100da 0x1cc42a384a90266 0x171622b85e108b6 0x11840bb82670e4d))) (q (q (w 0xdec18783d9116a 0x4cc34e83111126 0x12a43e9834f086a 0x116c425869b0a8e) (w 0x1cc422b806d09da 0x150433242678bc2 0x19c1ecc7c51192 0x59c2e28267072e)) (q (w 0x208c1b788b508c2 0x10942f5858106f6 0x13b442587d3069e 0x1a7403683a1086a) (w 0x1a6c2a384a90266 0x115c2f0845b0e62 0x19c1ec869c8b8b 0x4cc45a846102ce)))) (q (q (q (w 0x116c39885470952 0x2521ecc4570bc2 0xe5c47b8267003e 0x1714274821107b2) (w 0x10941b785eb0b02 0xd3c411837b0742 0x22d409987d30d3a 0x10d442585470952)) (q (w 0x178403684ed08b6 0x84634d84570e62 0x199a133c37b06d5 0x1cac2138689024a) (w 0x19ec07283e70bae 0x6040f6821f0c4a 0x28a42a084730402 0x212c21a87df0e86))) (q (q (w 0xe84276845708b6 0x1cc42f0806d0d3a 0x19ec3e4865883db 0x51c2fd83e70202) (w 0x17942bb85710bb2 0x1f04180872f0bd6 0xe8422b8667024a 0x1a7439885e100da)) (q (w 0x4042a086888203 0x99c0f6830f07ae 0xc5c21a846102ce 0x1a64276884b0d3e) (w 0x115c22d892b0422 0x1cc42f0806d0d36 0x1a2451d8100828f 0xf9c2eb86150a82))))))) (q (q (q (q (q (q (w 0x1a741d0816701ca 0x7b639885e100da 0xa2c23981eb03f9 0x14643ef874306f6) (w 0x4041eb852b061e 0x19ec2a0841f0d12 0x59c495814703da 0x1a7c18b843508c2)) (q (w 0x1b4276845b1096 0x1a6439885e108ae 0x4ca080c69b0422 0x13b422d8101109a) (w 0x1cc42f0845700da 0x40442684488203 0x115c03684ed08b6 0x1a82080c7310bc2))) (q (q (w 0x4cc34e83a10bfa 0x1a6c3d4848d0952 0x1a7c21a82110d32 0x1b4276845b1096) (w 0x40439885e108ae 0x51e4b181808203 0x212c33b86db0019 0x1b4276884d08b6)) (q (w 0x40439884570bc2 0x1d341648a0d03db 0xfc40e3841f0956 0x4140bb884b0cee) (w 0x14cc23083cd07ea 0x213445a845b07ae 0x115c03684ed0202 0x26220fec5e10e62)))) (q (q (q (w 0x273433a8065048a 0x19ec16a815d02fe 0xae40e3817703fa 0xfd429980d1020a) (w 0x118418683cd07ae 0x12ac246869f116a 0x19dc1f88311083e 0x13b4080884d1096)) (q (w 0x116c2f0873100da 0xb440bb406588ae 0x8fc043415d8126 0x576049815d0302) (w 0x146414a873502ed 0x7b40ae80930a66 0x215c1ca80930066 0x4cc032844d061e))) (q (q (w 0x19dc36d8461116a 0x116c20f84ab1096 0x1b42768101109a 0x5762f0873108ae) (w 0xfd40bf8105109d 0x20c1e081770496 0xe54049815d0016 0x194187844d10ae)) (q (w 0x4cc20f86770956 0x118422d88b51096 0x13b422b8101109a 0x1962f0873100da) (w 0x1fba036c2d31471 0x40647d830f1002 0x1f2a082c60d06dd 0x11420aec1210bc6))))) (q (q (q (q (w 0x36c33d41c78bd2 0x20b421341ed8cb2 0x84624f87e683fb 0x1b0c348871f0cf1) (w 0xb461d0842684cf 0x1a3a169c3a107cd 0x18da16ac8770b26 0xf6627a836b85b6)) (q (w 0x11e21f8c1e50301 0x3641f14315862a 0x163c0ee44258802 0x7e401e837306b6) (w 0xbb417483af0856 0x186c30c85710bd2 0x1d420eec12f09f2 0x17741f342ed82da))) (q (q (w 0xdce47a855086b7 0xe2a213c0650669 0xf7e2e4816507be 0x28c2226c4f70c69) (w 0x10e421b842b1232 0x1c3c18c83130e56 0xe841a9860f0c6a 0x5941c483e68627)) (q (w 0xe1431c43198856 0xe2614688a4870b 0x115e29786070a6d 0xdca239c6090c71) (w 0x8a21b9c4cd0ab6 0x9c2011c22b0046 0x106c3dd44f78172 0x14ae03285728a33)))) (q (q (q (w 0xe522a3c1a31431 0x25422adc8731116 0x228c517457782e2 0x222c1cb458f93ba) (w 0xe161a983848b27 0x19822e2c8dd02c1 0xd4c21545d78e8a 0x19f434283a10bb7)) (q (w 0x147c47245e18d02 0x16a407289011372 0x179416d85d90bd6 0x261c471451f8742) (w 0x1a7a2f2c21b043a 0x24f419a45eb8fc2 0xe7c1f045fd862e 0xe5c1a1879087c3))) (q (q (w 0x102c33b4343872a 0x42c01846078fae 0xe5c0dd808f0036 0x118429b834d0912) (w 0x6e20c84a5064a 0x1d02018c4670651 0x1e4126410b91de 0x18b20ddc955045e)) (q (w 0x19431a434d8876 0xd0e1a184608c1b 0x19c2307c45f0102 0x11cc25f46198876) (w 0x3ec35a83e488e7 0x17ce03285f2897f 0x16aa33bc3fb0cf6 0xaca20dc4610836)))))) (q (q (q (q (q (w 0x86c08881830156 0x155c33b859901ce 0x194118869b001a 0x2174188840d0cea) (w 0x1fc03384610f4a 0x246307809100f6 0x1a94316843f0a49 0x10fe03285570d4e)) (q (w 0x1a7435281570d35 0xcd439585dd087e 0x10d4032843f8c6a 0x19de072867a8b57) (w 0x1a24090883d02ca 0x86c38481830cce 0x1942ab85990b02 0x103434e869b0d42))) (q (q (w 0x8c404885ab0cea 0x10341fd88c10882 0x19c5078461083a 0x1b22048c60f0cea) (w 0x75c1f084990a7a 0x8641f284e5002e 0x16642ee848d0436 0x1a9c2ab83350dca)) (q (w 0xe3c188869d0d36 0x107420683fb00ca 0xfec2d586a10cea 0xf8633a841d081a) (w 0x1941f08539087d 0x10d420e840d07f6 0xae433a837f06e2 0x183c11880670122)))) (q (q (q (w 0x11843d284410836 0x24620d8395141e 0x5921b8c243118d 0xf862df811f0e2a) (w 0xb2080c4d30201 0x23c08a441b81ae 0x1dc1c5408f822e 0x102c4ef80f6887f)) (q (w 0x26dc0e289548883 0xab4154825f04d6 0x19c06887508933 0xc2c1a48a3489cb) (w 0x97c13589b7095e 0x24d44f082288693 0x250429944af84be 0x6041a486690816))) (q (q (w 0xaa4257825f04d6 0x20c24c82ad03ce 0xf6623383d88933 0x23fa257c2f3045d) (w 0x207435445ab80ca 0x1aac35886af0d5a 0x16ac31b82db072e 0x1942a084750916)) (q (w 0x59c4fb85748c1f 0xb4e18b82d28cd3 0x12bc33a86690c1d 0xab4068824f0a86) (w 0xa407980eb12e6 0x12be13587fd0552 0x183e35286d50d35 0x105e202841701ed))))) (q (q (q (q (w 0x1aea334c16708c5 0x19c233cc6bf0246 0x19e409086730246 0x19bc09086b88247) (w 0x18343d886150246 0x141c510866900ca 0x1504068824f0a66 0xaa4135825f0b1e)) (q (w 0x228c22041238a86 0x1c13481230b1f 0x97c154826b095e 0x1c22085328247) (w 0x28841ed89a48883 0x22a409180590882 0x26dc255818105ea 0xaa412f826904d6))) (q (q (w 0x109a02cc2ad095e 0x216c3554123927a 0x89c0e2834887b7 0x9ac4db84990e82) (w 0x16415682a904be 0x19d424cc4af03ce 0x16c20b84628ce7 0x1c09a844902a2)) (q (w 0x277c20e80cc80b7 0x12b40e5805b0aea 0x288423140cd82ce 0x16c2ba89df083a) (w 0x26dc0668349094a 0x12bc12f826904d6 0x16e154816700b2 0x19cc34c80d10b55)))) (q (q (q (w 0x16a066c2ef00b6 0xda423a405b85de 0x13921b4c5910c46 0x2652231c06500b6) (w 0x163a272c76f082e 0x1c272845b000e 0x1a43ed864e89cb 0x184427286d30ea2)) (q (w 0x71425681cb0ae6 0x12bc06882690692 0x26dc246806500b6 0x9ac33a825f0552) (w 0x118c02c84990a82 0x19441d0864880b3 0x177432383e700d2 0x72e03284270ea2))) (q (q (w 0xc3c29983d7141d 0x1540288361082e 0xbcc17a83110396 0x150c245818101ee) (w 0x16425384a506d2 0x9a42a0847508c6 0x12bc00382ad01a2 0x9ac4db805b019a)) (q (w 0x126433a825f0552 0xb3425589b680ab 0xad44d887f280b3 0x9ac0c082cd00b2) (w 0x1c1a02cc05504be 0x93c2f8405b91ba 0x582066c0d10562 0x28f20a4c12f0292)))))))) (q (q (q (q (q (q (q (w 0x1d6442941cb8592 0x9ae16482630a26 0xaa6167841d0a6d 0x13aa156c0db07c9) (w 0xfb447c434992d6 0x6040cb8a0086d3 0x118e2408396882f 0x6a60d48a2d0df5)) (q (w 0xad2066c0cd0f61 0x3c41fc405580aa 0x1a7224cc32b0772 0x1a7c34d86a5103a) (w 0xf6435244a78d42 0xf6603286a10d3e 0x26ca256c4ab127d 0x15415744af8486))) (q (q (w 0x1396206845a80ab 0x163e0cd82cd00a9 0x6a22d1ca430b45 0x6960d2819b8336) (w 0x6a62ef858102c9 0x5ae333816b0c85 0x161a0b4c1691131 0x5d404845878012)) (q (w 0x1862ac80608123 0x168a2efc0b907e9 0xf7425f45a3800e 0x191e032866c897f) (w 0xda22acc5590d89 0x19447e43698052 0x193e05885de8c93 0x114a328c0650ff1)))) (q (q (q (w 0x14742ac445380ca 0xe09780028ab3 0x19b646f88ef0e65 0x19d2339c0670e65) (w 0x25f42454197832e 0x1aa60dc89b28cf3 0x1aae0b3814f0ae9 0x1ac632e80d70d01)) (q (w 0x50c09f804102a9 0x55635481a68083 0x69e45f81c5118d 0x1f8a2edc12f0bb5) (w 0x10435546a98372 0x1140a146ab82ce 0x2400580888287 0x1b0e097880c8d7f))) (q (q (w 0x1a22362c86d0c15 0x1a7434c864308b2 0x3a405d445980ca 0xfc0a181528d93) (w 0x106020814e8287 0x1d6a36ac99f045d 0x7ac36a46fb810a 0x26bc0d080e711a6)) (q (w 0x418f471591b2 0xf9c1ff85c1060e 0x1cac2ec842b111e 0x15e42bd84370872) (w 0x609786d709fa 0x25c04a816f068d 0x6c44d845a860f 0x127c4218a15117a))))) (q (q (q (q (w 0xc7e1e9889e8037 0xfd21a3c3d30e25 0x7ac0dd43d38822 0xffe1bb843c8377) (w 0x118450785190f21 0x205448f44378db2 0x10f62e881768873 0xee424c84710805)) (q (w 0x212a1dcc87104da 0x12da18fc49f063e 0x18d4361862b0e56 0x15d2201c12f0ae6) (w 0x277a27ec1670e22 0x270c3ff45c1859e 0x12f625e815e8ba3 0x175a361c41d145d))) (q (q (w 0xf7a2b6c0650ada 0x200c31f43df8ade 0xcd4072856f0cfa 0x75440645d78f62) (w 0x1a6422a86588db3 0x232424b86628e27 0xe5c02488848e3b 0x2f236dc6db0dd2)) (q (w 0x6c423d46e98a76 0xc3408041b7836e 0x9b405787208203 0x1cbe49386848e4f) (w 0xe2a24ec6030939 0x16340ef46038b92 0x1636163818083bf 0xbb2398c5190265)))) (q (q (q (w 0x15dc4d3473580ca 0x1d160b587438c86 0x323acc9690d39 0x31c08946f38de6) (w 0x36409086590cce 0x3ec1f3842b07f6 0xe8419a85dd0bd2 0x1f1c4b4834f0d3a)) (q (w 0xc3c352807f00ca 0xa403f869b0de2 0x7e1888327003e 0xadc1278543094d) (w 0x7c31a8615107e 0x1bcc197802b0052 0x1a7200fc00d00ca 0x22ec33a84530a76))) (q (q (w 0x166c15b853d096a 0xae03f83970052 0x1d5c015819f0335 0x7e00f800d00fe) (w 0x19d2015c48d10d5 0x269c3a8407f932e 0x31e03280d101d6 0x1de44c682fd13e9)) (q (w 0x31c11982b7049e 0x3c0348709046e 0x19434486390e32 0x190c10981a50d42) (w 0x10aa03fc00d00fe 0x19419a85e91102 0x1a941d08689025e 0x1fc1b2869d0a72)))))) (q (q (q (q (q (w 0x7c2a0807f801a 0x150c03f41138d36 0x5920cdc69b003e 0x246412d80a301be) (w 0xe84194827b00d2 0x119c0cd84a70d3a 0x17a430a887f0d3e 0x11d421386350ade)) (q (w 0xa6433a853d0d4a 0x190c006800f00ca 0x1a6c00f807f05be 0x268a0cdc1130d42) (w 0x96c25d80a30a92 0x1fb431c83590c12 0x11d4277887f0d3e 0x1a6c03282990d4a))) (q (q (w 0x1a7435082df001e 0x28640e6853d04f6 0xdac25341a5833e 0x69429e847510fe) (w 0xc434f41a580ca 0x194352847510fe 0x1a941d081a50d42 0x150c34d869d0a7a)) (q (w 0x7c03f81130336 0xe52018c69b001a 0x24018407f8c4e 0x843ae419b800e) (w 0x9ee29e898a834b 0x5da17ec37b0f8d 0x2342193c3d70b82 0x102c3a7432f8012)))) (q (q (q (w 0x1942ab43598336 0xdae003899686cb 0x1fda229c3c70755 0x199a253c0070106) (w 0x24da277c6a51436 0x189e2ba85c1881a 0x14660b585190ae9 0x9a43b485d103f9)) (q (w 0x43c15841fd849e 0x24dc3d283810136 0x244073816704da 0x4fa378c57502d6) (w 0x43c0fe80bb0ea6 0x1a7404d83a10212 0x4cc1c083bb0d4e 0x14643d28415083a))) (q (q (w 0x189c34d8167126e 0x5ac2ba809101ce 0x283c37886a5086a 0x14204dc16b0aea) (w 0x1341b0805712f6 0x15c4ac405180f6 0x7c03d8091012e 0x5ac2ba81670136)) (q (w 0x5f43c9401f8c4e 0x23bc0d1895a80af 0x12140e484b28137 0x43e075832e8213) (w 0x1c2437b89f913a9 0x1654235413f83aa 0x15940bc858513f2 0x274409f82350472))))) (q (q (q (q (w 0x164c2c8413f83aa 0x1b743c841fd8656 0xcac1c786db0fba 0x12ac24340bd817a) (w 0x8e606b86d6846b 0x2401489a1107d 0xd864be86790da2 0x272a1c0c75f08ad)) (q (w 0x10e220ac5910656 0x8a433a443982e6 0x1874099845e890f 0x118404887548957) (w 0x10aa28cc175141e 0x17a409487b10142 0x2143ab4585866a 0x127c4d588f08b27))) (q (q (w 0x8b41a483968c3b 0xab620082ac8693 0xe5436ec06702c1 0x1bce16782b08de3) (w 0xc661d180df0631 0x251237bc2850e41 0x110c22e47198816 0x1d56022876c8ea7)) (q (w 0xa3c46585e70285 0x1c840d082c7140a 0x27140c045e7935e 0x1c8c31786670bce) (w 0x5942bc85ad0e56 0x1a9429f869d025e 0x1e434c86430a72 0x1a24032800d0106)))) (q (q (q (w 0x26bc48b80d10a82 0x1d040d0822900ce 0x82c26245e78e42 0x60427783af0412) (w 0x1a9c2bc82c90e56 0x1a74097806102ca 0x14e429f87490d4a 0x4bc0d440618572)) (q (w 0x19620b2c69d0c1e 0x39c054869b00c2 0x19c3aa85e701e2 0x6843a08229122e) (w 0x3444d785410d12 0x22d40b541a98e42 0x20441b83fb0002 0x1a940b2869d070e))) (q (q (w 0x14fc1b08749098e 0x12d423b80670a72 0x1a6c06885410d12 0x39c32c81a10aaa) (w 0x1c840d481eb001a 0x1a74188857e8003 0x1004352853f0cf2 0x60416486a70a72)) (q (w 0x1964000822d0382 0x1554006869b01ce 0x6840d481e503d6 0x64d782b90e42) (w 0x1b920d4c16d02c5 0x12344df86a70802 0x247424486590d36 0xa401080eb1242))))))) (q (q (q (q (q (q (w 0x26bc15c8001000e 0x15040d080650e42 0xebe03286e48003 0x914321806b018d) (w 0xb9c0ff8564818f 0x18442b888ab09c2 0x1a8c2b985570f7e 0x12341d782c1018e)) (q (w 0x1a641188489039a 0x3c49980290dfe 0x20fc006811304ea 0x1a240d0806504e6) (w 0x3e2a08001049e 0xb743f284c7122d 0x15040d0826112ae 0x3a063c0ff0002))) (q (q (w 0x684063883f1196 0x3e28e80ff0a82 0x19c29f80d902c9 0x255c1668181123a) (w 0x1a240d0800b04c2 0x1a9c2a0869b0002 0x152c27a40c7801e 0x15c430a84e105ce)) (q (w 0x15cc2ab86350c22 0x122c0e6848d08ca 0x3401486ff0912 0x27fc35181bb0462) (w 0x5f40bf82c9118a 0x1a9c0638273107e 0x1a240d08065001e 0x15043528001049e)))) (q (q (q (w 0x19c06c8060801f 0x2ac0f2891d0452 0x9cc0c0800b016a 0x1a9c312885512ae) (w 0x68400783fb0802 0x150434d80010d12 0x1a741d081dc801f 0x1194321839b0a7e)) (q (w 0xb3c3518109047a 0x9844ab89e30302 0x93c34484b50342 0x150445686a50002) (w 0x59c2d340618cea 0x199c30d814b0b02 0x119428483e109ea 0x1d5401f86430d4e))) (q (q (w 0x231434c86d100ce 0x6ec38a8741048a 0xa1c14480d103d6 0x20fc006817f058e) (w 0x684456806104e6 0x1a6c000824f0d12 0x3c32c810f0d4a 0xfc201fc6750a82)) (q (w 0x27fc11482850596 0x6840078659007e 0x25d2007c6750002 0x27fc114892f0392) (w 0x251c2ef403f8342 0x8fc4ab82730b66 0x138c264406182fe 0x98400681bb0092))))) (q (q (q (q (w 0x16ec19880610302 0x14e445680010342 0x2722024c7410a82 0x5b435381630a12) (w 0x1e432c88c50c86 0x34446980ef0376 0x984142883f12e6 0x412781a10302)) (q (w 0x19c2a085390d4a 0x2e43d6890a80c3 0x9cc35186430b66 0x5fc11f823d12ae) (w 0x1d04024846500c2 0x14e445680010342 0x292c41f40498a82 0x1240f58a3f04c2))) (q (q (w 0x42a081a1115a 0x131c3f240498a72 0x8a414281e50302 0x14e4007804913fe) (w 0x633a81a10002 0x422007c57f0d39 0x423a81a109d2 0x243a024c67513fe)) (q (w 0x1a64368838b0afa 0xc4400086a10342 0x6a2030c6750baa 0x1644321869b01b2) (w 0x16042e380610102 0x14b432c85570c72 0x6840328049059e 0x11d447780670b76)))) (q (q (q (w 0x3433a89ff0002 0x88402388ef12da 0x19d400084750342 0x18600584408093) (w 0x196405ac16d0b4d 0x1b442ab80ef0b02 0x91432183950d32 0x20fc06880610966)) (q (w 0x2c027828b050a 0x8b445d8a3f000e 0x68403286eb0092 0xbcc33a800108ea) (w 0x150c200800e8093 0xb1c34d86a70cb2 0x79c48485550592 0x39c1c6400f8572))) (q (q (w 0x2d2030c1f3001a 0x196434c85570b02 0x11c1638643072a 0x25540278a3f048a) (w 0x344032810900c2 0x26bc01487e5001e 0x175418880490e42 0x684352800108ea)) (q (w 0x204137400f8cea 0x155436880b58ea2 0x28fc116895500ce 0x19416782c90cb2) (w 0x1c8401480d10342 0x1244d787e50baa 0x3c33a800108ea 0x1ecc3a18626801f)))))) (q (q (q (q (q (w 0x19404186990da2 0x190c068810b0e82 0x11d40d384b3048a 0x68400782290002) (w 0x100412440498cea 0x3c4073869b0cb2 0x9143218049001a 0x175418886a70966)) (q (w 0x42c0d381a10452 0x1d04033800108ea 0x1962024c675001e 0x3c407386d1016a) (w 0x34403381a100ca 0x20c03c890c816b 0x14742f680b5001a 0x42c23b82990092))) (q (q (w 0x3c3a0800108ea 0x36417640498cea 0xe6c34c85910d36 0x42432182cf0cb2) (w 0x6044f1823d0d46 0x12446c8721050a 0x1d0411481a700ce 0x6840328475001e)) (q (w 0x1962007c0010cea 0x1c8406880e70e6a 0x214041800d04da 0xf92024c675001e) (w 0x203c333408592fe 0x14ec374869d0286 0xb1c32c88cb02da 0x14f40c08a05051e)))) (q (q (q (w 0x1afc0448955047e 0x2d601086990c86 0xa144f184ff007d 0x1a840e480b50e42) (w 0x3c32180490002 0x116a01fc6750342 0x1c84465875f0dd2 0x8fc0c08263058e)) (q (w 0x94044855312aa 0x684007803f0e7e 0x9632180490cea 0x26bc4ff826313c5) (w 0x3c33a8025007f 0x190c02486990f16 0xe6c4bd8698804b 0x1cfc4d785cb11a6))) (q (q (w 0x93435481c50382 0x1d0410086430d46 0x19d40d08025045a 0x1c31180f68093) (w 0x117a05ac04f0016 0x2d407b86e910ce 0x1c005804b0086 0xfc163828f140a)) (q (w 0x90c0c082630e42 0x8b43a082010092 0x19d400781a1004a 0x2d629e88ba8093) (w 0x19d40d080250092 0x2d2012c00f0002 0x7042c6404980ce 0x13c03583f2816b))))) (q (q (q (q (w 0x68400786430092 0x19d401280670e82 0x1b144c140258002 0x1ba434e86990d56) (w 0x734027853b0c46 0x14f403c86890e82 0x435080f1149a 0x2d439080d1140a)) (q (w 0x6840848465051e 0x3c13189af0592 0x91411e82410302 0x212024c0250cea) (w 0x100419a86e50bba 0x196435380490d36 0x34415c80b50592 0x6041318721135e))) (q (q (w 0x19d4032823d0482 0x182024c025001e 0x52c2ba404f8a7a 0x182c2c0816302ce) (w 0x139c35184cd0976 0x26fc43e8203040a 0x27fc350804f0592 0x43938067039a)) (q (w 0x1c8405480e701a2 0x9b42aa86d108ca 0x8a44aa800f001a 0x1f40d0822d0102) (w 0x9633a80250092 0x27fc012853d1271 0x19d4000800f0092 0x9620081228003)))) (q (q (q (w 0x195a024c5390d49 0x14ec352404f8e0e 0x1e6284837280c3 0x1b6a03ec53d0d49) (w 0x119c32040858656 0x31e0ea82fe816b 0x95c1288255027d 0x18e406385990c12)) (q (w 0x1ac33e40c78aae 0x1004360406b8c7e 0xf941f383a10cba 0x3be06b865881cf) (w 0x3de258834511a9 0x3207fc06511b9 0x1524194410b809a 0x18e430484b90e1e))) (q (q (w 0x185a087c06506a6 0x1b2c36083850736 0x24a4461411380ca 0x4c418180c30296) (w 0x4fe0b3816b02fe 0x1e635080790d45 0x50e08689cf052d 0x1a7421d84030b35)) (q (w 0x15d418081670956 0x13c20a5c0650cce 0x15cc2f886310c56 0x12ac34e843b00ca) (w 0x15d4180811f02ce 0x52e0a586a50cce 0x596106859d0301 0x17120b6c14b138d)))))))))) (q (q (q (w 0x1a220d4c06500ee 0x4a418c414b8296 0x6ee2f586a28253 0x4de1b38445026d) (w 0x1a920e4c3b50d49 0x141435241dd8a26 0x7ae23786a483cb 0x11d20ffc4ed0a2d)) (q (w 0x140c352420389da 0x8a627d86a4840b 0xf0211ec4ed04e1 0x194293424989da) (w 0x956032852084a3 0xeea130c3b30d49 0x13b41df426389da 0x9ce27683c284e3))) (q (q (w 0x138213ac0650a9d 0x1942a8428780ca 0xb2e27685448583 0x1a92176c5110d49) (w 0x1943a8426d84da 0xcd6276879c8633 0x18da1b9c4ed1061 0x19431c439b80ca)) (q (w 0xed603287b08767 0x212a1ddc0650c5d 0x13b441d43bf89da 0xf0e27689648783) (w 0x1f0c4ed0e75 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15503646766),(1,52178324404540922302229504235372142606),(2,220453289410566),(7,133056410607662),(13,1121528814138876111),(14,126455515504777),(15,113811735674913),(17,8486322025807343861928),(18,544983388365463574),(19,6899911046515666509959),(21,1612416773058781282),(22,576510784042172438),(24,963884131992879242),(31,8966203114338980913327),(32,544759510679549847462585991314),(36,1925234),(38,13892804747),(39,86445058975838579231752206),(40,113813211979915),(42,1121499123901980838),(43,131953543487632),(44,1121499123834839212),(45,576510784042172430),(48,1794162),(50,129),(53,927841588460568591),(54,136901614207129),(60,1080992561550483516),(62,1532018),(63,74962293200719307370725518),(66,127008090284239),(71,65288783350142316842197135),(72,113811332997265),(77,9150666051479267565703),(82,28110587807869520008265734),(90,109412029935226482185691215),(94,1094501717876883671),(99,4722875448455370039343),(100,4949432886693967323635782427803794),(102,55617339787097661344317466),(103,329429556983314167756427346892381201023123),(115,846825948315481241548315213846),(118,118207768879242),(119,10200997911),(123,614091105900306089425457766568),(124,117659959230615),(125,12618090910408166268998),(127,287),(128,9187564045424532250829),(130,1053962174069301386),(132,9150666051479267647654),(133,113809856544902),(135,4243233075995502854223),(137,614088989689569187804467249169),(141,66498483964537087903039633),(145,48384350666774),(148,104584702257691367991533587),(153,14832853192),(155,8080619774019407945867),(158,119857237680263),(159,6899897515923695812641),(160,8486326530506415587462),(161,5030636810275790894306716908986516),(163,8892389088408227872910),(164,2312459644815663473045342135779342),(165,12483526689),(170,8892371075109162901638),(171,856757874586225719177231654945),(174,27506272499037494252404765),(175,157232310468630),(176,157232310468622),(177,157232310435854),(178,9187573055923462799528),(180,1288077326143430681),(181,10470162465),(182,16308731937),(188,222104838832168),(195,31131758528153741401669642),(196,13208413748962376736809),(203,100616656707630),(205,117661637206151),(210,13892771975),(211,1040455770481967273),(212,43433863675930),(214,128658296430691),(219,1612345298024603689),(221,13208949747138566045766),(223,74962330121229603585056975),(227,15827788350986566361114),(228,120410953375858),(229,9187573055923462529205),(236,13355924648406880313355),(237,17531121683048928624328710),(238,136905640812658),(239,14905446625006609326090),(242,1099002567986659442),(245,129208120270962),(246,100065759387671),(254,8523413693780991590577),(255,136355885252723),(257,15705333875),(258,124808731189362),(262,136905372786861),(263,1121528813870096557),(264,75264524642109967228846280),(267,576487143736950822),(276,16443531378),(282,136905372663977),(284,10551947470167238508569),(285,1360149213027319825),(286,819754100241612915),(292,981901281160478835),(296,1693419987324829752),(298,1693419988130267224),(301,17531416866987303042629638),(304,117112149532786),(305,981902380739747955),(307,6125867125761287662362824324538382),(309,9187573047676252905653),(310,100617327632498),(311,9663946777),(312,963886882650996851),(313,981902380672106611),(314,208914994790492),(317,1859771),(319,1819518574713471015),(321,13208620921142909927527),(323,1657386792527921200),(340,136904768413849),(341,616564265785070719723181252782),(342,12618117929805699014681),(351,136351656902713),(352,208914994790460),(353,2103172047373022330904),(354,4427475311459307946008),(357,128657491705971),(360,12765664863547799822362),(361,103367400792108542871592982),(362,10552519497145680920598),(363,136351858450599),(364,136351858475160),(365,3449203),(370,1121522765750984904),(374,136905641074802),(382,121509928083591),(383,4722632225487585665066),(387,60150553536432805996773516),(393,4722884455656772526159),(394,13208337187768711700553),(396,2147663886),(399,9187568552323835470024),(400,15053002578592818323462),(403,75263786691258582496936080),(404,576524531696156754),(407,8929061901823173116039),(408,1040455773166362759),(409,65894353330339971014918343),(410,1121523865061326963),(417,121509927714958),(419,9187559539076595622088),(420,8892262988718240293006),(421,977373488317800582),(422,544998782937825309),(424,27506272503543844001349638),(428,136903090692231),(429,1932092074401251350),(432,73148535446330701119840422),(433,9187577558973267247304),(434,432),(436,126458401448087),(437,8634008573885799587975),(438,130305953980587),(440,1085494515534741673),(441,8043753311868605218931),(444,2312459644815663563120083932143648),(448,616564264862611900152912478359),(450,4722852930459380867114),(452,136904768463029),(453,1504245711217672206),(454,136351858401432),(457,113813011087375),(460,932356186829086859),(461,420),(463,27506272503542194532073478),(471,66527433523256),(473,424),(474,2147696662),(476,8966171580347039801491),(477,114860719424482289627127837),(479,9187564043225978830963),(480,8523377665534265466995),(481,9187519000082476769395),(489,1121514518809354390),(492,1089999768120098866),(493,6937153602761000305435512970862614),(495,129660504260980009196535822),(496,9187460451637516640371),(497,1540279456911474710),(498,1540279456911376406),(499,1540278906820018198),(511,4021809092317688692764),(514,136903762043084),(515,118211795427475),(516,3210102802479558344718),(522,8523413693780991533227),(523,70729023460508926341406892),(525,4722776342875020197913),(527,1121529363693281496),(529,111829881506892948152139803),(530,1540297598853333017),(531,428),(532,1558296054712582170),(533,1558295504352788506),(534,16711868576),(535,133055739748507),(536,14698610891),(539,932341340871794833),(540,14429692049),(542,75263565195218960382132368),(543,1504245711217672239),(547,9187564043226314096814),(548,14832697501),(549,136904030027933),(550,576524531696025650),(551,108207753172554966517997666),(552,12765628834750780792858),(553,12470512455318239862802),(554,10551929466763308433433),(555,9187523502580377649304),(556,981897980947857440),(561,1049465720663236750),(566,224308023345251),(569,576519582752784426),(575,1010267275345448851108805279782),(579,96768433111086),(587,1288077325875019790),(588,8966158069548157690003),(590,15053083657681976754216),(592,132506856513737),(595,8486434621845811880075),(598,136905372328105),(599,132506654728361),(601,9150666051479267508390),(603,7708172342584394489531290641326106),(606,3394610782210772647958),(607,103371201177185291808202822),(616,968376736571383955),(618,9187564045425672847533),(619,8597218666330316988586),(626,14765711513),(633,842273746773524627),(635,1089987120515678387),(638,16711385121),(640,104580127140965141401460814),(647,1711434386102509621),(652,132505043935377),(653,1089990971021189321),(655,104878779481598909382877239),(657,1693419988130267192),(658,66528171720760),(661,413),(666,1121523865061097589),(675,1040445325121503367),(681,1085468127255666827),(682,7932924208295196278922),(684,8929305122037949988920),(685,72846414752956829064896679),(686,13577348635934797389872),(687,213858702778378),(688,120410415939723),(689,216055242899462),(690,213308745809960),(691,222652312666118),(692,224851335921670),(693,3449143),(694,8929278093848820244506),(695,3514655),(696,3547451),(698,10470228001),(699,1286297),(704,3547423),(705,579425459663930110096941596806),(706,576510785048805395),(707,8486470650642897944723),(708,8929174493463661822102),(711,1121499123834757255),(712,1040455773166624934),(713,127007485976711),(714,4722830383870988599310),(716,3547439),(721,113812742455435),(722,118211393175753),(723,1288072926284922897),(724,3547447),(725,43433863675926),(726,3416379),(728,1711434386572542012),(730,3318099),(731,74962034874235885305725080),(732,1288077325875019802),(733,1044962122311065775),(735,172627285393437),(736,14429659169),(737,14698152093),(740,3514703),(742,3187027),(744,119859250954267),(746,1040455772025577647),(747,62266394973584953698418714),(748,3449175),(749,12765628834200420999227),(750,3514711),(752,7018293144695921571928420030791706),(753,1292583126337929242),(754,747788327911460538984306098190),(756,3514715),(759,7896138818633998917771),(761,48384350666807),(764,3449191),(765,11585073225236054728730),(766,4722830402015615115286),(769,1932087675817869326),(770,136905372786737),(771,1121522765482541256),(772,3481963),(774,416),(777,103915594293390),(778,3416435),(780,1053928081825964123),(782,9187564043226314039467),(784,3449209),(786,1121515066753458342),(788,9150670556728431050952),(790,66528171753532),(792,576511335945879578),(793,2547999),(797,14496800913),(798,1310813),(800,13355951674954057736271),(802,113259361722383),(803,1116992773346967574),(804,1089999768119722022),(807,118761685672083),(808,113261374865430),(810,117659959230487),(813,93695994235173915207327791),(815,708171223601909577270332014624),(816,12766200861180406939674),(820,14765719585),(822,8523413693780991590574),(825,127008023109647),(827,12214525975),(831,1292580925569687590),(838,963872585039691799),(841,91277847448039477437923375),(842,8633859946850014077069),(843,9150422813659485626426),(856,981884784526180375),(858,981902378725490711),(859,1035907086716551247),(863,113259563843727),(865,1121528813870055577),(868,64987511238522682488291475),(870,71335294362919492103053487),(872,8523413693231168536710),(873,131951059410991),(874,932341341542989970),(875,1288079525166710806),(876,4722848401019082498074),(878,157239759601690),(879,13872496542763753201752),(880,3481959),(881,4722884455657577693222),(883,544999334170386520),(885,8929264587446643253417),(886,16711885004),(887,32039965665507386935296006),(888,1288143306437689370),(889,1121496924475826326),(890,1058448728514674830),(891,8523229028602338467990),(892,828762948495392903),(893,118211392954503),(894,1121523314097250473),(896,113813010628679),(897,13892698183),(898,13892116495),(900,11142315338119512449038),(901,8043712770668483002454),(902,842269349062525062),(904,16711418009),(905,10552465435253824413728),(907,102814874558598),(908,1080992018237939880),(909,16174678176),(910,86444911419900391755874318),(911,4722830383871055749134),(912,1040432131183337622),(913,3416445),(914,127008760193063),(916,120410416210059),(917,3416411),(918,968375087236817043),(919,8634112154473641828406),(920,121510732963985),(921,127008023109774),(923,113812742463627),(924,113813212414112),(926,113813211955339),(930,1179681),(931,12550070355),(933,932347939015483531),(934,972895731307700371),(935,972895730905047175),(937,120411020066973),(940,129206508961882),(943,119310837670039),(944,1918659564040838266886),(945,32340684347767820887670790),(946,11142315338119445266446),(947,113810661818503),(948,1666398390298755122),(949,9187523502031762817175),(952,13208332681418425950255),(953,1117025214578606280),(954,8486322025257252274310),(955,3416427),(956,4722848401019082522671),(957,102261762416683),(958,9664602191),(959,1288077324331466777),(960,599232500034115663481835536518),(961,118211393167510),(962,1745107),(963,8855486620552029077654),(964,10469482555),(966,16107307087),(967,1035948325181448397),(970,1058465223873781963),(971,8929206034605582499975),(972,136903627784342),(973,121510196502728),(975,130307833176236),(976,1630365194696540234),(977,136905372786864),(979,1288061931168702478),(980,132506856521949),(981,1288061931168702486),(982,1040449725517127830),(983,40047740028864455664509108767893495951),(987,1085494518957400233),(988,120410415964299),(990,1396163716999209010),(993,6420192101313167835270),(995,13893189767),(997,10551947485560401297437),(998,1802273),(999,1802329),(1000,1950088878576943126),(1001,1035945575932575944),(1002,9187577558973267239112),(1003,16711909591),(1004,599232500292500697545736077446),(1006,8634116679520659103951),(1007,15906570445),(1012,1040455772629491847),(1013,1121530463808970968),(1017,75264561576132708304052391),(1018,891425031574052344718489616454),(1021,1310809),(1022,842273747645841542),(1025,1288072926284955665),(1026,14497259677),(1027,1053962173465329862),(1028,1085496166949920910),(1029,13892698187),(1030,576493741612023834),(1031,3948013102772791779342),(1032,4722884429816101527578),(1033,14765236369),(1035,127558852591655),(1037,1121528814071767261),(1038,111829881547431942942285874),(1039,1040449725516931207),(1040,36574249208860685067567129),(1042,596757829582484924594896044208),(1043,792729753094414482),(1044,108203104088588605979287631),(1045,190221619183645),(1047,14020070494803673833564),(1049,1085494518957547718),(1050,132506990485703),(1055,8929061901822569136274),(1056,1121523315238314134),(1058,1121528812594921645),(1059,1121523315976560841),(1060,8560329705974532849870),(1064,1612416766616059942),(1068,75264561576132710451806408),(1071,1044962122311327951),(1072,1035947225669820618),(1074,1121515068766748853),(1075,544750442739634438176733528204),(1076,127007486197961),(1079,129206509232267),(1081,132506856521931),(1082,10551947485560669921312),(1084,133606837706953),(1085,132506856292457),(1086,130304208887976),(1087,1040455772629557383),(1089,1089990971155439762),(1091,1040449725315375251),(1092,9150666051479267909830),(1094,1121530463137489065),(1095,12618090910408166268950),(1096,968382784086392978),(1098,121510733406406),(1099,1121528812863561843),(1102,86446239720610822038487062),(1104,1121528813870399686),(1107,62266542601580736218923030),(1111,113813010899083),(1112,224854087524358),(1113,222657211752454),(1114,14497153181),(1115,1085463729074946190),(1116,981904030141407378),(1118,1121528814138884313),(1122,9187564043223428407462),(1123,1040428282691272873),(1124,1288079523354746894),(1125,117657945956491),(1126,968387732895309959),(1127,972895730300936330),(1130,74962293200719308108980422),(1131,8523382168583599734931),(1132,1040432681274695830),(1133,8523413684433464967302),(1136,126458200178759),(1139,11437499272096421175334),(1140,977399330801049742),(1141,70370489188366),(1142,599232499111764944048062873743),(1143,127008760782983),(1144,1121528813870399654),(1145,16711901344),(1147,1049465171377447046),(1148,1035947225669755014),(1149,136905372827849),(1152,1540279456911474743),(1153,576510782230208526),(1154,13824811023),(1155,56826413423925238221193362),(1160,132502963724459),(1162,109415387251655096578826282),(1163,101716571013289),(1165,995415378779332754),(1166,6862977020473640075402),(1169,9187577554024525258919),(1170,56826413423925238221193367),(1174,119860257620124),(1175,1040455770549117063),(1176,127558852501670),(1178,1085468127255675049),(1179,1769505),(1181,8929061902373466005673),(1185,1121522765751066831),(1187,131957033476281),(1188,13355929156955920621615),(1189,1121523315976298665),(1190,579425459774628592790361669766),(1191,108861315211279),(1193,8597218685024632193230),(1198,8597218683924583137414),(1199,8634058125027780444298),(1200,1950106471165780006),(1203,13208386729564038815782),(1204,129207314800782),(1207,74962293200719305290121384),(1208,118211594076249),(1211,1630365194696540202),(1212,1121516718302814411),(1213,13892935819),(1216,1121523862846480534),(1217,13355924648408021327914),(1218,981870491076845706),(1222,4722848400468722704410),(1223,121510599254173),(1224,74962256293718160435437736),(1225,842273747646120104),(1226,75264561576132710787383496),(1228,13872496542763753201720),(1229,1841985993033531402),(1230,1085463728873414798),(1233,4722884447410435317786),(1236,6936818046012461760659),(1237,1085495065290563751),(1240,8523238036351483216022),(1241,132506654736553),(1242,8080516174183870578843),(1243,1121529363692978356),(1244,11437499272096421175318),(1245,111610229284998),(1246,972895730905170071),(1247,136901614297260),(1248,828762948898177171),(1249,119857236893723),(1256,13355951674954057474095),(1257,6863017558368784269427),(1259,129207314800655),(1260,1914089222441812010),(1261,932341891634380939),(1262,1121530463808970936),(1265,132503232192687),(1266,136905372786797),(1267,1396207697397170198),(1268,120959970574489),(1269,120960775823505),(1270,136905372541104),(1271,6899911046515867697290),(1272,12765664862997775466522),(1273,16711778464),(1274,2176950012070290743302),(1275,16711418013),(1276,222654258888719),(1277,132506990272657),(1278,11585037196439035723823),(1281,9150638968851158327395),(1283,14698127505),(1284,10551947481162623344672),(1285,16711393425),(1287,14765203601),(1288,10551929466763845304337),(1289,103916399558813),(1291,15680250435441118732358),(1292,932341341542989959),(1294,604180330333784201347477020825),(1297,842269349196734606),(1299,824254950418817166),(1301,72846414748459278966317232),(1303,1121528813870317752),(1307,8634098644228005576842),(1311,98967926169768),(1312,108203104088588605979025455),(1314,596757829619414443738894295222),(1318,118209782145162),(1320,1040455771018895529),(1322,75264524642109967430238414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fa1f8c8790d49 0x13b442c43f389da 0x110627688ec8807 0x10ba20fc4ed083d) (w 0x194371442f89da 0xca60328328888b 0x1de2237c065096d 0x13b43f9447580ca)) (q (w 0xbfe03282fe8957 0x1c7a10bc065042d 0x19440644b180ca 0x13160328810896f) (w 0x6fa263c4ed0ab1 0x19445341bf89da 0x1386276893a8993 0x1922273c4ed0a35))) (q (q (w 0x13b43c044ef89da 0xb6032802c89e3 0x1e5a27dc4ed0b11 0x13b43ec44ff89da) (w 0x141627686ea8a07 0x18c2288c0650b29 0x13b44ca451380ca 0x146e03289a28a2f)) (q (w 0x33a133c06504cd 0x19420d40cf89da 0x148603285fc8837 0x240a189c0650625) (w 0x194239452780ca 0xe16032838488e7 0x1a9229cc06511d5 0x13b44db41cb8396)))) (q (q (q (w 0x33603280cc8a77 0x220a1ecc4ed07b1 0x194226453d89da 0x9ae13586a4889b) (w 0x175a24cc4990d49 0x13b42b6454580ca 0x153e032898c8a93 0x1a9202dc06500b5)) (q (w 0x2f435243b98772 0xc7e276831e817b 0xcba2a8c0650db1 0x13b427b432f89da) (w 0xd86276836089ef 0x3a2abc0650b09 0xfc352400f89da 0x19603280c6807f))) (q (q (w 0x1a92063c4ed0285 0x5b4352414382ca 0x5b63988a0e82cb 0x1a72276c7850491) (w 0x109a2acc69f122a 0xeba0e3c43b038e 0x11bc175456d87f6 0x496092843b0602)) (q (w 0x2762175c1a106c1 0x1a7a180c3b308ce 0xecc30484bb08ce 0x130c35081cd0996) (w 0x10cc186827086c3 0x81c261879f09b6 0x2642237c04b0016 0xfb443e84e30c4a))))) (q (q (q (q (w 0x1754282822d07e6 0x2c10181a10b76 0x130c10381ef008e 0x6842aa82ea87db) (w 0xfce061815285d7 0x1a9a2b9c9ab0909 0xb6c33d82570ed2 0xe7430e86890736)) (q (w 0x1364237843307da 0x80c1b682cb0f3e 0x81c0f7804b06c2 0x39415241ef8986) (w 0x3221f6c25706db 0x3260ff84e505b2 0xebc35981130ca5 0xc1c15f845b07f6))) (q (q (w 0x150c0648153018a 0x123425184e310fa 0x55446d84850da2 0xd8410181cd088e) (w 0x10c025800b000e 0x79c17982f1008e 0x136426d830d0f3e 0x32610384c303de)) (q (w 0x138c4988183042d 0x5dc33a80950462 0x79c0238043039a 0x1e7c22d834b08be) (w 0xd8410180c90f6e 0x81c0f7800709b2 0x41c06341138986 0x117c08982c70d86)))) (q (q (q (w 0x1e7c17982f108b6 0x80c06487b710fa 0x130c0f784d906c2 0x12044a74107840e) (w 0x16642758095043a 0x60c10b83650462 0xa3c01a82af0cea 0x21f40838153018a)) (q (w 0x136418480c90f6e 0xbcc0f3879f09b6 0x10c02381ef05e2 0x81c0e680070096) (w 0x10e1b084c30406 0x11e04a817708bd 0x1a9c368897104a1 0x2b40548047044a))) (q (q (w 0xb6401a82bf052e 0xbc41f9892f05e6 0x31c22f403585ee 0xd4023c0c108b6) (w 0x7fc184839b0c42 0xbcc175861d061a 0x138c497800d091a 0x7c42b984a310fa)) (q (w 0xe0c26c83610406 0x7cc178879f09b6 0xd610384c30086 0xd4021c0610d39) (w 0x1a841c28698806b 0xd426181cd0996 0x72c238826a806b 0x1c2c50b83b28097)))))) (q (q (q (q (q (w 0x19ba04ac3110d76 0x149c33840c79192 0x1b84063847908ce 0x31e1b283b30b02) (w 0x12b443e83f3027e 0x19c18883830f3e 0xbc417b800d0102 0x1f1c19b83dd012a)) (q (w 0x884275848d0612 0x150c03e81f1072a 0xdf41c7897b03e6 0x130c01a820709b6) (w 0xfd415f856c8193 0x54c05680a9017e 0x32435387cd018e 0xcdc1ee8555012a))) (q (q (w 0xc441c183090f3e 0x341128067071e 0x1f42a182f70f8e 0x12340f982f305e2) (w 0xdf41ca822109d6 0xd426d897b03e2 0x1c7204ac2070986 0x58c33580d10e42)) (q (w 0x1f3c07d40c79192 0x142421d82748193 0x1c8c2ec80c90cd6 0x1f406385790af6) (w 0x34439086b4818f 0x176402380e68193 0x1c2c06481630af6 0x21f41f9813f018e)))) (q (q (q (w 0x105430e89b30d4e 0xbcc101809508ee 0xbdc2a1807d05e2 0x19c0408221001a) (w 0x1f1c0f981f10622 0xe0c4bd838f072a 0x132c3cf84db06fa 0x136401a82070986)) (q (w 0x259a01ac4c3040e 0x17742134047891e 0x19ec12b83d8812b 0x1a84520867a818f) (w 0x132c16040c98d3e 0x41e15f852481f7 0x14242d883ff0581 0x4fe04a888e8227))) (q (q (w 0xbc224805f13d1 0x55637083b2805f 0x11320f7c8351065 0x78c4ed41f18742) (w 0x5ec0f0802283c7 0x11a413f84f482f7 0x81e43d825483e7 0x98a10bc33f0629)) (q (w 0xa440c0426b8796 0x90c11f8a2f0fd6 0x9fe1ad842684eb 0x199a148c30d03fd) (w 0x1a9a157c69d069a 0x295444b407980f2 0x10ec16842118422 0x146c2a6844c858f))))) (q (q (q (q (w 0xb4612b83a1098a 0xc02175c311100d 0x3cc1974307899a 0xc5607984fe8613) (w 0x9ca19bc1730ea5 0xf9a139c07d0a86 0x24dc18c433f8e06 0xe4403383eb01a2)) (q (w 0xd3609785e28697 0x1b5a137c26f0cb1 0x26ec1cb434d869a 0xd2c1f5874f0166) (w 0x1a741a686888697 0xd6e2e883b4869b 0xd861a580b30061 0xdf60b385c3003d))) (q (q (w 0xdf445c891b0cd1 0x3441a7834c86fb 0xd2c139837d073a 0x3fc44e434d8166) (w 0xed21c8c3990cea 0x14c0a68399823a 0xd341ad839102de 0x246c1de83d104e6)) (q (w 0xd84465837d01a2 0xc620a6c0b30696 0xd9c1be80d10726 0xd2c0598361029a) (w 0xc441ce827e829b 0x5341f780d10d36 0x2cc0d280fc829b 0x1e2434440fd829a)))) (q (q (q (w 0x2cc010800c829b 0x2ce07e83ef072e 0x3f405983ef0b45 0x3f41f780b30e6e) (w 0x196401286a68167 0x12423881e4804b 0xb24013805481fb 0x102c042402782fe)) (q (w 0x9c2c78180834b 0x7961f48332804f 0x9ce038812d02c1 0x11ca199c0d31335) (w 0x1a6a1a5c4b5035a 0x824126434d8a92 0xd6e07888d68413 0x7c613c828103e1))) (q (q (w 0x952140c40b0d35 0xcee24a84790676 0x57a1b0c9c113a5 0x22220afc2a10c66) (w 0x10440df42a18656 0x84c0a0437d810a 0xe4620683f48283 0x24404c802f012d)) (q (w 0x2461a1845e805f 0x19d204cc3110e71 0x14f43d643438df6 0x3fc3d34393810a) (w 0x168a07fc6890cce 0x143c16143af864a 0x95429184cb0802 0x1a6c246850909d2))))))) (q (q (q (q (q (q (w 0x1e8c2c884850d4e 0x8c411982370306 0x158403382190eca 0x19d40ea80610532) (w 0x18ac30f83650b32 0x1a841b388af0a56 0x190c34480610406 0x110210cc5430f72)) (q (w 0x15bc3a2816301a2 0x2c0338083084e 0x158410c87b900c2 0x158210cc53f0a86) (w 0x19c07f4045808a 0xb243b540ff803e 0x47c25b42339302 0x3fe07f8560846f))) (q (q (w 0xef61b385a5026d 0x1c1de80b309e1 0x15dc46543bd80c2 0x2c1de85610882) (w 0x1ec2f243bd80c2 0x13ec0c1839500ce 0x166443481370166 0x1841b3853f06ca)) (q (w 0x3fc39483bd0cea 0x19ea059c5430432 0x15d207fc689098a 0x4de0b3816b086e) (w 0x4ca0b5c1670b85 0x9c210cc729075e 0x168c22d83e90796 0xd9c005843300c2)))) (q (q (q (w 0x1b4c13342718e52 0xd941a285990f52 0x19d42a1853f112a 0x4cc03d80670e52) (w 0x158413882190166 0x12341414045808a 0x76a059c53706c2 0xd4c4c184b903f6)) (q (w 0x11c4102881e83b7 0x8160d088c483f7 0x1e8a0aac15512cd 0x1504197421984ea) (w 0x602010c0490042 0x99e11682b50382 0x99c37c8285056d 0x8437a8007123a))) (q (q (w 0x18ec3214267833e 0x14842d3866707f6 0x1a64000869f0f56 0x2400386890062) (w 0x84c1b285810d36 0x1bd413380f301a2 0x92003c19f0042 0x27dc1cb800111c2)) (q (w 0x84c00381670aea 0x1a6c075802901a2 0x1e010826701e6 0x1592010c35703b1) (w 0xe417440258abe 0x1ccc34d402985ce 0x3ae3bd86a08063 0x2ea0cfc2450d45))))) (q (q (q (q (w 0x13341c241d984d6 0xc5c301842684cf 0x9c637b88d884d7 0xa0e06a83330641) (w 0xe2a069c0d30acd 0x1a22174c0750636 0xd9218bc69d025e 0x158c2de431b8fa2)) (q (w 0x15d421c826e8643 0x8bc0e08a3e865f 0x89c33a41c1845a 0x3f617680fc844f) (w 0xbb63c183231379 0xcba199c0810ce9 0x2dc08d432f8b82 0x2fc20383f5061e))) (q (q (w 0x142412a40e981d2 0x95612286748237 0x6e60dc81c50911 0x11120e2c03509d1) (w 0x11ca00ac013002a 0x19d201dc0390076 0x78433a4357847e 0xd86257867483c3)) (q (w 0x1a721b3c6fd0ce9 0x19d21c2c3170a36 0x1884128409b8136 0x85a128c48d0af6) (w 0x85e1a8856908da 0x19d209fc13f07b5 0x12b433a4351916e 0xebe2b3858a8717)))) (q (q (q (w 0x48425e41938326 0xf2e2828990877b 0xf6e3418a110c95 0x1a020bdc23f02f5) (w 0x178211fc6850626 0x70446c43dd8b72 0xf9e33f84968383 0xfae34e8a090d31)) (q (w 0x1122115c22b0ce9 0x9c40e043ef8952 0x34403381c18342 0x109c2b783b502c2) (w 0x5340b8871a84e3 0x116407f819f01de 0x19c33a81c10cf6 0xb402d81a901a2))) (q (q (w 0xe1c26e8689025e 0x10d41fd8156833f 0x117c230872b0bba 0x1a6c0abc60d084e) (w 0x67e0cf8167065e 0x142e786770755 0x176c2288557078e 0x19d40e086a106a6)) (q (w 0x2824068806700ea 0x1a24097802d00b6 0x109c395856f04e6 0x160cf80490c1a) (w 0x59422f84a10891 0x67c024800502ce 0x1bbc4f840058d3a 0x1ccc34d851b01be)))))) (q (q (q (q (q (w 0x17a4033806f00e6 0x4bc213802d00b6 0x1a6c40589f0833f 0x1cca0e0c0670e66) (w 0x1434c43878f5e 0x101e109800e87ff 0x101c33a819f0d11 0x67e1ff8005096a)) (q (w 0xe1e1c387dd08bd 0x16a0cfc19f0595 0x1a5a203c6890ce6 0x240443a86650aee) (w 0x1a6c1d0867b1056 0x15bc2ee8699080e 0x67c30684270e56 0x27e42cf419f800a))) (q (q (w 0x1cdc006425d84ba 0x7ec159440786d6 0x92c0438a4d071a 0x168c51b81b90126) (w 0xe1c206845f1456 0xcac04280490e66 0x126420380bd0932 0x67c1ff80490656)) (q (w 0x2f61098000810f 0x14640dcc0d90cb1 0x5240348643005a 0x1a6c05e86750d42) (w 0xa6423b8689010e 0x21e0cf83ff0092 0xafc43982510471 0x1a9c206838f0cb2)))) (q (q (q (w 0xfec02486890cf6 0xffc0cf80850656 0xc3417540bd810e 0x22d432c8421055a) (w 0x176409286670aee 0x15ec2d6872b0e46 0x1a9c35088750af2 0x21c34d84a10cf6)) (q (w 0xffc05e80490d12 0x2082043c69d033e 0x15dc22f8659086a 0x1a6c0b383170d4e) (w 0x1a6400f869d065e 0x16da05ec087000a 0x59c024819f8aee 0x1a6405e801f065e))) (q (q (w 0x102205ec005010e 0xe541c780670622 0x1a9c28f89f1069e 0x1a741d083170d12) (w 0x19ec07280050d32 0x21c197869b017a 0x12428c85b6817b 0xcbc3a28699017a)) (q (w 0x16002808702ce 0x21e0d482710ce9 0x3a412483d10081 0x1060b783f50782) (w 0x109c02d85e90381 0x112402040bd825e 0x1a6c20683c1029a 0x8e407282fb0cb2))))) (q (q (q (q (w 0x1604068867b01fe 0xd94016808708b2 0x1a2418b869d0d32 0x2f605e86888083) (w 0xb403380e50061 0x2f4020403180b6 0x18f41c240418d3a 0x2f6197869b02ce)) (q (w 0x11ac32040418082 0x122074c5690bee 0xa8404240ff8082 0xde402486a08383) (w 0x1a7423b82990002 0x174c22941fb8d12 0x1a842b4866108a2 0x1c402480dd01ca))) (q (q (w 0x16c01685e900ea 0x1a640fd867b084e 0x1a2418b869d0082 0x1a84339814883f7) (w 0xa6423b81c103d6 0x274435041498002 0x27e42fa846b0092 0x16c016877701be)) (q (w 0x40a4869b0c1a 0x1a2434e804108ee 0x37e0fd80050d46 0x7ec06f80310cf5) (w 0x3a2018c69d0d12 0xd4c1ef807500e2 0x4a402486a10cc2 0x16042ee85e90eee)))) (q (q (q (w 0x1a641b284270c1a 0xc5c34e804108ee 0xcbc34d80050d46 0xe8c12e40058062) (w 0x15440ac827907c6 0xa6400080030a9e 0x1664197869b08ee 0x109c2ee83650ae2)) (q (w 0x190c017865881bf 0xc034840100ce 0x11dc14c800101be 0x15c42cc816502ce) (w 0xe197869b06ca 0x1962045c08b0c85 0xe5c0178311055a 0x39429c80670116))) (q (q (w 0x109c2ee80030cf6 0x1a9c00280ff0d42 0x59434e83170d12 0xc40b3832f0d36) (w 0x5342d840038082 0xa002c4350886 0xebc0ca40318a7e 0x1c243b281af002e)) (q (w 0x24142d5812b024e 0x11dc14c800f010e 0x3e1b285990d32 0x21fc022835b0019) (w 0x1060708162802f 0x58c26484390c89 0x1a82043c4270ade 0x1840188689001e)))))))) (q (q (q (q (q (q (q (w 0x34418c400f8006 0xc2e1814a8117 0xe52007c00f02ce 0xc341ae84210f86) (w 0x142430f8207008a 0x1a9c000852b0426 0x4cc22d845f07f6 0x21fc00184a1002e)) (q (w 0x3e00780310406 0x53411d8a070c85 0x1a24350807903aa 0x1a8c33a83650b32) (w 0x80c001800f0796 0x3e00180610062 0x15dc00bc0ef0c8d 0x1a2412b85bf0cce))) (q (q (w 0x3c1b285710cf6 0x199a001c00300c2 0x133c25d400f8f56 0x103434d404583a6) (w 0xed401282c281bf 0xc0401e82e303f2 0xe6c2fc81b70972 0x354069402584fa)) (q (w 0xb8c0fc83b502f2 0x12e41808025007a 0x9f41cd85f9036e 0xf602d869c804b) (w 0x22d2069c53f062d 0x11641ca87950f06 0x19643bf869b0872 0x1a741dd86670aee)))) (q (q (q (w 0x17a4295862b0d12 0xed406883650ae2 0x109c2b7816100ce 0x13a40a680fa81ab) (w 0x19d432182451026 0x58434c89051006 0x19c06a800512d2 0x1a9c28480d302c2)) (q (w 0x109c2b7852b0c56 0x199c0b8846081ab 0x18ac344869d0776 0xd942b885e90a56) (w 0x27ac32140e9884e 0x144b486991006 0x40c033865901d2 0xfec06983b502c2))) (q (q (w 0x35435186e71332 0x187c35385090d3e 0x109c2b7852b0c56 0xf1c08940058006) (w 0x4bc08f82e10c5a 0x2674488896e81a7 0x19d43218a27048a 0x19c34c89051006)) (q (w 0x19c165844f02c2 0xcec06380d302c2 0x1a7c1cd85f90c3e 0x141ec81ad0652) (w 0x1a9c295862b0a12 0xc213856f0d12 0x2664266802481a7 0x1a8406986a300f2))))) (q (q (q (q (w 0x187c3bb8005035a 0x1a7c344852b0c1a 0x1635385090006 0x96224898f05d9) (w 0x182069c36b0ce9 0x1402440d5800a 0x3ee2b7816081d3 0x1fa07fc5770cc9)) (q (w 0x283c32c407f9012 0x174c1d580d90227 0x2841e384350ad2 0x1164330845100e2) (w 0x4435083170d32 0x1a2434e802d00b6 0x32008c4270bd2 0xdbc34d83b9119a))) (q (q (w 0x17c029877f0cf6 0xbc04b865901de 0x8c4046864302e6 0x49426686670aba) (w 0x15c4008807f0d46 0x1844315856f0bd2 0x14ac213836500ce 0x3a4350802d00b6)) (q (w 0x1a24002869d062e 0x354001869f0d4e 0x14841fe839e800b 0x9ac0ac807500e2) (w 0xdd4197869b0856 0x85a017c45106a6 0xbc290835501c6 0xe6c2fc84270bd2)))) (q (q (q (w 0xbe197869b0746 0xd3c01788610d31 0x10d41fd85130852 0x59c3a2881308c2) (w 0xcbc21385e902ca 0x14e0d681ba805f 0xc5c01780bd0009 0x1a7c00286a70d3a)) (q (w 0x140a5816b0006 0x1611a81428007 0x1cb2017c0750081 0x103c1df40418592) (w 0x103c155405f863e 0x1d6207889680e3 0x14ba046c2cd09c1 0x6c40c9409792a6))) (q (q (w 0x95c4dc8127054a 0x19c02786b0817b 0x1a6c04287330822 0x2f2027c0e501ae) (w 0x17dc0f940d58256 0x49c45881cf0ace 0x13144fe802905ce 0x15c41cd82db04ae)) (q (w 0xea2014c18b06ca 0x3a627c84f50792 0x582040c0810691 0x15bc04f827904ba) (w 0x109c2a78551076a 0x374190831c8253 0x1d8a097c0e501c2 0xa94039825904a6)))))) (q (q (q (q (q (w 0x50e1cd856b0632 0xe40fb856703bd 0x3840ad85110962 0xb4c345403981ba) (w 0x37a0a4c6910d1e 0x52206fc0ef01ca 0x27ca06dc65701b6 0x12a43d441018202)) (q (w 0x5264a182e508b6 0x19d20acc5770ccd 0x68c33a416b83d2 0x62e116867482e3) (w 0x92a0c9c2430ce9 0x8bc33a41958426 0x6be0f386748347 0x19d20d0c1a10ce9))) (q (q (w 0x88c33a41b1844a 0x20e04186748377 0x19d20e0c2210ce9 0x90433a41998332) (w 0x74e10f8674839f 0x19d20eac74b0ce9 0x184c33a41df8bde 0x7a63ba867483cf)) (q (w 0x19d20f5c8c70ce9 0x245c33a41f3904e 0x7e64ce867483ef 0x19d20fdc9b50ce9) (w 0x84c32842079432 0x87e5118674842f 0x161a110c6cd0ce9 0x24d433a42238426)))) (q (q (q (w 0x8b64378674844b 0x72117c5530ce9 0x84c223401d8426 0x8e64a58674846b) (w 0x1a52120c3310ce9 0x155433a42438426 0x51e0a38674848b 0x19d2125c4d70ce9)) (q (w 0x8c33a425193de 0x9661b886748047 0x19d212ec5470ce9 0x84c336426b882e) (w 0x9f636a867484e3 0x19d2150c9e30ce9 0x164c33a41a7834e 0xab649786748557))) (q (q (w 0x19d2159c4a70ce9 0x1c3433a403f807e 0x9d613a86748587 0x19d2169c7e90ce9) (w 0x78c33a417b82f6 0x4de09b867483c7 0x19d210cc2190ce9 0x1c33a4205840a)) (q (w 0x1c61098070800f 0x19d2040c0810ce9 0xc2433a408d811a 0xb864fd86748427) (w 0xc5a173c32f0d35 0xbae2dc849713ae 0xfb42dc801313e9 0x123429a42ed892e))))) (q (q (q (q (w 0xc441ce847d089a 0xa9406883f707ea 0xe6c2fc83650b52 0xfdc19183628613) (w 0xfd41ce844d0a0e 0x1a6c06b86590822 0x16a44dc80d10f7a 0xc7612b800306ca)) (q (w 0xc6401680670eb1 0xc242088658805b 0x1a6c016829b01ae 0xd942c0825705d6) (w 0xbae15c869f0006 0xd942d4869f0cb6 0xbac18e43098d12 0x10e43be42eb8d12))) (q (q (w 0xc7e505878c863b 0x16fc33382eb0d32 0xd942b8868904ae 0x27dc0a542eb8006) (w 0xc175832182ce 0xf8428b87d685d7 0xf3c20143238816 0x1f32198c7990faa)) (q (w 0x1221a4c1670896 0x88427442eb85d6 0x13aa110c4d306be 0x95404043558382) (w 0x3942b782d48103 0xd6e4e185fb0b5e 0x57c34d80d10f31 0xae4344825706b6)))) (q (q (q (w 0x17441eb83cd0a66 0x225c45a830f029a 0x27cc0b386ed08b6 0xc175853f0442) (w 0x5dc1f7845682bf 0xc240af804886b7 0x59c197810082bf 0x12400182eb02be)) (q (w 0x57e03a86068203 0xbae001810105d6 0x1a6c29f88750d39 0x1a241b2858105d6) (w 0x1c4406d42eb8092 0x59c080800311e6 0xb4206dc2eb05ce 0x23cc4fb869d1386))) (q (q (w 0xb9c21385dd01b6 0x12400182eb02ce 0xb2018c03101b7 0x160406d8299009e) (w 0xa2027c03106ca 0xfb43de853905c6 0x95c48280e505fe 0x13a014c3650b52)) (q (w 0x4da027c6890a7e 0xc8402741018692 0x3542dc404f8062 0xc7434d802901ca) (w 0x15c401785bf0cce 0x95c1b285810b52 0x11dc34486a30d32 0x116a014c04f01b6))))))) (q (q (q (q (q (q (w 0x36c24f88bd083e 0xb42014c0290062 0x1a2429f869d062e 0xa6024802905ce) (w 0x110c21980ef0731 0xd3c333839d0aee 0x6b43d085bf09f2 0xd942b886a30d42)) (q (w 0x18343bb839b05b6 0xc634482570052 0x141c34d83e10fa9 0x1a9a027c4f5103a) (w 0x6b4063804f0a12 0xb6c34f869d0d42 0xa6401882570736 0x25a027c6890052))) (q (q (w 0x2d435040978816 0x1a7c35186990d3a 0x1ddc018804f01ab 0xa018c0290c1a) (w 0x6443b0404f8202 0x111423c83a50366 0x11401084f90a1a 0x1a840d680c711c2)) (q (w 0x17e414c869f0d32 0xb6c12b860d0eee 0xcbc17380218736 0xa40188689009e) (w 0x1a4c26f89488063 0x1a8c35081ad0192 0x166434482990d3e 0x1ddc1cd85f906ca)))) (q (q (q (w 0xc601880290c1a 0x16e409580130179 0x4e1f680e5092e 0x1a6c0d2831d0d31) (w 0xc2df80130cce 0x160401884770d46 0x95c1b285710b52 0x27dc00140138d12)) (q (w 0x2f60b3814b0063 0x19435040138026 0xa400986890d46 0x1961a3845c8027) (w 0x199c03081250d39 0x18ac35086890026 0x17a41b285710a56 0x36e2bb8029084e))) (q (q (w 0x1a24009841b0085 0xa021c0db0cb2 0x10c00981650692 0x10e192830e8027) (w 0x36e353850907b1 0x35c34d83d30cb1 0x95c4dc87bd01a2 0xed409383a88257)) (q (w 0x5e406b841b0b6a 0x4ac0db82c505da 0x143402284f9073a 0xf6434f81ad0a16) (w 0xd942d485810d42 0x147430687770bf2 0x1161cd82db04ae 0x6b423a854b1291))))) (q (q (q (q (w 0x18343bb86a107b2 0x8434d412784ae 0xa640638507012e 0x8402780448043) (w 0x95c27c80db073a 0xe6c16d8689035a 0x49c34440218052 0x2112010c0210052)) (q (w 0x714011404586ae 0x214443940238716 0x25e1cb83950622 0x49406f88b50ccd) (w 0xc5c34e83f1076a 0x15c4295862b0292 0x1a2421385e906ca 0xc01486a10026))) (q (q (w 0x18400840c78042 0x31e0108029018e 0x59c010803102c9 0x95438d4021818e) (w 0x28bc0f682808063 0x239c15282b90d86 0x80c12b88f10306 0x205c15140c78532)) (q (w 0x27741f282b90622 0x107434d81dd03da 0x206c3eb818107f6 0x834275819304ea) (w 0xc24f8299018e 0x17741b285a90042 0xa40098689084e 0x11944f28948818f)))) (q (q (q (w 0x18343bb80c7046a 0x4c14c86890d42 0x4e00180210052 0x8624f855b0f45) (w 0x80c108840b0431 0x1a840d687a08053 0x9aa06fc6a3018f 0x4c33d412783c6)) (q (w 0xf843a684028257 0x6e4016414b8816 0x52c34d895d0552 0x14fc003800d0d12) (w 0xb60958003045a 0x149c0a580ff0d19 0x3fe347800d0632 0x19c07f80670079))) (q (q (w 0x14fc003822d005a 0x13c024812b0006 0x3c41db8798800f 0xe544bc8430805b) (w 0x3201ec0070596 0xb3c0dc40ff8106 0x1a8434f80b30632 0x1e3c376839b0bf2)) (q (w 0xb2c07f802d0d36 0x34c001803d00ce 0x116a016c0070256 0x1dfc34d840b004a) (w 0x49433385770cb2 0x18ac35083170d3a 0x1a242c085710bd2 0x1841b284270a56)))))) (q (q (q (q (q (w 0x13c0168003000e 0x96000812a800f 0x21941874007800e 0xc3a016c075080a) (w 0x23ec298853707aa 0xb41ca84c112ba 0x8841ac81470592 0x22d4193830e807b)) (q (w 0x1bb44f9889708b6 0x884046803d0666 0xf609580070006 0xf400181490595) (w 0xd5c093403d800e 0x13e003822f0302 0x60203ac26101f9 0x9b403a80450716))) (q (q (w 0x3402480610096 0x124030804b009e 0x1c01e800306b2 0xd5c26a403d8256) (w 0x23447881810406 0x6840038003040a 0x26fa022c12b007a 0x11401f8003041a)) (q (w 0x1e003812b007a 0x190c01eca0b0ccd 0x1a439583bb007f 0x16c306862b0ae2) (w 0xc34e852b06ca 0x11629f8689000e 0xd2427e404b8092 0x12e001804b009f)))) (q (q (q (w 0x1a2435083170251 0x10a02dc0070026 0x199a021c39700a2 0x190c505814d046e) (w 0x166434480eb0476 0x1a8c001800706ca 0xd3c378404b8096 0x1a84075834b062e)) (q (w 0x1d6439839480a3 0x2ce4a1889705c9 0xe54049c0930329 0x1e8c439820314a2) (w 0x2cc24f820d0036 0x14400340d391e6 0x12c06984270ade 0x1c02280030256))) (q (q (w 0xe54049845e808b 0x21cc3d4820314a2 0x127c106801b0f46 0xc003812b008a) (w 0x52402d40078096 0x1c02580030092 0x1edc114888c8037 0x6c10681cb0302)) (q (w 0x12c001812b000e 0x1c2003c003009e 0xeb419a401b894a 0x11620587990f0e) (w 0x1a2434c831d001d 0x3e1b28581000e 0x3a025c5a70c99 0x4ac046804501a2))))) (q (q (q (q (w 0xec419a400f8006 0x2343cc87870a06 0xc09582130816 0xcd2022c00f000e) (w 0xb5440284ed12a6 0x34407880070816 0x4ac1b28581008a 0xcda007c00f0006)) (q (w 0x5a4290866707f6 0x1e340b6865901b2 0x1a6c00386890d32 0x11600783650b02) (w 0x1adc505816d0cbd 0xd942c080450d5a 0x1160038003001e 0xe143bf84350225))) (q (q (w 0xd942c0869b062e 0x1c22c8045001e 0x184007c6a3008a 0x1140038010808b) (w 0x1a62007c00f0092 0xc50580070f1a 0x24143d386668023 0x44022c0070d12)) (q (w 0x3e00784270ade 0x4600383eb0d11 0x112007c025001d 0x109c2b78699063e) (w 0x3e003800f0006 0x1c42022c1330fad 0x2f4007404982ea 0x47c0a680cc801f)))) (q (q (q (w 0x1a2433d8667059e 0x13e00185770026 0x282c22c84430fad 0x181a028c003000e) (w 0x200c321825513da 0x3c0288667023e 0xd942c086990d12 0xfa028c003000e)) (q (w 0x1a6c06c81690b4e 0xc1b2858100a2 0x13c32c86990d12 0x1c0af403f800e) (w 0x15bc0084051801e 0x722008c03f084e 0x3443cc801100a2 0x1c01f8003010e))) (q (q (w 0x15bc00387128023 0x14634d8007884e 0x46027803f0022 0x44007805f0fad) (w 0xaa401280510006 0x3c008849f0256 0x72c33d40258006 0x834009838b0302)) (q (w 0x1a6c0038003001e 0x94002840b083a 0xc8400780110006 0x177409f40038006) (w 0xb7c0014005884e 0x3e2a08002800f 0x4636783070d8d 0xa009c5430005))))))))) (q (q (q (q (q (q (q (q (w 0x994001402584be 0x13e1818002807f 0xa028c16b0005 0x4ec001405b85ea) (w 0x18609c800280bf 0xa038c1350005 0x4c4001408785ee 0x24e17c8002811b)) (q (w 0xa03ec07d0005 0x78400140bd85e2 0x34e0d78002819b 0xa075c2f30005) (w 0xbbc00140fd84d2 0x47e18280028227 0xa092c1d50005 0x224400141278e8e))) (q (q (w 0x4ae49280028253 0xa098c9070005 0x24c4001413389e6 0x4e64c98002826b) (w 0xa09dc9b10005 0x9ec001413f9352 0x5260fd8002828f 0xa0a6c21f0005)) (q (w 0x134400141658446 0x5ae38b800282d3 0xa0c8c2510005 0x16400141959426) (w 0x15602a800280b3 0x96a0d0c2b30005 0xb0c00141af800e 0x5ee0bd80028367)))) (q (q (q (w 0xa0dcc7fd0005 0x1c0ed4003804e 0x1e0038038804f 0x27c050872f09f1) (w 0xd0c0cd403981ba 0xb340cb8054813f 0x72650186c68143 0xc620e5c3070d05)) (q (w 0x17fc3fa41d58cee 0x13aa0edc55f025e 0xac03a41dd8496 0xe9c013402b872e) (w 0x1a84139802f021e 0xd942c08699035a 0x32017c3b30c12 0x25741c44075811a))) (q (q (w 0x4e4069804d0126 0xccc0a681810b06 0x8aa087c3590142 0x95419982e1006a) (w 0xb2439e802c829b 0x20c05083510302 0x6041648054805b 0x78605080cd0362)) (q (w 0x9a015c4670055 0x9e1a9846705d2 0x1ac20f1c5590d41 0x109c2b781630a4e) (w 0x116c3cd839483db 0xc1c35d41fb91d2 0xc4402942058d72 0x441d986e1072e))))) (q (q (q (q (w 0x3ba008c1cd0d42 0x19c0b1852702b2 0x15bc35081cb0022 0x7343518205084e) (w 0x39a008c013001e 0x712029c69b0caa 0x3c008807f0382 0x39e07786628023)) (q (w 0x39a0e2c2050d79 0x109c2b7816303da 0xecc30481e281cf 0x4c00781cd0022) (w 0x78e3b382068023 0x36e049824f01b5 0x440f6c07905f6 0x10340834205801e))) (q (q (w 0x21cc22d83fb10c2 0x1a72083c0f70f52 0x64c083867b005e 0x44353820503ba) (w 0x19ea008c013001e 0x109c2b7869b092e 0x46008807c805f 0x41e34281cb0d0d)) (q (w 0x7a20e5c0870021 0x3ec21341dd83c6 0x4408e81dd00ce 0x182406a41e38396) (w 0x78c00781e98766 0x15dc09e42058026 0x1ac0c980ef0356 0x19c0fc81a30456)))) (q (q (q (w 0x15bc08e83b502c2 0x4c0f18205084e 0x121a008c0110396 0x1f209ec1c3037a) (w 0x16e433d40118022 0x64e34d84270ade 0x1a8435183070d3d 0x70404841ab839a)) (q (w 0x3c0b381ab0e36 0xccc3a241ab8022 0x6ae00881ab03ba 0x67e1978167033d) (w 0x120d5c1ab00f9 0x59c07280130ff6 0x6ac008867b05ce 0x59c01887448023))) (q (q (w 0x46008807c8063 0x19c03589e7044d 0x1ae1b285a90632 0xcfa077c67b01de) (w 0xe8401780e500ce 0x109c2ee81c5020e 0x3c0e683230d36 0xcc2083c0110026)) (q (w 0xc6420583e101a2 0x41c0ee8067005e 0xdca083c0130022 0x1f5c185841f068a) (w 0x3520d5c40b0c0e 0x3c30681070eee 0x7ec36441078026 0x6040d980eb0182)))))) (q (q (q (q (q (w 0xa3408b41bd8382 0x193c0c080ad0126 0x22c1fa83cd0492 0x22e0de81dd00ce) (w 0x22c21789850f31 0xd6c45a80330046 0xf843eb842d0686 0x6840bd80130816)) (q (w 0x41c008838b0102 0x1f4c17e836e8067 0x20644b845b129a 0x1a6c01787050be5) (w 0x4c040867b07f6 0xcc08380110342 0x20a40254033801e 0x954280848d07b6))) (q (q (w 0x116c01188b5083e 0x1b84213856f112e 0xfec306872b0766 0xbc0c9815b000a) (w 0x41c0af869b001e 0x1f401980110026 0x59c2e184fc8047 0xce49b8022805f)) (q (w 0x195400280990245 0xbc1fd841d0dda 0xb9c0b380110066 0x1603e8023065e) (w 0x146c4f883530c31 0x1a740e386668023 0x1e2011c6a10d32 0x12e03e803385f6)))) (q (q (q (w 0xb740fd80c30175 0x3c427381970362 0x15dc03e824502d2 0x1404f81b301a6) (w 0x58c06881328117 0x22c2c180670362 0x4c06980eb0366 0x27c00784270ade)) (q (w 0x1f402580db000a 0xa3c0c0404b801e 0x5a40fd81970176 0x160c4af80d1048a) (w 0x149c0908067076a 0x34c07581b3038a 0x3c04f81cd019a 0x1f402586670026))) (q (q (w 0xcc049404b800a 0x12c0f6403380fa 0x160a025c00f00fa 0x34c0d981e10296) (w 0x22e002807d013e 0x19204cc32300f9 0xb2449680cf0826 0x1bcc0c88177001a)) (q (w 0x160c033816301a2 0x1f4213856f013e 0x43c0458093032a 0x28400780130132) (w 0x492032c0050096 0x28404980650412 0x4c04c810f0116 0x196002804b001e))))) (q (q (q (q (w 0x3f413e82a70955 0x3c025808b00ca 0x12e009800500fa 0x12c080819f003d) (w 0x12e002800f0026 0x6e412281b100fd 0x196002809f01a6 0x1942c188f706a9)) (q (w 0x2354002809f01a6 0x6ec1b482b680cb 0x4e43d4807f08b6 0x89407b84eb06ae) (w 0x1400988d500ca 0x604020858280cb 0x33406981b303c2 0x10600280a1013e))) (q (q (w 0x10b445a81b90879 0x27c20583e1005a 0x1f40598041029a 0x152016c00f000a) (w 0x209443981bb0a5a 0x160c040841910c2 0x1403e80b3013e 0x20c40481de8083)) (q (w 0x12c032802d0082 0x1f2016c00f000a 0x3c016801303d2 0x9cc2ab80268083) (w 0x1a8434c869d06a6 0x109c2e4856f0d3e 0x4c013c3b30c12 0x1f4018800f005a)))) (q (q (q (w 0x74c274402d8082 0x60401a82c900aa 0x10600280a1019a 0x42a025c0870059) (w 0x160a032c005013e 0x5841fd806707ea 0x2dc09f82b9098e 0xbec032800b015e)) (q (w 0x15bc016811d00f2 0x27c009800f084e 0x2e02586a7000a 0x2c0268075003d) (w 0x354002802d013e 0x3c1d986090026 0x1fc013400b80fa 0x109c2b7816100ce))) (q (q (w 0xb408e801300fa 0x2e007800b0062 0x26402686dd0b05 0xb408e809f0026) (w 0x3c213856f0016 0x4c06a401f800a 0x3c1d98609003e 0x404017834c803f)) (q (w 0x474007801f065e 0x7e03e800b005a 0xac41a882c90301 0xed40b080d100ce) (w 0x28408e84270ade 0x7c018804100b6 0x16002802d0016 0x199c33d87cb0d39))))))) (q (q (q (q (q (q (w 0x14c39282a28017 0x19ec2bb8655057e 0x15bc2ee85a90016 0x6fc34d842706ca) (w 0x4c0078203000a 0x4c0cf81368017 0x1a8200fc00f0016 0x7c03e402792ee)) (q (w 0x1a64133869c803f 0x1a8c016c0130d42 0x3c00f81cd005f 0xce0078033003f) (w 0x1a72020c11104dd 0x39418d404b8242 0x19ec10181bf0d36 0x140d384b30306))) (q (q (w 0x80c00f8033049e 0x103408a404d801e 0xa9415f80d102ea 0xe42029c67b053e) (w 0x1ac27680ef01a2 0x8f4144805300ae 0x60c1b285a9049e 0x80c00284b305ae)) (q (w 0xa7c20682be80a7 0x2e405883f50cf6 0xd942d4824f00a6 0x80c00284b30306) (w 0x1a6c1b6867a80a7 0x14259818300a6 0x4c1018033049e 0x1341b285a9003e)))) (q (q (q (w 0x73c35f4053801e 0x6640f5823d0346 0x14026805302fa 0xdb2026c01f0066) (w 0xd942d484b30306 0x93c002800f0406 0x13433d82e70066 0x2ac058804080a7)) (q (w 0x7dc09e823d039e 0x59c029817d03d6 0x7c0198005009a 0x6c41cb401f80fa) (w 0x62a019c32b0b22 0x43450e404188c6 0x7fc048845b0842 0xe541b7830d06f6))) (q (q (w 0x7bc01984e90382 0x34c0098035017a 0x80c06683610302 0xfc002801f00a2) (w 0xd840c082ab0366 0x136066801f000a 0x18a029c23f0cf9 0xb641f982970522)) (q (w 0x30c21c85770892 0x34c05e803503de 0x6cc06683610302 0x1400f82030482) (w 0x12c011403580a2 0x4c01a804b8cce 0x1a6201ac051009a 0x15e350869d0626))))) (q (q (q (q (w 0x4c01a805b8d36 0xd6075804d00a2 0x1a9c17d8195055d 0xef2026c00504b2) (w 0x199c34e81270876 0x18e33d80e50026 0x7c04980130099 0x2914002404d806a)) (q (w 0x15dc00b867a80cb 0x194025804d049e 0x7c00780130406 0x19ec15f83e6802f) (w 0x121c03381830aee 0x9640c082a106a2 0x1da2032c69b000a 0xa942d08615024e))) (q (q (w 0x9f40c1867b01ca 0x1a6c1278065007e 0x15c34d80630d4e 0x13400980170d36) (w 0xc40078035003e 0x21c00bc07d003e 0x9040b58022803f 0x47400283dd0d36)) (q (w 0x15bc0098203002e 0x3c00584270bd2 0x18402f800c8017 0x136031869a806b) (w 0x9740f9816b110e 0x18e00b801f000a 0x18c0fe816b0099 0x1400f801704ba)))) (q (q (q (w 0x1a6a031c00f0406 0x95400682410a8a 0x474030805f0292 0x1400f800b002e) (w 0x2e031800f0406 0x1c400682410699 0x18c0058023011a 0x474002800f0406)) (q (w 0xd434e400b802e 0x4740b58667058e 0x26c21385e905ce 0x5c002800f0406) (w 0x1f400580310016 0x12fa005c0050002 0x14dc00bc3fb012a 0x76422b401f8d36))) (q (q (w 0x7c036828f01f2 0xfc02083970622 0xcc06682390302 0x80c002800b0026) (w 0x1454131401f80a2 0x30401f82970176 0xc64068865500da 0x4c019801f00ce)) (q (w 0x80c11c8181017a 0x2c066800500a2 0x14a40568296803f 0x16c01f83f707f2) (w 0x80c11c81810906 0x2f400980cd00a2 0x2ea011c0050016 0x14dc14a884907d2)))))) (q (q (q (q (q (w 0xfc01184810a62 0x14410182390302 0x8e06680050016 0x120c294837300b5) (w 0x60428a801f0026 0x1402882030472 0x14da018c00b019a 0xa5c01884810ebe)) (q (w 0x2f401f80230152 0x1410182390302 0x14400f800b019a 0xd944b080528047) (w 0x120c4a383f68063 0x12040f283348067 0xf0c05d83b10066 0x120c4a388ce8067))) (q (q (w 0xd42408380806b 0xa3c018869b0066 0x60c01182b900da 0x604009803f01a6) (w 0x1402882030472 0x8e00f800b019a 0xc60738a0b0015 0x6042998295011e)) (q (w 0x33402882030472 0x19c002800b0026 0xcc07680308067 0xc6033801301a6) (w 0xc40368a0b01cd 0x1b4403380890e32 0x7c01184850316 0x8e40d980d30026)))) (q (q (q (w 0x1400580510406 0x5c34d401f819a 0xfec0828394802f 0x4c21385dd097e) (w 0x74c245831101a6 0x1ccc34d80510406 0xbc002801f0382 0xa1a00fc051039a)) (q (w 0xe8435d86bd099a 0x184402980e504fe 0x8c424683110a56 0x121424580130d36) (w 0x5c41698241055a 0x8e0288203000a 0xb4017c1010015 0x734011801f0d46))) (q (q (w 0x3d200fc08700a2 0x79a011c39306fa 0x69c098818101fe 0xb6002801f028e) (w 0x14541cb86ed1245 0x68c1268043061a 0x5fc00681250106 0x2c0a381a7005a)) (q (w 0x1eb2016c01f000a 0x47c049812b09ee 0xc619583670302 0x82c24381830635) (w 0x19ec224865502a6 0x24c12780ab0aee 0x69c4238181032a 0x2c018800f0406))))) (q (q (q (q (w 0xc6016801f000a 0xce00281a50015 0x752018c031009a 0x5c188839700ce) (w 0xa4c29980330d36 0xc401f8093051a 0x4c00f800b005a 0xb63cc800a802f)) (q (w 0x16a4018c36d00a5 0x1a6c368818306ca 0x4ac12784f7005a 0x69c0c0811f0126) (w 0x7c002800f0406 0x12a016c0170026 0x3c01680170026 0xce1278030805b))) (q (q (w 0xd6005840b0a65 0x1a6c36881830061 0xa141b285a9006a 0x13c049824f0516) (w 0x3c0a38013000a 0xb600b801f005a 0x5c016800f0095 0x221c01140178026)) (q (w 0x3c10180130326 0x8e00b811d000a 0x8c007816b0095 0x23ba00bc0170026) (w 0x8e0b881a3028e 0x60c0ca80330125 0xb617383650b52 0x140434e83130d41)))) (q (q (q (w 0x1b4421385e9005a 0x80c0d38013005e 0x5c173832f001e 0xb6002801f0046) (w 0x5ac28080110d39 0x3c01784270bd2 0xcbc016811d0026 0x7c011801705ce)) (q (w 0xa2008c07d000a 0x127c00781350042 0x14005801100fa 0x582000c0050002) (w 0x3a2002c319000e 0x15a405a82530ba6 0x384072812f0ec6 0x124c0eb81430072))) (q (q (w 0x63418384450922 0x1a7c35080c9035a 0x1ddc33d83b30dc2 0x1a8c007860d0c2a) (w 0x15bc00240078002 0xaec14f4005884e 0x6240bc400b84a6 0x75c0e884670ace)) (q (w 0x1444002803901c2 0xb6c1d986e10632 0xe6c2b5818d0016 0xecc37080968023) (w 0x75c2b4847e802f 0x144401c80e1036a 0xe6c16d83190962 0xecc370818d08f6)))))))) (q (q (q (q (q (q (w 0x173445983a8803f 0xd0424d85ff0c02 0x1494291844d078a 0x187c0c2829b053a) (w 0x8607085090a56 0x1d8c15e81b50a45 0x84005821b043a 0x241438184ee8017)) (q (w 0x460c6801100ce 0x19c03b83970d65 0x1b2c3b8801f0622 0x1b8426e80110392) (w 0x46000869f0766 0x5426780370ec1 0x56288830108e6 0x18b416083770149))) (q (q (w 0x8605381af04f2 0x840c780190889 0x15bc18c81610076 0xb6c27a862b084e) (w 0xecc370833b0736 0x7a010c52b0c3e 0x5a002c00508ce 0x5e0008067031a)) (q (w 0x9dc0db87630029 0xed415182a50146 0x2904222833d03b6 0x1bc00b86af08ce) (w 0x634002807300ee 0xecc370851d09ba 0x1272002c39b0ad6 0x6419e81b50ad2)))) (q (q (q (w 0x5622281550436 0x19c482802b0d41 0x1c0028010802f 0x19ec000869f001e) (w 0x1e022869c800b 0xfdc188843f06a6 0x172435086590822 0x1a6c4208001084e)) (q (w 0x35c213856f092e 0x14007831901a2 0x4600089050d32 0x31405f82430261) (w 0x199c0b7814f02a2 0x20bc17d8435028a 0x1a8c32c878d00f2 0x18ac08e86a70d42))) (q (q (w 0x58418c80d70a56 0x1a6400084270ade 0x40078011120a 0x1a84284800a8023) (w 0x14ac30f85a90d4e 0x38406e83650b32 0x58411a84dd08ee 0x15bc24b83190002)) (q (w 0x444828203084e 0x2e0078001000a 0xe840ae81730ccd 0x2441a7869d0c86) (w 0x19c0348013072a 0x9c434d80e50632 0x14005800f0406 0x152002c67b0002))))) (q (q (q (q (w 0x462005c2cd033a 0xad432c801d02ea 0x26641fd82b90206 0x14243c680d10dbe) (w 0x1a8c34c86a7042e 0x46295861f0d3e 0x1e3422a80490cb1 0x109c2b786990d36)) (q (w 0x199c40780068033 0x1a8400080771416 0x1e000801b0f1a 0x15c06c816d0cb1) (w 0x1c34d83190f1a 0x403b800f0406 0x6ac00c40078d32 0x1e00080070026))) (q (q (w 0x4ec04982a70211 0x5cc0a8805d0486 0xbec21a81450cce 0x4743158079105e) (w 0x6a43c6852b01a2 0x1a6435086a70b56 0x1c00782030002 0x140038011000a)) (q (w 0x8419440078002 0x1e00386a28023 0x86c08e80fb0b2d 0x91c10086450126) (w 0x83c15387a30462 0x60c11981810a76 0x23c400588a10422 0x140078203093e)))) (q (q (q (w 0x152005c001000e 0x940c08183059a 0x27401d8141002a 0x16ac0d4859901a2) (w 0x1a8434f81ad06ca 0xe03b80030a3a 0xadc286824f07b1 0x27400a8183030e)) (q (w 0x6a42cc80d10076 0xc0fa83650b56 0x1474350869f035a 0x426e800f00ee) (w 0x1c002800b0d32 0x196419c82828007 0x4b42bb85c9087e 0x85c21381a906a6))) (q (q (w 0x1a8434e80570096 0x3c009800108ee 0x6b400840078d32 0x1a9c284800f0d42) (w 0x1414c89050d3e 0xe00180070002 0x4c34e852702b1 0x1a6c18c80d90cb2)) (q (w 0x20ac01e4007834a 0x17a400981270d3a 0x40348643084e 0x2e03387330d36) (w 0x108c34e4007800e 0x3440a08013049e 0x109c2b7831902c2 0x13ba008c39b05b6)))))) (q (q (q (q (w 0x4403382150e02 0x1a7c0d6834f060e 0x4351800701be 0x1a84306877706b2) (w 0x60c302821a800f 0x166400088f10016 0x14340c3400b86ca 0x93c02c83d903ea)) (q (w 0x2740968141002a 0x147418c816101a2 0xd942cc84270ade 0x1a7c00b869f0d42) (w 0x1374009869d0016 0x80c1ac8001000e 0xc1cd85f9001e 0x7c40d74007800a))) (q (q (w 0xe8409680790ed2 0x1a9c34d869d01c6 0x109c2b78161013a 0x4c1cd82db0632) (w 0x56c4f8400b8532 0xe54188834f04fe 0x1a6c34e83a1072e 0x4c03384270bd2)) (q (w 0x3c10181bf0016 0x2e00380050006 0x19642bb882b0ccd 0x1a6c34e83a1084a) (w 0x109c2f485dd0d4e 0x9c10a8010802b 0x1a8c0d68047018e 0x17e435386a10d3e)))) (q (q (q (w 0x430687770736 0x4c00a4011801e 0x1c0058010802b 0xcb4094400b800a) (w 0x2c0cd80f30012 0x1a9a004c0050006 0x217c1fd848d0236 0x187c0078203010a)) (q (w 0xc00380150a56 0x1ec06588668017 0x50400680250226 0x117c1b4840d023a) (w 0xdfc1c187df02c2 0x23543b98067061a 0xc5403f84e70c52 0x2400081650026))) (q (q (w 0x1c00584270ade 0x600780050006 0x23dc47c87a908b5 0x40cd801311aa) (w 0x14004800b001e 0x1a72000c0070006 0xb9c0b3801302ae 0x7d0002)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h32 h40 h55 h59 h61 h62 h79 h95 h96 h112 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1103 82),Z2233,Z3799⟩,⟨Z336,(R u18 Z1306 18),Z2630,Z4040⟩,⟨Z569,(R u62 Z1510 62),(R u125 Z2957 125),Z569⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1949 98),Z3467,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z125 65),Z1158,Z2273,Z3860⟩,⟨(R u1 Z421 1),(R (R Z1364 u31 31) u59 59),Z2679,(R (R Z4074 u32 32) u96 96)⟩,⟨(R u15 Z622 15),(R Z1770 u33 33),(R Z3092 u59 59),(R u15 Z622 15)⟩,⟨Z961,Z2076,Z3574,Z961⟩⟩,⟨⟨(R u65 Z225 65),Z1214,(R u112 Z2357 112),Z3902⟩,⟨Z488,Z1414,(R u125 Z2734 125),Z4131⟩,⟨(R Z668 u79 79),(R u34 Z1813 34),(R u127 (R u125 Z3165 125) 127),(R Z668 u79 79)⟩,⟨(R u82 Z1007 82),(R Z2115 u97 97),Z3661,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1264,(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3935⟩,⟨(R u15 Z529 15),Z1453,(R Z2881 u55 55),(R u15 Z529 15)⟩,⟨(R (R u15 Z748 15) u31 31),Z1882,Z3318,(R (R u15 Z748 15) u31 31)⟩,⟨Z1051,(R Z2191 u59 59),Z3733,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1113 82),(R u112 Z2254 112),Z3806⟩,⟨(R Z348 u79 79),(R u82 Z1322 82),(R (R Z2645 u119 119) u123 123),(R (R Z4050 u32 32) u96 96)⟩,⟨Z606,(R u98 Z1735 98),(R u62 Z2966 62),Z606⟩,⟨Z926,Z1971,Z3500,Z926⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1177 u95 95) u119 119),(R Z2300 u61 61),Z3868⟩,⟨(R u65 Z434 65),Z1370,Z2690,Z4103⟩,⟨(R u15 Z631 15),Z1780,Z3111,(R u15 Z631 15)⟩,⟨(R Z966 u81 81),(R Z2086 u33 33),Z3579,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),Z1227,(R u112 Z2368 112),Z3908⟩,⟨(R Z507 u66 66),Z1424,(R Z2749 u119 119),Z4158⟩,⟨Z695,(R u98 Z1839 98),(R u62 Z3194 62),Z695⟩,⟨(R u82 Z1011 82),(R u34 Z2125 34),Z3686,(R u82 Z1011 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1273,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3949⟩,⟨Z542,(R (R Z1470 u31 31) u61 61),(R (R (R Z2909 u104 104) u119 119) u128 128),Z542⟩,⟨(R u15 Z778 15),Z1894,Z3327,(R u15 Z778 15)⟩,⟨Z1064,Z2198,Z3739,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1121 82),Z2259,Z3826⟩,⟨Z385,(R u82 Z1329 82),Z2653,Z4059⟩,⟨Z612,Z1746,Z2994,Z612⟩,⟨Z937,(R (R Z2006 u104 104) u111 111),Z3538,Z937⟩⟩,⟨⟨(R Z188 u66 66),Z1182,(R u125 Z2310 125),Z3880⟩,⟨(R u65 Z446 65),(R (R Z1390 u95 95) u123 123),(R Z2697 u114 114),Z4111⟩,⟨Z650,Z1792,(R (R Z3119 u123 123) u128 128),Z650⟩,⟨(R u18 Z972 18),Z2094,Z3596,(R u18 Z972 18)⟩⟩,⟨⟨Z244,Z1236,(R u63 Z2396 63),Z3915⟩,⟨Z512,Z1436,(R Z2776 u50 50),Z4165⟩,⟨Z721,Z1854,(R u62 (R Z3199 u61 61) 62),Z721⟩,⟨Z1027,(R u98 Z2152 98),Z3704,Z1027⟩⟩,⟨⟨(R u15 Z315 15),(R Z1285 u81 81),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3956⟩,⟨Z554,(R u125 Z1482 125),Z2922,Z554⟩,⟨(R u112 Z816 112),Z1905,Z3339,(R u112 Z816 112)⟩,⟨(R Z1072 u81 81),(R (R Z2217 u111 111) u123 123),Z3763,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1153 u31 31) u55 55),(R u112 Z2266 112),Z3840⟩,⟨(R Z404 u104 104),Z1341,Z2664,(R (R Z4067 u32 32) u96 96)⟩,⟨Z616,Z1764,(R (R Z3016 u114 114) u126 126),Z616⟩,⟨Z950,(R (R Z2010 u111 111) u119 119),Z3543,Z950⟩⟩,⟨⟨(R u1 Z211 1),Z1189,(R u62 Z2337 62),Z3884⟩,⟨(R u65 Z452 65),Z1394,(R (R Z2721 u55 55) u61 61),Z4127⟩,⟨Z663,(R u40 (R u34 Z1800 34) 40),(R u127 (R u125 Z3161 125) 127),Z663⟩,⟨(R u82 Z997 82),Z2106,Z3633,(R u82 Z997 82)⟩⟩,⟨⟨Z281,Z1251,(R u63 (R u15 Z2402 15) 63),(R (R Z3925 u32 32) u96 96)⟩,⟨(R u15 Z519 15),(R Z1443 u96 96),(R (R Z2801 u114 114) u126 126),(R u15 Z519 15)⟩,⟨(R u15 Z729 15),Z1872,(R u63 (R u62 Z3265 62) 63),(R u15 Z729 15)⟩,⟨Z1043,(R u98 Z2161 98),Z3719,Z1043⟩⟩,⟨⟨Z329,(R u18 Z1293 18),(R (R Z2615 u55 55) u59 59),Z4034⟩,⟨(R Z561 u79 79),(R Z1494 u95 95),(R (R Z2938 u59 59) u61 61),(R Z561 u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1924 34),Z3462,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1081 18),(R (R Z2222 u111 111) u123 123),Z3787,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1107 82),(R u112 Z2250 112),Z3800⟩,⟨Z342,(R u18 Z1308 18),(R (R Z2641 u119 119) u123 123),Z4044⟩,⟨Z575,Z1532,Z2958,Z575⟩,⟨Z917,(R u98 Z1950 98),Z3488,Z917⟩⟩,⟨⟨(R u65 Z126 65),Z1161,Z2294,Z3861⟩,⟨(R u1 Z423 1),(R (R Z1366 u31 31) u59 59),Z2680,(R (R Z4075 u32 32) u96 96)⟩,⟨Z625,Z1777,(R Z3093 u59 59),Z625⟩,⟨Z962,Z2077,Z3575,Z962⟩⟩,⟨⟨(R u65 Z226 65),Z1215,(R u112 Z2359 112),(R (R Z3903 u32 32) u96 96)⟩,⟨Z491,(R Z1415 u32 32),(R u125 Z2735 125),Z4153⟩,⟨(R Z670 u79 79),(R u98 Z1827 98),(R u127 (R u125 Z3166 125) 127),(R Z670 u79 79)⟩,⟨(R u82 Z1008 82),(R Z2116 u97 97),Z3670,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1265,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3944⟩,⟨(R u15 Z530 15),Z1455,Z2898,(R u15 Z530 15)⟩,⟨(R (R u15 Z749 15) u31 31),Z1887,Z3319,(R (R u15 Z749 15) u31 31)⟩,⟨Z1052,(R Z2193 u59 59),Z3735,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1114 82),(R u112 Z2255 112),Z3809⟩,⟨(R u40 Z362 40),(R u82 Z1323 82),(R (R Z2646 u119 119) u123 123),Z4053⟩,⟨Z608,(R u98 Z1736 98),(R u62 Z2971 62),Z608⟩,⟨Z934,(R Z1984 u55 55),Z3505,Z934⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1179 u95 95) u119 119),(R Z2302 u61 61),Z3873⟩,⟨(R u65 Z440 65),Z1375,Z2691,Z4104⟩,⟨(R u15 Z632 15),Z1789,Z3112,(R u15 Z632 15)⟩,⟨(R Z967 u81 81),(R Z2088 u33 33),Z3582,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1229 u96 96),(R u112 Z2370 112),Z3912⟩,⟨(R Z509 u66 66),Z1428,Z2753,Z4160⟩,⟨Z718,(R u98 Z1840 98),(R u62 Z3195 62),Z718⟩,⟨(R u82 Z1012 82),(R u98 Z2145 98),Z3688,(R u82 Z1012 82)⟩⟩,⟨⟨(R u15 Z309 15),Z1274,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3950⟩,⟨Z546,(R (R Z1471 u31 31) u61 61),(R (R (R Z2910 u104 104) u119 119) u128 128),Z546⟩,⟨(R u15 Z779 15),(R Z1900 u97 97),Z3333,(R u15 Z779 15)⟩,⟨Z1065,Z2200,Z3741,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1129,(R u112 Z2261 112),Z3830⟩,⟨Z387,(R u82 Z1332 82),Z2654,Z4060⟩,⟨Z613,Z1751,Z2995,Z613⟩,⟨(R Z940 u17 17),(R (R Z2007 u104 104) u119 119),Z3539,(R Z940 u17 17)⟩⟩,⟨⟨(R Z190 u66 66),Z1185,(R Z2324 u111 111),Z3881⟩,⟨(R u65 Z447 65),(R Z1391 u123 123),(R Z2699 u114 114),Z4112⟩,⟨Z651,(R Z1794 u97 97),(R (R Z3120 u123 123) u128 128),Z651⟩,⟨(R u18 Z974 18),Z2100,Z3613,(R u18 Z974 18)⟩⟩,⟨⟨Z275,Z1239,(R u63 (R u15 Z2398 15) 63),Z3916⟩,⟨(R u15 Z513 15),Z1440,Z2782,(R u15 Z513 15)⟩,⟨Z722,Z1866,(R u62 (R Z3200 u61 61) 62),Z722⟩,⟨Z1032,(R u98 Z2154 98),Z3706,Z1032⟩⟩,⟨⟨(R u15 Z317 15),(R Z1286 u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3958⟩,⟨Z558,(R u125 Z1491 125),(R (R Z2933 u59 59) u61 61),Z558⟩,⟨(R u112 Z818 112),(R u34 Z1910 34),Z3341,(R u112 Z818 112)⟩,⟨(R Z1074 u81 81),(R Z2218 u111 111),Z3765,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1154 u31 31) u55 55),(R u112 Z2267 112),Z3841⟩,⟨(R Z405 u104 104),Z1349,(R Z2670 u50 50),(R (R Z4068 u32 32) u96 96)⟩,⟨Z617,Z1765,(R (R Z3017 u114 114) u126 126),Z617⟩,⟨Z951,(R u40 Z2021 40),Z3553,Z951⟩⟩,⟨⟨(R u1 Z212 1),Z1192,(R u62 Z2339 62),Z3885⟩,⟨Z455,Z1398,(R (R Z2722 u55 55) u61 61),Z4128⟩,⟨Z664,(R u34 Z1801 34),(R u127 (R u125 Z3162 125) 127),Z664⟩,⟨(R u82 Z998 82),(R Z2111 u97 97),Z3635,(R u82 Z998 82)⟩⟩,⟨⟨Z282,(R Z1256 u17 17),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3929⟩,⟨Z522,(R Z1445 u96 96),(R (R Z2804 u114 114) u126 126),Z522⟩,⟨(R u15 Z735 15),(R Z1875 u33 33),(R u63 (R u62 Z3266 62) 63),(R u15 Z735 15)⟩,⟨(R Z1044 u17 17),(R u98 Z2163 98),Z3721,(R Z1044 u17 17)⟩⟩,⟨⟨Z330,(R u18 Z1297 18),(R (R Z2616 u55 55) u59 59),(R (R Z4035 u32 32) u96 96)⟩,⟨(R Z563 u79 79),Z1500,(R u125 Z2943 125),(R Z563 u79 79)⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z3463,(R u82 Z906 82)⟩,⟨(R u18 Z1083 18),Z2223,Z3789,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1108 82),Z2252,Z3803⟩,⟨Z345,(R u82 Z1316 82),(R (R Z2642 u119 119) u123 123),Z4045⟩,⟨Z597,Z1534,(R Z2962 u123 123),Z597⟩,⟨Z922,(R Z1955 u104 104),Z3489,Z922⟩⟩,⟨⟨(R u65 Z127 65),Z1167,(R Z2297 u61 61),Z3863⟩,⟨(R u1 Z424 1),(R (R Z1367 u31 31) u59 59),Z2681,(R (R Z4076 u32 32) u96 96)⟩,⟨Z628,Z1778,(R Z3094 u59 59),Z628⟩,⟨Z963,Z2080,Z3577,Z963⟩⟩,⟨⟨(R u65 Z231 65),Z1218,Z2362,Z3906⟩,⟨Z497,(R Z1420 u32 32),Z2736,Z4155⟩,⟨Z681,(R u98 Z1828 98),(R (R u125 Z3175 125) u126 126),Z681⟩,⟨(R u82 Z1009 82),(R u34 Z2119 34),Z3683,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1267,Z2488,Z3945⟩,⟨(R u15 Z531 15),Z1464,(R (R (R Z2906 u104 104) u119 119) u128 128),(R u15 Z531 15)⟩,⟨(R (R u15 Z750 15) u31 31),Z1892,Z3323,(R (R u15 Z750 15) u31 31)⟩,⟨Z1053,(R Z2195 u59 59),Z3737,Z1053⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1115 82),(R u112 Z2256 112),Z3814⟩,⟨(R u40 Z363 40),(R u82 Z1325 82),Z2647,Z4054⟩,⟨Z610,(R u98 Z1739 98),(R u62 Z2972 62),Z610⟩,⟨Z935,Z1997,Z3524,Z935⟩⟩,⟨⟨Z139,(R (R Z1180 u95 95) u119 119),Z2307,Z3874⟩,⟨(R u65 Z441 65),Z1381,Z2693,Z4108⟩,⟨(R u15 Z633 15),Z1790,Z3117,(R u15 Z633 15)⟩,⟨(R Z969 u81 81),Z2091,Z3591,(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1234 u96 96),(R Z2380 u126 126),Z3913⟩,⟨(R Z510 u66 66),Z1429,(R u62 Z2755 62),Z4162⟩,⟨Z719,(R Z1850 u104 104),(R u62 Z3196 62),Z719⟩,⟨Z1023,(R u98 Z2148 98),Z3697,Z1023⟩⟩,⟨⟨Z310,Z1277,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3951⟩,⟨Z547,(R (R Z1473 u31 31) u61 61),Z2912,Z547⟩,⟨(R u15 Z782 15),(R Z1901 u97 97),Z3335,(R u15 Z782 15)⟩,⟨(R Z1070 u81 81),Z2205,Z3745,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1141,(R u112 Z2262 112),Z3835⟩,⟨(R Z402 u104 104),(R u82 Z1334 82),Z2655,Z4061⟩,⟨Z614,Z1754,Z3007,Z614⟩,⟨(R Z941 u17 17),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3540,(R Z941 u17 17)⟩⟩,⟨⟨(R Z191 u66 66),Z1186,Z2329,Z3882⟩,⟨(R u65 Z449 65),(R (R Z1392 u95 95) u123 123),Z2700,Z4114⟩,⟨Z652,(R Z1795 u97 97),(R Z3121 u123 123),Z652⟩,⟨(R u18 Z983 18),Z2102,Z3620,(R u18 Z983 18)⟩⟩,⟨⟨Z276,Z1247,(R u63 Z2399 63),Z3923⟩,⟨(R u15 Z517 15),(R Z1441 u96 96),Z2783,(R u15 Z517 15)⟩,⟨Z723,Z1867,(R u62 (R Z3201 u61 61) 62),Z723⟩,⟨Z1038,(R u98 Z2157 98),Z3716,Z1038⟩⟩,⟨⟨(R u15 Z318 15),Z1288,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4019 u32 32) u96 96)⟩,⟨(R Z559 u79 79),(R u125 Z1492 125),(R (R Z2934 u59 59) u61 61),(R Z559 u79 79)⟩,⟨(R u112 Z821 112),(R u40 (R u34 Z1916 34) 40),Z3452,(R u112 Z821 112)⟩,⟨Z1076,(R (R Z2219 u111 111) u123 123),Z3773,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1155 u31 31) u55 55),(R u112 Z2268 112),Z3854⟩,⟨(R u1 Z417 1),Z1355,(R Z2673 u50 50),(R (R Z4069 u32 32) u96 96)⟩,⟨Z618,(R Z1768 u33 33),Z3071,Z618⟩,⟨Z952,Z2064,Z3559,Z952⟩⟩,⟨⟨(R u1 Z213 1),Z1211,(R Z2351 u48 48),Z3886⟩,⟨Z460,Z1403,(R (R Z2724 u55 55) u61 61),Z4129⟩,⟨(R Z666 u79 79),(R u34 Z1802 34),(R u127 (R u125 Z3163 125) 127),(R Z666 u79 79)⟩,⟨(R u82 Z999 82),(R Z2112 u97 97),Z3644,(R u82 Z999 82)⟩⟩,⟨⟨Z287,(R Z1259 u17 17),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3930⟩,⟨(R u15 Z524 15),(R Z1446 u96 96),Z2859,(R u15 Z524 15)⟩,⟨(R (R u15 Z745 15) u31 31),Z1880,(R u63 Z3269 63),(R (R u15 Z745 15) u31 31)⟩,⟨(R Z1046 u17 17),Z2170,Z3722,(R Z1046 u17 17)⟩⟩,⟨⟨Z332,(R u18 Z1299 18),(R (R Z2619 u55 55) u59 59),Z4038⟩,⟨(R Z564 u79 79),(R u62 Z1507 62),(R u125 Z2944 125),(R Z564 u79 79)⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z3464,(R u82 Z907 82)⟩,⟨(R u18 Z1087 18),Z2231,Z3791,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1109 82),Z2253,Z3805⟩,⟨(R Z347 u79 79),(R u82 Z1319 82),(R Z2644 u123 123),Z4046⟩,⟨Z604,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2965,Z604⟩,⟨Z924,Z1958,Z3495,Z924⟩⟩,⟨⟨(R u65 Z128 65),(R Z1176 u95 95),(R Z2299 u61 61),Z3866⟩,⟨(R u1 Z426 1),Z1369,Z2682,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u15 Z630 15),Z1779,(R Z3096 u59 59),(R u15 Z630 15)⟩,⟨(R Z964 u81 81),Z2083,Z3578,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),Z1224,Z2364,Z3907⟩,⟨Z498,Z1423,(R u125 Z2744 125),Z4156⟩,⟨Z694,(R u98 Z1829 98),(R u62 Z3193 62),Z694⟩,⟨(R u82 Z1010 82),(R u34 Z2122 34),Z3684,(R u82 Z1010 82)⟩⟩,⟨⟨Z300,Z1271,Z2499,(R (R Z3946 u32 32) u96 96)⟩,⟨Z541,(R (R Z1469 u31 31) u61 61),(R (R Z2907 u119 119) u128 128),Z541⟩,⟨Z777,Z1893,Z3325,Z777⟩,⟨Z1063,(R Z2196 u59 59),Z3738,Z1063⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1120 82),Z2257,Z3823⟩,⟨Z384,(R u82 Z1328 82),Z2652,Z4055⟩,⟨Z611,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 Z2978 62),Z611⟩,⟨Z936,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3525,Z936⟩⟩,⟨⟨Z185,(R (R Z1181 u95 95) u119 119),Z2309,Z3875⟩,⟨(R u65 Z443 65),(R (R Z1389 u95 95) u123 123),(R Z2696 u114 114),Z4109⟩,⟨(R u15 Z634 15),Z1791,(R (R Z3118 u123 123) u128 128),(R u15 Z634 15)⟩,⟨(R u18 Z971 18),Z2093,Z3595,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R u63 Z2394 63),Z3914⟩,⟨(R Z511 u66 66),Z1430,(R u62 Z2762 62),Z4163⟩,⟨Z720,Z1852,(R u62 (R Z3198 u61 61) 62),Z720⟩,⟨Z1025,(R u98 Z2151 98),Z3703,Z1025⟩⟩,⟨⟨(R u15 Z314 15),(R Z1282 u81 81),Z2525,Z3955⟩,⟨Z548,(R u125 Z1480 125),Z2921,Z548⟩,⟨Z814,(R Z1903 u97 97),Z3337,Z814⟩,⟨(R Z1071 u81 81),Z2211,Z3756,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1151 u31 31) u55 55),Z2265,Z3837⟩,⟨(R Z403 u104 104),Z1337,Z2656,Z4063⟩,⟨Z615,Z1763,(R (R Z3012 u114 114) u126 126),Z615⟩,⟨Z948,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3542,Z948⟩⟩,⟨⟨(R u1 Z207 1),Z1188,(R u62 Z2335 62),Z3883⟩,⟨(R u65 Z450 65),(R (R Z1393 u95 95) u123 123),Z2710,Z4118⟩,⟨Z653,(R Z1796 u97 97),(R (R Z3122 u123 123) u128 128),Z653⟩,⟨(R u18 Z985 18),Z2103,Z3632,(R u18 Z985 18)⟩⟩,⟨⟨Z277,Z1248,(R u63 (R u15 Z2401 15) 63),Z3924⟩,⟨(R u15 Z518 15),(R Z1442 u96 96),Z2795,(R u15 Z518 15)⟩,⟨(R u15 Z725 15),Z1868,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u15 Z725 15)⟩,⟨Z1039,(R u98 Z2160 98),Z3718,Z1039⟩⟩,⟨⟨(R u15 Z320 15),(R u18 Z1290 18),Z2594,Z4032⟩,⟨(R Z560 u79 79),(R u125 Z1493 125),(R (R Z2935 u59 59) u61 61),(R Z560 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1922 34),Z3458,(R (R Z824 u79 79) u96 96)⟩,⟨(R u18 Z1077 18),(R (R Z2221 u111 111) u123 123),Z3774,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1156,Z2269,Z3858⟩,⟨(R u1 Z420 1),(R (R Z1363 u31 31) u59 59),Z2678,(R (R Z4073 u32 32) u96 96)⟩,⟨(R u15 Z621 15),(R Z1769 u33 33),Z3087,(R u15 Z621 15)⟩,⟨Z960,Z2065,Z3560,Z960⟩⟩,⟨⟨(R u65 Z221 65),Z1212,(R u112 Z2356 112),Z3901⟩,⟨Z486,Z1404,(R (R Z2726 u55 55) u61 61),Z4130⟩,⟨(R Z667 u79 79),(R u40 (R u34 Z1811 34) 40),(R u127 (R u125 Z3164 125) 127),(R Z667 u79 79)⟩,⟨(R u82 Z1000 82),(R Z2114 u97 97),Z3651,(R u82 Z1000 82)⟩⟩,⟨⟨Z288,Z1262,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3934⟩,⟨(R u15 Z525 15),Z1447,Z2872,(R u15 Z525 15)⟩,⟨(R (R u15 Z747 15) u31 31),Z1881,Z3317,(R (R u15 Z747 15) u31 31)⟩,⟨(R Z1048 u17 17),Z2185,Z3724,(R Z1048 u17 17)⟩⟩,⟨⟨Z333,(R u18 Z1303 18),(R (R Z2620 u55 55) u59 59),Z4039⟩,⟨Z565,(R u62 Z1509 62),(R u125 Z2956 125),Z565⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3465,(R u82 Z910 82)⟩,⟨(R u18 Z1094 18),Z2232,Z3793,(R u18 Z1094 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
