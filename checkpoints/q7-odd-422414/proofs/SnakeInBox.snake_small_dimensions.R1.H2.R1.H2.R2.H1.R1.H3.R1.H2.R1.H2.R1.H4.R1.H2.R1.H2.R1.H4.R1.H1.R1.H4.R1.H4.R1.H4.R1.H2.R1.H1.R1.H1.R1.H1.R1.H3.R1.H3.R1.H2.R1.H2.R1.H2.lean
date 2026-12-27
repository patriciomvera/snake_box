import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 139100906021045) (lf 1908841) (lf 138548935098396)) (node (lf 14161436819) (lf 99739700883462732043010058) (lf 1990887) (lf 15369453626)) (node (lf 811043) (lf 1744981) (lf 3195205) (lf 16241279077)) (node (lf 97318524477583) (lf 53332555816989) (lf 3391869) (lf 97318524477583))) (node (node (lf 11208417415) (lf 1630403) (lf 129758144315562) (lf 15033172003)) (node (lf 12282159251) (lf 630797) (lf 1711436585662906428) (lf 15435874371)) (node (lf 56628003266567) (lf 52232641470535) (lf 3359063) (lf 56628003266567)) (node (lf 97318524493969) (lf 139103322218709) (lf 95667175669776) (lf 97318524493969))) (node (node (lf 43433863536647) (lf 1630279) (lf 139104127639725) (lf 13087653934)) (node (lf 12550643867) (lf 5302231057) (lf 3383707) (lf 133054732320846)) (node (lf 32438747504683) (lf 6510288969) (lf 3359079) (lf 32438747504683)) (node (lf 12685058227) (lf 1843297) (lf 1335448) (lf 12685058227))) (node (node (lf 1204243) (lf 1646665) (lf 1990771) (lf 14362787926)) (node (lf 121508719730843) (lf 63228026216531) (lf 3522863) (lf 131956025983066)) (node (lf 7315267629) (lf 50033349713947) (lf 3482023) (lf 7315267629)) (node (lf 103916399583387) (lf 893029) (lf 10469269532) (lf 103916399583387)))) (node (node (node (lf 1335443) (lf 139100905906333) (lf 132506789404873) (lf 1491107)) (node (lf 117108525670547) (lf 129207314784459) (lf 1892535) (lf 133053390143546)) (node (lf 1859747) (lf 7852499029) (lf 3342661) (lf 131956831289446)) (node (lf 96768768655502) (lf 68725987057741) (lf 3506557) (lf 96768768655502))) (node (node (lf 92918464454791) (lf 630857) (lf 62129722712141) (lf 15436374118)) (node (lf 14429642887) (lf 13758980237) (lf 139104597278908) (lf 16107724912)) (node (lf 100616656707719) (lf 12617996332616565440534) (lf 3539287) (lf 100616656707719)) (node (lf 132503030800529) (lf 139103322218653) (lf 113259361976336) (lf 132503030800529))) (node (node (lf 113809185431687) (lf 47834057990151) (lf 9298226494919463764140) (lf 123156980039726)) (node (lf 12550627475) (lf 7584096335) (lf 3522845) (lf 14362124374)) (node (lf 58827026554891) (lf 123709622509721) (lf 3178857) (lf 58827026554891)) (node (lf 16443154581) (lf 12986944728738600517664) (lf 1597592) (lf 16443154581))) (node (node (lf 5570224147) (lf 860233) (lf 1666395641519685682) (lf 1876150)) (node (lf 1261718) (lf 102157552558725185994768402) (lf 3359035) (lf 15369764960)) (node (lf 15906218155) (lf 12765570287405265141786) (lf 3506547) (lf 15906218155)) (node (lf 846779546229620890) (lf 1941733) (lf 102265050841116) (lf 846779546229620890)))) (node (node (node (lf 2617368583) (lf 499745) (lf 1925227) (lf 1335363)) (node (lf 152833659912198) (lf 1053955576194228418) (lf 958569) (lf 14362001475)) (node (lf 1417385) (lf 14832836821) (lf 3162443) (lf 133056611369066)) (node (lf 3288719377) (lf 105181121517887267174711324) (lf 3408255) (lf 3288719377))) (node (node (lf 1812062219) (lf 1745091) (lf 68727060930605) (lf 16107462768)) (node (lf 118757524684948) (lf 5302214727) (lf 3162371) (lf 117661569302606)) (node (lf 6715398561535624495238) (lf 118211661586583) (lf 3244381) (lf 6715398561535624495238)) (node (lf 1378133375235407890) (lf 9298154428528259072156) (lf 15369109520) (lf 1378133375235407890))) (node (node (lf 11745222791) (lf 118211393167559) (lf 7584194609) (lf 128654538260526)) (node (lf 981886983818403986) (lf 6510190609) (lf 3260709) (lf 131955757547606)) (node (lf 1053937981860438178) (lf 1008925627905638600) (lf 3391851) (lf 1053937981860438178)) (node (lf 1531963) (lf 1859683) (lf 15033630816) (lf 1531963))) (node (node (lf 10134659219) (lf 15638143177) (lf 8389566579) (lf 16241836146)) (node (lf 2214830097) (lf 118211795902611) (lf 3277117) (lf 133055940280416)) (node (lf 1433647) (lf 990912328639266970) (lf 3252619) (lf 1433647)) (node (lf 4094124061) (lf 1612345848116297766) (lf 119857237147676) (lf 4094124061)))) (node (node (node (lf 9597689991) (lf 581699) (lf 1630362445917274154) (lf 14362001443)) (node (lf 12282175639) (lf 6241755211) (lf 68727329366109) (lf 15033172035)) (node (lf 1876141) (lf 9003002018649834406036) (lf 3211601) (lf 138554706460786)) (node (lf 7583703085) (lf 123709890977949) (lf 3539327) (lf 7583703085))) (node (node (lf 112161730035853) (lf 1745101) (lf 139104396091627) (lf 16912769148)) (node (lf 32437539397643) (lf 13893189774) (lf 3416479) (lf 15369617486)) (node (lf 15637749927) (lf 5973401685) (lf 3490145) (lf 15637749927)) (node (lf 102816619585683) (lf 6510338127) (lf 133050571571216) (lf 102816619585683))) (node (node (lf 927837190414786694) (lf 127008023109831) (lf 132506990739632) (lf 12483739706)) (node (lf 85837127663781805736280084) (lf 12396716473472743178256) (lf 3211559) (lf 14630559834)) (node (lf 4094009387) (lf 1008925627771322520) (lf 3342701) (lf 4094009387)) (node (lf 1414163272303001642) (lf 8929260084949279064226) (lf 15704719466) (lf 1414163272303001642))) (node (node (lf 12013723795) (lf 58829174317131) (lf 139104664576181) (lf 117660227125306)) (node (lf 1335331) (lf 133605361344659) (lf 3440961) (lf 15704342629)) (node (lf 1360113478899384334) (lf 1810525) (lf 3449251) (lf 1360113478899384334)) (node (lf 4094009373) (lf 15638257831) (lf 126454307012636) (lf 4094009373))))) (node (node (node (node (lf 1204359) (lf 139100906021037) (lf 7584161895) (lf 11677319203)) (node (lf 7748434236364146507923) (lf 99740291179273090748661770) (lf 1990871) (lf 126456320278586)) (node (lf 1368227) (lf 5973385299) (lf 3227973) (lf 16242221170)) (node (lf 96218744414351) (lf 68725718605853) (lf 3416479) (lf 96218744414351))) (node (node (lf 13355901063) (lf 1663171) (lf 129207784521898) (lf 15033720928)) (node (lf 14429642899) (lf 7315628109) (lf 1711436585126035516) (lf 15436636262)) (node (lf 1324083581831888902) (lf 12617996333166656897094) (lf 3408215) (lf 1324083581831888902)) (node (lf 132503030849705) (lf 123709890928797) (lf 12214992912) (lf 132503030849705))) (node (node (lf 9961593089371192508422) (lf 47834058006599) (lf 139104396091597) (lf 113261375242286)) (node (lf 14698127515) (lf 6510207049) (lf 3293455) (lf 138552290541646)) (node (lf 58827831877675) (lf 123709622509781) (lf 3408231) (lf 58827831877675)) (node (lf 12148170901) (lf 6510321753) (lf 11678187566) (lf 12148170901))) (node (node (lf 3422724115) (lf 598087) (lf 64329148555347) (lf 14631223386)) (node (lf 990895282651873428) (lf 50033618214931) (lf 3162419) (lf 133055537627226)) (node (lf 7315365933) (lf 12765570287955625001034) (lf 3359091) (lf 7315365933)) (node (lf 103366643826858) (lf 958565) (lf 10940022812) (lf 103366643826858)))) (node (node (node (lf 1597587) (lf 851282596235411612) (lf 132506789404841) (lf 12482723875)) (node (lf 99516339658901) (lf 129207314800843) (lf 1761463) (lf 138550948364346)) (node (lf 160535408902178) (lf 14564368595) (lf 3162439) (lf 133056342933606)) (node (lf 96218677297294) (lf 53332555702301) (lf 3539325) (lf 96218677297294))) (node (node (lf 110510650499207) (lf 11953940565911115726914) (lf 62129722712109) (lf 15704342563)) (node (lf 14429905047) (lf 15906611405) (lf 139104060407996) (lf 16241279043)) (node (lf 100617059360903) (lf 14564384967) (lf 3359067) (lf 100617059360903)) (node (lf 797232803100295312) (lf 139103053717661) (lf 117657408552976) (lf 797232803100295312))) (node (node (lf 11745239183) (lf 56630151012359) (lf 9298240007367613317292) (lf 11677769774)) (node (lf 14698111123) (lf 6510206993) (lf 3178789) (lf 15369683030)) (node (lf 58827831861259) (lf 119311441666201) (lf 3211625) (lf 58827831861259)) (node (lf 12282388647) (lf 15101296856) (lf 13825671246) (lf 12282388647))) (node (node (lf 3422773267) (lf 14564270279) (lf 1666395090623021106) (lf 15436529766)) (node (lf 1261710) (lf 102158438002440724053245970) (lf 3391803) (lf 126458870415456)) (node (lf 12685025453) (lf 121510733373595) (lf 3539315) (lf 12685025453)) (node (lf 102816283967642) (lf 2007269) (lf 13087506460) (lf 102816283967642)))) (node (node (node (lf 2617434119) (lf 4094042145) (lf 59930565173323) (lf 1597603)) (node (lf 10268893331) (lf 1053962173263995074) (lf 860249) (lf 14362894422)) (node (lf 1482921) (lf 16443449557) (lf 3342667) (lf 138554169589866)) (node (lf 7583703087) (lf 123709890978005) (lf 3441023) (lf 7583703087))) (node (node (lf 5033287691) (lf 1679561) (lf 110016382146554406048989228) (lf 16241279011)) (node (lf 118757524684936) (lf 12322848423038629232654) (lf 3187075) (lf 119860592590926)) (node (lf 8486285992611741450374) (lf 14430134423) (lf 3318163) (lf 8486285992611741450374)) (node (lf 1378164161560985618) (lf 9298167940976408625308) (lf 126453501706256) (lf 1378164161560985618))) (node (node (lf 13892706439) (lf 127007486189767) (lf 7584161841) (lf 131953073193006)) (node (lf 1286173) (lf 7584096329) (lf 3309861) (lf 133055269191766)) (node (lf 1053944578930204834) (lf 1008925627905638552) (lf 3457387) (lf 1053944578930204834)) (node (lf 33539064487979) (lf 63229100089443) (lf 1245285) (lf 33539064487979))) (node (node (lf 10403094675) (lf 14564270217) (lf 7852679253) (lf 16912924796)) (node (lf 53328528777233) (lf 120410819158163) (lf 3350935) (lf 138553498501216)) (node (lf 26941189349415) (lf 120960977617050) (lf 3375481) (lf 26941189349415)) (node (lf 8389107771) (lf 1612345848116068390) (lf 123155772080156) (lf 8389107771)))) (node (node (node (lf 13355786375) (lf 614467) (lf 1630361895557480490) (lf 14362632278)) (node (lf 14429659287) (lf 7315497035) (lf 68726792364093) (lf 15033983072)) (node (lf 1876149) (lf 1761367) (lf 3162451) (lf 1876149)) (node (lf 7583703057) (lf 139103053766869) (lf 10201726992) (lf 7583703057))) (node (node (lf 1171471) (lf 1876173) (lf 132507057873101) (lf 12215238702)) (node (lf 50031738724379) (lf 13893157006) (lf 3482023) (lf 126457662455886)) (node (lf 15637815465) (lf 6510288983) (lf 3514795) (lf 15637815465)) (node (lf 133603213598867) (lf 6376087639) (lf 138548129792016) (lf 133603213598867))) (node (node (lf 79724123619464) (lf 118211393151111) (lf 16175169712) (lf 1491011)) (node (lf 85837127663781805736280076) (lf 1728595) (lf 3359023) (lf 15369715802)) (node (lf 3020251149) (lf 1794139) (lf 3285391) (lf 3020251149)) (node (lf 1414163272303001626) (lf 8929278099347788546210) (lf 16107372656) (lf 1414163272303001626))) (node (node (lf 14161207443) (lf 58829979639883) (lf 139104664330421) (lf 119859250413626)) (node (lf 319523) (lf 8929206034056162730178) (lf 3522881) (lf 15705350250)) (node (lf 1360112928808026126) (lf 53332555817045) (lf 3187075) (lf 1360112928808026126)) (node (lf 8389107757) (lf 128108608413863) (lf 128653330300956) (lf 8389107757))))) (node (node (node (node (lf 1335431) (lf 139100906021021) (lf 7047274569) (lf 11678277678)) (node (lf 86321931657363) (lf 120410416455883) (lf 1990839) (lf 128655343566906)) (node (lf 1400995) (lf 6241820755) (lf 3260741) (lf 16913309820)) (node (lf 96768768688294) (lf 68725987057749) (lf 3441021) (lf 96768768688294))) (node (node (lf 7305658333200028598407) (lf 1728707) (lf 1941613) (lf 1335397)) (node (lf 118209782145171) (lf 14832738507) (lf 139104597410012) (lf 15705071722)) (node (lf 1324114368157466630) (lf 12617996333166656897046) (lf 3424599) (lf 1324114368157466630)) (node (lf 132503030849681) (lf 139103322218701) (lf 102264245534736) (lf 132503030849681))) (node (node (lf 9731956871) (lf 56630687899719) (lf 139104396091565) (lf 117659421818926)) (node (lf 120407060603027) (lf 7583948873) (lf 3162391) (lf 119861129461846)) (node (lf 32438747488267) (lf 119311441764505) (lf 3424615) (lf 32438747488267)) (node (lf 16443154611) (lf 6510321697) (lf 1491096) (lf 16443154611))) (node (node (lf 1812127763) (lf 5973286983) (lf 1666395641519816786) (lf 15033876576)) (node (lf 10335993998) (lf 63227757748243) (lf 3309875) (lf 138553095848026)) (node (lf 11879686315) (lf 12765570287955625000986) (lf 3391859) (lf 11879686315)) (node (lf 103366643826842) (lf 1876195) (lf 95667980976156) (lf 103366643826842)))) (node (node (node (lf 106663500726406) (lf 1135011022027194524) (lf 132506789159081) (lf 12483584058)) (node (lf 954862087519248530) (lf 8634058124478226456770) (lf 133056343752886) (lf 13825065027)) (node (lf 1417379) (lf 14832804051) (lf 3211591) (lf 138553901154406)) (node (lf 1450033) (lf 68725987057693) (lf 3359103) (lf 1450033))) (node (node (lf 110511187435657) (lf 1646787) (lf 68726792478765) (lf 15704809578)) (node (lf 119307280507017) (lf 14832738445) (lf 1139544861982818492) (lf 16241942642)) (node (lf 127005875364007) (lf 119311441649815) (lf 3391835) (lf 127005875364007)) (node (lf 1466419) (lf 139103053652125) (lf 119856431841296) (lf 1466419))) (node (node (lf 13892722831) (lf 56630687883271) (lf 1974385) (lf 15369355310)) (node (lf 14698373275) (lf 7583948817) (lf 3195173) (lf 126458199326806)) (node (lf 129205167055019) (lf 123709622493337) (lf 3309929) (lf 129205167055019)) (node (lf 12282388631) (lf 1843420) (lf 14362542166) (lf 12282388631))) (node (node (lf 5570256915) (lf 15638012103) (lf 16443662515) (lf 15704965226)) (node (lf 1228942) (lf 102158438020455122562727954) (lf 3506491) (lf 128657893703776)) (node (lf 15906250925) (lf 120410684874907) (lf 3309941) (lf 15906250925)) (node (lf 1548349) (lf 1892455) (lf 113260167282716) (lf 1548349)))) (node (node (node (lf 4764917767) (lf 175925887369248) (lf 1630362445917470794) (lf 13825064995)) (node (lf 100615582834835) (lf 1679437) (lf 206715971502168) (lf 14630469699)) (node (lf 1876137) (lf 16443482325) (lf 3457359) (lf 133057014022256)) (node (lf 62125695688721) (lf 123709890977997) (lf 3473791) (lf 62125695688721))) (node (node (lf 2885902347) (lf 1745097) (lf 110016824868412175078228012) (lf 16241680498)) (node (lf 1269787) (lf 13893189830) (lf 3326211) (lf 123159127523406)) (node (lf 8486322021408760414342) (lf 14430036119) (lf 3375457) (lf 8486322021408760414342)) (node (lf 102816619602099) (lf 6510338139) (lf 128652524994576) (lf 102816619602099))) (node (node (lf 113811198697607) (lf 113812943986823) (lf 1657386792527921200) (lf 133052584837166)) (node (lf 33537319477275) (lf 6510157841) (lf 3326245) (lf 138552827412566)) (node (lf 1053944579064422562) (lf 977398781112287384) (lf 3244397) (lf 1053944579064422562)) (node (lf 33539064487963) (lf 106993846205060452603936802) (lf 1876120) (lf 33539064487963))) (node (node (lf 12013707411) (lf 1663051) (lf 8389566549) (lf 13087752250)) (node (lf 6509830173) (lf 133605361377491) (lf 3375425) (lf 15435874405)) (node (lf 1360113478899417126) (lf 120960977551514) (lf 3408249) (lf 1360113478899417126)) (node (lf 68723570860077) (lf 1612345298024710182) (lf 10469810204) (lf 68723570860077)))) (node (node (node (lf 10134610055) (lf 680003) (lf 129758144512202) (lf 14630469667)) (node (lf 100615582834823) (lf 761933) (lf 1711436585663037532) (lf 1597541)) (node (lf 1026919682631073954) (lf 52232775721043) (lf 3277139) (lf 1026919682631073954)) (node (lf 97318524526737) (lf 139103053766861) (lf 85771570872336) (lf 97318524526737))) (node (node (lf 43433863553039) (lf 1876181) (lf 132507057873069) (lf 102266258800686)) (node (lf 50031738707987) (lf 113813011087502) (lf 3514795) (lf 128656685744206)) (node (lf 1044931881915957384) (lf 5973401673) (lf 3309923) (lf 1044931881915957384)) (node (lf 8929043885775664726162) (lf 6376087631) (lf 10470227996) (lf 8929043885775664726162))) (node (node (lf 792713258540826760) (lf 127007486173319) (lf 16175136944) (lf 1597622)) (node (lf 86322065875085) (lf 63227757764691) (lf 3408175) (lf 126458467762266)) (node (lf 7315234859) (lf 52233044189267) (lf 3375473) (lf 7315234859)) (node (lf 1414163272302936090) (lf 827491) (lf 16241590386) (lf 1414163272302936090))) (node (node (lf 12013756563) (lf 50033081278475) (lf 1135041812513980596) (lf 123157785346106)) (node (lf 352291) (lf 8929188018558074372242) (lf 3547567) (lf 16107044965)) (node (lf 97318524510375) (lf 53332555817037) (lf 3219847) (lf 97318524510375)) (node (lf 8389107741) (lf 15503777959) (lf 131951865233436) (lf 8389107741))))) (node (node (node (node (lf 1597575) (lf 139100905971869) (lf 13282160193960349040712) (lf 1490979)) (node (lf 99516071190675) (lf 129206509478091) (lf 1892567) (lf 131953878499386)) (node (lf 1466531) (lf 5973385237) (lf 3293509) (lf 128658296356966)) (node (lf 96768768688270) (lf 53332555767837) (lf 3473789) (lf 96768768688270))) (node (node (lf 84122371432583) (lf 1859779) (lf 68727060930667) (lf 15435874339)) (node (lf 12282159239) (lf 15906480331) (lf 139104597409980) (lf 16107044931)) (node (lf 100617059377319) (lf 12617996333166656798742) (lf 3490135) (lf 100617059377319)) (node (lf 132503030833297) (lf 123709890863261) (lf 13087408144) (lf 132503030833297))) (node (node (lf 96216999387271) (lf 56630687948871) (lf 8855504637150434525356) (lf 119858445107246)) (node (lf 120409073885339) (lf 5302198289) (lf 3490077) (lf 123159664394326)) (node (lf 58827831894059) (lf 123709622509769) (lf 3457383) (lf 58827831894059)) (node (lf 16443220149) (lf 6510288929) (lf 12483493946) (lf 16443220149))) (node (node (lf 3422740499) (lf 729161) (lf 1666395641519816754) (lf 1491045)) (node (lf 10335993998) (lf 63228026183699) (lf 3326259) (lf 15033213024)) (node (lf 12684992683) (lf 12765570287955624935450) (lf 3424627) (lf 12684992683)) (node (lf 103366643761306) (lf 1908965) (lf 12215091228) (lf 103366643761306)))) (node (node (node (lf 1105927) (lf 499761) (lf 1049465172316979368) (lf 1597475)) (node (lf 1237015) (lf 981897982156300482) (lf 7852597337) (lf 13826023502)) (node (lf 1482915) (lf 16443416787) (lf 3342663) (lf 131957099724906)) (node (lf 3288719405) (lf 68725718491165) (lf 3383707) (lf 3288719405))) (node (node (lf 900812294115631238) (lf 1679555) (lf 68727060930637) (lf 16107044899)) (node (lf 84122707067016) (lf 1695823) (lf 3129438) (lf 16913031292)) (node (lf 127005338427527) (lf 14430134471) (lf 3490139) (lf 127005338427527)) (node (lf 63225878437907) (lf 8265136760400524181660) (lf 123154966773776) (lf 63225878437907))) (node (node (lf 113811198713999) (lf 98531217785703672605851654) (lf 7584194665) (lf 126455514972206)) (node (lf 120409073868947) (lf 7584096333) (lf 3227941) (lf 128657222615126)) (node (lf 837765199746654370) (lf 123709622395033) (lf 3359083) (lf 837765199746654370)) (node (lf 100617260679318) (lf 1843416) (lf 14630977626) (lf 100617260679318))) (node (node (lf 5570453523) (lf 13490512009) (lf 2007157) (lf 16107618416)) (node (lf 10335993998) (lf 120410953392339) (lf 3522875) (lf 131956428636256)) (node (lf 15906349229) (lf 120960977617098) (lf 3342709) (lf 15906349229)) (node (lf 4094124077) (lf 1612345848116297798) (lf 117658213859356) (lf 4094124077)))) (node (node (node (lf 4765048839) (lf 1597507) (lf 1630362445917470762) (lf 13825761358)) (node (lf 10268893319) (lf 630859) (lf 2072701) (lf 14631329882)) (node (lf 1482925) (lf 16443416725) (lf 3490127) (lf 138554572243056)) (node (lf 3288702993) (lf 139103322218715) (lf 3506559) (lf 3288702993))) (node (node (lf 5033385995) (lf 1876169) (lf 110016824881924623227781164) (lf 16912449571)) (node (lf 50029725442067) (lf 113813011087502) (lf 3350935) (lf 13825253454)) (node (lf 11879653543) (lf 1777753) (lf 3408225) (lf 11879653543)) (node (lf 100617462112403) (lf 6510338135) (lf 131951059927056) (lf 100617462112403))) (node (node (lf 13892968591) (lf 118210990497927) (lf 16175169768) (lf 138550143057966)) (node (lf 51129505521691) (lf 7584096273) (lf 3162407) (lf 123159932829786)) (node (lf 3288703019) (lf 1008925627905540248) (lf 3309933) (lf 3288703019)) (node (lf 32439015923739) (lf 133606435250403) (lf 15436284006) (lf 32439015923739))) (node (node (lf 10403111059) (lf 50033081294923) (lf 13724936101522781798484) (lf 113262180548666)) (node (lf 6509830161) (lf 120410953375891) (lf 3408193) (lf 15436914790)) (node (lf 1360113478899417102) (lf 120410617757850) (lf 3424633) (lf 1360113478899417102)) (node (lf 68723570860061) (lf 15638257891) (lf 15369207836) (lf 68723570860061)))) (node (node (node (lf 11208351879) (lf 811075) (lf 129758144512170) (lf 14631067738)) (node (lf 118209782161559) (lf 893005) (lf 1711436585663037500) (lf 1876163)) (node (lf 1368103) (lf 52232775721031) (lf 3293523) (lf 1368103)) (node (lf 132503030849709) (lf 139103053766813) (lf 10939924496) (lf 132503030849709))) (node (node (lf 43433863536651) (lf 1026937276964864194) (lf 139104127639757) (lf 11677491246)) (node (lf 10537361555) (lf 6510207053) (lf 3547567) (lf 131955220676686)) (node (lf 1400875) (lf 6510288981) (lf 3342691) (lf 1400875)) (node (lf 8929061900174174208146) (lf 6376054863) (lf 1245219) (lf 8929061900174174208146))) (node (node (lf 96766755192968) (lf 8486466154191170060422) (lf 132506990739632) (lf 13825917006)) (node (lf 121506572230797) (lf 63228026200147) (lf 3457327) (lf 128657491050586)) (node (lf 3288702989) (lf 51133398278219) (lf 3457393) (lf 3288702989)) (node (lf 1414162721943142426) (lf 860261) (lf 16912679036) (lf 1414162721943142426))) (node (node (lf 14161240211) (lf 58829979607051) (lf 1103514964915290292) (lf 12483076154)) (node (lf 417827) (lf 8929206032956583854226) (lf 3178821) (lf 16108003440)) (node (lf 97318524510351) (lf 68725987057755) (lf 3375485) (lf 97318524510351)) (node (lf 11658900734477227884572) (lf 1044962122311188646) (lf 133051376877596) (lf 11658900734477227884572))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168238dc3e10869 0xfba38ec19b0326 0xfc238fc219043e 0x1502390c0fb0202) (w 0x163c27a45418b1e 0x13ee25f84fa8e47 0x15da392c0b503c9 0x1c9e27c85778af2)) (q (w 0x136a1a5c34b047d 0x100c24a44db8b1e 0x13042c684ae8e53 0x1cae2c7858c8983) (w 0x13a2396c4af0a6a 0xb5c2d944e98b1e 0x14cc269472f8e12 0x1cc6115810b0a0e))) (q (q (w 0xfd42a3c4bb0a8d 0x12bc39585728e67 0xa2c1b7472b8e52 0x88c113841c8e6b) (w 0x1ce612c82b48e6f 0x155239dc0490575 0x10d621a84cf0ae2 0x1cf637083810bf9)) (q (w 0x17f239fc597095d 0x90415d474183e2 0x3b403b80ea8e87 0x1d1e04b80ec8e8b) (w 0x1d261da83b70d89 0x1d2436383bb0dad 0x1d2e0a381768e93 0x6ee08381bb0019)))) (q (q (q (w 0x6cc265857b09c5 0xfec20741b38216 0x7b439243fb84da 0x1c9627484f489c7) (w 0xf323a6c43908ad 0x10e420e474f872e 0x1d4e1a783ce8ea3 0x14de2c085830a6d)) (q (w 0x3a23aac09b01d9 0x19823abc6450136 0x3a404c87598136 0x1d7602b80ea8eb7) (w 0x1d7e349861b0019 0x19743b0c6090019 0x18e4357800c8ec7 0x14e629d85388ecb))) (q (q (w 0x145a28ac5610a29 0x163c29545178a76 0x13b23b3c5350a57 0x160c27544bd897a) (w 0x12f625e852e89db 0x187e34b861f0019 0x323b4c52b0afd 0x323b5c6230d36)) (q (w 0x2fc306c6750c1a 0x1dbe17b800c8edb 0xf322c9c593095d 0xd3411f8771874a) (w 0x8fa3b9c3cf069e 0xd2a3bac3a50742 0x15c3594345868a 0xefc362434b8c8e))))) (q (q (q (q (w 0x1a4c3b94777877a 0x137a3bcc3bb0d96 0xedc3af44df8976 0xefc363477b8ed6) (w 0x136c2bf477d8772 0x1ad402b86488eff 0x1dbe3b783768f03 0xedc35880570c89)) (q (w 0xeec33147818f02 0xeec36d47838cc2 0x32c00647858d96 0x1a4c30d86c50f0f) (w 0xdba3c4c3bd077e 0x1b6a3c5c223044a 0x12923c6c6e9076a 0x14923c7c3e907d6))) (q (q (w 0x163c29045258af2 0x138625f84e08a43 0x19823c8c39d047d 0x16023c9c6650676) (w 0x15c07747958b06 0x1b2c30d811c8f2f 0x1e6e27f822a8f33 0x1e761f483eb094d)) (q (w 0x18e638286390239 0x12de08584b709a9 0x3a226ac07b06e5 0x1e86064879f8126) (w 0x1e8e33e83b70cf1 0x1e9606680c90c3d 0x42a3d3c0c90019 0xf5c20f4435886a)))) (q (q (q (w 0x1eae06580e88f53 0x148c296c5830a59 0x1eb612882ba8a47 0x97a3d7c7750799) (w 0xa9411f47b18442 0x1ece1e682b50446 0x1ed638582e10db9 0x1ede0f981f10c01)) (q (w 0x12bc10a87230b19 0x17e2391c1fd0b1b 0x1a223dcc68303e2 0x195a3ddc5ff03e2) (w 0xfca3dec5e503fa 0x190400647bf8806 0x185c00647c18c0a 0xf4c37647c38d1e))) (q (q (w 0x2360e1808c8f8b 0x165a099c1030265 0x9c422e41c38a76 0x12ee25d855e8b2f) (w 0x1b5a2afc33b0c89 0x1f1e2f986f30706 0x15cc2a7c58f0a9d 0x1f2e12e82ba8f93)) (q (w 0x7723e6c40108b9 0x1f460fb87cf828e 0x158a2b3c5790acd 0x163e27a85638b1e) (w 0x11623e9c42508b5 0x96c15d47d5884a 0x88411182b48faf 0x1f6e029800c8fb3)))))) (q (q (q (q (q (w 0x15fa3eec0a301d1 0xeca3efc4150a9e 0x8c43c583770186 0xece1118225045e) (w 0x1f8605480a30019 0x116c36847e381de 0x11223f2c425084e 0x8c15d47e787d2)) (q (w 0x1dc054800c8fd3 0x15d23f5c0ed01d6 0x28c3d547ed8f2a 0x3b23d5c053001a) (w 0x1c940ed47ef811e 0x7ac0b381508fe3 0x14c3d387f383ca 0x1ad41de86d68feb))) (q (q (w 0x1fe62bd84b08fef 0x1fee08580010996 0x1ff633b804d0b49 0x3343d280450b59) (w 0x20062c185648fff 0x1b52401c18d08b5 0x1eac32f480588e2 0x122c32e86090cc6)) (q (w 0x201e05080e88f57 0x14c3af88098196 0x202e3a486b10cc2 0x115a3fac1b90fe9) (w 0x201c246480d884a 0x14c3b580cb08c2 0xfb43a4877d0d6a 0x1bc42428664901f)))) (q (q (q (w 0x150a407c80f1023 0x1992409c5650b06 0x203c40ac6eb0912 0x205e2458664901f) (w 0x9cc017480f901e 0x206600e80e8805f 0x198440dc4850da5 0x122c2418670903b)) (q (w 0x73a40ec81d103f 0x202a410c11f035a 0xed41dc83b70f56 0x12c400047ab901e) (w 0x28400644b18966 0x30c07544b3814e 0x32c26a80ee9017 0x203e238846889ab))) (q (q (w 0x1372411c0cb0ed5 0x209e27588258b06 0x1994259c4b301d9 0x1d241d987ab0c46) (w 0xedc30d84b29053 0x1eac41483b70cc2 0x772259c7490766 0x1f5c3b047258e4a)) (q (w 0x12cc24587ab0196 0x18243f148298766 0x12cc24587ab1052 0xee432f43b38766) (w 0x188c3f547ab8cca 0xecc24587aa9053 0xee435943b38966 0x198a3fbc7f7076a))))) (q (q (q (q (w 0x20b61da882b8916 0x28e05480a30ed5 0x122c1d9882d0cc9 0x12fc27743b38966) (w 0x12fe23884a08967 0x13be14580530edd 0x3a23b7c08f01d1 0x14c3eb482d80f6)) (q (w 0x20c604780ee905f 0xae2415c82b0e91 0x14c15c483380ae 0x20de2448660906b) (w 0x20e608483e507b1 0x20d241dc05301d9 0xa2c15e483d8516 0x210614582b8907f))) (q (q (w 0xdda421c7e101d1 0xedc358482d905a 0x1d2414588458d6a 0xb5c35f48478efa) (w 0x212e21c841e9093 0x211a426c46f0949 0xa2c4154817902e 0x122c3d58817076a)) (q (w 0x10e42524817908e 0x13be27787e2908f 0x32c0a780510019 0x1fac3f080e9019a) (w 0x108c20e81050882 0x1f8e24184871072 0x213e242848907b1 0x2146084822707b1)))) (q (q (q (w 0x14c02b87a5029d 0x210c08287e101da 0x1fdc1da8697020a 0x214420e84410846) (w 0x1e343a484870906 0x53a421c3b3102e 0x3b402980570f4e 0x210c34d80a301d2)) (q (w 0x110421181050fee 0x121c2418851083a 0xecc40b878d0e92 0x20e408284228147) (w 0x894243848309de 0xe6c3c844ef86ee 0xdda3d3c36f0f23 0x210e19782570f0e))) (q (q (w 0x214634d83b90d1d 0x1dea3bec77d1089 0x1df2011c3350046 0xaf4422c8510fc6) (w 0x3ac07680cb0046 0x214e05188170766 0x28c40b88450765 0x1074220814e908b)) (q (w 0x184c11380cd0846 0x20b2277c7e309de 0x15c277877b0196 0x205c1d9884500a6) (w 0x11fa051c8530146 0x109442644ef8626 0x15842a9477b88ca 0x12ac0e384a48aa7))))))) (q (q (q (q (q (q (w 0x1f8e421823e8ac3 0x205e11086230dd2 0xee430b86b90fc5 0xdbc1cd839d102e) (w 0x8841d982b90fee 0x71c23f432f865e 0x185e15384ab094a 0xa4435c836b0472)) (q (w 0x120c05183b30fee 0x8e415286168fc7 0x28c1d9878d0526 0x96c3b046178906) (w 0x32c24583b90fc6 0x3bc110832f0c2e 0xcbe2458665066a 0x20a41dc82bb0fc5))) (q (q (w 0xed44154335865e 0xcd619a80ea8c2f 0xdda3b0c5830aa1 0x1f0a199c0ef0666) (w 0x1faa1dcc76b0772 0xccc06583b9000a 0xcbc19a82bd0fee 0x88c15e88508667)) (q (w 0x1df2197c32f0666 0x3b2199c32f0572 0xcbc3a484d50046 0xcd618782fc8047) (w 0xcbc3be80230575 0x8c1b580ea8047 0x8e19787490666 0x1542197c40908ad)))) (q (q (q (w 0xcce20d8177104a 0x341dcc0cb0f3d 0x8c3be861b00a6 0x13562e687490d26) (w 0x1f6c3d5461b8fba 0x1c52304c65d0c12 0x63422e478d85ae 0x32c30b86648f57)) (q (w 0x185e26a848b0c36 0xdda30dc3150955 0x18223edc223044a 0x135424580230c2e) (w 0x146e2bd851a89ab 0x8ac174860989fe 0x150c20083ee8c2f 0x154437784b908ba))) (q (q (w 0xccc20d818d032a 0xb6c190837704ea 0x32c02685af0076 0x121437883d30e92) (w 0x19943fa87a3028e 0x1df4029800d02e2 0xedc376869b0c46 0x8c18d87810146)) (q (w 0x5da190c4d5077e 0x1342d7803b0322 0x19943fa87a3028e 0x1df4029800d02e2) (w 0xedc376869b0c46 0x8c18d87810146 0x1442199c4d5077e 0x8ac14084ff0af6))))) (q (q (q (q (w 0x17cc13081dd0172 0x129c1cf879103da 0xa6c237847306ea 0x105c2328275084a) (w 0x13ac2a885650836 0xc8419984dd0972 0x1bc43d183d3028e 0xecc33284850fea)) (q (w 0x1ba437386990776 0x1e040b880a30dda 0x188c00680cb077e 0x1df41db869b00a6) (w 0x135418d87490046 0x8e26a83b7102a 0xf2a051c4710d85 0x15c3e040b9872e))) (q (q (w 0xa2c1bb428180a6 0xcce02987468643 0xece0f581050fe5 0x4f6137826d0279) (w 0x9be32981910b6d 0x9ba25cc1710326 0x109c251426f8e3a 0x8fc13583ce89ab)) (q (w 0x13ae2bc854489bb 0x8fa288c395047d 0x4ec20745438622 0x8fa2a2c45708b6) (w 0x8fa1a1c343068e 0xe4c288455184d6 0x15e63bd84148acb 0xf32311c3cf0045)))) (q (q (q (w 0x1f7c251471d86d6 0x1d262a984188e8f 0x109c0bb877f0945 0x15c15e477b828e) (w 0x187c1dd875e857b 0x17242e0800c8efb 0x43fc84fe8b83 0xef42e744ff8456)) (q (w 0xd541e7477f8b96 0x1ac23c0c2330472 0x1e8e3bb86b30776 0x1f7e36583bf0d71) (w 0x1f8e3e183bf0ebd 0x1a3a3f5c3130949 0x16a23f9c693077e 0x19123fac5ab077e))) (q (q (w 0x19ea3fbc643077e 0x17ba3fcc6790776 0x173a40ac6c50176 0x97a40bc5cd0776) (w 0x1fc410a413d827a 0x209614582b48fe3 0xdca414c3970951 0xf22415c377054a)) (q (w 0x14b42c8482d8e5a 0x211625783631087 0xf62426c3b506fe 0x13fa1ecc483090e) (w 0x129213bc27704fa 0xa441b7427d82de 0x1126155844890a3 0x75e20d81d708d5)))))) (q (q (q (q (q (w 0xcb6198832d0631 0xcc6200846f0929 0x8fa429c4270829 0x1f3242ac34f069a) (w 0x5b422447cd831a 0xf22224c45d08ae 0xcec23884a10422 0xd943b383c890af)) (q (w 0x12d427985128ecf 0x1682141c0010506 0xb24324451385ae 0x216e164865290b3) (w 0x4ca42ec3791059 0x70c293485f826e 0x164425741c3895e 0x21861c6882c8b23))) (q (q (w 0xe0432b82050bc9 0x23c058486386fe 0x160c2c848658b86 0x160e24e85818b02) (w 0x8aa433c37f1059 0x2c42e145098a12 0x21ae04f85c290d3 0x18ea293c53b0a4d)) (q (w 0x12cc2cc486d890a 0x21c60fb85e490df 0x1e1e32086050f0d 0x1682439c3370795) (w 0x20d412f4875809a 0xf34324425f856a 0x21e620183ee90ef 0xae2281c5030455)))) (q (q (q (w 0x9d4210487b809a 0xa1c12f487d827e 0xa241ca836e90ff 0x190c42c86529103) (w 0x141e283822a90b3 0x21d22cac595095d 0x114006487581ee 0x16843f080ed017e)) (q (w 0x3d407b87570bca 0x181618d86410c0a 0x115a304c6090455 0x14ec29747578802) (w 0x1f8643784ae8a5f 0x21be327872b0ca5 0x18ea3f0c7e103b5 0x129432b486b90d6))) (q (q (w 0xd92441c37906fe 0x210c1b24885816a 0xc441e74843895e 0x70c1914887879a) (w 0x20e611388389113 0x6fa03ac0750119 0x40c098408d820e 0x6fe1f5847e8263)) (q (w 0x6f21edc10907b5 0x89417f41bd820e 0x53e082814e85ff 0x5420a9c10502a5) (w 0x88c1474151820a 0xbee11282fa851f 0x4d217ec22505f9 0xf9c1fd41358206))))) (q (q (q (q (w 0x11f61f5847c87f7 0xa4a0aac10502a9 0xfa422342938446 0xa461118290888f) (w 0x112a146c2230519 0xf9c207444b87d2 0xcd61128334881f 0x213a23fc3eb09dd)) (q (w 0x4241ec44ef8212 0x101e1ef840687b3 0x6c223bc3e308ed 0x3ec09141b181fe) (w 0x10de1f084368247 0xbb2219c3e10865 0x87417442ed843a 0xbae10e82ea85d3))) (q (q (w 0x93a092c0fb0249 0x4041ea424f8432 0x6ce07f81b287ab 0xa0a09ec2210279) (w 0x86c13b42838436 0x9de1da88668437 0x1eca3b3c3b50ecd 0x12d4000484f8466)) (q (w 0x12d6265810a8003 0x42a265c4cd0215 0x134408544cd899e 0x42e269810a899f) (w 0x8aa268c5010455 0x1664257422b8a0a 0x131e29d84c6895f 0x142a264c4fd0991)))) (q (q (q (w 0x15ec26244d38af6 0x135e2bd84d6898b 0x1342265c57d0995 0x15c426644d18afa) (w 0x13f62b88502899b 0x8aa267c55b099d 0x14cc261422b8ab6 0x1406299851e8987)) (q (w 0x139a281c5330a0d 0x13cc00044e789e6 0x40e081800c8003 0x32087c10f0019) (w 0x3e400641098212 0x416082800c81f3 0x32083c1070019 0x1844006410d821a))) (q (q (w 0x1416312800c89e7 0x32283c6290019 0x18c4006450b8c6a 0x14ce2f1800c8a3f) (w 0x3229dc62d0019 0x1408e400d8b3e 0x26004811c800b 0xf5208ec6130239)) (q (w 0xf6a1eac3dd043e 0x4e41fd43db87ca 0x13be11384ee87f7 0x4221ecc22707b1) (w 0x183c07c4109844e 0x85e10b84f281f3 0x472279c69d0a09 0x1a8c283411d8d3e)))))))) (q (q (q (q (q (q (q (w 0x141e356850a8a0b 0x14ca285c6a90a3d 0x1a9429d451f8bd6 0x362d3800c8a67) (w 0x140a29dc23b109d 0x11722adc33d0672 0x1f9c0b68111081e 0x1154107849e8ae3)) (q (w 0x16542c884bb0f2a 0x15f600281068af7 0xf322ccc3a70799 0x1dc432b459f86f2) (w 0x184629685908bc7 0x1ca2309c27b1089 0x101439846258fda 0x18b643884a08c53))) (q (q (w 0xd92318c4c109e9 0x15fc29684a109c6 0xaea271c4c10b22 0xa1412f46358502) (w 0x1934443823e8ee3 0x110c2a247ed8c82 0x219e14982b4909f 0x115c22e816d0fcd)) (q (w 0x21c606081e48fcf 0x1f02445c1fb096d 0x342446c009000a 0xcc422b488f8006) (w 0x224e21386529123 0x86a44ac0c30bc9 0x1da41b2489785ce 0x1da60fb80bb0942)))) (q (q (q (w 0xd8c23284130939 0x14ac2b184138f2a 0x15d623885730aea 0x11a221ec43d08b5) (w 0x16442718801035a 0xc3e18784a889c7 0x108c44cc1690895 0x21ac434489b883a)) (q (w 0x132c2a5840690d3 0x227602280ec90d7 0xf4c39487c910a5 0x20d43e047c988e2) (w 0x122431d436d86da 0x228605380ec913f 0x1cc23b4c3830ed1 0x226a451c431085e))) (q (q (w 0x71c255489b8516 0x71e0e381be914b 0x229e05a81ad03c9 0x15a4074852f1109) (w 0xf440828465012e 0x15a6320841d0842 0x162422488930939 0xd8c24a852f0802)) (q (w 0x15a4328827b0aea 0xb843b4863d0f42 0x125c32686450f02 0xde4436865508e2) (w 0xe9c2f282a50556 0x9ec3e445698fda 0x151420e86530ca2 0x15a424383d90c9e))))) (q (q (q (q (w 0x195432682ab054a 0xcdc1e687ed10da 0x191c32187ed0bc6 0x71c25543d9879e) (w 0xa9420e41c7894a 0x10540ae84368ad3 0x193444645758836 0xbae30482ea8b13)) (q (w 0x178e1bc88630955 0x2431c86d0ca9 0x10641b4803500ca 0xdf4284888584f6) (w 0xc941b182430492 0x149429687610646 0xc0413d85930b22 0x110c21c823f0ca2))) (q (q (w 0x192c3268641084a 0xc92446c6030c7e 0xc5c2c9852510ca 0x11841bc8883038e) (w 0x192432182e1111a 0x71c18b886890cb 0xc5e1bc84611106 0x118c203c4070929)) (q (w 0x15d42c9857707a6 0x134427e854b0aaa 0x1d8413d861305be 0x1d5c24a45758b22) (w 0x9ec1e984148eaf 0x220e21284390ca2 0x191424383170c9e 0x1d84164865310ca)))) (q (q (q (w 0xc5e32186490b22 0x194421c889f0a89 0x193416182bf0aea 0x194c32b863f0c96) (w 0x218c18b88658592 0x195c32386430c92 0xeac1d6823e862f 0x39a449c4ab0757)) (q (w 0x72425348a98076 0x162410a81ed10d2 0x16840c681a9034e 0x220c1e382cb08b6) (w 0x121c32782c90ca6 0x12bc2c884fb0ec2 0x7262af86470c86 0x72432a84830abd))) (q (q (w 0x5ac25541c98cae 0xc5a241c45b078f 0x15620e4c6490392 0xcdc4324317896e) (w 0x179410384a690cb 0x162424a80f508de 0x115c0d481a70802 0x15dc16585a108b6)) (q (w 0x69e32b8593105a 0x19223f5c3110fd5 0x724321886310ca 0x121c32748658c8e) (w 0xb8444648699106 0x16443b088690c8a 0x22363f581c69107 0x218c19b84611106)))))) (q (q (q (q (q (w 0x72442c886506f2 0x195c32386430c92 0x75e0eb83688393 0x15d616182bf0ae9) (w 0x170a42cc4270939 0x58c21946058c0a 0x10ca432c49d0942 0x122c31d44338aaa)) (q (w 0x69a441c55f0aab 0x20320d3c6570872 0x11c424a849d0802 0x1e542c98577034e) (w 0x10b408541a78b22 0xb7c2388503093a 0x69c32886130aea 0x1e5444182c3057e))) (q (q (w 0x180c31f864b0b22 0xf0c0d3c2c90ca6 0x203643486568aeb 0x7260e48235038d) (w 0x203432b83c1055e 0x1942406c46106b6 0x18fc2128439110a 0x90c28481c90c06)) (q (w 0xb8419283230492 0x14bc3b0880d0c8a 0x192c39f85910a4e 0xd6c1e082af0c7e) (w 0xdec1be837908c2 0x194c0d3837f0cae 0x115a0d3c5750592 0x69c43141c984da)))) (q (q (q (w 0x90e23b8494834f 0x11de32784810ca9 0x190421c844310a1 0xb0c1154575855e) (w 0x42a406c63f0c96 0x127c202850303f6 0x14741768471092a 0x15d432b8389101a)) (q (w 0x180c31f864b084a 0x1e542bb83790c8e 0x1a418282db0b22 0x164c2928323064e) (w 0x22442524575848e 0x195c238875690d3 0x203428e82ed10d2 0xc140348575053a))) (q (q (w 0x14942bb8323064e 0xde40d382470b26 0x42a2bac55f0c8a 0x192c0c6821503f2) (w 0x227c32747578c06 0xc9c03482ec901b 0x15d440640698646 0x15d606180e685db)) (q (w 0x22162c98577080d 0x15d6047803b0ae9 0x2216268854b1109 0xdca304c60900d1) (w 0x152c20348918186 0x14c41c8489f89a2 0xbb442d439189fa 0x119403782e885db))))) (q (q (q (q (w 0xa2420e42e988ce 0x58410a44fd8876 0xf1408581fb093e 0x101428186030c96) (w 0x18fc3258471092a 0x164c2bb84af09f6 0xe141c485910f2a 0xde417a889083f7)) (q (w 0x2212298c38d0bca 0x192c16182c903f6 0x11c41c283890c7e 0x69c32385310caa) (w 0xac01241fb85da 0x1e1c054804504ae 0xac42d083f5023e 0x105413a83750596))) (q (q (w 0x8fc243864f07a6 0x110c328885105de 0x190443484250872 0xbb41bc82af0c9a) (w 0x1d842c9857709d6 0x191c0fd86570b22 0x117a012c85b034e 0x1d3442884430eae)) (q (w 0x140c2b682430802 0x18fc32586410722 0xae32b864706f2 0x194c01583871129) (w 0xb0c16482bf078a 0xbd41bc8373055e 0x7ec01286470caa 0x12bc2c984fb0aee)))) (q (q (q (w 0x1052012c1a705da 0x92015c2a30532 0x91c40640258786 0x110c42882db0646) (w 0x215c32b88690872 0x14942bb87950a72 0x19042c985910e7e 0x19140d38647055e)) (q (w 0x7ee01282c90ca6 0x95e1cf80f50bc9 0x1e5429c88570cae 0x7ec2c8873f105a) (w 0x9432281a70c8e 0x128214cc47703f7 0xbb62c887950422 0x91c17684750c11))) (q (q (w 0x69c31f864b0532 0x149441681fb0c8a 0x9415f82c30b26 0xacc13a836e8533) (w 0xb6c07a85e50aea 0x11dc1238323064e 0x145c2c98525105a 0xa6432b82570e7e)) (q (w 0x191c32281fb105a 0x20b20d3c025034e 0x960d380250c0a 0x21920d3c5370791) (w 0x920fdc5030aae 0x11c442c40259106 0xa660e281be84af 0x542176c0930f81))))))) (q (q (q (q (q (q (w 0x6f222fc1eb0406 0x11d60f581e70382 0xbf223bc2710e99 0x2204298c37500fe) (w 0xa2611c83950512 0x12822abc02510ed 0x1e54234836503aa 0x164c2c885670a5a)) (q (w 0xe64316457586f2 0x16443ca855706f2 0x195423880250c92 0x15d41e646058cae) (w 0x11c4302864705c2 0x195c01286490caa 0x16322bac63d0c8a 0x21b42ba460583e6))) (q (q (w 0x1e543de84a08aeb 0x155c1bc83990b22 0x195423880250c92 0xde427146098cae) (w 0x182432382e10aae 0x15d432a84710c8a 0x91c19144e38cae 0x138e43684e28aeb)) (q (w 0xf64304c347079d 0x18b620087d487b3 0x1d5e11984090fcd 0x1fb42ab839507b1) (w 0x9432484e3055e 0x9432484e30c12 0xce4124821a87b3 0x3a404783250652)))) (q (q (q (w 0xd941b180b5016e 0x164c2c885250a5a 0x984301864b05c2 0x2dc3048644816f) (w 0xea41cb85e50c8e 0x19041e683790eea 0x9432483d90c9a 0xa441ba40258caa)) (q (w 0x214417e807f016f 0x96436802487b3 0x2262271c2db1121 0x155e20e84230556) (w 0x9d423284990829 0x30c1b9837505b6 0x15e23dec38d0bca 0xdcc1ba82db04ea))) (q (q (w 0x14c6298836e8af3 0x8523eac0c506e5 0x80c255480d83e6 0x159c23248578882) (w 0x82425548598b26 0x8e43f6485b8882 0x8242c447ed846a 0xb9c0004589840e)) (q (w 0x142431e81d70296 0x192c1be837b0bc6 0x109420d86030c7e 0x121c3224865882a) (w 0x21de16f889690d3 0xde41c0885b0bc9 0x70c170857490b7 0x12a42c485e48aeb))))) (q (q (q (q (w 0x129a440c3790702 0x11142534883884a 0x224602680ea910b 0x226c2ab82390a61) (w 0x1cd418585308aaf 0x225e21d823e912b 0x226615a826b04bd 0x14c2455c30b0e69)) (q (w 0x8a412748ad850a 0x19400082830a1e 0xd8c1b28015006e 0x53a01bc3250646) (w 0x1243e0422982d2 0xa0e02685128093 0x3b2287c28b0aad 0x21d42e1833305da))) (q (q (w 0xc8c00a824e85db 0x10fc0e3424f864a 0xb8401b443f847e 0x127414f81fa806f) (w 0x11dc3f5835083f7 0xc4445545138872 0xdb603f836c8aaf 0x21d6145873506ea)) (q (w 0x10ac22a8157082d 0xb3c23985030216 0x194c437840305a6 0xf4c301863f0c96) (w 0x16443b084c10aba 0x8d41d7442b8c9e 0x22ae0cc84b6875f 0x190c39682ed0791)))) (q (q (q (w 0x19242aa855f004a 0xfde1fb874c85db 0x22222a1c2a50a85 0xa9c22b45558482) (w 0x21fe119887e8e5b 0x10e423b87eb047d 0x22be14987389113 0x22c6119823906a1)) (q (w 0x15c2459c27106a1 0x1cb43f34571854e 0x15c62b885448e5b 0xda45ac43908b5) (w 0xf2429a85210a56 0x15b6281856c806f 0x190c176837910e9 0x9a444f4875804a))) (q (q (w 0xdca44fc573092a 0xb5c32948b785e6 0x8fc14087ac9173 0x193432082ef05ee) (w 0x30c1ba828506e6 0x190c1bc838d0bca 0x195c1bf8647004a 0xc92177c64905da)) (q (w 0x1684293804d1062 0x9432188b90e7e 0xc923d6c6470186 0x11c444f85210ede) (w 0x113431f864b07da 0xb6c17786450f5a 0x191c1bc80c306e6 0xe241c685e50caa)))))) (q (q (q (q (q (w 0x195c176837f070a 0x20043de476f8c92 0x19441e985910ec2 0x179406183750516) (w 0xdfc3238379071a 0x94321864905da 0x193c1e1876e8f5b 0xbb432b86550f5a)) (q (w 0xbe43ea476f8c92 0xc8c120863485f3 0x191439f852709c6 0x190c3b782f905de) (w 0x191c1c685e5004a 0xde4324865706fe 0xbb432483c305da 0xbe602682ba85df))) (q (q (w 0x1263e080490fad 0x21bc237832b0631 0x94411f82f10112 0x13415c82bb050e) (w 0xde432686410092 0x190c17683810bca 0x194c16b85a1004a 0x10ac32440498c92)) (q (w 0xa1c0248650850f 0x53c20f40498c8a 0x10e442d85e3050f 0xb9c00b80008633) (w 0x52c1f883ef0ab2 0x18f4200843703ae 0x106c2f1845702ba 0x219c13a8443082a)))) (q (q (q (w 0x125c301863f056a 0xf4c226864706fa 0x2fc04141d78ca2 0x22423781ad065a) (w 0xa04232846b05e2 0x8fc13a835f0572 0x115c2128443082a 0x90412883ef0802)) (q (w 0x1d8440084eb03ae 0x1cfc2c885930a5e 0x12418c865107a6 0x1904434864f1072) (w 0x179432286550c9a 0xbbc32486470702 0x9432182ed06f2 0xbb41e186488093))) (q (q (w 0x134c12740498092 0x7b410a40898f36 0xb4c0e1808883af 0x9431f864b0ca6) (w 0xbb41bd837d0113 0x195402482e10c92 0x75a128c3ed0c8e 0x15ac22c84fb031a)) (q (w 0x11bc2c484650816 0x10e442383d10956 0x17941bc82510632 0xb8432482ed0702) (w 0xbbc32386550092 0x168412082f884a3 0x1cfc29382d70646 0x94441c83190ca6))))) (q (q (q (q (w 0xbb417780250c86 0x195402482e10c92 0x110c0e342518c8e 0x102c3d542f18472) (w 0x11bc254888103ae 0x14a429084fb113e 0xbc443382410646 0x11341bc863f0c96)) (q (w 0xdf41bd83ed0112 0x191c170825105da 0x192417780490caa 0x2044c0250c86) (w 0x19c284886504fe 0xc8c2358015048a 0x14bc3b08801064a 0xf4c39f85910a4e))) (q (q (w 0x94432880890c9e 0xbbc301863f0c96 0x1924176837b06fa 0x191c32a804905c2) (w 0x617686490786 0x32c140404990ea 0x2243e587868113 0xbb41bc82db06e6)) (q (w 0x75e00080250c86 0x9432182830ca5 0x4c609b813084a3 0x8fc20483ff08ba) (w 0xdcc140805305e6 0xaec32686410112 0x122412882b5050a 0xbb41bc86490576)))) (q (q (q (w 0xf6c01286430002 0x19142aa80490c82 0x121c2af81d7090e 0x115c32941378c92) (w 0x9041f78401089e 0x22420a82bb084a 0x16442c9876109d6 0x1cd413a865107a6)) (q (w 0xbb41bc836f06e6 0x193c00080250c86 0x15e2044c655026e 0x16443b0880106da) (w 0x224024865107a6 0x417782ed06f2 0x4dc32780250c86 0x8fa000c86d0caa))) (q (q (w 0x95415d4049909e 0xbb41e280008113 0xb8419240018c92 0x75e05f80e6826f) (w 0x21ba128c2e10645 0xf34000425588e2 0xf3c42a85c284ff 0xe9c140c6410c9a)) (q (w 0x942141c00104fe 0x151412a41c38386 0x1934012864304b2 0x70c3224255866e) (w 0x14ec155824104aa 0xf3419b83b10466 0x190c00087ed079e 0xa0c32b8647004a))))))))) (q (q (q (q (q (q (q (q (w 0x95625e81dc8387 0x70c00083950501 0x22b20e1c001079a 0x70c4314281872a) (w 0x190432687af0387 0x1dd421f42838002 0x9fc1bc8844850b 0x191415a82e104ea)) (q (w 0x1fb4142834704d6 0x190432680250c86 0x9fe32a80010386 0xa0c119826b10cd) (w 0x191c012864304fe 0x9ac23b8866804b 0x139c284427f8466 0x941e742838362))) (q (q (w 0x70c3a7886d0002 0x11e425440018002 0x70e25981dc804b 0x3b2176c08105f9) (w 0x13407642ef8132 0xcb616785088633 0x179a1b6c2cb0cbd 0xdfc1c08673040a)) (q (w 0x10ae164865e8813 0x57c15083070e61 0x1d8a0afc0db01b2 0xb2c33242a1817e) (w 0x19bc1648664860f 0x113e164866e887f 0x171223cc2cb0b45 0x26e1e087930136)))) (q (q (q (w 0x61a25ec1fd0ce5 0x10ac33744e3827e 0xe9c1d1823e8857 0x139e0c7810a8747) (w 0x1d8a290c0cd06ed 0x179a294c6690012 0x60409844bd897a 0x142944131803e)) (q (w 0x14a602381888303 0x12a229dc14d03cd 0xf3433245558382 0x15ae14588948abf) (w 0xdba288c3110a21 0xaea03fc37500fe 0xc1c2d1436f80ae 0xda42918322860f))) (q (q (w 0x162606487628a47 0x108c20f82a7051d 0xd4c11a83568b43 0xd5e2b6824286a7) (w 0x15420c0c6690301 0x154615c82bb054a 0x78a2b6c04f0311 0x1cea2f1c1e700fa)) (q (w 0x1e441b9425b84b6 0x180e40984648bcb 0x18d603c801d020d 0x105a0cfc19f08b5) (w 0x154c22a83f102e6 0x5ce2c384bb0a8e 0x127a31ec079020d 0xb342d7463f885a))))) (q (q (q (q (w 0x414081818a8c83 0x88411182bc8c87 0x192641381dc857b 0x192e0f880f10429) (w 0x1072326c0531141 0xada114c4230452 0x1fea15bc2210446 0xf4c232464f8242)) (q (w 0x194e0ca85a48ca3 0x5d232bc80108d1 0x98c1f9473589c2 0x1dbe0c8880c8e77) (w 0x1e1e061839f06e9 0x1eb605380a10ebd 0xaea22fc45f03c9 0x17923dec7e704da))) (q (q (w 0x1f6c11a839b061e 0xe6e2cc8854861f 0x187a2f2c03b01d9 0x1f0607580770fd2) (w 0x1f2a3eac07301d1 0xf4c20b47d780a6 0x221c2a847ed828e 0x8c02683cd079e)) (q (w 0x136c27a864a8aa3 0x73c3fc811f02f2 0x201c050807d0f4a 0x1e8c01d80530c3e) (w 0x29c050877c89b7 0x17c40c884da8ff3 0x3a4029861f017e 0x16b43c187f901da)))) (q (q (q (w 0x1a5c3d187850aa2 0xf3401144db8776 0x116c2cb88968aa3 0x204e13687b08f07) (w 0x3b2413c26b0f61 0x1ddc1dd834b0f82 0x119a1a5c7a309b6 0xa9c21144db87a6)) (q (w 0xb342d247c1883e 0xc1c32f48318cee 0x21160fe85f2860f 0x115221fc43f0cbd) (w 0x14283484f8326 0x144076485b8e06 0xb242854863812e 0x21a619d876690cb))) (q (q (w 0x16923b3c2e10ecd 0x6fa436c6770596 0x12ac437c4a7062a 0x220604c80e890eb) (w 0x215a44ac4ef0b41 0x1106101844110de 0x6fa42bc2e110d1 0x11140cf41bf8c36)) (q (w 0x25c0498762833f 0x6fc23e461b8132 0x11f61658848837f 0x21261bf83810c01) (w 0x21a633e80c90ed5 0x1b82437c2c90bd9 0x1a1a44bc6b30592 0xe042f4489f9062)))))) (q (q (q (q (q (w 0xd1c3d748ad8cfa 0x2fc3ee47af879e 0x1f7606487dc9173 0x22ee028804b0019) (w 0xa4245ec2c90b6d 0x16d21bbc3771056 0xb2c2d6482b8596 0x1b92460c6b3117f)) (q (w 0x212642485f1071a 0x230e2dd84710b71 0x18d6075863503c9 0x172a462c3d30cd5) (w 0x8040f148c7859a 0x232e0a685a09193 0x190635a86410ddd 0x11f623e88bd0b51))) (q (q (w 0x8d41d846418c82 0x21243e348bd8466 0x22f645e83cc8f8f 0x622439c37910e5) (w 0x1152010c01d0042 0x233e0c988cd8806 0x229621c88a5108d 0xdca468c27b06cd)) (q (w 0x180c1f748d3818e 0x23560a384168c07 0x1cce1e987330b29 0x235e2e2848b0b99) (w 0x40a46cc33b0ba1 0x23642e641038196 0x236e245875e91b3 0x236a46ec855079d)))) (q (q (q (w 0x8cc3de48df8192 0x8cc14982b88f7b 0x3bc0c181ea91c3 0xf32471c0a10372) (w 0xe9c46e48e58732 0x11ee23d823e91cf 0x13ba1edc22707b5 0xc6c1a544ef87ca)) (q (w 0x2ae05587ac8697 0x8a2a1c2230a85 0x242be47798ef2 0x4de1dd81368afb) (w 0x11023d6c0971139 0x1e2c4284441822e 0xbae10e82ea90a3 0xc3a2bac3bd0ae9))) (q (q (w 0x8cc3b8423d847a 0x1dc61f088a2861f 0x193a291c3bb0a45 0xf7c314464f81f6) (w 0xf663c583d88c53 0x107201bc3b5006d 0x4742be43b5851e 0x9461dd82508afb)) (q (w 0x16321ddc3bd0c25 0x11b414c461383e2 0x11b61b582928533 0x1cc2451c37906e5) (w 0x100c33748e982c6 0x23b61e983f091d7 0x16ea00bc0170245 0x17b2477c6c30596))))) (q (q (q (q (w 0x54a478c59d0596 0x215a479c18502d2 0xb2c2d9485786fe 0xf9c1f4845891eb) (w 0x1b0c123870c88b3 0x44c244813291ef 0x23ee05f880691f3 0xdbe1b788e10f61)) (q (w 0x3b247ec0a10209 0x5940a748ff8096 0x14c04447a98f52 0x28405386428113) (w 0x1fa2481c0ed1203 0x5fc481405580aa 0x107c3e0844a8fd3 0x240e00486428897))) (q (q (w 0x106a402c8050da5 0x284076490584f6 0x2426222845a920f 0x215e28388570ec9) (w 0x792485c127039d 0x4cc0e7490d80ee 0x12aa487c00300ee 0xb842324911888a)) (q (w 0x1036206845c9227 0x6fe22281bf1109 0x1c1638184710e09 0x243b2847110b5) (w 0x422382c705000a 0x216e1f280050012 0x1c520dac1b50af9 0x13c2442c71708e2)))) (q (q (q (w 0xf4c43c44cf899e 0x226411082b489e3 0x245606383749133 0x228a48bc1a5030d) (w 0x160425f48a385b6 0xf2429b84be8b03 0x2466205845c8a6f 0x127a48dc33b1059)) (q (w 0x109c238840302e6 0x80610081e482e7 0x145e39f85170565 0x176a48ec4890b89) (w 0x24742eb84030892 0x17341df85cb104a 0xe54288834304d6 0x100424b85c90baa))) (q (q (w 0x4fc32481768a23 0x2ec3bd85d90842 0x1f740ca85c703ee 0x1342ed85c10b36) (w 0x20d415c85450076 0x20cc2e187390baa 0x150c15583a70b7a 0x1dfc40b83470686)) (q (w 0xde42e485d50b9e 0x170440385c48e73 0x226415d836b00a6 0x1dee2e683bf0b96) (w 0x95e12b84810bb9 0x8c1e785110e71 0x12ec0c9851188aa 0x109c1bc82570b0e))))))) (q (q (q (q (q (q (w 0x106413a88328fbb 0x14440c68187027e 0x170c2a784bb00ae 0x95c3ee857f0b0e) (w 0x176c2ec842706f2 0x177c12988250eae 0xe4c1ca8397047e 0x17242ea8487102e)) (q (w 0x9ac3bd42538046 0xe4c11f82530c46 0x8c1ca85c90baa 0x95e18d88d684a7) (w 0x1ce4311425384a6 0x1dd2288c2530046 0x205c28885df0c12 0x8c2e485d504a6))) (q (q (w 0x17341a1862284a7 0x172c3bf83bf072a 0x17242ea802304a6 0x28405385c084a7) (w 0x9f613e84a88a23 0x161e00480050209 0x170e1f383e908ad 0x182635a827b0dad)) (q (w 0x1ce632c81470cd9 0x147c3b583810c3d 0x24002876a8eaf 0x1dfe079859a8ef7) (w 0x14123bdc6e90ef5 0x1bde37b8009000a 0x1f7621282750831 0x13fa39ac735095d)))) (q (q (q (w 0x64c10a4817853a 0x24761f1810a91af 0xd9a48bc04b122d 0x137415a425584aa) (w 0x3a226ec6cb0d26 0x15c07640ab8156 0x58424f491f8132 0x248e1c285029243)) (q (w 0x249622a82cf11d1 0x30431ac63501d1 0x24a609f8418924f 0x1422228c451093d) (w 0x248a495c389070a 0x4409249238712 0x1252008c17502ee 0x496492833f08e6))) (q (q (w 0x24b610a81ef096d 0x304448492f8326 0x1154248849e9123 0x24ce05f879e9263) (w 0x24d625a84d70021 0x20b400883090e51 0x12d4270833f09ae 0x24bc0f784af0a12)) (q (w 0x185a008c215028e 0x3aa1aec35d060a 0x5c1f846178096 0xcb200bc40310f2) (w 0xa2c03f432d9156 0x24be028875e87e3 0x12ba219c4cd0865 0x8d426e41c38386))))) (q (q (q (q (w 0x127a266c69304be 0x166446e44dd8c5a 0x24de016823e8c5b 0x168249cc09303ad) (w 0xee43af493b827e 0x843af493d80a2 0x8e4140493f80ee 0x1e2449e80ea8503)) (q (w 0x1e623bbc8630eee 0xf323c4c2070412 0x943cc493d8752 0x960ce81a10f12) (w 0x67607480930ebd 0x218c0ce80bf0ebd 0x3b405f892e833b 0x24fc07541a181d2))) (q (q (w 0x1c4071478981da 0x1443af81a1017e 0x6742e640718f12 0x6860c9860481c7) (w 0xf3a497c28b0451 0x64c36888870f06 0x1e0e34986cb031a 0x116c2cb82ab047d)) (q (w 0x221c1e683cf127f 0x12824a1c18d1283 0x167c25f494586fe 0x64c45a86d0928f) (w 0x24f42f74949831a 0xc4449f494b83e2 0x25362428660927f 0x1d6a4a7c92309cd)))) (q (q (q (w 0xe3436285ef0186 0x2534369858106fe 0x7cc36380230b9a 0x6ca3adc6790daa) (w 0x1ae0ee81d900d6 0x1fa24a8c3d308d5 0x212c45a86610d26 0x1ac23f4c66109de)) (q (w 0x9d439988330562 0x10944798415023e 0x1b3c2c8876107a6 0x184c0c6845b0d9a) (w 0x1fa42e6819d0bde 0x198433c8489103a 0x676368875b0046 0x10d23f4c0950ebd))) (q (q (w 0x15740f788cd059e 0x1b24419c4c10b1a 0x23ce20886790c32 0x66c2d5804b0f11) (w 0x1b34479818d0f13 0x125c36380230912 0x92479c6610c8a 0x16ac369833f10ba)) (q (w 0xb4c16b8125124a 0x634309858d0bde 0x157430c86c90d22 0x1caa012c4c10ae6) (w 0x2494253833f08de 0x23340f682d3084a 0x13042ae84030b1a 0x13c271806a824b)))))) (q (q (q (q (q (w 0xb2400b86b107a6 0x83c26585ab09b2 0x186436481990336 0x13ac25784b30c8a) (w 0x1b1c33c80230b26 0x1b342018025024a 0x8c30c86c90d22 0x122433c86450d8e)) (q (w 0x1d6c33088f30d9e 0x6fa00bc645033a 0x1b32012c79902d6 0x1ae30c86c91066) (w 0x20e4092c14f1095 0x1d6c0b88117129a 0x4ec3a6419d802e 0x53c0b381be89c7))) (q (q (w 0x6744a688391096 0x53e3ad801702e2 0x14ac0ee887d06cd 0x7c410a84f509d2) (w 0xeac36288150bde 0xde434986cb0f22 0x22d421c818d065e 0x1d6c0118679114a)) (q (w 0x10e43d488b4833b 0x94205874c8a57 0x67445a81710a56 0x963ad8017029e) (w 0x1b1c011806b0cf1 0x64c3ad8411092e 0x20dc00b80250da2 0x1ae18b8436804b)))) (q (q (q (w 0xa6c401858d03de 0xf4c46a841b084a 0x1b24226894d0da6 0x1b340a384970c32) (w 0x19e401185910ec2 0xb3c1698010829f 0x15cc0a786d10326 0x1b2434884c109ea)) (q (w 0x19e436380230c32 0x1d6c01288370d9e 0x17943a54011802e 0x23ec3d6875e802f) (w 0x53e1978892804b 0x16aa00bc4e1002d 0x17bc2e680f7004a 0x96363866101ea))) (q (q (w 0xf4c2c887610835 0x460128010833b 0x127c15181610865 0x121436988050b02) (w 0x113430284c10afe 0x1b540f986190d92 0xc5e20886610cf2 0x20142c088730e55)) (q (w 0xc5c36884850da6 0x19e436a81f30022 0x127a18bc6cd0cc2 0x15fc4a688050fca) (w 0x1b3c30284c1031a 0x19e436a81f3062e 0x1e8a18bc6610912 0xa2446e440b923e))))) (q (q (q (q (w 0x1a4c36585cd0816 0x10de33084850022 0x15dc25f88730e51 0x14ae27b84f90f2a) (w 0x125221bc437062d 0xd74132c3ef04ca 0x1bc015842d0c52 0x136c25f849f060a)) (q (w 0x158c3ca85770ca2 0x13dc27c85410a9e 0x1d1a1aec3d309ea 0x13341e5827506f2) (w 0x1b2c18787e510aa 0x1ddc358430f8d26 0x6342e6840b061e 0x20141e9835d101a))) (q (q (w 0x1b2434884850da6 0x1b540f980110c32 0x1b3418b86610cf2 0x122432284370d9e) (w 0x59421e430f8cc2 0x2032205c287083e 0x127c2c584fb0f06 0x7cc008840b084a)) (q (w 0x102e41c81710cf2 0x1b440c9852b1019 0x7cc00886cd0816 0x1b4c18786790daa) (w 0x1984244894d100a 0x20344a186d08817 0x1a441e9835d02e6 0x1a4c30c86cb0d92)))) (q (q (q (w 0x1224366417383e6 0x102c367817306bb 0xc5c4a686d3100a 0x19e400886d5061e) (w 0x2d405541738cc2 0x252c10a40ab8cc2 0x22d43c486d0861f 0x130427a830f031a)) (q (w 0xc5e0b986790022 0x38e30980e30bdd 0x7c42f783a900e1 0x92c399407183da) (w 0x12c402b811f0d62 0x6bc25a8187030a 0x76c09f814b0286 0x38c0c6807103ba))) (q (q (w 0x1b24348859109da 0x44055835d0c32 0xc5c36786790da6 0x1c63308173090a) (w 0x444a48631061d 0x19e4038864502e6 0xec17785cc8157 0x38e33086790e96)) (q (w 0x6340c989410da1 0x1b3c25784e101c6 0x4434986cb0156 0x1732038c0710c8a) (w 0x1c40b986c50ef2 0x2ae23f83ca80e3 0x5cc008874f00e1 0x7cc2c0881a80e3)))))))) (q (q (q (q (q (q (q (w 0xf341bc86610cf2 0x1d2a071c6d50022 0x17320a5c1470c92 0xe5411f81738ea6) (w 0x5cc3ba430f8726 0x38c34986cb079a 0x1b2c18740e38022 0x3c42f741738d26)) (q (w 0x1343af85ab11f6 0x1e8c04c80ed1076 0x38c2e683cd02e6 0x4603880110cc2) (w 0x1c62ff84710c01 0xf22071c2770cc5 0x133c0ff41738676 0xc3e0fe85ec83ff))) (q (q (w 0x5cc478838d11dd 0x1b0416585b8862f 0x38e071867286bb 0x161a1c9c1930b19) (w 0xe04478440b823a 0x6442d1417382e6 0x6a402e4437842a 0x10f628184e680bb)) (q (w 0xe2e1c583870a11 0x1a2266c2091221 0x22d42fd44cf84c6 0xf7c24a44f78bfa) (w 0x12dc1c544f987c6 0x14b414b83668a57 0x24aa2a0c37d0b22 0x116437f454f9116)))) (q (q (q (w 0x14004800c8ac7 0x22e04580ae8b0f 0x16720d4c1a91231 0xd922f2c0f501ee) (w 0x2132318c36710ee 0x91c1fa464585c2 0x39602280e487eb 0x109c35f4649812e)) (q (w 0x2428f46518d7a 0x3d43094679800a 0x1d6e0a389048e8f 0x1b7a3bbc0f50bd9) (w 0x24223bcc71306fe 0x1e0e105816b82d6 0x102a121c4050485 0x1af209dc13b02ca))) (q (q (w 0x51c38747899056 0x194c34347a98d0e 0x1f961f482868ca7 0x1b0c38b82cd0b75) (w 0x1fb63f685f8902b 0x206e2e582cb0b35 0x16f22c3c5b10b0d 0x1f1c416477f8efe)) (q (w 0xb2c2d8482b8782 0x20de06081e69067 0xa742bb830906ad 0x164c201872b05a6) (w 0x8f41764357905a 0x31c1cf88d303ca 0xbb611c8358847b 0x1c603887290bf1))))) (q (q (q (q (w 0xd6634581470e25 0x19ea394c85d0951 0xf4c2bc484d915a 0x21f608284228af3) (w 0x227233cc5f70cf1 0x11c43954893814e 0x237624588d8915b 0x1442236c2a508d9)) (q (w 0x3ec48e48f38132 0x8be117887e9213 0x6fa03cc0791219 0x32447141bf822e) (w 0x238e03e890e90ff 0x1aa219c3e10865 0x81411e406b87c2 0x145e1de8516847b))) (q (q (w 0x234218bc3b7062d 0x116449f43b7877a 0xef61de863088b3 0x2da318c0a711f9) (w 0xddc17e830d0472 0x1aac1288690816f 0x41c0f5430d8432 0x3a4403801d0c62)) (q (w 0xdde06687db01d6 0x141a205c1690815 0x1e943ab875f0ece 0x17ea3b3c0b50782) (w 0x11ea3f6c5ff0fda 0x46c3c884a905e2 0x23f608f81ce91a3 0x104e29688010825)))) (q (q (q (w 0x51c3d481950b69 0xf3c4438354832b 0x70447c81ce921b 0x1bcc3e385808383) (w 0xb6c46948f98de2 0x231e463859a921f 0x1b52488c1b9020d 0x16d248cc6f30676)) (q (w 0x247e35e891d859a 0x1dea441c8831199 0x1bba3bdc7990676 0x3aa492c6d10676) (w 0x22b4344493f8206 0x250e34586870d06 0x17724a4c1050895 0x176c2ef85d7115a))) (q (q (w 0x73a4a5c3c111b2 0x21fe0dc80a110fe 0x3bc3cb804b08f9 0x253607b88ba88fb) (w 0x252a4a9c16f0bc5 0x3b24a5c48b090a 0x21fc4aac099129a 0x1414456876492af)) (q (w 0x252c3d088ad8a0e 0x222c273858c92b3 0x256e416892b1246 0x17f44aec0c11101) (w 0x1254202895b01ea 0x1c2444284c10ae6 0x18bc35386fd0e2e 0x257e4a5800112b2)))))) (q (q (q (q (q (w 0x17f4370890f10b1 0x218413b83d306f2 0x243e384870f105a 0x107c22589530a15) (w 0x255c487444b829a 0x1c5c44287150896 0x20e44a5895f12b2 0x243e24589248897)) (q (w 0x201420187710af5 0x246430c86910d9a 0xcfc19d83c10916 0xf04225890f0682) (w 0x23ec456444b890a 0x18660c9874700e2 0x1dc60ee80b51101 0xe241c286290282))) (q (q (w 0x22140f984a1092a 0x18bc35387170e12 0x44a589430c32 0x12cc260857f0ae6) (w 0x4230cc44b095e 0x243e19d88ad8916 0x114230cc44b0c32 0x1c2c0f9860508e2)) (q (w 0x7bc2c644518e1a 0x140c284810b1156 0x1c7c390872b0612 0xb4c27c84510806) (w 0x15cc2bf84eb059e 0x11462608593105a 0x1c4492c8fb12a9 0x1304228857301ea)))) (q (q (q (w 0x252c22586191286 0x18a40ae877080e3 0xe241c28495093e 0x16042b9857f0966) (w 0x1a9c31784c1095e 0x7cc38a88850e12 0x69c4a243898e2e 0x1c41c441a786fe)) (q (w 0x243c4a5844b1286 0x190a038c4850896 0x1340774389857a 0x233c21284ac8897) (w 0x1574237837903da 0x1304395882d0b1a 0x42eb819308a3 0x12b61e088dd00e2))) (q (q (w 0x172430cc205124d 0x1c425680f50b7a 0x7940dc8104895b 0x220425646a783ce) (w 0x3042458766895b 0x1dc624280c90ecf 0x1dc406784510a09 0x40c98071095a)) (q (w 0x114604f87e8819f 0x33c19d88df0959 0x324060851e819f 0x33c07a84ad0ee3) (w 0x142c3d085da819f 0x1ee41c940cf819e 0x1c841f088e8895b 0x13ac46782cf0e3e))))) (q (q (q (q (w 0x13042c983930aba 0x11cc39547e98806 0x1fa41f0833f06ae 0x13ac16988cf0e3e) (w 0x100c26085930aba 0x221604280ae8fd3 0x201c46ec8810b81 0xdec169873091bf)) (q (w 0xe4c416854103de 0x1a0c37a86a10c4e 0x150624b80010fd2 0x150436e80c50959) (w 0x125c3f48505121e 0x1c406788df016a 0x2642e044ad8002 0x76a398c0770a83))) (q (q (w 0x12cc3fe81791042 0x12bc10882c909c2 0x3b401d80f70326 0x12b40008731016a) (w 0x42256c0cf11be 0x201c28547e9864a 0x32c05f873c9043 0x2084474c90f105a)) (q (w 0x33e25680cf0a16 0x3d42fe88fb0a15 0x2332067c4ad019e 0x22ac25b858d02c6) (w 0x1c8439583090a12 0x13ac2ae84030e3e 0x13042b984f90b26 0xb3e41682cf05a6)))) (q (q (q (w 0x804101890b0011 0x1b2c0dc86a708a2 0x11463af86930b9a 0x12b6167833b0916) (w 0x20b40cc82d30a55 0x122c36641998b1a 0x8142fc81990676 0x141400586a703da)) (q (w 0x12b431386a10dea 0x14ae48782ce895b 0x904193808f0f2d 0x1cbc35d804f0576) (w 0x4439f82c90a4e 0xb243cb86ba9043 0x14144878821014a 0x33c03884ad0a56))) (q (q (w 0x5340dc81ea80e3 0x9d43a18522814b 0xcec46d44ad8572 0xb3e28282cf0a47) (w 0x1ed23a1c0710192 0x1aec02784ad090a 0x2d436e82c90e5e 0x14ac3668071121e)) (q (w 0x662256c0cf0e86 0x12b406285f90f72 0x189c03882cf121e 0x1d0c29586f50d42) (w 0xe7c1b940718916 0x66610286a6818b 0xb3e06789550b81 0xbe058802f015d))))))) (q (q (q (q (q (q (w 0x3b4093804b0efe 0x1dc03988fb039e 0x1c446f82cf00fa 0x28423e4071819e) (w 0x2c603880cf0a16 0x2c428580c911d1 0xb402d40b180e2 0x3d449285fc859f)) (q (w 0x33c03880b10bb6 0xb9c14f828280e3 0x2014209858308ce 0x164c2b385911232) (w 0xf4c36986c90d22 0xd0436686cf0163 0x1f1c416833b067e 0x246c3af40cf8782))) (q (q (w 0x1b4a209c3c10eae 0x1f1c067882d0676 0xf0420981b908be 0x98c14140cf83a2) (w 0xb84191806108d6 0x1c64386876507a6 0xdec1be87790daa 0x20b413b830d09f2)) (q (w 0x159c2bb873f0a4e 0xdfc05844138b26 0x246436686d30d9e 0x104c19d833f0682) (w 0xb844a840b18782 0x1ab40d685050827 0x117c00586930d4a 0x74406780b10332)))) (q (q (q (w 0x33e2c985670916 0x7b4131843d0b19 0x18dc35382e10646 0xdf435786d50e32) (w 0x9dc18684f906f6 0x15dc39f8527105a 0xdfc0fd443d8b26 0x246434886c9100a)) (q (w 0x10f419d833f0682 0x13042bf80010782 0x16340c684f6887b 0x2362235c82d0702) (w 0x1a9c0f6846b0f42 0x107411181050332 0x104421e884b0872 0x20e4038844d019e))) (q (q (w 0x41a067c3c10916 0x5340f584230446 0x4f443340a5814a 0x19e42f681a3024e) (w 0x17fc2fc82010aea 0xe0417881b90bde 0xf0441683790eae 0x2940e880b1033e)) (q (w 0x4f6067883900e2 0x8c40f282990e51 0x2c409e8199040a 0x33c0e88839014a) (w 0x4f419d8450827b 0x33c05281d10162 0x2c6242848b1072 0x11c424a840512b5))))) (q (q (q (q (w 0x1512067c5930aee 0x117c21c81c7046a 0x20b41bc80cf0dca 0x191c24586c50676) (w 0x187436c869500e2 0x187c36e81b90db6 0xa0a09ec0b10dc6 0xe1424a8467080a)) (q (w 0x2540e7419988e2 0x80400485cf024e 0xac0cc86e5033e 0x1b6434a81d1105a) (w 0xf4c0dc80610db6 0x1d842c985670aee 0x1b120ccc6dd0b22 0x1b7c0cc833b0916))) (q (q (w 0x20e4371813d014a 0x1214058861f00e2 0x2c644085d6814b 0x1d2a09ec8810bb9) (w 0xcc43a641998322 0x20b42bb8379108e 0x131404841b98b26 0x94400a82630f36)) (q (w 0xc340f2c4f9026e 0x17640cc859a8403 0x212c0b381be8333 0x7cc0d34167824a) (w 0xa9c2a241a788e2 0x219c15a82330476 0x4f403081e48463 0xdec1be830d11ba)))) (q (q (q (w 0x1cfc41685730a4e 0x294008833b0982 0x141c0d38764827b 0x8e402441a78c1a) (w 0x1214245813c83cb 0xad412386b2827b 0x115c200881307de 0x105c13a84250dba)) (q (w 0x1d840a383d3033a 0x164c2c886df09d6 0x1a5406786e50372 0x19ec36e861d0db2) (w 0x18a211cc33b0dc6 0x181424a849f02c2 0x15cc1c2847103e6 0x20b414e84c10afe))) (q (q (w 0x68c09381848507 0x91c12f86b2824f 0xbc439982350526 0x73c041811f05f6) (w 0x49c00481b7010e 0x54c36f85cf012a 0xde4372819f0372 0x1a5434b882d0506)) (q (w 0x19ec36e86db0c3a 0x187c008833b0dc6 0x1c400882390002 0x2624580a5027a) (w 0x139c4ad8501099d 0xcec4168605070a 0x22041c73f0a4e 0x21e1bb8009890a)))))) (q (q (q (q (q (w 0x125204ac8f70645 0x33c28340a589ba 0x13cc28280f9042e 0x6de083845e827b) (w 0x33e40780ff019d 0x33c1ac819d0e25 0x1c344a7880c81ff 0x20a10bc6270d06)) (q (w 0x3fc34487190c66 0xc8c10c8263042e 0x149c27a882d0022 0x13e42c985670e7e) (w 0x1d92041c4c10ae6 0x20c07fc2f7027a 0xdcc1ba82db04ea 0x41ad882d06f2))) (q (q (w 0x1b02041c009010e 0x98c10b8247019e 0xa2c19188f70432 0x13e41b9837505b6) (w 0x15cc293856706f2 0x1cfc2c9882d09ea 0x33e00080110982 0x33c42e80ff06e5)) (q (w 0x2404380010106 0x1632041c087121e 0x24ac44584b71242 0xb6c42c8101043e) (w 0x125427c837304d2 0x20b42b9857f06f2 0x248a067c4710982 0x614085811f0e76)))) (q (q (q (w 0x9d420c813f0286 0x2941ba84990922 0x15fc275876106f2 0x1644416818d0ae6) (w 0x7cc30284c10b26 0x1c0435586330e22 0x29606786890e16 0x106c20a814300d5)) (q (w 0xde414e837504ea 0x164441683d30ec2 0x18dc38c868b0e26 0x29622680a50e1a) (w 0x1ec17989371109 0x1774145850706ba 0xde42ff837306ea 0x1c0c3ed882d10c2))) (q (q (w 0x29441c84fd019e 0xbdc04a8010819f 0xdd416d828b0eca 0x20b4293837906e6) (w 0x20c05280cf0e7e 0x20e0388009010e 0x20e0418087121d 0x175c2ee85790bb1)) (q (w 0x23c04f87e8812b 0xe44069820a813f 0x12a418084450382 0x125c19a82fd094a) (w 0x217c20640a586f2 0xbcc0e780490266 0x86413180a50102 0xd6c24580110646))))) (q (q (w 0xb6c1bc878f053a 0x2060e285548093 0xb6c04a809f0091 0x20b427c837906e6) (w 0x13042b980090fb6 0x164c2b3873f0a4e 0x20e40b385910ec2 0x243c04380710106)) (w 0x49810e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(2,1026919682631073927),(4,569518311280645882737718968352),(6,80274013601808),(8,14362820694),(11,15975555966604409176111),(16,96768768532615),(17,1835103),(18,123159664312353),(21,1630361895557636173),(23,6198795141982702403718),(27,1282437145588709876344517400990511179273355296),(36,4908912631816551925456640479576096),(42,113811198763143),(46,8892091831589153112200),(52,6937420966373282454330931436748870),(53,4575296993366718644258),(56,8855473083909187313758),(58,116560246309013),(60,103366643605651),(63,120960977551507),(64,139102986346675),(65,5111766452619221900687930146144288),(67,569508942105543869361614995488),(68,13893181575),(69,815237854485725320),(70,1089973376486105234),(77,100065692360793),(81,1135020363647705166),(85,1103514964714029236),(88,126456119378022),(91,73148646149317541103878290),(92,139103322202328),(98,1139531116342124698),(113,9298140897930449190944),(114,84672462856327),(124,9798991907),(129,986394982230483078),(130,106664104706182),(131,106664641577094),(132,15234908294),(133,222108060057634),(134,106664238923910),(135,106664775794822),(142,107214464712872),(145,161631296610310),(146,76473450479738993033724076),(147,1085468127255675049),(152,100067437764751),(154,1035927981128999046),(155,12618090910408166268950),(157,1049464069583937707),(165,32340979549718945017839630),(167,626470506366937860168910078109),(168,128654538801323),(169,128655344107691),(170,128655344124075),(175,3166841946426044125748030028568937427311501338),(179,76473487400253688703828142),(181,139104395698349),(185,7139918258934993630067304065327136),(192,100067639132328),(202,594281947880267333963476230187),(204,91282533141757310917795854),(206,4243233078744483184682),(207,139104395583661),(208,4612194976866287083552),(211,41875590670906759051454226462161960992),(212,132506654679185),(216,168229171781650),(217,513465336524537874),(218,8412557571359201657000),(219,626468389197028844303149056134),(220,76473450479668068359012384),(221,1094481374629748870),(222,1089971177462849682),(223,1139543762806472877),(225,423371354281426970),(227,1139543762471190740),(228,132506990485703),(235,86321730314382),(242,76473450457222095683780802),(253,63140865388219903370051416335550316610),(255,37480390031619712386088988),(256,511841509254784251382975450388703524519954),(269,2028466290842674116885172300431366),(276,1058470170803519662),(277,14794739153262386675778),(279,1058472370632253645),(280,8892384612299277197510),(284,22107899817522332948964022871392583394676934303776),(286,9335142492817742848157),(289,931043344219136124505633226825),(295,6937391252185562137352696987500616),(296,12618090910408166268998),(297,14832304223),(298,232760536037143348928926007322),(299,1761432),(301,118211392708743),(303,8486466158039662133442),(306,113652235435006656753975369),(311,131953073455153),(315,563003285842886688),(318,139104597278893),(319,9335137988668561154249),(320,8929237562002467578061),(322,626470808561485763231843156162),(323,8707921672960638042284),(324,8929282601297611768013),(326,1053962173398221003),(327,119860593524939),(328,128656686547147),(329,128657491853515),(336,100066095489158),(347,13893132430),(350,13893132463),(359,905307647472943244),(372,916177787583101432530488442964),(373,282280555275775397087943393298),(374,1008925627301560472),(375,12282175630),(376,1139543762806735053),(380,13893157009),(382,1089988771796639890),(383,1089990970819895442),(387,123159128227984),(391,927827293534535741),(395,871585957584304634248542478368),(396,13892763793),(400,1058466323049865370),(406,279804675603033000111770050594),(407,132506990731465),(409,13892788359),(417,8412728726839155589314),(418,8412692696941886718105),(421,14630510679),(425,123159866687640),(427,20605346409166594728574073838160592928),(430,1089984369185931361),(438,113261912268817),(439,579425459663930110099156222086),(443,14698373303),(452,932341339932180614),(453,123314123386407213708361757),(456,2515266406971510306941989988876316),(457,508958438966288416),(461,8412728726837745918105),(465,8412728729037172129949),(469,9335079443521531822237),(471,8265136760399987286172),(473,1053945129088696474),(474,8707921672962785788108),(475,12765628834750780792858),(476,14698094739),(477,481935743771099215),(478,57491443542417847953778846112267059206),(483,1139540462862213293),(490,194620672491619),(492,599233709292125307270466224332),(493,16242262243),(504,1058466873409659027),(506,13208332681419566997542),(507,1139543212648358115),(509,15637995687),(515,113652309221987349571502152),(516,6973711533054597242971),(517,1067478468093370536),(519,128108541313192),(521,111829881547431942942285874),(533,131955221250145),(537,4132561623149539852322),(538,37480722275698114281439266),(539,11806735941475158581280),(543,131956429406390),(544,1139543762403811501),(547,1080994218401956012),(548,9298244509318241878237),(549,113809789468817),(551,131953609941071),(556,1085489020795371696),(566,128657693171867),(570,8929066404872709161106),(571,1139543212648243401),(572,100065222598735),(573,76473598022154291630325941),(575,134706416525492),(577,1139543212715376813),(599,3539038),(600,14351864145614343323654),(601,3547451),(602,213311967035426),(603,224856839127074),(604,131951059410991),(605,3481969),(606,138550680191037),(607,1711436585595797564),(608,3383390),(609,3318031),(610,3186967),(611,3514653),(612,3547421),(613,216060746104866),(614,1139543211641249949),(616,14499591248083033849922),(617,3187015),(618,14020088508102268911676),(619,3186983),(621,13651113095330943262770),(623,3481903),(624,3547439),(625,1139543212647915689),(627,1819509228327788578),(628,3383611),(629,3449191),(630,3416379),(631,1859767),(632,13208386732862775025734),(633,9798991973),(636,25233760344),(637,3547457),(638,1085496717980950733),(639,2028448957264014187361744988487686),(641,14942313105852063088706),(642,126453636186214),(643,133050705952882),(644,15052993570294320398402),(645,131951194325104),(647,623994928667413969166757707983),(648,12282167447),(649,9335137998014879834326),(650,3481935),(651,409871001766641678),(653,3187027),(655,85771705958428),(656,120410617757883),(657,824239005151010905),(658,3449175),(659,3514711),(660,792729752825897095),(662,3416411),(663,3514715),(664,8929215044004330766538),(665,128652659441770),(667,309519770017750728561620647968),(668,3514721),(669,1058449279075868826),(672,100615448576134),(673,1026942225639629000),(674,1085497268005273800),(675,3481959),(679,309515236545922659105995464738),(680,1802335),(681,3481963),(683,1058466323519676623),(685,14942313108601580388418),(687,14765441120),(688,139104060407989),(689,15369371760),(690,8412728729038447247554),(691,3449203),(692,1062978719844114637),(693,73148683047312037668110543),(694,932341891634348177),(696,76171219020333937954742472),(698,4243215057748501389391),(699,3449209),(701,4612208498113818460254),(702,1026919683100868776),(704,563013181648896060),(705,563013732344250460),(707,810742502202146832),(708,102816552280198),(710,51681073430560),(711,3039553),(712,3407966),(713,3440734),(714,3473502),(715,132505715417264),(716,15101173917),(719,1843293),(720,1058470171877425322),(736,10201743494),(737,1974501),(753,103366643761299),(754,85771571437601),(769,35063091988392191936053318),(770,563001634427633696),(772,8265123242997524987979),(774,102264380375098),(776,2842718),(777,423370803787333661),(779,11745312913),(780,139101241565341),(781,1253527),(783,119856566419546),(785,1769567),(786,1715935237286715480),(788,31738103172507354574192674),(790,1026944423119003801),(792,106664910217367),(794,106665245892762),(796,1135006073687965820),(798,106664641618054),(799,14020088509751536091181),(800,131956429406352),(801,873794544776364166),(802,4612203985716957077578),(804,84672664182919),(805,1441184319573041169),(806,13893034119),(807,255045873673460613462607675402),(808,8855491110951476633678),(809,8855274904080005603375),(811,1878064824006098994),(828,810742502202245148),(851,7158183480145871061126),(891,1035926881885814886),(898,9298248983227028275317),(909,13429788191944845393964),(910,123709756629147),(911,196819561537603),(912,196819561537571),(913,563001633689305117),(914,1445688469694529562),(915,3088705),(917,522479686094930008),(918,1135039612953886923),(920,100615717052550),(921,4243233078744483151910),(922,423364756406353958),(923,15839617219),(924,1053944579600277547),(926,8855419025868775497821),(927,3506270),(928,1080949679992578107),(930,1204366),(931,436900844861259805),(932,1914089222441615402),(933,11142315338119512449038),(934,139104396075240),(935,16980386011),(936,1139543212648317130),(937,15101141145),(938,14429659278),(939,8265123215512351850589),(940,100065827020886),(941,109411734719758510718410799),(942,13892968602),(943,117657543163990),(944,3416427),(945,12215009414),(946,138548264091772),(947,40213568900832189987620438240622477344),(948,37783211930970660580843549),(949,123155101302880),(950,837755852756664378),(951,11806479189566281744401),(952,102814740168732),(953,1139536065151385753),(954,9335079445721964413122),(955,927827291655487521),(957,8265105214309727010905),(958,981902376309932127),(960,123709421101208),(961,9335137972723561955484),(962,125908712865887),(963,139102919409821),(964,1053955572166901857),(965,14765744323),(966,1090003058870198289),(967,16980418780),(968,9335079443522806939842),(969,123159665098841),(970,3416445),(971,113811198787734),(972,963869287847886934),(973,14315123807345938333762),(974,16980418748),(975,10336018579),(976,12550611091),(977,119861130412127),(978,102814740168794),(979,76472970792326687528386754),(980,8855491099955487432747),(981,16175136817),(982,10268844167),(983,1139536065151557826),(984,1035945575462789254),(985,8412728724089839616198),(986,8929260079443331440723),(987,138548934582331),(988,1035930179346415677),(989,1089973374874959933),(990,9298244509316563935374),(991,1612350795918393382),(992,129207784546474),(993,113259496652878),(994,8634085096041432768608),(995,1135030266030686301),(996,37783175123059703584325706),(997,127007485706375),(998,16174096433),(999,11585037196439035699226),(1000,94905289007684416478355482),(1001,16174678125),(1002,10067550355),(1003,15503843463),(1004,1695939),(1005,14698438810),(1006,1630433370859986986),(1007,125908444364895),(1008,423371354281492506),(1009,963883579753939039),(1010,8671001163215454716076),(1011,1135039612953886924),(1013,139104060383445),(1014,7342831510231565469872588713222172),(1015,1163287),(1016,2213875028714173235226),(1017,117661570195551),(1018,963883579619401744),(1019,963883581632667694),(1020,981902378793099359),(1021,30225580658760535538483206),(1022,837748151007264784),(1023,842258352066740240),(1024,3416435),(1025,16175169585),(1027,12282183827),(1028,14698340499),(1029,14698127502),(1030,1441220604195110944),(1031,1666400589322010674),(1032,15033319520),(1033,1049465171377447046),(1034,1135039061318303868),(1035,2028471242602572963435951522136070),(1036,10335936647),(1037,113259899388001),(1038,933974),(1039,1761394),(1041,1008926723457204320),(1042,129207314800838),(1043,1035947225669755014),(1044,1139544861244612796),(1045,76170370118752649863692320),(1046,436900847076180000),(1047,14430101639),(1048,927843787484307514),(1049,125903745851471),(1050,13893189767),(1051,103366643761309),(1052,16242229475),(1053,13892763783),(1054,129207314800775),(1055,1058466322848465038),(1056,129207314800782),(1057,423388948615282714),(1058,1008892086827352125),(1059,1139544862318485724),(1060,1135026963334570077),(1061,1139543212648317098),(1062,8265123232005697019962),(1063,1657386792527921199),(1064,8634067138824709456076),(1065,13356005721448725102666),(1066,8412728726838417309849),(1067,5111766427229971651132675009544218),(1068,522480785271013458),(1069,124806650757288),(1072,4612122919274195189789),(1073,11745304711),(1074,1080944183911129167),(1075,1053962173465329862),(1076,1008891537675518010),(1077,33853797224887238302990370),(1078,927843787484176442),(1079,927827292729384988),(1080,103366643826845),(1081,15100256345),(1082,1139543762470928564),(1083,2332724719933924086383570313297926),(1084,1612350795918622790),(1085,13893189777),(1086,8670987639222969712774),(1087,102816619552915),(1088,12282183833),(1089,111230510556028851861643312),(1091,1843413),(1092,76473450479740094625972418),(1094,1139543762471190745),(1095,981886983818403975),(1096,113812004118673),(1097,12282110087),(1098,8670996655219123085482),(1099,1080983771161567322),(1100,1035947225669820618),(1101,76171182131347190535807180),(1102,10067517575),(1103,1080977172750008378),(1104,12282085511),(1105,120406858768467),(1106,1139543212648267957),(1107,103366642786331),(1108,10335993871),(1110,12483747926),(1111,8634116677871190270156),(1112,123159866687693),(1113,1049461873044013268),(1114,139104396075184),(1115,990912328840200339),(1116,14429692051),(1117,96217066496016),(1118,1135030815786868892),(1119,981863890114265167),(1120,981897978128900186),(1121,1135040156668960784),(1122,1035927977571737699),(1123,113259899388017),(1124,1139513522210095274),(1125,8670987648019868377263),(1126,1657386792527913008),(1127,1657386792527913007),(1128,626470808782806145974608036021),(1129,990912328639144093),(1130,13355929156955920621615),(1131,1441214007192444960),(1132,123159664853081),(1133,100615112933462),(1135,12282183814),(1136,1053962173465305230),(1137,8486326528306989719699),(1138,15101288605),(1139,8412728729036769173657),(1141,131953610006631),(1142,13208386729564038815782),(1143,1135020365459718241),(1144,927827294809759772),(1145,1499287),(1146,1035907085978312783),(1148,623994928077041559123224412220),(1149,12282208403),(1150,100617260548135),(1151,11745280145),(1152,873798944769106062),(1153,564559297458000805908477755526),(1154,13355924648408021327914),(1155,12282126478),(1156,222109200908327),(1158,123709421060248),(1159,102266863099993),(1160,873801144329461894),(1161,13651113095330339184727),(1162,990912328102273181),(1163,132502896590993),(1164,1135030265761988697),(1166,1053921485226065999),(1167,1053955572166959210),(1169,122408351372412926619615298),(1171,106665245892765),(1172,1630397080600928330),(1174,123624471422195408778313760),(1175,8670987648569691291822),(1176,114861530230040104903606320),(1177,10537345171),(1178,747746615026334872448526532642),(1180,86321931640974),(1181,1058470171877425195),(1182,16980385949),(1183,986394982230376582),(1184,1085492869622939824),(1187,1711491561848463420),(1188,623994324019996171123087786118),(1190,788210208736026657),(1198,102816619405465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9404787970521 0xdcc1ba82f105b6 0x6e4416852706f2 0x122c008833b0e7e) (w 0x2403880490106 0x72415a4009810e 0x2624280088093 0x32430f88570ebd)) (q (w 0x20e004848b016a 0x20aa043c1a70c3d 0x240418087017e 0x147a041c083121e) (w 0x32c061876510c2 0x2404180cd121e 0x21e3c5887c8107 0x2406487670011))) (q (q (w 0x33400480c90a46 0x90411840958012 0xb843e185270646 0x141446d85750e7e) (w 0x243c038861f0a0e 0x1fb4000409f812a 0x63421280570e8e 0x1ec422e845711c2)) (q (w 0x17fa052c2311026 0x8e41c0837b0402 0x2302067c29d0022 0x67c0a9891702e6) (w 0x213405280cf0002 0x14d42b985270ec2 0x130439f8591105a 0x2fc24583c10022)))) (q (q (q (w 0x243c030808300e2 0x27e04a8009013e 0x1dc22d817d039d 0x1074111810500fa) (w 0x27c21c884b02ce 0x1c404188390012 0x40c0e74083812a 0x23cc3f0878b035a)) (q (w 0x147c41681f106f2 0x2405a80c30c1a 0x2406580950106 0x121404a890f0106) (w 0x20e07b859a8013 0x1f0a04ac0f50ee1 0x15d400687310632 0x141430f850701ee))) (q (q (w 0x17b204fc095121e 0x17e42ce8575009a 0x3d407b85f10bfe 0xcec03b80bf01da) (w 0x2544568009013e 0x27e24288df0012 0x237c06180f50a3d 0x26004809f1012)) (q (w 0x1fea04fc3d31209 0x13a40ee81450282 0x192c3f884f5035e 0x29607881f10322) (w 0x63409f87250c95 0x4ac02881890316 0x17b40f880a50fee 0x1a3433b86150d82))))) (q (q (q (q (w 0x3c00883bf0d6e 0x2d406188930fea 0xddc05380e9090a 0x97441c40a58c9a) (w 0x33e145883f0452 0x3fe18e831f0c05 0x20ea052c48b0149 0x29605287a30ff2)) (q (w 0x4061f281190fc9 0xe22052c48b0149 0x9d444c410380ae 0x20a2099c3370f92) (w 0x223408b816f08fe 0x15ac223413d872e 0xa041cb888d027a 0x32c45b413d8046))) (q (q (w 0x121409e83ca82df 0x4f601183970916 0x4f40b9c8090fc5 0x141a09ec48b014a) (w 0x142c29985050266 0x143c05288090eca 0xf2c2428839027a 0x3fc31241338046)) (q (w 0x109c24e840307a6 0x14cc282850708e2 0x20243b2850b0ebe 0x20e409e850f014a) (w 0x122c0998379090a 0x4ce052817281ff 0x4207fc48b01fe 0x2943af88070192)))) (q (q (q (w 0x3fe24580ff0696 0x4f62b883e70e59 0x1cb20b9c74f0045 0x2264145813d04e2) (w 0x5cc07f8023079e 0x794444823082e7 0x2941e7827f104e 0x1a4c3c280ff0046)) (q (w 0x1f9a0bec1730696 0x8c440987b10466 0xc4447d83b08317 0x8bc3be83cf0aa2) (w 0x3fc01180a50316 0x296245817302fa 0x122c05281330f45 0x33431a40a58912))) (q (q (w 0x4ce078859a81ff 0x1542054c0a91139 0x188c011834904a6 0x5f62b283cc82e7) (w 0x5cc3ef87a30fe6 0xcac3d941738046 0x5cc01183cf110e 0x16f20c5c0a50cd2)) (q (w 0x4344a441338266 0xd2c0528660834f 0x1f640be418b8316 0x5ce0c581730046) (w 0x5ce0b980a50cd1 0x17120c5c109034d 0x8c0b980a50ea6 0x179c3e886588047)))))) (q (q (q (q (q (w 0x10e41da40a58cda 0x69e01184c082e7 0xeda0dcc2a50519 0x3dc2d441c18c22) (w 0x3dc2da41c58d6a 0x796011860483bb 0x17420eec1dd0dd9 0x70437640838106)) (q (w 0x15120e0c0230d6a 0x6940c442018556 0x8e611983ae842f 0x16b2129c4390a89) (w 0xd1c3ba425d81e2 0xa0e011858c8503 0x14a2146c30f0d85 0x6ec1d9412f825e))) (q (q (w 0xa6601185928523 0x210a153c7770d69 0x1e7412942f38046 0xbde011832284a7) (w 0xd9a17dc0230791 0x8c1b2430d8046 0xc460118362861f 0xca218ec023064d)) (q (w 0x8c192431f8046 0xc9601183688647 0x1c8a159c0230565 0x8c41643278046) (w 0xcae01187688653 0x12ba198c0230af5 0x8c2c843358046 0xd2e011873e868f)))) (q (q (q (w 0x1a21acc0230b29 0x8c00040698046 0x93e011824e8003 0x21621b1c0230e65) (w 0x8c30943658046 0xda6011872a86cf 0x16021bac0230b05 0x8c3f043778046)) (q (w 0x95601182548713 0x6720d0c0230341 0x8c39a419d8046 0x70e01181c2875f) (w 0xe4a1dfc0230e8d 0x8c1ab43938046 0xf2601188f886af 0x14da1f3c02310c1))) (q (q (w 0x8c004440d8046 0x8e01180708013 0x952038c5270639 0x91c18f42558176) (w 0x4d600f8134887b 0xf3a223c35d0de1 0x7f42ff445188b2 0x11c1ae445f8e32)) (q (w 0x51c406871a808f 0x3a405f850688d7 0x16a24cc7ad08fb 0x12642dc40df81be) (w 0x177407a85ff01ee 0x24c04b8506893b 0x12762ee849d095b 0x1bc2257c2b50d81))))) (q (q (q (q (w 0x133e24e84c1879a 0x17fa26ec1a70afd 0x1ab438180f111ce 0x13a62dc849d0de2) (w 0x19c224cc4ad0931 0xcd4270817911fa 0x1f401d86550326 0x141c07680e911fe)) (q (w 0x13a627487ad095a 0x1d4c33884890a89 0x1c541e788550556 0x1ab424e86f109d2) (w 0x69c27a449d8e06 0x127624e84ce89d3 0x1772267c4510799 0x1343aa449d893a))) (q (q (w 0x1406135882489ef 0xc92287c2e105e5 0xa94147452385c2 0x14ae00289028a53) (w 0x3aa29bc2750a45 0xe94178455180a6 0x1596005800c8aab 0xc7a187c2e1061d)) (q (w 0x2ec3e7456b85c2 0x91612283ee8ae3 0xc7a2bcc50f0d81 0x137424f457b8a4e) (w 0x160632b834689bb 0x9d4186458385c2 0x1eb43d0875e8b1b 0xd622c8c5cd0022)))) (q (q (q (w 0x18b42f745938e92 0x16ac01280f10b9a 0x9636586930b22 0x13722c8c2c90d35) (w 0x4d40c24427884e 0x4c415d4135830e 0x2d4186413187fe 0x137613d859287ff)) (q (w 0x5e40bd81950ca5 0x108609f8420832b 0x15602b805501d9 0x2ec2c9c1f10385) (w 0x16ae3a287628b2b 0x171202ac05700aa 0x3b42d58603812e 0x181607883668b57))) (q (q (w 0x12c2d185e7031a 0x1443b180c90cb2 0x133c33746118b56 0x184432f865d059a) (w 0x16ac02585a300aa 0x91c038834a8b57 0x3a430d85c480e3 0xd2a2d5c5ab0c23)) (q (w 0x66c0f246138a4e 0xa8443185c48c2b 0x113a2d5c5ab0c22 0x1dc3b18021034a) (w 0x197c025861701da 0x11e42d5866500aa 0x16ac33280550cbe 0x15615080e88043))))))) (q (q (q (q (q (q (w 0x12d21bac47106e9 0x150a227c215032e 0xf3c15c82bb04d6 0x1c4c1c185fa8b57) (w 0xa8e15184328c23 0x22d20bac19302e9 0x496425812502ca 0x20da0b2c4e31169)) (q (w 0xd3c14244e3840a 0x8144384285869a 0x1aec20986b0869f 0x104e35986c10d7a) (w 0xc8a311c7c50dd5 0xa6429283291146 0x15ae123856a8647 0xa4a154c2a90071))) (q (q (w 0x1b7a149c397074a 0x11a417086e309b6 0x136e0a6841e88d3 0x1aca312c7d90d1d) (w 0x2402313c6770a42 0x1dd215ec057057a 0xf3c3a783cd04fe 0xcec17d427f8b86)) (q (w 0x18de02980ee8c6b 0x102a03cc07901dd 0x64c3d4440b87d2 0xe761ce82f08c8f) (w 0x1512224c5c30891 0x1f6412f45458b86 0x806119820084bf 0x21aa08ec11d0a55)))) (q (q (q (w 0x15c1b7452b87be 0x5760ae846a86df 0x3a2100c23b0401 0x63c295446b8186) (w 0x7d60fa863e8a57 0x16ba31fc03d0b6d 0x11a43da464b8322 0x15f2234c5811002)) (q (w 0x4ec22b457d8102 0x4ee3e0843b08b6 0xbaa21dc4450905 0x5ca036c06d0606) (w 0x7f434542eb8276 0xbda181c7b70bd2 0x134c2a44445848e 0x102c2114483849e))) (q (q (w 0x3c42d7440b883a 0xa0a20ec5e50be6 0x99c0af426f84de 0x99e12384f082bf) (w 0xea42fb85eb0ee9 0x15260f885ec89e3 0x70a2f2c1910c09 0x160c3884653828e)) (q (w 0x19ba26ec4dd0d9e 0x14541ac458391ae 0x9f408b80aa8caf 0x122c44c83ce8157) (w 0x5a410181e708da 0x45c43a80ab0912 0x21d213ec4410406 0x1ac2236c203022e))))) (q (q (q (q (w 0x21da2bcc6270af2 0x1be431587070242 0xedc18681790e22 0xb143ff819305e6) (w 0x429784e1059a 0xec05a834b066a 0x143c37042c581da 0x15e416286d10e2a)) (q (w 0x122c0e681cb030a 0x78c0dc837903a2 0x178c17f81e7016a 0x80c236816d02d2) (w 0x110405583970742 0x229c2c040ab84fa 0x2aa0b4c2e10a1e 0x121410181bf0912))) (q (q (w 0x56c03181b28157 0x18e26480db01b2 0xca447883811181 0x89c111842281b3) (w 0x2e20a6c14d01b7 0xa7c20a40b990aa 0x3d42e8415b852e 0x2314336416d8b7a)) (q (w 0x155c280823e8373 0x218c04981048397 0x6aa0e6c8ff122e 0x5ca0b2c8b502ca) (w 0x13fa0b9c4390ad2 0xb7c48280350496 0xacc0ad826305ce 0x9ec1dd83d3076e)))) (q (q (q (w 0x14bc1ac85530a2a 0x206440540358696 0x1f4c25c415b8186 0x29c31b41ab831a) (w 0x4f609e82b88407 0x1b6438089130d91 0xd1a125c3e307ba 0x1214046427d88d2)) (q (w 0x1dc190408d839e 0xab442a407b80f6 0x1062156c3cf079a 0x2ec29142c58562) (w 0x66c2da42df84f6 0xbce02888a085cf 0xbfe3d087ad0a0d 0x5f2190c3b90a0d))) (q (q (w 0xccc190417d8ea6 0x64c4a0871487bb 0x19543568703031a 0x1ab4381877287c7) (w 0x25742ff44238bba 0x1c6440681fd0d12 0x19c41f182830846 0x12740d384f50bba)) (q (w 0x91c19d831c87c7 0x22d41e381648883 0x5ac0df43c78872 0x12b423e416582ca) (w 0x11a624c85dc82d7 0xc862ee87ad0641 0x17fc06084ad01d1 0x17740f981fd0d12)))))) (q (q (q (q (q (w 0x11f624e828308db 0x12662dc81910505 0x11b424e865508d2 0x126619084988993) (w 0x13fe236849d0caa 0xd2c1f384c702bd 0x1a2405d8501871a 0x11f40c885b905fe)) (q (w 0x13242ff84ff0dc6 0x1c04355863308da 0xf8c24e86f10caa 0x15c4344446d8bba) (w 0x11a425982ff0bfe 0x22d42dc8711066a 0x1c642ee818d0322 0xe4c38a86e308da))) (q (q (w 0x12741418655093a 0x11f624e86550932 0x1bc419083dd06b9 0x22a2190c5dd07c6) (w 0x79c09f8177095a 0x138423e81ed0bba 0x16321aec655066a 0x141c2ff88350702)) (q (w 0xd7405a80c90182 0x14bc37183e30de2 0x141a190c3210696 0x1d2c01d83331272) (w 0x177419086890f76 0xcd4270871108fa 0xbfc3dd43218caa 0xbfe23e85dd08d2)))) (q (q (q (w 0xd7617f83e3088d 0xbfc2dc81910641 0x1e32190c35d0caa 0xbfc2dc832102ca) (w 0xf8c378846d0e32 0xc8614f843485ff 0x5ae17f886302d5 0x19c21aec4ad0bb9)) (q (w 0x5ac2ee43dd8912 0xf8e19d881c82d7 0x14ec0f389290e21 0x126c48a80c704ea) (w 0x9dc19486e306f2 0x20342ff868907c6 0x13d417f871903fa 0x7b41ac8553034e))) (q (q (w 0x137221ac49d0506 0x1b8c46586c102c6 0x8f4326846f035a 0x122c27784a9039e) (w 0x19c424480090256 0x18cc06981ff02b2 0xa0c0f682ff0e02 0x10d40e88497093a)) (q (w 0x90c38541ff86ba 0x12dc24485030ade 0x1aac31986710216 0x7e414c85770e02) (w 0xa0c0ff85ff070e 0xa741bc8435092e 0x15f20ffc49d0652 0x2340e78113022e))))) (q (q (q (q (w 0x276001809d0256 0xa0c0ff816b0f75 0x1c2a089c3e3093a 0x47c12083fd0f7e) (w 0x16e4027856d0576 0xbfc16482d70d82 0x7c0048134809f 0xb1436041358306)) (q (w 0x4d40c382bb027e 0xfe41fd870b07e6 0xd642a982ff0272 0x1174200845b084a) (w 0xa64275804f0e2a 0x90415884ae826b 0xf74385413984ea 0x106409c83f302d7))) (q (q (w 0xbfc09a8185027e 0x116c21283590aa6 0x117420088b50e22 0xa64275804f0e2a) (w 0x11a027c113031a 0xfb433880090c9a 0x13c08f818902d6 0x11e089818d05fe)) (q (w 0xca2027c04b05fd 0x42c4918503067e 0x4d60cb82d505a2 0x19c4095812d0011) (w 0xbfc0c6804f0312 0x11c38c81350b72 0x1aac380849d0226 0xf3c37840478c66)))) (q (q (q (w 0x22241e7404f808e 0xe8c22f41138aaa 0x1bc435687030eea 0x21542ee4135808e) (w 0x11c37886ad0e06 0x11c21186f08273 0x165403181da82d7 0x1c0434487bb0176)) (q (w 0x17fc19a84b3093a 0x60e02384c080c7 0xa0c09c82330269 0x60c22c818d093a) (w 0x136c38841858d5a 0x4d437184d500c6 0xe9c1ca82ab0afe 0x1c5409c81a70466))) (q (q (w 0xbfc0c18379030a 0xf7441c80470de2 0x11e027816b0e32 0x12fa027c4b90e95) (w 0xdda031c0d701aa 0x11c421340d583ee 0x4d60c8859a81af 0x4e60f6820f1105)) (q (w 0xd520b5c19b0b35 0x60e21c84770fd6 0x6161db852d068d 0xde41d485bd0176) (w 0x1d3c2ec85cf079a 0x176c2e582570306 0x61e05f81048307 0x76e1bd837d0f35)))))))) (q (q (q (q (q (q (q (w 0xb840fbc481008d 0x8f647d85c083ff 0x5b404185c51126 0xc7c17085ce82db) (w 0x95e230848c8487 0x8a2162c3970f15 0x18fc35f42d182e2 0xbd617a804685ff)) (q (w 0x11a18fc485008d 0x6ec023435587ae 0xd7623083da8377 0xbf20dec4610379) (w 0x118441c42fd88c2 0xe8e230847e872b 0xf620e3c461038d 0x118429843a788c2))) (q (q (w 0xa26230828887af 0xbc21ecc4611119 0x118446142f188c2 0x6fe23081be87b7) (w 0xf221eec4610e09 0x118446843c988c2 0x59e230816687c7 0x33a1cec4610739)) (q (w 0xa4402340cf88c2 0x2de23080b6808f 0x11d2148c4610825 0x118414243f388c2) (w 0x5962308164850b 0x92a13ec46104f9 0x1184089424b88c2 0xfe63a086868227)))) (q (q (q (w 0x3a402680bf0839 0xb0c1de43fb81da 0xff61c18184877b 0x82209c48b0ec5) (w 0x110c23d44238916 0x109e08d84ab0952 0x23b221ac4e10669 0xb4c19644438806)) (q (w 0x111e1bc8328865b 0x1eb402ac61b00a9 0xd2c29783bc88b3 0x199419b8446877b) (w 0x3d432e86690502 0x197433482810cca 0x111e0fe83768503 0x179c1bc82810ce6))) (q (q (w 0x17141a486648503 0x117e2f3833707ce 0x1712230c2810799 0x11a632e8669068a) (w 0xe4c2ae846f0271 0xbc433781a706d2 0x3d422f867308d2 0x121c33584610cca)) (q (w 0xcdc14084230002 0x8cc17641398bce 0xa061c680d48467 0xbb6428830b074d) (w 0x1254131846305ed 0x117425b84010716 0x106420a818d02ae 0x1e9c0f68275042a))))) (q (q (q (q (w 0x8d4189830b0952 0xd2c29381a70ae6 0xde419b83590aa6 0x105409881b8846b) (w 0x22cc13a826b0b2e 0xbb411a83d7047e 0xcd41ac84fb0aa6 0x144c212866d06ba)) (q (w 0x181c33388b107b2 0x198432e86690cb6 0x198c1bc83c10272 0x4c633785e70702) (w 0xcb425b81f90505 0x199c09882d30716 0x179c1c3865b0c0e 0x1eb41dc87628263))) (q (q (w 0x4c407985c50b46 0x3ce2f383810cc6 0xcdc07980f50651 0x19a43b940f38bce) (w 0x171407986650cba 0x179c0fe894681e7 0x3cc33981a70afe 0x7b407f86628263)) (q (w 0x18c1bb850f0cb2 0x19741f3838d0502 0x69c2bf85e7066e 0x4e433080f30ce6) (w 0x3cc098866481e7 0x1974334839a81e7 0x184c09b413181e6 0x4c609885c4826f)))) (q (q (q (w 0xd440428273015d 0x23c469830b05fa 0xcdc194832306f2 0x3cc06381310cca) (w 0x121c00840c78cc2 0x1424182824f0273 0x7bc26584b70a1a 0xb24229866b042a)) (q (w 0x181c333866f06d2 0x69c27a86590cb6 0xca414e834b0a4e 0x9a419b81310cca) (w 0x24b428441f98922 0x199211ac2d3065a 0x197433480f50ee6 0x1992139c5c504d7))) (q (q (w 0x9cc2f383a901ee 0x192402280de8503 0x39e30d80e681bf 0xeac01680df00a9) (w 0xa042d186690cba 0xb62e282730bce 0x171422c826b0bcd 0x37e07b855e80ab)) (q (w 0xb602a85a3005a 0x196405284210385 0x221c33240558ce6 0x152052c5e701ea) (w 0x12cc31d80b50b12 0x2b419a88ff01d2 0xec41e782a50556 0xf340fe8027014a)))))) (q (q (q (q (q (w 0x197407a866502fa 0x171433480f10b46 0xb601686730bce 0x186c3b187d5015d) (w 0x3c42d185c5008a 0x16a02ac02d0bce 0x168c0168055055a 0x3d407886650b8a)) (q (w 0xb632e86690bce 0x39a02ac61b015d 0xb402d805501ba 0x296022876280b7) (w 0xb402d8055010a 0x294150879e80ab 0x16e02a8027005a 0x9c01682a101d5))) (q (q (w 0x168a013c05b00aa 0x1d8a02ac02701be 0xdb401689330666 0xb402a88e70cca) (w 0x9c2d186690cba 0x4c41e740278b8a 0x197431685c4805b 0x8240df40558cd2)) (q (w 0x1c078856480b7 0x2161d2823f09e2 0x2962f480f50cf9 0x9a056c3a902d9) (w 0x2d428740dd8916 0x9c44985c1100e 0xf3c1a18133004a 0xe5c1d285d50b9e)))) (q (q (q (w 0x2b41bc85c902da 0x161c0788678815b 0x2163a9808481bf 0xe8405680df022a) (w 0x46c04240df883a 0x10741d080ad01be 0x37c08c808481bf 0x21620e83a1015a)) (q (w 0x37e37580f50bf1 0xd92073c54d080d 0x912104c2dd0612 0x7d40d8424584d2) (w 0x119c24a82e50c52 0x140c23884e506ca 0x6e410482450722 0x196c30386670cd6))) (q (q (w 0xca414e80f301a6 0x4c43328337004e 0xa642b384eb0aee 0x6c633683470f2a) (w 0x1534203854f01ad 0x11c424a82690a06 0x196c3038667070a 0xa740988665066e)) (q (w 0x916170824e83eb 0xfb432f88af0cc2 0x11c4073424f86b6 0x39e32d86671246) (w 0xc241828483080d 0x1e6c269824e84d7 0x121c330826b0722 0xa642bb8525053a))))) (q (q (q (q (w 0xcdc24b88890652 0x9c32d866707da 0x3cc06986690cba 0x93e22681310cca) (w 0xca414c857701cd 0xcdc226824f0ce6 0x4c4332802707da 0x72c0fa866c81cf)) (q (w 0x19741f682770cc6 0x9c194865f0cd2 0x15dc0988665066e 0x7e424a424f8532) (w 0x198c1c880c70612 0x15dc069865b0cce 0xd4c169829d0532 0x1994337832901e6))) (q (q (w 0x31e19b80270262 0x31c0ed84d30489 0xca432d86670cc2 0x9c16982990a4a) (w 0x4c4332866f066e 0x31c12c82f8818f 0xfb416b85a3049e 0x19bc32f81310cca)) (q (w 0x81c1f18662818f 0x6a4330818104a2 0x98c02d85a3090e 0x19cc073826105aa) (w 0xa6412780c70a4a 0x1994079865d066e 0x2041d1405b8262 0x3cc204834f0952)))) (q (q (q (w 0x2061bc81310cca 0x50c0d780bd03bd 0x140c262810b0122 0x54131866d03b6) (w 0x19bc09b82511112 0x17141a282350cc2 0x197432d86070cce 0x14941be837b0cd2)) (q (w 0x13d41a384ed0532 0x19cc0408659034e 0x4c4332832904ee 0x563318027066e) (w 0xabc02d81cb0361 0x541ad86690cba 0xb2c22c85a280b7 0xd14330805b0cbe))) (q (q (w 0x4c433286690cba 0x56c209405b81e6 0x3cc02d83531172 0x3ca00ac0150262) (w 0x54098823308b2 0xb5c178866e80b7 0x4c4332805b0b46 0x19cc00a80f3075a)) (q (w 0xba41e981f480b7 0x1254134822b0a3a 0x196c14a86670aee 0xca41c282990ace) (w 0xcdc332827708e2 0x54458831b004e 0x13f447540818262 0xf44040866d07aa))))))) (q (q (q (q (q (q (w 0x8ac29e851d05d2 0x159c24a82691246 0xa6433183850aee 0x11c418d82770652) (w 0x196c33383371162 0xa540988665004e 0x3ba00ac05b002a 0x25343b5405b8542)) (q (w 0xb841dd408180a2 0x3407b876a817b 0x14cc13d87c2818f 0x122401040d38a46) (w 0x15ec1a540e78002 0x4c616685a681e7 0x1e3a0adc383061d 0x1a7c07f41af872e))) (q (q (w 0xe642fb80d50d02 0x3fe1bc837703da 0x5a440781d50d01 0x3fc36d82e10a1e) (w 0xddc14c81ed0ace 0x46408a863907ba 0x60207fc3790236 0x5a608d81150232)) (q (w 0x3fe07f81b1863e 0x1b2c0eac48b0cd1 0x3fe1e680ff03bf 0xde41dd82e103bd) (w 0x3fc0d786db0f1e 0x90443341df8df6 0x121c37b83d310f2 0x8ec08c81150236)))) (q (q (q (w 0x170c37f829909d6 0x6bc37d81df0d72 0x66c10a41f581fe 0x9d443d85b1010a) (w 0x7d43cc82e10622 0xcd41a384fb0a5a 0x77c35c85c30dfe 0xea408c81150236)) (q (w 0xfa41f584a703da 0x6bc36d878f06f2 0x22040c041df81fe 0x7840008393015a) (w 0x95437f868109b6 0x107c13a813f0b86 0xf9408d81df0816 0x8dc2788119022a))) (q (q (w 0xfa41f584a703da 0x6bc36d878f06f2 0xca207fc1b101fe 0x1d7408041af8ef6) (w 0xfa411d83e5076a 0x82c070875c8203 0xfac25381190236 0x20ca0efc78f07d2)) (q (w 0x1ba40ef86b90c2e 0x46c10580e101fe 0xfa41f584a70232 0x64c2b141df8f1e) (w 0x3ac01d874b031a 0xcd427081df0002 0x3841cf81010df6 0x46408d86810416))))) (q (q (q (q (w 0x1e3c1f483eb094e 0x5a424581ae81c3 0x17dc07a878f06f2 0xfa41f584a7040a) (w 0x45407080ff0dd2 0x1b6a070c1190236 0xb2435c889b0c8a 0x8ec1f2840b04ea)) (q (w 0x38431c80ff0dd2 0x1bfc08c81150236 0xb2412f86b88203 0x1bec1e9885304ea) (w 0x1ba411b86ff0202 0x1e6437b863901fe 0x46c07083470ec2 0x602070c119022a))) (q (q (w 0x46c2e180e10912 0x7540d881150232 0x8fa07fc13b01c3 0x3843b9410181c2) (w 0x4660708790822b 0x1208dc0e110a9 0x3841d5400581c2 0x5a607088948277)) (q (w 0x6d20d7c0e10a85 0x3840a741b181c2 0x6d6070862c829f 0xa1208ec0e10239) (w 0x38405c41d581c2 0x77e07082ea8173 0x5f20fac0e10b55 0x3840e5417d81c2)))) (q (q (q (w 0x7e607087ae8397 0x44a04ec0e10139 0xcec34c40e181c2 0x1a4417b8337079e) (w 0x8641a58527090e 0x195c1594113843a 0x82e1aa892e840b 0xf2a115c31f0cb5)) (q (w 0x196a119c39708ee 0x123c38f42358916 0xa6429384eb05ee 0x8d4348834b06ca) (w 0x87c10c81130d42 0x1582089c22b043a 0xdac255421986d6 0x5840c9806a843b))) (q (q (w 0xca41c0889680d7 0x69c27a858282c3 0x10401f84b0843f 0x1014132403f8226) (w 0x5ce0b988a48083 0xc441928031102d 0xcf419c821b0a2e 0x77a018c11305c2)) (q (w 0x6c4464417382e6 0x10d43a54005800a 0x176a0efc70f0363 0x1224011421b8772) (w 0x122c28786d08457 0x2d410d86e1063e 0x8ac377859f0f3e 0x86e2ed866f0006)))))) (q (q (q (q (q (w 0x156a0fac1f50799 0x44c28142358226 0x8ee089879a846f 0x134211fc1130a11) (w 0x44c258424f8226 0xde089803684ab 0x18a212cc1130c9d 0x44c491425f8226)) (q (w 0x9a6089838a84cb 0xd5a0fdc11303f5 0x44c0af426b8226 0xd6089803482bf) (w 0x76a139c1130a01 0xb1405c41138226 0x4241f880868173 0xbd41b9408780fe))) (q (q (w 0x64401e817683b7 0xa161cb88a48503 0x136214ac0ad0799 0x12d2150c1230996) (w 0xa2c043425584aa 0x8a40aa42ad907a 0x8a6244865c82ab 0x15aa16ac4890ec5)) (q (w 0x1342d342dd8fde 0xadc01d81770322 0xade000835909be 0x64c127851905b1) (w 0x145c1408177052e 0x15d426f8339067a 0x187c3af8359048e 0x13cc1e085210826)))) (q (q (q (w 0x1daa127c223044a 0x1f0c12782978012 0x88c0aa8763056e 0xb5428280010212) (w 0x3ca127c13f020a 0x1d7c12382e10fde 0xec29084130c3e 0x55415b87c3049e)) (q (w 0x88c1128109027e 0x55616a8505020a 0x554127c31f0ec5 0xade3a8886482ab) (w 0x169a16cc6250209 0x110404782cb11fe 0xd2c2938155020a 0x1d7c16a850505b2))) (q (q (w 0xb743af42e5903e 0xd2c293803b0916 0x141416c824f0ec6 0xa0a127c61f05aa) (w 0x147a139c1fd04e6 0x1f6c05a80c30b26 0x894290860d027e 0x41412782dd8446)) (q (w 0xb7616e8104849f 0x1d7a102c2470409 0x141413d82050846 0x14cc12782d905aa) (w 0x187c0aa8105029a 0x42415b414d85ba 0xb2c2d342b78446 0x7cc0e180b50c2e))))) (q (q (q (q (w 0x27c35282b70eca 0x18341ac855305ca 0x141416c813f029a 0x55416e861f05aa) (w 0xd8407942b7820a 0x104c3af8247040a 0x70c05a80e9011e 0x1aba079c50503e6)) (q (w 0x165428f80f3127a 0xadc34d814d0c1a 0xb6412782dd0c3e 0x3ce09f810505aa) (w 0x4ec213414d8016 0x6c433e413b840e 0x3dc37541b18dda 0xfec06340f78b66))) (q (q (w 0x93e48b8000840f 0x127a15bc21b0a15 0x216ac47103e6 0x22e43b141a5834a) (w 0x14ca16ec48b0152 0x14ca172c0e90126 0x17ec3d682e5017e 0xf042ec81dd01ea)) (q (w 0x3d61c08328817f 0x12520eec1ef1269 0x134c08942e58a56 0x149c1288263048a) (w 0x8ea122c34b0652 0xe1416180690a36 0xa641948525053a 0x8ee2ba88be80d3)))) (q (q (q (w 0xcaa031c06302b5 0x199c135415b85c2 0xb5c2d142638cd6 0x197c333806884d7) (w 0x5ec323817880d3 0x53e21c814e82f7 0xba6266856110b5 0x1252175c6af0369)) (q (w 0x634200880d0e4e 0xbb6238845b08ae 0x15dc40687cd0929 0x127c2c5858509f6) (w 0x11c40f982ed084a 0x10e4174816685db 0xbd619d813885d3 0xbf6085837b046d))) (q (q (w 0xc261ef83e108a9 0xab2185c1e50ce5 0x98420343118232 0x604237854b0276) (w 0x6fc25484cb0bce 0x11340f681ef03e2 0x18ba09dc60709f2 0x1b0a07dc0fb02ea)) (q (w 0x84406b41758342 0x60634286870d16 0x148a0dfc1c10dad 0x420e0c6d70c12) (w 0x73c245811f07ea 0xcfc1a081fa8423 0x69c2bf837f04ee 0x50c216841683f7))))))))) (q (q (q (q (q (q (q (q (w 0x124c00980708287 0x91c1b183ef0246 0x58c190407187a6 0x175c091c20f119a) (w 0x9862ed85d30b7e 0xfe42f085f50245 0xa143c182528627 0x8d445642338466)) (q (w 0x196421784310216 0x1a1c1b484030662 0x11c433f860b0d06 0xa160918392846b) (w 0x10e43a6826d0a89 0x4f63de813c84db 0xa2c21c80490621 0x4419d84448093))) (q (q (w 0xe7c06281db05b6 0x76e13d8204818b 0x1a2a175c2eb0bbd 0xc4633a85c7022a) (w 0x112205fc0bf0dd9 0x18d409c427184e2 0x3a209cc34b0a72 0x11c40fd407b80f6)) (q (w 0x1c07980da83f7 0xab43e340db8016 0xd2c29c82fb06f2 0x4431818a855b) (w 0x4c4347431b8772 0xc860c684ce8263 0x2095c12b0001 0x5c402c405180a2)))) (q (q (q (w 0x6260c4800080b3 0x5420d1c1a30001 0x4b4000415182e2 0x12e0258000825b) (w 0x202bc0570001 0x190c000417f82fe 0xc9643180008647 0x20cfc19f0001)) (q (w 0x22ec000432b9196 0xce64808000865b 0x219ec17111c5 0xdbc000434191fe) (w 0xa1e0b882868687 0x24ba0b3c17102cd 0x49c000434582e2 0x33e0b880ce824f))) (q (q (w 0x4920dbc171036d 0x21fc000412582e2 0xd460b883b2869f 0x2023c171008d) (w 0x185c000412f825e 0x47608e800086a7 0x2010c0210001 0x5c413742bd857a)) (q (w 0xd5e0b883c684df 0x20b2c17102c9 0x85c00041cd839a 0x27604e8000842f) (w 0x2081c1030001 0x204000435d8846 0x5560b881548103 0x82a000c2f30001))))) (q (q (q (q (w 0x5c4174420b82e2 0x536003814c82e3 0x204a012c0dd0049 0x141200dc05f0036) (w 0x1eb40c5405f9266 0x20419142e98772 0x9b613682ba8103 0x72c1d842f3809a)) (q (w 0xf3c1e688870402 0xf340d284508397 0xd8619081e48403 0xc0a1b1c0b50895) (w 0x17a1b2c283036a 0x24cc3b2405f864a 0x7340b64369864a 0x3c42dd436d883a))) (q (q (w 0x9742f8436f8c02 0x33e02980ce84bb 0x16ca0bac1750d7d 0xa0a1b9c70d0c2a) (w 0x3f407d437b8336 0x16d407885fa81f7 0xdf649e813281fb 0xda41b7437f822a)) (q (w 0x117400d82f886d3 0x21604283cc8037 0x6a1c2c32106cd 0xda42ef401b809a) (w 0xaf402b80ec86d3 0xc7c01040578042 0x1c4c17381e4857b 0x69c2ae812285cf)))) (q (q (q (w 0x19bc33581a1043e 0x19643038667004e 0xa121c3c41100ae 0x1414285838b8342) (w 0x3ec0d3855d0c1a 0x241c02b833509c2 0xe541a2848b0496 0x10441c382990ace)) (q (w 0xe361c388a100ae 0x86c03e88cf0161 0x36c20f8107084a 0x47c1ca88f3039e) (w 0x13840bb813f02f2 0x2c6030825880fb 0x14c02684b900f9 0xcd42ae838d0076))) (q (q (w 0xc7c02b8387034e 0x36c0c5407d870e 0xb4208fc0d1127a 0x9447d825d0a6e) (w 0x81c05a811f072a 0x23cc18c883b01d2 0xd2c2978395068a 0xc7c03e838700ae)) (q (w 0x674131407d870e 0x8fc021833f0066 0x130c33282d305ae 0x42c08a874b0852) (w 0x1574270884f096e 0x4840f786730b8a 0xebc0d383350806 0x19b410f81a10326)))))) (q (q (q (q (q (w 0x9c33787390cd6 0x196430386670cba 0xce03e8057055e 0x1a14387838b0e0d) (w 0x3ec0d3855d0df2 0x1502021c33509c2 0x42e01980ed0142 0x19fc34180b10c19)) (q (w 0x10c0ac874b0292 0x65425c817704de 0x1f4085803b009a 0x10e02b833509c2) (w 0x10e021864d0065 0x13e01d804d009d 0x2c607680a10a65 0x13407e88fb0a65))) (q (q (w 0x23ec2f440b18162 0x13c2d2860d01e2 0x1384058810b009a 0x1f40198043066a) (w 0xce019864d00ae 0x9d420c84250a89 0x57c17d4043906a 0x7c41df83810176)) (q (w 0x13e1a58539098e 0x9dc03ec26d0ce5 0x13c2f3805b0136 0x199c30386590066) (w 0x1f2058c8410cc6 0xcc058866506c2 0x10da03ec65d0cb2 0x179c0f8865306c6)))) (q (q (q (w 0x69c27a865900b6 0xc743ac405b80ae 0x26c15d82410b8a 0x26e047834b0a4e) (w 0x16c04d81f50cc9 0x96202dc07d0cda 0x1840bb8179028a 0x10dc3b1819103de)) (q (w 0x16c01d804d0b46 0x69c19a84f509c2 0x15c33586670cb2 0xc2c0c6801a80b7) (w 0x19ca00dc2f305ba 0x10dc3b781ed04a6 0x1e4c156407d8b46 0x6e17983c10036))) (q (q (w 0x19cc00d83610cc9 0x197403e82f304b6 0x6e04481a709ea 0x6c39c80430cd9) (w 0xd1c02d87610112 0x6e01980570cb2 0x1ff40c883650b8d 0x9fc30680a101da)) (q (w 0xabc33a80090cfa 0x10e00d803300ae 0xb541bb818f0545 0x16e37981f3101a) (w 0x1044226839502ce 0x15c18f807d8c42 0x240d3857f09ea 0x7d400d80430066))))) (q (q (q (q (w 0x26e004801a8113 0x1dbc37984ef0249 0x6d411e40b18b5e 0x189413f81cb01fb) (w 0x13404d80b1055e 0x69c27a80430112 0x22602b801b0066 0xae413a819d063d)) (q (w 0x26e37686eb028e 0x122c41382930795 0x26c09e82b90576 0x22402180090066) (w 0x6c204dc0570036 0xd2441340b18c96 0x6640be83cf0462 0xec02680b10c4a))) (q (q (w 0x138402180090136 0x6c01982af066a 0x6c32680570112 0x1dac05083fa8037) (w 0x8f40e540438c9a 0xf3c13f822f0236 0x193400480430c4a 0x9c06e8033055e)) (q (w 0x9c40d740898036 0xf3c13f83cd1132 0x193400480430c4a 0x6c06e80270112) (w 0x57200dc2af0066 0x119c248884f053e 0x74c29f855907aa 0x13842b38935096e)))) (q (q (q (w 0xa640f784f50aba 0x64c1c981a7066a 0x10e0f9840c8067 0xcd41c984e103b9) (w 0xcc32c40898326 0xbf204dc6670c0e 0xb4c09c8141053a 0x26c10586630112)) (q (w 0x181c32c841107da 0x19bc33280570cce 0x122400d409b8036 0x10a04dc09b0217) (w 0x124043867306f2 0x196402b80cf0516 0x10e00d82f50cba 0x7b4232858f086d))) (q (q (w 0x53c1e8846f0352 0x179c092884702e2 0xb841c0867306f2 0x10c3318277006e) (w 0x15c15784870022 0x1974303841107da 0x38a01bc01b05ea 0xdc1aa820b024a)) (q (w 0x199400d82f500ae 0xde00d84890136 0x5bc03f87dd038d 0xbb433186730ec6) (w 0xde43b082450fae 0x4e41a380110cde 0xfb415784870112 0xbd433386070cb2))))))) (q (q (q (q (q (q (w 0x6c0fb80570036 0x15c33287390cda 0x19ba01bc10b006e 0x179c0f88393070a) (w 0x15c32c865d00aa 0xde00d8489006e 0x2202021c3210505 0x9c2e380a50eda)) (q (w 0x1fe244802680af 0xe4a00dc01b006e 0xde02a85e703e2 0x21e47d81a10ec9) (w 0xde32c80370cdd 0x172a044c01b087d 0x122401186410f5a 0x22616480890036))) (q (q (w 0x142c32087ad0bb5 0x22600d80890436 0xd0204dc01b0855 0x16bc2e880a58132) (w 0x33e35a8665059a 0x38e044801b0dde 0xca085c7ad0c81 0x174404c80170246)) (q (w 0x64c31086e70cca 0x69c2ae83350342 0x22433e86ef0726 0xc7c04d403381c6) (w 0x6c32040898066 0x33e00d80ce8137 0xce01980891021 0x48c1414089805a)))) (q (q (q (w 0x6c44f40e383ca 0x2e605c88c68237 0xc6c181816b0505 0xa2447280b901b6) (w 0x6c044848b0066 0x1b0c32883308173 0x151c20182670146 0x1d3c1b982e706b2)) (q (w 0x6c019811b0172 0x28e044848b0022 0x28c1a080a50a21 0x122c04440a38112) (w 0x46e00d88308173 0x100c39084bb01c5 0x32071c3590a8e 0x1efc009803100c2))) (q (q (w 0x16b4123856b0aea 0x4071819b0b52 0xd2c29785270822 0xd642a384030e42) (w 0x58c12682a0801b 0x110c466828310f2 0x16a435e819b07a6 0x100c39084bb0036)) (q (w 0x2472009c3590a8e 0x6c006801304ce 0x361a083590a8e 0xa0c3dc805f0bad) (w 0x46c00685b30336 0x91c2eb400d8682 0x264009c2430b96 0x44125800d011e))))) (q (q (q (q (w 0xa6429385670172 0x22400d80a30696 0x86c000850a801b 0xdea006c00d0112) (w 0xc600d85a90a92 0xdc006c00d0579 0xdc019405f8066 0x2261338312806f)) (q (w 0x19dc0ba893d0a91 0xcc00683930036 0xcc11a83108147 0x21c08a85c08173) (w 0x1ee2043c89311f6 0x6840f880870112 0x122c00880a30172 0xcc006805f0726))) (q (q (w 0xadc1ac85470976 0x17c18f805f1126 0x6c49e881480bf 0x21e019800d0342) (w 0x21c2ce82cd0061 0x341c9811b03e2 0x12ec49e83128063 0x9bc30284110e2e)) (q (w 0xbfc0ef81e506b2 0xc434387090b6e 0x6c019805f0972 0x24f42f54031801a) (w 0x684357839303e2 0x3401886750d52 0x1dc191400d8066 0xd041a9804b025e)))) (q (q (q (w 0xa0c0c6819b0b46 0x19bc02a85e703e2 0x122400680330cb2 0x342448037001a) (w 0x3a2006c00d0452 0x18c40aa8111067a 0x233c212841f050e 0x9c1ca81a70aba)) (q (w 0x8c067831f0dd6 0xc600680271126 0x64c00b809902d9 0x15c05f80cf066a) (w 0x26c44980310046 0xd02011c00d004e 0x34013804b0672 0xce08a82948063))) (q (q (w 0x5dc09f82e90b41 0xa3a01bc2ef0076 0x1e04168818b1012 0x3401380dd0036) (w 0xd6426f8033006e 0x9c449801b072a 0xc40118193001a 0xde0068027063e)) (q (w 0x952019c0330019 0x4840a0814500c2 0x1c1c0bd81770a66 0x26417780170076) (w 0x15e07d800d004e 0x2d432981f30ec9 0x1d2c050803b01d6 0x60402b85d9002e)))))) (q (q (q (q (q (w 0x12ec26f83090066 0x9c4498359066a 0xc40118193001a 0x34013831f006e) (w 0x2d449d81c28063 0xda40f988810636 0x23ec0c5403386fe 0x46c1bf80330266)) (q (w 0xc4011801b072a 0xc7c00680270002 0x212019c00d004e 0x35c48f4037927a) (w 0x46c01b836903e6 0xcc18f800d0036 0xc4011800d004e 0x168438e82d08067))) (q (q (w 0xbbc01d8177027e 0x34013801b1102 0xd6426f88c70972 0xcc018801b072a) (w 0xc7c01340378046 0xde006803700af 0x17e04c8017123d 0xdf42ef81f301ad)) (q (w 0xcd408d805f0bb2 0x12e4006801b004e 0xc40198037063e 0x122400680270046) (w 0x142a011c00d004e 0x34013821b1126 0x64045808c8063 0x3c42fe850b003e)))) (q (q (q (w 0x176c2db809905de 0x34013821b0062 0x164435440238046 0x5c0b486a48063) (w 0x2940c9846b066a 0x1aa433a814d0132 0x3401380230036 0x8c003800b0b82)) (q (w 0x1e5421289308067 0xd641a387370976 0xb140a586af0d4a 0x7c405a80d10076) (w 0x29444082ef0326 0x1aa401985c90bd6 0x6c34780310016 0x3401380230cea))) (q (q (w 0x30c1cc8370801b 0x6c00681308063 0x139a006c0230d52 0x7940f984bf04ca) (w 0xce25b82688047 0x5cc18181c30b8d 0x75c07780b50196 0xe5400d863101e6)) (q (w 0x1714095824f027e 0x6940258189039a 0x67c0a94037801a 0x61c1a9405f801a) (w 0x624095893e80c3 0x1de006804b034a 0xc0c03b80090791 0x4ac01b805f00c2))))) (q (q (q (q (w 0x7340d281890b8a 0xde006824f0096 0x3ba02fc01b060d 0x18c40d1811d0432) (w 0x1d4442588b502fe 0x6c0cf843902e6 0x10cc24f4061801a 0x3541c78471032e)) (q (w 0x17cc37985af042a 0x15fc18b867d0c42 0x6c0d384f50a6a 0x1de181800d089a) (w 0x264245846b0022 0xc9447d8296810b 0x21c03b88ac810f 0x206c2e8407780be))) (q (q (w 0x18403b80898036 0xdc02f83950822 0x241bc809c80c3 0x1de0d385350c6a) (w 0x7c422784d700e1 0x17cc37586ed0b5e 0x19f437386210d6a 0x13d4245801100ee)) (q (w 0x6c1ac8547034e 0x84203bc05f010e 0x4004408d835a 0x18403b805f0ba2) (w 0xbb44774077806e 0xc5c04388d910da 0x6c0d38535001a 0x21e02f848b0022)))) (q (q (q (w 0xac104825f07dd 0x7cc12384bf0286 0x1bac37986230dda 0x21c33e86210d6a) (w 0x15fc02f848b0022 0xd642a98547034e 0xdc03080770036 0x179c03583be8057)) (q (w 0xa6c13a86630f0e 0x1ce446a841b013e 0x19cc0b381b90cda 0x15fc2a982c30046) (w 0x197c33581a706b2 0x196430386670cca 0xde00d8395001a 0x16a030c8930011))) (q (q (w 0x34226867d0c42 0x16e0d3857f09ea 0x49402d80610109 0xdc2088395001a) (w 0x16c030881b0056 0xe540068411024a 0x16e01580370036 0x1e1c2f9806b06cd)) (q (w 0x1ae310867d092e 0x1042738305046d 0x7940f984a108ca 0x9e403586f308e2) (w 0x23540a3841b04ea 0x1ad437586230dda 0x15cc33e86e70c42 0x154c2a381a70afe)))))))) (q (q (q (q (q (q (q (w 0x6c14c856706b2 0x1ae00d886c8083 0x1de2da85e50bf5 0x2162d485e50bd9) (w 0xf4c0f8808d03b1 0x21414085b30b3a 0x12cc2708077028e 0x6c1ac8547066a)) (q (w 0x30c24580b6810f 0xc053806b010e 0x16c02080610012 0x10601580370036) (w 0x1bb202dc061006d 0x1b5c03e86230eb6 0x13d4006867d0d6a 0xd642a981a70afe))) (q (q (w 0x3fc14740618036 0x16400c808b05a2 0x22418b809905de 0x441ca800d024a) (w 0xd2c29c80370916 0x1ae030805b0036 0x6c33b823b0d05 0x5c107865280fb)) (q (w 0x29c19a8881016a 0x22611d88f4802f 0x1f404480170b95 0x1ac3c480090676) (w 0x122c008806100b6 0x6c01580370082 0x85c09685c4802f 0xae006804b039a)))) (q (q (q (w 0xac01bc48900bd 0x1e4c172402b802e 0x11bc0f68487042a 0xcbc08c84a50956) (w 0x5c1f6844d0872 0xb0c01186730ae6 0x197c0d3857f09ea 0x199c332802b0036)) (q (w 0x10600686590c0e 0xc0410a823709cd 0xde40d483a70276 0x443c98635053a) (w 0xe742b9801707da 0x14e416180230ce6 0x69c2bf84f50696 0x1994015801b0cbe))) (q (q (w 0x3432c86070cce 0x122400b84870082 0x8e00b8037002e 0x131429180650121) (w 0x4dc08982490562 0x443c9863504a2 0xd2c29785270cce 0x19940d385350586)) (q (w 0x11e2015c01b0cbe 0x13c2f3802b05ba 0x199c332865f0cc6 0x8c00d86590c0e) (w 0x10a00bc0170912 0x1d3c47280238606 0x224c07e402b801a 0x4405e85d8806f))))) (q (q (q (q (w 0xde40fc80e1022a 0x1a2a020c00d079a 0x19ec0208303097e 0xf341bc801b0cee) (w 0x6c08a81828083 0x15fc02083cf089a 0xa0a020c00d034e 0xec418182ab1006)) (q (w 0xac01b88870082 0x341e78015079a 0xe744284015802e 0xae006801b0466) (w 0xf4c222849307dd 0xb6c2e585d7048e 0x8cc01580110bb2 0x6c1cb84890916))) (q (q (w 0x340be85c511ca 0x149c1ac8547002e 0x1c4219402b8696 0x35426b849f071e) (w 0x44227819708e2 0x16fc2e5859b0bbe 0x16f424585d30bae 0xc0c14184890b8e)) (q (w 0x13d42bf85470056 0x113400d81a706b2 0x5f42e288e5002a 0xa0a01bc017001a) (w 0x540158303026a 0x5c0be803711ca 0x23ec00085c08057 0x8a01bc017036a)))) (q (q (q (w 0xdc1ca801b02e6 0x3400b802b005a 0x68c039802e8047 0xc94017c4cf01a2) (w 0x10600680991102 0x173a021c01b0b95 0x122c00885bd05be 0x10c01185d90b8e)) (q (w 0xd2c29780150082 0xac00b802d006e 0x8e00b802d0912 0x13d4175876f0b35) (w 0x6d42e3893d034e 0xde0118017002a 0xf6c2ce815b0b75 0xa0c0c885a50b5a))) (q (q (w 0xf40ed40418606 0x169433d86830d0a 0x166a021c01b0cee 0x21c0a380990502) (w 0x494021808500ee 0x122c00880370082 0x54006801b072a 0x138400b802d0046)) (q (w 0xb4244802b066a 0x6d42e04015802e 0x9c00088fb0102 0xc8c078832c802f) (w 0x8e00088090a3e 0xae00b836d0019 0x4cc04c802f1101 0x5c011802b0402)))))) (q (q (q (q (q (w 0x54013800d0002 0x8e440816c802f 0xcec044402b8186 0x81413a82d10162) (w 0xa5c02281c501ee 0xac01282ef0076 0xe54013801b11f6 0xb603f80148057)) (q (w 0x5400b816d0056 0x1d2c10986528057 0xa3c16885c70bb2 0x3b4074803b016a) (w 0x149c2708013011e 0x941ca834b066a 0x23942cc81b50036 0x122400b80150056))) (q (q (w 0x2fa009c015004e 0x208c0e0827505a2 0xe5406f8009040a 0x224c00d82a7004a) (w 0xbbc01d80b5083a 0xb4013816d1102 0x5c00a834b0a5e 0xddc37240178026)) (q (w 0x4541bc83030a1e 0x5f444080b5079a 0x4c00a8027004a 0x20243b2402b802e) (w 0x243418188bd06ee 0x3741e68379015a 0x4c00a802b004e 0x5f4099402b802e)))) (q (q (q (w 0x29c44980e9111e 0x4c00b802b004e 0x184c0624013802a 0x4c00d865f0186) (w 0xd7c01f82b2802b 0x18d417b811305c6 0xb740088793048e 0x145429382c308f2)) (q (w 0x69c1ac834b0a6a 0x197c33386070cc6 0x1a200bc6650036 0x443c98673048e) (w 0x5c1ad881f002a 0x8400d865f0026 0x63c01940158cca 0x1e4c16183bf0652))) (q (q (w 0x197c3338607103e 0x179c33280210036 0x560098659002a 0x19ac00a817d0b89) (w 0x1bc21e8010802f 0x55c0d9881f00ce 0xd2c14183890a4e 0x5c33185950176)) (q (w 0x5402a85e703e2 0x1964333865f0cd6 0xc7a00ac0130036 0x4c0fb80150026) (w 0x22009c01300ae 0x4c32e869b000e 0x56009865d0912 0xc42f587ab0c09))))) (q (q (q (q (w 0x3433a8223044a 0xdd200bc013002a 0x10942ba86af10e6 0x89c39b831f02e6) (w 0x6c34786a3002a 0x5c34b848b0022 0x103c003824f0aca 0x8b40a6865d024e)) (q (w 0x3b2015c013001a 0x9ec102803b11e6 0x5c34b802b0d4a 0x49c127840f0aca) (w 0x440a6822d001a 0x1a3c32e80070916 0x3600986a30036 0x2d432982d10d49))) (q (q (w 0xc418185c91102 0x88c1128227058a 0x4c32e80150cea 0x36c009400d801a) (w 0xec177890c802f 0x5c352827b040a 0x54116800d0d2e 0x4400d868f0d46)) (q (w 0x8a4009865d0916 0x460e8800d8026 0x32009c1bb0019 0x3040064015819a) (w 0x6e064800c802f 0x32015c1e30019 0x7a4006402d83ce 0xc60f5800c805f)))) (q (q (q (w 0x32019c1e10019 0x1e9400640378f42 0x1062c4800c807f 0x32008c01110d1) (w 0x6dc00640438656 0x13e353800c8097 0x3202bc34f0019 0x249c006405b8ee2)) (q (w 0x1861a8800c80bf 0x32023c0470019 0x1484006406589c6 0x1a603c800c80cf) (w 0x32035c3f30019 0x1864006406f8156 0x1ce04a800c80e3 0x3203bc8910019))) (q (q (w 0x1400640799222 0x1c5c13985fc800b 0x3631786fd0dde 0x199c33982730bcd) (w 0x2114379407d8c0e 0x2060b0886e80ff 0x179c331879301e9 0x21e1c0850e810b)) (q (w 0x42044c381076d 0xff43e1407380e6 0x6c05a805b007e 0x29c02880ee8117) (w 0x1ac404485ee80a3 0x17b2046c6cf0d8a 0xc3a043c6b3010e 0x5c05a803f0eae))))))) (q (w 0x1eb42d640918036 0x1d7a04ac2cb0b9e 0x7f410a409b8122 0x13a402a85e70ce6) (w 0xab 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12282028078),(2,9334876754598251790471),(4,126456119214177),(6,76171182081769104545677338),(8,123155705282656),(9,106664641478770),(10,1794203),(11,1286299),(13,1269907),(16,1490990),(17,123157584494625),(18,704545),(19,1490977),(21,12617924778),(22,12617859226),(23,103366039781530),(24,11946770586),(25,12684976283),(26,2332742054721878788405404268511246),(27,1253523),(31,10402971738),(32,12215083142),(33,1058470171877425198),(35,8633950009495168892975),(36,9335137998014544208066),(37,76473192040634791274528815),(39,873801694085070982),(40,100615649812526),(42,1135030813369696288),(43,12282126382),(44,927820697673187375),(45,10402971676),(46,8892091831589153112200),(47,13020659869),(48,128654807089199),(49,940939006552489656765099810845),(50,16979935389),(51,14698561738),(52,103364428980366),(53,819748601005752435),(54,282280555386464868729455443995),(55,139103321907373),(56,16980131997),(57,123155705282593),(58,116560246309013),(59,13892821137),(60,106664910282886),(61,1058466322848104595),(62,9297978754050212233242),(63,1135030261869445181),(64,594277112914912711280723427360),(65,123155504037921),(66,67707889642705757433241632),(67,539804122564038071545196298266),(68,104576031436796394391969818),(69,927826744383086699),(70,7018293144696216827942531100229658),(72,104580348519880385402658903),(74,981858942311940175),(77,856722215075125841143549444211),(84,14429593735),(99,1008886590544592929),(105,7018293141066930287622905515401242),(108,65894057930196371574030368),(109,1925315),(114,84672462856327),(115,1892398),(121,11476811910),(124,9798991907),(125,166042362306595),(128,116561924391106),(129,113809252466734),(130,106664104706182),(131,106664641577094),(132,15234908294),(133,1080987069696909447),(134,106664238923910),(135,106664775794822),(138,139103321997465),(153,85772108693537),(154,83572547788847),(155,517963990832963606),(168,128654404575279),(178,9335137998009510289455),(182,15033630753),(185,9335137998015014060238),(194,481935743771074586),(211,413),(213,79172152467503),(222,819754100241612915),(223,70730425570698803507068954),(224,7018268385895135562577349572223002),(228,132506990485703),(234,76473229073769164979773555),(250,15101190286),(251,1892466),(252,139103322169538),(253,309519770571207098367086387232),(255,126999700627539),(257,113811735658631),(258,463918595677175822),(269,16107331696),(270,9335115471219240435867),(271,1080963970153963552),(277,131953677353057),(283,1824012830304206920),(284,1008927827197239452),(293,1666451723256750181),(299,126458199982195),(302,981870490338148385),(304,111230030877612750159036477),(309,100065222729825),(311,1080943079433035808),(313,37782621648639761320222746),(315,563003285842886688),(318,70730646931578211273465906),(320,1360130521329647633),(322,7464233777429623068103404421398560),(326,1135020366264647741),(328,7505070978810781986970028349177906),(331,1035951071879643270),(332,420),(340,111611974221965),(359,905307647472943244),(364,94018043166798),(366,14429692049),(375,12282175630),(376,1139543211641512051),(380,13893157009),(387,123159128227984),(390,1558296054712582170),(399,1499250),(403,68722698223645),(404,53332488683552),(409,13892788359),(410,432),(417,70730646931632093517627438),(421,428),(427,9335137998014610800687),(428,424),(430,1761326),(439,1134992877669023777),(443,68727195009084),(457,62126433886240),(458,15436898419),(475,12765628834750780792858),(477,481935743771099215),(478,2332724721747644911244232848785414),(484,76170591758937148277653564),(507,1139543212648358115),(511,1558330689396105290),(521,14429601926),(526,123155772473377),(539,11806735941475158581280),(541,139104395952301),(543,131956429406390),(547,68727195009053),(606,138550680191037),(623,3481903),(624,3547439),(631,1859767),(633,9798991973),(635,118211392774289),(637,3547457),(647,517964540790104090),(657,12765664862997775466522),(660,121510666289355),(663,3514715),(665,128652659441770),(668,3514721),(674,132506990723272),(680,13892796551),(690,107212048482320),(691,3449203),(719,1843293),(720,1058470171877425322),(736,10201743494),(769,12215050375),(776,9298212941231439978587),(792,106664910217367),(794,1585320401323089952),(795,113809789468807),(798,106664641618054),(800,131956429406352),(805,1008885487811043375),(806,13893034119),(926,8855419025868775497821),(936,1139543212648317130),(939,8265123215512351850589),(943,117657543163990),(945,12215009414),(946,138548264091772),(982,10268844167),(984,1035945575462789254),(993,113259496652878),(995,1135030266030686301),(997,127007485706375),(1037,113259899388001),(1039,1761394),(1047,14430101639),(1058,1008892086827352125),(1060,1135026963334570077),(1061,1139543212648317098),(1063,1657386792527921199),(1088,12282183833),(1097,12282110087),(1114,139104396075184),(1132,123159664853081),(1143,1135020365459718241),(1144,927827294809759772),(1156,222109200908327),(1164,1135030265761988697),(1177,10537345171)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x143c291827b0c21 0x14402b8104813b 0x14403c80310042 0x40c02140518042) (w 0x10e00d80150002 0x541ae864d0685 0x27e31880e880af 0x28e01f80d30ebd)) (q (w 0x15c1a5852f0002 0x14405a801b0086 0xd74010831f072a 0x21141e4400181ce) (w 0xdc2e240218de6 0xd6426f81768087 0xaec02bc03b00a3 0xc540c681010392))) (q (q (w 0x22d41b582a50a52 0x4fc01984ab094e 0x442584390ea2 0xcc10e40a5872a) (w 0x5cc42584390ea2 0xf8442786fc8067 0xa1437740ab87be 0x2b60d3855d0dd6)) (q (w 0x162058c10500d5 0x2de07580e9003a 0x15a025c04b0001 0xb60168069027e) (w 0x1ac0de811702a1 0x114075405780c2 0xa34164807e80d3 0x1902006c00d0726)))) (q (q (q (w 0x41c017406b81ca 0x143c3af402f85b2 0x1eb4297809080ff 0x5c20e816d0696) (w 0xb2048c025002a 0x7b4017821b0326 0x10fc1578001043e 0xb43018636805b)) (q (w 0x1eb4135402d887e 0x10433785c50cca 0x8ac377402d805a 0xe4c0f6804e805f) (w 0xb4017802d0002 0x29c31b806a805f 0xa5a017c02d005e 0x42c46c404f8912))) (q (q (w 0x704056406b8102 0x2ac244806b0d8e 0x13842ae849701f6 0xcd40d3800d0a5e) (w 0x2d4000848b0696 0x5c016801b009e 0xef2006c02f002a 0x18bc37786e10e7a)) (q (w 0x2d400686bf0dfa 0x13c0078017002a 0x1934016802f0036 0xb4017801b009e) (w 0x2440118027001b 0x7f4478400d801a 0xc9c0d584a2801f 0x15fc3e388f103fa))))) (q (q (q (q (w 0x10c0584023834e 0x341fb8172805b 0x17143d680b6805f 0x206a021c02d0002) (w 0x1224004406b9102 0x13bc0b940818086 0x29c072806a8157 0x1742035c0430102)) (q (w 0x10e021806b1102 0x1712035c37711dd 0x1340b240818126 0x2c4000808101de) (w 0x198a040c00d0086 0x199c332867303f6 0x2c403d8411089a 0x1544040800d0086))) (q (q (w 0x18f4030407b8086 0x186074807b0002 0x1ec030800300ad 0x28402740038002) (w 0x144004864a80af 0x134018813f0912 0x15c07780790076 0x80c00180430002)) (q (w 0x14ca001c0430006 0x1d942978033076e 0x13cc07c82730696 0x443e181090eae) (w 0x5c05a803f00b6 0x23ba004c0150036 0x17143d6806b001e 0x121c05287c70042)))) (q (q (q (w 0xc0048015002e 0x540174009801a 0x1f4010400f8006 0x5400b80b5001e) (w 0x9cc2f8400f8006 0x143c36b861d0dca 0x92c00780a50f8e 0x2433082990ace)) (q (w 0x5400b80b5001a 0x22433640098006 0x199432f85e70cc6 0x5400b834b0a5e) (w 0x260018009016a 0x236448c87ad0045 0x13c01083290916 0x3400080ab0f8e))) (q (q (w 0xc00a801b002e 0x122c004400f8012 0x5400d809a8023 0x143c04a80868043) (w 0xd2c29781bf011a 0x114014805c8047 0x1b1a014c3c301b2 0xa2017c6ed0382)) (q (w 0x54400282f10072 0xde401788490876 0xd2c29780210046 0x4004800f0022) (w 0x5400b80b5001a 0x10400140098006 0x362458009105e 0x8402987cb04ad)))))) (q (q (q (q (q (w 0x24001834b0a5e 0x1d5c03f400f801a 0x34007864d007e 0x5400b801b0012) (w 0x9a001c003016a 0x7431e80310c62 0x24400180e901d6 0x24cc06340038006)) (q (w 0x74026841d0106 0xc2004c0e901d6 0xc2006c079013e 0x34016400f820a) (w 0x16f409a8326801b 0x2dc00040118bbe 0x342a8800d00d2 0x43c106802a801b))) (q (q (w 0x5c083810d020a 0x168200ec00d0036 0x6c010c109020a 0x198a011c00d002a) (w 0x541e78337026e 0x224c0548661001a 0xc02280ed011e 0x6c2e040238046)) (q (w 0x1574130826e8053 0x171424480ab034e 0x104400a8001092e 0x8c00680170266) (w 0x401181330022 0x1d92011c00d002e 0xb600d85330116 0x1984331859f0a1d)))) (q (q (q (w 0xbc44980a2805f 0x2d40fc834b0a5e 0x8c00680150036 0x224c00e402f8006) (w 0x32017c02f0b8a 0x11cc11b40338052 0x56448482c70582 0x9f401e828102f2)) (q (w 0x8540e781ad0522 0x1734125859b0322 0x13ec27085670916 0x4a424483350532) (w 0x54401980a7000a 0x5400185c500de 0xbc09980010046 0x42002c00d002e))) (q (q (w 0xbc00280170266 0xf3a002c00d0002 0x46001800503aa 0x13ec21b820f00a9) (w 0xbe0138023866a 0x2bc0e7834d00e9 0x7c01780338166 0x25c3d680ed0032)) (q (w 0x5c0008011003a 0x460018005001a 0x7600281150005 0x974031809d0bd9) (w 0x1eb4011802506de 0x69c297857f005a 0x5400b80b50696 0xe63d6802c805f))))) (q (q (q (q (w 0x16400c801f0065 0xbc04c82ef0072 0x40028011003a 0x1600680170006) (w 0x7d2008c0150041 0xc006802900a6 0xe0c2234019800a 0x16c08a801b0eca)) (q (w 0xc00c8333007e 0xc7c001c00d000a 0x3600181f6800b 0x18da002c0050b89) (w 0x400a8047012e 0x11a00cc0050006 0x43d6801b805a 0x1ca00ec0050006))) (q (q (w 0x1d8a004c0090666 0x7e00287ad006e 0x7c332826b0cdd 0x44009800e803f) (w 0x1401b87ad0006 0x400a8046801f 0x4600287ad0006 0x14cc3e187570309)) (q (w 0x1c402580b5007e 0x4400280370f5a 0xc000800f0036 0xb3a008c0050f5a) (w 0xae43d8810d0552 0x13427b807705f2 0x143d680370022 0x8e42a24011801a)))) (q (q (q (w 0x6e00b80b6802b 0x2010c011060d 0x12421c801506ae 0x8400680710022) (w 0x207c042400d803e 0x3400c86650006 0x12f2006c02100e2 0x13ec21b81ed00be)) (q (w 0x44000800d066a 0x1074004801a801b 0x140008011001a 0x3600281150013) (w 0x24000800f0045 0x74011400f801a 0x340048001001e 0xac00b820c8003))) (q (q (w 0x414086810f0062 0x3400083330026 0x9c00280370006 0x1c000c003063e) (w 0x1611280008007 0x2003c2210001 0x88c00040098016 0x3630780008017)) (q (w 0x3ca007c69d0001 0x2008c0030012 0x1b4194401381b6 0x1d5c01a83bb061a) (w 0x1a4c24382dd0d46 0xafc161852f004a 0x9ec1a582cb0aca 0x4c35280670d2e))))))) (q (q (q (w 0x34007869b0d1e 0x1400080090006 0x194357400d8016 0x1a5c31a82770eae) (w 0xcec1a5853900ce 0xc00080110d36 0x3e00580050012 0x3c1e281ff0775)) (q (w 0x9ec00682050d46 0x1a9434780670d2e 0x4002869b0026 0x1d5c1db400d8016) (w 0xec07580b5002e 0x14bc0338697001a 0x1a3c00986a50696 0x1400080090006))) (q (q (w 0x24209400d8016 0x167c1dd40038006 0x81435181f705c2 0x1a5c13d80030d26) (w 0x1a3c00986a500ce 0x2c0028001001a 0x3ac1bc83fe8007 0x34001803b079a)) (q (w 0x1a5c13d834b0a5e 0x4c352868f00ce 0xad400580050002 0x70016) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h40 h55 h59 h60 h61 h69 h79 h80 h95 h96 h111 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1533,Z2647,Z3960⟩,⟨(R u65 Z452 65),Z1874,(R u127 (R u123 Z3055 123) 127),Z4058⟩,⟨(R u18 (R u1 Z840 1) 18),Z2117,Z3633,Z4147⟩,⟨Z1161,Z2333,Z3874,Z1161⟩⟩,⟨⟨(R u65 Z128 65),(R u98 (R u65 Z1689 65) 98),(R (R Z2750 u119 119) u125 125),Z3999⟩,⟨(R u79 Z550 79),(R u40 (R u34 Z1918 34) 40),(R (R Z3200 u61 61) u64 64),Z4091⟩,⟨Z936,Z2181,Z3716,Z936⟩,⟨Z1214,Z2367,Z3900,Z1214⟩⟩,⟨⟨Z319,Z1746,Z2788,Z4021⟩,⟨(R u79 Z647 79),(R u40 Z2015 40),Z3341,Z4111⟩,⟨Z1025,(R u60 Z2240 60),Z3784,Z1025⟩,⟨(R u82 Z1319 82),Z2435,(R Z3921 u12 12),(R u82 Z1319 82)⟩⟩,⟨⟨Z406,Z1799,Z2912,(R Z4039 u27 27)⟩,⟨Z707,Z2076,Z3543,Z4129⟩,⟨(R u18 Z1089 18),Z2294,Z3830,(R u18 Z1089 18)⟩,⟨Z1481,(R u34 (R u18 Z2560 18) 34),Z3941,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1546,Z2679,(R Z3984 u27 27)⟩,⟨Z492,Z1886,(R u127 (R u123 Z3062 123) 127),Z4062⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2134 34),Z3641,Z4154⟩,⟨(R (R Z1180 u95 95) u119 119),Z2343,Z3878,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z173,(R u34 Z1719 34),Z2756,Z4006⟩,⟨(R u79 Z556 79),(R u98 Z1938 98),(R (R Z3226 u125 125) u128 128),Z4096⟩,⟨Z951,(R Z2196 u59 59),Z3724,Z951⟩,⟨Z1227,Z2371,Z3906,Z1227⟩⟩,⟨⟨Z333,Z1764,Z2804,Z4025⟩,⟨(R u79 Z656 79),(R u40 Z2019 40),Z3458,Z4116⟩,⟨Z1039,Z2256,Z3793,Z1039⟩,⟨(R u82 Z1334 82),(R Z2458 u64 64),(R Z3927 u12 12),(R u82 Z1334 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u40 (R u34 Z1811 34) 40),(R (R Z2935 u59 59) u61 61),(R Z4043 u27 27)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2086,Z3589,Z4134⟩,⟨(R u82 Z1109 82),(R Z2302 u61 61),Z3840,(R u82 Z1109 82)⟩,⟨(R Z1498 u125 125),(R u98 (R u82 Z2586 82) 98),Z3945,(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 (R u28 Z1618 28) 32),Z2700,Z3991⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R Z1901 u69 69),(R u60 (R u28 Z3086 28) 60),Z4081⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3661,Z4159⟩,⟨(R u32 Z1190 32),Z2354,Z3882,(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1732 98),Z2768,Z4010⟩,⟨(R (R Z614 u80 80) u92 92),(R u40 Z1959 40),Z3317,Z4103⟩,⟨Z964,Z2211,Z3745,Z964⟩,⟨(R (R Z1256 u26 26) u27 27),Z2380,Z3911,(R (R Z1256 u26 26) u27 27)⟩⟩,⟨⟨(R u79 Z343 79),Z1777,(R u40 Z2875 40),Z4029⟩,⟨(R Z669 u69 69),(R u40 Z2026 40),Z3493,Z4120⟩,⟨(R Z1072 u69 69),(R Z2270 u124 124),Z3803,(R Z1072 u69 69)⟩,⟨Z1447,Z2488,(R Z3931 u12 12),Z1447⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1839 98),(R u60 Z2966 60),(R Z4047 u27 27)⟩,⟨(R u32 Z791 32),Z2094,Z3602,Z4138⟩,⟨Z1129,(R Z2324 u111 111),Z3854,Z1129⟩,⟨(R u32 Z1503 32),(R (R Z2616 u55 55) u59 59),Z3951,(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u61 61),Z3995⟩,⟨(R u79 Z544 79),(R u34 Z1910 34),Z3194,Z4085⟩,⟨(R u82 Z912 82),Z2166,Z3690,Z4166⟩,⟨(R u32 Z1197 32),Z2359,Z3886,(R u32 Z1197 32)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u98 Z1739 98),Z2781,Z4016⟩,⟨Z626,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3331,Z4107⟩,⟨(R u82 Z1000 82),(R u60 Z2226 60),Z3762,(R u82 Z1000 82)⟩,⟨Z1273,(R u63 Z2390 63),Z3915,Z1273⟩⟩,⟨⟨(R Z349 u69 69),Z1789,(R (R Z2907 u119 119) u128 128),(R Z4034 u27 27)⟩,⟨Z694,(R u40 Z2037 40),Z3500,Z4125⟩,⟨(R u18 Z1081 18),(R Z2275 u124 124),Z3817,(R u18 Z1081 18)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2538,(R Z3935 u12 12),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z446 65),Z1855,Z2998,Z4054⟩,⟨Z830,Z2109,Z3616,Z4143⟩,⟨(R (R Z1154 u31 31) u55 55),Z2329,Z3861,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u32 Z1514 32),(R u123 Z2629 123),Z3955,(R u32 Z1514 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1535,(R u60 Z2652 60),Z3981⟩,⟨Z455,Z1875,(R u127 (R u123 Z3056 123) 127),Z4059⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2119 34),Z3635,Z4148⟩,⟨Z1167,Z2339,Z3875,Z1167⟩⟩,⟨⟨(R u65 Z129 65),(R u98 (R u65 Z1692 65) 98),(R (R Z2752 u119 119) u125 125),Z4000⟩,⟨(R u79 Z551 79),(R u34 Z1922 34),(R (R Z3201 u61 61) u64 64),Z4092⟩,⟨(R (R Z938 u20 20) u27 27),(R Z2191 u59 59),Z3718,(R (R Z938 u20 20) u27 27)⟩,⟨Z1215,Z2368,(R Z3901 u27 27),Z1215⟩⟩,⟨⟨(R Z322 u15 15),Z1751,Z2793,Z4022⟩,⟨(R u79 Z648 79),(R u40 Z2016 40),Z3388,Z4113⟩,⟨Z1032,Z2250,Z3786,Z1032⟩,⟨(R u82 Z1322 82),(R u40 Z2446 40),(R Z3922 u12 12),(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z414 1),(R u40 (R u34 Z1800 34) 40),Z2920,(R Z4040 u27 27)⟩,⟨(R Z720 u80 80),Z2077,Z3553,Z4130⟩,⟨(R u18 Z1094 18),(R Z2297 u61 61),Z3833,(R u18 Z1094 18)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3942,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1547 u96 96),Z2680,Z3985⟩,⟨Z497,Z1892,(R u127 (R u123 Z3063 123) 127),Z4064⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),(R u98 Z2145 98),Z3642,Z4155⟩,⟨(R (R Z1181 u95 95) u119 119),Z2344,Z3879,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z174,(R u34 (R Z1729 u2 2) 34),Z2757,Z4007⟩,⟨(R u79 Z557 79),(R u98 Z1948 98),(R (R Z3227 u125 125) u128 128),Z4097⟩,⟨Z960,(R u123 Z2204 123),Z3733,Z960⟩,⟨(R Z1229 u96 96),Z2374,Z3907,(R Z1229 u96 96)⟩⟩,⟨⟨(R u79 Z334 79),Z1765,Z2805,Z4026⟩,⟨(R u79 Z657 79),(R u40 Z2020 40),Z3488,Z4117⟩,⟨Z1043,Z2258,Z3794,Z1043⟩,⟨(R u123 Z1382 123),(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z3928 u12 12),(R u123 Z1382 123)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),(R Z4044 u27 27)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2088,Z3591,Z4135⟩,⟨(R u82 Z1113 82),Z2311,Z3841,(R u82 Z1113 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3948,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1620 32),Z2706,Z3992⟩,⟨(R u79 Z539 79),(R Z1903 u69 69),(R u60 (R u28 Z3091 28) 60),Z4082⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3670,Z4161⟩,⟨(R u32 Z1191 32),Z2356,Z3883,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1735 98),Z2776,Z4011⟩,⟨(R (R Z616 u80 80) u92 92),(R Z1984 u55 55),Z3318,Z4104⟩,⟨Z966,(R u123 Z2212 123),Z3756,Z966⟩,⟨(R (R Z1259 u26 26) u27 27),Z2381,Z3912,(R (R Z1259 u26 26) u27 27)⟩⟩,⟨⟨(R u79 Z344 79),Z1778,(R u40 Z2878 40),Z4030⟩,⟨Z671,(R u40 Z2028 40),Z3495,Z4121⟩,⟨(R Z1074 u69 69),(R Z2272 u124 124),Z3806,(R Z1074 u69 69)⟩,⟨Z1452,Z2499,(R Z3932 u12 12),Z1452⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1840 98),(R u60 Z2968 60),(R Z4049 u27 27)⟩,⟨Z792,Z2097,Z3613,Z4140⟩,⟨Z1130,(R (R Z2325 u111 111) u125 125),Z3858,Z1130⟩,⟨(R u32 Z1504 32),(R (R Z2619 u55 55) u59 59),Z3952,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3996⟩,⟨(R u79 Z545 79),(R u34 Z1911 34),Z3197,Z4086⟩,⟨(R u82 Z914 82),Z2170,Z3697,(R u82 Z914 82)⟩,⟨(R u32 Z1202 32),Z2361,(R Z3895 u12 12),(R u32 Z1202 32)⟩⟩,⟨⟨Z300,(R u98 Z1740 98),Z2782,(R Z4017 u27 27)⟩,⟨Z628,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3335,Z4108⟩,⟨(R u82 Z1009 82),(R u60 Z2229 60),Z3763,(R u82 Z1009 82)⟩,⟨Z1280,(R u63 Z2394 63),Z3917,Z1280⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z1790,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4036 u27 27)⟩,⟨Z695,Z2064,Z3536,Z4126⟩,⟨(R u18 Z1082 18),Z2276,Z3823,(R u18 Z1082 18)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2539,(R Z3936 u12 12),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z447 65),Z1866,Z3010,Z4055⟩,⟨(R u18 (R u1 Z833 1) 18),Z2111,Z3619,Z4144⟩,⟨(R (R Z1155 u31 31) u55 55),Z2330,Z3866,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u32 Z1515 32),Z2630,Z3956,(R u32 Z1515 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1536,(R u60 Z2655 60),Z3982⟩,⟨Z486,Z1880,(R u127 (R u123 Z3057 123) 127),Z4060⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2122 34),Z3637,Z4152⟩,⟨(R (R Z1177 u95 95) u119 119),Z2341,Z3876,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z139,(R u98 (R u65 Z1694 65) 98),Z2753,Z4003⟩,⟨Z554,(R u98 Z1936 98),(R (R Z3224 u125 125) u128 128),Z4094⟩,⟨(R (R Z941 u20 20) u27 27),(R Z2193 u59 59),Z3719,(R (R Z941 u20 20) u27 27)⟩,⟨Z1218,Z2369,Z3902,Z1218⟩⟩,⟨⟨(R u79 Z331 79),Z1754,Z2794,Z4023⟩,⟨Z651,(R u40 Z2017 40),Z3422,Z4114⟩,⟨Z1037,Z2253,Z3787,Z1037⟩,⟨(R u82 Z1323 82),(R u40 Z2450 40),(R (R Z3923 u12 12) u27 27),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1801 34),(R (R Z2933 u59 59) u61 61),(R Z4041 u27 27)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2080,Z3560,Z4132⟩,⟨(R u82 Z1103 82),(R Z2299 u61 61),Z3835,(R u82 Z1103 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3943,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z1552 u96 96),Z2692,Z3986⟩,⟨(R Z510 u66 66),Z1899,(R (R u123 Z3068 123) u124 124),Z4079⟩,⟨(R u82 Z902 82),(R u98 Z2148 98),Z3644,Z4157⟩,⟨Z1182,Z2345,Z3880,Z1182⟩⟩,⟨⟨Z185,(R u98 Z1730 98),Z2762,Z4008⟩,⟨Z600,(R u98 Z1949 98),(R Z3228 u125 125),Z4098⟩,⟨Z961,Z2205,Z3735,Z961⟩,⟨Z1235,Z2375,Z3908,Z1235⟩⟩,⟨⟨(R u79 Z335 79),Z1766,Z2859,Z4027⟩,⟨(R u79 Z660 79),(R u40 Z2021 40),Z3489,Z4118⟩,⟨Z1064,Z2262,Z3799,Z1064⟩,⟨(R u123 Z1383 123),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),(R Z3929 u12 12),(R u123 Z1383 123)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1828 98),(R u123 Z2942 123),(R Z4045 u27 27)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2089,Z3595,Z4136⟩,⟨(R u82 Z1115 82),Z2320,Z3848,(R u82 Z1115 82)⟩,⟨Z1500,Z2594,Z3949,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3993⟩,⟨Z541,Z1905,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4083⟩,⟨(R u82 Z909 82),(R u98 Z2160 98),Z3684,Z4162⟩,⟨Z1192,Z2357,Z3884,Z1192⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1736 98),Z2778,Z4012⟩,⟨Z618,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3327,Z4105⟩,⟨Z967,(R u123 Z2216 123),Z3758,Z967⟩,⟨Z1262,(R u63 Z2385 63),Z3913,Z1262⟩⟩,⟨⟨Z345,Z1779,(R (R Z2881 u55 55) u64 64),Z4031⟩,⟨Z674,(R u40 Z2029 40),Z3496,Z4123⟩,⟨(R Z1075 u69 69),(R Z2273 u124 124),Z3813,(R Z1075 u69 69)⟩,⟨Z1453,Z2511,(R Z3933 u12 12),Z1453⟩⟩,⟨⟨(R u65 Z440 65),Z1852,(R u60 Z2977 60),Z4052⟩,⟨(R u32 Z793 32),Z2102,Z3614,Z4141⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3859,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1509,(R (R Z2620 u55 55) u59 59),Z3953,Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z3997⟩,⟨Z546,(R u40 (R u34 Z1916 34) 40),(R (R Z3198 u61 61) u64 64),Z4089⟩,⟨(R u82 (R Z916 u66 66) 82),Z2171,Z3703,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1211,Z2363,Z3896,Z1211⟩⟩,⟨⟨Z310,(R u98 Z1742 98),Z2783,Z4018⟩,⟨Z637,(R (R Z2010 u111 111) u119 119),Z3337,Z4109⟩,⟨(R Z1021 u92 92),(R u60 Z2231 60),Z3773,(R Z1021 u92 92)⟩,⟨Z1285,(R u63 Z2396 63),(R Z3918 u12 12),Z1285⟩⟩,⟨⟨(R Z402 u104 104),Z1791,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4037 u27 27)⟩,⟨Z702,Z2067,Z3538,Z4127⟩,⟨(R u18 Z1083 18),Z2277,Z3826,(R u18 Z1083 18)⟩,⟨(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),(R Z3937 u12 12),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z449 65),Z1867,(R Z3013 u124 124),Z4056⟩,⟨(R u18 (R u1 Z836 1) 18),Z2114,Z3620,Z4145⟩,⟨Z1156,Z2331,Z3868,Z1156⟩,⟨(R u32 Z1516 32),(R u123 Z2640 123),Z3957,(R u32 Z1516 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1545,(R Z2670 u20 20),(R Z3983 u27 27)⟩,⟨Z488,Z1881,(R u127 (R u123 Z3061 123) 127),Z4061⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2132 34),Z3639,Z4153⟩,⟨(R (R Z1179 u95 95) u119 119),Z2342,Z3877,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z172,(R u98 (R u65 Z1695 65) 98),Z2755,Z4005⟩,⟨(R u79 Z555 79),(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128),Z4095⟩,⟨Z948,(R Z2195 u59 59),Z3722,Z948⟩,⟨Z1224,Z2370,Z3905,Z1224⟩⟩,⟨⟨Z332,Z1763,Z2802,Z4024⟩,⟨Z654,(R u40 Z2018 40),Z3456,Z4115⟩,⟨Z1038,Z2254,Z3789,Z1038⟩,⟨(R u82 Z1332 82),(R u40 Z2453 40),(R Z3924 u12 12),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u40 (R u34 Z1810 34) 40),(R (R Z2934 u59 59) u61 61),(R Z4042 u27 27)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2083,Z3561,Z4133⟩,⟨(R u82 Z1107 82),(R Z2300 u61 61),Z3837,(R u82 Z1107 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),(R Z3944 u27 27),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z88,(R u32 (R u28 Z1617 28) 32),(R Z2697 u124 124),Z3990⟩,⟨Z512,(R Z1900 u69 69),(R u60 Z3085 60),Z4080⟩,⟨(R u82 Z903 82),(R u98 Z2151 98),Z3651,Z4158⟩,⟨(R u32 Z1184 32),Z2349,Z3881,(R u32 Z1184 32)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1731 98),Z2767,Z4009⟩,⟨(R (R Z612 u80 80) u92 92),Z1958,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4102⟩,⟨Z962,(R u123 Z2210 123),Z3739,Z962⟩,⟨Z1254,Z2377,Z3909,Z1254⟩⟩,⟨⟨Z336,Z1769,(R u40 Z2871 40),Z4028⟩,⟨Z663,(R u40 Z2025 40),Z3491,Z4119⟩,⟨(R Z1070 u69 69),Z2267,Z3801,(R Z1070 u69 69)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),(R Z3930 u12 12),(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1829 98),Z2965,(R Z4046 u27 27)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2091,Z3596,Z4137⟩,⟨(R u82 Z1120 82),(R (R Z2323 u111 111) u125 125),Z3849,(R u82 Z1120 82)⟩,⟨(R u32 Z1502 32),(R (R Z2615 u55 55) u59 59),Z3950,(R u32 Z1502 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1659,(R (R Z2722 u55 55) u61 61),Z3994⟩,⟨(R u79 Z543 79),(R u40 (R u34 Z1906 34) 40),Z3177,Z4084⟩,⟨(R u82 Z910 82),(R u98 Z2163 98),Z3686,Z4164⟩,⟨(R u32 Z1196 32),Z2358,Z3885,(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1737 98),Z2779,Z4015⟩,⟨Z625,(R (R Z2006 u104 104) u111 111),Z3328,Z4106⟩,⟨(R u82 Z997 82),Z2223,Z3759,(R u82 Z997 82)⟩,⟨Z1264,(R u63 Z2388 63),Z3914,Z1264⟩⟩,⟨⟨(R u79 Z346 79),Z1781,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4033⟩,⟨Z675,(R u40 Z2031 40),Z3498,Z4124⟩,⟨(R u18 Z1077 18),(R Z2274 u124 124),Z3816,(R u18 Z1077 18)⟩,⟨Z1464,Z2525,(R Z3934 u12 12),Z1464⟩⟩,⟨⟨(R u65 Z443 65),Z1854,(R Z2990 u26 26),Z4053⟩,⟨(R u32 Z797 32),Z2103,Z3615,Z4142⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3860,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1510,(R u123 Z2622 123),Z3954,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),Z3998⟩,⟨Z548,(R u40 (R u34 Z1917 34) 40),(R (R Z3199 u61 61) u64 64),Z4090⟩,⟨Z917,Z2175,Z3704,Z917⟩,⟨Z1212,Z2365,Z3899,Z1212⟩⟩,⟨⟨Z316,(R u98 (R Z1745 u66 66) 98),Z2787,Z4020⟩,⟨(R u79 Z645 79),(R u40 Z2013 40),Z3339,Z4110⟩,⟨Z1023,(R u60 Z2235 60),Z3774,Z1023⟩,⟨Z1286,(R u63 Z2399 63),(R Z3920 u12 12),Z1286⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z1796,(R (R Z2911 u104 104) u128 128),(R Z4038 u27 27)⟩,⟨Z706,Z2070,Z3540,Z4128⟩,⟨(R u18 Z1088 18),Z2281,Z3829,(R u18 Z1088 18)⟩,⟨(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),(R Z3939 u12 12),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z450 65),Z1872,(R Z3015 u124 124),Z4057⟩,⟨(R u18 (R u1 Z838 1) 18),Z2115,Z3632,Z4146⟩,⟨Z1158,Z2332,Z3873,Z1158⟩,⟨(R Z1525 u26 26),(R Z2643 u119 119),Z3958,(R Z1525 u26 26)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
