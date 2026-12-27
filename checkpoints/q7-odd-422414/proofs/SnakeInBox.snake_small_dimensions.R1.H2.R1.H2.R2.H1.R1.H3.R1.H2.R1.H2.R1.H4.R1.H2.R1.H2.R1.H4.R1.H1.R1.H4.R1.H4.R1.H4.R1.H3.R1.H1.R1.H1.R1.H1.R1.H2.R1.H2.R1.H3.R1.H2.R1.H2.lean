import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 90119) (lf 133603213631667) (lf 66526963769369) (lf 3244363)) (node (lf 30238650343447) (lf 102816283967642) (lf 827491) (lf 3252619)) (node (lf 10537345169) (lf 58829174317131) (lf 1666395641519816786) (lf 10603487262)) (node (lf 129205167055019) (lf 63227757764691) (lf 3277083) (lf 14362001475))) (node (node (lf 5033287691) (lf 16443187381) (lf 121510733439179) (lf 3391835)) (node (lf 14429905047) (lf 21475295280) (lf 127558852821190) (lf 3539327)) (node (lf 1368103) (lf 5436448843) (lf 13724918087123332661300) (lf 12214255651)) (node (lf 15906218155) (lf 1744981) (lf 3162407) (lf 13825409102))) (node (node (lf 43432789794823) (lf 1515577) (lf 121510733455517) (lf 3359079)) (node (lf 50031738740763) (lf 56630687899719) (lf 59930565173323) (lf 128652524994576)) (node (lf 126456052383911) (lf 1695823) (lf 1941725) (lf 119858445107246)) (node (lf 792729753094504590) (lf 1761367) (lf 3309875) (lf 827488))) (node (node (lf 1728661) (lf 33539064487979) (lf 53332555800657) (lf 3342701)) (node (lf 10478164998020038606860) (lf 7047028807) (lf 13429720636300764741676) (lf 10201530392)) (node (lf 12416524425) (lf 1712209) (lf 3449251) (lf 126456051843126)) (node (lf 97318524493969) (lf 118761685926038) (lf 3440961) (lf 15436021862)))) (node (node (node (lf 1543626759) (lf 3825639475) (lf 119311374647448) (lf 3440975)) (node (lf 47830836371463) (lf 4094124061) (lf 1876195) (lf 3473785)) (node (lf 352291) (lf 58829979607051) (lf 134706483716307) (lf 10603749406)) (node (lf 1417261) (lf 12470512451469814947906) (lf 3359007) (lf 15435874371))) (node (node (lf 1155085) (lf 31339772698647) (lf 990912328639266970) (lf 3293533)) (node (lf 48932092846101) (lf 680003) (lf 127008761233574) (lf 9663963152)) (node (lf 56628540203047) (lf 7315529805) (lf 66528306077785) (lf 14630469667)) (node (lf 26941189349391) (lf 6241853525) (lf 3162411) (lf 15369683030))) (node (node (lf 96217938927759) (lf 8120639543) (lf 14832803997) (lf 3506535)) (node (lf 102815008792731) (lf 98531217785703672605851654) (lf 1630362445917274154) (lf 86871619387416)) (node (lf 3825541159) (lf 12322848423588720623630) (lf 134156258083004) (lf 126455514972206)) (node (lf 1450033) (lf 52232775720983) (lf 3473719) (lf 16241279072))) (node (node (lf 1466523) (lf 11584825526706189451290) (lf 1585320401457315920) (lf 3457393)) (node (lf 17044242358287) (lf 7047028745) (lf 7315726417) (lf 100066027552796)) (node (lf 58827026571307) (lf 5436465225) (lf 3383707) (lf 12482797626)) (node (lf 63225610018867) (lf 1777753) (lf 3547567) (lf 63225610018867)))) (node (node (node (lf 4764917767) (lf 3825639445) (lf 51133398278219) (lf 3162451)) (node (lf 10671562903) (lf 12685107381) (lf 1892455) (lf 3219847)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 134156727894226) (lf 10603986974)) (node (lf 4094042157) (lf 14430150867) (lf 3490079) (lf 117661569302606))) (node (node (lf 17043571204107) (lf 1396146674501730326) (lf 1810525) (lf 3440993)) (node (lf 14564139161) (lf 1679561) (lf 7047274537) (lf 9664225296)) (node (lf 88859811084653856798556166) (lf 14832738507) (lf 1693419988130267224) (lf 15704342563)) (node (lf 1360113478899417102) (lf 14564368595) (lf 3359023) (lf 14362280022))) (node (node (lf 95668115996815) (lf 3825541145) (lf 6510338127) (lf 3359083)) (node (lf 120409073885339) (lf 127008023060679) (lf 129207851638955) (lf 10201096216)) (node (lf 7046897705) (lf 114912858300559) (lf 3195139) (lf 102266795671606)) (node (lf 401455) (lf 12617996333166656897046) (lf 3359035) (lf 15704342629))) (node (node (lf 1243039680132481045) (lf 1414162721943142426) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 10551960965571011592206) (lf 13490512009) (lf 202317388120144) (lf 117658213859356)) (node (lf 58827026554891) (lf 6510223437) (lf 3326223) (lf 12483035194)) (node (lf 11289920813158069854242) (lf 66526963769431) (lf 3293509) (lf 11289920813158069854242)))) (node (node (node (lf 109962438312073) (lf 12416622771) (lf 12765570287955625001034) (lf 3424599)) (node (lf 118208171548823) (lf 12684992669) (lf 1612345848116297766) (lf 3408255)) (node (lf 1482925) (lf 119860593524939) (lf 2007157) (lf 128653464518686)) (node (lf 7315234829) (lf 133605361377491) (lf 3227941) (lf 15369617486))) (node (node (lf 43433863553039) (lf 101167352135846) (lf 53332555767837) (lf 3539297)) (node (lf 50029859676187) (lf 125358554317000) (lf 8121032745) (lf 9664462864)) (node (lf 127005875314855) (lf 15906513101) (lf 13872496542763149099064) (lf 102266258800686)) (node (lf 97318524510351) (lf 16443449557) (lf 3506479) (lf 126458467762266))) (node (node (lf 10035389090457605750796) (lf 101717107974297) (lf 6376087583) (lf 3539307)) (node (lf 14698373275) (lf 126458200129735) (lf 129207784521898) (lf 10201333784)) (node (lf 11342766217) (lf 936862535504150670) (lf 3293443) (lf 119858981978166)) (node (lf 3288670225) (lf 119311441748167) (lf 3277117) (lf 983141))) (node (node (lf 117108525703317) (lf 846779546229620890) (lf 128658297356515) (lf 3539315)) (node (lf 87421510402190) (lf 15638012041) (lf 1990771) (lf 15369207836)) (node (lf 90068884532266470469812234) (lf 114912858284177) (lf 3162391) (lf 128655343566906)) (node (lf 133602945179827) (lf 66526963769429) (lf 3260743) (lf 133602945179827))))) (node (node (node (node (lf 1161964990027087878) (lf 16308953267) (lf 103972048106303450790821912) (lf 3342667)) (node (lf 47830836387863) (lf 1548349) (lf 860261) (lf 3375481)) (node (lf 10604478608) (lf 58829979639883) (lf 1666395641519816754) (lf 95668115193886)) (node (lf 102266259734699) (lf 63228026200147) (lf 3375389) (lf 14630469699))) (node (node (lf 2885902347) (lf 12685058197) (lf 121510733373595) (lf 3473755)) (node (lf 118209782210711) (lf 175925887434800) (lf 127558852821158) (lf 83572547584016)) (node (lf 30239724216359) (lf 6241755211) (lf 16443662549) (lf 12482723875)) (node (lf 12685025453) (lf 5973385299) (lf 3211559) (lf 119861129461846))) (node (node (lf 43433863667727) (lf 3825655861) (lf 14832853197) (lf 3408231)) (node (lf 50031738707979) (lf 56630687948871) (lf 59930564976683) (lf 133050571571216)) (node (lf 126456052433063) (lf 44535523106831) (lf 1941693) (lf 11677728814)) (node (lf 96768768688270) (lf 48934106587207) (lf 3359031) (lf 1876064))) (node (node (lf 1269911) (lf 33539064487963) (lf 12986944728738600517712) (lf 3285391)) (node (lf 12684861589) (lf 5973352521) (lf 15906726093) (lf 86871887822876)) (node (lf 15637881001) (lf 53331750412365) (lf 3482023) (lf 128655075131446)) (node (lf 97318323159184) (lf 972895731106496662) (lf 3473729) (lf 133056611369066)))) (node (node (node (lf 2617368583) (lf 4094074931) (lf 119311374549144) (lf 3457359)) (node (lf 47832447049751) (lf 4094074909) (lf 1908965) (lf 3506553)) (node (lf 417827) (lf 99739700883462732043010058) (lf 134706483716275) (lf 113260301500446)) (node (lf 3288703019) (lf 12470512453668838203458) (lf 3408159) (lf 15704342595))) (node (node (lf 112711552868493) (lf 30239992635415) (lf 120960977617050) (lf 3342685)) (node (lf 10330573028832560988180) (lf 811075) (lf 1908841) (lf 95667175669776)) (node (lf 56628003266567) (lf 5436448781) (lf 66528306077753) (lf 786467)) (node (lf 26941189316623) (lf 7852466261) (lf 3195179) (lf 126458199326806))) (node (node (lf 113810124972175) (lf 66524279136297) (lf 53332690034767) (lf 3539303)) (node (lf 120407194837147) (lf 98531217821732469624815622) (lf 1630361895557480490) (lf 95667712540696)) (node (lf 3825606697) (lf 12322848423588720590862) (lf 3129438) (lf 128654538260526)) (node (lf 3288719405) (lf 48934106488855) (lf 3506487) (lf 983136))) (node (node (lf 1728667) (lf 1414163272303001642) (lf 1585320401323098192) (lf 3482023)) (node (lf 1288081172555055126) (lf 14027399367) (lf 7315726385) (lf 102265050841116)) (node (lf 58827831877675) (lf 6510223439) (lf 3162383) (lf 113262180548666)) (node (lf 63225878454323) (lf 53332287348821) (lf 3178821) (lf 63225878454323)))) (node (node (node (lf 4765048839) (lf 7852204085) (lf 51133398278171) (lf 3293523)) (node (lf 12282175639) (lf 12685107373) (lf 57731273482311) (lf 3416479)) (node (lf 1417385) (lf 129206509478091) (lf 134156727894194) (lf 10604027934)) (node (lf 3288702989) (lf 133605361361107) (lf 3522847) (lf 119860592590926))) (node (node (lf 25839664226315) (lf 1396146124410372118) (lf 53332555817045) (lf 3473761)) (node (lf 7969822186296669536392) (lf 1745097) (lf 66527500755017) (lf 113259361976336)) (node (lf 88859811120682653817520134) (lf 15906480331) (lf 1693419988130267192) (lf 16241279011)) (node (lf 1360113478899384334) (lf 14832804051) (lf 3408175) (lf 14630518874))) (node (node (lf 113260302041231) (lf 8120639529) (lf 6510338079) (lf 3391851)) (node (lf 12550660251) (lf 127008023109831) (lf 129758144512202) (lf 113259898847256)) (node (lf 7046766601) (lf 114912858267791) (lf 3227907) (lf 12214362166)) (node (lf 3288719377) (lf 12617969311018801217558) (lf 3391803) (lf 15705350250))) (node (node (lf 10537345173) (lf 103916399648939) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 10671579287) (lf 14564335817) (lf 202317388120112) (lf 119857237147676)) (node (lf 58827831861259) (lf 6510223433) (lf 3490065) (lf 12483076154)) (node (lf 11289920815357093109794) (lf 53332287348761) (lf 3342661) (lf 11289920815357093109794)))) (node (node (node (lf 2885787659) (lf 12685058227) (lf 12765570287955625000986) (lf 3490135)) (node (lf 118209782161559) (lf 4094107697) (lf 1612345848116068390) (lf 3441023)) (node (lf 1876141) (lf 128656686547147) (lf 66528306159701) (lf 133051511095326)) (node (lf 11879686315) (lf 14698602707) (lf 3260709) (lf 126457662455886))) (node (node (lf 25840603750411) (lf 101167352135830) (lf 53332555702301) (lf 3162467)) (node (lf 50031738724379) (lf 1630279) (lf 108807751456828358694338600) (lf 9664503824)) (node (lf 127005875364007) (lf 15906611405) (lf 2007277) (lf 11677491246)) (node (lf 96218744414351) (lf 14564368533) (lf 3522863) (lf 128657491050586))) (node (node (lf 10035389090457605750792) (lf 101717107875993) (lf 6376054863) (lf 3178861)) (node (lf 1286173) (lf 1646665) (lf 1941613) (lf 126454038577176)) (node (lf 15637749927) (lf 114363102478478) (lf 3326211) (lf 12214599734)) (node (lf 401449) (lf 119311441649815) (lf 3309885) (lf 1876088))) (node (node (lf 954862087519273109) (lf 103366643826858) (lf 133056343867619) (lf 3178869)) (node (lf 10671595673) (lf 8560262142083443769480) (lf 64329148555315) (lf 126454307012636)) (node (lf 102816082665643) (lf 114912656949392) (lf 3211543) (lf 133053390143546)) (node (lf 12550840499) (lf 53332287332377) (lf 3293511) (lf 12550840499))))) (node (node (node (node (lf 1006706695) (lf 16308986035) (lf 119311441764505) (lf 3359055)) (node (lf 47832447000599) (lf 4094124085) (lf 893029) (lf 3424633)) (node (lf 10470228112) (lf 50033081278475) (lf 1666395641519685682) (lf 100066161770526)) (node (lf 128654538801323) (lf 63228026216531) (lf 3490077) (lf 786499))) (node (node (lf 5033385995) (lf 1499191) (lf 120410684874907) (lf 3490139)) (node (lf 963870386419859607) (lf 581699) (lf 1044962122311188646) (lf 85771570872336)) (node (lf 56628003282983) (lf 7315497035) (lf 16443662517) (lf 13825064995)) (node (lf 15906349229) (lf 6241820755) (lf 3309863) (lf 14362083414))) (node (node (lf 81605370651179753903570950) (lf 3825655849) (lf 121510733389981) (lf 3424615)) (node (lf 10404368998033204142090) (lf 56630151012359) (lf 1630362445917470794) (lf 9664659472)) (node (lf 1384489) (lf 43435743043599) (lf 1810621) (lf 11677769774)) (node (lf 96768768655502) (lf 48934106587159) (lf 3408183) (lf 15435874400))) (node (node (lf 1466519) (lf 33539064422427) (lf 1585320401457348696) (lf 3375473)) (node (lf 8117414155484147122316) (lf 7047094345) (lf 15906726061) (lf 10469269532)) (node (lf 1400875) (lf 5436465229) (lf 3514795) (lf 133053121708086)) (node (lf 1466419) (lf 118761685827734) (lf 3506497) (lf 15704457322)))) (node (node (node (lf 4764852231) (lf 7852171315) (lf 119311240331416) (lf 3490127)) (node (lf 10256632915856673923078) (lf 4094009373) (lf 1941733) (lf 3539321)) (node (lf 811043) (lf 99740291179273090748661770) (lf 134706483585203) (lf 117658348077086)) (node (lf 4094009387) (lf 120410953392339) (lf 3440927) (lf 16241279043))) (node (node (lf 112161730035853) (lf 1396146674501828646) (lf 120960977551514) (lf 3318163)) (node (lf 10330573028832560988168) (lf 630857) (lf 8121032807) (lf 100065222246416)) (node (lf 56628540137479) (lf 7315628109) (lf 66528305946681) (lf 1876003)) (node (lf 25841409253391) (lf 5973385237) (lf 3244331) (lf 128657222615126))) (node (node (lf 113811198713999) (lf 66524279136281) (lf 6510338139) (lf 3309929)) (node (lf 12550643867) (lf 118211393167559) (lf 130307900334283) (lf 100065759117336)) (node (lf 3288670217) (lf 12322848423038629232654) (lf 3162371) (lf 133052584837166)) (node (lf 3288719401) (lf 47834326425623) (lf 3522871) (lf 15435874405))) (node (node (lf 1728691) (lf 1414163272303001626) (lf 1859683) (lf 3506545)) (node (lf 1288081172555055118) (lf 14564270279) (lf 7315529777) (lf 10469531676)) (node (lf 32438747488267) (lf 53331750412305) (lf 3211535) (lf 117660227125306)) (node (lf 63225878470707) (lf 66526426882133) (lf 3195205) (lf 63225878470707)))) (node (node (node (lf 1122313) (lf 4094074901) (lf 51133398212635) (lf 3359063)) (node (lf 14429659287) (lf 12685107357) (lf 57731273482279) (lf 3359103)) (node (lf 1482921) (lf 129207314784459) (lf 134156727763122) (lf 15369224222)) (node (lf 7315267629) (lf 14698586323) (lf 3178789) (lf 13825212494))) (node (node (lf 25839664226311) (lf 101717107859607) (lf 53332555817037) (lf 3490145)) (node (lf 1269787) (lf 1745101) (lf 66527500754985) (lf 117657408552976)) (node (lf 100617059377319) (lf 13758980237) (lf 1693419988130136120) (lf 983075)) (node (lf 1360112928808026126) (lf 16443416787) (lf 3440943) (lf 14630559834))) (node (node (lf 113261375783055) (lf 8120639513) (lf 6376087639) (lf 3441003)) (node (lf 14698143899) (lf 117661570236615) (lf 129758144512170) (lf 117657945423896)) (node (lf 11879653543) (lf 113813078204559) (lf 3260675) (lf 113261912113206)) (node (lf 3288702993) (lf 12617996333166656798742) (lf 3473723) (lf 16241279077))) (node (node (lf 14295441557) (lf 103916399583387) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 10671579279) (lf 15638077641) (lf 202317387923504) (lf 10469769244)) (node (lf 90067113590792198824411146) (lf 6510223377) (lf 3522833) (lf 15369453626)) (node (lf 102816619602099) (lf 66526426882121) (lf 3162439) (lf 102816619602099)))) (node (node (node (lf 1812062219) (lf 16443154611) (lf 12765570287955624935450) (lf 3211609)) (node (lf 12282224791) (lf 21475328056) (lf 1612345298024710182) (lf 3473791)) (node (lf 1876149) (lf 128657491853515) (lf 66528306159669) (lf 10604183582)) (node (lf 12684992683) (lf 16309215443) (lf 3309861) (lf 128656685744206))) (node (node (lf 43432789794827) (lf 101167352037526) (lf 12839352759550854397980) (lf 3309923)) (node (lf 32437673615371) (lf 47834058006599) (lf 128108407095464) (lf 15369109520)) (node (lf 100067236446375) (lf 15906480269) (lf 2007261) (lf 113261375242286)) (node (lf 792729753094504590) (lf 16443482325) (lf 3162419) (lf 133055537627226))) (node (node (lf 7674638247921714299016) (lf 101716906541208) (lf 6376054815) (lf 3244397)) (node (lf 51131384569883) (lf 5436416071) (lf 7315742797) (lf 128653061865496)) (node (lf 12416589993) (lf 114363102445710) (lf 3350935) (lf 12214640694)) (node (lf 401425) (lf 118211661586583) (lf 3350935) (lf 128658296356966))) (node (node (lf 1237015) (lf 103366643826842) (lf 133056612303075) (lf 3309941)) (node (lf 10671595665) (lf 1663051) (lf 64329148424243) (lf 133051376877596)) (node (lf 129204361732267) (lf 1728595) (lf 3277079) (lf 12483231802)) (node (lf 16308936883) (lf 66526963769417) (lf 3342663) (lf 16308936883))))) (node (node (node (node (lf 2617319431) (lf 1482805) (lf 119311441666201) (lf 3408207)) (node (lf 30238650327047) (lf 4094124077) (lf 958565) (lf 3449251)) (node (lf 319523) (lf 58829174300683) (lf 1666395090623021106) (lf 102265185058846)) (node (lf 128655344107691) (lf 12470404365078758056002) (lf 3522845) (lf 1876035))) (node (node (lf 5033517067) (lf 31339772796951) (lf 120960977617098) (lf 3244381)) (node (lf 1253401) (lf 614467) (lf 127558852591782) (lf 86871082516496)) (node (lf 56628540153895) (lf 6241787981) (lf 1103514964915290292) (lf 14362001443)) (node (lf 1433647) (lf 7852433491) (lf 3326247) (lf 14362124374))) (node (node (lf 81605370723237347941498886) (lf 3825655833) (lf 14832853149) (lf 3457383)) (node (lf 10671595675) (lf 98530627489893313900199942) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 3288670247) (lf 12322848423588720623686) (lf 15906611389) (lf 15369355310)) (node (lf 96218677297294) (lf 52232775721031) (lf 3424567) (lf 15704342624))) (node (node (lf 1728663) (lf 32439015923739) (lf 1585320401457348688) (lf 3441009)) (node (lf 1302559) (lf 7047159881) (lf 1067481769849749676) (lf 95667980976156)) (node (lf 32438747504683) (lf 53331750412361) (lf 3547567) (lf 12214796342)) (node (lf 32439284441139) (lf 118211594469526) (lf 3522881) (lf 16241328242)))) (node (node (node (lf 2617434119) (lf 4094107701) (lf 1794139) (lf 3539279)) (node (lf 10256777044238889312262) (lf 11658617006051033448476) (lf 2007269) (lf 3187075)) (node (lf 368681) (lf 99740291233316286277107722) (lf 133605898215603) (lf 119857371365406)) (node (lf 7315234859) (lf 133605092925651) (lf 3473695) (lf 983107))) (node (node (lf 1171471) (lf 1396146674501828630) (lf 120410617757850) (lf 3375457)) (node (lf 14563877013) (lf 11953940565911115726914) (lf 7047274569) (lf 102264245534736)) (node (lf 88858040197222780681601030) (lf 14027432139) (lf 66527500640313) (lf 15435874339)) (node (lf 1360113478899417126) (lf 7852499029) (lf 3309867) (lf 133055269191766))) (node (node (lf 113811198828687) (lf 8120639541) (lf 6510338135) (lf 3342697)) (node (lf 14698127515) (lf 127007486189767) (lf 130307900137643) (lf 102264782405656)) (node (lf 7046832169) (lf 114912858300615) (lf 3187075) (lf 11677925422)) (node (lf 3288719377) (lf 12617996333166656897094) (lf 3211577) (lf 15436914790))) (node (node (lf 945853788618670228) (lf 1414163272302936090) (lf 63229100089443) (lf 3539313)) (node (lf 1288081172555022350) (lf 15638012103) (lf 7047094321) (lf 113260167282716)) (node (lf 58827831894059) (lf 5436465169) (lf 3244303) (lf 119859250413626)) (node (lf 11289668611578937106466) (lf 53332287348809) (lf 3227973) (lf 11289668611578937106466)))) (node (node (node (lf 92919001391241) (lf 7852236853) (lf 50033349713947) (lf 3408215)) (node (lf 100615985504407) (lf 12685058205) (lf 1612345848116297798) (lf 3383707)) (node (lf 1876137) (lf 129207314800843) (lf 133605831098546) (lf 126454441230366)) (node (lf 7315365933) (lf 16309199059) (lf 3195173) (lf 13825253454))) (node (node (lf 25840603766799) (lf 828762948696850582) (lf 53332555816989) (lf 3514795)) (node (lf 32437673631771) (lf 1876181) (lf 8121032777) (lf 119856431841296)) (node (lf 127005338443943) (lf 14832771277) (lf 1693419987324829752) (lf 100067235512366)) (node (lf 97318524510375) (lf 14832836821) (lf 3457327) (lf 15369715802))) (node (node (lf 1187857) (lf 94300641405253634983526424) (lf 6376087631) (lf 3457387)) (node (lf 120409073901723) (lf 126457663258823) (lf 129758144315562) (lf 119856968712216)) (node (lf 12416524455) (lf 114363102478534) (lf 3285391) (lf 117659958689846)) (node (lf 401453) (lf 12617996332616565440534) (lf 3522875) (lf 16242221170))) (node (node (lf 14295474325) (lf 102816351084699) (lf 133606435250403) (lf 3473779)) (node (lf 10671546511) (lf 15638143177) (lf 202317119488048) (lf 10469810204)) (node (lf 90068884478223274941366282) (lf 114912858316945) (lf 3277077) (lf 126456320278586)) (node (lf 12282405043) (lf 66526426882073) (lf 3211591) (lf 12282405043)))) (node (node (node (lf 2885804043) (lf 12685090997) (lf 12765570287405265141786) (lf 3359067)) (node (lf 14429708439) (lf 21475328048) (lf 127008828350631) (lf 3506559)) (node (lf 125356406571176) (lf 1679437) (lf 13724904574675183108148) (lf 11677319203)) (node (lf 11611234445) (lf 16309248211) (lf 3326245) (lf 133054732320846))) (node (node (lf 25840603750407) (lf 100617260679318) (lf 14832853205) (lf 3342691)) (node (lf 50029859659787) (lf 56630151028807) (lf 1925227) (lf 126453501706256)) (node (lf 126455515512999) (lf 8707854109071898132620) (lf 2007229) (lf 117659421818926)) (node (lf 96768768688294) (lf 9003002018649834406036) (lf 3277107) (lf 14630715482))) (node (node (lf 1466517) (lf 1531963) (lf 6375989279) (lf 3309933)) (node (lf 10478164998020038606868) (lf 5973286983) (lf 7315742765) (lf 133051108442136)) (node (lf 15637815465) (lf 113813011087502) (lf 3416479) (lf 15369420854)) (node (lf 97318524526737) (lf 118761685926086) (lf 3375425) (lf 133056342933606))) (node (node (lf 17044108140551) (lf 103366643761306) (lf 1876069) (lf 3342709)) (node (lf 10671562897) (lf 50033081294923) (lf 63228563054643) (lf 10469965852)) (node (lf 129205167038635) (lf 50033618231379) (lf 3490073) (lf 13825065027)) (node (lf 12550856883) (lf 53332287234073) (lf 3162443) (lf 12550856883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0a3f4c39907bd 0x13823f5c6b903a6 0x74435547ed890a 0xdac1a347ef83ba) (w 0x1f2c3df87a10896 0xdac22883468897 0xa9415584968fe3 0x41c08684988fe7)) (q (w 0x1fde17982b88feb 0x1fe61af835d0626 0xd6a3fdc36106b5 0xf7a3fec35f05d6) (w 0xae416687ff873a 0x1fbc27b48018626 0x201624b87e09007 0x1afc403c0370361))) (q (q (w 0x190424b87170e92 0x13dc33285690b62 0x1a5c32048098fde 0x203634b85889017) (w 0x30415080eb0bbe 0x1ee438b8777089a 0x16d2407c52f095a 0x12740d786450d0e)) (q (w 0x1f843b3874f0252 0x12b440787c49023 0xf82407c7ef1022 0x134c2848813812a) (w 0x148c16682b90626 0x20561f4853b091e 0x67c19f8377101d 0x27c031827d0306)))) (q (q (q (w 0x1f2a407c07d02ca 0x1b6a40bc7c5095a 0x1a5c2ef48198802 0x135c050880e9037) (w 0x203e18984d308da 0x113440ec0c101d5 0x207e3df871d0efa 0x1441ad83611011)) (q (w 0x18c13e480982ca 0xcfc01581831043 0x11b4407880906ee 0xc4c26b809f09a6) (w 0x20261bb835a8057 0x158c344480f809a 0x924344c6470a66 0x1f143e5875b092e))) (q (q (w 0x20962b385e69047 0x77432588278542 0x1b3435184970492 0x1632414c4010db6) (w 0x201440f86450d0e 0x1f12402c8231052 0x179240cc7e11032 0x208e2c882a10aca)) (q (w 0x1b1440f824703ba 0x205c25687670dc2 0x2844078819100a 0x205404f802b0302) (w 0x142c1f0842700fa 0x135c269846d0a12 0xb4c16682b90626 0x14ec28c848f0576))))) (q (q (q (q (w 0xfa4291853f0a7a 0x201605a827c8057 0x15a42c480eb103e 0x91c0ee82a10bbe) (w 0x1c7437086c5089a 0x1a1240ac7bf0ece 0x20ae2f088298d0e 0x20b634286870ccd)) (q (w 0xae1f4802b0ffd 0x1dc23ffc1dd0541 0x1164075882f8182 0x27c031871104fa) (w 0x20c603e83170f66 0x14241ef82f30819 0x148c29d84d306ae 0x1a362b3868c9067))) (q (q (w 0x19441885930a6a 0x1282418c2550a32 0x1fbc0d8483588ee 0x20c41ce83e6906f) (w 0x1f2c01586d90a7e 0x2541f348319066 0x20ee20382b89073 0x142426983131002)) (q (w 0x148c29d848f1072 0x20e634b85b09003 0x18c241ec80d0d05 0x11a441fc6850d0e) (w 0x210e22984689083 0x1a9c25681dd09ed 0x18c433388430e2e 0x12b412a8538908b)))) (q (q (q (w 0x14c2423c7170d92 0x3043bb4849895a 0x2d413e88490f72 0x18bc2b4858901d6) (w 0x1a1442384531086 0x205640a88450ac2 0xf9c425c0650a2d 0x2034317484d873a)) (q (w 0x214642180ef109f 0x1594429c69f0a95 0x215e07788558b22 0x1a542a5485988a6) (w 0x2176341885b8ad2 0x1c3c38e8847089a 0x1a5c341484790b2 0xbc04f884690bf))) (q (q (w 0xf7c1f387f900fa 0xc5c42684770a12 0x123c40088331062 0x1fe601585230a32) (w 0x2052400c2550a69 0xbc1ad836106ee 0xf8403e809f108e 0x14d240ac427081a)) (q (w 0x211412485610d0a 0x2122418c7e10ec2 0x18ba419c8451052 0x213c42148458d2e) (w 0x20c4419871d103e 0x18bc34b86949063 0x211e23488338a96 0x1a0a426c7bf089a)))))) (q (q (q (q (q (w 0x212424b88619016 0x1a5c2e84863895a 0x11a4137862f10cb 0x2132433c44d0512) (w 0x219c37d484d90c6 0x2d442687b90eee 0x20c404c80f901f6 0x21361ad836106ee)) (q (w 0x1a9a433c3750d7d 0x20c442c886986ea 0x67c0c1880f009e 0x21340178353067e) (w 0xcfe0b282d30576 0x2ec03780730dfd 0x12741158271016a 0x157c2b085d30c8a))) (q (q (w 0x11342a586990d36 0x218c3df87670efa 0x16721a9c07d02ca 0x20c608885f10c5a) (w 0x217429a484d855e 0x21ae226824910b3 0x1d821a9c51906a5 0xd4c3f087b910d6)) (q (w 0x14fc28c8815067e 0x11b426b82d30576 0x14f4213853b09a6 0x123c16682b90626) (w 0x14d441582a0867f 0x1d843a4824903a2 0x158c32343538fc2 0x2042435c49d102b)))) (q (q (q (w 0xd4c431874f03a2 0xaec28c833f0302 0x11b426b816505a6 0xb3415c831309a6) (w 0x8ea19fc53b091e 0x5f409f435382ae 0x8fc11d8157023e 0xb4c19f80a11023)) (q (w 0xae4189853b09ae 0x1f1219fc48f059a 0x142c19f87cb10c6 0xc4c269846d0a12) (w 0xaec16982cd0572 0x1464247802b0ff2 0xae29285230a76 0x4f219fc85d1091))) (q (q (w 0x56c08f817d0406 0x1fe616784a90942 0x149428c833f0f56 0x1e8c22684d50f62) (w 0xae401587a5062e 0x148c29d84d30626 0x1a3429c4863891e 0x8ec0da82410b76)) (q (w 0x5f4017873f027a 0x12ac17a811f06ba 0x12a4250812102b6 0x59428c848f059e) (w 0x14e419f87aa8a73 0x1464431851700ce 0xae426a87b10a4a 0x113424785230626))))) (q (q (q (q (w 0x1e9426983170f46 0x14ca29cc53b0056 0x1a5412485690d06 0x2044346c54b0eae) (w 0x14642478491095a 0x16c640d85b090c7 0x7440da881b8542 0xbc120873f10db)) (q (w 0x47c1ae80b302fa 0x4840ad82f505f2 0x1eac16784a90942 0x1434030806710c6) (w 0x13540b287b10a4a 0x123c29183130572 0x134c18b87a3089a 0xbe629d802b0f4a))) (q (q (w 0x170a346c2030d19 0x12b4346485f90be 0xbe428b87f90f56 0x14e41f484010daa) (w 0xc4c3d182b9089a 0x123c26984d5062e 0x1ec429285230a32 0xbe629d802b0f4a)) (q (w 0x14ca29cc317084d 0x3aa346c24910ba 0x30441ec533107a 0x9f438682550eda) (w 0x24c031809d0daa 0x1262431c44d00fa 0x8ec09082410d12 0x1a343ab8863047e)))) (q (q (q (w 0x12b429c87a3089a 0x11dc284850b0f56 0x1ec43d282f908da 0x14fc29e85190056) (w 0xbe6120823a8057 0x145a344c15b0979 0x26c3b1468d873a 0x100412483e10dba)) (q (w 0x12b4424853307d2 0x21be1cc842690c7 0x1fda438c0690855 0x21d61ae8873865e) (w 0x218a43bc06507cd 0x21dc16987dd10ba 0x145c43887bb089a 0x1f1c3f2853d0a32))) (q (q (w 0x1992431c02b0f5a 0x13dc34a88778d2e 0x218a43cc4ad0a96 0x218e01587ad073a) (w 0x103421582b10639 0xf9c1ef809500c6 0x264428871890f7 0xd84179844d081a)) (q (w 0xd7c1ab87bb005e 0xfa403e887b084e 0x142416983df07ce 0x1f1c3d6886308f2) (w 0x148c29e848f0056 0xddc1bc82b88057 0x218e419884290a3 0x1d8c04982030475))))))) (q (q (q (q (q (q (w 0x90412a82490dba 0x145c24f823e8dbb 0x1a428b487b8406 0x21fe1b0884690fb) (w 0xfc428c86dd10b1 0xac3e3844f0fca 0x220631784688dbb 0x159c2c948838ad2)) (q (w 0x2216340865c8b27 0x221e08884e10b32 0xabc27088850bdd 0xfac21a8197110b) (w 0xa7c234846709ea 0x113c2ef862f0cca 0x15ce31b85729113 0xdd43c7885b1111))) (q (q (w 0x22263ec844f03ba 0x6ba445c181038d 0x80411d488d8252 0x109c28484d2911f) (w 0x224629e853b062e 0xcfa449c8390cc9 0x1b9a44ac44f07e2 0xa8414e80dd03a2)) (q (w 0x155c2be808d01da 0xa9400882c90bf2 0xfc41e783d108ca 0x744150408d889e) (w 0x18c4046874301bb 0x15842c486150bc2 0x14cc34186850ad2 0x234436874e811b)))) (q (q (q (w 0x8ec120825d014e 0xbc09e80e5044a 0x47c1ae817d033e 0xdf4033806100d6) (w 0x12ac0ad82f50242 0x1fe425084a90a2e 0xc4c15c82db059e 0x123c248847709a6)) (q (w 0x14fc29e83410a32 0x59429d85250a46 0x67e1018810811b 0x92436d87610126) (w 0x113c1f8885904aa 0x146424787e10f8a 0xcfa2c4c08d0a4a 0x24c40845f98a32))) (q (q (w 0x16241f885f88ff3 0x215440f45f9889e 0x18c04e886d84fa 0x225e101881100fa) (w 0x1f4048806310d9 0x1c74045881e90db 0x12c41b874e9133 0x1bfa41bc02f009e)) (q (w 0x2d4063826f0512 0x164444c883701f2 0x158c2b285d30b6e 0x1a6434e869f0abe) (w 0x226e227825f0a96 0x3ac2db866b0b1d 0x4a438e81af0116 0x1d3c05a80d303a2))))) (q (q (q (q (w 0x226c3be818104fa 0x2276227816510da 0x194102889b0ef9 0x1d9c12386e1113a) (w 0x14fc24785f9112e 0x2340b288910a4a 0xd7a2fcc44f0b12 0xfcc41b83d50576)) (q (w 0x29426886190b6e 0x145c2b085630dc2 0x19c34d869d10da 0x226c2a5807d00ca) (w 0x1d9c22781650782 0x4a440d81ae814b 0x1df40c0874f03a2 0x59444b8767014a))) (q (q (w 0x113c2a540a5889e 0x20de15d835c9037 0x21b614e82890de5 0x1a0c2b486951035) (w 0x17e405283f10a6a 0x149429f8519091e 0x2962c4808d1122 0x1b643ad8091033d)) (q (w 0x212429983f70492 0x152c34a85690d06 0x1f2c2928519091e 0x1d6a0cfc455102e) (w 0x9240f286d90ff2 0x2124299827107ee 0x15a42af86830ba6 0x3042a586950d32)))) (q (q (q (w 0x11540b28519091e 0x924045883c8bf3 0x2d403188110eb6 0x17e43b8820504fa) (w 0x1ecc22a819f0e22 0x123c05287cb102e 0x2244292853f0a32 0x8ea046c589011a)) (q (w 0x92436d87610122 0xcfc42c824104aa 0x1b12052c44f07e2 0x13c0e1888903be) (w 0x8fc0ab811f027e 0xde4362419f8476 0xbc15d835d1112 0x74409481b3093a))) (q (q (w 0x5540a0458985b6 0x13c2fcc1c3038e 0x1d9c2c4874f0ff3 0x2740cf45898fc2) (w 0x158c32285b70b12 0x152c34d869d0ac2 0x146424780a50f7e 0x1d6a052c44f05b6)) (q (w 0x90412481210472 0x1a0c32285330932 0x1a5434d85690ac2 0x205c3d984550a96) (w 0x146405287cb0f8a 0x29629d84d508da 0x212420f83c3092d 0x158434186210c8a)))))) (q (q (q (q (q (w 0x1a6434d85690abe 0x1154060854b0d2a 0x1f1440b87b30e22 0x24c11d419f8f96) (w 0x95412486db0ec2 0x217442485350482 0x8fa1e1c44f07e2 0x1d9c2c4c49d0242)) (q (w 0x207c44c807d079a 0x18843228591083e 0x1a7c2af85610aca 0x3042a586990d36) (w 0xf0c3f087bf0e3a 0x1df20cfc19f089e 0x67c3b88777112a 0xc4c13d82b9014a))) (q (q (w 0x11b423b850b05fa 0x123c04684d509ae 0x1494291853f0a32 0x1b74448853b0056) (w 0x2361ba84688057 0x296226844f0f45 0x1eca0cfc0d50855 0x29605287a508aa)) (q (w 0xd7a1e1c0c101d9 0x58c11c43cd90ea 0x200a285c139094e 0x114c387455f895a) (w 0x116438846dd889a 0x6c236ec6dd0f66 0xfc4423480382de 0x20463b687710efa)))) (q (q (q (w 0x11a440dc52f09ed 0x177c31786650542 0x1e8c16987b8907b 0x165434785bc90eb) (w 0x3e22dec11103e2 0x92411648898146 0xbac17983e49123 0x225e43b8640912b)) (q (w 0xa0c402489989e2 0x226e04080ee900b 0x6ca44ec8650bbd 0x163c44fc5630b6e) (w 0x4ec25148a181de 0x229614a827c9147 0x229e39b804f0ea9 0x1794454c6370c69))) (q (q (w 0x22b6335860a9157 0x16e4306c6370c19 0x15862b085c6915f 0x187a2e3c84f08cd) (w 0x1a4c2e9461f8d2e 0x15dc331859a9163 0xd5a038c0710222 0x1a6c2a5457785a6)) (q (w 0x110c188842c9167 0x20ee202883a916b 0x178a45bc5630b6d 0x116c3d2489f913e) (w 0x13c3a148b988a2 0x13c39f48bb8f2a 0x22f645d844f0f22 0x22fe39f844f0e85))))) (q (q (q (q (w 0x2306385845d0f21 0x230422f845b0e19 0x1f0c22687b69183 0x231634b85c29187) (w 0x14d2463c85f0461 0x23142ef48c99056 0x172a466c2311197 0x233e2c882310aca)) (q (w 0x1634468c6870c31 0x185634b861491a7 0x15842c648d58d06 0x13dc2b3866e91af) (w 0x177a2f3c5e711b3 0x237614f88db90b6 0x16dc46fc66b0d39 0x23860d985b78a96))) (q (q (w 0x1822471c5670b75 0x9243d8460991a2 0x4ec11f48e58eae 0x23a622182b891cf) (w 0x1d6c3ab83f10ecd 0x23b630a862e91d7 0x9b22b2c5650b21 0x16462ef85690ba2)) (q (w 0x1d6c2e8c2490f95 0x173c348859691df 0x13c0e145cf8222 0x7cc2ab85be91e3) (w 0x1ea408f45578b36 0x23ce2f582ae8b7f 0x1576088855d0b3d 0x167e15782111061)))) (q (q (q (w 0x20c613f806904f5 0x18141a548f582f6 0x1174227871091ef 0x23ee247851291f3) (w 0x20cc23348fd8912 0x6cc41c862e91ff 0x240e455829e9203 0x24163b8844f0ed9)) (q (w 0x23da483c39b07c1 0x119c47bc62f0ad2 0x1d6c46682a29213 0x233602780f88547) (w 0x1812485c47709a9 0x243e317890d8d2e 0x185c488c6930c41 0x244e166835c8c2f))) (q (q (w 0x71a2c7c8ad0b1d 0xe143dc49158276 0xa2437d49178fbe 0xa243bd49198eee) (w 0x12b424d491b8dfa 0x247e41180ee923b 0x95e3ec85cf04ad 0x23e43d284530e19)) (q (w 0x1f1422987168b9f 0x2486237871891f3 0x11bc3e349238e36 0x248c22987c9124b) (w 0x1c5422987c29247 0x12242478510924f 0x10141c883e09253 0x1a7e31b869e9257)))))))) (q (q (q (q (q (q (q (w 0x24c496c1ff0475 0x24c62b18668925f 0x24ce39f83f10e9d 0x24d615982b506f5) (w 0xa82328c6970ca1 0x227c1504937839e 0xdf42174939839e 0x1a1c33a493b85fa)) (q (w 0x19c634b86708ceb 0x1ee249ec1ff04f9 0x24e249fc7590252 0x1a4c2e249418252) (w 0x219434149438ce6 0x251e1b0835c928b 0x252610c821f04f9 0xa724a5c5df0539))) (q (q (w 0x6740c245918b22 0x9f44a7c281129b 0x1e5422b87b292a3 0x2556347854c92a7) (w 0x255e08880030b2a 0x14ca0b8c16902e2 0x146c29a49598956 0x19ce349867292b7)) (q (w 0x1f924aec16f0369 0x16c414f495f8492 0x79411b49618362 0x153c2a6800292c7) (w 0x153e17582d88a9b 0x14da321c8b10c85 0xd6a42fc23110be 0x252a2a7c35f0a9e)))) (q (q (q (w 0x15a611885c30ad2 0x1b824a5c19b030d 0x9ba4b2c2470492 0x5bc3a74967913a) (w 0x92439b49698efa 0x1d6c228875492d7 0x1134228879292db 0x7b4138495392a6)) (q (w 0x25c609481b492df 0x1b522b3c5670bad 0x122423d45d7848e 0x17262b185c888f7) (w 0x1e424b9c31706bd 0xc5c4bac795089e 0xa824bbc8b9014a 0x74c27b49798492))) (q (q (w 0x12b429b497b86ea 0x21de43b860492fb 0x1c2a2b1c5630bc5 0x1c424bfc45108a6) (w 0x25fe4bf879508be 0x16424c0c6dd062e 0x6040e145918512 0x158e2b186689307)) (q (w 0x1b622c8c1ed0b21 0x1c124c2c6c908a6 0x23a24c3c75b08a6 0x262621388e9887e) (w 0x25d24c5c0d5085d 0xe6c21749759172 0xee4293498d81b2 0xa74465822e931f))))) (q (q (q (q (w 0x1d0c22987029323 0x265606c842a9327 0x1c624cbc2cd11d1 0x195a4ccc7c708a6) (w 0x132c2ea86578cd6 0x1f243b8816f12de 0x6740d181c29337 0x267e0aa81c2933b)) (q (w 0x127411685c90c8d 0x1274321896e8b93 0x190e237812902de 0x194a4d0c1ed04d9) (w 0x159c13546538d26 0x224e44981b09347 0x1dc24d2c8e90859 0x34c4d3c76f089a))) (q (q (w 0x11343dc49a981aa 0x11343dd49ab8f8a 0x1a3c30849ad8f8e 0x17fa4d7c5eb0c23) (w 0x3543df45ff8d1e 0x26ce18b842e9363 0x10ba4dac2cd07c9 0x1a1c32249b78732)) (q (w 0xd4e1a9813e9373 0xae24ddc2d306bd 0x22541f089bd876e 0x13c1ad49bf866e) (w 0x270e17683e09383 0x3e24e2c3310855 0x4640f149c781aa 0x27261db842a83c7)))) (q (q (q (w 0x79411f49cb8572 0x273e0f28280939b 0x225e27b88970935 0x13d24e8c6570991) (w 0x22dc0d848939126 0x2756027835e93a7 0x4fa2ddc8d90b75 0xd4c11f413f82ae)) (q (w 0x199e33384f691b3 0xabc00189550bd5 0x25560f389568bd7 0x8fa4ebc46d0a25) (w 0x80414049d98402 0x25164a2897c93b7 0x277639f84550e81 0x1d0a23cc48908f1))) (q (q (w 0x11924efc73d08a2 0x18dc33649039206 0x27861cc83e08cdb 0xf9a4f1c31706ad) (w 0x232c15049c39386 0x155c08849e5845e 0x6660cc884c8aaf 0x145a4e2c9c5085d)) (q (w 0x7dc11d49e78402 0x27a6349858a83ef 0x1a624f5c83308c9 0x152c20c89ed9222) (w 0xbfc18285ea93df 0xc1623b851085ff 0x149a4f8c31b084d 0xa72286c21d0a1a)))))) (q (q (q (q (q (w 0x99c28348c99192 0xf6c1df49f38996 0xbc400c43dd87ba 0x23b4234416182c2) (w 0x27a431048ed87aa 0xdfe1bf85ea8c43 0x27a618180b90839 0x14da4fac0b701d5)) (q (w 0x210625684011082 0x27de15c838d0631 0x14524fcc2d307cd 0x267c0e349fb8056) (w 0x156c2ee8602933f 0x1ce2186c003061a 0x95429b46038402 0x27fe27184d293fb))) (q (q (w 0x12c1ae4a018626 0x281642e85369407 0x18d2503c4ad04aa 0x2342af86358cda) (w 0xd1a2afc6ab06ea 0x1b9a336c469121e 0x9f439c4a09886e 0x283642a80ea9417)) (q (w 0x190246bc8d7045d 0x13c2320c4971106 0xd9c234488386d6 0x28461b58468941f) (w 0x152c34a86970c5e 0x284e21889ea8d2b 0x186a50ac0c11419 0xf5434fc54b0d3e)))) (q (q (q (w 0x1a6634c854a942f 0x10dc50cc2950dcd 0x17ce2f982ae9437 0x125c2a588df0c8d) (w 0x26c3654647895a 0x148c101851491bf 0x125c4308536943b 0x170a50fc749095a)) (q (w 0xaec50f45c3908a 0x1b2c032824d07ce 0x145439b83e9080a 0x2116291851108da) (w 0x19ac50fc69d0a95 0x191e32387489443 0x21141ef82bb089a 0x1d3c291851108da))) (q (q (w 0x125a422c741143a 0x21143a148999132 0x287604580ee908b 0x12b42788a210cd1) (w 0xb641ab83610e9e 0x1d2426d884513ba 0x1d0c22b86948cd3 0x2262422c3df07d2)) (q (w 0x186a44cc4ad06d6 0x22c50b461b8c6e 0x14442368898942f 0x1cfc26d82c30a46) (w 0xb5c42287430e9e 0x1d243a086690e7a 0x9c42b386a08cd3 0x10fc21348458a96))))) (q (q (q (q (w 0xcfc3a4443f8cd2 0x1a4e34986988cd3 0x133444cc5230a21 0x20b4278443f887e) (w 0x20b63a484ad1092 0x1a842e6c5e90b99 0x118a511c54b045e 0xdac4164a259066)) (q (w 0x289e23b8898905b 0xb5c1ef443f887e 0x28ae1b584669453 0x13d2516c2d906ad) (w 0x138c15c4a2f86d6 0x10fe3a3843f1463 0x3aa519c37508cd 0x12b424b4a358116))) (q (q (w 0x28e609c84a2946f 0x23fa2f7c5ef055d 0x18bc2324a3b86d6 0x28fe3a38a30947b) (w 0x2202520c2d50941 0xe5c51f488186c2 0x1a24254443f887e 0x1a4c2e946898942)) (q (w 0x9c2349c26f0ba7 0xaec1f14a3f8182 0x290e1f489ea87c7 0x1072522c07d01dd) (w 0xddc0284a478182 0xaec1ef83cd06ae 0x1a6c3438645092e 0x1032524c7470a96)))) (q (q (q (w 0xaec1ef83e70132 0x1a6c3438645092e 0x134c2368a490a96 0x10fc3a382b90626) (w 0xf9c04d840c9493 0x11345244a4b87be 0x17c62f882ae9493 0x1d0a526c23d0e6d)) (q (w 0x6543334a499492 0x196c34284e10d0e 0x14643478531105a 0x11b423a85110c76) (w 0x13e43a2871f0e76 0xdac3a484ad097e 0x1d24256864089c3 0x1c0a320c36b089a))) (q (q (w 0xaec1f3809910c6 0xfa420684e10c82 0x292439e8a2906d6 0xae418f8743089a) (w 0x1d243a784ad0e8e 0x1a1612a829c8ccf 0x157a416c3151311 0x1d241898a2d06ee)) (q (w 0xb0c270864090c7 0x1d2449988630e7a 0x1cfc3a0874f063e 0x1d0c3a3882d13ba) (w 0xae441687410cce 0x65444244e18e8e 0x190641f8530832b 0xf84333c0950d95))))))) (q (q (q (q (q (q (w 0x1ce2416c3e90802 0x218e06080b91432 0xe2c4d7c9af055d 0x23de47b84688717) (w 0x1ce2312c6370c49 0x59405a8277108a 0x27760f284d7085e 0x8ba50cca210c15)) (q (w 0x1e41df4a218116 0x174e2e9826c945b 0x1b2a524c9eb0e85 0xefc3738079140e) (w 0x24cc5248431086e 0x1d3c27087490e86 0x281e18c84d280f3 0x1e6270852300f1))) (q (q (w 0x1c0c39c88630ba5 0x157c52480ff1436 0x15243a1840b0506 0xee41db851503ca) (w 0x138421f807907d2 0x237a03cc7490e9e 0x191a2afc96b04aa 0x1d3c03c83df0576)) (q (w 0x1384291851108da 0x14dc415829c91bf 0x1524365828304aa 0x237c1f483b71076) (w 0x1d1c03c8523095a 0x1d3c27082b5087e 0xd8c1c540798e92 0xf3c24b83470966)))) (q (q (q (w 0x19ac30c86450c16 0xb0c34d869d0d0e 0x1cec4ee82fd0a96 0x1d041d084f90e8a) (w 0x182e18b89dc8717 0x1d0c499838b0e7a 0x10fc288851508da 0x1d043a4874f09c2)) (q (w 0x1384291873f00f2 0x186629c8a288717 0xe2c51483b710e1 0x145427080790e82) (w 0x1e43a0843f0c16 0xef430c460b8a2a 0x1d041c5860b0772 0x262a03cc4e100f2))) (q (q (w 0x264c2268741062e 0x1e603c89df0e86 0x106a1c5c43111fd 0x1fc2270c54b13da) (w 0x6740c1460b8586 0x12ac298461984e6 0x1d3c52089330c8b 0x1a1e16983de8cd7)) (q (w 0x282234dca2700f1 0x1a402f846301ca 0x18bc341866b105a 0xaec3f886050d2e) (w 0xdac3a3874f0d12 0x186428885190e7a 0xcd43a089df0a2e 0xae418a83310626))))) (q (q (q (q (w 0xbf43a387430d36 0x1e4485847709a6 0xaec1a54079887e 0x118e12382a0887f) (w 0x149a00cc1590031 0x12342734527891e 0x12f624584bc89cf 0x1432302c48f131d)) (q (w 0x4240bb450d891e 0x147e243851e82ef 0xc3a165c2a50595 0xa9c185430f854e) (w 0x5e608481788617 0x148225dc4830975 0x42c0f94521890e 0x7c608581f083e7))) (q (q (w 0x4ba0f7c10b03dd 0xaa41c3412f820e 0xe261548388870f 0x4ca0bac10902e9) (w 0x41c0984133820e 0xb2615282c88263 0x11ca163c2a5058d 0x4342384473821a)) (q (w 0x11d6086847488e3 0x173a30cc4531135 0x254495466b917a 0x1a6e22c881c8d2f) (w 0x16f234ec4530785 0x1cd412b45bd8216 0xc36153830c84af 0x23b20b8c10902e1)))) (q (q (q (w 0xa9c17f481d889e 0x19b6228866c85ff 0xa1bfc2a906fd 0x156c00145598ab2) (w 0x15462a880028ab7 0xa2a9c5530005 0x165408840038aaa 0x16562cb81108aab)) (q (w 0x4422cbc5990221 0x167408845998b36 0xabe2f682ae8223 0x15fa2a5c6a10a95) (w 0x18dc2c2457f8c6e 0x15d62f485748b0b 0x18ea2c3c5e90b0d 0x1a3c2fa459b8d1e))) (q (q (w 0x15ae347856a8b3b 0x16822bcc68f0af1 0x1a3c2d445a18d1e 0x16ae34885aa8b53) (w 0x16522a8c6910aa1 0x1a4415745958d22 0x154e3408552855f 0x17ba2cbc6810b2d)) (q (w 0x198c00145e98d02 0x166633185988007 0x184a2f6c62d0bf5 0x18b431445ef8c5a) (w 0x156631685588beb 0x15c22f8c62d0be1 0x17742d345718bba 0x156e2ee855a8b4f)))))) (q (q (q (q (q (w 0x11c2239c2ab08e5 0xaac23a44718556 0x11ce240847288eb 0x11d2238c48108e1) (w 0x122423e44758902 0x14361da850c88fb 0x28d22eec8b90cd5 0x117450b45fb88ba)) (q (w 0x18a648288108c27 0x27ba316c2890539 0x1b428946378606 0x198e03388d88c77) (w 0x17022b1c56309e9 0x23541e8466b8ab2 0xed428b46818a6a 0x163c076468f8a26))) (q (q (w 0xc741ab458f869a 0x1a8646d82a08d23 0xd22408c55b0c7d 0x158c14f482d9432) (w 0x226e0a7855c90e3 0xbf418185770e79 0x23560e4829e917b 0x20ae150882b0a6d)) (q (w 0x237e2558121094d 0x8ea476c1e513ad 0xbe2495c203013a 0xdf4215498b83ca) (w 0xf444ebc0b5131f 0x1a06042868093bb 0xa724efc6250c91 0x3ac38149ed91b6)))) (q (q (q (w 0x282614188dc93df 0x1932340c24d0d01 0x18c1f04a178be2 0xb22513c42b1433) (w 0xf82514c55b0bfa 0x179c1504a3586fa 0x198e03686628bcf 0x47a520c2bb07cd)) (q (w 0x26bc1c44a4f8e8e 0x294600682ca935f 0x1062529c09907c1 0xe3c5164a5586fa) (w 0x17dc5284a2d8a46 0x11841578349068e 0x1fbc41e4a5787fa 0x100437386cb0202))) (q (q (w 0x29662338469086e 0x44252dc37d07bd 0x22a452c4a5d828e 0x1d3c1b5885310b6) (w 0x297e03383de94b3 0x26c09e4a6187ca 0xd24528834694c7 0x299623b84d294a3)) (q (w 0x84e29b82130a3d 0x299e291838f0a21 0x1b2a109c2130a61 0x26c1f24a698202) (w 0x29b616884a694d7 0x8f2537c5250a25 0x293c120855f0272 0xa0c14c8297053a))))) (q (q (q (q (w 0x29ce2848a4a94e3 0x29d61938323068d 0x7ba53bc3330635 0x189c21e41ef844e) (w 0x24cc34a46278bd2 0x29ee1c3850094f3 0x10ac18a883b1431 0xc3a53ec747084e)) (q (w 0xc3e1a583470042 0x1004365839b14f9 0x109a53ec4310e82 0x1d1452b82fd0736) (w 0xfe41e084310e76 0x5d252bc8530c1a 0x14142d5811103d6 0x17dc2f6801f0316))) (q (q (w 0x13241be85290972 0x13c427a834914a2 0xc7c196832313e2 0x1d1453e874b14ae) (w 0xff41e083410e3e 0x194c459867508c2 0x24c4429860d0d32 0x29e43a78695143e)) (q (w 0x7ae52c87410862 0x13c427b832d0329 0x1d1425f8195895a 0xf922d5c74f0e76) (w 0xc8c26249f18576 0x137c52e4a57865a 0x14a424c84f109ee 0x23cc3088a7b0a3a)))) (q (q (q (w 0x1d2c2378a570be2 0x194c49881eb0b56 0x1a6450f89b90cea 0x1c7c39d87451166) (w 0xff452c8a790782 0x1d3c34a846107f2 0x16ae1cc8a2683d7 0xfa42d581eb0e99)) (q (w 0x1d042188a790d2a 0x157432741eb94b2 0xa7445584648c9f 0x20d417b83de944f) (w 0x28ea03cc07905a2 0x87429341eb83d6 0x12a417784a2843b 0x240e144890294b3))) (q (q (w 0x3aa52ec0d104f9 0x1cc0374a798b8e 0x29fe034823a94fb 0x2982540c2c3079d) (w 0x1f451a4a8385a2 0x2a1e17e842c950b 0x8e20f5c1eb0e85 0x110415c4a898402)) (q (w 0x16b40bb4445888a 0x17fc47945ad8b2e 0x285c25d430f861e 0x285e09e84a28bff) (w 0x3e41f2802f087d 0x21ce1d88872887f 0x1fde1db83370fed 0x258a545c0cf0855))))))))) (q (q (q (q (q (q (q (q (w 0xc544ff49638482 0x2a36016805c93ff 0x2a3e45986750a01 0x8fa548c4ab0941) (w 0xa645274a9383fe 0x28c4f74297852e 0xe14540429980fa 0x5fc13d469f8d3e)) (q (w 0xe7c28b417f8402 0x293e04080ea93df 0x9f2540c3370571 0x35c13f4a958402) (w 0x18ee31d8510952f 0x14e254cc2d30941 0x6840c14a9b8762 0x2a7e34b82b8953b))) (q (q (w 0x1482550c09f0e05 0x8362808507041a 0x13d24cbc997084d 0x11142164aa38c6a) (w 0x1f40778aa0954b 0x187c20c837d07ce 0x119431c862f0b26 0x15dc1ae82fd005e)) (q (w 0xfa40f5873d05a6 0xf3c00882c89543 0x19c1f24aa787a2 0x2892554c68705a6) (w 0x24cc4f54a2587d2 0x2ab61668a609557 0x2aa254dc3b71535 0x2a860f5873d1542)))) (q (q (q (w 0xe443818a4513f1 0x1d1c1bb804b0572 0x14342a44377805e 0x1cf45128aa8948b) (w 0x1d04550836103d6 0x199c1f24a258e86 0x1b2a333c3e90802 0xfa42008aad153e)) (q (w 0x1cf43a38a0108ca 0x214c454847b03d6 0x28963a78743144a 0x1a1a54fc39b0a71) (w 0x23a43fb889500ce 0xc5c2bb8747153e 0x2a8651281eb0e7a 0x13640d0898d0305))) (q (q (w 0x2a8423d831709a6 0x26360f5873d144a 0xc5c29c806b0859 0x1d0c4c68aaa944b) (w 0xf9453186ca931b 0x27e2531c3e90802 0xae409e838d0142 0x2aa42bb82f70622)) (q (w 0x2952550c15b0e8e 0x28f415a8a4b0c3e 0x22f417b831d027a 0x298c3a58aa90aee) (w 0xb4c2548a9902b6 0x22f63a087430e9e 0x22f252ac2f50d11 0x2a642548a551542))))) (q (q (q (q (w 0x1cf4555874705a6 0x263423e874303d6 0x17dc1b882ae917b 0x13cc0c584c694ab) (w 0x17c40a4811109be 0x146c28e85370932 0x19a4256837306e2 0x11bc38f873b0e8a)) (q (w 0x26e442d86830cca 0x1d2434c86531166 0x2aae15785f694c7 0x4c2338a55058d) (w 0x1d1432384ad0932 0x18bc3a481eb0e76 0xff445989b910b6 0x29561e089eb07f2))) (q (q (w 0x216c52a89331479 0x1d2c45e874908de 0x1d343a78743131a 0x75c0ed855c917b) (w 0x12d40938498931b 0x28f619889bc896b 0x145203cc39d00f1 0x1c0c291869b0c06)) (q (w 0xbcc03e80a31496 0x180e169868713f2 0xf8246fc8df0a6d 0x10ba52ac39d0142) (w 0x2022556c39f01b2 0xe7440948098626 0xfa449984010d96 0x22f43a18a490e9e)))) (q (q (q (w 0x1a1c2848a98917b 0x29261ce83e08a13 0x15da413c8270c71 0x237c1184aaf863a) (w 0x1c0c0518737049a 0xb4c4fc807d0d36 0x2ac6045869a91bf 0x19f2559c2050501)) (q (w 0x3045054ab58be2 0x10a2431c0b510c6 0x2892505c3e706aa 0x1cf445e8ab78862) (w 0x5cc2654ab983d6 0x2af61cf8a8a9577 0x1ce255fc3790fdd 0x133446f85491436))) (q (q (w 0xf3434483b10772 0x164c218874705e6 0x18c441486390b9a 0x237e169835f0e9e) (w 0x1ce439b81ff10c5 0x186607683c30c32 0x1fbc50dc283053d 0x133428085190a92)) (q (w 0xae417b8a9908da 0x27c4fc837d0762 0x1b2c30c87030096 0xd74189883b005e) (w 0x1d0c3a385771552 0xb4c3a688bd0862 0x1b2a266c1eb0e7a 0xc4c3a388df1076)))))) (q (q (q (q (q (w 0x103246fc2d306be 0xddc028893501f6 0x133455482f311be 0x18bc41285930ce2) (w 0x22f421b86e70c72 0x1d040f5873d0e7e 0x215430c40518e86 0xbc381883b0d96)) (q (w 0x2aa41ae804b0626 0x2341b086ab0aee 0xb4c3a3805108d2 0x1d040f5873d0e7e) (w 0xbdc34440518e86 0x11f42508aa906ef 0x1cf4169874700a2 0x27e2028c73f03d6))) (q (q (w 0x29a2266c06b00c6 0xbc02587030c32 0x1b2c1268a4c8c33 0xf7409082411076) (w 0x146424d8537077e 0x1dc3a78669095a 0xaec16682b90722 0x18641ad835d0626)) (q (w 0x10dc37384310e8e 0x1d240f5873d117a 0x26e442985650d06 0x1aac23483611166) (w 0x1d0c42d862f011a 0x1d0c531874e80ef 0xefc03b874a877f 0x1d0c42d862f08d2)))) (q (q (q (w 0x1d043a680510e7e 0x1de1f48aa880a3 0x1d3c23083fd0329 0x1dc3a4885b0cca) (w 0x10cc39d8745097e 0x1cf445e87430e82 0x2a0c34443bf83d6 0xfa43a382d307bb)) (q (w 0x11bc323874e8cd3 0x296c10646718e92 0xb1c0098499095a 0x23cc2f8859d0cfa) (w 0x1d1433882bb05be 0x22f421984350e76 0xfa40f5873f0e86 0x26e434c867308de))) (q (q (w 0x11f433487491166 0x1cfc02883bf0e96 0x1d043a681eb0e7a 0x8361bb84a080a3) (w 0x2a9a1bbc64108d1 0xd721dfc8f30b3a 0xd8435582bb0c32 0x186c234808d079e)) (q (w 0x216c429862f0aca 0x10dc37381eb0e7a 0x1441c28743117a 0xefa30cc7410e9a) (w 0x18bc30d846906e6 0x1cec3a2885b10a6 0x24cc30c43bf83d6 0x1463a180510782))))) (q (q (q (q (w 0x1cf445e8431153d 0xa6409e461983d6 0xe6c21589f9016a 0x18bc03b84688533) (w 0x56c1b08299101a 0x11f454c84a91542 0x10c43a182d30c32 0x7ac39e8051117a)) (q (w 0x186655c80508533 0x5cc320c28904dd 0x3b406a87028cd3 0x11a338c02f016a) (w 0x3b404487390cd2 0xf5406a870301b2 0x17cc31382bb0ae2 0xd84193837306ba))) (q (q (w 0x22c4234808d0ce2 0x1a6431785650c36 0x10ac05a885b10a6 0x1cec3a2837d0702) (w 0x103c45e84310e86 0x1cfc0f5873d00a2 0x1d3430c874b0532 0x128428d86448ae3)) (q (w 0xf3c19382bb077e 0x18bc341861b08d2 0x15c43a7885b10a6 0x1cfc24888bd0e86) (w 0x1d3430c847d0532 0xa663a182991266 0x28943a58a63108d 0x1d0c0f5873d0e9e)))) (q (q (q (w 0xa6402888bd0862 0x2adc39e45718e9a 0xaec333461983d6 0x18643a5846f0c8e) (w 0x1443a6874f1266 0x15c43a182990e92 0x93c2ae4051917a 0xce419985768533)) (q (w 0x143c28582970a92 0xac415a86891496 0x13d214bc2d30e8e 0xe3c26d82b9157e) (w 0x24c453886030a92 0x18e431988250b26 0xa5c557836108d2 0x10dc37384310e8e))) (q (q (w 0x1d3c3a188bd0e82 0x7ac39e805100f2 0xce65398688852f 0x2abc17982f50a11) (w 0xa5c29183390562 0x14403c82d30e8e 0xa8203cc1eb0e7a 0x177c234853709de)) (q (w 0x22cc42d88a91052 0x1e44b5829790a6 0x218a03cc74f0e86 0x1cdc5068a2303ca) (w 0x2642af809b0e06 0x10041f286cb00fa 0x1cf4169807907d2 0x1d3c3a0874303d6))))))) (q (q (q (q (q (q (w 0x11dc015863a80f3 0x13a42624339897e 0x166c33e84730426 0x11a41b988f30be2) (w 0x104445488290ca6 0xefc42988b30d32 0x1cfc49983390e96 0x1cec3a2849100f2)) (q (w 0x14427c81eb0e7a 0x22f43a08433086a 0x84a03cc74f0e86 0xdcc2f8867d10ba) (w 0x14ca19cc83308d2 0x93c14e83bf842e 0x20f40eb81db0aba 0x22cc42d88290bbe))) (q (q (w 0x10d423083fd0be6 0x12b419c84ad0866 0x10cc3a780790e92 0x1cec3a28741086a) (w 0x13e445e87430e3e 0x11e443e407980a2 0xe642158539099a 0x1e402888bd0862)) (q (w 0x109a19cc1eb0e7a 0xc4445a850980d6 0x10ac42a86708a17 0xae4167835d073e) (w 0x22f421887470a16 0x7ac39e807900a2 0x142e291887f03d7 0xe4c21580690a29)))) (q (q (q (w 0x14445e843103d6 0x142c3a1887f00f2 0x1d0c49980510e86 0x18d427b41eb8672) (w 0xe7c43e842a8673 0x22f42188ab908f2 0x1460f5807900a2 0xf3a03cc38507a1)) (q (w 0x81413e41eb870a 0xd5c189847c8a17 0xf7a2afc2b10d12 0x2322b8c399059a) (w 0x11a2301c3751546 0x59426346198672 0x191605d841a8c6b 0x1f2c323c8ef0a65))) (q (q (w 0x19a613f87508ccf 0x19c621b82950dd1 0x1c2355c0fd0d59 0x64c05483ad0422) (w 0xa7c07080df0296 0x18e44128587053a 0xdac3aa40718512 0xdf452988ea8153)) (q (w 0x8461f4861f0836 0x64c19583ad0b3d 0x37e07080df0296 0x177c2c1829d053e) (w 0x1c843a980bb0422 0x6c2070c2e30eba 0x216c41e419382ca 0x73c3b383750423))))) (q (q (q (q (w 0x2372195c75b089e 0x116c46e43ad8512 0x1ba43a881d10512 0x19a22c1c0c701a6) (w 0x6c4141828902ca 0x18e441288e3053e 0x1b3437483f308d2 0x116c1b580ff01fa)) (q (w 0x12c3aa858303a2 0x1d6c19586ad005e 0x116c1b688468657 0x229c1e088eb0eb6) (w 0xcac39b80490d5a 0xf9c1aa842e8657 0x9543b345838736 0x94c10781108b0f))) (q (q (w 0xa8427a8559032e 0x24c40138013053e 0x6cc1a58349104a 0x243431c86330362) (w 0xdac41e84691072 0x1c843a9875512da 0x255a013c1d10eba 0x94c107801b000e)) (q (w 0xa7c150805900b6 0x6cc4128575031e 0x23441c86390362 0xdd40e8883d0c06) (w 0xf9c17688e8800f 0x3541cd8a0b07c2 0x1ab4003844d0eb2 0x1d7c3b380270096)))) (q (q (q (w 0xbc3ae87210ea6 0x1e1958757013e 0x4ac50081710ec5 0x6c40d9820f0292) (w 0x177c471829f0542 0x11ec15c885b0a96 0x73c55482cd0ec2 0x1d4c3af86ad00aa)) (q (w 0xf940d3802f0eba 0xe6c3ac844d0722 0x27c1f483e1073a 0x6e003832b0eae) (w 0x1b34013c4010ecd 0x1d6c003801b01fe 0x6e04c86cc800f 0xf9c21b82bb1211))) (q (q (w 0x35403586e90eb2 0xdb4228802f018e 0xcac3ab809f114e 0x1c39b80490d5a) (w 0xfa415d88f68aeb 0x167e22883e107ce 0x1d44334c1810501 0x106c18180bb0ec6)) (q (w 0x18bc486861f0692 0x1b2e228843708ce 0x1c45384511065 0x1c0c01384688e07) (w 0x1b2c37480fb0d9a 0xdf4036839b0eb2 0x11441b685750b3e 0x12435688a7005e)))))) (q (q (q (q (q (w 0x1d5c0038737013e 0xa7a003c75b0656 0x100400d432b8512 0x1d6a00dc76711d6) (w 0x5940e14575886e 0x744365c73704de 0xa240e480b50ace 0x1c07e86e90ea2)) (q (w 0x9c23247038d5a 0x15d406987030c72 0x1d6c06a8759089a 0x3f437480ff0d9a) (w 0xf843ab40278d5a 0x15d448183e907e6 0x1ac3ac8751089a 0x1b343ad80d501a6))) (q (q (w 0x3cc07e86e901fe 0x1d62013c0270d5a 0x1b2a381c44d01aa 0x18e40e481cf0ace) (w 0x1b2e14484651206 0x1b2c070807108cd 0x1d643a885750512 0x35406986e9020a)) (q (w 0x1c3ae8721018e 0x1c0c0138057016a 0x27c3ab40278eb6 0x67c3ac4071889e) (w 0x11943748431086e 0x1854356862f01fa 0xfcc40e83d506ea 0x27c3668757089e)))) (q (q (q (w 0x3e403e809100ce 0xd7415d875b004e 0x1c407c40e1800e 0x1c63ad8007004e) (w 0x11f41c283170eb1 0xd7c28a84a10eca 0xaec25585190ec2 0xf4429b85351082)) (q (w 0x18544148255103a 0x18bc31886cd0eae 0x2440338065013e 0xd843b3801b08d2) (w 0x9c07c807d01c2 0x386038875b000e 0x3843aa80710d29 0x9c07c875b0036))) (q (q (w 0x10044f5401b800e 0x1c605e855a804f 0x3860e581cd0aa9 0x4422bac0bf0ab1) (w 0x203a318c1cb039a 0x86c14046cb8626 0x1d7c08f421b84fe 0x1c7e129855c8e07)) (q (w 0x144239cc0d104fd 0x9fa39ec3b90762 0x11dc39e47458302 0x35404880f88e8f) (w 0x1d2e010830c8e93 0x20760e2894b038d 0x128a284c5090859 0x13c1ae4841826e))))) (q (q (q (q (w 0x2176197831c90ab 0x185e20f8617079d 0x136426a83330631 0x1024159840a90c7) (w 0x84e55a82128813 0x20aa205c04d0389 0x126a415c1d1095a 0x954256853710c2)) (q (w 0x21fe09b81be90c3 0xc6c1aa835105f5 0x10ac4748443085e 0x2e422c80ec85f7) (w 0x110e16782b886a3 0xcec26b48a7916a 0x14e44c082b902ca 0x219423c83b904de))) (q (q (w 0x1f242ef85170a2a 0x2d44938591053a 0xb341f084cd00d2 0x25fc1cd806307ce) (w 0x33c37a82890b9e 0x23bc36e80d90ee2 0x20744c9433b930e 0xd542e481210252)) (q (w 0x173c03183e70576 0x11bc36e842512fe 0x7b412f89811332 0x20ec4c2871d049a) (w 0x173c36e897f0622 0x1c1a2e4c453124e 0x109421185c9132a 0x1c6a2e4c4530dba)))) (q (q (q (w 0x124423c85c910fa 0x114c36e84251302 0x10942668716884b 0x1096229897f0b9e) (w 0x26222e4c0630851 0x10ba45ec6dd124e 0x22f416683e700c6 0xe6c36e897f0b9e)) (q (w 0x10aa45ec5cf0dba 0x4840d948df91d2 0x177c38b8839094e 0x23de0e882a11056) (w 0x264a481c0a10b9d 0xf34017804d11ee 0x1c744818987049a 0xfa420382f7130a))) (q (q (w 0xacc49383df07ce 0x23de2e7897f059a 0x23da484c903130d 0x23de36e85cf0736) (w 0xf7c1f384251211 0xbe44be49098b9e 0x12b424b880b0d06 0x11e4533892305f3)) (q (w 0xe341f083e90922 0x1c5a499c6dd0b9e 0x1c744c3893305a6 0x18c03483e1084a) (w 0xe3421589090576 0x249c47b82b911d2 0xc444c087110b9e 0x22f64bf86dd117a)))))))) (q (q (q (q (q (q (q (w 0x17263fb85c90db9 0x14e44f187f707bd 0x26041cd899711ef 0x1b744bf85cf124e) (w 0x165e2cb86009213 0x180636e839b0b9d 0x109c21584251431 0x225a212c6dd0b9e)) (q (w 0x8f41f381210576 0x9244c289870136 0x20943ff824104aa 0x12b40ee84f70cde) (w 0x1c442e7871d06ea 0x180630088bd0d4e 0x11f4032853d0a29 0x109447482f71532))) (q (q (w 0x1a1c47b8903130e 0xb4c388892713f2 0x173c4bf86010e2e 0x1b742e7839b0dba) (w 0x12ac090885e884b 0x1452300c4a10952 0x180423e87ff80ca 0xee44c287cb049a)) (q (w 0xfa403e88f7080a 0xb4c3438903130e 0x249c36e842508a6 0x217e4bf85cf13f2) (w 0x93429a8121118d 0xae417b87cb094e 0x26dc28a83110a32 0x240c4c383e900fa)))) (q (q (q (w 0x2544c28065099a 0x114c169868710be 0x27e449386dd084a 0x15da45ec97f0b9e) (w 0xbdc15c83110b92 0x217c45e847d0942 0xb4c4fc868711ee 0x1b744bf85cf124e)) (q (w 0xf9c2e4835690bf 0x249c4bf85cf07be 0x2314341897c8b93 0x231e2a2827c917b) (w 0x8bc0f68771132a 0x1f240318065117a 0x1f41f4885f11f2 0x240c4c387cb049a))) (q (q (w 0xc4441d898507ce 0xf7c36e897f0b92 0x109422989270b9e 0x23dc1f384791096) (w 0x1b744bf85cf124e 0xc444c445c990be 0x172416689271097 0x22f636e85cf12fe)) (q (w 0x1a3c47bc06507c1 0xae448484790e7a 0xb3442f8927117a 0x1a3e2e7897f0b92) (w 0x19403489c907c1 0x266c2fc89928e7b 0x248c4cc8771016e 0x261c212845311f2))))) (q (q (q (q (w 0x72450d48bd8502 0x25ba484c1c504fa 0x264c4848771016e 0x26e424e81210252) (w 0x196432a88250ace 0xd5445e81650996 0x240c217898705fa 0x11041f086f500c6)) (q (w 0x114c3e482bb076e 0x1a3c4918999084a 0x172439e885f11f2 0xede2e786dd12fe) (w 0xbe61f482f90f95 0x10ac031833b07c2 0xaec36e873d076e 0x1a3c491842508a6))) (q (q (w 0x173c2e4885f11f2 0x2a6c50c842e8677 0x173c36e833b1302 0x212c15c433b92fe) (w 0x173c2e482cd0676 0xcee4bf86dd124e 0x6ca1dbc8e30361 0xe6c19d44258b76)) (q (w 0x272a19dc5cf0dba 0xf841768441938a 0xe6c06a85bb87ce 0x13c2ee8953013e) (w 0x17263e1833b034e 0xa7a2e7c09f138d 0x195614485dd92ce 0x7140e381c902ca)))) (q (q (q (w 0x1a3e12389908cb3 0x145429ec53d0855 0x254c2e789748dbb 0x10aa39ec5c90676) (w 0x9f4033884b8a8a 0x1b6403e868f03ca 0x1dc406b80f90122 0x6a347c33b0b92)) (q (w 0x35c07c868f013a 0x1a3e19d87710b92 0x3e242fc09f0675 0x29445ec85f1352) (w 0x1a3e19d85c90d1e 0x22f619d85c91179 0x9f247cc24713c9 0x242607c890380ca))) (q (q (w 0xa0c45e80a501ae 0x1dc42e4833b0d1e 0x10b41d98a808d1f 0x237a175c2eb085e) (w 0x18c03387c30566 0x22f608981868767 0x248e40e85f90282 0xbd425086dd08f9)) (q (w 0x1f0c1ae83b30572 0xc44031806700ca 0x27404f89771246 0x172439e868f04be) (w 0xb3c46f42f58676 0x1f0c4bb892305ea 0x18c04e8067013e 0xcec39e868f04be)))))) (q (q (q (q (q (w 0x18c033842f0b92 0xbd62e4833b138e 0x21f21d9c817112d 0xcec07c8479073a) (w 0x21f62e482f5014a 0xf9c1f082bb05f1 0x1f24237806900d6 0x13344d5892310fa)) (q (w 0xcec07c868f04be 0x1cf417a80a50f8e 0x21741ae42f98b92 0x1f2a43ec9d510bb) (w 0x2c444bc6d910c2 0xf9c1f082bb07d2 0x1ac4d585f90476 0x29439e84cd00d2))) (q (q (w 0xcec09080f905ea 0x21cc1f249278b92 0x1a5c44b487386ba 0x225e1f482bb0242) (w 0x1b2c35c81dd0765 0xbe41b088970572 0xf8426689ab0242 0x1ac1f382cd0576)) (q (w 0x172419d80f90f86 0xece17a80a50e7a 0xb400c805d0209 0xecc1ad83131076) (w 0x5f41f383e1059a 0x249c063806b036e 0xbd405282f901f2 0xcec3e185c90e7a)))) (q (q (q (w 0x31c32c86f48033 0xcec07c80b50032 0x1f2200cc68f0b92 0x217c05242f98a2e) (w 0xb5a00cc01905ea 0xbd61f383e105da 0xe6428b43b38736 0x1a3e0c689568b93)) (q (w 0x11443c885cf0675 0x1b2e4a98019089e 0x11443cc88df12a5 0xe6c1f383e105da) (w 0xcec36580f501ee 0x6422784510f22 0x35419d46cb92a6 0x4ec11e473d92a6))) (q (q (w 0x249e04e80f8912f 0xcec3658933809e 0x15a64b28568926b 0x248c20082cf0c01) (w 0xc5c13e87b108fa 0x237c217842b0a8a 0x24d43ab807d0bae 0x1b5403380650f52)) (q (w 0x1b2c02780f90122 0x1b7400c844f0676 0x13c07c806500ce 0x13c2e7833b0d96) (w 0xcec06a833b0d96 0x26c443086d68b9f 0x1a42fc823b0162 0xf9c15d84cd1356))))) (q (q (q (q (w 0x48403583e107d2 0x1bcc069876f0cb2 0x173c22787a3018e 0x3e405a8019089a) (w 0x175e19d86cb009e 0x41415a81191519 0x2c40b0840d04ba 0x25ba0b0c23b026a)) (q (w 0x26c43de824d128a 0x134441d85170dae 0x5843ac89230626 0x19642eb8165036e) (w 0x1a4069876f016a 0x31c37984cd1356 0xfa41f382cd069e 0x3e43db806b07c2))) (q (q (w 0x1e8c19d86cb009e 0x64227844d0b9e 0x21d415d886082c3 0xf841f4816113aa) (w 0x1b2c02780f900d6 0x1b5c22787a30676 0x6de2e78019089a 0x24c427884ad1361)) (q (w 0x25bc26985d509b6 0x1dbc05a87bd08f6 0x12fc4fd836101a6 0x34c02787591246) (w 0x1a44ea82d31382 0x6dc4d8425d80d6 0x59412e823b0162 0xf8432c85d70242)))) (q (q (q (w 0x31c034806b0de6 0x3e4069876f016a 0x275443a87a3009e 0x173c227833b02c2) (w 0x2c63658019089a 0x2c20b0c5170f79 0x173c22787a3013e 0x6619d8019089a)) (q (w 0x1284254815b0279 0x7b440884748163 0x12740b7816d0012 0x6bc0d98231045a) (w 0x177c41c88c51016 0x73c09ec1290542 0x2a7426941b7848e 0xb4c254425d89b2))) (q (q (w 0xa2422386f08b9f 0xc5c3d6816f12c2 0x17560e7842f0856 0xbae1af82eb06b5) (w 0x6ba2ebc2d10571 0x7443a1460183a2 0x4944ab46598032 0x11e417c412b8256)) (q (w 0x1d0c4d584bf0c86 0x16443e442f98032 0x1d6c17c89fb11de 0x6446c80b50dea) (w 0xcec07983e70576 0x1ef4124859085f3 0x113405a89fb0f7e 0x190c23c81608b23))))))) (q (q (q (q (q (w 0x1bcc3ac8591097e 0xaec17c844d0e82 0x1ac4d588d907ce 0x13344d480c700d2) (w 0x3cc05a801901aa 0x95441540f38676 0xbe60e986ae82c3 0x273a2c8c4db09ad)) (q (w 0x16a42aa464382ca 0xa9455582c68b53 0x1b7606d81048d97 0x6ba408c6730a09) (w 0x113435b486191c6 0x113436b48758d72 0x11343a049238db2 0x7b411647418e86))) (q (q (w 0xcec42f80f88e87 0x2a643e740f381e6 0x118a42fc4890916 0x11343ac446383a2) (w 0x643a049358eb6 0x26ec43989f88e83 0xf641e6487385a6 0x16c40d743d98762)) (q (w 0x1f2422687bc8b63 0x174422687be928b 0x12044ab494b8492 0x11343e5496b8556) (w 0xb4c253496d8f7e 0x1e6422887c292df 0xbdc17783e492fb 0xcec39e80f892ff)))) (q (q (q (w 0x3ce19d809f01e6 0x19cc265893b0a0d 0x11bc4b885b30ca6 0x24ee1f489f08e7b) (w 0x3cc19d80f70765 0x5bc39e497192a6 0xf8416884409303 0xb441f2444187ce)) (q (w 0x261e1cd8440930b 0x3d44a9897d12e2 0x254e19d80f301ee 0x25c60b2828312c1) (w 0x181419b84d70a92 0x1d042af831309c6 0x12f41cd82b9022a 0x129c1d8847712fe))) (q (q (w 0x27e442f83e50952 0x3dc017849105a6 0x254c00c804b0fde 0x230a2afc33b01e6) (w 0x12c15c837b13c6 0xf941f383b112a6 0xdee19d80f301ee 0x254c500839d08f5)) (q (w 0x25b40b089aa92fb 0x101c4f189230e82 0xfa44be837b112a 0x254c07b83e707ca) (w 0x5821bdc33b01e6 0x1a5c1f0892307d2 0x1d0419d80f70722 0xedc325439181e6))))) (q (w 0x11b426b849702ca 0xe4415c8a0109c6 0x1d044b689ab095a 0x12c3f7802f1186) (w 0xd5416682bb0032 0x254c19d855f06f6 0x3dc07a858301e6 0xdee19d80f312a6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(3,100066229608502),(12,1433695),(13,12215115830),(19,544988887534764057),(21,134706483552362),(40,11677712430),(56,123615100291544634567647238),(59,127008023109721),(60,103367400751576146292432918),(70,1585320401457315857),(82,14631485535),(84,927841585306673206),(88,1040455772025569454),(110,21475295279),(111,25942769225122153660684405521167855167062856146970),(112,14315123789751940145186),(121,14429569119),(136,14905419600110310195234),(149,2089335797133173826439968243073034),(151,10846928735012546469894),(152,10847144907794660253702),(153,10847144912192706764806),(158,2089261520731074998578950793715746),(159,126456253759655),(176,544992185666625561),(184,264949393987766175309473579014),(186,10994520702001000833034),(187,10994736874783114616842),(188,10994736881380184383498),(191,8966176069101918019757),(201,1360181098931675150),(202,61146942240142593863819813062277922882),(204,18112759891526742782501742838389424141),(207,120960977617055),(219,2089261520731074994070952180129809),(241,99517681959056),(245,103367400751576146292432966),(247,11289668613228204548119),(248,1378164161762459699),(249,1378164162030895155),(251,101167352160406),(262,1040456873416532166),(264,544988887534665776),(265,62476170255734852596722090179832643650),(269,102816485294234),(270,134706416484531),(299,36269877760486248263516184),(302,1058470170803519662),(331,544988887534731320),(332,123617129618052972596756514),(337,55009666837574546872385558),(343,14499591248083033849922),(355,12027664488512367419398),(356,12027736546106405347334),(357,12027736550504451858438),(373,8412701699742960402574),(378,1035946125889749142),(380,837748699420827695),(381,4746658320349571660482336305307784),(383,247615514018881117783834509318),(386,1099011915513651410),(389,12175256455500821782538),(390,32039412254177977467748358),(391,3724368744495445259213762556098501381221564482),(405,175925820260381),(412,194070782279728),(413,1294431),(415,544999333499224152),(424,1288079523287638030),(425,8486326530506415726742),(443,36574286156395327020269648),(445,129207046029407),(447,2028466291749516060052333485178886),(451,1522266157846528083),(452,1522279351986061395),(453,121502545199184),(470,51681006321693),(473,1035948325248549014),(479,13872496536163193389109),(481,10551960998558575091726),(486,8412692695292820635790),(492,8412692696942356586638),(494,8523422707028164534470),(497,972895731106103367),(516,14564376728),(517,932341891634348177),(530,3837283081693209870350),(543,6774859662702258768415708425093199),(544,69823878784448976383066262),(545,8523422699330979070151),(546,1026942225773822109),(549,12323406939214498578502),(561,175925551816729),(568,194620672491619),(569,194621209362531),(570,194621209395299),(572,15705358563),(573,16242229475),(574,16242262243),(602,13208413748962376736809),(605,13282196222757367775272),(606,15638003880),(614,127008023109787),(624,423388948615282714),(627,130307833036972),(644,14765744330),(645,133603280773274),(646,16443400371),(655,1675403390463148084),(656,1675405039931916340),(659,134706416484532),(668,1058466873409683663),(670,134704872964250),(677,3539038),(678,1751936541212622854),(679,1035945575932575886),(680,1769950939722104838),(681,1787965338231586822),(682,14315123789751604543522),(683,282280554242613596177798856738),(684,1823994135250550790),(685,1842008533760032774),(686,15089887040847405711394),(688,3449143),(689,176478864670768),(690,3514655),(691,3547451),(692,684580132400447510),(693,3186959),(696,8966104026902922125513),(697,3514641),(698,122407096840658888262115334),(699,1040449725382910154),(700,3186967),(703,3514649),(705,8080642292014457733263),(706,3514653),(707,100059383775257),(708,108205613165563492789141574),(711,28412671679812289127727118),(712,129206173646957),(713,3547423),(714,14499591230488700059682),(715,12212194965348715659298),(716,14794739135668052885538),(717,3187043),(718,3187015),(719,64987511112390551941013518),(720,3186983),(723,3350823),(724,11031603344631304355874),(725,1094495670428696791),(726,2150183021712667094620374800023562),(728,1445681871819456550),(731,2482270),(733,8412701704141543784598),(734,34458075451054643992690728),(735,963869287847886934),(737,2892087),(739,1292586425678266448),(740,1094498968963571890),(742,3547447),(743,1040455773166624934),(744,6442917943),(745,423371354281492506),(746,36391957340264637571221732213615894542),(747,8523422700980582056135),(750,270248416456818714),(755,57179973812272),(756,14647165200672710262850),(757,247613398103517356855681695750),(758,3318087),(759,3318099),(760,14942313105852063088706),(761,15052993570294320398402),(762,3318109),(764,1035927981598785678),(765,1288077325875011610),(767,2434149150677748508063339809095720),(768,166029410254886),(769,3984933620768070565905),(770,134706416525492),(772,2810191),(773,12322888965331752706122),(774,3514703),(776,3187027),(777,396364600662482975),(778,3383639),(779,232760233695066539720165605402),(780,3837359668178394415152),(781,3514711),(783,3383643),(784,2842911),(786,3514715),(787,247616118703174372530829410332),(788,117660227076154),(790,175925820325917),(792,14905419600110645796898),(794,1630397080600928354),(795,3948026620722459328591),(797,16376553698),(800,1414162721406165018),(801,102814672379947),(802,104575551798932480008347677),(803,13872771265090003206240),(807,13318999609771288756258),(808,3383659),(809,3416427),(810,265738769112735770),(811,3481963),(812,6443229233),(817,126457998663854),(819,1693453523234914400),(820,1058448728716075162),(821,1382641371768242182),(822,3579064711052628934726),(824,57128644878783260614418486),(825,3416435),(826,3449203),(832,299616551824215101230518034457),(834,175929981108249),(835,1040450275608510671),(836,1040456873416392902),(838,133605831139506),(839,2028404386888390116774549011906566),(840,8634058125577939419334),(841,423371354281426970),(842,53332622901327),(844,3407966),(845,1288079525166702614),(846,10551974509357457203214),(847,34760417766588171598618703),(848,6308692016),(853,819742553892372496),(869,247614002861602096447494873094),(878,10201727005),(897,819754099772031030),(911,123617129618052973133660194),(924,986391685037899933),(926,36390740160449585979576165363712606222),(928,14630510638),(929,11437499272096421175334),(930,1058449279075868826),(931,1094503917571219669),(932,120407194804366),(933,32039412254177977467789318),(1012,1094495120471548102),(1013,95667176079409),(1014,1639370194860736556),(1015,11678122033),(1016,1504255607157899334),(1017,196819561537603),(1018,196819561537571),(1019,125359158403281),(1020,8486434619096563007647),(1021,113813010628689),(1022,113813011112078),(1023,134156727763095),(1024,1693419988130136089),(1025,11142315338119512449038),(1026,102816283074587),(1027,11142049619144025038865),(1028,1058459725644046478),(1029,3383655),(1030,3383583),(1031,932357836364963985),(1032,1878064824006098994),(1033,118761685926041),(1034,3481959),(1035,15435898976),(1036,126454038577241),(1037,13577348622738778431536),(1038,1053944579131490446),(1039,86446239720618523519361046),(1040,103366643826839),(1041,19260702768),(1042,3547457),(1043,23689887792),(1044,3449209),(1045,544992185666699311),(1046,423382350740144142),(1047,837722313356206107),(1048,12617998506),(1049,2891870),(1050,1094503917638443206),(1051,114363101986887),(1052,3383599),(1053,1026940026482163865),(1054,15200662105624205197360),(1055,3088737),(1056,1044962122311000233),(1057,1585320401054597151),(1058,423370803921633306),(1059,53332622901328),(1060,1693419988130259032),(1061,120410617651354),(1062,2028448957264014187371642338213922),(1063,2892063),(1064,1026937277300465809),(1065,3506270),(1066,936862535235526815),(1067,51679127060494),(1068,544999332895195192),(1069,3383390),(1070,8634058125027915120782),(1071,125908511481958),(1072,1950085030084952102),(1073,1058470171877425322),(1074,3383611),(1075,1035907085978312785),(1076,711647912471961630),(1077,1914086473058533414),(1078,11806898077660827050040),(1079,1094495670428688586),(1080,59378997100592),(1081,8523422700980246069390),(1082,119856431882256),(1083,3023183),(1084,544992186069549104),(1085,8966158066798841749654),(1086,70730204160225930347012238),(1087,1040428282691272873),(1088,1855597951952076888),(1089,1657384043480358991),(1090,269902968788159846498022473772),(1091,269902968788123804504984715298),(1092,968374535870169230),(1093,1058448728514674830),(1094,11142297321521979711530),(1095,1094477526137757846),(1096,1396182408629731366),(1097,3984857034282886316046),(1098,118211527385238),(1099,1040432681274695830),(1100,133605831123154),(1101,123616539322239865447612450),(1102,2629947),(1103,1445681871819423758),(1104,28411527860064937010446350),(1105,1044962122311065775),(1106,102816283861146),(1107,69823878784447326914666650),(1108,3514721),(1109,2892097),(1110,3481935),(1111,2744623),(1112,3416379),(1113,3440734),(1114,120410416455834),(1115,3481903),(1116,14362075215),(1117,716150962276384814),(1118,128655344099497),(1119,117659421892654),(1120,117661569892447),(1121,15369715807),(1122,3383607),(1123,121508585685146),(1124,544999332492312632),(1125,2629943),(1126,932341340804694166),(1127,1292563883072208918),(1128,3449175),(1129,2810143),(1130,21476286524),(1131,1292563883072307222),(1132,1035928531555958934),(1133,2629726),(1134,6308724784),(1135,1026941125658214554),(1136,423364756406321166),(1137,3547439),(1138,117659958689849),(1139,1040432131183337622),(1140,125359158419656),(1141,117659958714422),(1142,134156726853683),(1143,12214599737),(1144,932341891634380959),(1145,14315123807345938333762),(1146,103366643802285),(1147,118761685926067),(1148,247725470517501974),(1149,133606032556210),(1150,16309330098),(1151,53332622934096),(1152,1589797059895279630),(1153,103366643630231),(1154,117660227199034),(1155,120411020517526),(1156,846779544954421390),(1157,1094504467595583658),(1158,3383631),(1159,2892111),(1160,3416411),(1161,968388282987126926),(1162,1040432130981970062),(1163,8929260079443331440723),(1164,1035930179346415677),(1165,1089973374874959933),(1166,1612355193964904486),(1167,3468240113826888073230),(1168,8633787858466026315806),(1170,1053905541636317280),(1171,100615985512590),(1172,16309330130),(1173,133603012305055),(1174,102816686727318),(1175,102816686727321),(1176,3481969),(1177,932345739924988058),(1178,119858982019126),(1179,175925618925585),(1180,252227420206276622),(1181,118207567044679),(1182,103366643867802),(1183,8486484158686758821927),(1184,3800281511003024400398),(1185,3039543),(1186,133055537627231),(1187,113812742193233),(1188,102816753819802),(1189,119853143236663),(1190,128655545450667),(1191,8633927509641927180442),(1192,1053945129088696474),(1193,14430093407),(1194,16616688732438838669006218255830958086),(1195,247607957051759260403119505414),(1196,1693481561117065272),(1197,13872496542212319518776),(1198,11142315338119445266446),(1199,128649974456375),(1200,270242369075757070),(1201,824250001340702771),(1202,10201014327),(1203,1445688469694529562),(1204,837765196256469035),(1205,29922832695026113985986566),(1206,14630715487),(1207,1044962121573064870),(1208,851274341038809102),(1209,1058466322848465038),(1210,14362984543),(1211,129206979223647),(1212,175929981067312),(1213,1657381843986931729),(1215,128107534688406),(1216,36390740160449585979594182511202525198),(1217,1058448728581857422),(1218,1040450275608436886),(1219,8523422703179806228630),(1220,1026941125658230984),(1221,100615380738099),(1222,1842027226665984034),(1223,120960977158227),(1226,120960977617083),(1230,103915594293390),(1231,96218677321870),(1232,11585073225236054728730),(1233,1950091627960090666),(1234,1026941125121343642),(1235,119859250454586),(1237,126458467762271),(1238,128657491050591),(1239,282280555275775397087943393346),(1241,1058466323049865370),(1242,972895730905194646),(1243,1094495120404332698),(1244,3449191),(1245,1040449725315760270),(1246,1026942225639637192),(1247,8412710711340798976150),(1249,118211594494102),(1250,120410617782426),(1254,100616455241779),(1256,1914089222441615402),(1257,1914056233065988110),(1259,120960976576539),(1260,1094477526070509718),(1261,1094477526070542490),(1262,846817485871376203669716557846),(1263,2941275),(1264,1094495120471548054),(1265,1058466322915647686),(1267,1094498968359362743),(1268,856686849419560108616812060701),(1269,53332622934104),(1270,6308724792),(1271,133605831172274),(1273,7505387856700126030729720984199195),(1274,10551960980964509982742),(1275,68916704768358342830153928),(1276,1040449725517127830),(1277,1094490172064940138),(1278,1693419987324829721),(1279,129207784661197),(1280,129207784562893),(1281,936862535235395729),(1282,544992735825428536),(1283,8707921672962785788108),(1284,12684345392),(1286,51679127093270),(1287,12986944728738332008521),(1288,1585320401457315919),(1289,121502545199192),(1290,423388396711567382),(1291,8560329705972183711912),(1293,21476384816),(1294,10551960996359283400718),(1295,3473502),(1296,11437373169657520209951),(1297,423369154989801494),(1298,129207382008015),(1299,3579091739248066789432),(1300,252563344724350999822212349958),(1301,1585320401457348687),(1302,73450361081876885873598617),(1303,1657384043010449456),(1304,1067482319605629128),(1305,1585320401457348625),(1306,118761685434451),(1307,1612355193965133894),(1308,1044962122311065769),(1309,53332622934095),(1310,1026942225639629000),(1311,11584965138294637936671),(1312,118211594076231),(1313,119303521943644),(1314,1062970472500002995),(1315,104575551798932479471476767),(1316,133605160050838),(1319,10551960978765486702617),(1320,6775131975356348764950071230414920),(1322,133605160050871),(1323,1630361895557636173),(1324,127008761258150),(1326,986391685037965469),(1327,118761685827735),(1328,14497276102),(1330,1094504467595583690),(1331,133605831139541),(1333,972895730301067417),(1334,1044962121573015718),(1335,133605830860978),(1338,12322848430735546228806),(1339,130307833053387),(1340,29319919527915763146113046),(1341,916177787583101432530488442964),(1342,7748434238013682426006),(1343,101167351947414),(1346,118761684885527),(1347,120960977158219),(1348,1094477526137757862),(1349,120960977617053),(1351,522480785271013458),(1352,127008761233513),(1353,102816619479190),(1354,1094478076094898330),(1355,986391685037899935),(1356,1044962122311327951),(1357,1058466323519676623),(1362,8412701696994047139994),(1363,6937391252185562137352696987500616),(1364,127008090284239),(1366,133605361270971),(1368,10551947485560669921311),(1369,133603213525146),(1370,13761721485134651785282),(1371,129207314800733),(1373,13355924648406880313355),(1374,133605428519069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27e4344839d08f9 0x252c4a0439185a6 0x12c43a8741005e 0xede19d80f312a6) (w 0x9041f083e91055 0x1c46c823d00da 0x25b41c889ab076e 0x642c188c30e82)) (q (w 0x3cc4a980f701ea 0x1a42003c37b0676 0xac444a82cd0b06 0x3dc07a837b000e) (w 0x1e4a9833b01e6 0x1d021bdc1ed1301 0x12c43a8391839e 0xede4a9833b01e6))) (q (q (w 0x101e140897104f9 0x11b428381ed134e 0x3d400c82250162 0x2514036837d05a6) (w 0x3dc4a989f9073a 0x6cc2d986730676 0x1d040038121076e 0x24e21dbc0f3005e)) (q (w 0xedc49a823b0482 0x48401789f900da 0x21d43a080f7000e 0xcec07989530096) (w 0x11bc12e89ac876f 0x7fc4d58121093a 0xaec101894508f6 0x236403683e706aa)))) (q (q (q (w 0x1c00c83b70286 0x3cc4a9833b01ee 0x238c1c881b28287 0x1d0443a81430c96) (w 0x1c090804b005e 0x160c19d80f312a6 0x3cc07a80f712a6 0x6445f40078676)) (q (w 0x164427a40f3800e 0xe46105884c8287 0xede06a806701f1 0xa42ea806101c9) (w 0x1bc402c80cb088e 0x16e414182890ae6 0x1eb40b781b112c2 0x111c2164029862e))) (q (q (w 0x50c3d6455f8196 0x178c0b2816f1262 0x1bc4144832b12c2 0xcec48280290abe) (w 0x113c00380a512ea 0x50e1ba80f303a6 0x23140d88643045d 0x239415085df1072)) (q (w 0x3cc0e9809d0eae 0xcec06b80f900fa 0x113c0a18007014a 0x90409089388287) (w 0x10bc036823b047e 0x8fc0ff876c8657 0x6cc0d8812102de 0x1db4141893c8b07))))) (q (q (q (q (w 0x20e42ef8029053e 0xcac18b87ad0b06 0xa607b80f503a6 0xbec21883e908d5) (w 0x12ac4a8806d0856 0x199402d897b002a 0x16e441c85731152 0x113c1ba81d30f52)) (q (w 0x10bc1aa84a8802b 0xa04559806d08fa 0x48409481650f56 0x113c00a81b30362) (w 0x1b4203401583a6 0x3d400a8977085e 0x50c0e980290eae 0x25d405280f306ea))) (q (q (w 0x1c227833b0032 0x13d40b28590802b 0x19dc47189310362 0x1ebc0f685070cf2) (w 0x10bc236837d073e 0x29400c897704ba 0xbee003890501e6 0xdec3d588a70161)) (q (w 0xe541cf87af08fa 0x17543d687570f52 0x1d5c00a890505f6 0xdd40a180f50052) (w 0x25d400c833b03a6 0x113c0798007014a 0x136c1b084f4802b 0x1eb44bb84d706b6)))) (q (q (q (w 0x178c0b2816f1262 0x25d4144829f12c2 0xa607981d1000e 0x50e4ba897705d5) (w 0x29419d80d70f52 0x64c14042fb800e 0x23e42ef81e51072 0x25820c9c1d108c6)) (q (w 0x2743ab437b82ca 0x35c07c807d0326 0x1b5437880290eda 0x1ad402580ff01fa) (w 0x2944ba833b002a 0x5622780f3000e 0x35c07c894d1205 0xa403282808053))) (q (q (w 0xbec00c80d701f2 0xcec00a802f089e 0x292014c007014a 0x64e003833b01aa) (w 0x50e00381430149 0x125425584a50f55 0x132c27b812108da 0x20e43288931035e)) (q (w 0x1ec217dc5df0bc6 0x1bc407d86d504aa 0xbec14f82a10512 0x1eb40b78361069e) (w 0x5401781930286 0x74401489050f52 0xbf419d80f3089e 0x229a17dc00712ea)))))) (q (q (q (q (q (w 0x10ac0db87ab072a 0x3f422386d50d6a 0x1ea414486f101f6 0x1d5c15d87810e4e) (w 0x137c4b541b7924e 0x2c091801d03ce 0x9bc13584c90996 0x20e44328651035e)) (q (w 0x1d5c0db829f0bbe 0xbf417d835d124e 0x1c9c052897505d6 0x64c0a187ad02de) (w 0x24143d48015005e 0x3cc22781d10052 0x1b7200ac0070676 0x160402280c500ae))) (q (q (w 0x154400180970ada 0xa8412a87ca8053 0x2002062c0150cb2 0x15243e5851907ee) (w 0x194441484c909b6 0x5bc06285df0bc2 0x1b6417e83170f8e 0x1bd407d84470abe)) (q (w 0x2944ba833b0512 0x1c00a87a501e6 0xdf41e940c58506 0x1f2425382bb0a2a) (w 0x7b43e285190956 0x232429b812103ca 0xfdc2b488f91056 0x1e9407980a7010a)))) (q (q (q (w 0x20a42ef8615000e 0x31432c829f0bc2 0x48e00a85d10f96 0x3540b78a870995) (w 0x11dc16787c711d2 0xcec25184a708da 0x2944ba87c301e6 0xd44aa4193800e)) (q (w 0x24e4116816702da 0x25dc4d24035835e 0x1c052816f0f8e 0x5b600a87c301e6) (w 0x5b40d8802f0e91 0x48425382cf01aa 0x1f1425584b9006a 0x2944ba882b0a6e))) (q (q (w 0x1cac3e0878501e6 0x177c4628839000e 0x196414f85e11052 0x1ae42e887cb018a) (w 0xcec09186d901fe 0xca455a4035802a 0x199c27984f70a3e 0x79c3e481930956)) (q (w 0x8bc3e2812103da 0xf1c1e4813d0546 0x174401a83ed07ea 0x1f043c280f30f96) (w 0x231400387a50e56 0x178441485df0ca2 0x1d6c14f85e31262 0xd606280150cb2))))) (q (q (q (q (w 0x2c05a802901f1 0x6bc137802f003a 0x103c45c80e70362 0x1e140798007014a) (w 0x20e419d80350e56 0x196414f85df10ca 0x1ae2014c0c5002a 0x3d407b804b0656)) (q (w 0x13d41b0835b005e 0x1f1c4bb84d709b6 0x24c4014816502de 0x2944ba829f0bc6) (w 0x5432c80f3000e 0xa619d8035018a 0x8f401ac0650471 0x19c036823a818b))) (q (q (w 0xbc0a1818481eb 0xa0c0b2819d12c2 0x640ff827d0502 0x5432c87c301e6) (w 0xa4482833b01ae 0x1f1207bc007014a 0x1f1c23e873d0162 0x1f24217831706aa)) (q (w 0x794102806d02ca 0x3cc00c827d04fe 0x294014890501ae 0x25d401780f70eb6) (w 0x3de00a80070676 0x241406b806d1095 0x1c19d80a50052 0xdec140412381ee)))) (q (q (q (w 0xbc07b82830246 0x35c00a865901e6 0x29401489050676 0x35c4a740f3800e) (w 0x1f0c0a1801900ca 0x35c07980f9002a 0x29419d8029120a 0x3cc07c8903000e)) (q (w 0xcec014890501ae 0x1f12003c007014a 0x19c28a40158252 0xa609089cc8033) (w 0x29626a833309b1 0x1aca079c2c30695 0xdbc27b40f786d6 0x4f602188568247))) (q (q (w 0x1d6a0a1c12911c1 0x2dc3774015802a 0xd220b6c76b0e16 0x268c2a5419386d6) (w 0x5d42ac85ae836f 0xa8e38a811e82eb 0x3e217dc29311e9 0x10ba195c09101a6)) (q (w 0x296416a433b80da 0xdee23b84a2869f 0x6fa1cac21f04f5 0x20c21e3c15d02ae) (w 0x139426a43c98526 0x267413f43d382fa 0x8641ca440782f6 0x118e0698770872b))))))) (q (q (q (q (q (q (w 0x15617a813b00a9 0x11ae37f84010d8d 0x12963df84010dad 0x157e3b884370dd5) (w 0xd1a2b4c63f08e5 0xe7417a456d8606 0x10bc4e2831a8b03 0x160e23787608637)) (q (w 0x13622c8c18110c5 0x12b427945b38302 0xd1a2eac1d10ba3 0x1ce2304c3cf0c12) (w 0x8240f74615852a 0x190e2ce855483df 0x194622b83031059 0x1c3a32cc00713d5))) (q (q (w 0xc0c20e46678606 0xbdc17688348cef 0x22b43f887108cf3 0x1c3c17e8457143e) (w 0x11dc27189ff14ca 0xc4c2718a648d13 0x5f425e8a168d23 0xe5c44c46978226)) (q (w 0x1c5416786910572 0x1a2418c439788ee 0xe5c38582bb081e 0x1a24220870e8d13) (w 0x60c09b8a5905aa 0xe5c23b87150546 0x285c17786968883 0x194220811302fa)))) (q (q (q (w 0x1b40fe820300d2 0x281a220c20508ee 0xe7416a82b1073e 0x11dc26784410a2e) (w 0xe7c18c4441872e 0xc6429d85108633 0x110405284d5072e 0x11dc533431988ee)) (q (w 0xe5c38a82d51462 0x1a02220c31914ca 0x18405986c907ee 0x81428b837d00ce) (w 0x4e409b870504ba 0x68429282a302ae 0x146423b84d914ca 0x296438688c10c76))) (q (q (w 0x110417682d105e2 0xe5c23b871d0632 0xc660fc8a6e80c3 0xa8c1cbc5250c75) (w 0x11dc254815b0342 0xe5a220c061106a 0x80c058439788ee 0xac40158a068163)) (q (w 0x144c22084bf097a 0x5f40588517073e 0x12a40ad83970546 0x2c6030883508ee) (w 0xa8a1cbc67f0a3d 0x56c0fe844189ca 0x135403088350952 0x110229dc4770162))))) (q (q (q (q (w 0x135429d85130a4a 0x20d4254815b0162 0xd6a030c47700c2 0x21ac50f40b1862e) (w 0xfdc36c444188de 0xfcc3e5453b87e2 0x1b52340c53b0dc2 0x1b22344c7a50802)) (q (w 0x1a243d846918802 0x1ac1f046d78d02 0x1b7c1f987c88dbb 0x1ce623c85168e2b) (w 0x6f60b2802f0379 0x712030c0610e35 0x1ff20adc15f02b6 0x24b218ec2b1063a))) (q (q (w 0xaf42ff473d813a 0x1d5215ec483054a 0xec2ad45ff8086 0x14ec34447418be6) (w 0x1a2622c8a468a77 0x27a203cc45500f1 0x1014516480188ae 0xf0e22c83c2905b)) (q (w 0x214a22ec45d1439 0x4344b5484b88a6 0x21ae15489ae90c7 0x5d234fc4570d3d) (w 0xb0c15e41758212 0x185e22a8616857b 0x1822095c1070255 0x1144508460988b6)))) (q (q (q (w 0x1126224882c90eb 0x64a0f5c45503d5 0x1144515419388a2 0x18de22b863688ab) (w 0x139a416c04f10f9 0x15bc02341a18342 0x10c421545538aa6 0x21f60cb884c8adf)) (q (w 0x213244ac46f0931 0x4c097489989ba 0xbc09081c4914f 0x274101823e9173) (w 0x230618e82d8917f 0xbf430b482d905a 0x12f2461c35b0576 0x8da25ec4a314b2))) (q (q (w 0x1341ae48e180fa 0x60e0c184d491f3 0x1e52327c64f0975 0x1f9a482c6b906de) (w 0x1f92491c7df095a 0x47a49ac7dd095a 0xd3c25449398fb6 0x250604e8a7e869f)) (q (w 0x1e924a2c09d119a 0x252e3e487b300f2 0x2ca4a6c3030995 0x1d603a806f0762) (w 0x1721d8c3b507c1 0x4d411b43b5809a 0x254e04d823a929f 0x47a4b0c3850a01)))))) (q (q (q (q (q (w 0x7d408f496b8912 0x16662cc85d883eb 0x9f22ecc4ad0a65 0x20c219dc0d90676) (w 0x1ac28b496d8302 0x25de068842c92eb 0x17ca4bdc0630501 0xbb44de497d931a)) (q (w 0x1b224c0c3e107ce 0xbf421749918136 0x265e050823a9327 0x15ba11cc13b0471) (w 0x4e40fa456f86fa 0x27aa0fac23b047a 0x7b4117499987e2 0xe541e3896a9337))) (q (q (w 0x58c01a81f4872b 0x9f20fac1390946 0x18341a649a38522 0x1e6408f49a590a6) (w 0x1e6c0948754934f 0x26ae05b86f29353 0x1eca4d6c46f0f71 0x26aa4d7c7950606)) (q (w 0x5bc3b149ab8182 0x9c36f49b18ea2 0x1b8a013c0070f92 0x47a4dec0bb0182) (w 0x1f3c08f49c18f86 0x6c44578348938f 0x272e17e84c89393 0x1f82430c8610a95)))) (q (q (q (w 0x16ea4e6c7670252 0xbdc3f445bb8732 0xef43ff42ef85de 0x27142dd82ef0572) (w 0x163a177c3990856 0x22c11842f788be 0x6bc00f868e877b 0x1fb4279458f8366)) (q (w 0x126428c88ec8fff 0x15844dc85331122 0x1b5c0b048ed9052 0x13444f349cf8db2) (w 0x364556839f0502 0x27960e8829e93ab 0x27a610180190475 0x1e5200cc0650031))) (q (q (w 0x10c45049f18086 0x282e02180ee940f 0x247a4a5c61b1295 0x1a82508c1cf006e) (w 0x80428a46a18492 0x23de03688f6942f 0x1eb250cc00710b5 0x11b426d84c109a6)) (q (w 0x1c46e4a1d85fa 0x10641c184749457 0x1e8c2cd85e90866 0x1fb418b865b0cba) (w 0x28740cb879109a6 0xdcc1b8836b09b6 0x24c431284f709e6 0x1e9c3c08a1f10a6))))) (q (q (q (q (w 0x1e9400387ad08da 0x13cc1b8887c8bd3 0x17a4515465d89ee 0x177a50ec7b1095a) (w 0x1c4f64a2d9432 0xdc40ca84669463 0x291e1fc83fd0be6 0x146c1b983710be5)) (q (w 0x20a45238849108e 0x214c45989311152 0x11d400387a5143e 0x28c4127898d0c7e) (w 0x1ec439387a70f02 0x85c2ae4a4b943a 0x20a429b8533148e 0x214c45989311152))) (q (q (w 0xa6c00387a5143e 0x1c9c3d387811496 0x76c0eb87b1095a 0x150c4184a1d943a) (w 0x17c2523c18109aa 0x272a525c3f907fa 0x1340e1835b02ca 0x21241d789ea9397)) (q (w 0x83c129865d07f2 0x1e9c3c088dd0542 0x20a42a588250e4e 0x12b427b83731166) (w 0x1e9450f89310f62 0x263433f4a4d800e 0xfe410b851f14a7 0x296e14e85370a66)))) (q (q (q (w 0x13c442384dd1495 0x1e42525ca1f1262 0xd84276836b1396 0x296c12781111496) (w 0x75c0ed873f0d6a 0x29340e481d103ba 0x22cc32b88251052 0x1e9c3c08a1f0a96)) (q (w 0x12b450e846f0e4e 0x28763d280070f62 0x2394447806713cd 0x7c0bc4a638482) (w 0x1e441b089ca94d3 0x6bc53481b29397 0x283e1fe8a0e94d3 0x4ec01ac035112d))) (q (q (w 0x12f445e81be94e3 0x90411c88e4917b 0x44c0fa4a73853a 0x119a0fac13b097a) (w 0x4ca4e5c4551396 0x29fe0d781b10016 0x4ec25e81630069 0x1eac23680359146)) (q (w 0x28b41504a81943a 0x2a04541c8e5145b 0x2a760078130951b 0x177c4628891045e) (w 0x263414281e7053a 0x18fc2d38a8d03b6 0x287439387a708e2 0x23943ab81a70f62)))))))) (q (q (q (q (q (q (q (w 0x1d0c2b441e79502 0x22f41428121131a 0x15842ef81c9053a 0x12fc459885b0d42) (w 0x2a043ab88e503ce 0x1eac23687270f4e 0x1db43d88007143a 0x15a60e88a2a83cf)) (q (w 0x17a22d3c1e70e7e 0xa1c142855d0972 0x1e9c238863f0b4e 0x1db43d88a1d0e4e) (w 0x12e60f3873f03a2 0x58c15080c511c9 0x6bc09084a3097a 0x216c2a585df11c6))) (q (q (w 0x1cfc0e884b902de 0x1eac236876d03ce 0x1b520f3c007143a 0x9044728255125e) (w 0x28642ef84b98542 0x1cfa2d3c1e70f62 0x1eb42d381d1148e 0x14c22f4c1e708da)) (q (w 0x197632e83f90a36 0x224411785a11539 0x14cc10b84fb0aaa 0x76c0e881d714b6) (w 0xfe41c8889089f7 0x132442381210646 0x13ac27784a31396 0x195c27d84ab096e)))) (q (q (q (w 0x1e042a58a1f0b9a 0x17a400387270f4e 0x18bc3ab81db03ae 0xa0c41881650d06) (w 0x1ec450c85df053a 0x28743d581f511ca 0x77435a87a908da 0x1cfc0f381c90f4a)) (q (w 0x1c7a0f3c5a703a2 0x3740fac287050a 0x12f21c8c1d1053e 0x17c20adc4a302b6) (w 0x109c3d144fb87f2 0xd452687aa8b4f 0x1c7e00386a08bd3 0x2c22f4c5e91505))) (q (q (w 0x10cc4f548bd805e 0xc5c2f987a307f2 0x1e043b6825d0722 0x24bc39f87270f4e) (w 0x90412a87910daa 0xa841b8837306d6 0x1ec43d28007107a 0x239406e4a1d8bbe)) (q (w 0x1cfc50c85df143a 0x29fa50ec7ad0bd2 0x2122523c5550b42 0x16844f58a7f075e) (w 0x17cc2aa88e307f2 0x5bc1c882870a96 0x374129824f053e 0x104417e85a68723))))) (q (q (q (q (w 0x1404262843106fa 0x13a432b867313d6 0x287c34c852f0a56 0x1db453187af0cba) (w 0x1c9c3d387810722 0x93c14f800703ce 0xdc43d880dd04a6 0x1c41e87a506e6)) (q (w 0x19942ef87b10f4a 0x28642ef89790d06 0x17a439f87b1143a 0x169e03186688a03) (w 0x13448a84d106b5 0x17a61b083750d6a 0x2c2421c3e91085 0x17a43c84a1d809a))) (q (q (w 0xbec2df45e986d6 0x6217dc25904b6 0xbec29d85350a32 0x90415085e11052) (w 0x11f409d89d91512 0xbee3d8850108f2 0x207229dc39f1329 0x1e4409d8a4d809a)) (q (w 0x298e1ba86b506d6 0x27aa53fc06312a1 0x14bc2f88a8f074a 0x94c32e81110a56) (w 0xdc41b9820f050e 0x1e0441e829f0542 0x177c0f387270f4e 0x221a32ec6830cca)))) (q (q (q (w 0x93c129829f050e 0x13dc27983710542 0x1ebc23b87ab095a 0x140439387a70cba) (w 0x1c50c86650bbe 0x19763d687b10f4a 0x1ec432e84b90ed9 0x1cfa25cca190bbe)) (q (w 0xdcc472839114c6 0x20f415086a106e2 0x1c9c3d387810eda 0x11e450c86830bbe) (w 0x12e43d88501097e 0x29fa1c8c7a5000e 0x239444782fb0402 0x177c1c882a10482))) (q (q (w 0x12e425f847d1432 0x229c24c42fb8a02 0x1e421c8c4ad146e 0x126415f81210816) (w 0x102e25681e7146e 0x12e62aa85a10261 0xa743a18285001e 0x152c51188250b9a)) (q (w 0xac3c8450183da 0x17cc0f28a750a26 0xaec09083f91122 0x1284251884711fe) (w 0x12ac27784b7131a 0x20a414e8a5b050a 0x22cc41285cd115a 0x1ec43c0854b143e)))))) (q (q (q (q (q (w 0x1d5c47285010f5e 0x1cfc3d28491006a 0x75c0e881db000e 0x19763d3872705f6) (w 0xfe4442c32d1109 0x220c22a8847111f 0x714026879106d6 0x205424c840b0242)) (q (w 0x216c50f862f0cca 0x7240f387a70f02 0x1c0ee86b503ae 0xbec0e8873f0f4a) (w 0x119a453c7b1095a 0x102c29b84f1111e 0x202c41489311152 0x177c2f085e30bca))) (q (q (w 0x223e25687a70f02 0x1974453c8a70f55 0x17cc19181928cbb 0x1341fc83fd0f22) (w 0x71442388ff005e 0xa1409d85e9131a 0x1e04280829d0eae 0x75c0e487270f4e)) (q (w 0x1cfc0ee86b503b6 0x209424882fb03a2 0x1ebc50f88ad0a96 0x24c36a45e988ee) (w 0x9044728255112e 0xbec0e8873f0bd2 0xdac16345e98f62 0x19742f488a694c7)))) (q (q (q (w 0x17a63d680070f4a 0x1eac472888f0539 0x1e4409b813506d6 0xa4c148804d0b7e) (w 0x20c40df81c30506 0x1e942f4876d0302 0x75c0e487b1000e 0x77435a81d10e7e)) (q (w 0xb522f4c7ad05f6 0x71452c84a9009a 0x17b45318a4a8cbb 0xe4424c80130b4a) (w 0x287c40a8a370816 0x1e9c3c080070f4a 0x1ad40ed81c903ce 0x12b411285e903ba))) (q (q (w 0x74439f80350f56 0x131a1c8c7b105f6 0x224452d826109d6 0x195c4148501053a) (w 0x287c45988250b9a 0x48400387a50a96 0x1c9c3d387ab0cba 0x76c0eb81c903ce)) (q (w 0x77435a81d10e7e 0x23943ab87b105f6 0x292a280c5e90722 0x263408885f306e2) (w 0x14cc14285ed8a36 0x20a414e840b14b6 0x287c4598825102a 0x12b400387a50a96))))) (q (q (q (q (w 0x1c9c3d387810a02 0x1cfc0ed81d70392 0xbec0ee86b503a2 0xe4447287b10bd2) (w 0x223e21b88fe8a03 0x131c37887a309da 0x9f40b280cd01b2 0x224414181e51062)) (q (w 0x20942e68657053a 0x17a40f3854b143e 0xe4447287570f62 0x197409085010eda) (w 0x1c0e481dd0d6a 0xbec0e8873f0f4a 0x14cc28e85ec8a03 0x2054414840b14b6))) (q (q (w 0x152c50f88b3104a 0x72439387a70f02 0x77435a81db03ae 0x12b41c888e50bd2) (w 0x1c3d885010f56 0xbec0e8873f0f4a 0x211c52b84fa8723 0x13bc25b81111396)) (q (w 0xa7452d828509d6 0x79c39387a70f02 0x1ad40ed81d70392 0x11f427c87b103ba) (w 0x1cfc3d284bf0722 0x152c41282fb03a2 0x22cc4148a1f0cae 0x17a400388531152)))) (q (q (q (w 0x23941018a728817 0x152c412840b0536 0xbec0e8873f000e 0x12fc1c8847908fa) (w 0x18d4418440b8bd2 0xa7452d828309d6 0x1ec40f387270f4e 0x12fc1c8847d09f2)) (q (w 0xbec3d2840b0eda 0x287c32b854b104a 0x1c2f488b31052 0x239409d8a8883cf) (w 0x102c3b681e70482 0x1cfc1c8847d08f2 0x17a425f82fb03a2 0xbee32b84c683cf))) (q (q (w 0x27b21c8c0bd0a99 0xc4c26b440b88a6 0x135e05a88cc896f 0x153227dc1dd0245) (w 0x5940e04501810e 0x2f4020854c8383 0x17b628c89588bd3 0x191231ac37112f9)) (q (w 0xe9c290465d886e 0x1ad62d085548a43 0x1552393c1ed0ba5 0x5bc0db473f8722) (w 0xe1e2f78386836f 0x148628185210a0d 0x15742cd867f08e2 0x147428147578aaa))))))) (q (q (q (q (q (q (w 0x18f631e811108e2 0x229e01f803b0ab1 0x12ea0b3c167035d 0x65c27a84f305ca) (w 0xeac1cb48e58322 0x11dc1a743978aba 0xabc30e840292b3 0x100e2378506855f)) (q (w 0x28e230ec253110d 0x236c06e416382c6 0xc6623b831891b7 0x14cc29b83ab0a3d) (w 0xd6617e83588757 0x11bc34c86530995 0x272e02183c28a3f 0x27ba318c8a70c61))) (q (q (w 0x92437449ef8406 0x7ce33581f29473 0x9f2335c1cf12f1 0xaa41eb4a099412) (w 0x7140284a4b854a 0x72401781210356 0x7ce08581f294b7 0x914531c1d90541)) (q (w 0x22c46b85fa94e7 0x16662cc828e94ff 0x90c2aa4a818416 0x3de1ba80f69507) (w 0x2a3642d85df126d 0x5ec54fc1df0385 0x17fe2ff87049543 0x161e4b285870d99)))) (q (q (q (w 0x2a8e0f081350389 0x12da555c1d111b9 0xf1420d44b789c6 0xc8c1864aaf8c4a) (w 0xa4c14889c0861b 0xc8401f8740956b 0x106c20e83510746 0x27ac48882e30b26)) (q (w 0x10dc34c88ff0a96 0xa342ae47418172 0x214c5578a0c9573 0x104c1e84aaf93d6) (w 0x214c4f58a0d0c36 0x24a649487d68827 0x2afe36282490d59 0x29da4f6c24913d9))) (q (q (w 0x74451744cf899e 0x29de3da8626945f 0x2b0621d84390be5 0x1c72561c28b0539) (w 0x2aba4f6c70513da 0x2ec3774ac58182 0x4e40624ac78f26 0x121c24185309593)) (q (w 0x2b0414c829c9597 0x484120823c8533 0x1d62566c1b30542 0xd42567c7a30116) (w 0x232c1de4ad18aca 0xc8420e48cb8542 0x10d434c88ff1222 0x2b56060875095a7))))) (q (q (q (q (w 0x1f9256bc4351099 0x15ec0474ad992d2 0x1a860e886a08af7 0x2b6e07085a10265) (w 0x1e8251cca390dfd 0x24e256ec7550492 0x211a381c7030492 0x213256fc3ef06ce)) (q (w 0x2b863da87290f06 0x220a571c4330be5 0x17ca548c2bb1522 0xfc074855b15a6) (w 0x5bc51f4ae58076 0x200621b8800947f 0x2b9e05f8309083d 0x1baa0cdc19b023d))) (q (q (w 0x2252574c7791002 0x17643be4aeb8252 0x5bc3f24aed8eee 0x171c1a84aef8efa) (w 0x10c38345c7886e 0x136c4494af18ed6 0x20c209489382ca 0x10043d0441387e6)) (q (w 0x10043be4af38da6 0x2bde20086a295eb 0x1b3a35ec6bd023d 0xdac5794af595ea) (w 0x20ce419846508ce 0x22cc50688d113b9 0xc5c12e49dd8106 0xfcc50989dc95f3)))) (q (q (q (w 0x20a41d7821293bb 0x12b419f8373064e 0x284e42389eb1166 0x3bc075804302d9) (w 0x2bf624f83e695f7 0xf7215ac2b50819 0x1244169885f041a 0x103624584a087bb)) (q (w 0x1dba57fc4ad1409 0xec4293455f8abe 0x24c0fb43b18c0a 0x149e37c811e83ef) (w 0xbba302c3750d49 0x116c07942ef8916 0x116e22b856c81e7 0x27d22b6c44d0cb9))) (q (q (w 0x1164573465d88a6 0x2086032882088b3 0x283a503c45f140d 0x8144ea445188a2) (w 0x193e241864e93ab 0x29da442c4851109 0x114c53c4a0f8f06 0x43e08788e488a7)) (q (w 0x4f2472c10b12a9 0x113c519413d88be 0x117e22685c6889f 0x84a2e3c4571349) (w 0x11343a042139596 0x115e22b8676889b 0x19de35b84370d49 0x1d0627b887701e5)))))) (q (q (q (q (q (w 0x21de0b781d30d81 0x1e024aac36f01e5 0xfc43b849a59496 0x4c365476d8eda) (w 0x11ac37a4a338932 0x29de05b826c9497 0x270251ac3e91469 0x27062df893907e2)) (q (w 0x1efa53cc76d0ef9 0x48448e4ae7886e 0xa424e4b018576 0xf941be82bb0a0e) (w 0x7fc4cb402987c2 0x8041a989d89607 0x134460835c86a7 0x7fc05088d8960b))) (q (q (w 0x24bc09f8a92960f 0x1b411f413f8126 0x4160248104925f 0xa0c2ea84db0a91) (w 0x237433285190862 0x74442d833f13d6 0x1b6c12a88da9613 0xae2585c0511612)) (q (w 0x1b5a586c2cd116a 0x2822583cb0b160e 0x1c2a504c1d103fe 0x4fc5834b0b86d6) (w 0x16c62d8829e827f 0x1ee2583c9191555 0x2c3e3bb8717142a 0x156c571c37315c5)))) (q (q (q (w 0x2c46200846908ca 0x94c127848510f9 0x17541b887f30fea 0x199441e89b901ba) (w 0x216c4598aab0bbe 0xfe41fe84ad03a2 0x40435f487d9612 0x21f643e80509613)) (q (w 0xfc45628ae308d1 0x156c001857d011e 0xf0c01f803b1622 0x214c569862f0aca) (w 0xe0608a1510b6 0x8422bec09b120d 0x8460e880fd10ce 0x89410880030e2d))) (q (q (w 0x1ddc3e687890e5e 0x1b6a001cb070f72 0x37412a82118202 0x211c2ef891910ce) (w 0x79a571c85b1556 0xfa41f888190afa 0x4fc43e800315c6 0xfc41f081e68007)) (q (w 0xc028413f87d2 0x15f62b588f28007 0x23402383730866 0x18bc34a884713d6) (w 0x65c2e8487d90b6 0x17cc4c6855d11ba 0xcfc129824f075e 0x12b43f987f515fe))))) (q (q (q (q (w 0x2b2c45989b90cca 0x2c3a19fc85b0d06 0x1ee41e1887d0012 0xcfc3c487770e2e) (w 0x27ac565837106e6 0x159442d8683108e 0x294c1d5487d90a6 0x2b8e0ee8b0894a7)) (q (w 0x11e1b9857d008d 0x27ac1b88373067d 0xe3c28a433f908e 0x2c1e0508a928afb) (w 0xa7408f8241129d 0x24c4d182830526 0x1b543d481ff127a 0xa741208b028dab))) (q (q (w 0x100436a893d0506 0x216c2ef833f07e2 0x75c1b982988dab 0x237442389eb0bbe) (w 0x96c4a9429990b6 0xa641f888190f56 0xa4c08f86fb028a 0x24f44d18283052a)) (q (w 0x1e243e687cf03fe 0x24ba0a2c6d50e5e 0x28409f83e51602 0xcfc1f483f103ce) (w 0x246236ac8b31372 0x211413781e514fa 0xe442ad80ed003e 0x1c5c04180890db6)))) (q (q (q (w 0xe9446688f30be6 0xf541e7807d06fa 0x1e6c026835d0576 0xd841b8837310ce) (w 0x1a542b2861b0ace 0x214c2a5884713d6 0x1f343c4872f03ce 0x95442c46db8eee)) (q (w 0x15e4422808f09fa 0x107c479801f10d6 0x406184330d3a 0x1e2443e87b9161e) (w 0x15944f587770f9a 0xdcc1b888530c4a 0x237a000c717108e 0xbf416680010736))) (q (q (w 0x134466835b06ba 0x1a541b088670f36 0xf043e781a7108e 0x611286db0142) (w 0x15b41508ae30df5 0x1ee42ef86250482 0xe6c42d8853132e 0x26c09f837d00da)) (q (w 0x41f8881903ce 0xc0a286d50eee 0x30e0ff82808003 0x22041ae41458302) (w 0x185c20f82bb0c3e 0x23a30bc54f05fa 0x283447980090af2 0x1bc43868ad306a2))))))))) (q (q (q (q (q (q (q (q (w 0x214c2b287a30f4e 0x10041fc83fd07c2 0x1fcc19f83e907e2 0x89425688b31372) (w 0xcfe4cc87aa811f 0x10dc19f8a4307c1 0x34c04787b90df6 0x18c05a80d9019a)) (q (w 0x27ea047c00100d6 0x185c5828917097e 0xd84433879b009a 0x2d43dc88470d2a) (w 0x1ac031813f00d2 0xc36a87ab0002 0xeb40ed82988007 0xc06786fb1232))) (q (q (w 0x40358063027e 0x1ddc3e687890e5e 0xa5a001c08f0daa 0x4fc00189970482) (w 0x4034806300d6 0xe223842a8003 0x1d3a047c2951279 0x12bc56b42999412)) (q (w 0x13dc47f83a90962 0x19943178375011a 0x25a43ff433f90b6 0x197c08881af0962) (w 0x2b4c01d88a70256 0x3f438e80c10786 0x1e3c39a833f0d8a 0x159442d86650fb2)))) (q (q (q (w 0xa1c2a588e310a6 0xeb437f8aab050a 0xcfe3a781d10efa 0xc5c3f28ad90a3d) (w 0x1f9c3d8860b0f42 0x10ac55e82fd0736 0xcfc3df84470a12 0x214c1d6860d0dfe)) (q (w 0xa643be874f03a2 0x24e214cc0010fc2 0x1345508aa31346 0x11541ba87a10d8a) (w 0x216c317843711fe 0xcfc04786fe867f 0x4d408f408f83fe 0x95c0498207046e))) (q (q (w 0x1c743d889dd0dc2 0x76c120873d1606 0x5ec46e829d03ae 0x1efc49e82810506) (w 0x89442d85df011e 0xa6400081ff0fb6 0xe8c104897c811f 0x27ac56985d306e6)) (q (w 0x2ec447856d053a 0x177c1448437075a 0x81e429862510b6 0x2b7c1618a750c4d) (w 0x11541d488530c1a 0xcfe34a885b0c5e 0x13dc19684af0c4d 0xdd4023435189ea))))) (q (q (q (q (w 0x15e6143855c808f 0x1f9a30bc4470dfd 0xdf41c2806f0406 0x1cc2a782fd083e) (w 0xf0c03e86e1005e 0x1c7440f84130182 0x15943d882991266 0x81c37f88530c4a)) (q (w 0x1f64047877d0f7e 0x1ce00087350f1e 0x104417f800907ad 0x3cc305845507d6) (w 0xdac34a8adf0586 0x1cd43df80730f42 0x216c31787b10fb2 0x1f84429861b0c1a))) (q (q (w 0x27bc3f340738002 0x207415d81210882 0x2c41ae84790fca 0x113c1b086c5009a) (w 0x1f8442d862f11fe 0xaec4c783ce8823 0x1184362804d06ba 0x104e218836106ea)) (q (w 0x102c2e982091319 0xa241d680b71582 0x187e08086c4889f 0x113c37f835103ba) (w 0x211c36b83eb07de 0x24cc38e84110826 0xa643ec878f0e6a 0x186c42d86650f62)))) (q (q (q (w 0x1f84047877d10a6 0xd46039840f0002 0xbc22787490e39 0x3cc19f84550dae) (w 0x1e841b5869515be 0x1834039840f06a2 0x1ec442d88530c5e 0x1f843ec878f0e6a)) (q (w 0x1ce000808f0efa 0x18944f58a350835 0x12c424b40f390a6 0xa1c14284ff0aba) (w 0x107c34988450712 0x1b2c010801f0c22 0xdcc02385f311e6 0x22cc4dc88530c4a))) (q (q (w 0x107c237874a808f 0xf843f3837d0052 0x11c42383e914aa 0xf0c00480f30866) (w 0x159431286731372 0x1a644598a1515a6 0x1f643c7873510a6 0xa606080a10782)) (q (w 0xe6c1f382cd11bd 0x24cc38e80290f7e 0x2840d387db0682 0xb6c02082fe808f) (w 0xb5c38e834b0896 0x1efc530843f0576 0x11541cd83e90752 0x1e8417a836b0d2a)))))) (q (q (q (q (q (w 0x214c317860d008e 0x1df403980a110b6 0x1f6439a8299011e 0x153a023c0010fc2) (w 0x1f40794073862e 0xfbc423408f941a 0x28c38e429986e6 0x262a079c08f01e6)) (q (w 0x283420585d300fa 0x1df437f82890e3a 0xb6e55787b085af 0x1bfc3df843701e6) (w 0x34c06680d90e3a 0x3ce0238001016a 0x21141c2828503e1 0x8400f841f0d26))) (q (q (w 0x17c42f985c10ab6 0xb6c1e180890866 0x1bfc063871d103e 0x2b4c14c85650c4a) (w 0x1cd43d88853040e 0x1df405a87d90f1e 0x10dc51341f18f7e 0x31c12086ff0512)) (q (w 0x2b941e142999282 0x28542b2843306e6 0x1d3c429808f108e 0x2d43ec878f0e6a) (w 0xf841f482990e3a 0x8940f8806300d6 0x3cc000877d0f7e 0x69c014408f808e)))) (q (q (q (w 0xd0414c871d011e 0x7c41f082f507d2 0x18c3f082250f7e 0x3cc3be804700d6) (w 0x33c16b40298002 0x4079802901aa 0x141a000c047016a 0x100a014c10b021a)) (q (w 0x94c5314047870a 0x3ce08086b6811f 0x7c617682f10165 0x253214cc06912e9) (w 0xc5c17542d788de 0xbc6291857c85b7 0x254219fc2030d19 0xeca1a8c0d903fe))) (q (q (w 0x74444f43898142 0x7440d943b381ba 0x836206820c8807 0x13ca206c39b1329) (w 0x58c564441183a2 0x104e0ee85e682c7 0x292220dc4df1099 0xe7c0cf443f813e)) (q (w 0x112e2eb87e8833f 0x119a227c00713d9 0x4043694467800e 0xdac003838a8a47) (w 0x153e00388fe8717 0x1c422bec36b0f25 0x3aa2ebc7b31396 0xeaa2f3c007119e))))) (q (q (q (q (w 0x3ec36c46118cfe 0x93c2aa467f84aa 0x1a760038a428d1b 0x119236ac5870541) (w 0x4a43564465800e 0x1c2db46db8d7e 0x1bc610289508b6f 0x142a1f1c37d07c5)) (q (w 0xdac1a5473d819a 0x1c51d4749800e 0x976236825c8e9f 0x1e8e14e82831061) (w 0x236a3d5c24911d9 0x157430847f3800e 0x1ffe10b85988c23 0x1a82426c0071165))) (q (q (w 0x1a843e5485b800e 0xa5439e46a1800e 0x20ce003883290fb 0x1382440ca190c5d) (w 0x199c38c44e1800e 0x41608280f88ccf 0x3aa44fc0a1047d 0x1c07740eb800e)) (q (w 0xf3e00383ce81df 0x3b2234c00708d1 0x1c07840ed800e 0x236003808c81e3) (w 0x106220ec0070839 0x1c1ea4419800e 0xf5e00383d687ab 0x107a1e8c00707a1)))) (q (q (q (w 0x1c41e441f800e 0xd260038348907b 0xd1a1a5c0070695 0x1c1a64347800e) (w 0x215e0038856869b 0x247a450c0071141 0x1c4fa48b3800e 0x236e0038a22919f)) (q (w 0x152a42cc00710b1 0x1c34c454b800e 0x214e00388528d33 0x294246ec007143d) (w 0x1c42248ed800e 0x23fe0038a0c908b 0xc3a48bc00714e9 0x1c028430f800e))) (q (q (w 0x180e003860280a3 0x211a48cc007154d 0x1c3224847800e 0x110600384408c8b) (w 0xdda48fc007151d 0x1c5274377800e 0x24f600389c89267 0x6da2e9c0070ba5)) (q (w 0x1c44741b7800e 0x147e003851e911f 0x2b12430c00710c1 0x1c0a1494f800e) (w 0x25460038a5a8287 0x1a4a4b4c00715a5 0x1c5084693800e 0xeb600383ac92eb))))))) (q (q (q (q (q (q (w 0x284a393c0070e4d 0x1c57f498b800e 0x265e0038a04931f 0x26924ccc00715f5) (w 0x1c30c49a5800e 0x600380008c33 0x1a524e4c0071519 0x1c14b4695800e)) (q (w 0x21e60038878852f 0x282a4e5c0071429 0x1c10349dd800e 0x81e5688852800f) (w 0x1424f5c62510a5 0xbc01c89ed8386 0x281630d83d493eb 0xf5a504c1c500a1))) (q (q (w 0x65c32748d391a6 0x119a505c4f709ea 0xffc2f9484f909e 0x3f437e43fb87f6) (w 0x904538805087ff 0x28464f2829d141b 0x13d2509c1010df9 0x18bc3328467065a)) (q (w 0x10d42334a1586e2 0xdd402d4a1f86c6 0x288e05b80ec80b7 0x6ba513c3a50bd5) (w 0x5243474a358292 0x6cc0d88023001e 0x164c47180ef01da 0xe6c4fc468f841e)))) (q (q (q (w 0x290e48784669477 0x1fb2331c66305e9 0x5443274a4982de 0x293e51a8a468c9f) (w 0x2094150868f053d 0x29462b280ea8d1f 0x296e41288e31599 0x3c4531c5930a95)) (q (w 0x29d6124876481e3 0x28aa10ec21d0a91 0x5bc4224a7d8392 0x11a4487834a951b) (w 0xa0c515490f86d6 0x10dc1ff86c2951f 0x2a9e2b4874c87ff 0xbce17982ed13c5))) (q (q (w 0x25ea403c1d3100d 0x21741af497b83fe 0x364033831a9557 0x2b160c085f8955f) (w 0x1382566c13b0951 0x96411d44e1870a 0x2b4e05b8a7e95a3 0x107a56bc61b03d5)) (q (w 0x11bc3f24adf870a 0x1886310841e95c7 0x2b96307859301d9 0x2bee0cb818f04dd) (w 0xd2249ec0391279 0x2a142824ae595ca 0x30431083c2950b 0x2bfe04588568c43))))) (q (q (q (q (w 0x1bd2580c2411459 0x2132582c7710c5a 0x10c42334b098cea 0x2c4612a86d2961f) (w 0xa7a589c1810f45 0x24c446e4b1583ba 0xb061608496962f 0x13d258cc61b10a5)) (q (w 0x24c440d4b1b83ba 0x172a40dc8dd145a 0x5f454f4a5194a2 0x2a7e58c83d682fb) (w 0x3b258ec08b11fd 0x10c58fc8530aca 0x204640886989643 0x2372591c8ad11b9))) (q (q (w 0x195c46e49d193a2 0x2c9e0a081be964b 0x2ca624c881511b9 0x54c17483a90331) (w 0x109427a846700b2 0xdd450a805b011a 0x19942dc88a90ae6 0x1660e981b31072)) (q (w 0xd6c1ae83110885 0xdd4233405b90a2 0x8b4105855682a7 0x75c41285cd053a) (w 0x666516854b03b6 0x211a174c2bb0881 0xc0c4e8442586c2 0x155e1418a308887)))) (q (q (q (w 0xe142b9c303083d 0x1d643aa876313a3 0x1c644e8871a9657 0x1c124e8c70b0e1e) (w 0x21dc17c4b2d81de 0x17aa0d9c1b3036a 0x191434483a30042 0x3b4004862512d2)) (q (w 0x2dc47f88530aca 0xbe62a7865905c6 0x7c004816b12ad 0x159447f80ed04de) (w 0x191634c88b110a6 0x21de1f583ef0be5 0xda61b483650be5 0x2c7a597c0650cd1))) (q (q (w 0xa243494b1f805e 0x7745154b318176 0x281650288529667 0x140c8821512ad) (w 0x2b415080ab029a 0x764346400581de 0x2ae14f829d03aa 0x28f2056c37f079d)) (q (w 0x5361ad835d05da 0x279a002c0050539 0x2a2409d806708f2 0x2c9426541d58302) (w 0xf54567870e83b3 0x9243be421583d6 0x1a36436876e87ab 0x21b6582828912cd)))))) (q (q (q (q (q (w 0x21824b3c1ed1089 0x279e3bd87e302de 0x44251ec1010e29 0x298c1e14b25850a) (w 0xa1c39f80ec8787 0x164c0438243048a 0x152c42b8a2d1456 0x9b414285548e7f)) (q (w 0x2a0a59ac0e90a02 0x2cd447f88db0722 0x23962a5856711ca 0xa1c122803d0082) (w 0x177c14f82a10e7e 0x98414e473f9432 0x2a0e0a3814b045a 0x25da59ac0811395))) (q (q (w 0xc5c3fe4977888e 0x2cde57a88748ffb 0x6040e181551115 0xa54064827e9673) (w 0x2cf649184f69677 0x228259fc0430699 0x7445044b41806e 0x12342a44b438392)) (q (w 0x234c22e4b45891e 0x24943e248d38116 0x2d1e1418568924b 0x234432c856f07a1) (w 0x2c5c27b456f909a 0x3de07b8904962f 0x2b42482c18109a9 0xb943274ad183f2)))) (q (q (q (w 0x16c60e885b09693 0x25260ab8949023d 0x23fa5a5c13b069d 0xd722f4c8570bd2) (w 0xf3a197c35f065e 0x2841f3435f86fa 0x8fa5a6c2d3073a 0x80400c89e91292)) (q (w 0x1ac54a89db033a 0x43ca49e9942e 0x239c3f98050942f 0x90411a8a170402) (w 0x7542d88050846b 0x484141897b02ca 0x208410082350476 0x75610082350476))) (q (q (w 0x14643c883f71191 0xa0c3cc89e90142 0x96c36987a11042 0x87c4bd819d134e) (w 0x276454482411042 0x25ac47d41d583aa 0x8044ed819d1292 0x144a0cec21f02ae)) (q (w 0x27a210fc2010a7e 0xeca11ac4890a7e 0x127c5558241005e 0x5fc06c805106a6) (w 0x25ac11a8a9511ea 0x48424489e90442 0x80411f823b02ae 0x87c14c8a9482af))))) (q (q (q (q (w 0x87a0abc15702ff 0x7540ab8821046a 0x8fc0ce8a9482af 0x139a0cec2010476) (w 0x11920d0c1a10792 0xfc423441d587e2 0xacc1c688de843f 0xe6457e84788443)) (q (w 0xa5452e42358b92 0x7de12c81f68567 0x2662110c2b70441 0x4242d642b781ce) (w 0xe36027882c86a7 0x8521d9c2a9144d 0x63c52442158782 0x127e050866287ef))) (q (q (w 0x25aa273c0ff0d5d 0x1c122d6c2930522 0x25441de45b18492 0x198e05d86f4877b) (w 0x2ca23c8cb2312a9 0x20b63e287c9124a 0x232636782550ef9 0x23ee420815f10fd)) (q (w 0x1daa4a4caa100a1 0x255638587930182 0x145a4b5c0c10ae5 0x206a4bdc39d040a) (w 0x205c323499983ba 0x16c438e46478f96 0xf561ea8750934f 0x1a9a17cc43705f1)))) (q (q (q (w 0x27c438846a783ba 0x1e84579816093b7 0xf3a0b0c79b0da6 0x24c44b49e98586) (w 0x21344dc849c93e3 0x1d840458716942f 0xc8c153830e944f 0x22c4674a49868e)) (q (w 0x8c0c5835294bb 0x1c72011c26d04d6 0x28c364c6c904aa 0x254e120823b12a6) (w 0x37a4c8c0a31321 0x2d3439c40df85c6 0x1d02171c203073a 0x25e43f24739895a))) (q (q (w 0x22643f247418ec6 0x12c425787350f1e 0x13dc27a8483095a 0x115e4f584568963) (w 0x28da44cc3030691 0x1baa4bcc2c308de 0x1dbc4dec0b9137a 0xa2437749ab9356)) (q (w 0x2bf60b7879c9543 0x1d62594c16f0d25 0x22c3b34ad595aa 0x2d461b78b1a969f) (w 0x125a5a9c1d109e9 0x1a543e54a339466 0xb0c2204b558f42 0x24ac3d881210fce)))))))) (q (q (q (q (q (q (q (w 0x2741208953046e 0x3f436249538e3a 0x9543634b578dfe 0x2d6616f85f28d8f) (w 0x91407081670aa9 0xca426241678486 0xb9c44243218642 0x1bdc372805896b7)) (q (w 0x18c47340598dda 0x11dc14c4b5d8406 0xe3c20283e096bf 0x2d8e4b2829c96c3) (w 0x2d963bc846f0eed 0x211a2c1c5830ec5 0x5bc4464b6787e2 0x2a6c17982b896d3))) (q (q (w 0x2dae306834c9537 0x234a5b6c2050cd1 0x224c26c48d3805e 0x19e415c489389a6) (w 0xdb442346798e8e 0x2d40f28a8c8e8f 0x2dc6060841e96df 0x2c242834b73870a)) (q (w 0x65c2cb830a9613 0x1a3a185c485064a 0x1e9a01bc1cf006e 0x12043da87d512c2) (w 0xfc41e74325890e 0x214c423894a8b2f 0x1fbe3f78a2c8f4f 0x152a4a5c255052d)))) (q (q (q (w 0x7741d64037806e 0x2dd60e8861892c3 0x26ca061c0d90185 0x2cca5bbc06700c6) (w 0x22c54f4b798506 0x7240e889ec96f7 0x2df60ee8a2c93db 0x211a08ac11503c5)) (q (w 0x1bd20f1c1d11036 0xaec4694b7f8002 0xe7c29e851091a7 0x3d451c453d8532) (w 0xfa44c74b818482 0x90411e8a389707 0x2e1e1f88296970b 0x173415083bd08b9))) (q (q (w 0xa5a1dec8250b26 0x1bfc35286051332 0x21ec1f34b898dea 0x3fc5c4487b873a) (w 0xa144b4897c9713 0xa0c13e86eb137a 0x2e243718a31145a 0x1bb437286f71702)) (q (w 0x23dc1cd86f300d6 0xff40f38095027e 0x1bfc1f8846b07f2 0x21d2235c6f507d2) (w 0x1bea455c0dd1156 0x25044738241131e 0x27423586ff00d2 0x1bbc34a86f492fb))))) (q (q (q (q (w 0x274235897d119a 0x1a9402c86f492fb 0x93c5c280ff0242 0x3e401787f30d8e) (w 0x250202cc09d0dfe 0x25f437380590482 0x1664be86e70fe6 0x11ac37f82970de9)) (q (w 0x16602c8a3908d7 0x28e4049889716fd 0x1bfc23582410d8e 0x74452d854a88d7) (w 0x149c0c48111114e 0x7dc04980011592 0x1b8c37686e50dee 0x93c363824100b2))) (q (q (w 0x1bd451c86ff04a6 0x1b9c3f9846b0dce 0x774360405988d6 0x18bc48683468127) (w 0x11ae040869a83ef 0x149e1ce809f13f1 0x1cc234dc02f1305 0x1a96084810d129a)) (q (w 0x115e3e384570f29 0x70a19cc33908cd 0xb0c0f346c18092 0x1b43f380550882) (w 0x28c412089531256 0x48409d87e1013a 0x1f9436081bf0386 0x23c43d0877d04ca)))) (q (q (q (w 0x2b6438e81650392 0xd2c1b687ca8d8f 0x90c08885590022 0x1d9c3ec878f0e6a) (w 0x48411682330296 0x23c43d081bf13ea 0x152c2e687670392 0x1b021a5c8dd115a)) (q (w 0x1b1453e871d02ca 0x1b0656c877d04ca 0x1b0451586c70695 0x2b640b981650e3a) (w 0x99413387e502d6 0x434263434b8efa 0x93446b410d8212 0x54a360c0811266))) (q (q (w 0x1d320e9c1d31202 0x1f9c36f82550fe6 0x1b9620087e68d8f 0x211c21983670be5) (w 0x22a450f83fb0cb2 0x94451643fb90a6 0x9144ab41cd839a 0xd46058835084a3)) (q (w 0x1b9e1b081e30fcd 0xa34128876506a2 0x1f2436381010dfa 0xbc3f98569041e) (w 0x10c3cf803f0076 0x7443c6854b0d1e 0x9463a687d50e66 0xd463a686e70f91)))))) (q (q (q (q (q (w 0x2c44f3814912ad 0x9443bd828706a2 0xbc3f98569041e 0x10c3cf803f0076) (w 0x7443c6854b0d1e 0x9463a687d50e66 0x28fc0a482290b79 0x1d343ea87e313ce)) (q (w 0x2d4a1a8c77b1396 0x197c47987ed06e6 0x1a2421988a70a9a 0xd4425f835b05fa) (w 0x214c312877b050e 0x1a6445888dd1262 0x83c3e48a19142a 0xec01787f30ad2))) (q (q (w 0x1a3c021879f007e 0x1ccc0e8878d0a96 0x29a21a8c74d0faa 0x15642d781110292) (w 0x197e46e88b7097e 0x6bc27984c30839 0x5240a884370172 0x197c3f18111051e)) (q (w 0x24c442986250f92 0x15a410788dd116e 0x1a3c01f803b0fe6 0x1ccc0e8878d0a96) (w 0x97c2ed874d0faa 0xa3450941af86a2 0x6bc3a685690d8e 0x1a3c12888a70f7a)))) (q (q (q (w 0x1f540e8878d0a96 0x23ca0d7c7330e9a 0x2c5c42383a105ce 0x15340d7836110a2) (w 0x10c01d803f0f3e 0x28642a58a150d1e 0x1f543c6873303a2 0x6be3e4874d0fae)) (q (w 0xbf42188a430691 0x109a128c42f0856 0x203417e862f161e 0x94405a80ed15ca) (w 0x1e34399803684a3 0x1d340d786c30faa 0xb9c0a8841a835f 0x23744988b1716a6))) (q (q (w 0x1c6c07f86c6851f 0x65c5ad41af835e 0x2345a984f70752 0x73c31c866f02a6) (w 0x14bc3f3435186ea 0x12fc1a88825126e 0x1d343c687c9154e 0x221a20dc1af0d86)) (q (w 0x106c3018197065a 0x83c0e787d50e66 0xd44412893702a2 0x1e343e48aa7097e) (w 0x153c0d786c30e9a 0x6bc36187c906ea 0x106e1fe87e686a3 0x1f241ba8351162d))))) (q (q (q (q (w 0x1d340d786c3039e 0x2341d4828e86a3 0x73c1ba8a1502a6 0x83c50c862f1392) (w 0xd443f18aa71392 0x1d343e481af0d86 0x6be399878d0faa 0xdd442389990fcd)) (q (w 0xa5a1a8c6c3051f 0x10044a5441d8802 0x130e1f88694884f 0x1b0c4b681011235) (w 0x6bc14187c9051e 0x1b7c21387c8851f 0x294a147c7e7051e 0x109e3ea87330536))) (q (q (w 0x19a22edc329110d 0x180e0d7806501a6 0x28141b082bb10a9 0x1c5403e81af108e) (w 0x197e048809f0f5e 0x19643a383ff0f79 0x1c5432f879f155e 0x244301809f0f5e)) (q (w 0x19450d827887ff 0x2d401781c30392 0x286447f88570bbe 0x1322301c07d035e) (w 0x10c417e854f09da 0x2e43de8995085e 0xa0c14a8a2b0dfa 0x237447f86571206)))) (q (q (q (w 0x1f8c03e806300ce 0xffc38d860302ca 0xffc03285a687ff 0x1c6a1ffc7c9035e) (w 0x24603e809101de 0xa142aa814f0755 0x1c7c51888290322 0x19ec3ea8733109a)) (q (w 0x72434d80ec8757 0x169e2a58a2b0b26 0x211a10cc21911cd 0x1042ad46038dca) (w 0x23744568899007a 0x2374456845b16b2 0x247417382ae8cbf 0x180c16987df0936))) (q (q (w 0x1e7c42689b90f5e 0x153c1d484350cbe 0x1ccc3c687d5108e 0x4845558a3d0576) (w 0x197c3cf840f038a 0x1bf407e871b0fc6 0x153c1d48435086e 0x1ccc3c687d5108e)) (q (w 0x197c3cf804d035e 0x1f543c687330fc6 0x1c6c21a83a9035e 0x153c21b86fd01fa) (w 0xa3c349449b908e 0x594301c77b0182 0x6bc02681c31306 0x5940c086028cbf))))))) (q (q (q (q (w 0x10540c94603835e 0x180c0e1802f01da 0x1c6c24d865f0f3e 0x237445681af01fa) (w 0x10dc37e88530aca 0x220a1a8c3510a9e 0x137448b8a570926 0xd1404883e48927)) (q (w 0x24626084970576 0x2643bd85e90e35 0xaec1f2807d07fe 0x220c47980910fe2) (w 0x1ccc3ef89230926 0x21344dc87d50f1a 0x195c4568a190cca 0xfa4429856511ba))) (q (q (w 0x1ebc1fe854f0752 0x1f9c20086df07e2 0xeac0cc4091908e 0x23b40c9859d12a2) (w 0x237445687d50e66 0x20f442383fd07e2 0x14221d5c2491432 0x1d941d5849385fa)) (q (w 0x6bc0488491006a 0x1f8c23e854f0862 0x2463f383510f7a 0x189c088824f1585) (w 0x75c0ed84dd0be2 0xf7459e892309e2 0xff43d780910f3e 0x1e3439987e707e2)))) (q (q (w 0x286433285df0faa 0xd44423854f0752 0x29d2048c7e308fa 0x1f7c1478a311422) (w 0x1f543c687e7032a 0x12fc50c86650bbe 0x153c1d480910836 0x225c0004091908e)) (q (w 0x1d94120809b051f 0x7240d7871f145a 0x1b7c1f887af0122 0x2463f388470802) (w 0x1f9c38f892d0ec9 0xd461ff8a2d0482 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15436537953),(1,120410617389210),(2,3568508561317665567577733999289327069268459530),(3,30226724568579882954801181),(10,1035927976296177703),(12,16376553623),(13,12215115830),(17,52174349017582079009859655311515041832),(19,1089954680828477532),(20,203417369329699),(21,134706483552362),(26,127008761110703),(27,3689646078158121984017),(35,111829881547431942942285874),(40,1425454),(42,532377693099126095157727985807),(44,1277980),(45,69823878784447326914224270),(48,1058472916629209118),(56,123615100291544634567647238),(57,8671005662968670707854),(58,64382089098023535004270728),(59,127008023109721),(60,12618090910408166268950),(70,193520556769297),(71,175929980952593),(72,133048558166096),(73,128652524994609),(82,129207784546474),(84,927841585306673206),(85,117277610963816738579562513),(86,465522895143708307142464802077541291606022),(88,1058466322915647630),(97,120409074098346),(98,12349530278),(110,21475295279),(111,3166841946426044148030950735741819418986127386),(112,14315123789751940145186),(117,157232243359766),(118,157232243359758),(119,157232243326990),(120,17044175241230),(121,981871040697942032),(122,14161477815),(123,13825605713),(130,6457076583911337951382),(134,199018853261347),(135,13578425000093626638381),(136,14905419600110310195234),(138,12148154512),(145,1657381842778980369),(149,255045873673483133110347685898),(151,10846928735012546469894),(152,10847144907794660253702),(153,10847144912192706764806),(158,43433863667734),(159,945838393240854617),(161,463901001410535438),(162,1058448729051619482),(166,8412710712440176369806),(169,193520556802065),(171,133603213631566),(173,1040455770481934478),(176,8486430098999025975343),(177,127008761110697),(179,7870322672225898957079418149060642),(182,7600896314770914394139),(184,264949393987766175309473579014),(186,19949416053143706691256326),(187,10994736874783114616842),(188,10994736881380184383498),(190,1058442131310518414),(191,133605830910135),(193,8707921672960638042284),(201,1504255607157899278),(202,61146942240142593863819813062277922882),(204,34458075469071241793814562),(205,1026919682966642856),(206,1094477526070411414),(207,133605428519071),(208,130307833036987),(215,16241770610),(217,91282533294879697443012622),(219,481918149437308975),(222,792729752825061391),(224,792729752825872427),(230,3154452505),(233,3579082707306444627982),(234,1585333595798208599),(236,58830449360938),(241,66526963695663),(243,1753174),(245,12618090910408166268998),(247,1378133375638200343),(248,7416487435122425118868),(249,34456821090472030252384262),(250,123617129618055172626784290),(251,1589814654229102662),(259,50029859676174),(262,127008761389254),(264,1035914235689615384),(265,7626485626920758319577906935300162),(266,846816880043695580120248672326),(268,8523229028602338467990),(269,102816485294234),(270,8929287102147990094003),(271,1585333595798167632),(272,120410953392282),(282,73450877604221746274427030),(284,1040432681274720431),(296,66196436693305054948745230),(299,36269877760486248263516184),(302,1058456975590146147),(327,828762948495392865),(331,66526963761208),(332,16309305499),(337,810742502202261534),(343,2434136767347830231678982132613144),(345,120409074057373),(346,119310770569368),(347,86445796998759650079006742),(350,297137346941367964621597106216),(352,13208337187768711700553),(355,12027664488512367419398),(356,12027736546106405347334),(357,12027736550504451858438),(363,109412029908202684592807978),(365,8670996655768945770638),(369,1094503366741582007),(372,896279554946818086),(373,8412701699742960402574),(375,1094502817254269082),(376,133605092925618),(377,1058466323519627465),(378,1035946125889749142),(379,2914918868503522131982),(380,247617327665806401165731291165),(381,1914089222441812010),(383,247615514018881117783834509318),(386,1099011915513651410),(389,2211005499581924213504224828604426),(390,32039965665507388009037830),(391,454634856505781752285016908601761049657410),(396,1094503917570941109),(397,1053962723422486682),(398,1053962173465305230),(400,1630361895557537869),(402,1666464917665529957),(405,102815008759950),(407,113813212414094),(412,468427693735149616),(413,120410080772283),(415,133605831139511),(419,1504246261309063238),(420,1504246261309063182),(421,8633913962000344662043),(422,1504245711217672206),(423,1040455773099507878),(424,133053457252400),(425,262473513392659557448776220682),(428,936862535235256395),(431,1540347076943732806),(436,15052993570294656000066),(443,4464634540575601393744),(445,1094503917638443174),(447,2028466291749516060052333485178886),(451,1824007332880351315),(452,1035948325248549047),(453,14831853647),(454,70730646931632093517963423),(456,117570471193471488694116358),(458,8375664084311025746090),(459,289712427268387664956875931682),(470,3959816221),(472,1103514964042612886),(473,247616118444883924500302872582),(474,62871780364736984255660168),(475,120410684514446),(478,1950106471165779999),(479,13872496536163193389109),(481,50031738740750),(483,101716571013289),(484,12550774954),(486,8412692695292820635790),(487,1540279456911474758),(488,1540279456911474710),(489,129207784300717),(490,102266795671609),(491,1540278906820018198),(492,8412692696942356586638),(494,127008761372879),(497,972895727079022663),(507,13429720619805338624043),(509,123314123386406114666496025),(513,166029410222094),(515,842269349196808334),(516,14564376728),(517,53330340937759),(518,120960977658043),(520,202317388120111),(521,57179973812241),(524,1558296054712647754),(526,66526963499033),(527,1558295504352788506),(530,14026547288),(531,931004054019318185163141578801),(543,133605160050847),(544,517972787932479526),(545,486447589735653418),(546,1026942225773822109),(548,1094492921246490777),(549,601708682971479263127449272524),(550,247617327665806394568661524509),(551,100066161819678),(552,1585333595798102089),(553,3579082725447916797974),(554,193520556802127),(555,8634004020802041372698),(556,12765628834200420605963),(557,12322906976431257542726),(558,1288077325875011598),(559,3579078221848289452046),(561,87421577068602),(562,193520556802136),(563,193520556802128),(564,193520556769360),(565,10551947470167238500377),(568,194620672491619),(569,194621209362531),(570,194621209395299),(572,15705358563),(573,16242229475),(574,16242262243),(585,14765744203),(591,1035946125621125294),(594,981868288160776281),(600,911194594874894963669297659948),(602,13208413748962376736809),(603,129206509478058),(604,2069053383298060412922936460328966),(605,13282196222757367775272),(606,127008760987814),(609,66526963753039),(614,127008023109787),(615,130305953980587),(619,932341340804661275),(624,517964540790104090),(627,837756952133451792),(637,202317119479825),(640,117570471175457090184601610),(644,14765744330),(645,133603280773274),(646,16443400371),(655,517972787932512298),(656,112443752355270242096021554),(657,927827844632526872),(659,1094501717474140319),(668,1058466873409683663),(669,133605428519099),(670,16309305563),(677,432),(678,1751936541212622854),(679,6510313552),(680,1769950939722104838),(681,193138595101796550231355113478),(682,14315123789751604543522),(683,1548344),(684,1823994135250550790),(685,1842008533760032774),(686,15089887040847405711394),(687,981886983817895994),(688,3449143),(689,176478864670768),(690,3514655),(691,3547451),(692,491567),(693,3186959),(694,12765583798204147130397),(695,8080367511959618904086),(696,8966104026902922125513),(697,12765628834200420999194),(698,122407096840658888262115334),(699,1040449725382910154),(700,123616354679162591376637986),(701,14462634693044667080710),(702,981897974974726225),(703,3514649),(704,1094501167718318230),(705,8634112154473641828406),(706,3514653),(707,12215058489),(708,108205613165563492789141574),(711,411077715929231053555777641852316439298054),(712,8670987648019868377263),(713,3547423),(714,14499591230488700059682),(715,12618117935304398225478),(716,247606446115881701997610811420),(717,3187043),(718,3187015),(719,64987511112390551941013518),(720,3186983),(723,8670811983985101758490),(724,11031603344631304355874),(725,1094495670428696791),(726,124807254859944),(728,819742001720664094),(729,1058470170803527855),(731,303),(733,8966144560948835467414),(734,34458075451054643992690728),(735,963869287847886934),(737,2892087),(739,409871001766641678),(740,1094498968963571890),(742,3547447),(743,1040455773166624934),(744,1657391190574424112),(745,32989308665882),(746,1657391190574424111),(747,86446239594483646340751407),(748,1693419988130259000),(749,269902968788146322503121567778),(750,270248416456818714),(755,2066283055127776673814),(757,247613398103517356855681695750),(758,1693488165703065656),(759,3318099),(760,14942313105852063088706),(761,15052993570294320398402),(762,3318109),(764,1035927981598785678),(765,1288077325875011610),(767,7600878300365559554063),(768,166029410254886),(770,702640713217220636),(772,26599578134329822517215302),(773,12322888965331752706122),(774,3514703),(776,62476170255734852596577957397422997538),(777,396364600662482975),(778,120409073991837),(779,121510732693532),(780,468427693466714160),(781,3514711),(782,2454441465010640245104871706296354),(783,86321931419664),(784,3357676757270472679438),(786,3514715),(787,247616118703174372530829410332),(788,117660227076154),(790,175925820325917),(792,247607957051781782249547227151),(794,2028481146123219314910669719347234),(795,481935743771099215),(797,16376553698),(798,549957784193497929607120731413282958934050),(800,1414162721406165018),(801,12064621012759039246370),(802,17780452848009836217045239751548067866),(803,1693479915943264352),(807,297137347494716231541116469282),(808,481935193277063182),(809,3416427),(810,265738769112735770),(811,3481963),(812,6510313560),(814,10551974491763392094230),(817,702614324535320603),(819,8634058098081557733406),(820,1058448728716075162),(821,1441218404903411729),(822,3579064711052628934726),(824,57128644878783260614418486),(825,3416435),(826,3449203),(827,8043483056850581823504),(828,8966176092744169758924),(831,716158660535648313),(832,10201276503),(834,175929981108249),(835,1040450275608510671),(836,12765561280205473407007),(838,11806898094157930905656),(839,1072086299601816100144589037582),(840,5829855740962542395422),(841,32989308600346),(842,6510280783),(843,71032915316044996990574763),(844,416),(846,14563418204),(847,4243215057748501389391),(848,6442901551),(850,1630431714076123171),(851,86871082672158),(853,819742553892372496),(858,10884029392041627942946),(862,810742502202146832),(864,4464359791307088150553),(868,86871619608606),(869,247614002861602096447494873094),(874,175934075502640),(875,14362542169),(877,8486322008206566809616),(878,118761685475478),(888,1094503364862263450),(897,819754099772031033),(911,8120623152),(915,517946946456313882),(924,36573806464478870050832398),(926,133603280773277),(927,247611886577249404253492232223),(928,1441280535833690160),(929,11437499272096421175334),(930,1058449279075868826),(932,1504255607157866510),(933,32039412254177977467789318),(935,6510313551),(939,503637843795665278203456558679590902759458),(950,963872582959571002),(968,463918595676708878),(977,175934411194424),(979,8929206034047840157718),(981,127248408177052279909048358),(1012,1094495120471548102),(1013,95667176079409),(1014,1639370194860736556),(1015,11678122040),(1016,1504255607157899334),(1017,458799),(1018,196819561537571),(1019,125359158403281),(1020,8486434619096563007647),(1021,113813010628689),(1022,1058466322848489614),(1023,289708194589033360018655952924),(1024,104576031436796394391986205),(1025,11142315338119512449038),(1026,102816283074587),(1027,1360112928807968785),(1028,1058459725644046478),(1029,3383655),(1030,3383583),(1031,932357836364963985),(1032,63779392602162),(1033,118761685926041),(1034,3481959),(1035,15435898976),(1036,126454038577241),(1037,66526426824752),(1038,1053944579131490446),(1039,86446239720618523519361046),(1040,12617998487),(1041,19260702768),(1042,3547457),(1043,23689887792),(1044,3449209),(1045,544992185666699311),(1046,8929278100439044980774),(1047,837722313356206107),(1048,12617998506),(1049,113259899002972),(1050,1094503917638443206),(1051,114363101986887),(1052,3383599),(1053,1026940026482163865),(1054,1855549573440340016),(1055,3088737),(1056,1044962122311000233),(1057,1585386372356243487),(1058,32438948806682),(1059,6510280784),(1060,1693419988130259032),(1061,28723388447),(1062,420),(1063,157786428899408),(1064,1026937277300465809),(1065,428),(1067,2080555022),(1068,66528238829624),(1069,8120623151),(1070,8634058125027915120782),(1071,125908511481958),(1072,26391433527334),(1073,3652689537967054733318),(1074,3383611),(1075,1035907085978312785),(1076,711647912471961630),(1077,34458075595187426402336840),(1078,460560846263167038119680909338),(1079,1094495670428688586),(1080,59378997100592),(1081,8523422700980246069390),(1082,193520556769359),(1083,123314123386405015691821122),(1084,66527366348848),(1085,1094501717473943702),(1086,16308986013),(1087,1040428282691272873),(1088,353),(1089,1657384043480358991),(1090,32947139713123221101887532),(1091,269902968788123804504984715298),(1092,968374535870169230),(1093,1058448728514674830),(1094,11142297321521979711530),(1095,53332421509149),(1096,1396182408629731366),(1097,71032730740451889146880014),(1098,13208386729564038815782),(1099,1040432681274695830),(1101,123616539322239865447612450),(1102,2629947),(1103,118209782366374),(1104,1771099121151404851214),(1105,1044962122311065775),(1106,102816283861146),(1107,14942159963120948469775),(1108,3514721),(1109,436897547668619311),(1110,3481935),(1111,2744623),(1112,3416379),(1113,252227969492369422),(1114,120410416455834),(1115,3481903),(1116,96768767614991),(1117,716150962276384814),(1118,1058466322915647503),(1119,133602945056927),(1120,70730646931632093518160014),(1121,4219253764885110406635521900691482),(1122,3383607),(1123,121508585685146),(1124,102264782405689),(1125,3209985700644386029599),(1126,932341340804694166),(1127,1288061931101593622),(1128,3449175),(1129,7342448203917374709791),(1130,21476286524),(1132,1035928531555958934),(1133,30790016974870),(1134,424),(1135,1026941125658214554),(1136,828762948696850455),(1137,3547439),(1138,136123914096138964260731154650329780404230),(1139,1040432131183337622),(1140,125359158419656),(1141,117659958714422),(1142,827042477460455760500823244872),(1143,12214599737),(1145,14315123807345938333762),(1146,103366643802285),(1147,14497276083),(1148,936862535235526801),(1149,1040455770481967273),(1150,16309330098),(1151,2080587798),(1153,103366643630231),(1154,1062978719843836079),(1155,120411020517526),(1156,846779544954421390),(1157,1094504467595583658),(1158,3383631),(1159,436897547668733966),(1160,3416411),(1161,968388282987126926),(1162,1040432130981970062),(1163,1504253408134668358),(1164,846849518089030855946956030024),(1165,1089973374874959933),(1166,1612355193964904486),(1167,63779392733266),(1168,8633787858466026315806),(1170,1053968764360220768),(1171,100615985512590),(1172,15369650290),(1175,116010759012502),(1176,3481969),(1178,128658296356969),(1180,98967590600824),(1181,118207567044679),(1182,24181431311148993462222865),(1183,8486484158686758821927),(1184,101167351980187),(1185,3039543),(1186,932346290217803935),(1187,113812742193233),(1188,842268247806033966),(1190,13355924648408021327914),(1191,3579082731498989117471),(1192,3288653839),(1194,8043708259925788049435),(1196,8966176092743230144678),(1197,13872496542212319518776),(1198,11142315338119445266446),(1199,128649974456375),(1200,3959660561),(1201,824250001340702771),(1202,10201014327),(1203,517946396431958042),(1204,53332421484570),(1205,104576031409769848825667615),(1206,129205234262191),(1207,1044962121573064870),(1208,851274341038809102),(1209,1058466322848465038),(1210,252227419736555537),(1211,120410080764061),(1212,108203325485547936780312655),(1213,133605831139515),(1215,128107534688406),(1216,8412710711340798935190),(1218,1040450275608436886),(1219,8523422703179806228630),(1220,1026941125658230984),(1221,36574212364917082023460930),(1222,1842027226665984034),(1223,66527366414392),(1224,968374535332282392),(1225,120410617364555),(1226,120960977617083),(1227,66527433523256),(1228,66526426824721),(1229,11437499272096421175318),(1230,103915594293390),(1231,96218677321870),(1232,11585073225236054728730),(1233,102816485359770),(1234,188030850195478),(1235,100066161795102),(1236,8486430115490425069607),(1237,8043618172539943247899),(1238,8486484121854260568154),(1239,981897975645864011),(1240,8633913996085943459883),(1241,1058466323049865370),(1242,972895730905194646),(1243,1094495120404332698),(1244,3449191),(1245,1040449725315760270),(1247,8412710711340798976150),(1248,963869287847886937),(1249,118211594494102),(1250,120410617782426),(1251,1035926881885814886),(1253,50031738740758),(1254,1035927977906790439),(1255,7895891077218414886959),(1256,7018312956572696246439134701535258),(1257,1914056233065988110),(1258,1094503916765667511),(1259,120960976576539),(1260,1094477526070509718),(1261,927828391099752463),(1262,1288072927291629590),(1263,2941275),(1264,1094495120471548054),(1265,1058466322915647686),(1266,21475328047),(1268,12618036865563303231567),(1269,347),(1270,11409670193),(1271,133605831172279),(1272,1040432681274695833),(1273,7505387856700126030729720984199195),(1275,68916704768358342830153928),(1276,1040449725517127830),(1277,1094490172064940138),(1278,1693419987324829721),(1279,129207784661197),(1280,129207784562893),(1281,936862535235395729),(1282,48384350666774),(1283,2914801762269296582678),(1284,96768164479022),(1285,61146921947822517541241761887934545954),(1286,127005874397230),(1287,65889888668765151050661916),(1288,175937364090940),(1290,226505905512496),(1291,56631426072614),(1292,413),(1294,8670956117324985655441),(1295,1585320401255915597),(1296,11437373169657520209951),(1297,1288061931101593614),(1298,129207382008015),(1299,8486322015906839584791),(1300,252563344724350999822212349958),(1301,491568),(1302,458800),(1303,1657384043010449455),(1304,491576),(1305,59485062437019639940397353020015870024),(1306,11142090152090762821673),(1307,1612355193965133894),(1308,100066027577372),(1309,1040451924875927702),(1311,94904624852840169098043423),(1312,118211594076231),(1314,1062970472500002995),(1315,411078048925814595148352666896638757109794),(1316,55497419007054343473973257905663180870),(1317,85772108242972),(1318,8634008573885262643345),(1319,411078048925822023393198867443441444667426),(1320,170976138706966),(1322,133605160050871),(1323,1630361895557636173),(1324,127008761258150),(1325,15975704609030874193934),(1326,10551929455768729018397),(1327,118761685827735),(1328,14497276102),(1329,287),(1330,1094504467595583690),(1331,133605831139541),(1332,747805852612901954708832616486),(1333,972895730301067417),(1334,1044962121573015718),(1335,133605830860978),(1336,127005942538415),(1337,175925551767569),(1339,11584825526706189361181),(1340,117660227149882),(1341,916177787583101432530488442964),(1342,1450044),(1343,3209985700644520189978),(1344,247606446115877198397983440924),(1345,96725502816238651771805737),(1346,111833608276130740463616023),(1347,120960977158219),(1348,1094477526137757862),(1349,120960977617053),(1350,481917599077490714),(1351,1548336),(1352,111229698818180833809653831),(1353,102816619479190),(1354,1094478076094898330),(1355,986391685037899935),(1356,1044962122311327951),(1357,8670996655769617293516),(1358,10847144907794660253719),(1359,47834259308566),(1360,927827290380279867),(1361,824254950418817166),(1362,8412701696994047139994),(1364,127008090284239),(1365,1053962173465280654),(1366,133605361270971),(1367,1053962723153895575),(1368,10551947485560669921311),(1369,133603213525146),(1370,103916399558752),(1371,129207314800733),(1372,123616354679158742280585245),(1373,13355924648406880313355),(1374,133605428519069),(1375,100065222270992),(1376,123314123386407213708361757),(1378,8671005645374336917646),(1379,8043708243427744768027),(1381,206716307021912),(1382,1040455772025577647),(1383,8043744286519219970071),(1384,1094475326912929942),(1385,26296313544650701335158813),(1386,8043618185727237677083),(1387,15827824379233628250182),(1388,1053944579064004651),(1389,16949685320931284633034605010952142854),(1390,113261912113209),(1391,12765664862997775466522),(1392,539769061058762446553242501160),(1393,1053908291220725859),(1395,981850695974756381),(1396,7018293135022669957784852675117087),(1397,108203104088588605979025455),(1398,13872987473606244515896),(1399,1053944575439527979),(1400,7600896314764337471503),(1401,927825092632322126),(1402,837753100084912186),(1403,5608458783281008812048),(1404,8670987648569691291822),(1405,1414190210337841178),(1406,8634004010904221769771),(1407,47832447049742),(1408,1515568),(1409,118210050850999),(1410,1441254145809711160),(1411,118210050842790),(1412,63228495937586),(1413,927828391167139870),(1414,68916852360328629752225946),(1416,927825094242844729),(1417,1441281085925613624),(1418,21475328017),(1419,6979977264),(1420,343),(1421,202317387923473),(1422,47832447049754),(1423,9596821530),(1424,43433863667738),(1425,335),(1426,122105197404644304371384354),(1427,8486322025807343861928),(1428,481918149437284378),(1429,7018293144695921571928420030791706),(1430,10552357352159087607822),(1431,1058448728514576535),(1432,50031738830877),(1433,491537),(1434,409860005374976025),(1435,12987345580991609167930),(1436,1058448728514699406),(1437,102815747006621),(1439,12322780866295170981919),(1440,1771099121151404851217),(1441,11141234737),(1442,15369732284),(1443,1548335),(1444,297137347494756763937762803746),(1445,8523413693231168676015),(1446,1094501717474140343),(1447,819721108717821975),(1448,202317387915281),(1449,202317387923503),(1450,13825409112),(1451,87419227701264),(1454,1094501715326394523),(1455,133606435250331),(1456,1094492921246458006),(1457,175932061483063),(1458,8634112156672665083962),(1459,66526963753040),(1460,91277847448039477437923375),(1461,1932087675817869326),(1462,1094503914618085530),(1463,806229552631603247),(1464,12765556771658043711519),(1465,104576326557677776622018591),(1466,468427693466714159),(1467,129207314800791),(1468,1548305),(1469,391858252256043039),(1470,458769),(1473,119305132630072),(1475,66526963753016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebc21e83a507a1 0x225c03e809b1396 0x3ec2fa871b0002 0x94c3b286df0222) (w 0xa1c3f3871f04aa 0xd443bd891b0512 0x1f543998659064e 0x24442688d1035e)) (q (w 0x28b41208a2b041e 0xfc404d87ae86a3 0x9e0488461004e 0x6bc14783510fce) (w 0x1f9a1a8ca2d0482 0xd461a887650e3e 0xa5a1d2ca710001 0x4fc14b43ab87d2))) (q (q (w 0xffe000813b125e 0x6bc1ff8027052d 0x9c12083a4804f 0x109a013c7e7035e) (w 0xa7427783bf09de 0x20a401387650492 0x24450c85df109a 0x2013c7e706a2)) (q (w 0x55425340918276 0x9c3e4415582be 0x57e0d18394804f 0x23fc518826311b5) (w 0xd46027834e835f 0x9ea1d2c52b1461 0x4ec0df823902be 0x8e60e8880282bf)))) (q (q (q (w 0xdf421682fd13e5 0x21821dfc003088e 0x237440a889509d6 0x106e591845a87ff) (w 0x109e219843511e5 0x204224dc5c9004d 0x129e0f6896713ae 0x1e543f589af1279)) (q (w 0x14407b87c70d72 0x23433b84648983 0x145e28b80268b93 0x9a2f4c6750ead) (w 0x1ac52045f58a26 0x180e0c087e50882 0x70c0e48b011605 0x9c58381210c06))) (q (q (w 0x13343f0834102ae 0x8a44a882a08c07 0x177c3df88ff040e 0x2aac15d84411432) (w 0x25ec0138207005e 0x2d40c087e508f2 0x1d9c069871d0fc2 0x3643df80cd0dfe)) (q (w 0xa0c2d3465f899a 0xb622d3c71d1062 0x17e4555831d0c06 0x214c2b280ed005e) (w 0x36403180b50b4e 0xb6624880d30e3a 0x239c3d88b1d0ecd 0x1c7416c87e1099a))))) (q (q (q (q (w 0x2d4031806901a6 0x13c077871c85b3 0x215c38e431d805e 0x17e6017804f0b4f) (w 0xa0c2fc8a7d0385 0x20c22fcc2d904fe 0x180e0df81c9151e 0x1efc10382950dfd)) (q (w 0x1b84059883b138a 0x1f6c04580810f62 0xc72059c05f00da 0x2cc11985cb0aca) (w 0x20c414081e500ca 0x13c38e802f078e 0x267c16c81590242 0x2ce30181350ece))) (q (q (w 0x27e43d8808b0bf1 0x23340d1871d164e 0x19403689390ece 0x20c4140821b03fe) (w 0x1efa059c0b305b2 0xbd209ac7e50ca2 0x19402387b10166 0x2acc01387e100da)) (q (w 0x5660f2884d0cea 0x1f940ac831b0f7d 0x10320acc0b300da 0xd3416187b10a8e) (w 0x69449c8b39005e 0x16cc2c8890505fa 0x1e84429860d02b2 0x2acc23d80b30fc2)))) (q (q (q (w 0x566140883103f6 0x86c13f82931271 0x56453e887e8347 0x68a0d2c27f0506) (w 0x6960c081a50302 0x34c38e80b5163d 0xdbc09a41a5834a 0x1e8413e806d0636)) (q (w 0xc7607d86fe85b3 0x34c0178b7905b1 0x12436281a5009e 0x90411b876685b3) (w 0x177c2b2829d08ba 0x286442982830376 0x1b43d8827d0502 0x36418d8aaf0736))) (q (q (w 0x69416c871d005e 0xf1e559802686df 0x23cc31b83a30cb1 0x4405f854d084e) (w 0x22b42b2834d01da 0x214c42b836706c6 0x1e3c017813511ba 0xb6438e87350fb2)) (q (w 0x1f941b787bf0606 0x9a008c7a1034a 0x443e541358b02 0x145429f88208023) (w 0xdbe102839d07ce 0xa64289853f0a15 0x22c2d343a3840a 0x55c3b3871d0f62)))))) (q (q (q (q (q (w 0x11e44bd440d8682 0x694017840d05a6 0x169a206c01105b2 0x1d9a289c02f05b2) (w 0x144c03e808b1526 0x1c74206836f0f62 0x4405981bb05b2 0x96c12c811e86df)) (q (w 0x1d9c37081ff046e 0x1f43ed808b0106 0x9f41418b1484b3 0x2c1c32f804d0d8a) (w 0x9643d88a190bbe 0x6ec16c871d02f6 0x3b212dc0110166 0x141c21787bf082e))) (q (q (w 0xbf412d81e500da 0x214c0ec86750aca 0x173c3f0846f109a 0x9643d88b070cbe) (w 0xb6438e87e5005e 0x2cc0dd817b02ca 0xdbc23e80270022 0xb6438e8857034a)) (q (w 0x4fc2324259805e 0xdbe3538a2c84b7 0x28dc3bb440d934e 0x7b41218022882f) (w 0x1f446d40238296 0x151e48580268a27 0x9a2c0c6910e39 0x7e401343998732)))) (q (q (q (w 0x7f60fe802683f3 0x9a292c525004d 0x145401345118a22 0x11de23b80268a2b) (w 0x11f2102c205004d 0x143c013447d89f2 0xae01580268a1f 0x9a1c7c38f004d)) (q (w 0xe7c01343938726 0xe761ce8026873f 0x9a100c201004d 0x26dc01342038406) (w 0x11ee27c847a8b4f 0x9a2d9c9d9004d 0x299c01345cb93f6 0x17e641a80268b9f))) (q (q (w 0x9a224c449004d 0x1fa4013460394ca 0x18ee31d80268c6f 0x9a328ca55004d) (w 0x15c4013465f955a 0x19be55e80268ae3 0x9a285c50b004d 0x29bc013467b9512)) (q (w 0x1a6e4f080268d23 0x9a177c2ef004d 0x275401345bb8b76 0x6600c80268d4f) (w 0x9a18cc319004d 0x13e41d8453b8a76 0xc1618280268763 0x9a19fc33f004d))))) (q (q (q (q (w 0xbc401346c393de 0xa6614c802685e3 0x9a363c73d004d 0x112c01346df90de) (w 0x1b963d580268897 0x9a21fc43f004d 0x67c01346e78de2 0x87627c821c833f)) (q (w 0x9a1bdc37b004d 0x13e44e846f1952a 0x55e0ab80268dfb 0x20b20cec19d004d) (w 0x8d4013471589f2 0x1c6e47e8026846b 0x9a399cb4d004d 0x16ac013473d90fa))) (q (q (w 0xb8e17180268b57 0x9a3a3c97b004d 0x21ec013474d96be 0x19e633c80268ecb) (w 0xc92293c527004d 0x2db4013432589f2 0x1e365b080268ef7 0x9a3cfcb5d004d)) (q (w 0x13e43d3417f82fe 0x14f629e802689f3 0x9a3d3c8bf004d 0xe8c01347ab92b2) (w 0x9e56880268747 0x44425d818f1119 0xcb417385f10c9a 0x24c445b8b5309ee)))) (q (q (q (w 0x7443ec878f0e6a 0x9a40c5829e8977 0x90c1138555050e 0x9a62b38825048a) (w 0x1dbc3dd816f0c01 0x13ee40b84fa8f5f 0x1f1402a879103cd 0x1ae444b823d01ea)) (q (w 0x69c45d804f005e 0x2c044a04055813a 0x1bd23c8c09d01f2 0x31c0b2824110da) (w 0x2d4069894108c6 0x1e440e480f90386 0x2df435c41c3813a 0x12402a82410f23))) (q (q (w 0x13c43940558386 0x1ec657387ca8387 0x3e451882490349 0x20c4141809f01a6) (w 0x6944af8a30834b 0x1f1a0d2c8310506 0xbc1f382bb0e92 0x2334429860d0f3a)) (q (w 0x604069809f01f2 0x24c51547bd834a 0x1ef4036827d0506 0x3e402481a50302) (w 0x1ea049c0d3013e 0x2bc1dd80e30446 0x42037c3e100de 0x9f41418a310492))))))) (q (q (q (q (q (q (w 0x1bc13e401180da 0x23142ef87a280df 0x6ec16c88910492 0x81423e84a30242) (w 0x4417a806f03ca 0x3e404984bf119a 0x42037c0d3013e 0x34c04f80f9119a)) (q (w 0xb6412489968023 0x12ac07c83e107d2 0x27c037801101a6 0x6ec2ab82788023) (w 0x2c0c0ff8a930482 0x4404f80f90036 0x3544c3401181a6 0x1ee2c38a2c80df))) (q (q (w 0x24e46e846f05f5 0x131a057c79b0f3a 0x237432b8443135a 0x1ecc1f887be81c7) (w 0x1f44738ace834b 0x9e625688948447 0x48409d87af00a1 0x13d45a484f285b3)) (q (w 0xeee017894685f7 0x10cc2abc3730c69 0x28c44238659050a 0xdac3364635945a) (w 0x1dc434a876a8f5f 0x1f260f68a8c8f7b 0x28aa15ac2b10569 0x93c2ab855d051a)))) (q (q (q (w 0x2b043b3829704a6 0x1c843ae846906e6 0x1ba421c83e90ea6 0x11a63ad869d1102) (w 0x2b7a03ccb1900f1 0x2fc076869d8042 0x196416e84270a9a 0x159403c8089108e)) (q (w 0x8543eac8530c4a 0xa1c44d8a2c8faf 0x14741d2852b0be6 0x1240e243a58a36) (w 0x14523efc13703c2 0xdf428847e383ca 0x9ae1a5826a8a23 0x1f821a5c2490539))) (q (q (w 0x2c123f3c77d16d2 0x198c3d947e991de 0x8bc54e822c8cc7 0x1d641e187048fd7) (w 0x1942dd48118ea2 0x119a416c49b0532 0x20b20fbc36b03ee 0x207439b48358ebe)) (q (w 0x8d417b802f0bfe 0xae418883150eaa 0x145415d82ed0772 0x1a438283e70d36) (w 0x2d429d80d500c6 0x1d7c36f842b05fa 0x14643f142358732 0x1d5434a875a85db))))) (q (q (q (q (w 0x2cb2188c3e905ef 0x108c2dd807d013e 0x1d6c23286390b26 0x8d421883e90ebe) (w 0x35438243b9805e 0xee42d380b501da 0x164c3fb814d005e 0x1d7c3ad84650c72)) (q (w 0xc4411a843107d2 0x1a1c5bb8478829b 0x53434d88350732 0x1d541c58234829b) (w 0xc3a0a6c75b029a 0x214c2a7860d122e 0x1d7442383eb07de 0x5340f3840f0ea6))) (q (q (w 0x8d63ad84bf06d6 0xddc28c839f0609 0xf2c3b3875b06d6 0xb0c3b085f90956) (w 0x8d415d814d03ce 0x1d6c1f48424846b 0xe041d7891e861f 0x189c17282c08623)) (q (w 0x1d743b085830622 0xc9c23480db0ea6 0x1d6c1f488470cb2 0x2462160c84d1372) (w 0x4042044311870a 0x11a442383750d5a 0x109a1c5c3e90eb6 0x1d6403f80bf0a9a)))) (q (q (q (w 0x1c1454d885701da 0x280c366847d005e 0xb4c41d83dd06ba 0xdd41b986ad0716) (w 0x214c423830f0aca 0x1c843ae83e90cb2 0x1d543ad875f0ea6 0xb941d287fe80ff)) (q (w 0x265c42c814f0322 0x1b342c386d50d0a 0x1c143eb81e71076 0x23442ef87670036) (w 0x213450c8847086a 0x1d741f487590cb2 0x36c3af87530e42 0x189a187c75b08d2))) (q (q (w 0x161c4ad899705ca 0x11a406d87530eba 0x211c193884d1052 0x1d9c1f4875b0cb2) (w 0xc3c207875f1076 0x1fc54d82c085cb 0x404356836d0eaa 0x1d7c17281e70812)) (q (w 0x211c187840f08d2 0x166203fc75b07d2 0x2dd40cb8151041e 0xdac51780dd13ca) (w 0x18cc4988639104a 0x40423442c190ea 0xdd4356807f056a 0x1fe3ad83e9108e)))))) (q (q (q (q (q (w 0xd423e80d30289 0xb961a8815a856b 0x41416a839503e1 0x19402f85ad02aa) (w 0x1d140df8b3b009e 0x11f40c0888b0cd2 0x41602880d305ca 0x2ad44e08703052d)) (q (w 0x34c418821b0346 0x2ad414b893882ab 0x242436b85870522 0x34c0aa81bb0656) (w 0x14415a8105026e 0x5564828050820b 0x24a20bcc18f02f1 0x1f0a0d1c71b00da))) (q (q (w 0x122424588a30002 0x7c61248b868377 0x1c7c15ac5570a9d 0xa0c14285490862) (w 0x123c14b8a3107f2 0x1e1c396848d08fe 0x47438187db0f86 0xb5608d8225022e)) (q (w 0x1dd416a81bb0ebd 0x11c13184e08377 0x10c422389c70f6e 0x19d409085490946) (w 0x213443086f90506 0x123c24483ad1456 0x45c0e8848d0916 0x1440b7811b023a)))) (q (q (q (w 0x4a4000875e85ab 0x7443e1849110c2 0x116a187c05102de 0xaec1b58601115e) (w 0x128c25087990242 0x1edc18787cf10be 0x5bc3e1848b0912 0xb5616a87a900a2)) (q (w 0x1be414184470a91 0x1f4c16a83ad1456 0x6ec028818303a2 0x46c246848f0912) (w 0x1c7a0d1c1a30eea 0x40a0875f1686 0x1e6435e8a99009a 0x1f6c245845502a6))) (q (q (w 0x44151884b1152 0x122408d811d022e 0x20d1c7c30346 0x28c438181bb9146) (w 0x68c2188b450506 0x46c08e81170916 0x1c0a0d1c4890f86 0x11543cc8a990002)) (q (w 0x1fcc3e1848b0912 0x18bc08d811d022e 0xa8e0d180511432 0xa8c16ac4310a91) (w 0x68c02885690506 0x1420d1c48d091e 0x7c42b4875f0376 0x12242a482830fb6))))) (q (q (q (q (w 0x1f0c246848b091e 0x47408d81a30b7e 0xdd458d41bb822e 0x6ee21881ba8547) (w 0x46c08b811d1381 0x6ec3e186590346 0x46e0008710822f 0x2aaa08ec1e30e39)) (q (w 0x269c3f941a3805e 0xf6c20283cc8377 0x45c15c430f822e 0xcae08b883a8573) (w 0x23a21a8c117137d 0x45c4fb436d822e 0x47e08b811e8717 0x11121cac1170fed))) (q (q (w 0x45c43943a5822e 0xbae08b82ea8773 0x237a1e5c1171311 0x45c1ec43cd822e) (w 0xf6e08b898087b3 0x2a92202c1170b75 0x45c5864409822e 0x109608b844a8847)) (q (w 0x21420cdc1170335 0x45c02d4445822e 0xb6e08b82da80b7 0x2a6a225c1170cf1) (w 0x45c0e14469822e 0x1be08b806e8387 0x28b208bc1171059 0x22c4d2447f8452)))) (q (q (q (w 0xa9c5b844898f02 0xa9454f448b8552 0x1f4229448d8552 0x27ac245435186a2) (w 0x107c26b870888a7 0x123e15482a70916 0x128639d885b0f1d 0x1e12251c7f10f09)) (q (w 0xaa415283cf07e2 0xa942cb44d78f02 0xbcc2b845978552 0xbce1cc83170796) (w 0x1e3a229c4530f05 0xa9442689b9146e 0x1e122d3c7890556 0xa9c152843103ee))) (q (q (w 0x14d428c801883ef 0x1dfc55489f907d2 0xa9c15287850fe2 0x135c1cc85a70492) (w 0x183430d88290f1e 0x1e0a26bc853109a 0x233405a80d5083e 0x12244d2870900fa)) (q (w 0x186c25082a9054e 0x1c22244c8530c4a 0x1b443c1876908d6 0xc3c4b98b2f013e) (w 0x214c2b284a10772 0x122426682d31552 0x2343c2446b8b4e 0x1284235804d0d62)))))))) (q (q (q (q (q (q (q (w 0x2aa41f488531152 0x832235c5a70912 0x2aa4169846b08fa 0x1dfa106c5a70912) (w 0xa9410684898946 0x836429860d054e 0xa9c152846b0911 0x144a235c8530c1a)) (q (w 0x1da4133848f0492 0x10dc3bf86ed0e7a 0x10643c787850fe2 0x76426b8783083e) (w 0x1894106846b0f16 0xa9c15288530c1a 0x83625082a90556 0x1e3a133c477022d))) (q (q (w 0xa941b5860907e2 0x11ae3c082a9054e 0x213446885970f1d 0x1942244c7810f0a) (w 0x10ac06a87091086 0x2434317836b03ee 0xa9415387850fe2 0x12241cc820d0ea6)) (q (w 0x10c41b0835083ef 0xfa4317846486a3 0xbc0768651101a 0x35438483510162) (w 0x14e44d98431016a 0xe643c2820d0ea6 0xb8c0fb877f0912 0x1d4c24481f70efe)))) (q (q (q (w 0xfcc33641f7841a 0xa9c152878506d6 0x2843a942e38da2 0x11ac3c24351841a) (w 0x1d4a1a8c35108d7 0x1d941a8820d02ae 0x128a1a8c20d0ea6 0x1e2451b86490c1a)) (q (w 0xaac15382a506a2 0x1d4c0ab846b0f1e 0xa9c3104351841a 0x1da40fb87830552) (w 0x1ccc46c446b86a2 0x1c24051804f0406 0x8343a9802f08d6 0x28da235c4890efe))) (q (q (w 0x2d43c4841f13be 0xa9405188890772 0x1d4c15482ab054e 0x1dfc0fb8783041a) (w 0x123e235878f0912 0x28dc3c480a10771 0x1c242458623102a 0x12243c7846b091e)) (q (w 0x1d4c15582a50efe 0x1da40fb8783041a 0x7dc229446b86a2 0xb8a229c3510ed2) (w 0x1bb4444878101f6 0x244420f856d016a 0xa943c287f10c0e 0xd443b482a9054e))))) (q (q (q (q (w 0x1c2423581f70f06 0xb8e106875308a6 0x1b443d784010f1d 0x1c24376878501f6) (w 0x244420f848b0176 0xb8c017834d0c0e 0x1e0c1a8876908d6 0xaa415382a503ee)) (q (w 0xaa41558b088177 0x285a05dc1e50176 0x1cea0fbc2ab054a 0x7dc3c488e70fe6) (w 0x8ec11f82410242 0xa2453b40bb8176 0xc541c5842a83ef 0x2aa41ca8576854b))) (q (q (w 0x12340508780854f 0x2ec3a942a980fa 0x8343a982a9041a 0x83606c81448177) (w 0xaa616783130571 0xf4155c0bf01d9 0x125c1f18506859f 0xd3641180ec85c7)) (q (w 0xf6a1a8c36308cd 0x86c08f438b8842 0xe560c08b39080e 0x54a1d9c3b307a1) (w 0x2ec15a4153904e 0x76c2cc8437056b 0x184c0f343db83ae 0x28ea1f1c2bb05a6)))) (q (q (q (w 0x17b42fa44218142 0x1a6c4ff844a88a7 0x112c4c2446b88ee 0xe741f044898572) (w 0x60c09b811e8917 0x2cc43b841838d2e 0x10dc2be448d8f66 0x96a247c659108e)) (q (w 0x1a2c2be88a9086e 0x12345aa853106ee 0x12ac29f80e500b2 0x17c28c818306f6) (w 0xcfc28b830503fa 0xfa414c839d0e8e 0xc4c19a83310916 0x29427181650c06))) (q (q (w 0x173c23584890562 0x2b743f940a588ee 0x21e41b5875a8307 0x96e0e887670ec2) (w 0xdac22a83a90975 0x216c12288ef16aa 0x23743f9820f04b6 0x60c2b488531152)) (q (w 0xac603e83b884b7 0xfbc00e800d1451 0x1e442b88ff153e 0x14c2198c0bb070a) (w 0xcfe259849705be 0x3da182c5250609 0x245c2f5437781fe 0x171c20c841f003a)))))) (q (q (q (q (q (w 0xe141fa83ed05fe 0x2d9c38e43ed8176 0x10665b387a087eb 0xd9c1678501084d) (w 0x214c42386590aca 0xb7c20d43678176 0x11ae05d8461084e 0x29b2244ca51045d)) (q (w 0x21744dd448d92fe 0x14e419b80b08943 0x1a6c09a847908d2 0x1ac03480630936) (w 0x28141a18846866f 0x126e26881be88d3 0x128e220822b07ad 0x2b3409d83551039))) (q (q (w 0xb6c46989e286ab 0x257431888608967 0x12ee05d88dd116e 0x19742c588b103ed) (w 0x138e09d87a689af 0x5c2289c09f0149 0x2ec2ac41718176 0x149605d855a8a2f)) (q (w 0x189a0cac0bb0329 0x2ec2f845318176 0x156605d88f28a73 0x15322adc0bb0be5) (w 0x2ec2a8454d8176 0x15b605d85748aa3 0x5d2038c0bb00e1 0x2ec10941758176)))) (q (q (q (w 0x4ae05d812a8427 0x229a2bac0bb0b1d 0x2ec28045778176 0xe4605d83908a03) (w 0x2b022c5c0bb1109 0x2ec226458f8176 0x7ce05d81f2889b 0x1a2cbc0bb1315)) (q (w 0x2ec34740078176 0x16ee05d86448b4f 0x122dfc0bb11c9 0x2ec39f40058176) (w 0xabe05d82ae8bd7 0xda22f6c0bb10ed 0x2ec17c43698176 0x154e05d855285f3))) (q (q (w 0x37a2abc0bb0aad 0x2ec01b40df8176 0xfee05d83fa806f 0x1f52213c0bb084d) (w 0x2ec31a45f18176 0x1440e481c48177 0x216417688da8be7 0x17d64028a3085db)) (q (w 0x1d922fcc0e71355 0x34c1ca46038142 0x181e0088104872b 0x182614f82650361) (w 0x159441288e301da 0x1a4a309c8530a96 0x44c0a04621816e 0xa740ee8abe8227))))) (q (q (q (q (w 0x152c41281419456 0x11741b0884e8c47 0xe4c1e544b38966 0xf2e1cc842a8727) (w 0x189e4c7893b1239 0x2534262818f02e9 0xe40d844c58606 0x169c2a54631839e)) (q (w 0x804410823a8c6b 0x14d427e822e8403 0x2c0411e45358492 0xa744b1826c847b) (w 0x80c236858884db 0x146428842038d86 0x2aea288c84913d2 0x15442d14307860e))) (q (q (w 0x89c47f412f825e 0xee40f342278ba6 0x191600f83528b13 0x942324c54d0aa9) (w 0xffc049466d86d6 0x61c089881c8127 0xc0c306860a8227 0x2dac429418790a6)) (q (w 0x27c03743ff8586 0x83c173864e80df 0x18bc14f82a110ea 0x86444b460b8bbe) (w 0x193e0f686c08433 0x19e64d0889d0695 0x37a342c501084d 0x153c2058a2b0b0a)))) (q (q (q (w 0x2e406fc84b0cb2 0x8a42fa80ec8173 0x214c2b2847f12a2 0xd24191854e88ff) (w 0xd8e429860d06c6 0x13dc27a81970c15 0x17d62a684268b0b 0xd1c1a4800d05be)) (q (w 0x15ea1a3c2cf082a 0xfe42ac43498aa2 0x1594167850106ce 0x2c84028441590a6) (w 0x1a1e2bb81108af7 0x1a6a345c5510bed 0xc3c554468f812a 0x2074028430f8772))) (q (q (w 0x71c0ae819a8d27 0x11141ad415d838a 0x1a5e4e182b8838b 0x15521c7c38f07bd) (w 0x13402846b183b6 0x1b062ae855a8d7b 0x18d2368c0950269 0xf641f3463583a2)) (q (w 0x287c20a43d987ca 0x1bb650c862f1396 0x10d41a3841511fd 0xff42a785650c1a) (w 0x1e7434a836b10a6 0x272a37cc7d10e62 0x2d42b747038116 0x1c6e02080708e13))))))) (q (q (q (q (q (q (w 0x1994294858b09e1 0x11841fc83fd1432 0x1d0c24a84708e5b 0x163c21a859914f6) (w 0x15742f785390c7e 0x2a1411744958222 0x14cc0a7849503d2 0x1a0c3e887310e5a)) (q (w 0x173434c86731432 0xfe41fe83e90a96 0x17be0c883f10f5a 0xad2277c4ef0a65) (w 0x17bc2a784ef0a3a 0x1cc41fc87411462 0x1a0c2ef82250fa2 0x3422044ef9432))) (q (q (w 0x7b411945ef8016 0x52e0a58a348e5b 0x1420bdc17b00a1 0x2ce40284407880e) (w 0x11a623488568e67 0xa7a39bc287149d 0x14d41e8429f850e 0xf46414856111a2)) (q (w 0x14d642585f115ad 0x3400e83270765 0x215c32c861b05ba 0x1ecc4298a0511fe) (w 0x1e439487b509f2 0xc442ce84268767 0x211c30d81eb05ba 0x1420f5c8530cb2)))) (q (q (q (w 0x20bc3d943119696 0x2b7c3a580ec884f 0x214c312856512d2 0x8e14d802289f3) (w 0x154401e80bd01e1 0x8cc12581310b46 0x152c2e681ed1336 0x3c6045872c817b)) (q (w 0x4c638e89a7052d 0x25a42f680890a49 0x211a125c1eb0662 0x41c0da455186e6) (w 0x1a741e141b58212 0x1d6c3a88ad50496 0x19cc01488530c4a 0x109a2d1c3850d32))) (q (q (w 0x168c04585fb0662 0x159433983250052 0x79c1c288530d32 0x17b647582f68b47) (w 0x225a2f8c5fb1655 0xfc42cb469d82ba 0x1cee12481ae8e5b 0x1d843ae85970ecd)) (q (w 0x1cfe0f887e08e7b 0x1efc3f081870fc9 0x8d43aa41878f42 0x7543d042358116) (w 0xfc4234475388aa 0x1ad635a87ea88d3 0x11d623a85250c7d 0x1a723afcacb0fb1))))) (q (q (q (q (w 0x1d6210cc13b0432 0x1c843a886e905f2 0x95431642f98eba 0xbe617c875a8d3b) (w 0x3b403e802f0431 0x1d96429856511fe 0x1df43a884510829 0x214c4548a1f0ee6)) (q (w 0x1da6280846a882b 0x1f643b387e506ce 0x1dd64298565059e 0x156220ac4150ee1) (w 0x1594167875d0a9a 0x24bc09f477f90a6 0x79a3c0c09b027f 0x1e0e03e808b014a))) (q (q (w 0xc32158c02f0561 0xe142708adf0052 0xec01f83b903ce 0x1894339807d005e) (w 0x214c34c89cb0786 0x5cc2df430d8182 0x1d0c0438287028e 0xf0c33c871f12ce)) (q (w 0x1e743aa8add1396 0x1c943b589550f42 0x152c2e680e70f2e 0x1de03b81e68f0b) (w 0xac64e582b10785 0x1e063d0878115e5 0x2c923c3c8c306b9 0x145c055808f050e)))) (q (q (q (w 0x19dc35c408f8a9a 0x1441a387648157 0x78c2a785650c1a 0x1dc41b5869510a6) (w 0x1c8c3b586778efa 0x1d923c4c76f0ee6 0x3042bd878b8182 0x1e3e03e88e68af7)) (q (w 0x167a3ccc0a10431 0x1e6401780a1125e 0x92c1a440a18276 0x272c01d803f04aa) (w 0x1e2c02886350fe6 0x15ec3cb87250f42 0x167e06082250922 0x1423c5c24f0e6d))) (q (q (w 0x1e543d3cb210eca 0x4fa2cfc0c10b3e 0x1440f3809b0276 0x1a540f18b67094a) (w 0x1e4c3df87b306d6 0xf6a04dc7890b3e 0x105451888db03d2 0xf543b883f90e3e)) (q (w 0x1ef43b5877d0ea2 0x155209fc7730e46 0x7c0ed859f8a02 0xf0c4e58287050a) (w 0x7b42e988450bd6 0x3043ec87350ece 0x1bb41fe83668ba7 0x220c24182fe86cf)))))) (q (q (q (q (q (w 0x106c3f880290b16 0xf941f082bb06fa 0x10403e81e703ae 0x206c30686650ce6) (w 0x2d9c1f483fd07f2 0x1a641e189cb0a9e 0xdac34a88531432 0xc434242ff8ba6)) (q (w 0x1acc0ee834d02a6 0x1b4c55083fd0202 0x193c33c82970912 0x1e843aa8add03da) (w 0x30417f87970e4a 0x16fa17fc09b027e 0xf0c38f803d03b6 0x19e42448287010e))) (q (q (w 0x1cac3e087cb03da 0xbfc3ca875b11de 0x4fe04d813f0182 0x77425280f30d19) (w 0x1c7c34a8249104a 0x1efc3d987590a96 0x26e04d813f0f26 0x3ce0ee83751079)) (q (w 0x1b3c4648af50009 0xcc401781e7061e 0x1dcc1a0849110ae 0x214c2b2857f0e46) (w 0x862002c54b104a 0x3a431a8051009a 0x1dcc05f800500fa 0x286407986af0e46)))) (q (q (q (w 0x92c0f340058efa 0x1f4017803b0772 0x23fc076813f80a2 0x214c2b280050eca) (w 0x1c8c3b983410922 0xfa45548a78800b 0x1600287708497 0x1abc01b8a0d16f9)) (q (w 0x245201bc7230ee6 0x143b742ff89a2 0x1d9409f40058136 0xd0424883c31396) (w 0x1f6439a87cb0182 0x5bc0858a4e827f 0x93c1438325151a 0x27941dc81d1061a))) (q (q (w 0xbc03e805101ba 0x1d9441288e30ce6 0x152c34c83c31396 0x30411283410922) (w 0xfc455481e68217 0xcc614b830d87d2 0x1404d810b027d 0x28b429683b28217)) (q (w 0x2d0c281807d03ce 0x11b413182190f32 0x4ec01a8765009a 0xaa61d082a8827f) (w 0xd741ad8ae10f76 0x28541b0837302de 0x78c0178253149e 0x14431a87f303a2))))) (q (q (q (q (w 0x1adc1438285027e 0x238c07986731422 0x152c50c8699104a 0x14112809b0922) (w 0x1ecc3df87b50e52 0xa5c3b840058216 0xac4085c77d07aa 0x12442d18aa907d2)) (q (w 0x4fe002809b0682 0xa5a158c24b0215 0x1d640f8824900ee 0x26c09f87bf0f66) (w 0xbc1874005800a 0xd9c4e5409b8786 0xdac30584f6827f 0xd9e10c8050869b))) (q (q (w 0x1df21d9c4770069 0x19da244c7a10af6 0x12962bd87730e46 0x93c12982870d0d) (w 0x1443f9857b8ad2 0x1dac4aa83c30eca 0x122425287970e4a 0x19440f3448981ce)) (q (w 0x1e4c34a8b6707d2 0x12243d9857d0f7e 0xfe410583da8913 0x105438f8a3111b6) (w 0x1df439187730d2a 0x12961ea87710ea2 0x1cd43b387830ee9 0x1dfc4b586f88aff)))) (q (q (q (w 0x2941f086a506fa 0x15fc2288b6703ce 0x25a422a83e90752 0x104060836b0d2a) (w 0x18bc4e5807d0786 0x15fe42986251432 0x140414382850d61 0x23bc3ad8a31145a)) (q (w 0x194c2bf872b0f82 0xf0c4e58699007a 0x12960028489094a 0x18943ce84590aa5) (w 0x2df4004878310d6 0xf0c4e5896910a6 0xfe43b587250f2e 0x2b740f8829707fa))) (q (q (w 0x1e843ca87550306 0x122407384a512aa 0xaec48b4459800a 0x1f414483e5141e) (w 0xfa41fe83f903ce 0x153c0d78a310c1a 0x1dbc429869503e2 0x1ecc3ac857d0492)) (q (w 0x122422c87930f7e 0x86456c4459800a 0x866137802f00fa 0xfc01d83730be9) (w 0x14431a81e30cb2 0x1df43b8824b0766 0xfda137c7730e46 0x293c2a689690cb6))))))))) (q (q (q (q (q (q (q (q (w 0x1f6439a87cb05f6 0xa1c3f9820f03a2 0x19942a588e30ad2 0x42413844899432) (w 0x1d7c3c385bd06fe 0x87c1f8836106e6 0x18bc2a5856712d2 0x1922138ca190d06)) (q (w 0x9c6138872b0f82 0x2940f3848904a6 0xbc01f803b00fa 0xf0c4e5820f050e) (w 0xecc02887f30ad2 0x894248826f0182 0x11cc0c684c684df 0x28442cd855d09d2))) (q (q (w 0x194c2ac855b0426 0xdcc21988250d06 0x1a64127825306e2 0x211c32c854b1432) (w 0x1dc41258779052e 0x12443b987230efa 0xa1c14285bc8427 0x284406e8a3f0296)) (q (w 0x238c2b3805115b2 0x1f942a58765104a 0x52e06082250fb2 0x1f41dc827103cd) (w 0x93c1298287005e 0x184c01f803b1396 0x1443f9856903a2 0x84c060814b0eca)))) (q (q (q (w 0x1164112800504de 0x120c24284f28297 0xd6c1548ae08427 0xd841b8837306ba) (w 0x93c1298287005e 0x15a40e8861303c6 0x1efc1d980510fe6 0x9c60b78a4e84df)) (q (w 0xaa602887f303a2 0x1adc1438285149a 0x238c0798a1105b2 0x1eec2a58a19104a) (w 0x894002849104de 0x1dbc3da872908b2 0x52c3d9814b0f7e 0x9be02684a08297))) (q (q (w 0xdfe0a582b108b1 0x52c3b387831395 0x2afa239c37f000a 0x286417c80f30202) (w 0x52c47785870492 0x23ac14b42f988e6 0x20a422944898eb6 0x4842c681e506f6)) (q (w 0x1e0c2f38ab114fe 0x79c06084770912 0xdfc23983dd05f2 0x52c22c800508ee) (w 0x1f40458588800b 0x1d9c1e189cb005e 0x26e04d858685f3 0xa5c028826f0f21))))) (q (q (q (q (w 0xb4c1f4809b0fe6 0x15e42dd409b9552 0x25a421983730ab6 0x1c843b1894f16ce) (w 0x23bc12782530eba 0x1222137c0c10492 0x26c0f3826f0e06 0x140a5845905f2)) (q (w 0x7c40f3400586fe 0x1adc02683b88137 0x2df4028807d159e 0x1d64124885b035e) (w 0x52c002876f0f7e 0x13942a3400588b2 0x4e4300811f02ca 0x1faa0a5c3190242))) (q (q (w 0x9be2d2863d1286 0x142152c2a50811 0x78c53c80a18142 0x1dc41b5877d0d2a) (w 0xe1c13742d38ed6 0x14a424a820b0a0a 0x75c0ed858b1106 0xfe433285cd0ce6)) (q (w 0x2d9c38f8a3107fa 0x28642a586990a9e 0x1c8c3b9885b0216 0x1d443b8836b0efa) (w 0x103c24882d307aa 0x82e3b584bf000a 0x10c02882ff0069 0x19941a6426f805e)))) (q (q (q (w 0x12441438a1905a7 0x2dc57d42f98e6a 0xea4196858b0a62 0x13dc22a887505ce) (w 0x179443289311152 0x284443885df0bc6 0x1f6425f840f05f2 0x111c28442f986d6)) (q (w 0x6fc05b84d10dfe 0x14401a813b0eca 0x6fe17c81c903a2 0xd409d849b0859) (w 0x14421880b50392 0x78c2a787a71036 0x140df836b0d2a 0xa1451841bf8416))) (q (q (w 0x159c33980230eae 0x1a640e881d703b6 0x1d9c0f685eb0a96 0x165217cc7d90e6a) (w 0xd4c2fb84a70e42 0x245c01e80410596 0x18b4142853106c6 0x120c29785291462)) (q (w 0x75c0ed858b1106 0x10c42ef86650c1a 0x2d9c1fe83f91036 0x78c2a78a1910a6) (w 0x6fc17c836b0d2a 0x1425f840f0922 0x90406241bf8416 0xfc43c081e6818b)))))) (q (q (q (q (q (w 0x31414b42cb8f42 0x3163d0813b0596 0xb2e3f9857b0c69 0x123422380cf0549) (w 0x7dc090807d0dde 0x231443287431336 0xdf454542a583da 0x171433982f98a0e)) (q (w 0x166c2d084710fd6 0xa145508555088e 0xa841a581d703b6 0x7c40f382a50bbe) (w 0x3143aa8add03da 0x1c943d082cb00a2 0x12fc24881bf0f2e 0x78a0dfc20b000a))) (q (q (w 0xd402842a586d6 0x9bc236863505ff 0x111c1be842d0a0e 0x2d413186f50006) (w 0x1cac50887a70512 0x9be50c85df0f82 0xa1c14281db0d69 0x216c1a585eb0633)) (q (w 0x9bc3ad88ef03da 0x1a642ef85cd0ce6 0x1f2c3ca8a190a96 0x82c0df872b0f82) (w 0x64a0dfc0050922 0x224c2d382fd0c1e 0x29e4423420b83a2 0x143b8836b04ce)))) (q (q (q (w 0xdac1054267837e 0x82e02187d90e6a 0x79a137c5cf0849 0x27fc225826f0986) (w 0x144105800508ee 0x82e0df84770766 0x76c01e80410b7d 0x9be2f5885703ae)) (q (w 0xa7e2ef829f05a5 0x1f6439a826f0ecd 0x45c0f3823508d2 0x6fc23b80050416) (w 0x23bc518420b84ce 0xb4e0218634846b 0x1f0439583b300a2 0x1d6c3c1826e869b))) (q (q (w 0x82c39587c1069a 0x1772105c1bf04ce 0x148c5504267816a 0x3dc5168a2b04aa) (w 0x7443ca87a103c6 0x82c3b583b300a2 0x45c04d4255837e 0x1e843ca82550eaa)) (q (w 0x140df84770416 0x24bc03489b28137 0x1a65bb813b11ce 0xbc37f80cf05d5) (w 0x1440e88635075a 0x1df439a87d9062e 0x6fe04d800500d2 0x18d40f1802f0ff5))))) (q (q (q (q (w 0x22f2105c7730e46 0x7440f1861306c2 0x1440df83170416 0x6fe002809b00d2) (w 0xa2417580cf0de9 0x1f0431a8569005e 0x1440df87710e56 0x1404d831700d2)) (q (w 0xbc1be84b280d3 0xe9406787fd085e 0x79c04584d70dfe 0x7b42848431054e) (w 0xc5c3be87670f96 0x6fe04583d0819f 0xa9c0f3888103a9 0x82e51283170862))) (q (q (w 0x79c56984470de9 0x23bc0f68509054e 0x33c10587710eb6 0x1404d831700d2) (w 0xe7c3a689b280d3 0x1a6002809b00d2 0x1cea04dc1d10c25 0x10405e40cf8116)) (q (w 0x1dac3a78770817b 0x2dc22a86f48417 0x2a8406f42558f4e 0x1c943ca86ef02da) (w 0x286431782550f2e 0x37e218820b01ce 0x7544758a5d0dfd 0x18bc2b287e90cb2)))) (q (q (q (w 0x79c50c88530bbe 0x1bbc05e86e884ab 0x215c15b80290dfe 0xf7c03e837d0cba) (w 0x19d4429856507ca 0xb441b640bd909a 0x1fa423283e9017a 0x286412a85df0c5e)) (q (w 0x1424880df0416 0x7543b840df8862 0x111c06f42558efa 0x7b40fb40df800a) (w 0x7de3be87670dfe 0x21945118219119d 0xa2450885df101a 0x6c210cc77d016e))) (q (q (w 0x10c0e8829f1072 0x1e843be87cb15b2 0x1dc215bc0510e6a 0x26a152c76b054a) (w 0x1c94165409b8086 0x18d204dc09b0f2e 0x26c15242cb93b6 0x124401a8051056e)) (q (w 0x79a152c06908fa 0xfa403e808b120e 0x1df43b38b5504de 0xade3ec87350f42) (w 0xb462c7828b1319 0x1abc16881010dd5 0x2cdc079871f0696 0x1dc43a8820b08a2))))))) (q (q (q (q (q (q (w 0x177c3b987230ed6 0x1fc2175ca190c5e 0x124405e82bb0926 0x1a541f488530c1a) (w 0xcb45488916817b 0x120c2428882865b 0x2f406d8530869b 0x18bc22a83a9081e)) (q (w 0x2864332834d0d2a 0x1a541f881e7065a 0x11f4002845108aa 0x183450c86650c5e) (w 0xc6205ec06910a6 0x60c20582a103da 0x1e5c3928add0eaa 0x158450c85df017a))) (q (q (w 0xd2a05ec491109a 0x1c7c0f683198632 0x1f043ad88ef10b6 0xadc17580bd0e56) (w 0x286442685df0ac2 0x37c0028491054a 0x169c1468686817b 0x169409940df9456)) (q (w 0x28ac01f85770aea 0xd7c21441338c26 0x1d941aa82bb016a 0xa96429861b159a) (w 0x93c0998adb0975 0x1cda15bc16f04a6 0x1f6439a877d15b2 0x14c2175c20f00a2)))) (q (q (q (w 0xbc06f805b0742 0x95431a8a1506e6 0x1c8c3b880370c52 0x18bc0f3840f0ee6) (w 0xbac129820f1432 0x238c11281d10ad2 0x143f984910a96 0xd402880bd07ba)) (q (w 0xf3a01bc06908fa 0xd7429882bb0702 0x28541b083730ebe 0x18bc5b381d507e2) (w 0x214c30d8a190d06 0x1cac3e0827084ab 0xa2401782550f8e 0xbac01b8613050e))) (q (q (w 0x1fcc0e88569041e 0x1244112803500a2 0x238c0f38005081e 0x11f405e83dd0a96) (w 0xb241eb403780d2 0x15bc2fe837d07de 0x2c05a80710006 0x22c07885fb08ba)) (q (w 0x1cd43e5876703ee 0x1584429861b0aca 0x2e2a58567109a 0xe842ab83ad04a9) (w 0xfc43af840f00b6 0x1c65b38a190d06 0xbc026863500a1 0x3cc12786ad00e2))))) (q (q (q (q (w 0x1d7c0df87210912 0x2864341884d07e2 0x23bc0f68a2080e3 0xac400580710eb6) (w 0x79c4268561006e 0x11f4002849107ba 0x2e05e834100d2 0x1bfc01bc4470cdd)) (q (w 0x2c002821900e3 0x89c31640bd80d2 0x28642ef80b70512 0x10c405a83ca81e3) (w 0x27e403e865911fe 0x6fe554839907d2 0x2f403880f10ecd 0x2f6002800b0efa))) (q (q (w 0x2bc4028813b1039 0x39c1cc8251005e 0x1dc41b586290ed6 0x1400580690ed6) (w 0x15bc287878e8433 0x1d9421880b50856 0x79c1f882278cb2 0x19b2128c0350c06)) (q (w 0x2a8459442718086 0x39c138879d02da 0x1fca01bc399006e 0x5bc0e885690f16) (w 0x1e5c392879d11c6 0xdc0f384c30a96 0x14248825100a2 0x2f4005822500d2)))) (q (q (q (w 0x2a1c0ec40378432 0x284437a8265088e 0x1d942ef80b5016e 0x1f1c01a846d1432) (w 0x1cac07382ca806b 0xd4028416d8f82 0x1410c803702da 0x1a3c57a403780d2)) (q (w 0xdac314810b07d2 0xdc00580050ed6 0x1f41d5869a8433 0x9460a68249035e) (w 0x9440f380cf0bd9 0x2f400580050432 0x7c42f64219806e 0x145c236830684a3))) (q (q (w 0x194c1428111022e 0x75c0ed808703ce 0x9bc06786991462 0x1e543ad88ef0bd6) (w 0x1f1c3b8872b0f82 0x2c03480050432 0x23fa01bc037017a 0x19bc37542198e12)) (q (w 0xa6c44b805101be 0x28441208253049e 0x177c2a58723052e 0x1f432c84311432) (w 0x10840f383f10432 0x10c411382a481bf 0x93c09942278cb2 0x1cc414b81d104a6)))))) (q (q (q (q (q (w 0xa5a099c54b11c6 0x9962a588e3056e 0x994138c1070c01 0x89c028813302de) (w 0x238c044875f01be 0x28642a582190d06 0x124421081e707e2 0xdc112800500d2)) (q (w 0xaa206fc0bd0016 0x28441438285006a 0x28642a585df11c6 0x1f1c3b8872b0f82) (w 0x894034849101be 0x1f41764035800a 0xe641f4824913f2 0x79a06fcaa9029a))) (q (q (w 0x1dc43ad80df019e 0x11942e18230819f 0xf2c4b784310242 0x27e403e84cd05de) (w 0x5341cc83e90492 0x155c1d640df9552 0x19bc02d86e90742 0x1ab415b8051009a)) (q (w 0x93c47184310112 0x211c32c821901e6 0x1d8c50c84890a96 0x12443a8875d0e42) (w 0x37c0f383f100d2 0x140058037006a 0xfc410c405b817a 0x79c02d808b0267)))) (q (q (q (w 0x2f401a803701be 0xdc06780050016 0x1400580bd006a 0x215c38d88fe800b) (w 0x2c04385248017 0x1cd416987a0806b 0xe4407040378fb2 0x16e0768609036a)) (q (w 0x1dbc3b58ae90ee1 0x33e22b87b2817b 0x1882057c0e3015d 0x1bdc09f40df8512) (w 0x3c455081090de6 0x1fa40fb89a112ce 0x177c11285f9017a 0x159c42986251432))) (q (q (w 0x62c54040bd8a96 0xd2c16b84b511b6 0x1ddc5b284150e3e 0x1dac3be877907aa) (w 0x8943b787730e46 0x21344dc8a190bbe 0x36c00286990ca6 0x1e143c940bd817a)) (q (w 0x14e42c7835081c7 0x4fe14581110aba 0x10b20dac1c100a1 0x86605a80b70c2e) (w 0x2d405b83bf0de9 0xfe428e83da844f 0x42c38f834b15da 0x4132c75107aa))))) (q (q (q (q (w 0x1dbc50c85df0d06 0x1dcc391877d0ee2 0x43b3428b800a 0xfe41b58194854b) (w 0x1d7417b845508a2 0xa9400087610eaa 0x1450c86650c5e 0x1efc2e987a08553)) (q (w 0xe441a68554856f 0x259a164c0e712aa 0x51c16480ed037a 0xa1c0908107001e) (w 0x22440e481af050a 0xadc38f82490696 0x8940f6825b00a2 0x286433285df0552))) (q (q (w 0x21342b088530aca 0x90431341bd800a 0xbd449780f50242 0x27a416183ec81eb) (w 0x2a0c1a942a9870a 0x259c38f851d0316 0x79c07a875b0c8e 0xb3c020807d0552)) (q (w 0x1e542eb83c31396 0x1cac3e087cb0f8a 0x39c0de87b3084e 0x159450c86830bbe) (w 0x214c312861b0c1a 0x1442689b90ac2 0x9a406e817681eb 0xa1c28b854d0b5e)))) (q (q (q (w 0x1d9c4b38727003e 0x3041e180090002 0x1f6439a87bf103e 0x28642ef854b01ce) (w 0x28ca0bbc8530aca 0x10cc27f84fd067e 0x7c344841f108a 0x189450c86830042)) (q (w 0x62e42689b910a6 0x175414282870c39 0x62c2a985690fe6 0x25a4079800909f2) (w 0x2b5425683c31396 0x1d843ae87210eb2 0x62e0028a190cca 0x3041c887b50aa9))) (q (q (w 0xbc0d581b4837b 0x51c0de80ed12ce 0xa1c0908107001e 0x22440e481af050a) (w 0x7b438f82490696 0x177c0bb80010316 0x158442985651432 0x3e1a08005109a)) (q (w 0x247409089510479 0x21344dc83d90576 0xc8c3a54177805e 0x62e00484e116e6) (w 0x14740eb81db0c89 0x191c38f896710b6 0x62c0f381770eb6 0x1f141e189cb00fa)))))))) (q (q (q (q (q (q (w 0x109c39587c10f96 0x3d41a0800f0f66 0x286442986830c4a 0x3e14584bf000a) (w 0x14041c8803d01d9 0x21c51882850aaa 0x9bc01181d703b6 0xdc00087670bd6)) (q (w 0x1df439a87d90f42 0x152c2b388530aca 0x5944b382a4806f 0xdc18b84d90432) (w 0x12fc23d877d0f96 0xfe41fe8194806f 0x82c34a818b8cca 0x1dac1b587731432))) (q (q (w 0x1ddc0078037097e 0xd8450e41b5800a 0x199407984f10d5e 0x54e0ee81528433) (w 0x134c26d8a190431 0x12b40da8af9062e 0x3c01b847b0eee 0xa1425c41b5800a)) (q (w 0x22440eb81db010e 0x7b438f826f0696 0x1e6c3e6872f0ec2 0x21342b08a190bbe) (w 0x11441fc81948433 0xd341b5869508aa 0xad42ab8194847b 0xa5c14283f907fa)))) (q (q (q (w 0x1d5456e871f0696 0x12b43fa823d0f2e 0x12fc04d80010432 0x18bc2ef800f006e) (w 0x21344dc8a190cca 0xb6a04dc005036a 0x1afc4b3804d016a 0x111c302426f8ec2)) (q (w 0xd840588a25009a 0x413784ad09e2 0x136c0b280df01e6 0x2be418b84d309b2) (w 0x6d450c86650136 0x14007803708f6 0x2a7c07483fe8137 0xc216837d05fa))) (q (q (w 0x2d405b86f5088e 0xd943f640b18586 0x2c5c2e882870cb6 0xf44a8826d0a9a) (w 0x23fc076807d0112 0xb0c48e81210162 0x1cac25f838903ce 0x19942ef87c5095a)) (q (w 0x214c2b287711432 0x152c2b3884d1372 0xda427840b18f2a 0xa0c2a4898d09b6) (w 0x111c28c851d0a36 0x1fa4323871f0696 0x1cac3ca80b10eb6 0xdc3e284ad0f82))))) (q (q (q (q (w 0x1a0c33285df001e 0xde002809b1432 0x37c37a84471449 0xdc18b84d902ca) (w 0x1423d809b0ee2 0x14000400f801e 0x26e15b877c806f 0x2c600780bd0ea1)) (q (w 0x156c09785010015 0x125c52b82c50ab2 0x11bc08381db060e 0x9e440d83f9095a) (w 0xdac34a84550432 0x114405880f5069a 0xdc12d80e30136 0x26e450c86650c5e))) (q (q (w 0x3c34c8653109a 0x9943b7400b800a 0x177c3b987230efa 0x16fa04dca190d06) (w 0x5ac0b9855314e6 0xf0c04387c912ce 0x1f9440f87670182 0x39c3ec87350f7e)) (q (w 0x214c2b28a190bbe 0x28dc15d81a28163 0x1d842c18811017b 0x2c442689b901ce) (w 0x2c1a080370136 0x154a06fc005001e 0x6f44b380ed02e6 0xa14083808709de)))) (q (q (q (w 0x8bc0eb81db052e 0x92442d834b1122 0x3cc06f81ed0e3e 0xd0401b809b0162) (w 0x159450c85df0016 0x3c426856110a6 0xe0c2ac400b800a 0x25ac15f8a570a9a)) (q (w 0x18943ca80cf060e 0x1cac3e387b310a6 0x4c0178aab0f82 0x28dc1e182790576) (w 0x1f1c3b887cb0f8a 0x2c49287b3084e 0x1a64329884d1372 0x14c2005c005001e))) (q (q (w 0x12d41fc81d7027e 0x114452b871f0696 0x1dac10587510f7a 0x1df43bc877716ca) (w 0x18bc2ef87730e46 0x2c642689b91432 0x295c21e80350c55 0x11541d480f1060e)) (q (w 0x1e845aa876708de 0x18bc39a87e10fca 0x4c09740359432 0x2c5c51b830703b6) (w 0x1d542c1827906d6 0x12b43fa86530ec6 0xb8a067c84d1372 0x1f41f484ef08de)))))) (q (q (q (w 0x8bc06fc29703ce 0x33c0f6824903e2 0x2c401a8219095a 0x26e42b0803704b6) (w 0x1a64329884d0cea 0x2c2078005001e 0x85c32182c6806b 0x2bb41fe801303ae)) (q (w 0x12d438f834b03e2 0xf54085841704f2 0x1de43bb8b650ea2 0x177c3b987230efa) (w 0x21344dc8a190d06 0x7b422382f88163 0x1f943b381f708de 0x159c42686750fc2))) (q (q (w 0x216c18c40cf8a96 0x1d840f6871f0492 0x28642ef87cd0e5e 0x1b2a071c84d0ac2) (w 0x153c1d083fd14ae 0xd84222884716ce 0xec18540f58682 0x49609281d9050a)) (q (w 0x26c42b486350baa 0x4c07a88f900a2 0x160c13c8a370576 0x19943b1875d0d5a) (w 0x3cc1a086990ca6 0x38c25687f51432 0x4e002884d1372 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15436537953),(1,120410617389210),(2,15503671327),(3,3689785713937504026653),(5,119859250618399),(7,129205099454495),(8,118210050777247),(9,318538692985368169527689827216203390042143),(10,1035927976296177703),(12,16375799922),(13,12215115830),(17,6368961373795883984928796530057262),(19,824258247879999602),(20,203417369329699),(21,134704066871402),(26,927843785538019359),(27,102266863099935),(35,111829881547431942942285874),(40,1425454),(42,100617059295328),(44,1277980),(45,53175245827228865514298211171722969094),(48,1058472916629209118),(52,129208119935007),(55,127008291610783),(56,120404577239068),(57,8671005662968670707854),(58,64382089098023535004270728),(59,127007485272150),(60,517963990832963606),(61,12215058480),(63,119309226369078),(70,193520556769297),(71,792318198838301264280738152454),(72,100617059360865),(73,4243233078741328805926),(77,69521278246026908877463610),(80,69823399006908593438580782),(82,1058472920454709362),(84,927841585306673206),(85,981870490338172944),(86,465522895143708307142464802077541291606022),(87,579425459663894030720105799722),(88,579425458483194323610899169338),(89,932347938948333688),(92,247617327702812479853590470685),(93,30226724568591977582886946),(94,886435798332492460422089949199),(97,120409074098346),(98,8523323604194109956174),(103,4746653365868113786547588263534623),(110,21475295279),(111,33801217515192069309171822385963520142646584950807),(112,14315123789751940145186),(113,8486321995566747009083),(117,157232243359766),(118,157232243359758),(119,157232243326990),(120,32439284260893),(121,226507516289041),(123,13825605713),(130,69823362131476081516896302),(133,102266795917370),(134,199018853261347),(135,13578425000093626638381),(136,14905419600110310195234),(137,70730646787499311108546702),(138,12148154512),(139,124259512541298),(141,126456119410718),(142,711622072807579678),(143,12081004712),(145,1657381842778980369),(146,81573258316984463839933961529222830090878290684534799),(149,31133529438104465258635274),(152,819742000110305310),(153,8080218893171848110102),(154,1035946125620854898),(158,43433863667734),(160,175934075437116),(161,463901001410535438),(162,1058448729051619482),(165,91282570391051276624216111),(166,986406528108871734),(169,53332488421393),(170,1062978719843835950),(171,102816619053134),(172,8486344543255389225080),(173,1040455770481934478),(174,833264898855452814),(175,69823841746828046554751146),(176,8486430098999025975343),(177,127008761110697),(179,7870322672225898957079418149060642),(182,113256140496927),(184,32342455257719094366240774),(186,2140029502325308604422),(187,64987400580574037196726287),(188,10994750418568285085706),(189,102815948431406),(190,1058442131310518414),(191,124257364795506),(193,113261912113199),(195,70730646931627689632342103),(197,8356652370234329976172945708097616),(201,1504255607157899278),(202,7464226347673656477517067024203848),(204,34458075469071241793814562),(205,98967926169768),(206,842273745968218226),(207,120960977199218),(208,130307833036987),(209,1053962173465280527),(210,119852807954519),(215,265743168031678486),(217,91282533294879697443012622),(219,481918149437308975),(221,100066161713182),(222,4421711386238358975924283461820422),(223,69823546725036846612226079),(224,792729752825872427),(225,8523364149784896331926),(226,954876934013198478),(230,3154452505),(233,3579082707306444627982),(234,1585333595798208599),(236,58830449360938),(241,66526963695663),(243,1753174),(245,284757040333823350210204196942),(247,1378133375638200343),(248,66526963753015),(249,4206118886174890213382),(250,123617129618055172626784290),(252,100617462112370),(254,12148170866),(256,846779546632380530),(257,108206941353654798751948870),(258,12550824050),(259,50029859676174),(262,1058466321506164911),(264,1035914235689615384),(265,24696889392),(266,846816880043695580120248672326),(269,102816485294234),(270,8707854111269780349043),(271,1585333595798167632),(272,120410953392282),(273,571994192503022884788084400151),(275,61484137579581378798849663755364851739),(282,12214599740),(284,1360145915297783822),(286,111234162457367611538415695),(293,1040445325859037242),(296,7896134305134605508695),(298,4198810399501302057133285816270876),(299,36269877760486248263516184),(300,102816082419832),(301,126457663111215),(302,1058456975590146147),(307,698090931551076394),(308,8783244030076981211564326233784343),(309,6369256027704488171994453201109019),(312,166029410254883),(316,13208413755560050876454),(327,828762948495392865),(331,66526963761208),(332,15167873138),(335,1020098863909314469027392127010),(337,202317388062737),(339,1040453024387555530),(341,1288079523287515147),(343,297135835857889432578000748568),(344,1040445325859799098),(345,120409074057373),(346,30226724573093377717182498),(348,14228750536),(350,297137346941367964621597106216),(352,247617327555184482969746423836),(355,12027664488512367419398),(359,1288079526508879883),(360,247617327739620400158852005917),(362,134156257820765),(363,109412029908202684592807978),(364,747786514412194790885234630746),(365,1058466322848104590),(369,61484056442545548688442607980019204146),(370,8523413693229088161951),(372,896279554946818086),(376,118211795632242),(377,1058466323385409650),(378,1035946125889749142),(379,113261912195126),(381,7464223872398003729398358012690466),(383,127008761110574),(386,1058472920119418994),(387,13355924648407215857675),(390,1040445321497026649),(391,1040449725315358862),(392,8523413693231168675886),(397,1053962723422486682),(398,87421443047452),(400,1630361895557537869),(402,1666451723256750181),(405,119311441690777),(407,113813212414094),(408,1040445321497026616),(411,8486488680432690905202),(412,468427693735149616),(413,120410080772283),(419,3724613747799689189566023328769629919654436891),(420,25993897523210070901473286),(421,175929981108279),(422,202316918300751),(423,1040455773099507878),(428,936862535235256395),(435,1040432129304018990),(439,86871082729502),(443,113260369223761),(453,8154447287109207810198),(454,70730646931632093517963423),(455,972895731307823218),(457,986405429940125810),(458,1058448728514617486),(459,289712427268387664956875931682),(460,120410953375858),(462,14430134386),(463,14698569842),(465,15168135282),(470,3959816221),(472,1103500118286581875),(474,62871780364736984255660168),(475,120410684514446),(476,1040449725315334286),(477,113812741693455),(478,1950106471165779999),(481,50031738740750),(483,102815746965618),(484,12550774954),(485,990912328974418034),(486,120410617741466),(487,1540279456911474758),(489,129207784300717),(490,102266795671609),(492,968387732626915470),(493,2028481148238950130156719084806178),(494,127008761372879),(497,8523328116583991533599),(506,711622073277612062),(507,13429720619805338624043),(509,15052993577442152669209),(513,166029410222094),(514,986406526230118514),(515,842268248410013742),(518,100066162507806),(520,202317388120111),(521,57179973812241),(524,927794855391395918),(525,481935193277063238),(526,66526963499033),(529,8080642294766793973914),(531,981886979790856219),(543,118761685508210),(544,517972787932479526),(545,486447589735653418),(546,116562259992721),(548,968391028410359922),(550,30226724568569435916591133),(551,100066161819678),(552,1585333595798102089),(554,193520556802127),(557,12322906976431257542726),(558,1288077325875011598),(559,3579078221848289452046),(561,87421577068602),(562,193520556802136),(563,193520556802128),(565,960673812940915499691307376719),(568,194620672491619),(570,4206335084794386399238),(571,129208120270962),(572,15705358563),(573,15436898419),(574,15705333875),(575,6899883954540231516183),(581,118761685434482),(583,981897974974709789),(591,1035946125621125294),(593,6936868843000473018281953585455155),(600,911194594874894963669297659948),(603,129206509478058),(605,2170465433432160323809056613744671),(606,127008760987814),(608,70730204155709134499217450),(610,7342497225312352008643822783381510),(614,127008023109787),(615,130305953980587),(625,1040432130981879922),(627,837756952133451792),(637,1657451113152634897),(640,14351814606019314769930),(644,14765744330),(645,103366643630194),(646,16443400371),(648,7627032830268672713271571842261071),(649,1058472920454783090),(650,134154512908402),(655,517972787932512298),(656,112443752355270242096021554),(658,224852409663494),(659,1040449725315407986),(664,30226576990133590396829724),(666,284756435760206055206260326431),(668,1824012830304206920),(669,120960977428594),(670,15168397426),(675,1062978720179241074),(677,432),(679,6510313552),(680,6510280777),(681,23575750736071234615853062),(684,1747451636638908488),(685,1837523629186318408),(686,15089887040847405711394),(687,981886983817895994),(688,3449143),(689,176478864670768),(690,3514655),(691,3547451),(692,491567),(693,3186959),(694,14942272545964605792262),(695,8080367511959618904086),(696,8080646800015688802418),(697,12765628834200420999194),(698,50180385232885341968731617219062284294),(699,1823983689890258959),(704,711652310518538270),(705,8634112154473641828406),(706,68462706006793751885182196917301805090),(707,12215058489),(709,4021867640762111950892),(711,15052993577442286829597),(712,8670987648019868377263),(713,3547423),(715,4464625532826792239192),(716,247606446115881701997610811420),(718,3187015),(719,2028377149487147582856308617043978),(724,11031603344631304355874),(725,990912329042026610),(726,124807254859944),(728,819742001720664094),(729,842273746773524594),(731,303),(739,409871001766641678),(740,12987489698381862543448),(741,945869733147590762),(742,3547447),(743,124259244089458),(744,1657391190574424112),(746,1657391190574424111),(748,1693419988130259000),(749,269902968788146322503121567778),(750,270248416456818714),(756,573055446647536724749984978595671617896482),(758,117661570089014),(759,517972787932028935),(760,57494912166266088324436146942078345242),(761,91268994965550),(765,1288077325875011610),(767,7600878300365559554063),(768,166029410254886),(771,69822365953252905672663086),(774,3514703),(776,62476170255734852596577957397422997538),(778,120409073991837),(780,468427693466714160),(781,3514711),(783,86321931419664),(785,12214992956),(786,3514715),(790,175925820325917),(792,1360130521329647633),(794,450385803542257678),(795,986407080079966322),(797,16376414322),(800,1414162721406165018),(803,1693479915943264352),(804,30225064149929771279663110),(809,3416427),(810,265738769112735770),(811,3481963),(812,6510313560),(815,120410080764018),(817,981870487116668955),(819,8634058098081557733406),(820,1058448728716075162),(821,1441218404903411729),(824,57128644878783260614418486),(825,3416435),(826,3449203),(829,842274297670320242),(831,716158660535648313),(832,10201276503),(837,179772432924678),(840,124256962101362),(841,1053944578527313966),(842,6510280783),(843,968390482211733654),(844,416),(845,986407080079573106),(846,1441218405171699737),(847,4243215057748501389391),(848,6442901551),(851,1058466321506164850),(853,819742553892372496),(858,421967084667289578646179748031015021772834),(862,113809185431598),(864,247613398103517349159771635746),(865,124259512279154),(867,103366643654770),(868,86871619608606),(869,247614002861602096447494873094),(872,1035946125620879474),(874,175934075502640),(875,14362542169),(877,8486322008206566809616),(878,118761685475478),(879,990912328974811250),(882,127243907139973097386860582),(883,1053945128820097138),(888,846779546565034098),(894,7018293144695921463842028973703194),(906,8634112117639264075814),(911,8120623152),(915,517946946456313882),(918,4464625532826792239191),(921,1058448728111824942),(923,3367551376800415157656411500290138221190660130),(924,36573806464478870050832398),(926,8486321991717248237622),(927,1035883995898503223),(928,1441280535833690160),(929,11437499272096421175334),(930,1058449279075868826),(931,124259243876466),(932,1504255607157866510),(937,1585380325042389079),(939,503637843795665278203456558679590902759458),(943,25233760344),(948,1193225997186932651774779505996663598293901322),(950,963872582959571002),(957,1058448728514576498),(966,968391028141899890),(968,9664462904),(975,1040432130981847154),(977,175934411194424),(981,8671010163818981802098),(984,119854821253149),(990,113262180630586),(1007,1040427732532715665),(1011,747785303825726813419417763887),(1012,1441254147555033184),(1015,11678122040),(1016,1504255607157899334),(1017,458799),(1018,196819561537571),(1020,8486434619096563007647),(1024,104576031436796394391986205),(1025,11142315338119512449038),(1027,1360112928807968785),(1028,1058459725644046478),(1029,3383655),(1030,3383583),(1031,932357836364963985),(1033,118761685926041),(1034,3481959),(1035,15435898976),(1036,126454038577241),(1040,12617998487),(1042,3547457),(1045,544992185666699311),(1048,12617998506),(1049,113259899002972),(1051,114363101986887),(1052,3383599),(1054,1855549573440340016),(1055,3088737),(1056,1044962122311000233),(1058,32438948806682),(1059,6510280784),(1062,420),(1065,428),(1067,2080555022),(1068,66528238829624),(1069,8120623151),(1073,3652689537967054733318),(1074,3383611),(1075,1035907085978312785),(1076,711647912471961630),(1077,34458075595187426402336840),(1082,193520556769359),(1084,66527366348848),(1087,1040428282691272873),(1089,1657384043480358991),(1091,269902968788123804504984715298),(1092,968374535870169230),(1093,1058448728514674830),(1094,11142297321521979711530),(1095,53332421509149),(1096,1396182408629731366),(1103,118209782366374),(1104,1771099121151404851214),(1106,102816283861146),(1108,3514721),(1109,436897547668619311),(1110,3481935),(1113,252227969492369422),(1114,120410416455834),(1115,3481903),(1116,96768767614991),(1120,70730646931632093518160014),(1122,3383607),(1123,121508585685146),(1124,102264782405689),(1125,3209985700644386029599),(1126,932341340804694166),(1128,3449175),(1130,21476286524),(1132,1035928531555958934),(1134,424),(1136,828762948696850455),(1137,3547439),(1141,117659958714422),(1142,827042477460455760500823244872),(1143,12214599737),(1146,103366643802285),(1147,14497276083),(1149,1040455770481967273),(1151,2080587798),(1153,103366643630231),(1156,846779544954421390),(1159,436897547668733966),(1161,968388282987126926),(1166,1612355193964904486),(1167,63779392733266),(1168,8633787858466026315806),(1170,1053968764360220768),(1171,100615985512590),(1175,116010759012502),(1176,3481969),(1178,128658296356969),(1183,8486484158686758821927),(1184,101167351980187),(1186,932346290217803935),(1188,842268247806033966),(1192,3288653839),(1200,3959660561),(1202,10201014327),(1203,517946396431958042),(1204,53332421484570),(1205,104576031409769848825667615),(1206,129205234262191),(1208,851274341038809102),(1210,252227419736555537),(1211,120410080764061),(1212,108203325485547936780312655),(1222,1842027226665984034),(1223,66527366414392),(1224,968374535332282392),(1225,120410617364555),(1226,120960977617083),(1227,66527433523256),(1228,66526426824721),(1229,11437499272096421175318),(1230,103915594293390),(1231,96218677321870),(1233,102816485359770),(1235,100066161795102),(1236,8486430115490425069607),(1239,981897975645864011),(1242,972895730905194646),(1244,3449191),(1250,120410617782426),(1254,1035927977906790439),(1255,7895891077218414886959),(1257,1914056233065988110),(1262,1288072927291629590),(1266,21475328047),(1270,11409670193),(1272,1040432681274695833),(1276,1040449725517127830),(1278,1693419987324829721),(1280,129207784562893),(1283,2914801762269296582678),(1284,96768164479022),(1285,61146921947822517541241761887934545954),(1290,226505905512496),(1292,413),(1295,1585320401255915597),(1299,8486322015906839584791),(1301,491568),(1302,458800),(1303,1657384043010449455),(1304,491576),(1305,59485062437019639940397353020015870024),(1307,1612355193965133894),(1308,100066027577372),(1314,1062970472500002995),(1315,411078048925814595148352666896638757109794),(1316,55497419007054343473973257905663180870),(1317,85772108242972),(1319,411078048925822023393198867443441444667426),(1323,1630361895557636173),(1324,127008761258150),(1325,15975704609030874193934),(1327,118761685827735),(1328,14497276102),(1329,287),(1332,747805852612901954708832616486),(1333,972895730301067417),(1340,117660227149882),(1351,1548336),(1355,986391685037899935),(1360,927827290380279867),(1361,824254950418817166),(1364,127008090284239),(1365,1053962173465280654),(1370,103916399558752),(1371,129207314800733),(1372,123616354679158742280585245),(1375,100065222270992),(1378,8671005645374336917646),(1379,8043708243427744768027),(1386,8043618185727237677083),(1390,113261912113209),(1393,1053908291220725859),(1397,108203104088588605979025455),(1398,13872987473606244515896),(1399,1053944575439527979),(1402,837753100084912186),(1403,5608458783281008812048),(1406,8634004010904221769771),(1407,47832447049742),(1413,927828391167139870),(1416,927825094242844729),(1417,1441281085925613624),(1419,6979977264),(1422,47832447049754),(1424,43433863667738),(1428,481918149437284378),(1433,491537),(1434,409860005374976025),(1439,12322780866295170981919),(1440,1771099121151404851217),(1441,11141234737),(1443,1548335),(1447,819721108717821975),(1448,202317387915281),(1450,13825409112),(1451,87419227701264),(1457,175932061483063),(1459,66526963753040),(1460,91277847448039477437923375),(1463,806229552631603247),(1466,468427693466714159),(1469,391858252256043039),(1470,458769),(1473,119305132630072)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9240f880df035d 0x38c256801303da 0xd0401b80b1019e 0x213433a89b9006a) (w 0x2c2078005001e 0x132c0e481c08027 0xd0c1a2805109ee 0x2864332879502da)) (q (w 0x4942b44035805e 0x286433285d502de 0xbc01a83410d26 0x9e440b80ed0242) (w 0x1f2c3e28227146e 0x24943e387710e56 0x194c005840f0026 0x1a642b289b90cea))) (q (q (w 0x140078853109a 0x3e09584ba8017 0x174427b81970bb5 0x12b412782530536) (w 0xc8426e84f08027 0xdac1a38454806b 0x2bb410b83da8163 0x1d441ea871f0696)) (q (w 0x1dcc2cb83f90002 0x1dbc3bb877d0e46 0x2c50c86830bbe 0x2242067c771000a) (w 0x98c04381bd024e 0xd2c0d78191050a 0x304394871f0492 0x21342b08a190bbe)))) (q (q (q (w 0x37c0008ad481bf 0x30606087bf0f72 0x37e2b480130fe5 0x30421340f580a2) (w 0x1daa060c005019e 0x884218842308aa 0xfa453c83cb0c6e 0x1dc43be87730b2e)) (q (w 0x143bb8a190c5e 0x2dc03840cf8016 0x49600186f480e3 0x23bc3ad808b035d) (w 0xfa42b886ee824f 0xf34218865908aa 0x18bc1cc83cb0006 0xa3c39e412b9432))) (q (q (w 0x904127805b00a2 0xb7429883af10b2 0x224215837d079e 0xc9c03e80e90116) (w 0x7543af856f0862 0x4ac0f383f116ce 0x18bc2ef80b7081e 0x186c2b28a190d06)) (q (w 0x1c42a588e310a6 0x2c06080b5019e 0x2c1cf405b800a 0x16c05a80b7024a) (w 0x16e06080b5019e 0xe5a038c0010ee1 0x2bb40ed81d7042e 0xf5438f8a31131e))))) (q (q (q (q (w 0x286434180710ea2 0x1df439187730016 0x104a038c0050eee 0x244c15c40b786ea) (w 0x43e540c1888a 0xc42808268819f 0x3a647f854b16fa 0x2cd437f86e10c3e)) (q (w 0x33c3b383c301e2 0x143ec87350f7e 0x3a092c07100b6 0x2ca401d8285050e) (w 0x1e5c39280ed02de 0x2c842b2879b0f3a 0x15cc3aa400f90a6 0x23a095c7590ec6))) (q (q (w 0x1c9400940318062 0x279406e879b0f2e 0x286433285df1642 0x3ac03e8134811f) (w 0x2440ae412f94c6 0x140974135851e 0x8fa09fc00b00b6 0x246048813503f2)) (q (w 0xb0c01e8475146d 0x2443e287950e56 0x26e425f808f00a2 0x23fc044807d109a) (w 0x214c2b280ed005e 0x25ac1e285108113 0x1f1c3e287950f66 0x3c028809108f2)))) (q (q (q (w 0x1f4076802f0112 0x1a0c2b2861b0c4a 0x79c50c885311fe 0x4940058005027e) (w 0x17b2007c05b00e2 0x159409781e70bf6 0x2c002800f10a6 0x5dc3e2400f80b6)) (q (w 0x2a8c08f408f80fa 0x1ae401380f502fa 0x1cac3e086d90062 0x286433285df0f8a) (w 0x2403e84bf005e 0x3b404781e70106 0x9e47f88530aca 0x3b401788c10345))) (q (q (w 0x23c01388530aca 0x23fc2b280ed006e 0x494005800510a6 0x9e007805b00e2) (w 0x3c404082110df5 0x122a018c7610d7e 0x28dc240859707d2 0x26e41ec82bb0062)) (q (w 0x3cc03e802f109a 0x1c4092800b1432 0x159407688ff001e 0x16c002802710a6) (w 0x17ec1f8873c8063 0x494005803103ce 0x9c429856500b6 0x7c4224031800a)))))) (q (q (q (q (q (w 0x1d6c074822b0aa6 0xaec48e8a370902 0x1f41a081a707b2 0x12b43fa8009005e) (w 0x23fc429856501da 0x1d6a01bc84d1372 0xdc028808390b6 0x49c0f340378f8a)) (q (w 0x3c0138031006e 0x494038805b000a 0x9e19b8404801f 0x3b401788ff00fa) (w 0x80a018c8530aca 0x2243f087a10586 0x23fc03e884d1372 0x1c623c86c2806f))) (q (q (w 0xde01881e7006e 0xdc038802f00e5 0x214c2b280ed0062 0x3c02d800b000a) (w 0x79c5c1869a8063 0x1ddc3a883d50116 0x1f400580050efa 0x1a5c18a8478806f)) (q (w 0x11241cc81170dbe 0x1bfc0f386e1088e 0x1d9c078808b0102 0x1cb43ad407180fa) (w 0x79c2fd8a270eba 0x39c01b8071004e 0xbc03e800b001e 0x23fc429856501da)))) (q (q (q (w 0x2e02d80050062 0x11541f484310b55 0x2adc0ea400f90ea 0xcac4da82b8804f) (w 0x1a540c5854e8063 0xc9c0ca40379432 0x13412e405b855a 0xd5c1ad82bb146e)) (q (w 0x1c60ed82a0809b 0x1c2039c36b0ed5 0xb1459f4071848a 0x19942c28a2a8103) (w 0xeec42340899432 0x2472047c3e310ae 0x21c0968857001a 0x153a006c84d1372))) (q (q (w 0x154202dc37100b6 0xde41c9409187fa 0x18bc405804d088a 0x8ca026c317004e) (w 0x21342b088571172 0x21c34582c681cf 0x8240f940e98116 0x4a401f82330462)) (q (w 0x199402d401d803a 0x940c9405b9432 0xc2012c03d01da 0xae4166832b14be) (w 0xf650085cf0063 0x1734075801d01dd 0x93429b40eb8b26 0x19640ea807681df))))) (q (q (q (q (w 0x67a03bc8531152 0xddc2a740f18862 0xd3452440f59066 0xfac1b584550586) (w 0x2bd43de412587de 0x4be58583f4824f 0x28ca09ac39b1025 0x12b421a84330122)) (q (w 0x1e5c3c987a108de 0x4fe42689b90f36 0x199c235859d11d9 0x1c4c429860d0e1e) (w 0x3c09281e682bb 0x12fc44787b1001f 0xdac50c86650c1a 0x49642988a908aa))) (q (q (w 0xfa42c0813503cd 0x4d638e869516ce 0x5ae1f48aa91031 0x3be36780ef0ef9) (w 0x141c1be899303b1 0x1b5a0b6c84d0cea 0xb7c360416b82d6 0x266c03e82e282e7)) (q (w 0x152c2e6892103da 0x5de42686751372 0x6120bec18100a1 0x71c0284181834e) (w 0x4ee09d8050830b 0x142024c04900a1 0x6e4028404f809e 0x4de09b80508317)))) (q (q (q (w 0x1420c8c1e100a1 0x2674028419383be 0x67e4078050832b 0x23620d1c99f00a1) (w 0x21fc02841af834e 0x6e62c88050836b 0x1420dec88b00a1 0x251402841c1919a)) (q (w 0x77e1da8050838f 0x1420f0c38d00a1 0x51402841f391ea 0x7de0d386e6828b) (w 0x1420fcc1a7093d 0x1d14028420392da 0x82e33480508413 0x142108c3d300a1))) (q (q (w 0x210402842199626 0x8ae4f88050844f 0x14211fc39500a1 0x69c3f7424d91f6) (w 0x98e3fc805084bb 0x142132c77b00a1 0x69c26042698f3e 0x57e0af8050834f)) (q (w 0x1420acc15900a1 0x2cc028425984b2 0x9b617280508167 0x142111c22300a1) (w 0x70c028415b82b6 0x9be3ef80508387 0x14202ac05500a1 0x181c02840118022))))))) (q (q (q (q (q (q (w 0x83610680508517 0x142147cac500a1 0x44c02842a589c6 0x39e07380508227) (w 0x442028c0c500a1 0x16c29c81d7042e 0xa8403885330696 0x177c34183f907fa)) (q (w 0x1c4c3808a19131e 0x1c5c11289a7095a 0x12fc00587110e3a 0x9e01381e680b7) (w 0xc5c26985410a11 0x26c3b840c588f6 0x4a40278a088137 0x17340e488910242))) (q (q (w 0x8942a5871f01c6 0x16c112809b03da 0x4842f9409b818a 0x152c2e68743145a) (w 0xaa407d89648553 0x136c15142ad809e 0x5942b584d5008a 0x8cc0b38009003e)) (q (w 0x3740948143111a 0x7b41a082ad03a2 0x238c50c86650bbe 0x1c37f854b0b9a) (w 0x1cd43ec87bf0fc2 0x31404d877d0f96 0x11623d805b0016 0x1ddc03980370ed5)))) (q (q (q (w 0x1aca04dc7730ee2 0x77424386b9006e 0xaa402480f70bb2 0x89412d871f01c6) (w 0x28643418249097e 0x11402d84bf0136 0x77402486c4806f 0x162a04dca2d0552)) (q (w 0x2c5c27a8287095e 0xea404d80231456 0x89412d8b550a9e 0xdac3f087d9097e) (w 0x286433287cb0f42 0xdc3be854b0ace 0x2bd201bc05b008a 0x263c022c0f309ce))) (q (q (w 0x1df43bb87711432 0x79a062c22507aa 0x1192026c2f3009a 0x157c57a80ef107e) (w 0x1343b880fd01fe 0x1dc401b80b70d5e 0x1df4256822507aa 0x79a026c05b0eee)) (q (w 0xa5c0f883e9087e 0x2de02d80370492 0x76c0eb82850c21 0x286438f8a310d06) (w 0x1f0440b80ef8492 0xdc05b81438e56 0x7745ab4167809a 0x28642ef8a2d0c5a))))) (q (q (q (q (w 0xa2407f862283b7 0x76c4b280fb0dfe 0x59c026805b044a 0x59e1448058809b) (w 0xdc05b81430ee1 0x50e0cb858a816f 0x48c5a88623095e 0xea45ab805703ba)) (q (w 0x2d542a78665024a 0x1e841b584bf1432 0x16c11280370f96 0xde05b804d0fc2) (w 0x612026c78d0061 0x3fc36740578242 0x1abc0908231010a 0x28b40e481dd1412))) (q (q (w 0xa7a02dc54b0b9a 0x120428140858046 0x12435740b7890e 0x16e516805b03ba) (w 0x4c2091c24716f9 0x49638e871107e2 0x49402780d505b5 0xc5c28482a703ce)) (q (w 0x4c60988710832f 0xfa4098809f0385 0xeb451c409f9552 0xc9415682a90046) (w 0x152c42685670cea 0x4940278225097e 0x1a4158819703ce 0x89404f8225006e)))) (q (q (q (w 0x139a011c03700d2 0x1df408581271332 0x1c1c039c77100e6 0x404371409f80d2) (w 0x4c41b782890b02 0x1c742d88711089e 0x49e01b8069044a 0x1ec04d81dd15ed)) (q (w 0x89442380fb0b0e 0x23bc3c8419781fa 0x3f407b81970387 0x258402c4197844a) (w 0x2ae07b854f0156 0x12407f85870551 0x177c0cb87e90156 0x27c093806f1432))) (q (q (w 0x1be01b8023044a 0x2d9c39a80850135 0x49424884bf0832 0x2dc2a585671432) (w 0x27c0f6884d0cea 0xdc03482250046 0x3dc11281c3010b 0x49407e809b8046)) (q (w 0x2ae01b8069044a 0x214230824916a9 0x1243f487530552 0x286404d85df0c5e) (w 0x8c112809f024a 0x79c055803700d2 0x41c35a402380de 0x1d0c1438285028e)))))) (q (q (q (q (q (w 0x152c2e68a31145a 0x7b44268675016e 0x1be42d877c8093 0x216c01140858046) (w 0x90c14385e88137 0x1fcc2b4884d048a 0x12fc04d87350fb2 0x7b401180370922)) (q (w 0x144c0304023810a 0x21601b80690046 0x47c182806d0d21 0x11dc108826d026e) (w 0xdc0348061010a 0x1a642d80238046 0xbea042c7f30045 0x199450a8287110e))) (q (q (w 0x1f6439a8a190ad2 0x214122824303a2 0x12fc034877d0f96 0x8e01b80230922) (w 0x70201bc8ab0ed5 0x12b40bb406981aa 0x49409881e707d2 0x1c7438b8707134e)) (q (w 0x21601182250016 0x59c393409b818a 0x70404fc0b50196 0x1a4c090823300fa) (w 0x7b4011854b0b9a 0x2642c340ab809e 0x70403e899b1182 0x5945558967016a)))) (q (q (q (w 0x89402780ab04c6 0x2ae011854b0b9a 0x1f943ce823d0fb9 0x2864332862f0f8e) (w 0xdf404f842a818b 0x7b442686750a0e 0x32e07187e0813f 0x10c422380f50fd1)) (q (w 0x314065846f013e 0x2ac50c85df044a 0x27e01180850136 0x4b40eb82850c91) (w 0x1d0c5168a31020e 0x7b405b854b0b9a 0x177c038884d0cea 0xafc20d40e39432))) (q (q (w 0x14b412387bf055e 0x21d41b5830701c6 0x2dc50c862f027e 0x19d42818507074e) (w 0x194c52b81ed109a 0x894065846f0d32 0x41c0f88186820f 0xc1c071410781ea)) (q (w 0x11bc08388ef0f2a 0x194c11280c50196 0x8c055809f0d32 0x1c9a042c09b010a) (w 0x28642ef834b04d6 0x7b4011854b0ace 0x21442d87e4813f 0xa6c3a140ab8046))))) (q (q (q (q (w 0x7b40db812916d2 0x89404d80ab0196 0x2142a585cd11c6 0x79c1ee8072810b) (w 0x141ea870700b6 0x214011847d044a 0x269c144831c80b7 0x894002809f12ca)) (q (w 0x16c24880490492 0x140dd4049810a 0x1611280850092 0x12202dc10904e1) (w 0x7443a0406f80de 0x1b5407d8a3880e7 0x28642ef81d101ba 0x12411285690512))) (q (q (w 0x1c1a002c06f000a 0x2c3be810b008a 0x1161128a190ee2 0x1c4c024c4ad01dd) (w 0x1be38b871d0e02 0x1cc449a80ef0fc9 0x44c13140858fa2 0x26e0118225009e)) (q (w 0x1afc35d86a90091 0x165a024c71f03ba 0x1bec37a8a4b0dee 0x18b402480ff01fa) (w 0x27e50c85df0492 0xafc3628123055d 0x10cc37f841b01fa 0x3d4003836b143e)))) (q (q (q (w 0x1f2c5aa87bf0f42 0x27c3ec87e10e6a 0x18bc0f381170136 0x11e403780851432) (w 0x8c00280450016 0x12407e87e88137 0x28642ef822503e2 0x14022800b00de)) (q (w 0x2d5c0ee86d48093 0x2d8a04fc0db01f6 0x1bfc144862301fe 0x894024809f813e) (w 0x2c0378a190bbe 0x12604d8005008a 0x216c04281d10fcd 0x152c4718045000a))) (q (q (w 0x572002c0490046 0x1c2c58582b5026a 0xc341fc8285145a 0x1c7438087130122) (w 0x1c64098844f134e 0x1140118711024a 0x89400284910016 0x1ae420e86a2800b)) (q (w 0x77402c80fb01fa 0x177c124871f0c5a 0x28642ef809f1432 0x160028045044a) (w 0x2232011c3e90119 0x1c12022c1690396 0x12600580050236 0x1dc406381671461)))))))) (q (q (q (q (q (q (q (w 0x7040e380010482 0x14024801b013a 0x1be002801a8093 0xcc4120822b0d91) (w 0x14382871d0e22 0xd9a042c0490016 0x214027806f013a 0x27403440498092)) (q (w 0x1abc4648b7c80d3 0x26e4608aaa810b 0x1fcc50c86650025 0x1d9c04ec7610ad2) (w 0x1404fc7210eba 0x1f12055c4bf0092 0x286433287c101be 0x42a588e300b6))) (q (q (w 0x33c02480ab097e 0x3cc35540ab8156 0x286414486e90eb6 0x1d443b387050ad2) (w 0x32e024800b000a 0x1b8c388810110d1 0x1fcc43c83ad0d92 0x1c74383871703a2)) (q (w 0x1f72067c0490016 0x286433287d101be 0x36e2a588e300b6 0x222406fcb6f035d) (w 0x37c07c40e38146 0x3be017823881bf 0x1f1206dc0db0fc9 0x25c07180f5939e)))) (q (q (q (w 0x36c000877101be 0x32c06780490156 0x37e06580010f96 0x744042809714b5) (w 0x37c017804b01de 0x36c067854b11c6 0x21602480ab0196 0x6c2055c0ff0d99)) (q (w 0x33e57786c5039e 0x104458b832907ed 0x198423885030a56 0x291c2ae82610c7e) (w 0x94c33288e30cea 0x152c4268285050e 0x7442b487f31432 0x12425f806101b7))) (q (q (w 0x1c1c38e80850922 0x2c00287130e02 0x238c142873681bf 0x7442a585690fe6) (w 0x1c4c380849101c7 0x1c1c06f871902de 0x2c04280050092 0x23241ba84e681bf)) (q (w 0x92c3b887f3108e 0x3be06f80850092 0x238c3af805b01b5 0x12fc50c854b0d06) (w 0x12440248005061a 0x1cac06d4101810a 0x12400281010f82 0x3bc25f80850922))))) (q (q (q (q (w 0x11dc015863a8203 0x41e042802b897e 0x1d5c07d81cd0dc1 0xa1c37f867504c2) (w 0xeb442680e3050a 0x1f6439a81d10ad2 0x12400280ef0202 0x21408384bf0922)) (q (w 0x12c0d9410181be 0x35449388e3005e 0x12425e854b0242 0x21406f847d02c6) (w 0x7aa025c0cb0202 0x238c34182d90ebe 0x12f42a58a1903ce 0x58c248834107ba))) (q (q (w 0x12c065810108fa 0x79a083c085061a 0x33c0f5802f1112 0x31c07d80fd02d6) (w 0x1c2a586ff11c6 0x1df43ec87350f7e 0x1241a0804b020e 0x37c04281010922)) (q (w 0x5bc07140078196 0x1f0439587c70097 0x140038771018f 0x21408084910092) (w 0x1c0788076800f 0x31a003c08501be 0x2bbc07140c7800a 0x1c065c7d90e6a)))) (q (q (q (w 0x12400280ef018e 0x1e08080850922 0x15a421981f50ab5 0xc9c3dd80910176) (w 0x152c471805b108e 0x238c3af805b0096 0x28642a580770d06 0x1244024800501de)) (q (w 0x21418680070202 0x12e0638770800f 0x12c00380cb0ef9 0x2142488049000a) (w 0x28400040078202 0x1c44097836b03ce 0x1400587050e16 0xdac08e4049800e))) (q (q (w 0x12400587110e16 0x116c387400b800e 0x2644535869b0576 0x18341f484010b02) (w 0x1c741b588530d2a 0x100405586ac8093 0x1d9c50c82f701e6 0x1de0058007000a)) (q (w 0xfa415d890f00a1 0x24bc01783e107ce 0x4051813b06ce 0x3fc5884085800e) (w 0xfc43cd80f7131e 0x1c3d080510832 0x2c03b808503ce 0xa8c0a18a2a80a3)))))) (q (q (q (q (q (w 0xfbc07f86c503ba 0x1a545b386d707d6 0x19943a9805106d6 0x79c0038a190c5e) (w 0x12fc0058077010a 0x11f4188800080a3 0x1dc0428051000e 0x1bc00540518016)) (q (w 0x1402a875a80df 0x1a044fe86d880ab 0x13ec40b86b901fe 0x15400540858f96) (w 0x2504444405180a2 0x152c1208a5b005e 0x2c03780a30fe6 0x1daa02ac05103a2))) (q (q (w 0x1772050c00715fa 0x1dac56380a11542 0xddc0b040ab800e 0x2c00380510832) (w 0x95a05dc05503ce 0x83c53c83f3050e 0x1a540f18b1702a2 0x2ec1b587f30ad2)) (q (w 0x74402a81e7000a 0x5bc06d405580a2 0x1e84392879701c6 0x2ee00380050ed6) (w 0x7440f187350111 0x124405d808986d6 0x1fca02ac05100aa 0x15a414486f50cfe)))) (q (q (q (w 0x14402a87710f96 0x403740518016 0x1bc152800a80ab 0x2ee028805500df) (w 0x1d9a063c0d50809 0x1c00280a903c6 0x2a8413384048197 0x78c07b80fd0156)) (q (w 0x1c3b587a10142 0x32c05180a503a2 0x154028800b0176 0x15424880bb0112) (w 0x31e05180c68157 0x1dac00280a101c5 0x28600387970e4a 0x1c3d585b70295))) (q (q (w 0x124402880a10197 0x296c01c84e68143 0xdc464821f0c72 0x79c003877d0eda) (w 0x2841b5800b03a2 0x2ec02a80ab00ee 0x2d5c05a8640806f 0x200c318802f01f2)) (q (w 0x1f9414f883910ca 0x7445b3873515de 0x1cd414f403986d6 0x1eaa067c36b107a) (w 0x20e401c80070296 0x12440288037019e 0x28400581d103ce 0x2ec02a80ab00ee))))) (q (q (q (q (w 0x151c5b387e4806f 0x136c527816502de 0x16c517820f050e 0x2094471893113ca) (w 0x232431c86330906 0x1a04455887516ea 0x2841b58037012e 0x144005800500ee)) (q (w 0x2ac0f380550922 0x1b6201bc0bb03a2 0x3f407f86f50d3a 0x24c441284fb0d72) (w 0x1dc43e588dd0a96 0x2c01b80070f2a 0xe4028806e8073 0x1bd4331865480ab))) (q (q (w 0x1f1c0b781a701fa 0x74405180c7014a 0x124401b804a80df 0x1d6a025c0550072) (w 0x1bc02580050196 0x1d6c3b8803900aa 0x2c0288037000a 0x1e12f8005800e)) (q (w 0x53c29782bd055d 0x10ec21c84f505c2 0x1a5422a80a7069a 0x28e41b588830fe2) (w 0x86456e858711de 0x177c3178665115a 0xc5c0028a1911ba 0x136426d861505fa)))) (q (q (q (w 0x140be847b02aa 0xbcc01380b28017 0x1a52013c00502fa 0x23bc0138add001e) (w 0x177c25f840f0432 0x22b450c86650c5e 0x862007c00511ba 0x3c3b087e10492)) (q (w 0x1450c85df0016 0x12005c005041a 0x6842a4400f84ca 0x111c00188b50a1a) (w 0x1406882950566 0x19641f48a60804f 0xa0c13e821d0862 0x108c01885871462))) (q (q (w 0xde00288b50442 0x19c03a844503bd 0x7241208587002e 0x28c4311811f0856) (w 0xa4413985451456 0xe6002817b0506 0x10c428f81d50fc9 0xcec036899505fa)) (q (w 0x9f40f3804b800a 0x1cfc3b04051800a 0xdc0f3803900a2 0x18bc45a81a1005a) (w 0x9c0bd81651432 0x2c06c8027800a 0xb7c365402d800a 0xef401a8a370a36))))))) (q (q (q (q (q (q (w 0x2494323800d131e 0x1f043e388ef102e 0x1d6c38887cb0f8a 0x1a0c3328341005a) (w 0x237432b88151432 0x1152016c00b0a96 0x1c7c1a5845105a2 0x133c52240378f36)) (q (w 0x25dc15984470006 0xe00280d1052a 0xbf40f288c70859 0xe600281d902da) (w 0x160c23780370fc1 0xdf401480390902 0x286431785df0636 0x59406c884d0cea))) (q (q (w 0xa6002800300b2 0x147428d828d02e5 0xd2c4c78035092e 0x205c492864700e2) (w 0x1f143e0872b11de 0x164014875b0f96 0x177c01680c50006 0x205450c86830cca)) (q (w 0xe00588dd0cae 0x1ab413c86bd00ad 0x92407987610ec6 0x177c05987a311de) (w 0x1446e88151432 0x163c390898c8053 0x244124824f107a 0x12c43f0402d9432)))) (q (q (q (w 0x27b41218a2b051a 0xea401682590ece 0x1a5422a834d06d6 0x1643d188ef15ba) (w 0x177c00186150052 0x2c50c86650c5e 0x7ec0024003800a 0xde1488004806b)) (q (w 0x1201cc17d0009 0x3640024051840a 0x15e06b800480ab 0x12037c2770009) (w 0x34c00240778192 0x28e06680048143 0x12052c27b0009 0x9f400240ab84fe))) (q (q (w 0x31e14a80048177 0x12064c2810009 0x7fc00240cb82f6 0x33e1398004819b) (w 0x12068c2930009 0x16cc00240d384ea 0x35e32f800481ab 0x1206cc6710009)) (q (w 0xf1c00240db932a 0x38e418800481bf 0x12077c00702e9 0x1c23140f1952e) (w 0x3f60dc800481ef 0x12080c00703dd 0x101c0024107837a 0x42e48180048213))))) (q (q (q (q (w 0x12089c8210009 0xcec002411d8cf6 0x49e0038a688247 0x12096c9a30009) (w 0x1a9c002412f83e6 0x4d629d80048263 0x1209fc0070b31 0x25240024143956a)) (q (w 0x5160a28004828f 0x120a5c6c70009 0x80c002414f83ee 0x586104800482bb) (w 0x6620b1c20b0009 0x5540024167800e 0x5a6378800482ab 0x120b5c7330009))) (q (q (w 0x684002416f8432 0x55e0ab800482e7 0x120bac5ad0009 0x67400241779212) (w 0x5f61e4800482f7 0x120cbc7470009 0x30c0024199847e 0x5fe0bf80048187)) (q (w 0x120cec3a30009 0x564002415f82be 0x68610d800482b3 0x120d3c2590009) (w 0x1c16040b38166 0x5e60038178835f 0x120d9c50b0009 0xa2c00240118022)))) (q (q (q (w 0x4160828004836f 0x13120dcc28f0009 0x80400241bd800e 0x71e45280048387) (w 0x72002c47f0009 0x1c075401d800e 0x3ae0d1811e800f 0x3aa0d1cb330d59)) (q (w 0x3ba084c1a10212 0x1af45a1401f803e 0x11e429e40ef8242 0x8da001c0030016) (w 0x28c4217824100ce 0x764090828305fa 0x205c49287150176 0x406680550f8e))) (q (q (w 0x19e0b2834102ae 0x227c0f2806f02d9 0x1c544bc81210f4a 0x1f1c3e28165124a) (w 0x205c36188dd102a 0x19c00087cb0f2a 0x30c001800b08f2 0x12c3f040038006)) (q (w 0x286432c862f07e2 0x79c03680db0862 0x12e04580e68017 0x19e3e3892502d9) (w 0x552061cae30fc1 0x11ec073c1610a86 0x111419a805c82ab 0x5c03a81c50182)))))) (q (q (q (q (q (w 0x9042c386bd012a 0xa0c08f829d0282 0x152c41280bb025a 0x3942e440178196) (w 0x5cc199833d033e 0x18bc32c84310a92 0x263c3e2405d9432 0xfa402e88ef0f96)) (q (w 0x19402f88f70762 0x55400b80cf006a 0x23435640178006 0x1af422e875b11d6) (w 0x79c04d8125005e 0x164c50c862f002e 0x5e00181550a96 0x64447b8023157d))) (q (q (w 0x18bc04d80350336 0xa0c05d818b1432 0x20941508a2b11de 0x55400b81c90a96) (w 0x5e0aa80290006 0xdac22a802d0f7d 0x28e456e8801069a 0x31c11a844f053a)) (q (w 0x18bc2a588250506 0x214c3128a190cca 0x12c0924023818a 0x1b417a81e70bda) (w 0x8c05d81e50216 0xc00b847b01fa 0xb9c0c382ae8053 0x115458b883d0752)))) (q (q (q (w 0x2b7450a836b0d2a 0x1ec15080a711de 0x79405b80290392 0x18bc41280230176) (w 0x152c42686751432 0xc23d801701fa 0x8e14180aa802f 0x1d6437480d90171)) (q (w 0xd2c22787210eba 0x152c4128283018e 0x2e2016c1b30053 0xa0c06386ff086e) (w 0x1efc0d987350fb2 0x1ae2025c02d0e3a 0x2df40b38a2d01de 0x1d6c3e0872b11de))) (q (q (w 0x12e00b80030096 0x5e00b80030059 0x2c422a876911fd 0x2d543d087bf004a) (w 0x1f6439a871d0ece 0x164c317860d002e 0x152c50c8853018a 0x5e01c804b0006)) (q (w 0xb3c038821710c5 0x1f2c3ad8235001a 0x152c2c988250f8a 0x137c3418647005b) (w 0x26bc22181d91432 0x1c443ca87c70f66 0xc0b28039002e 0xa40ac40178096))))) (q (q (q (q (w 0x8d400b80ab0006 0x5e00b80ab0506 0x1b72025c34d0f2d 0x92414b83e900c6) (w 0x160c05e80ec80bb 0x152c2c987050ec2 0x79a02fc8dd102a 0x2d402f81f100ba)) (q (w 0x14174405d8072 0x1d9c3f288ff1556 0x17438e81a70fc2 0x5c03780b50006) (w 0x22c39e40058072 0x23fc0cb81e707e2 0x79a02ec03908f2 0x79a02fc125032e))) (q (q (w 0x23fc0cb805d169e 0x5c23c80b500be 0x38a002c0050072 0xc059805d8052) (w 0xb5c3aa4005800a 0xb5202fc7610eb2 0x13b4299854f0a32 0x136c50c868309d6)) (q (w 0x1efa03ac71f0492 0x1d43f087a105ae 0x34c06280af00be 0x195c00b81650072) (w 0x17e002800311ba 0x23fc04380250379 0x1d9c3d080c30f7e 0x2d4062805d0e3a)))) (q (q (q (w 0x214c306854b0b26 0x3f402f88dd0cae 0xc00b800508f6 0x92411e876080bb) (w 0x209425f816f15ba 0x2864332862f0a96 0x17c0d381b880bf 0xc042ac405f800a)) (q (w 0x841fc85010aa6 0x92408684c9052e 0x24446e865700ea 0x860048a1901e6) (w 0x1c7c01081d7003d 0x25a4435401f8012 0x1d64095872d07f2 0x3b400f876105ee))) (q (q (w 0x18942a5859311fe 0x2864332804b10a6 0x12b4278401f8122 0x1c1438b8b0b00ea) (w 0x19940628029003e 0x943b4401f9432 0x1e843df88ff08aa 0x1cd438e876716aa)) (q (w 0x1994306804b003e 0x214c06285930c5e 0x174002854b1432 0xc00b80b500be) (w 0x28b44a8891c800b 0x6e455588ef0576 0x164c40a80ed005e 0x2d4001854b11ba))))))))) (q (q (q (q (q (q (q (w 0x5c3e287cb0e22 0xb40de401f800a 0xa84167864703ae 0x20942c986830cae) (w 0x286446e800d11de 0x1f2c3ad87c70a96 0x363ca87b30f8a 0x12640178121020d)) (q (w 0x23742c9881501da 0x3407e846d0a96 0x7c40b87c5016a 0xc00b80050e22) (w 0x215c04581a2800b 0x5e23d80fc801b 0x50c103802f02d5 0x33405180a50dea))) (q (q (w 0x1c4401c8005028a 0x1400080030f66 0x215c12088e0803f 0x1af435c80cd16fa) (w 0xaec0908aab005e 0x237440a8a3704f2 0x1f2c49287c70e22 0xc00f80010f8a)) (q (w 0xfc429a4021800a 0xa60008004804b 0x6f402082c50b8d 0x24944d78795059e) (w 0x1c443e287b30f8e 0x23742c986570052 0xc00f80210a96 0x1400f847902fe)))) (q (q (q (w 0x1635e81468007 0x7e08f80d1025d 0x562010c05701cd 0x1f42b783f1004e) (w 0x8402b81e70382 0x9e001847b0022 0x17b41db81f1034d 0x15c0f380270636)) (q (w 0xc23d80110042 0xbf40b2851e804f 0x8d4141812301e2 0x8401387c50f8e) (w 0x662010c00308f6 0x78400bc017009e 0x9e00180110042 0x5c0f38251030d))) (q (q (w 0xe1425140298022 0x1f1c3ca82c3008e 0xa43ad87c50f66 0x9c42688d10cea) (w 0x44010801703ce 0x10c409a40178006 0xc050800e8043 0x5c0ce400f802e)) (q (w 0x212007c00f08f2 0x443d286650d06 0x1a400087951432 0x1e200bc00f0006) (w 0x70403e80970dae 0x43d987a501ee 0x9e008834102ae 0x1a7c24b8529123d))))) (q (q (q (q (w 0x5fc2378815070a 0x1ecc23c87c711ba 0xa63d287c50586 0x1e5401480f70289) (w 0x5c01380010f96 0xe00780030022 0x3e01c839b0635 0x1d62006c00d0819)) (q (w 0x7f409640178696 0xbc35e800c804f 0x3b400488fe801b 0x2822004c8530aca) (w 0xb609b802991aa 0x34016812d023d 0x79c065854b104a 0x58c23e800307ba))) (q (q (w 0x2dea016c0bb0506 0x8540d288eb070a 0x106429861b03ce 0x152c00688250051) (w 0x4dc28a839d03ce 0x2ec14181750a7e 0xa60168003033a 0x1174515802f0be5)) (q (w 0x17b44298565024a 0x81c00b402d83ce 0x1640ad802f034e 0x47c09b802d001e) (w 0x32c001812d038e 0x113c2a5882508fa 0x2ec0b180290506 0xa0c1ce802c801f)))) (q (q (q (w 0x4dc05d853f0a2a 0x3c014812d023e 0x3e06480030196 0x49415d83cd0081) (w 0xf740f384a914b2 0x4dc036803908fa 0x32c0078035023e 0x1d2447740178006)) (q (w 0xaec1f4899715ba 0x23dc255802f034e 0xd3c113815b0952 0xc01a811f026e) (w 0x214c306847d0196 0x14400780170072 0x644081400f801e 0xc063801f036a))) (q (q (w 0x5e00781a102c2 0x2ac08482830019 0x3c00183dd03ce 0x47a006c01708fa) (w 0x5e007817d0342 0x6d40c2819100a5 0xc0068017026e 0x3c06f400d801e)) (q (w 0x23ac0f5400d801a 0x2c743ae87590eb6 0xf741a0849103ce 0x79c05a812508fa) (w 0xe423e805507ba 0x32007c003001a 0x13a4221401780aa 0x1e543d9853708b6)))))) (q (q (q (q (q (w 0x18345aa87c711de 0x123c50c868310a6 0x1641f082bb07d2 0x28c014c06b07ce) (w 0x3c006816500c6 0x1bf2016c0170072 0x5c01681e70be2 0x3c42985650c4a)) (q (w 0x3e01c800d016a 0x23ac3ad808d0aa5 0x88c18480ed0e42 0x7642b288a90116) (w 0x494429800911fe 0x11b40f383410b96 0x154266829900d6 0x340378165016a))) (q (q (w 0xa2016c003001e 0x34c0b2814b00c6 0x3c0168039001a 0x2c74092400f802e) (w 0x2d400781e70bda 0x40a007c02d001a 0x28c01b80eb0d7a 0x574007800d02fa)) (q (w 0x644029816a8053 0x5d40ae402d836a 0xa4016801701fa 0x38a00bc003001e) (w 0x934014c11f006e 0x3c0be800308fa 0xdc0524017802e 0x1435e80eb03fa)))) (q (q (q (w 0xa408c801e800b 0x40a00fc003036a 0x5c00780050146 0x3c00f4005801a) (w 0x7f454780a4801b 0x7240c88193023e 0x5e00b800f001a 0x4dc08f819501c5)) (q (w 0x14c0068115030a 0x3c0018005002e 0xe4066815e800b 0x14006c2ff08fa) (w 0x14fc00c400f8006 0x9a409d80d502d2 0x160018005001e 0x9bc0d982830c45))) (q (q (w 0xc06581b7023e 0x5f4082400f800a 0xc002800f0022 0x9a007c00f01be) (w 0xc0078119036e 0x3e00280a1000a 0x3c1528003001a 0x15a4001c003000a)) (q (w 0x92404e40058506 0x16c3f98213139a 0x286433281d10c02 0x12fc0b288dd116e) (w 0xe2c005400d8006 0x19c09180db138a 0x2ec0f2806d00ca 0x4fa005c165168e))))) (q (q (q (q (w 0x24fc00a820f089a 0x180402d87f30292 0x237445b81bb0ad2 0x79405b81810312) (w 0x19cc00580050176 0x594001800d0d32 0xc0118568800b 0x16a40934005800a)) (q (w 0x16a40bc400b831a 0x90c116400d831e 0x1404118400f83d2 0x1c94007871f01c2) (w 0x21342b08add0f2e 0x15d2008c03b0086 0x180200ac05b0fb2 0x15a406e82450016))) (q (q (w 0x4c3b3400b83a2 0xd841ac81d88027 0x28dc43c81ad0576 0xbc46e881504f2) (w 0xbc4e988dc802f 0x90c11485748033 0x3744f281d100e2 0x8e39787cd003f)) (q (w 0x216c0e880710029 0x8c0948569001e 0x22dc50c85df0012 0x23fc426856111ba) (w 0x5600280b50006 0x1584013c00f0015 0x237442685df116e 0x1c4c38084bf1432)))) (q (q (q (w 0x2c00685628053 0xa2006c1d10c02 0xc00a87170252 0x1fcc0098568802b) (w 0x1c8425f8a190cca 0x5400187610eba 0x110425780e88027 0x8c001401595d6)) (q (w 0x5609480148047 0x16c00a87d1004d 0x3b401d80230252 0x2d447f8b210012) (w 0x164c4718a190bbe 0x21344dc854b0b9a 0x5440b840098006 0x2bac2f781a9145a))) (q (q (w 0x3c049884d1372 0x100c2a585cd0252 0x1c64094854b11c6 0x1400487170e26) (w 0x1482004c0130006 0x744080820f002e 0x28642ef80dd0ad2 0x1d842c1884d0cea)) (q (w 0x170459087550ec6 0x3b447f85770cfa 0x152c2c98005016a 0x1c1439080130006) (w 0x1e5c00f40058012 0x17ec03e81e70772 0x10c01f802f11fe 0x16c2c98a190bbe))))))) (q (q (q (q (q (q (w 0x442004c54b11c6 0x15b4007c64d021e 0x440d5871e8027 0x100a008c0430f42) (w 0x56001854b11c6 0x177c00a822901b9 0xc00ac8571432 0x7e0dd8002802f)) (q (w 0xc3ae87210c69 0x163a013c7050047 0xdcc01282551572 0x94c3ad81e303aa) (w 0x7443ae87210ece 0xc3f98569041e 0xa6585821e804b 0x79a00bc017003d))) (q (q (w 0x4400b402d95fe 0x3a008c003003e 0x199402d82130aee 0x2864122824311c6) (w 0x7443f985690a96 0xc3c4b287f2802f 0x140018015005e 0x7c0168011003e)) (q (w 0x4442d80168023 0x7c00284910006 0x5609e80028023 0x1c1400185ff0045) (w 0x4401340178022 0x214c45480248047 0x2aa40f38023005e 0x4403f8705002e)))) (q (q (q (w 0xfec1a44005800a 0x1f2a008c0bf0a4a 0x1214208401781ea 0x44c11d40238906) (w 0x15a41208283019a 0x14012c0030fe6 0x5dc0b28018800b 0x7442b482830156)) (q (w 0x9e04187ca8033 0x60c3f9808911dd 0xc016c25b0922 0x1400c8002806b) (w 0x119c0f187b08033 0x22a43f988ef1472 0xdd455f403790a6 0x1ec47780ff0073))) (q (q (w 0x1dc01b81d10fe6 0x14001801900ae 0x11dc0ce4005804a 0x2d40bd4019800a) (w 0xc4ee80ed00fa 0xc021800502ae 0x96531800502ae 0x18400180150305)) (q (w 0x1fcc0014015800a 0x11e003854a8083 0x2ec064802f12e1 0x102025c00301f2) (w 0x7e400140418b0e 0x400b404f8032 0x1040018019009e 0x70c09c81748003))))) (q (q (q (q (w 0x11e43f98241023a 0x104001800102fe 0x140154001800a 0x2e121800a802f) (w 0x140018057029d 0xd040ab80408057 0x35a000c0050002 0x13e0028041862e)) (q (w 0x11e00280470005 0x232c45980431351 0x9244e68a0680a7 0x22c0e8805315ba) (w 0x2a029c1e70006 0xfc4415400b8bbe 0x1c4438b871d00ab 0x742fd4057934e))) (q (q (w 0xc40688c5003b 0x14f202cc08b000a 0x1b4202ec00508ee 0x1ce202fc001000a) (w 0x1d842ff81d10152 0x18e3ad87670eaa 0x79c031805300ad 0x14e001805d00be)) (q (w 0x14a02bc0470f89 0x1409880050082 0x16c29c800e8083 0x22dc1f783eb0046) (w 0x9141218665142a 0x15a450c88dd011e 0x22c24881d10fe6 0x15842b2801c801f)))) (q (q (q (w 0x1400185b50b72 0x11dc0cb401d8116 0x22c00a4053800a 0x79c00b800500c2) (w 0x117c0d7401580a6 0x1d642ff88eb0152 0x1c843ae875b0eaa 0x1840208003002a)) (q (w 0x560298017000a 0x5e4e68a070f41 0x10c46289a90461 0x92406e88b30bbe) (w 0xc200bc1d1002e 0x202415d832b071e 0x192c362802f093a 0x27340038b411142))) (q (q (w 0x1400080030fc2 0x20241788030800f 0x8c411786db03ca 0x22cc2ef802f118a) (w 0x1c12480dd12ea 0x400b803d08da 0x1e002800303a2 0xcbc074802f0555)) (q (w 0x127424c82bb095e 0x16d42dc89b90aca 0x1cd44e687bf111a 0x1b6a00bc3410fc2) (w 0x6c4403802f038a 0x3742ef88390c02 0xc4c0b280170492 0xf4026846d096e)))))) (q (q (q (q (q (w 0x1c03e878d006a 0x540208001000a 0x2a003c00303a2 0x22844658059003a) (w 0x1f643f08735139a 0x216c045800303a2 0x5425f800703ce 0xc25f809f0006)) (q (w 0x1b942f04007802a 0x1c7406e8129095a 0x1c38289a70e2e 0x1e0018015000a) (w 0x1c00c80250235 0xc0df802c800f 0x3c0c1400b800a 0x79c0458133027a))) (q (q (w 0xc35080030016 0xfc00980088017 0x18d403887bf0486 0x15a4248885b0fe6) (w 0x286433280230bbe 0xc46e88b700b6 0x8432c40098016 0x1d6c002814d11d6)) (q (w 0xe744fc400b8012 0x3e0008005012a 0xfc01d88370159 0x213431a88d1005e) (w 0xdc400781e711d6 0x78c1b080a906e6 0x1d6c3b3800b0eb2 0xc00487210eba)))) (q (q (q (w 0x11e400281168013 0x1f82005c0070012 0x15c0458133008e 0x2400581e70116) (w 0x1d8447585968017 0x1d743ad8767029a 0x2e00480050016 0xec02380450b3d)) (q (w 0x18d403887e10486 0x8c02d885b0fe6 0x286433285df00e6 0x1c00188dd116e) (w 0x204008400f8012 0x1d5407688570606 0x22b43ae87210bfe 0x137c360401191ba))) (q (q (w 0x24439e85d507f2 0x1fcc18f8253049e 0xf042e780110062 0x1c8423c8001000a) (w 0x1d643b387630eba 0xc50c86650ec2 0x4439681e68023 0x1d9c3b088530aca)) (q (w 0x14007875d0eb6 0x7c0058009000e 0x55a005c0250013 0x1c32007c0050092) (w 0x2864317800f0052 0x1c7400281570682 0x2400587110e32 0x149c0164007800e))))) (q (q (q (w 0x2600380050006 0x2e00380ff0001 0xdd404683ef1415 0x216c0388243157e) (w 0x18bc2ef81d10fe6 0x1a840058a190cca 0x15a445b805b0036 0x1c00481e711ba)) (q (w 0x2004c0030922 0x284025400f81f6 0x4002809900a2 0x90c471800c8023) (w 0xce4019863902a2 0x1ec40e9846702a6 0x1cd44e686ff0d8a 0x1afa006c7670fb2))) (q (q (w 0x12b441287610cd6 0xfc410f86190c72 0x2afc02a400d801a 0x3443383750d8a) (w 0x79c25f802703a2 0x7440078011009e 0xd400480030016 0xe44774009800e)) (q (w 0x2c015825d006e 0xc003800f0012 0x25c050817a8007 0x400280070006) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h67 h73 h80 h95 h96 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1274,Z2242,Z3665⟩,⟨Z518,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u80 Z814 80),Z1855,(R (R Z2933 u59 59) u61 61),Z3961⟩,⟨Z1064,Z2067,Z3446,Z4081⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1329 82),Z2307,Z3735⟩,⟨(R u73 Z554 73),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3886⟩,⟨Z917,(R u34 Z1906 34),(R Z2991 u62 62),Z3983⟩,⟨(R u82 Z1109 82),Z2117,Z3498,(R Z4112 u124 124)⟩⟩,⟨⟨Z318,Z1394,Z2362,Z3784⟩,⟨Z634,Z1754,Z2706,Z3913⟩,⟨(R (R Z967 u67 67) u81 81),Z1958,(R u128 (R u126 Z3217 126) 128),Z4024⟩,⟨(R Z1178 u119 119),Z2170,Z3560,(R Z4133 u112 112)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1452,Z2446,Z3817⟩,⟨(R Z695 u16 16),(R u34 Z1802 34),(R Z2778 u62 62),(R Z3938 u124 124)⟩,⟨(R u82 Z1010 82),Z2011,Z3333,Z4044⟩,⟨Z1214,(R (R Z2219 u111 111) u123 123),Z3616,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1290 18),(R (R Z2272 u112 112) u124 124),Z3683⟩,⟨Z530,(R u32 Z1503 32),(R u98 (R u82 Z2577 82) 98),Z3862⟩,⟨(R u18 (R u1 Z836 1) 18),Z1872,Z2946,Z3967⟩,⟨Z1076,(R Z2088 u9 9),Z3460,Z4091⟩⟩,⟨⟨Z247,Z1349,(R Z2324 u111 111),Z3747⟩,⟨Z581,(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),Z3898⟩,⟨Z935,(R u34 Z1917 34),Z3085,Z3997⟩,⟨Z1132,(R u34 Z2128 34),Z3517,Z4117⟩⟩,⟨⟨Z334,(R u32 Z1401 32),(R u126 Z2374 126),Z3791⟩,⟨Z647,Z1769,(R (R Z2724 u55 55) u61 61),Z3919⟩,⟨(R u18 Z972 18),(R Z1982 u55 55),(R u126 (R Z3228 u125 125) 126),Z4028⟩,⟨Z1182,Z2177,Z3577,(R Z4138 u112 112)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z1468 u31 31),(R (R Z2460 u16 16) u64 64),Z3829⟩,⟨Z735,(R u34 Z1815 34),(R u56 Z2871 56),Z3944⟩,⟨Z1027,(R u56 Z2017 56),Z3341,Z4051⟩,⟨Z1239,Z2223,Z3620,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1302 18),Z2281,Z3697⟩,⟨(R u73 Z539 73),(R u126 Z1533 126),Z2594,Z3868⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,(R (R Z2959 u123 123) u125 125),(R Z3972 u112 112)⟩,⟨(R u18 Z1087 18),(R u73 Z2094 73),Z3465,Z4103⟩⟩,⟨⟨Z302,(R (R Z1366 u31 31) u59 59),Z2329,Z3760⟩,⟨(R u80 Z610 80),(R u98 Z1735 98),(R u56 Z2654 56),Z3904⟩,⟨Z940,(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),Z4007⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2145 98),Z3536,(R Z4122 u124 124)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u32 Z1411 32),(R u63 Z2390 63),Z3801⟩,⟨Z654,Z1780,Z2745,Z3926⟩,⟨(R u18 Z985 18),Z1988,Z3319,Z4034⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z2193 u59 59),Z3589,Z4143⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z1473 u31 31) u61 61),Z2511,Z3833⟩,⟨(R Z750 u31 31),(R u98 Z1829 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3950⟩,⟨Z1039,(R u56 Z2025 56),Z3390,(R Z4056 u112 112)⟩,⟨(R Z1259 u9 9),Z2229,Z3639,(R Z1259 u9 9)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1316 82),(R Z2297 u61 61),Z3719⟩,⟨Z545,(R u126 Z1546 126),(R (R Z2616 u55 55) u59 59),Z3882⟩,⟨(R u82 Z910 82),(R (R Z1900 u69 69) u97 97),Z2965,Z3976⟩,⟨(R u18 Z1095 18),Z2102,Z3491,Z4107⟩⟩,⟨⟨Z310,(R (R Z1389 u95 95) u123 123),Z2342,Z3764⟩,⟨Z622,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u56 Z2665 56),(R Z3909 u112 112)⟩,⟨Z952,(R u98 Z1943 98),(R Z3097 u64 64),Z4018⟩,⟨Z1158,(R u98 Z2157 98),Z3542,Z4127⟩⟩,⟨⟨(R Z377 u16 16),Z1423,(R u63 Z2398 63),Z3809⟩,⟨(R u73 Z663 73),(R (R Z1796 u67 67) u97 97),(R (R Z2752 u119 119) u125 125),(R Z3931 u112 112)⟩,⟨(R u82 Z999 82),(R Z2006 u111 111),Z3325,Z4040⟩,⟨(R u32 Z1199 32),Z2198,Z3602,(R Z4149 u124 124)⟩⟩,⟨⟨Z498,(R Z1494 u95 95),(R (R Z2537 u81 81) u97 97),Z3841⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1841 98),Z2912,Z3954⟩,⟨Z1048,Z2044,Z3422,Z4060⟩,⟨Z1265,Z2235,Z3647,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u73 Z1277 73),Z2247,Z3670⟩,⟨Z519,Z1500,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),Z1866,(R (R Z2934 u59 59) u61 61),Z3963⟩,⟨(R (R Z1070 u69 69) u81 81),Z2070,Z3451,Z4083⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1331 82),Z2311,Z3738⟩,⟨Z557,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3895⟩,⟨Z922,(R u34 Z1910 34),(R u126 Z2997 126),Z3985⟩,⟨(R u82 Z1113 82),(R u34 Z2119 34),Z3500,Z4114⟩⟩,⟨⟨Z320,(R u32 Z1395 32),(R u126 Z2363 126),Z3786⟩,⟨Z638,Z1763,Z2710,Z3915⟩,⟨(R (R Z969 u67 67) u81 81),Z1965,(R u128 (R u126 Z3218 126) 128),(R Z4025 u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2172,Z3572,(R Z4134 u112 112)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1453,(R Z2456 u64 64),Z3823⟩,⟨(R u80 Z709 80),(R u34 Z1810 34),(R u126 Z2787 126),Z3940⟩,⟨(R u82 Z1011 82),Z2013,Z3335,Z4045⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z2220 u123 123),Z3617,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1293 18),(R (R Z2274 u112 112) u124 124),Z3684⟩,⟨Z531,(R u32 Z1512 32),(R u98 (R u82 Z2583 82) 98),Z3863⟩,⟨(R u18 (R u1 Z838 1) 18),Z1874,Z2947,Z3969⟩,⟨(R u18 Z1077 18),(R Z2089 u9 9),Z3462,Z4093⟩⟩,⟨⟨Z289,Z1355,(R (R Z2325 u111 111) u125 125),Z3749⟩,⟨(R Z588 u16 16),(R u34 (R u1 Z1669 1) 34),Z2647,Z3900⟩,⟨Z936,(R u34 Z1918 34),Z3086,(R Z3999 u112 112)⟩,⟨Z1135,(R u34 Z2131 34),Z3519,Z4118⟩⟩,⟨⟨Z335,Z1403,Z2384,Z3792⟩,⟨Z648,Z1770,(R (R Z2726 u55 55) u61 61),Z3922⟩,⟨(R u18 Z981 18),(R Z1983 u55 55),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4029⟩,⟨(R u32 Z1184 32),Z2179,Z3578,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1469 u31 31) u61 61),(R (R Z2461 u16 16) u64 64),Z3830⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1826 98),(R u56 Z2872 56),Z3945⟩,⟨Z1032,(R u56 Z2019 56),Z3382,Z4053⟩,⟨Z1242,Z2224,Z3632,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1303 18),Z2283,Z3704⟩,⟨(R u73 Z541 73),(R u126 Z1535 126),Z2597,Z3875⟩,⟨(R u82 Z906 82),Z1881,(R (R Z2960 u123 123) u125 125),Z3973⟩,⟨(R u18 Z1088 18),Z2096,Z3467,Z4104⟩⟩,⟨⟨Z303,(R (R Z1367 u31 31) u59 59),Z2330,Z3761⟩,⟨Z615,(R u98 Z1736 98),Z2655,Z3906⟩,⟨Z941,(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),Z4011⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2148 98),Z3538,(R Z4124 u112 112)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u32 Z1412 32),(R u63 Z2392 63),Z3803⟩,⟨(R u73 Z656 73),Z1789,(R (R Z2747 u119 119) u125 125),Z3928⟩,⟨(R u18 Z986 18),Z1991,Z3321,Z4036⟩,⟨(R u56 Z1192 56),(R Z2194 u59 59),Z3591,Z4144⟩⟩,⟨⟨(R u73 Z486 73),Z1478,Z2512,Z3835⟩,⟨(R u80 Z751 80),(R u98 Z1836 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3951⟩,⟨Z1043,(R u56 Z2028 56),Z3397,Z4057⟩,⟨(R Z1260 u9 9),Z2230,Z3641,(R Z1260 u9 9)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u82 Z1319 82),(R Z2299 u61 61),Z3722⟩,⟨Z548,(R u32 Z1617 32),(R (R Z2619 u55 55) u59 59),Z3883⟩,⟨(R u82 Z912 82),(R (R Z1901 u69 69) u97 97),Z2968,Z3978⟩,⟨(R u82 Z1103 82),(R u73 Z2103 73),Z3493,Z4108⟩⟩,⟨⟨Z314,(R (R Z1390 u95 95) u123 123),Z2344,Z3765⟩,⟨Z628,Z1746,Z2671,Z3910⟩,⟨Z961,(R u98 Z1948 98),(R u128 (R u126 Z3214 126) 128),Z4020⟩,⟨Z1167,(R u98 Z2158 98),Z3543,Z4128⟩⟩,⟨⟨(R Z378 u16 16),Z1428,(R u63 Z2399 63),Z3810⟩,⟨Z671,Z1799,Z2753,Z3934⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),Z3327,(R Z4041 u112 112)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2205,Z3603,(R Z4150 u124 124)⟩⟩,⟨⟨(R Z511 u66 66),(R (R Z1495 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3842⟩,⟨(R u80 Z804 80),Z1850,Z2921,Z3955⟩,⟨Z1051,(R (R Z2063 u112 112) u120 120),Z3424,Z4062⟩,⟨(R u73 Z1267 73),Z2236,Z3649,(R u73 Z1267 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u73 Z1280 73),Z2253,Z3680⟩,⟨Z522,(R u32 Z1501 32),(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),Z1867,(R (R Z2935 u59 59) u61 61),Z3964⟩,⟨(R (R Z1072 u69 69) u81 81),Z2076,Z3456,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1341,Z2320,Z3739⟩,⟨(R Z563 u67 67),(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),Z3896⟩,⟨Z924,(R u34 Z1911 34),(R u126 Z2998 126),Z3993⟩,⟨(R u82 Z1120 82),(R u34 Z2122 34),Z3505,(R Z4115 u112 112)⟩⟩,⟨⟨Z322,(R u32 Z1399 32),Z2364,Z3787⟩,⟨(R Z640 u9 9),Z1765,(R (R Z2721 u55 55) u61 61),(R Z3916 u124 124)⟩,⟨Z970,Z1971,(R u128 (R u126 Z3219 126) 128),Z4026⟩,⟨(R (R Z1180 u95 95) u119 119),Z2174,Z3574,(R Z4135 u112 112)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1455,(R (R Z2458 u16 16) u64 64),Z3826⟩,⟨Z722,(R u34 Z1811 34),(R u126 Z2788 126),Z3941⟩,⟨Z1023,(R u56 Z2014 56),Z3337,Z4047⟩,⟨Z1235,(R (R Z2221 u111 111) u123 123),Z3618,(R Z4160 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1297 18),(R (R Z2275 u112 112) u124 124),Z3686⟩,⟨(R Z533 u9 9),(R u32 Z1514 32),(R u98 (R u82 Z2586 82) 98),Z3864⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,Z2948,Z3970⟩,⟨(R u18 Z1081 18),Z2091,Z3463,Z4097⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1363 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨(R Z590 u16 16),(R u34 Z1719 34),(R u56 Z2652 56),Z3901⟩,⟨Z937,(R u34 Z1922 34),Z3087,Z4002⟩,⟨Z1141,(R u34 Z2132 34),Z3521,Z4119⟩⟩,⟨⟨Z336,Z1404,(R u63 Z2385 63),Z3799⟩,⟨(R u73 Z650 73),Z1777,Z2732,Z3923⟩,⟨(R u18 Z982 18),(R Z1984 u55 55),Z3317,Z4031⟩,⟨(R u32 Z1187 32),Z2185,Z3579,Z4141⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z1470 u31 31) u61 61),Z2488,Z3831⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1827 98),(R u56 Z2875 56),Z3947⟩,⟨Z1037,Z2020,Z3384,Z4054⟩,⟨Z1248,Z2226,Z3633,Z1248⟩⟩⟩,⟨⟨⟨Z141,(R u18 Z1305 18),Z2285,Z3716⟩,⟨(R u73 Z542 73),(R u126 Z1536 126),Z2598,Z3880⟩,⟨(R u82 Z907 82),Z1886,(R (R Z2961 u123 123) u125 125),Z3974⟩,⟨(R u18 Z1089 18),(R u73 Z2097 73),Z3488,(R Z4105 u112 112)⟩⟩,⟨⟨Z306,Z1375,Z2331,Z3762⟩,⟨Z618,(R u98 Z1739 98),Z2656,Z3907⟩,⟨Z948,(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64),(R Z4013 u124 124)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2151 98),Z3539,Z4125⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u32 Z1413 32),(R u63 Z2394 63),Z3805⟩,⟨(R u73 Z657 73),(R (R Z1794 u67 67) u97 97),(R (R Z2748 u119 119) u125 125),Z3929⟩,⟨(R u82 Z997 82),Z1997,Z3323,Z4038⟩,⟨(R u32 Z1196 32),(R Z2195 u59 59),Z3594,Z4147⟩⟩,⟨⟨(R u73 Z489 73),Z1481,Z2513,Z3837⟩,⟨(R u80 Z752 80),(R u98 Z1837 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3952 u112 112)⟩,⟨Z1044,(R u56 Z2031 56),Z3399,Z4058⟩,⟨Z1262,Z2231,Z3642,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u82 Z1323 82),(R Z2300 u61 61),Z3726⟩,⟨(R u73 Z550 73),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨(R u82 Z914 82),(R (R Z1903 u69 69) u97 97),Z2969,(R Z3979 u124 124)⟩,⟨(R u82 Z1107 82),(R u73 Z2106 73),Z3495,Z4109⟩⟩,⟨⟨Z315,(R (R Z1392 u95 95) u123 123),(R Z2354 u62 62),Z3773⟩,⟨Z632,Z1751,(R (R Z2699 u120 120) u124 124),Z3911⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1950 98),(R u128 (R u126 Z3215 126) 128),Z4022⟩,⟨(R Z1176 u95 95),(R u98 Z2160 98),Z3553,Z4130⟩⟩,⟨⟨Z402,(R (R Z1446 u96 96) u124 124),(R u63 Z2401 63),Z3813⟩,⟨Z681,(R u34 Z1800 34),(R u56 Z2756 56),Z3935⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),Z3328,Z4042⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2211,Z3613,Z4153⟩⟩,⟨⟨Z512,(R (R Z1496 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),Z3848⟩,⟨(R u80 Z805 80),Z1852,Z2922,Z3958⟩,⟨Z1053,Z2064,Z3427,(R Z4063 u124 124)⟩,⟨(R u73 Z1271 73),Z2240,Z3651,(R u73 Z1271 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1288,Z2258,Z3682⟩,⟨Z529,(R u32 Z1502 32),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),Z1868,(R (R Z2938 u59 59) u61 61),Z3965⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z2086 u9 9),Z3458,Z4088⟩⟩,⟨⟨(R u1 Z213 1),Z1344,(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3897⟩,⟨Z926,(R u34 Z1916 34),(R Z3015 u124 124),Z3995⟩,⟨Z1129,(R u34 Z2125 34),Z3506,Z4116⟩⟩,⟨⟨Z323,(R u32 Z1400 32),(R u126 Z2365 126),Z3789⟩,⟨(R u73 Z645 73),Z1768,(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨(R u18 Z971 18),(R Z1979 u55 55),(R u126 Z3223 126),Z4027⟩,⟨(R (R Z1181 u95 95) u119 119),Z2175,Z3575,(R Z4136 u112 112)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1464,(R (R Z2459 u16 16) u64 64),Z3828⟩,⟨Z724,(R u34 Z1813 34),(R Z2802 u120 120),Z3943⟩,⟨Z1025,Z2016,Z3339,(R Z4048 u124 124)⟩,⟨Z1236,(R (R Z2222 u111 111) u123 123),Z3619,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1299 18),Z2276,Z3688⟩,⟨(R Z536 u9 9),(R Z1525 u62 62),(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨(R u18 Z890 18),Z1877,Z2958,Z3971⟩,⟨(R u18 Z1083 18),Z2093,Z3464,(R Z4099 u124 124)⟩⟩,⟨⟨Z300,(R (R Z1364 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨(R u80 Z604 80),(R u34 (R Z1729 u2 2) 34),(R u56 Z2653 56),Z3902⟩,⟨Z938,(R u98 Z1932 98),Z3091,Z4005⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),Z3524,Z4121⟩⟩,⟨⟨Z346,(R u32 Z1407 32),(R u63 Z2388 63),Z3800⟩,⟨(R u73 Z651 73),Z1778,Z2736,Z3924⟩,⟨(R u18 Z983 18),Z1985,Z3318,(R Z4032 u124 124)⟩,⟨(R u32 Z1190 32),(R Z2191 u59 59),Z3582,Z4142⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z1471 u31 31) u61 61),Z2499,Z3832⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1828 98),(R u56 Z2878 56),Z3949⟩,⟨Z1038,(R u56 Z2021 56),Z3385,Z4055⟩,⟨(R Z1256 u9 9),Z2228,Z3635,(R Z1256 u9 9)⟩⟩⟩,⟨⟨⟨Z184,(R u18 Z1306 18),Z2294,Z3718⟩,⟨Z544,(R u126 Z1545 126),(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨(R u82 Z909 82),Z1892,(R (R Z2964 u123 123) u125 125),Z3975⟩,⟨(R u18 Z1094 18),(R u73 Z2100 73),Z3489,Z4106⟩⟩,⟨⟨Z308,(R Z1388 u95 95),Z2333,Z3763⟩,⟨Z621,(R u98 Z1742 98),(R u56 Z2664 56),Z3908⟩,⟨Z950,(R u98 Z1942 98),(R (R Z3096 u59 59) u64 64),Z4017⟩,⟨Z1156,(R u98 Z2154 98),Z3540,Z4126⟩⟩,⟨⟨Z353,Z1418,(R u63 Z2396 63),Z3806⟩,⟨Z660,(R (R Z1795 u67 67) u97 97),(R (R Z2750 u119 119) u125 125),Z3930⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3324,Z4039⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2196 u59 59),Z3596,Z4148⟩⟩,⟨⟨(R u73 Z492 73),Z1490,Z2525,Z3839⟩,⟨(R u80 Z755 80),(R u98 Z1839 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3953⟩,⟨Z1046,Z2041,Z3417,Z4059⟩,⟨(R u73 Z1264 73),Z2233,Z3644,(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u82 Z1325 82),(R Z2302 u61 61),Z3733⟩,⟨(R u73 Z551 73),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2636,Z3885⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1905,(R Z2990 u62 62),Z3981⟩,⟨(R u82 Z1108 82),(R u73 Z2109 73),Z3496,Z4111⟩⟩,⟨⟨Z317,(R (R Z1393 u95 95) u123 123),(R u126 Z2361 126),Z3774⟩,⟨Z633,Z1752,Z2700,Z3912⟩,⟨(R (R Z966 u67 67) u81 81),Z1955,(R u128 (R u126 Z3216 126) 128),Z4023⟩,⟨(R (R Z1177 u95 95) u119 119),Z2166,Z3559,(R Z4131 u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1447,(R u63 Z2402 63),Z3816⟩,⟨(R Z694 u16 16),(R u34 Z1801 34),(R u56 Z2757 56),Z3937⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z3331,Z4043⟩,⟨Z1211,(R (R Z2217 u111 111) u123 123),Z3614,Z4155⟩⟩,⟨⟨Z517,(R (R Z1497 u95 95) u125 125),Z2541,Z3849⟩,⟨(R u80 Z808 80),Z1854,Z2932,(R Z3959 u124 124)⟩,⟨Z1058,Z2065,Z3437,Z4079⟩,⟨(R u73 Z1273 73),Z2241,Z3661,(R u73 Z1273 73)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
