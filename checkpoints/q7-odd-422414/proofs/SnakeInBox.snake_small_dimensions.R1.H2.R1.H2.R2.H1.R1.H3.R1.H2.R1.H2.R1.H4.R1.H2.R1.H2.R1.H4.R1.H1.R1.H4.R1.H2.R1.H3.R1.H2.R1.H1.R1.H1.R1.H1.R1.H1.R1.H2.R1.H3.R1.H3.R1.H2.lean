import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2521993 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96768768655502) (lf 6510288969) (lf 3350935)) (node (lf 783705509597364358) (lf 103916399583387) (lf 123709890961617) (lf 3408241)) (node (lf 85835946946058649289785356) (lf 99135754527527676485877768) (lf 139104396091597) (lf 95667980976156)) (node (lf 56628003266567) (lf 62127843434569) (lf 3293443) (lf 12483084346))) (node (node (lf 4765048839) (lf 132503030849709) (lf 120410684874907) (lf 3293511)) (node (lf 5570224147) (lf 8389107765) (lf 1908965) (lf 3187075)) (node (lf 1288081172219478030) (lf 58829174300683) (lf 132507057856689) (lf 1335350)) (node (lf 1400875) (lf 132506252353743) (lf 3522841) (lf 13825261646))) (node (node (lf 5033385995) (lf 63225610002451) (lf 68725987057693) (lf 3359067)) (node (lf 1677910035) (lf 21475229728) (lf 108807456308923179341512744) (lf 9663963152)) (node (lf 2214797329) (lf 5436448843) (lf 8389566579) (lf 16912769148)) (node (lf 8633859947400709554314) (lf 63227623530515) (lf 3162407) (lf 128657893703776))) (node (node (lf 43433863553039) (lf 30239992635415) (lf 139103053717661) (lf 3457383)) (node (lf 3959644179) (lf 56630151012359) (lf 68727060930667) (lf 286744)) (node (lf 1384611) (lf 43435743043599) (lf 1711436585662906428) (lf 13825065014)) (node (lf 1433647) (lf 14564368595) (lf 3309875) (lf 933990)))) (node (node (node (lf 1204363) (lf 62125695688749) (lf 15101272277) (lf 3473729)) (node (lf 97317584773263) (lf 103366643826842) (lf 123709823844512) (lf 3539313)) (node (lf 121508719763613) (lf 14564335817) (lf 8855504637150434525356) (lf 119857237147676)) (node (lf 96218610196615) (lf 62128917192781) (lf 3449251) (lf 138550948364346))) (node (node (lf 11208351879) (lf 132503030833297) (lf 120410617757850) (lf 3195211)) (node (lf 12013707411) (lf 95509714816837451367415836) (lf 57731273482279) (lf 3416479)) (node (lf 270365) (lf 120410416455883) (lf 132506990543024) (lf 14630469667)) (node (lf 58827026554891) (lf 123709085556881) (lf 3359007) (lf 138552290541646))) (node (node (lf 13624270987) (lf 102816485367955) (lf 139103322218715) (lf 3318163)) (node (lf 3691175955) (lf 680003) (lf 1925227) (lf 9664225296)) (node (lf 123705863938193) (lf 7315529805) (lf 139104664330421) (lf 113261375242286)) (node (lf 3020251149) (lf 14698586323) (lf 3162411) (lf 835685))) (node (node (lf 3154239495) (lf 1396146124410372118) (lf 6510338139) (lf 3359083)) (node (lf 6107389979) (lf 113812943986823) (lf 68726792478765) (lf 548888)) (node (lf 1482921) (lf 114912858300615) (lf 139104597409980) (lf 1876022)) (node (lf 25841409253391) (lf 16443449557) (lf 3408183) (lf 138554169589866)))) (node (node (node (lf 1105927) (lf 7583703087) (lf 51133398212635) (lf 3178821)) (node (lf 7674638256168252850316) (lf 1548349) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 2214813719) (lf 14564270217) (lf 62129722695761) (lf 10469818396)) (node (lf 3288670247) (lf 62128917192721) (lf 3383707) (lf 835651))) (node (node (lf 13356032135) (lf 1466419) (lf 68725987057755) (lf 3539279)) (node (lf 12013756563) (lf 139100906021021) (lf 1612345298024710182) (lf 3383707)) (node (lf 6509830169) (lf 120410416439435) (lf 64329148555315) (lf 835619)) (node (lf 90068884532266470469812234) (lf 132505178546321) (lf 3490079) (lf 14630568026))) (node (node (lf 95118293082253) (lf 7852171315) (lf 139103053766861) (lf 3490145)) (node (lf 10330573015638421454868) (lf 1745097) (lf 1630362445917274154) (lf 9664503824)) (node (lf 352291) (lf 15906480331) (lf 206715971502168) (lf 15369355310)) (node (lf 7315365933) (lf 5973385299) (lf 3408175) (lf 16107044965))) (node (node (lf 81605370723237347941498886) (lf 33539064487979) (lf 778331) (lf 3506539)) (node (lf 102814874558603) (lf 1646665) (lf 110016824868412175078228012) (lf 827416)) (node (lf 1876149) (lf 936862535504150670) (lf 1139544861982818492) (lf 933942)) (node (lf 1360112928808026126) (lf 1777875) (lf 3522871) (lf 1360112928808026126)))) (node (node (node (lf 2617368583) (lf 3288670225) (lf 12765570287405265141786) (lf 3293509)) (node (lf 1812111379) (lf 8389107771) (lf 860261) (lf 3449251)) (node (lf 1288047087359016974) (lf 50033081294923) (lf 1657386792527921232) (lf 138548935098396)) (node (lf 11342766217) (lf 114912858316945) (lf 3277077) (lf 119860592590926))) (node (node (lf 1812062219) (lf 63225878454323) (lf 68725987057749) (lf 3277139)) (node (lf 46732801122323) (lf 4094042145) (lf 7047274569) (lf 3506559)) (node (lf 18143888220177) (lf 981897982156300426) (lf 1666395641519816754) (lf 16107462768)) (node (lf 102816082649227) (lf 8855378520966094717072) (lf 3227941) (lf 138553095848026))) (node (node (lf 1140973575) (lf 12685058227) (lf 123709890928797) (lf 3309923)) (node (lf 1946378251) (lf 1876181) (lf 129758144512170) (lf 131951059927056)) (node (lf 1400995) (lf 15906611405) (lf 2072701) (lf 11677876270)) (node (lf 15906218155) (lf 7852466261) (lf 3211569) (lf 16912449637))) (node (node (lf 113809185431687) (lf 1414163272303001626) (lf 12986944728738600517712) (lf 3309933)) (node (lf 120409073868939) (lf 7047094345) (lf 132507057873069) (lf 16107044888)) (node (lf 56628003282983) (lf 1712209) (lf 3195139) (lf 119859250413626)) (node (lf 792729753094504590) (lf 118761350283414) (lf 3473723) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 96218677297294) (lf 6510288921) (lf 3375425)) (node (lf 927820697673220230) (lf 102816351084699) (lf 123709890961569) (lf 3441009)) (node (lf 85837127663781805736280076) (lf 14027399367) (lf 139104396091565) (lf 10469425180)) (node (lf 56628540137479) (lf 62128917192783) (lf 3326211) (lf 128655343566906))) (node (node (lf 10134560903) (lf 97318524493969) (lf 120960977617098) (lf 3342663)) (node (lf 3422773267) (lf 4094009373) (lf 1941733) (lf 3219847)) (node (lf 1318945) (lf 58829979607051) (lf 132507057660081) (lf 12482723875)) (node (lf 58827026571307) (lf 123709085573265) (lf 3244315) (lf 128656685744206))) (node (node (lf 5033517067) (lf 63225878437907) (lf 105181121517887267174711324) (lf 3391835)) (node (lf 30238247673875) (lf 175925887369248) (lf 132506789159081) (lf 95667175669776)) (node (lf 53328528744465) (lf 6241755211) (lf 7852679253) (lf 11677384750)) (node (lf 8633913990596238000266) (lf 63228026183699) (lf 3211559) (lf 131956428636256))) (node (node (lf 3154239499) (lf 170427993702438) (lf 139103053652125) (lf 3539303)) (node (lf 6107127827) (lf 12027628456416746422278) (lf 62129722712141) (lf 11677319192)) (node (lf 1417379) (lf 12322848423588720623686) (lf 1711436585126035516) (lf 14630469686)) (node (lf 26941189349415) (lf 14832804051) (lf 3326259) (lf 16912449638)))) (node (node (node (lf 1335435) (lf 3288719401) (lf 15101272265) (lf 3506497)) (node (lf 114910844559501) (lf 103366643761306) (lf 123709823778976) (lf 3359091)) (node (lf 121508719730829) (lf 15638077641) (lf 9298226494919463764140) (lf 123155772080156)) (node (lf 95668787273890) (lf 53331750395921) (lf 3482023) (lf 13825065027))) (node (node (lf 13355835527) (lf 132503030800529) (lf 1810525) (lf 3244363)) (node (lf 10403111059) (lf 103916399665309) (lf 1612345848116297798) (lf 3441021)) (node (lf 6509830173) (lf 129206509478091) (lf 132506722107568) (lf 15033172003)) (node (lf 58827831861259) (lf 132505178579089) (lf 3408159) (lf 123159932829786))) (node (node (lf 11476885643) (lf 98968060313746) (lf 123709890977949) (lf 3375457)) (node (lf 3691175943) (lf 811075) (lf 59930565173291) (lf 113259361976336)) (node (lf 10805805200) (lf 7315628109) (lf 138554908639412) (lf 119858445107246)) (node (lf 7315234859) (lf 14698569875) (lf 3244331) (lf 1876070))) (node (node (lf 5301723143) (lf 1515700) (lf 6510338127) (lf 3391851)) (node (lf 85232590957988797898440714) (lf 13490512007) (lf 68727060930637) (lf 13825064984)) (node (lf 1876137) (lf 114912858300559) (lf 139104597278908) (lf 835638)) (node (lf 1360113478899417126) (lf 14564368533) (lf 3424567) (lf 16107061360)))) (node (node (node (lf 1006706695) (lf 62125695688721) (lf 12765570287955625001034) (lf 3195205)) (node (lf 7674638256168252850312) (lf 4094124085) (lf 106994141352965631956762658) (lf 3375481)) (node (lf 2214780943) (lf 15638012041) (lf 62129722695729) (lf 128653330300956)) (node (lf 3288670217) (lf 101553901283135817486237712) (lf 3211535) (lf 15704342595))) (node (node (lf 7305658333200028598407) (lf 32439284441139) (lf 53332555816989) (lf 3211601)) (node (lf 14161240211) (lf 139100905906333) (lf 1908841) (lf 3408255)) (node (lf 270353) (lf 129206509461643) (lf 64329148424243) (lf 1335398)) (node (lf 102816082665643) (lf 132506252353681) (lf 3522847) (lf 128657491050586))) (node (node (lf 918828892453707914) (lf 4094074901) (lf 121510733389981) (lf 3514795)) (node (lf 10330573015638421454856) (lf 1876169) (lf 1630361895557480490) (lf 15369109520)) (node (lf 417827) (lf 14832771277) (lf 25233883240) (lf 11677777966)) (node (lf 7315234829) (lf 6241820755) (lf 3440943) (lf 16108003440))) (node (node (lf 96216999387275) (lf 33539064487963) (lf 778319) (lf 3539307)) (node (lf 120407060603019) (lf 5973286983) (lf 110016824881924623227781164) (lf 1875992)) (node (lf 1026919682631073954) (lf 114363102478478) (lf 3129438) (lf 16912449590)) (node (lf 97318524510375) (lf 1777863) (lf 3359035) (lf 97318524510375)))) (node (node (node (lf 4764852231) (lf 7583703081) (lf 121510733439179) (lf 3342661)) (node (lf 3422724115) (lf 33539064504349) (lf 893029) (lf 3473785)) (node (lf 1288081172622163990) (lf 58829979623499) (lf 1657386792527921200) (lf 11677319203)) (node (lf 15637749927) (lf 123709085573321) (lf 3211543) (lf 123159127523406))) (node (node (lf 2885804043) (lf 63225475784723) (lf 53332555767837) (lf 3293523)) (node (lf 10182981059645284720658) (lf 21475328048) (lf 7047274537) (lf 3539327)) (node (lf 2214830105) (lf 1053955576194228362) (lf 1666395641519685682) (lf 933923)) (node (lf 129205167055019) (lf 8855446076609772716176) (lf 3260709) (lf 15033213024))) (node (node (lf 43431850270727) (lf 12148170901) (lf 139103322218701) (lf 3342691)) (node (lf 3959660571) (lf 125358554317000) (lf 129758144315562) (lf 9664610320)) (node (lf 1466531) (lf 1695823) (lf 68726792364093) (lf 138550143057966)) (node (lf 12685025453) (lf 7852499029) (lf 3309873) (lf 16913309820))) (node (node (lf 113811198713999) (lf 1414163272302936090) (lf 12986944728738600517664) (lf 3342701)) (node (lf 837755303000948874) (lf 5436416009) (lf 139104127639757) (lf 933912)) (node (lf 56628540153895) (lf 53331750412365) (lf 3227907) (lf 123157785346106)) (node (lf 96768768688294) (lf 1777753) (lf 3506491) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 5973286937) (lf 3408193)) (node (lf 44533509398543) (lf 846779546229620890) (lf 123709890896033) (lf 3457393)) (node (lf 103914654638235) (lf 14564270279) (lf 139104127393965) (lf 102265050841116)) (node (lf 88858040197222780681601030) (lf 53331750412305) (lf 3350935) (lf 131953878499386))) (node (node (lf 11208302727) (lf 132503030849705) (lf 120960977617050) (lf 3424585)) (node (lf 5570256915) (lf 8389107757) (lf 2007269) (lf 3375485)) (node (lf 2214830105) (lf 99739700883462732043010058) (lf 132506990739664) (lf 13825064995)) (node (lf 58827831877675) (lf 132505178595473) (lf 3375389) (lf 131955220676686))) (node (node (lf 10403045515) (lf 92484965266054652776169490) (lf 123709890978005) (lf 3490139)) (node (lf 1677910023) (lf 581699) (lf 131957033566376) (lf 9664118800)) (node (lf 6509830169) (lf 7315497035) (lf 7852679221) (lf 102266258800686)) (node (lf 3288703019) (lf 12470404363979179180050) (lf 3309863) (lf 15033319520))) (node (node (lf 5301723147) (lf 170427993702422) (lf 8265136760400524181660) (lf 3211625)) (node (lf 3959644171) (lf 12027736542807803314182) (lf 62129722712109) (lf 442392)) (node (lf 1482915) (lf 12322848423588720623630) (lf 139104127525053) (lf 15033172022)) (node (lf 26941189349391) (lf 16443416787) (lf 3391797) (lf 131957099724906)))) (node (node (node (lf 1335443) (lf 62125695688745) (lf 1794139) (lf 3522881)) (node (lf 114910844690577) (lf 846779546229620890) (lf 123709555343520) (lf 3391859)) (node (lf 8117414157133615939732) (lf 14027399305) (lf 9298240007367613317292) (lf 10469810204)) (node (lf 92370185240710) (lf 62128917192777) (lf 3514795) (lf 15033172035))) (node (node (lf 11208417415) (lf 797232803100295312) (lf 53332555817045) (lf 3457359)) (node (lf 12013723795) (lf 139100906021045) (lf 1612345848116297766) (lf 3539325)) (node (lf 2214797329) (lf 129207314784459) (lf 1085497268139327664) (lf 15033720928)) (node (lf 90067113590792198824411146) (lf 132506252353737) (lf 3440927) (lf 14630559834))) (node (node (lf 13624369291) (lf 1482805) (lf 139103053766869) (lf 3408225)) (node (lf 10256632912558071889926) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 15033704604) (lf 14027432139) (lf 134705476960436) (lf 123156980039726)) (node (lf 4094042157) (lf 119860996235410) (lf 3309867) (lf 15704342629))) (node (node (lf 43433863536647) (lf 1515688) (lf 794719) (lf 3441003)) (node (lf 102814874558611) (lf 13893165191) (lf 68727060930605) (lf 14630469656)) (node (lf 1482925) (lf 113813078204559) (lf 139104060407996) (lf 15704342582)) (node (lf 1360113478899417102) (lf 16443482325) (lf 3473719) (lf 138554572243056)))) (node (node (node (lf 2617319431) (lf 3288702993) (lf 12765570287955625000986) (lf 3227973)) (node (lf 7674638256168252833928) (lf 4094124077) (lf 15302680738) (lf 3408249)) (node (lf 1812127759) (lf 8560262142083443769480) (lf 62129722499121) (lf 131951865233436)) (node (lf 7046832169) (lf 123709085573325) (lf 3244303) (lf 16107044931))) (node (node (lf 40133852274697) (lf 63225610018867) (lf 68725718605909) (lf 3260753)) (node (lf 14161436819) (lf 851282596235411612) (lf 7584161895) (lf 3441023)) (node (lf 6509830161) (lf 129207314768011) (lf 63228563054643) (lf 15704342563)) (node (lf 129204361732267) (lf 8855446076609906966728) (lf 3178789) (lf 131956025983066))) (node (node (lf 1171471) (lf 7852236853) (lf 139103053766813) (lf 3539297)) (node (lf 1269787) (lf 1745101) (lf 130307900137643) (lf 9664512016)) (node (lf 811043) (lf 15906513101) (lf 25233883224) (lf 128654538260526)) (node (lf 11879686315) (lf 7852433491) (lf 3457327) (lf 933989))) (node (node (lf 113809185431691) (lf 32439015923739) (lf 1843297) (lf 3178861)) (node (lf 120409073885339) (lf 7047028807) (lf 139104396091627) (lf 835608)) (node (lf 1368103) (lf 114363102445710) (lf 3162371) (lf 12482797626)) (node (lf 97318524510351) (lf 1728711) (lf 3391803) (lf 97318524510351)))) (node (node (node (lf 2617434119) (lf 7583703057) (lf 121510733439131) (lf 3162439)) (node (lf 1812127763) (lf 68723570860061) (lf 958565) (lf 3506553)) (node (lf 1288081172622163982) (lf 58829979639883) (lf 1657386792527724592) (lf 11678277678)) (node (lf 15637815465) (lf 132505178595529) (lf 3375385) (lf 13825253454))) (node (node (lf 5033287691) (lf 32439284424723) (lf 68725987057741) (lf 3342675)) (node (lf 10182981059645553156114) (lf 21475328032) (lf 7584161865) (lf 9663873040)) (node (lf 53328528777241) (lf 1053962173263995018) (lf 1666395090623021106) (lf 1335410)) (node (lf 129205167022219) (lf 1728595) (lf 3309861) (lf 15369764960))) (node (node (lf 3154255887) (lf 16443154611) (lf 123709890863261) (lf 3359079)) (node (lf 6107144219) (lf 1630279) (lf 129207784521898) (lf 138548129792016)) (node (lf 1859747) (lf 44535523139599) (lf 1711436585663037532) (lf 12482723894)) (node (lf 15906250925) (lf 6241820693) (lf 3162419) (lf 15704342630))) (node (node (lf 113811198697611) (lf 1414162721943142426) (lf 12986944728738600452128) (lf 3285391)) (node (lf 981870491076804746) (lf 7047159881) (lf 139104127639725) (lf 16912449560)) (node (lf 30239724199943) (lf 62127843434573) (lf 3260675) (lf 12483076154)) (node (lf 792729753094504590) (lf 6510288981) (lf 3522875) (lf 792729753094504590))))) (node (node (node (node (lf 1335431) (lf 3288719405) (lf 12691792317210304249880) (lf 3440961)) (node (lf 88520417992841) (lf 103366643826858) (lf 123709823844560) (lf 3482023)) (node (lf 121506840682651) (lf 15638012103) (lf 9298240007368016167116) (lf 113260167282716)) (node (lf 88859811084653856798556166) (lf 62127843434513) (lf 3416479) (lf 12483182650))) (node (node (lf 10134610055) (lf 132503030849681) (lf 120960977551514) (lf 3162443)) (node (lf 5570453523) (lf 8389107741) (lf 57731273482311) (lf 3391869)) (node (lf 2214830097) (lf 99740291179273090748661770) (lf 132506990739632) (lf 13825761358)) (node (lf 58827831894059) (lf 132506252353741) (lf 3391773) (lf 13825359950))) (node (node (lf 11476787339) (lf 92487031319405306755432466) (lf 123709890977997) (lf 3244381)) (node (lf 3691192343) (lf 614467) (lf 128108407095464) (lf 102264245534736)) (node (lf 6509830161) (lf 6241787981) (lf 7852433461) (lf 11677491246)) (node (lf 4094009387) (lf 12470512450370236071954) (lf 3326247) (lf 138553498501216))) (node (node (lf 43433863536651) (lf 170427993604118) (lf 9298154428528259072156) (lf 3342697)) (node (lf 6107127819) (lf 13893181639) (lf 68726792478797) (lf 12482723864)) (node (lf 1417385) (lf 12322848423588720590862) (lf 139104597410012) (lf 827446)) (node (lf 26941189316623) (lf 14832836821) (lf 3359031) (lf 15704408170)))) (node (node (node (lf 89070240874630) (lf 3288719377) (lf 51133398278219) (lf 3547567)) (node (lf 6493974569610265067656) (lf 102816283967642) (lf 63229100089443) (lf 3424627)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 1974385) (lf 15369207836)) (node (lf 1384489) (lf 53331750363153) (lf 3547567) (lf 1876035))) (node (node (lf 13355901063) (lf 1080961228892078224) (lf 53332555817037) (lf 3490127)) (node (lf 14161207443) (lf 139100906021037) (lf 1612345848116068390) (lf 3359103)) (node (lf 270361) (lf 129207314800843) (lf 64329148555347) (lf 1876003)) (node (lf 90068884478223274941366282) (lf 123709085524113) (lf 3473695) (lf 15369715802))) (node (node (lf 13624500363) (lf 4094074931) (lf 121510733455517) (lf 3440993)) (node (lf 10134634630) (lf 1679561) (lf 1630362445917470762) (lf 123154966773776)) (node (lf 319523) (lf 14832738507) (lf 7852597337) (lf 11677769774)) (node (lf 7315267629) (lf 1744981) (lf 3359023) (lf 15705350250))) (node (node (lf 5301985295) (lf 1531963) (lf 6376087631) (lf 3457387)) (node (lf 120407060603027) (lf 113263121064070) (lf 110016382146554406048989228) (lf 15033171992)) (node (lf 1876141) (lf 114363102478534) (lf 1139544861982818492) (lf 16107044918)) (node (lf 1360113478899384334) (lf 14564352199) (lf 3506487) (lf 16912449650)))) (node (node (node (lf 1543626759) (lf 7583703085) (lf 12765570287955624935450) (lf 3260741)) (node (lf 1204243) (lf 4094124061) (lf 827491) (lf 3424633)) (node (lf 6375563287) (lf 1663051) (lf 62129454063665) (lf 10469916700)) (node (lf 11879653543) (lf 132505178595533) (lf 3178773) (lf 933955))) (node (node (lf 1138699) (lf 32439150206995) (lf 68725718605853) (lf 3162451)) (node (lf 7748434236364146507923) (lf 1135011022027194524) (lf 62129454243913) (lf 3473791)) (node (lf 794657) (lf 1053962173398221003) (lf 1666395641519816786) (lf 16107044899)) (node (lf 129205167038635) (lf 8265082710607389065360) (lf 3195173) (lf 14630666330))) (node (node (lf 1140973579) (lf 11363716799950764785684) (lf 139103322218709) (lf 3162467)) (node (lf 1946378259) (lf 1876173) (lf 129758144512202) (lf 128652524994576)) (node (lf 1368227) (lf 14027432077) (lf 25233784920) (lf 131953073193006)) (node (lf 12684992683) (lf 6241853525) (lf 3522863) (lf 1876082))) (node (node (lf 96216999387271) (lf 1414163272303001642) (lf 53332555800657) (lf 3244397)) (node (lf 120409073868947) (lf 5973352521) (lf 132507057873101) (lf 15704342552)) (node (lf 30239724216359) (lf 113813011087502) (lf 3187075) (lf 113262180548666)) (node (lf 97318524477583) (lf 1728663) (lf 3440955) (lf 97318524477583)))) (node (node (node (lf 4764917767) (lf 91882494582086001678942224) (lf 121510733373595) (lf 3211591)) (node (lf 3422740499) (lf 4094074909) (lf 1876195) (lf 3539321)) (node (lf 1288081172622131214) (lf 50033081278475) (lf 1657386792259289136) (lf 442403)) (node (lf 8560118009301034123400) (lf 114912858284177) (lf 3490073) (lf 15369617486))) (node (node (lf 2885902347) (lf 63225878470707) (lf 53332555702301) (lf 3342681)) (node (lf 1237015) (lf 175925887369248) (lf 7584161833) (lf 85771570872336)) (node (lf 6509830173) (lf 1679437) (lf 2007157) (lf 16912449571)) (node (lf 6862972516324592599178) (lf 63228026200147) (lf 3326245) (lf 15033221216))) (node (node (lf 5301739535) (lf 16443220149) (lf 139103322218653) (lf 3424615)) (node (lf 50031738724379) (lf 56630151028807) (lf 1941613) (lf 10469212184)) (node (lf 10773348927599370633250) (lf 44535523106831) (lf 1711436585663037500) (lf 548918)) (node (lf 15906349229) (lf 7852433429) (lf 3277107) (lf 16107044966))) (node (node (lf 113811198697607) (lf 103916399648939) (lf 12986944728738332016672) (lf 3375473)) (node (lf 1286173) (lf 7047028745) (lf 130307900154029) (lf 10469269532)) (node (lf 56628540203047) (lf 53331750412361) (lf 3285391) (lf 15369453626)) (node (lf 96768768688270) (lf 5973385241) (lf 3277117) (lf 96768768688270))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc636782130e99 0x1fce10e82110d85 0x1fd61c1846b06c5 0x1fde0a781550959) (w 0xdca3fcc30905b5 0x12aa3fdc3770606 0x1fcc28f47fd85ba 0x1976358865c8fff)) (q (w 0x180c400c6b10b51 0x1a642e948038236 0x201e25a87be900b 0x1be2404c6b10c05) (w 0x46a405c7c30806 0xe641b9480d81d2 0x18362c7860c901f 0x163430548118582))) (q (q (w 0x1a5a305c5b10582 0x205630388138d32 0x205e34b86990d05 0x1dea40cc21d0581) (w 0x1ac42e7481b81d2 0x1a5c34c864e8b9f 0x11b423f464f88fe 0x207625a85508d2f)) (q (w 0x207e2c886af0ae5 0x1aba410c6b10d25 0x209632588238d62 0x20a623f88278ae6) (w 0x2074255865d0d25 0x1ac42f9482b896a 0x1f7c1c886d48be7 0x20be2c58660905b)))) (q (q (q (w 0x208c34948318962 0x154a419c5731047 0x20842f348358d26 0x20de19784229043) (w 0x1fe241cc1bb050d 0x1ac433f483b869a 0x15cc28f86af107b 0xe641cf82da907f)) (q (w 0xdac18680328733 0x16ce2c785b2861b 0x13c430a86910ced 0x6ec10144f1859a) (w 0x210e0bf81ea9083 0x19fa422c1a10515 0x84416045cf8b9e 0x1ae635c8572908f))) (q (q (w 0x16ba424c5b10b1a 0xdd2425c5d50d0e 0xa5c384484d85ba 0x3a408e484f857a) (w 0x1ffa429c13710a3 0x11c43d547ff896a 0x69c0f6485588da 0x4dc09986ce90af)) (q (w 0x216e30182c090b3 0x4722eec6a10bb9 0x31c08f485d9096 0x7642b4485f8262) (w 0x17cc301486183ae 0x219627a852490c7 0x1932433c4f509ad 0x1232326c6a70d52))))) (q (q (q (q (w 0x164435248698742 0x1946329865090d7 0x1232316c6870c59 0x194c317486d875a) (w 0x21be2c485ea8c5f 0x21c635386a90c09 0x3cc0074873857e 0x1ac4320487581de)) (q (w 0x17ea43bc64b0c83 0x3a43cc6450b1a 0x1cb400747418e82 0xb342c2861a90f7) (w 0xe6c16d487d8b7e 0x123422d845710ff 0x111c43f48818912 0x1ad635a857290ff))) (q (q (w 0x220e22d845705b5 0x22162288329084d 0x7bc443c58b0ba9 0xe5416d48898c12) (w 0x223635885e69117 0x1d942aa882104cd 0x223e44686029043 0x16342f7489184ce)) (q (w 0x159a449c5b104ce 0x16a244ac4a3094a 0x21bc2d64897907a 0x224e44981189133) (w 0x1ada390c721001d 0x17562b985d50d0e 0x163c2eb489b83de 0x227622882da8baf)))) (q (q (q (w 0x16c244fc6a90d4d 0x15fc2ef458d8b1a 0xb322bfc5bb048e 0x12942b445b18c22) (w 0x16142df48a18946 0xcc4213458582be 0x228e0dd81fa8b7f 0xb0a452c1bb09b5)) (q (w 0x190a161c7651122 0x226408c48a78d52 0x201640285ea9153 0xdd41b780490101) (w 0x22b623987489157 0x1c62457c3310845 0x1aba458c299052e 0x1abe2b982bf1012))) (q (q (w 0x22ce38b82970f0d 0x22d638082a70eb5 0x47a257c4b5095d 0x1c74007460b8c16) (w 0x1c9e393800e8e3b 0x1f0245bc46d0f7d 0x11b43e288b9891e 0x22f623687bc9177)) (q (w 0x1eaa45fc46d0e59 0x7fa460c70b01ba 0xc2c26348c38372 0x47a462c5290a4e) (w 0xc3c29548c79092 0x162c34248c98612 0x75c0ef84da9197 0x128c1aa850c89b7)))))) (q (q (q (q (q (w 0x233e3588668919b 0x69c13d48d18d26 0x5a413548d3853a 0x83c160426b84da) (w 0x83c44482c084db 0xc5c1de84289113 0x235e1de83f891ab 0xa1c14580b10495)) (q (w 0x173e2e7851a91b3 0x17dc46dc6990d1d 0xa7411f82790a72 0xd540ec850a91bb) (w 0x1d34295852703f6 0x201c0ba817f0f86 0x17a42a982630966 0x1a342c885870d26))) (q (q (w 0x123c3de85390d16 0x1f1c2a087c10f7e 0xddc1a6833c91bf 0x20f433448e186ea) (w 0x238e4688552907b 0x23962708807099e 0xdd2358c6b10d15 0x202433448e785da)) (q (w 0xd3c19d4809857a 0xaf2474c4250852 0x2222438c56110e2 0x233c352488982fe) (w 0x23b6358867e91d7 0x23be34686a90bd1 0x8fc29c88f184c6 0x1584435868a91e7)))) (q (q (q (w 0x21ae11f829d0a72 0xfe247ac2ed06ed 0x1a4c2ab48f787ce 0x23ee41e84d091f3) (w 0x1a5247ec4a30a15 0x8043a648ff913e 0x9e2480c17502fe 0x218e11f82bd10c6)) (q (w 0x201413149038532 0x201611f81a703e2 0xa3c482c1d70381 0x11c48249078512) (w 0x15d2482c289051e 0x42da89098d42 0x68c0d4890b82be 0x1b3c0938888921b))) (q (q (w 0x1e6c385887b00f2 0x215423980f501ee 0x20143bd8905008a 0x78402a872d0f8a) (w 0x150c2aa490f8462 0x243e236890e9223 0x243c489c46d0f81 0x24562018554921f)) (q (w 0x7bc10288df0f89 0x98c2f585890ba6 0x14aa46fc055121e 0x11b446f490f86d6) (w 0x1584148828891bf 0x16441fc86a5015a 0x99c41085e707f6 0x1bbc215836d018e))))) (q (q (q (q (w 0x150407b84250852 0xf2c239879b0f8a 0x2466354868c922f 0x21ec48b88f30ef5) (w 0x15043cd807f00fa 0x1f1c3a687c508e6 0x237c42a88bb08da 0x14e4477826491bf)) (q (w 0x142c29487c291df 0x6840fa81d711ca 0x8fc3bd8289051e 0xdac06388ef0462) (w 0x22f421486ef0652 0x1f143e385410f82 0x1f403f887b0796 0x11b43a684730f36))) (q (q (w 0x237c0bf88551176 0x1c2c46e877a91cb 0x239406a887501ee 0x1e6c03f807d10f6) (w 0x1d343e284730a82 0x22fc45d846d0f8e 0x22dc46f817f10aa 0x237e236876491bb)) (q (w 0x15d400048dd91ba 0x19a426845758aee 0x239644f86808aef 0xdd22bbc5910aed) (w 0x150429d48f3805e 0x246e0ea81c2922f 0x1d3248ec6a90ba1 0x246c100491f8406)))) (q (q (q (w 0x564101491b8406 0x62a48dc91b02ae 0x23ac269418b82ae 0xa440d0856111d7) (w 0x2112490c289051e 0x19b42b084d30522 0x1a3c2c885890d4a 0x248411885390d16)) (q (w 0x1094214842b062e 0x133427087c2908b 0x162416d866d073a 0xdd434783170652) (w 0xfd41e4853706ee 0x24863e28541077a 0x1d32491c3fb0aa9 0xb408c820300ba))) (q (q (w 0x5d448f4925817e 0x31c08c882100ba 0x24941fc83fb0dde 0x11cc3cd82ed0eca) (w 0x1d340bf82669043 0xfe405f802d0406 0x162434985eb1246 0x20842d485ad0b22)) (q (w 0x1f0c1d286cf024e 0x134c26681a109c2 0xdd43e285410eca 0x1e6c1768377062e) (w 0x81416045a988e6 0x49413389010b5b 0x248c1fc80bf0dde 0x161c30186930bd2))))))) (q (q (q (q (q (q (w 0x16a4334866b0b22 0x3e4385887b05da 0x211406a80f701ea 0x24843e285410eca) (w 0xfe22d4c4730f36 0x3cc48d82ed005a 0x69c385874d10ea 0x35413c827d053a)) (q (w 0x1f143bd823f0f82 0xa642b045e98eca 0x17a2334c4250856 0x1a942fb86691246) (w 0x1a3c2c885890d26 0x1dec11f85390d16 0x11cc3cd89210b52 0x1f043b287c50a82))) (q (q (w 0x22f442a88dd0f8e 0x11b445b88bb117e 0x17a61ce82da8b53 0xf241ac836f0a1a) (w 0x17de214842707ea 0x19a601380ab001d 0x7c2345c23f04f9 0x163c2fe482182fe)) (q (w 0x17f6356868b0b1f 0x12c2422c5410ac1 0x127c24a48dd82fe 0x13426e490182ba) (w 0x15043e2491f8096 0x1dec2fe855c9243 0x21ec21180f70856 0x248406a82ed07ea)))) (q (q (q (w 0x247c3e287650f8e 0x135c26f84dd0342 0x2154239879b065e 0x17f62d4846d1202) (w 0xb6c1e488f70845 0x19a41aa88cd073a 0x7642fe837706de 0x247c19784dd09ae)) (q (w 0x16a423989010f36 0x215423687bd0e5a 0x135c0ec85f68bfb 0x17de480832f09ba) (w 0x17dc334c4730f35 0x16a43de88550bfa 0x12426e45a988da 0x12d447c45f7808e))) (q (q (w 0x1cb625a85568bfb 0x1f0c43dc4f509b1 0x7bc0f887f10342 0x98c2f585890ba6) (w 0x23362d4874d02fe 0x19a247bc58b0c11 0x2154197866988da 0x248e29f85669243)) (q (w 0x1a12492c1bb03fd 0xa442b5468591ee 0x13d42b348f78a7e 0x24a623686ee924f) (w 0x1252495c23f0a79 0xb9c1dd449582ba 0x14da1ddc37706e6 0x113444e492d8a9e))))) (q (q (q (q (w 0x7b2497c423113b 0x173e3a687f10b9e 0x1fc607b83cb0851 0x1ec03c81bf001e) (w 0x113416d4931808e 0xfd417384fb0846 0x19a424a837709ae 0x215449085a9117a)) (q (w 0x11b446687649267 0x1fc0df82890462 0xf2c2b28931001e 0x15442a8429084e) (w 0x11c45b8669117e 0x135c27e893309ba 0x16a449088bd092a 0x1f0c40385ce919b))) (q (q (w 0x15403c807f08da 0x24cc26e81a10cd2 0x125426b84f509be 0x173e2d48921117a) (w 0xfe2498c8bf001d 0xb9c1b789358612 0x108c226893785b6 0x173c49883cb0156)) (q (w 0x135c02384fb119a 0x22f4334849509ba 0x16a449088551266 0x5b42a68860892b) (w 0x3dc22681c30b9f 0x1532466c4290846 0x5b4430892187d2 0x3dc05581c307f2)))) (q (q (q (w 0x14242b448618796 0xfe405b88c904fe 0x134c42c8808816f 0x22ec148846d0f82) (w 0x2da404c495116e 0x2b405482490a9a 0x1ec0fa88090512 0xb6c2e781c30382)) (q (w 0xdb44308425089a 0x68446683170652 0x22fc45e84950b52 0x2de42a83cb0cd2) (w 0x31c092817f0585 0xb0e3b2870b0e9a 0x20404a820508da 0xc44148836b116e))) (q (q (w 0xdb414780ad07f2 0xabc029844d05b6 0x16a422a814d0652 0xa2c33488bd1252) (w 0xf2c07b8425016e 0x992040c8551262 0x31c188c2bd111e 0x1ec236876510b2)) (q (w 0x24a411882910102 0x2dc07b828f0516 0x20633488551262 0x2de22a88750849) (w 0x21d606388a904c9 0x1c2c092823f01b6 0x22a63b287c50ef6 0x22a2402c17f1009)))))) (q (q (q (q (q (w 0x20449488a988da 0x24c41e580b700aa 0x2062d48855117e 0x2ac2268451126d) (w 0xf2c04084290846 0x22f442a85a91262 0x11443fc40818cd2 0x2de211836f089a)) (q (w 0x5b412c81c10515 0x115445489070496 0x215424a85a9083e 0x9742b548a9917e) (w 0xb0a466c28711b2 0x11b43a686cf041e 0x19a403f80790522 0x23340ec81c08587))) (q (q (w 0x3d416188d98ada 0x109445b88bf092a 0xbb405b89291152 0x19a403f85a9117a) (w 0xfc402a8081000a 0x8fc43a42c390aa 0x11b43b287c50ef6 0x21d409686ce90eb)) (q (w 0x109406a82c308da 0xfc405b89291152 0x15445e88550b52 0x1fc03c82ed000a) (w 0x1d3205bc6690102 0x1d943e2877b100a 0x1a32161c46d0f82 0x69c29e8821123a)))) (q (q (q (w 0x1f143bd874d047e 0x22ec23687c10eca 0x5fc478853c900b 0xab4157817290eb) (w 0x6844868287031e 0x14dc26f89229153 0x19ac34684cf11e3 0x22a441085d10b0e)) (q (w 0x8d41208905083a 0x1f143a688750462 0x1e343dd87c10eca 0x21542d4846d0e56) (w 0x4445d88bf117a 0x2dc1fc83bd100a 0x20403f802705da 0x125445b80550cd2))) (q (q (w 0x2de2e781c08103 0xa2c2c3c2ad0495 0x10a41de8805120a 0x114023807d0092) (w 0x16a402a80810012 0x19a445f8855092a 0x161c4664081916e 0x108420d8907016e)) (q (w 0xf2c1e483770662 0x24d41ba458787ea 0x113405682db05ce 0x221414784250496) (w 0x159c1ce85088d1b 0x2222402c54d05b6 0x21d623686cf025a 0x22da454c46d0e99))))) (q (q (q (q (w 0x174367487590ea 0x24a443a88cd88da 0xca42b38509074a 0xbb41ba885506ee) (w 0x125445e86690102 0xaea43ac8df0b52 0x12b4259819f040a 0x16442c586030cc2)) (q (w 0x99c13585e70bda 0xfe405f802d0046 0x107c402887507d2 0xbb41bb83750652) (w 0x70434680f71262 0xa4415682af02e6 0x22a446f817f1176 0x19a40408587116e))) (q (q (w 0x125442a88bd117e 0x14fc2b540238b52 0x9ae07b8424833f 0xbb416d8931089a) (w 0xdcc1ba832905ce 0x19a445e88550b52 0xbb449842bb8102 0x2154214837701ee)) (q (w 0x2da346c0810cd2 0x2de212828b089a 0x1a3405b841f11b1 0x19a404085870046) (w 0x125442a88bd117e 0xcc421440238b52 0x16a42c3802301f2 0x22fc45e8855092a)))) (q (q (q (w 0x22ba011c0810cd2 0xddc1fa82e7113a 0xb9c44e40b78662 0xb0a2c3c3770846) (w 0xb9c1ba839f119a 0x22a424a844d05b6 0x161c1948023116e 0x21542d488bd0102)) (q (w 0x1a1c33742c38cd2 0x1a2c26985f90cdf 0x11b43e2877b034e 0xc5c161842501aa) (w 0x22f442a85a90b0e 0x20445b88bb0cd2 0x22a424a891311be 0x5a440240238046))) (q (q (w 0xb6c186818b02ce 0xdd449883290836 0xfd41e583c906ee 0x2dc24a802307ee) (w 0x215445e86690102 0x97c2b340238b52 0x2014284818b8ada 0x159a161c2db073a)) (q (w 0x173c2a681ff03ba 0xb0e1ba82c302da 0xca41fa83c90836 0xb6c17382c2861b) (w 0x7640ee81fe8587 0x75c0ed81fe8bf3 0x17e62fc856d03b7 0xb448d82810405)))))))) (q (q (q (q (q (q (q (w 0xfa41fc80ab1262 0x2dc24a856d0ace 0x16a445e86690102 0x1a3642a84250046) (w 0xb42b583e907f1 0x21840e189310502 0x142429181ff0402 0x2dc45f83690d1a)) (q (w 0xca4161830d084a 0x125445e866910aa 0x16a404080230bf2 0x1a360cb81fe8587) (w 0xbb448d81c3031a 0x17e416183750576 0x8c18680b7117e 0x215445e86690102))) (q (q (w 0x63215dc5a9092a 0x7fc1018197005a 0xb0e12e854c832f 0x70c40482890ad2) (w 0x65c0d085cf0a12 0x20ec1ce839f07f2 0x107c16d82e706ea 0xca418682bb089a)) (q (w 0x2dc45f8495062e 0x215445e86690102 0x161a011c0230b52 0x204011837707ea) (w 0x16a442a88bd0cd2 0x20611f82788047 0xdd20cbc6a90cd5 0x1a6433642bb873a)))) (q (q (q (w 0xc3629b84d30d1e 0x15b2226c4df0a49 0x1a8431b449587da 0x189a2d4c6110b0f) (w 0xb3419286110d42 0x17e62a087a88b9f 0x121a313c44510fd 0x83c36c46378742)) (q (w 0x78410886698eae 0x19a63f986688cd7 0x1472336c4e10ac5 0x1a6432f468f89c2) (w 0x201622382da8cbf 0xb6a404c4470845 0xb9c1b7483b87ce 0x21861a7842490ab))) (q (q (w 0x146a43ac16d045d 0x132e0f584ad0996 0x1494294819d098d 0x22a61f482da90ff) (w 0x22de204840b05b5 0x22ee1a7841b07f2 0x133245ec4451009 0x198426548bf91e2)) (q (w 0x16242c5867f0ba6 0x179c2f585ed0b22 0x84c0bf84b504ce 0x162629f85528997) (w 0x222a2c5c66f09a1 0x221c0f645eb8736 0x222e1d0836e8bdb 0xb3400089090c21))))) (q (q (q (q (w 0x8cc11e890a8c23 0x5860b0800e8467 0x122211ec3ad05b5 0x57a466c48d06a6) (w 0xc24244487d90fa 0xa442b648d98916 0x23c61f4856691bf 0x8fc3f0817f0eb1)) (q (w 0x16442f3826504ce 0xdba2c8c2c10c06 0x11242b545e7865e 0x241e02e86c4920b) (w 0x57a484c56b0eb5 0x2184214457f8afe 0x16ae35485aa90c3 0x208e2b988230aa9))) (q (q (w 0x209c23d49138a82 0x248e45386b2923b 0x10c4494c5730826 0xc7c308493188d2) (w 0x13419d43198632 0x47a18fc4250846 0xaf2499c2651132 0x5241dc4935854e)) (q (w 0xb5416884870912 0x142e1ac850a926f 0x9d626982750a79 0x190a49cc4e10999) (w 0x1adc2b945ab8b56 0x198633086870c87 0x814343c4b30a55 0x8f235bc2c10aae)))) (q (q (q (w 0x37420b423d874e 0x142a49ec31d1277 0x24fe295852503ba 0x250612e825f050d) (w 0x155a4a1c0db0235 0x193e25a84030c9e 0x49e35e81270dbd 0x80a4a2c431082d)) (q (w 0x1141b9468d8d1a 0x21dc23d4947809a 0x13ec26b4877882a 0x12dc1c685189293) (w 0x253609886e29297 0x11fa4a7c3830a31 0x212408d495186fe 0x1ace359857292a7))) (q (q (w 0x1a9e35389558d52 0x1c02424c8491019 0x10c4219875b0562 0x2426218890912af) (w 0x24224acc4311239 0x253448e49098856 0x257620186e292b7 0xb324afc6a70ab9)) (q (w 0x1984255461b8c36 0x1572330c757096a 0x163c35d464d8c9a 0x14624b0c57304fa) (w 0x17c240bc81d102e 0x99435d85f18c1e 0xac1b749638ae6 0x209c23c402b86e6)))))) (q (q (q (q (q (w 0x259e2f8826892cb 0x121a4b4c3fb090d 0x155a4b5c35906aa 0x12d425548339066) (w 0x185630a82cc92db 0x15724b2c38312c9 0x17d2472c51911ca 0x255613d85f592aa)) (q (w 0x20224b7c0e904f9 0x3a420b4809865a 0x186630c82cc92e3 0xaf24b9c4710ae5) (w 0x73c27849758276 0x25de413847c89e3 0x19122d4c5a90599 0x19843a946458ca6))) (q (q (w 0x135c02783388cc3 0x17d413c497989b2 0x205640a82bc8beb 0x11f24bdc5670eb5) (w 0x20962188973104a 0x248e2b989230829 0x25ce24583e70919 0x231a4bec445106d)) (q (w 0x17c08e497f80be 0x260e02f86c29303 0x26161bc83b306ce 0x1ffe1bc83a30ffd) (w 0x92a2a6c4a50a99 0x5640df424b82b6 0x70e0ac81c2837f 0x6320e0c1590381)))) (q (q (q (w 0x12942a5418d82ae 0x142625185088a97 0x1432262c4a10989 0x128c283450d8946) (w 0x131e25084c68a0f 0xb0a490c4a51241 0x5440d742c3894a 0x130624c84c0835f)) (q (w 0xc9a172c2c505c9 0xb1c1924327858e 0x6c60a881b0864b 0x912123c153048d) (w 0x53c0c2424582a6 0x13ce24d84f2830b 0xf12277c49b09dd 0xb241e343c58592))) (q (q (w 0x6b60a881ac878f 0xb8a0c3c14f030d 0x55424942e3858a 0x12460aa84908927) (w 0x203242fc46d10bd 0x11a44a2480d88e2 0x214e2368852928b 0x243249bc459126d)) (q (w 0xb1c18c490d82a2 0x256623489588633 0x2092234c46910ed 0x1604000482588da) (w 0x160e2c180008b03 0x22bcc5790001 0x15f4000457b8af6 0x15f62da815e8003))))) (q (q (q (q (w 0x57a2dac5b702bd 0x16ec0af45b78b72 0x57e2de815e8b73 0xb3212bc5e504ad) (w 0x185c16645bb8c26 0xc063128300859b 0x169a2b9c6bb0ae5 0x1aa412b45a78d52)) (q (w 0xc0634c830084af 0x16822cfc6530b3d 0x1a8432b45a18c1e 0x1796350861c8b7b) (w 0x17222e0c6a10b81 0x1a8c31445c98d42 0x15e635185788c1f 0x16ea2dac6a30b69))) (q (q (w 0x1a442bd45bb8d46 0x16de34885b68af7 0x18d2309c6910c29 0x19f400046158cfa) (w 0x16e633e85b88003 0x1882166c67d0599 0x192431d46178c92 0x160632485808c3b)) (q (w 0x171a30cc6490c31 0x18042f145c78c02 0x160e30085828bc7 0x3a0abc157001d) (w 0x574007416582ca 0x5660ac800e82bb 0x3a0adc15b001d 0x1ccc007416382c6)))) (q (q (q (w 0x188639e800e8c03 0x5ca007c739001d 0x2c0b94007800e 0x3600681728017) (w 0x12420b9c2cb0925 0x125c0b944918596 0x124624b849082e7 0xdba161c3e50585)) (q (w 0x131c295449385ba 0x189647e81dd02ce 0x1c0ad462990fe 0x11c43a546358016) (w 0x192614b82bc8c77 0x24a2329c8a70d65 0xd642944657863a 0x12e425d887c8cfb))) (q (q (w 0x1a6640f86028d23 0x21fa350c5810bc1 0x191449e46a38a02 0x12419e46a98d72) (w 0x23f235dc37506de 0x1cce292852b03ba 0x1d5c49c866f0c85 0x77c28447398eaa)) (q (w 0xa942c2473d8ad6 0xecc4c1836490ef 0x10dc49e492986f2 0x261e34c82c09307) (w 0xea44c4c1490915 0x6542c2498b88ba 0x34003871c931b 0x15408e498f8016))))))) (q (q (q (q (q (q (w 0xa6407a87449323 0x4bc49a82bd0e02 0x26561a684229327 0x22d4340889f0ac1) (w 0x1d5426f89790ffe 0x1d5c25a88e509c2 0x150422284590856 0xb6c22b875b0eb2)) (q (w 0xde448087530ea2 0x16c17083668d03 0x25e426f895e80b7 0x11bc48087590a82) (w 0x265e3a583a10e92 0x10ac4cb86a90ea9 0x115c3ad84590e02 0x1a041d0874908de))) (q (q (w 0x1d4416d84450e96 0x1d0c06389528d03 0x48c37180dd132f 0x11644b984710e02) (w 0x1d4416d84450e96 0x1a6415e46818d02 0x266626f852892e7 0x10dc15388730ac1)) (q (w 0xac42b548738a82 0x26760ec850c9337 0x24d24cfc4d709ba 0xa9c2b086ad0c1a) (w 0x48c2a084371343 0x137c2b688b49347 0x1ffc28c8291126e 0x207c301867f057a)))) (q (q (q (w 0xde40918753096a 0x1d4416d84870912 0x14624d2c7570d02 0xa40ab49a789be) (w 0x1d4420482da9353 0xa444b949a5934a 0x1a0424449ab8ad6 0x26ae4d5875a935b)) (q (w 0x1d4416d84091359 0x26be27a8978935b 0x74427786190cf1 0x16c18c89289363) (w 0x1d3c3a986b90c5e 0xecc36183c30e36 0x1d241e7848706f2 0xb6c3ac86810c6e))) (q (q (w 0xc0435a49298ea2 0x10143a984b905be 0xde43718929006a 0x1d2424383b30d86) (w 0x130201ac6810c6e 0x2612180c5b50cca 0x15042a98537094e 0x14dc2478754880b)) (q (w 0x15ac2b6853f09ea 0xaf414884050eb6 0x180c34989190c5e 0x48c40f86b30d72) (w 0x1d2424380350ea6 0xd63ac86810c6e 0xfec1f489131355 0x26944d68123006a))))) (q (q (q (q (w 0x1d64340875105b6 0x20744688938806b 0x2132202c541091e 0x1a644c944a780aa) (w 0x48c4cb86e28ccb 0x109406a86810912 0x1a043a882db0792 0x251c015871c903b)) (q (w 0x20743a5484d8842 0x4bc4b9481d806a 0x19943ad89050522 0xf841f486e3084a) (w 0xb6c01a874b103a 0x98a01ac6810ea2 0x1ffc3a943e1846a 0x1b0c40c86091196))) (q (q (w 0x22b431b83a30eae 0x102424384890246 0x1a043a882db006a 0xfa614c82bc806b) (w 0x147a304c81f0c06 0x1cf42b34665840a 0x1cf618b84228d03 0x6fa3ffc32f133d)) (q (w 0x1a1428f481d8502 0x10dc20a46858582 0x15044bd48d181ba 0x1fcc16049298a7e) (w 0x97c2b6497b8246 0x15cc306897a930b 0xd41d483a70eae 0x265e12f854c9327)))) (q (q (q (w 0x18344bdc14912f5 0x267e4d185730e02 0x14a4380820510e5 0xe9c243835908ba) (w 0x2334091899f0eae 0x121a439c759006a 0x21cc3ad845b1326 0x21ce3a58035119a)) (q (w 0x354466c2310511 0x267e48987589327 0x268e2a083fb1045 0x265c2b649a58eb2) (w 0x122c1aa89978ace 0xb544d2875b08b6 0x135a439c873006a 0x72c27949ab869e))) (q (q (w 0x26ce26989ad899a 0xf1a4c7c751131d 0x255c2b649b58b52 0x24a441149578856) (w 0xb924dcc42b136f 0xd943fa82e58036 0x71413d47f58706 0x15ac0af87450522)) (q (w 0x1d3c29f85451212 0x14da484c42b0e36 0x10442488909081e 0x187c32c87f5063a) (w 0x12fc25e85bb0c32 0x1d3c28c851d096a 0xe0c216842f0e8e 0x1ad446d85730b1e)))))) (q (q (q (q (q (w 0x207c33f86b90c5e 0x1fd426f89b68feb 0x14bc41147f58856 0xefc30986771366) (w 0x1acc0cb831d0cae 0xc7424784cc8a5f 0x1d4c26f84f50eaa 0x65c3fa87571372)) (q (w 0x1fd63a4874d0d66 0x13d429284b30aad 0xdfc1bd852f0eaa 0x204c328847906f2) (w 0x1d1c3a786b50d72 0x1fd44b287570eb6 0x1d2c3a4874d0eb2 0xa4415e44798eb6))) (q (q (w 0x1fd62c186228a5f 0x1186230846305b5 0x118e3a6895d08f1 0x23c223cc5850cf5) (w 0x8a44c748f187ce 0x23c44cb42298456 0x242613a84188457 0x154a4c7c1450579)) (q (w 0x12d424849b3897e 0x57c12785390aa6 0x13ac30c86591366 0xff42ae856109da) (w 0x236c409889f0802 0x150435a86b312ca 0x13b6270855c89d7 0x227c218854109d6)))) (q (q (q (w 0xd6c23144eb8d66 0x1c6c275840d08ea 0x1132231c74f0e8e 0xde435b444d8966) (w 0x1944371814508fe 0x1ad430688130d72 0x257423187570ae6 0xc1c181852488c7)) (q (w 0x14a4185852689d7 0xd9417283628617 0x25964ae895a85cb 0xeda231c4630eb1) (w 0xb5429285270452 0x1544259899705a2 0x15b42b3853f04be 0x97e1a8833a8453))) (q (q (w 0xcee30986470885 0x14e429b80a70789 0x11fc1ae811c876f 0xc5c21380d5129a) (w 0x1d543a9848f099a 0xd6c11484df09ea 0x15cc2d9842b08ea 0x1acc0cb86b51026)) (q (w 0x267c3ad86b90ca2 0xb92114c4630e96 0x85c0af84b50c2e 0x12f4095833b0686) (w 0x137c28c851d097e 0x1d3c41185451252 0x18bc215871b0e8e 0xe0c23f86431196))))) (q (q (q (q (w 0x1d5c48886b90ca2 0x267c35a88130452 0x13c2114c75908c6 0x12d428c851f0696) (w 0xcd440e842485cb 0x135c26c83e503ae 0x13d449389970ada 0x1d3c26482e50eae)) (q (w 0x24043ad842b0e8e 0xd2c1a184cc8887 0x256c4ae822888c7 0x13c62d483b68453) (w 0x8a2276c54109d9 0x3d4144422992ba 0x191e12c824a8c2f 0x219240ec28f0516))) (q (q (w 0x122a184c309061e 0xa642af430f847a 0x14b626f852c9253 0x256e38088b512e9) (w 0x85c0af49758dc6 0x26ce4bd8974933f 0xc3e18784090911 0x121c1d683a70069)) (q (w 0x1d5c4d98488874f 0x15cc30689a3074e 0x1d6c3ac82290e9a 0x1ab43068974874f) (w 0x10ac22588b50ac2 0x1504114874d074e 0x21b24bac75b0eb2 0x14b2439c8730816)))) (q (q (q (w 0x154c2ae82050966 0x1834409889f0582 0x12142b986b50d66 0x8a43a688730246) (w 0x10ac3ad87590a82 0x268e48089788a5b 0x1d5445a84df08ba 0x227c27685610aba)) (q (w 0x10ac29687570d66 0x1d642a08975074e 0x8a43a6875b06b6 0x231c0638742874f) (w 0xb544cb452d80be 0x2364245803506aa 0x1d544d38978916b 0x12d432186a91196))) (q (q (w 0x1d5c3a9890106f2 0x1d2c2058873091a 0x116c22f84490e02 0x1d4445a842b1106) (w 0x8a43a683a706b6 0x18642a2899e8d53 0x12f448888230582 0x1d1c3a788f9097e)) (q (w 0x204c40f81230e36 0xfec2b9860d0d6a 0x14041aa8757090e 0x8a43a683a7132e) (w 0xcfc16a86a90eb2 0x12f62808996867f 0x8a43a6833f0069 0x14fc1488904867f))))))))) (q (q (q (q (q (q (q (q (w 0x48c29686e2897f 0x121c1d786c30d52 0x8a43a6833f0816 0x14b627a89a2867f) (w 0xefc1e180c50631 0x37420a84170236 0x48c38d874f0dc6 0x1d2c35c858d0c8a)) (q (w 0x117c22482f10e02 0x1aa419f842b1106 0x8a43a683a70ea2 0x23dc15e42298eb2) (w 0x15cc3068823067f 0x1aa646f82be874f 0x114e229844f05b5 0x135c26e83591339))) (q (q (w 0x16dc2e581ae8d87 0xef418b88be835f 0x135a439c425084e 0x12c0df48b589ee) (w 0x13fe26b84dd09fe 0x1fe61f383530ff1 0x15b245fc4f70a49 0x252226dc4fd09b6)) (q (w 0x2c4125432d865a 0x6b246fc2870516 0x14da47bc57d0b92 0x15b247cc6b511b6) (w 0xd24a4c4fd0566 0x1c024bac2d105aa 0x252621584331292 0x22fa4cec2950af9)))) (q (q (q (w 0x31c08d48bf847a 0xd641a88422933f 0x269e1a982da9347 0x124a4d9c5030ad1) (w 0x10c2e74493862e 0x26de0ec81be8b9f 0x176610f85b50bb1 0x26e603c80750e39)) (q (w 0x26ee1f683e5106d 0x109a4dec0d51321 0x13ec4cb445388a6 0x11c1b944fb85b6) (w 0x2706161856e937f 0x109a45ac32b1169 0x21324e1c32f137a 0x20dc213884d8166))) (q (q (w 0x1cb43ab49c5865e 0x271e3a9881f0d26 0x161230fc5bb0c3d 0x12b24e4c2170436) (w 0x1d324e5c4bb02f6 0xc5c1b9496592ca 0x20ee1a7883a939b 0x26e438e833306e5)) (q (w 0x26e41cf837505d2 0xb6c195880e873f 0xe7e3a8839f1372 0x1c76256802105c5) (w 0x17a2407c3510a49 0xe7442a45e9872e 0xc2447882da9373 0xb9c35d48f189ea))))) (q (q (q (q (w 0x18961a88624939f 0x21fa407c80f0e65 0x177c12246258c4a 0x133c4a585ce93a3) (w 0x190c39c81971196 0x1d1c3a7848f0d66 0x1d543ab84e10452 0x1ce617c84aa8b9f)) (q (w 0x1ffa2e7c5cf0ea5 0x109c07a890109fe 0x10e421585cf065e 0x1d2c2208701087a) (w 0x1d344b2875b0862 0x13fe3ac82290e92 0xe5c1ce83c905b5 0x10ac3a889c5106e))) (q (q (w 0x1d344b284310e96 0x16a21cbc2290e92 0x15042a883b705f2 0x192c349891908fe) (w 0x1d4c247881f0d66 0x10f421c87470e9e 0x1d6c3a689650862 0x100427845a98eaa)) (q (w 0x123c35989190a82 0x1d1c3a785a90ea6 0x2594218843d0872 0xe5c3aa875b0e9a) (w 0xe5e3ad875909fe 0x6fa278c1ab09a5 0x255c26b84d90666 0x160a199c4f51292)))) (q (q (q (w 0x12ac33d83c30042 0x13cc48481ab095a 0x14940e587450966 0x140426684d312ae) (w 0x1d1c1b786bb062e 0x1d2c21785590e36 0x72e3aa848f0a1e 0xc5c208899106e5)) (q (w 0x12cc29284df099a 0xde40e582dd0956 0x65c48c865f08fe 0x1ad4325858d0c8a) (w 0x123c40f86b90d66 0x24044e383330eaa 0x1d343a587590ea6 0x8a43a48965072e))) (q (q (w 0xafa0e5c74d12ba 0xb5425e43338522 0x14442928756897b 0x137c16e84ab0966) (w 0x26f4266837906ea 0x16340cb865f08fe 0x1ae435986b50c96 0xc5c3aa848f103e)) (q (w 0x1d342118425106e 0x8a43a489650856 0x13fe3ac87530396 0x11fc43983791099) (w 0x1acc32581971232 0x14463aa848f103e 0x19541bb85b31379 0xde4213847f07ea)))))) (q (q (q (q (q (w 0x10ac3a689c5065e 0x72c114874912ca 0x1d3427f851109fe 0x72c1cb89650856) (w 0x1d643a982290e92 0x110c44b89c289ff 0xb6c1cf82f10776 0x6fc140856b1376)) (q (w 0x135c48f80b309ea 0xcb426d842709ba 0x10ac3a88837065e 0x72c11487490ab2) (w 0x11dc4808753072e 0x259427f83d70e9a 0x153c38e84aa872f 0x16c42f28587076e))) (q (q (w 0x118c3a3874f0802 0x1ad40cb89190cbe 0xe5c3aa848f0d66 0x72c114840d0e9a) (w 0x13fc1eb87590ea6 0x1a8c16d41cb92ca 0xe7e16a8508872f 0x11fc2ab85170581)) (q (w 0x207c32888130c06 0x108a1ddc6b90d6a 0xf5e1948885109a 0x72e3a6894d0395) (w 0x17ac246898b116d 0x1d44114874912ea 0x121a221c1cb0292 0x72c4ba85eb134a)))) (q (q (q (w 0x1d6c3a882290e92 0x11fe40f85fc88ef 0x117426dc8b70919 0x72c4ba85eb08ee) (w 0x13fe3a882290e92 0x25d42f582e706e9 0xd43a882290e92 0xf341fc45118396)) (q (w 0x161e4558005004e 0x72c4ba85eb05ce 0x14443a882290e92 0x112c01a84ff0906) (w 0x110c0e5847708ba 0x11de43c827a8887 0x1b8c2b9860d12b5 0x220c27d44438886))) (q (q (w 0x25d427dc40b0907 0x13fe0e584430ea2 0xb743a9848f0cc1 0x72c4ba85eb06ea) (w 0x1543a882290e92 0x25ec38080dd023a 0x17ac441848b0246 0x1d44114874912ea)) (q (w 0x18343ab81cb0886 0x1aea288c5730b66 0x144416785a9860a 0x25d42f584ff0eaa) (w 0x1d4411487490396 0x12f227fc7590e96 0x110c3a880351106 0xc2435d45118396))))) (q (q (q (q (w 0x13fc28882cf060a 0x1d240e589750bd6 0xc1622187510452 0xc5c35c86451275) (w 0x10ac3a582e706de 0x121c22f87011106 0x1d444ba85eb060a 0x110c0e582290e92)) (q (w 0x121c1eb88b6860b 0x17ac22183050892 0x8a43a4875112ea 0x31c49941cb8396) (w 0xc1631786708453 0x1c0a1ebc5f104cd 0x10c421987730562 0x13fe0dd828e8887))) (q (q (w 0x160a09ec13d0dc9 0xaf2288c0e101ca 0x82c2be45cf8542 0x39c2c045fd840e) (w 0x116416d466181c6 0x1a8e243867188ba 0x57a380c2930579 0xa3a38dc2070416)) (q (w 0x1c8238ec28b04b2 0x1d163b4800d0016 0xa2a3a4c8110d59 0x1c3a2474b81ea) (w 0x1d36158856c8e8b 0xa2a3a7c22703fd 0x63410147518376 0x9642b547538d1a)))) (q (q (q (w 0x20161f388048eab 0x213621380b30845 0xce2439c12f0dc9 0x21e626e84d906a2) (w 0x122a3a2c7690e89 0x1ec10048ab8746 0x24ce0cd818c9213 0x2c614580b1050d)) (q (w 0x24ee06e84710239 0x1e6176807906e9 0x14624a4c89d0849 0x97412548ed91da) (w 0x16de2db862a9297 0x18ae269883d0a3d 0x25360b382211189 0x1f1a4abc0c70ddd))) (q (q (w 0x96415b495b9272 0xc4614b831084b3 0x56a4aec8910581 0xf8c4d34965815a) (w 0x25d61818429084e 0x154a448c8910579 0x6e440e497b9026 0x5640ab82029323)) (q (w 0x269609d86ee82af 0x135a4d3c3590a19 0xdca4dbc4dd136e 0x154a4bac37712ea) (w 0x5e448549bb900e 0x123c29b49bd8302 0xb1430f82e29387 0x271648c853a8c3f))))))) (q (q (q (q (q (q (w 0x98a4e3c5d703d5 0x125c48549d3847e 0x23fc2a949d58596 0x134c46a853c93af) (w 0x20842e881971232 0x77c28645d1891e 0x8fc0d385d091ab 0xaee17482ba8ba3)) (q (w 0xe74399830706e9 0x1a1e1bc868693b3 0x276e24684590bd5 0x14e2188c23f0621) (w 0xd4426e49dd891e 0x17436549df89b2 0x22b40e549e180de 0xe1e1c3851e93c7))) (q (q (w 0x231a2eac5d503e1 0x5fc44d49e580de 0x1f1c153870a9137 0x1ddc06d870693cf) (w 0x27ae27c84d893d3 0x121c246810708cd 0x27be1c1836493db 0x277c26c88d50515)) (q (w 0x6b42c085cc91ab 0x2c003862093e3 0x1144d449f38fae 0x2c44d4c1ff03f6) (w 0xf8c1e649f58516 0xfb42a6441d883a 0x25ea4fbc56d0ad2 0x27ee35589f9896a)))) (q (q (q (w 0x149c295835511f9 0x27fe05a842893fb 0x1532157c2af11bd 0x140c4a64495892a) (w 0x6d427e84d89403 0x6cc0ed828a89fb 0x125624a854a83b7 0x14aa2a5c4030dbd)) (q (w 0x10cc3824a03847a 0x13d42934a058ef6 0x282618e8362940f 0xa3a505c31d06c9) (w 0x123c3b54a0d92ca 0x24c1ab8052941f 0xd64284408f811e 0xd5e0dd88788127))) (q (q (w 0x119a43cc1bb09b9 0x15aa233c2cf05a2 0xb6a049c5690126 0x802508c3a9075e) (w 0x1192509c027005a 0x11841a98883113a 0x6d44f5446587da 0x28561c1847c836b)) (q (w 0x84428dc4b50a35 0x1d2e158874a942f 0x249a2f2c5e50af9 0x15b24c2c4f5130a) (w 0x121a232c56908ca 0x13d42b44a19847a 0x287618e84169437 0x10921d8c3b105b5))))) (q (q (q (q (w 0x69c2674a1f81ea 0x288e19783729443 0x20c624788310c85 0x28960d0805503f1) (w 0xb5422b85090ae1 0xe841d989e0944f 0x6740cd820093c3 0x276616789d89453)) (q (w 0x1fee167833d0ff5 0xa224cfc125133d 0x6e44b24a2b8492 0x1d82516c2890516) (w 0x1d82517c76f0706 0x152416d4a3180de 0x201620588049467 0x142a20ec0b30839))) (q (q (w 0xc40c6450b8946 0x25c62388970946b 0x280231ac00d0c69 0x11bc49e4a0182de) (w 0x234623888d0927b 0x260a4c0c4731301 0x11c4428498388de 0x27560aa89d490a3)) (q (w 0x27c24dac2c91369 0x4ec18849f182a2 0x26f60a789bc8623 0x27ba348c4990d21) (w 0x11ac50a49ef88d6 0x25360b7894c942b 0x195a4c8c0091321 0xb3c296465788de)))) (q (q (q (w 0x28de0ec85088a5b 0x16562bd859500e1 0x3ee001800501f5 0x12b24d0c9a10f11) (w 0xc44994a39891e 0x1ea41c286dc9477 0x1afc1c28706947b 0x290616788fc947f)) (q (w 0x290e25084a30a4d 0x1f8a263ca41098d 0x13c0df4a41896a 0x23ca0dfc4d909ae) (w 0x277c28648f380fe 0x12d43f0450d89b2 0x291e25a87dc948b 0x134a0abc00d02ad))) (q (q (w 0xb441774a49863a 0x29360dd89f49497 0x26ca527c0ab01f9 0x22da24ac503092a) (w 0x15043ed49b388ba 0x15044f94a518fae 0x1c005800d0e82 0x340ae474194a2)) (q (w 0x294e24f80070016 0x29563f685410fd5 0x17fa47bc1c711ed 0x15043b845b98b72) (w 0x295e05a82888bff 0x2c4145804d01f9 0x296625a8552809b 0x27fe07b89ff0511)))))) (q (q (q (q (q (w 0x35e06c80d70b05 0x186a52dc0f5084d 0xe7c2a64a5d9392 0x27f21cfc09313ee) (w 0xc5c21444c7898e 0x1a9e353884494bf 0x26a2530c3a10a55 0x8fc1324a6381ee)) (q (w 0x684475884494cb 0x1b9c144828f0522 0x2594372854110d6 0x22ec20f8331004e) (w 0x10ac1b78375062e 0x112437e844b0dbe 0x1bdc37a86fb091e 0x111416d82e70bce))) (q (q (w 0x21ae01184470de6 0x21ac45dc4710dd9 0x21ac31388ba90d7 0x1baa435c0230de6) (w 0x21ae43588bb88e6 0x23ae006800702b1 0x2144533c0db0e11 0x123c3d84a69823a)) (q (w 0x1e6c18e87aa94d7 0x299e0748a6694db 0x1b3c38581390ddd 0x29be06e87048273) (w 0x1d82538c0c70de9 0x2142505c76d1416 0x1802425c1ed1096 0x1f2c005800d000e)))) (q (q (q (w 0x27ce00689f294e7 0x15ca425c05d1095 0x36c4cf49c7938e 0x29de09786ee94eb) (w 0x182a53cc12f0579 0x1f72305c20f00ba 0x215c3b68a7b82fe 0x11dc20b485783de)) (q (w 0x6260c4820088ef 0x13ba425c1a71095 0x10e430c44ef8cf2 0x21de15088768cf3) (w 0x186a53ec03b0361 0x7ba53fc43d0872 0x254253ec1eb14fa 0x10f433c49518802))) (q (q (w 0x2a0600e81868cf3 0x2732541c07b1445 0x17040c349cd80aa 0x1cc46141878afa) (w 0x230e33784ce80e7 0x2132542c07d03fd 0xcbc0154a87865e 0x1d419883728057)) (q (w 0x4dc23686089513 0x2a2e07285748c13 0x25ca546c3b30a51 0x2842236c46d026e) (w 0x25ce246848908b2 0x8021c3c21d070d 0x5d40fc4a8f80aa 0x15d2548c05503f3))))) (q (q (q (q (w 0x6840fe4a938196 0xe261c48a5c83fb 0x24ca52ec30b1139 0x17ac2434a958052) (w 0x2a662e0857c952f 0x249a05dc3dd0175 0xfac0874a9b8a7e 0x17d611f85f487d7)) (q (w 0x14a4464835905b5 0x3860708a8a953b 0x3245494a8b8afa 0x1a403185809527) (w 0x2a8627a8528953f 0x2a724c4c3b31311 0x220c24443e787ce 0x17dc0258974953b))) (q (q (w 0xeac1d845f789ba 0xec634c88468757 0x1aba23cc47909e5 0xc5c1b84aa38422) (w 0xd1433d84f2954b 0x19ee51084d30b0a 0x134a41fc4b5107d 0x288624786b3032e)) (q (w 0x154625582f30aa1 0x2412553c06f10a1 0xb6a2c4c2910b12 0xf9418f4aa98986) (w 0x27364e684d09557 0x1c620cfc45f033d 0x91a556c7170a82 0x168c07546a18d42)))) (q (q (q (w 0x1fc10040eb8af6 0x79c10081ca8af7 0x168e102805502ea 0x1a860a980a30d41) (w 0xb02557c2dd06e1 0x16e41544ab18432 0x3aa2dcc24f0553 0x80a559c06500d6)) (q (w 0x6dc4f54ab580fe 0x23ae00588ea93d7 0x97a4f9c7d713e5 0x1b3212fc04f09aa) (w 0x1fb255bc6dd0862 0x1ed255cc715054e 0x19d255dc71501ba 0x10ec30d4abd8aea))) (q (q (w 0x674116443f887e 0x24ee2c6893a845b 0x15742b083491361 0x229c1a084169363) (w 0x2afe21786b312ee 0x3f6001800501f9 0x1d72560c87714fd 0x8b42924ac381d2)) (q (w 0x83c425422d8a52 0x3362cd80cc9097 0x1e922cdc5410f8d 0x3a562c7a309c2) (w 0x2b1e0058007001a 0x1cdc3e8879510f9 0x25be0d3896e9593 0x24f2565c4e111c9)))))))) (q (q (q (q (q (q (q (w 0x7544754acd8866 0x2b3438241d5833a 0x5fc51c4acf8f06 0x1e0452c878495a3) (w 0x4ac09a86be95a7 0x2b5e428878895ab 0x58256cc06f0eed 0x4ac36f4161866a)) (q (w 0x1f4c563412b8262 0x2b6e20186ea958f 0x1af256ec3831051 0x11f456d83850806) (w 0x100c37e4adf88f6 0x2b6c1c1880a95c3 0x209c23a847b08fa 0x209e56287a89017))) (q (q (w 0x16ae08e85ab1439 0x6fa4dbc32f136d 0x2b5c3dc41bf89ea 0x1e2407487b895af) (w 0x1e9c1c286da95b7 0x1fb448987ea95c7 0x15342828aaa95cb 0x1de2282c56b0ada)) (q (w 0x3743bc454d940a 0x29544ee4a058e0a 0x1c22555c7eb0fca 0x257a573c943101a) (w 0x56426e4ae989c2 0x217642e81ec95d7 0x28f651e8441147d 0x28fe35f83910e29)))) (q (q (q (w 0x22fa504c46f1411 0x11ac4a848bf85ae 0x231652188c488d7 0x23da24ac16d0929) (w 0x4cc30548f782a2 0x11e624d84788c17 0x2792119c1530465 0x11bc50e495188e6)) (q (w 0xf9e52183e688df 0x1ed24f2caab0fbd 0x764475451b8a36 0x15ac25e8a32943b) (w 0x24a519c171113a 0x13843e04aab8a7e 0x2bbe222823c95db 0x290641989131481))) (q (q (w 0xfae22c83eb0911 0x1c5222cc12d0d7d 0x49422c4af1824a 0x17ac2d44125824e) (w 0x115c22488831102 0x116647d868e824f 0x29122d4c00113a1 0x231247dc8331482)) (q (w 0x2b5409c44c7898e 0x23ee47d8ae48273 0x187a4e8caf10df1 0x1b52520c4ad0042) (w 0x29ca56ac7df0426 0x2b1c3a08553096a 0x2bc62a1861e958f 0x1fa2311c62305c5))))) (q (q (q (q (w 0x10442684af3891e 0x152e2a5870a95eb 0x1ec257bc0db04f1 0x1fd4171451b8a36) (w 0x2be60ba891a8feb 0x143257dc2dd12d9 0x8440f54afd82b2 0x2abe1bc8aae83d7)) (q (w 0x2bfe19786c31099 0xb6a229c0f308a5 0x11b2580c2e7110a 0x11542124b038522) (w 0x9b634c826c960b 0x1a660a981550a79 0x1ada4dfc04f137d 0x75c24a46b78c06))) (q (q (w 0x1ada0dfc1bf10f6 0xd4443f46b78d26 0x1aec1b782cf05ae 0x29762b28a5c86a3) (w 0x1d52583c2710579 0x17a41b7425d84ba 0x2c261b583388eab 0x1d3a585c48f1491)) (q (w 0xe945444b0d80f6 0x11c423987989513 0x2c461978974961f 0x1e7a07dc10501f5) (w 0x11cc3d0410588e6 0x2c5623987a49627 0x1ee258bc4710f61 0x11c43d74b1988e2)))) (q (q (q (w 0x26864d087049637 0x1ea2393c4730e4d 0x22c44384b1d88e6 0x11c43da49a19342) (w 0x1a1625a8684963f 0x123c25a88e31271 0x2c8623887b691c7 0x2c8e58f8b17080a)) (q (w 0x1b32592c4710f65 0x77c2824b2788e2 0xf244cb850902da 0x14160118449063e) (w 0x123c594c4730f4d 0x146433f88cf1272 0x11cc3d14b2b89c2 0x1ac41de89c2965b))) (q (q (w 0x146418b867f0846 0x138425a85411656 0x20aa595cb29165a 0x123c20284938926) (w 0x20ae3eb87cf14a2 0x1f6c52884e1102d 0x146240bc4b50f9e 0x270a41ec4cd107a)) (q (w 0x2c9a476c4e111da 0xe5a593cb1f0426 0x108a1cbc4090816 0x222e011888b07de) (w 0x189631284a1101d 0x18a639984a10c51 0x18a2597c3a1072d 0xd44173887f06b2)))))) (q (q (q (q (q (w 0x1284251852486b3 0x2cc61e5826a8943 0x1b2a599c4730eed 0xcd421146cb88e6) (w 0xd541154335863e 0x11cc3b04355916e 0xef4312842288e7 0x155434986b11386)) (q (w 0xfec25e8b1d0a82 0x121c08288b70816 0x2c4c5948b2d0046 0x2cd60dd89e29387) (w 0x14124cac995063d 0x1416011899712d6 0xfc458a873d0809 0x8c24389c307f6))) (q (q (w 0x10165968b131652 0x2cac1e4823d1629 0x8c2028379132a 0x268a202cb13020a) (w 0x8c45b822b07e2 0xf2411e85048457 0x2c741158487132a 0x8ae0828023080a)) (q (w 0x101645b83f11011 0xbbc39380ab07f1 0x354091890285df 0x22b44f088888a0b) (w 0x11cc29184d514c6 0x8c1d986cb0246 0x99c06388ba8e4f 0x5fc41085d310de)))) (q (q (q (w 0x6840dd88ad13c2 0x1414599872709b2 0x12242438b1308e6 0x14160118423084a) (w 0x22b42e9c17f03d5 0x6843458b330376 0x232c28c84df09b2 0x1a7c34d85d70b1e)) (q (w 0x141458a84b50aa6 0x2c4c239842501aa 0x1504011848706f2 0x2ccc59a84d88a0b) (w 0x147c11f84df0426 0x1ac446589170a32 0x12d42a986930d36 0x8f45088b150d96))) (q (q (w 0x150428283bd0792 0xde45898473020a 0x3ea282c023090e 0x21ec177856d0502) (w 0x3ee01183ad09ea 0x163c40985890101 0xbbe01186890d06 0x24dc2a481d70569)) (q (w 0x265c26c85670ada 0x9bc177851909be 0x75e011848706f2 0x1834409833f0aa5) (w 0x15b2177c6890d06 0x146426f84d90502 0x12d40eb8b3305de 0xcd406a80fb162a))))) (q (q (q (q (w 0xde45898473084a 0xcb42448123090e 0x4142028505163a 0x8ac4808b290046) (w 0x75e306881881f7 0x137c25a85190d12 0x28444cb8b150d96 0x2c7407d83c9047a)) (q (w 0x12241bc81230a0a 0x2c4c1158405090e 0x8c0828b291202 0x8ae19488b681f7) (w 0xcb63e588170fa5 0x8aa19ac17f12b9 0xeb6011888b0942 0x1f2c3e9882b0fb5))) (q (q (w 0x101601183fb0456 0x141621183ef06dd 0xeb607d83ad080a 0xeb444a822b0a09) (w 0x20da1d6c0fb0046 0x3ec1d685e707de 0xcb21d6c023090e 0xfec45b849f0ffe)) (q (w 0x1a143b5432d8046 0x16443c043ef8ede 0xd433483ef066a 0x8c067802d1236) (w 0xcd605580bf0246 0x1dc42ff88e30ed5 0xfbe3b7876d0ee6 0x14160bf805d1125)))) (q (q (q (w 0x16cc00080570231 0x134c1e286730c72 0x1d5c10181a1061a 0x123c47782410a0a) (w 0x1f9439b87950db2 0x225c08c430d8fbe 0x1b5456a805d0d1e 0x68410284588b13)) (q (w 0x162401a82030402 0x116601187dd09c2 0x1626270848f1079 0x1a6c10088cb0cc9) (w 0x1b5c2828553006a 0x8c22c84b50b12 0xf3c2f544598a82 0x150422c87d3061a))) (q (q (w 0xe6c1d183a106f2 0x18aa186c023072a 0x80c10081a1040a 0x123c25a84cb006a) (w 0x1fa43f187ed0dba 0xe8c1d08379061a 0xc3601183950736 0x80c33f81a10aed)) (q (w 0x132c27080350a32 0x1b6c52287e70fde 0xfbc18687eb0fc2 0xde40678011005a) (w 0xe541cd83a30742 0xfe405580bf0046 0x35418b836b06d2 0xcb420684250846))))))) (q (q (q (q (q (q (w 0xe840918379072a 0xd607d8023075a 0x1f3c3e584b511d9 0x1f4c3ed87d714a2) (w 0xd41de83c90bd6 0x8c1d683a106f2 0x127c2f5403581f6 0xe8441b87ff0792)) (q (w 0xd424440cf872a 0xde41d08395065a 0x8c07d83ad019e 0xcd450f814a806b) (w 0x22bc24483a306f2 0xe541d0839b12fa 0x108c1b483f906d6 0x17ac1e4842506aa))) (q (q (w 0x8c1d68035112a 0x11c43b1403581f6 0x12640bf88f6819f 0x12c42af84cd0086) (w 0x133c11f82350956 0x277416e84df1396 0x2c5c1a8887f091e 0x197446786b1113e)) (q (w 0x102c2aa86930d2a 0x2c3c011863707f6 0x2c842a080cf1636 0x2c8a021c035164a) (w 0x2c7c2a08b0f0926 0x25a45908b17091e 0xd459280230086 0x14644bd86828087)))) (q (q (q (w 0x2c7c2708b17096a 0x2c9402183790742 0x2c842a08b0f0046 0xcac45b4043806a) (w 0x21fc27b88b681f7 0xdba186c6370816 0x2c6c01180fb07e6 0x11c43bc432b961e)) (q (w 0x8c1958486865b 0xcae01a8b190086 0x8040ba89d30659 0x135c1b584d90376) (w 0x137c1028b270c76 0x17c446585190a3e 0x33c2a9869f0d36 0xe8c58b84b51202))) (q (q (w 0x2c642a0804306f2 0xcac1d08b1f1642 0x10e01a8b0f0046 0x7ea195cb2f0045) (w 0xc5c26981a10b5a 0x5fc16e863b06de 0x233c256896d02ea 0x1a7c349860d0cba)) (q (w 0xcac58f872d096a 0xfec0918b17091e 0x2c8458d84870916 0x8c02180cf161e) (w 0x52a195c035164a 0x8fc26f832d0e9a 0x1ac446589dd0a32 0x14fc2a986930d36))))) (q (q (q (q (w 0xe8c1bc80cf0d02 0x10c1ca88b71102 0x12d45908b251636 0xcac1d08b1f162e) (w 0xcae01a8b0f0046 0x8c243840909f5 0x137c1778518866b 0x48c1bc84d705df)) (q (w 0x12d448083551102 0xcd41d08b1f162e 0x8c58d80430656 0x159a1cdc035161e) (w 0x2c5c25a812305de 0xd541d08b1f1102 0x2c6c19a83790046 0xd458780430656))) (q (q (w 0x814492863a85df 0x99c28f832d02fe 0x2fc2f888cb14ca 0x154c1fc869f0d36) (w 0xda4177853f07ca 0x2c5c25a839b06d6 0x17ac1bc80cf1642 0xcd41aa83a1163e)) (q (w 0x8c58d80430656 0x14a201ac035161e 0x227c2ae84df0b5a 0x154c34f86950c1a) (w 0xd4215893f0966 0x13b2021cb1d020a 0x2c4c0218b1513f6 0x112458e842b0a82)))) (q (q (q (w 0x22dc2468123165a 0x8c01a8447020a 0x1d242ae40439652 0x14ac292820509be) (w 0x48c01a842b05df 0x1a7c05f83d68657 0x12cc183855307f2 0x1234239817f0656)) (q (w 0xa4441c432b8046 0x29942b082311666 0x2fc2f8889f04ca 0x154c1fc869f0d2a) (w 0x278c17784b3060e 0x11cc01a842b0656 0x1504011848d0246 0x154c25982ee8657))) (q (q (w 0xbbe2ae86ab1026 0xcac20d84d709be 0x48c22282db0856 0x111c08288b7091a) (w 0x8c2248b1d0a82 0x174c239432b806a 0x299408b868a866b 0xcd44f181bb1666)) (q (w 0x157426f84d90342 0x175c2f8858f113e 0x12d42a9869f0d2a 0x2404589832b162a) (w 0x11cc594842b0a82 0xd40218449163a 0x128440240438046 0xfcc202836e822f)))))) (q (q (q (q (w 0x112408b89010ffe 0xd40218023088e 0xfc01087f4822f 0x46425584ad09a6) (w 0x1a4c2d9865d119e 0x123c04b85530d3e 0x1dac3b687210bfe 0x1dcc3b8875f0e3e)) (q (w 0x1d640bf88908233 0x2ab42a082a70fc2 0xc443c4432b9342 0xa2c19587ef0e32) (w 0x14a426381df03b2 0x21ac0a5807b0112 0x48c22584490856 0xd6c08c8023006a))) (q (q (w 0xc5c178848d0246 0x130c2598055083e 0x2fc22485e7101e 0x106c1fc8375004e) (w 0x26e4198811705ce 0x111422384a105b6 0x4660218023006a 0x1f3c56388ff09d9)) (q (w 0x5bc3e987db0fae 0x1d6a188c17102d6 0x1fbc3f487e30ba2 0x704145832b0f12) (w 0x13140b48167056e 0x52c03d8087062a 0xb6c24681230896 0x111c21584490622)))) (q (q (q (w 0xd420f8023088a 0xcc41ba80bf00aa 0xfe418b83ef06de 0xb6c173836f0836) (w 0x24043ff8311088a 0x10c08c842b0892 0xd40118447022e 0x154c0eb869e8087)) (q (w 0x2c4c2a084b5024a 0x8f45088b150d96 0x11240828b29163a 0x8c021844b088a) (w 0x12d45654087806a 0x1f6c52887cb0f9e 0x24043ff86270fa6 0x112421580870742))) (q (q (w 0xde401a8023088e 0x106c1b840438086 0x8c1d08358810f 0x10c58d8b0f006a) (w 0xd441738882820b 0xd401183a1020a 0x4160218b1b161e 0x10ac2a089d709d9)) (w 0x273a08bc4b5006a 0x45c58c888308b6 0x2c6c58780350046 0x8bc043164a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1080944184179867760),(17,1835103),(21,1058466322915647623),(26,1802335),(33,1794143),(38,8043694750228364476572),(45,100949106390483070995275783),(57,842269899086766219),(60,114363102011527),(64,11585073225236054728730),(67,66801232157986431163744398),(71,435806883542358030672054009992),(73,9335151511563211866284),(88,103366643761299),(91,9335079442422489530507),(93,10183021592041931055122),(102,14462490561363849658374),(103,14630510646),(107,15089733908563463725062),(112,14351864159359312551942),(117,1825580289944514897476308764278790),(125,8670996659068152176843),(126,119857237680263),(130,16175153247),(139,8634013038448065962079),(146,10470162465),(147,626468390451578603943319142560),(149,10469777441),(156,123155772473377),(158,53329938096157),(171,564555066033151200969620537478),(172,94018043199622),(173,98416089710726),(174,124804368777350),(175,14905419600110310195234),(176,8670956114573656211590),(177,95117554827398),(178,99515601338502),(185,194621209362531),(194,10846928735012546469894),(195,2069053383298060412922936460328966),(196,792729753027199111),(197,139104060407989),(198,11275657350),(203,3416427),(207,1139534413400612981),(214,10994520702001000833034),(215,2150183021712667094620374800023562),(216,10994736881380184383498),(218,1085496717980590253),(223,9335137998015013798062),(225,1053944578930204810),(229,11677712430),(234,1049464069583937707),(237,842269349196808334),(245,1360149213027319846),(252,792729753094307879),(254,792729752825872427),(276,3468235611326839463950),(277,8412728727938801459403),(278,8892393607400950956176),(281,2028404386284037923462673126735878),(286,1085492869623087313),(290,11289668611578937106450),(291,11289920815357093109778),(293,12081062034),(299,15385107008019447037972),(300,1135011021960085660),(302,139102986346675),(303,130305953980587),(309,990912328639144083),(310,51680200884241),(314,7505387856700126030729720984199195),(340,2515266397298923014271456770277404),(343,1139513522142945450),(349,1085481323139809415),(353,16443400371),(358,14794739153262386675778),(369,1468216364308684806),(370,500916249433730844048614312445708524388418),(375,72845455040329803293753376),(384,2271889873848535090615370251567138),(386,2974031),(388,1139543212648243401),(389,132506990485680),(390,72846451628440476129558735),(391,1085492869623152800),(396,2028466290842674116885172300431366),(399,8634067138824709456076),(402,12175256455500821782538),(403,12175328513094859710474),(406,119859250454586),(409,175934544412704),(413,2515266406971510306941989988876316),(415,1441290983744380960),(424,8892384605701536342214),(427,71032730812578761746538634),(451,1657386792259280913),(452,18777373921608059924081185396179214370),(459,9335137994166656245968),(460,1026937277300465809),(463,9335133493863080427692),(467,1139531658312744992),(469,1085492868750647441),(472,62128715587616),(475,111838108835827811588194388),(477,508960090515767328),(482,1522266157712302098),(483,1522279351851835410),(496,1396179110094872614),(499,1085489020795486384),(500,175930249535520),(501,8301994203254759858316),(526,14832787611),(543,123314123386407213708361757),(545,6973711486325084610614),(550,132505110683753),(553,8412701696994047139979),(560,1139536064882999453),(561,1630361895557636173),(562,9335115476167445512380),(563,1135028616763613340),(564,29319845736440270149648410),(565,1585320400450560032),(566,794684),(567,12765628834750780792858),(571,232760536037143348928926007322),(572,307042983687456028022492430370),(575,62129319952472),(577,9335110972568891982024),(584,194620672491619),(586,139104395690157),(592,16175112400),(595,114363101405199),(599,1612350795918393382),(606,139104395952333),(607,1139534415480660029),(608,13282160193960348811304),(611,9298244509314483323048),(621,1026944424058912928),(629,132506990485703),(630,14020088509202183315548),(631,14905473674646081077292),(632,13355924648406880313355),(633,13429788193594314162220),(638,1139539913509036205),(639,1058448728716075162),(643,1135039063399416012),(644,1080994218401956012),(645,1135037413930541228),(646,9298240006267967209642),(648,15089733922307694616582),(653,13577884622014814830640),(662,9335137998014477091017),(663,21476384800),(677,123155772022812),(678,8265123232005697019962),(680,113652235435006656753975369),(697,3539038),(698,14351864145614343323654),(700,14499438098204019736582),(701,932341891634348167),(702,14315123789751604543522),(703,2312442300355490579888528234397714),(704,14942159955973048975366),(705,15089733908562725388294),(706,15089887040847405711394),(707,4422100147773778654163252829880463),(709,1914089222441615402),(710,3514655),(711,3547451),(714,1582191371073917348503010435743750),(717,1135030259252355168),(719,3514649),(720,3547417),(721,51680335159311),(723,3416349),(724,1338782651207984607975840436797446),(725,264947581558443103175523385358),(728,14315123807345938333762),(729,3547423),(730,14499591230488700059682),(731,12212194965348715659298),(732,2515266397298923009767857142906908),(733,14499591248083033849922),(734,3187043),(735,990912328437547147),(736,3186983),(739,3350823),(740,3186987),(743,175930249486368),(746,423364206314962958),(747,3547439),(748,2271877479334687806636249575604240),(750,3186995),(753,3350835),(754,12064621012759039246370),(756,1085492868750647503),(757,1026944424327389391),(758,1914056233065988110),(760,3547447),(761,3383611),(762,4243174508307478405146),(763,71032804635591001771688075),(764,1135020363647705166),(766,14315123789751940145186),(768,80273610948710),(772,8389402683),(773,51680200802321),(774,3547457),(775,3219787),(776,2028448957264014187361744988487686),(777,14647165200672710262850),(778,3285329),(779,986391685037965469),(780,14942313105852063088706),(781,15052993570294320398402),(782,3318099),(783,30226244894692669781499910),(784,80273610948722),(785,1837511533753065478),(786,9298244509316631060680),(787,8412728729038447321295),(788,9298244509316631068872),(790,3481935),(791,3514703),(794,1026919683100868776),(795,1085491220020134095),(797,119858445148206),(800,3383643),(801,3473502),(802,3514715),(803,12685041810),(804,175925820129309),(806,1589839395724034140),(807,34155954870293304623497241),(808,3514721),(809,2842718),(811,481935743771099215),(814,3383655),(815,3449191),(816,14942272563556993163270),(820,131953073455153),(821,131951059410991),(822,14020088508102268911676),(823,3481963),(824,1026944424931295389),(828,122408351372412926619615298),(829,33067857343278268256500813882572209388418291269666),(830,1085489020191482032),(835,132502963167313),(838,96218677321870),(840,259998541189180248672323338274),(843,1585320401054597152),(844,203417369329699),(848,282270278373146871828672757766),(849,8412728726288929980573),(851,563013181648896060),(852,11807055747636974190624),(855,51681073430560),(856,3383667),(857,3407966),(858,3440734),(859,1855615551587156000),(860,3506270),(861,8634058125577939419334),(865,9298240006267967611082),(896,175925820301344),(909,14905419600110645796898),(910,102816485294234),(912,80273610948662),(921,9298244509318241714380),(924,13208332681419164295238),(928,1135006073687965813),(930,98967590600758),(933,1139531114798727325),(934,1139540462862295197),(935,1085463728873414798),(936,1058449279075868826),(937,96218677100678),(938,8892357580805170086086),(1016,120410080764051),(1017,95667176218673),(1019,196819561537571),(1020,125359158403281),(1021,8634058125027780444298),(1022,1612398074985767010),(1024,3383583),(1025,1445707159580131350),(1026,1026944424931451097),(1027,123152886472800),(1029,8855364950236446031904),(1030,1288079525166710806),(1031,9298244509318241714379),(1032,29058531360),(1033,3449209),(1034,25300533280),(1036,175929444007953),(1037,1008908577555570715),(1038,102815746965650),(1039,3383390),(1040,11142297321521912561678),(1041,7785398360),(1042,563003285842821152),(1043,9298240005716868702286),(1044,436900846807679008),(1046,1080943082252017745),(1047,3481959),(1048,4243233078744483151910),(1049,6980091992),(1050,27649802344),(1053,1026942225639629000),(1055,508963389050585136),(1056,1058448728514674830),(1057,11142297321521979711530),(1058,1711436585595797564),(1059,175929444130848),(1060,423388396711575574),(1061,3948013091778682159121),(1062,120960977551507),(1063,11806898077660827050016),(1064,1288079525166710798),(1065,1288082825849298958),(1066,114363102478537),(1067,11142887295272188502030),(1068,15033565217),(1069,27649245216),(1070,28411527860067136100843534),(1071,1288082823433101326),(1072,120410617782426),(1073,4243021385370123370522),(1074,1139543212648366288),(1075,1139543212648317130),(1076,1085491219751624864),(1078,1085491219751575712),(1079,3449143),(1080,563013731270230048),(1081,442401),(1082,1080963428250878096),(1083,15089999657227509891106),(1084,1058470170803527855),(1085,1139543212648317098),(1086,2028448957264014187371642338213922),(1087,1085497267870892232),(1088,9335079445721628926112),(1089,1139536065151606984),(1090,1139531116141191322),(1091,3481903),(1094,3383607),(1095,2629943),(1098,16980418780),(1100,2547999),(1101,3800452647788931833870),(1102,1139536064883155144),(1103,3416445),(1104,16980418748),(1105,1058448728581857446),(1106,1062978718233223343),(1107,3416411),(1108,1103507267595632840),(1109,1013430876330262673),(1112,138548934582331),(1113,102265051299901),(1114,1085496717980852429),(1115,125359426838732),(1116,8634085096041432768608),(1118,1026944424931451080),(1119,8892389116998885998797),(1120,1008926173768187931),(1121,1914089222441812010),(1122,132506990280872),(1123,51679194169358),(1124,132505715417264),(1125,3481969),(1126,103366643630131),(1128,1558314196654506013),(1129,94905289007684416478355482),(1130,76171182131347188388020378),(1131,118760544583763),(1132,123709823721632),(1133,3449203),(1134,13208332681418425950255),(1135,103366643843242),(1136,8634058125027579117706),(1138,37783212016548400826384464),(1139,114363101986951),(1140,8634062630277010899082),(1141,1026919682631098536),(1144,9335137998015148269772),(1145,936862533691826311),(1146,113813010628743),(1148,522480785271013458),(1149,138554571997272),(1150,1135037413930401964),(1152,227),(1154,1139544861244612796),(1155,79168461463567),(1156,932341891634348177),(1157,2028404384168011861222355525255174),(1158,2170465435547780508135207559380998),(1159,8892375592454631850127),(1160,206715904262229),(1161,68727195025496),(1162,206715971444761),(1163,1666400589322010674),(1164,3416435),(1165,8633913992245169733770),(1166,436900847076180000),(1167,129207784136843),(1168,16443449524),(1169,423388948615282714),(1170,1058448728581857422),(1171,1139544862318485724),(1172,1711436585663037499),(1173,13651108582383788974135),(1174,13651108586233153658962),(1175,9335079442422691348680),(1176,563003285842837578),(1177,15637733510),(1178,175930249314333),(1179,8855450584058294812829),(1180,13356005721448725102666),(1181,1932094270068727822),(1182,12765628834750780792861),(1183,76171219020335037466517712),(1184,134702725243050),(1185,10551960980964577091606),(1186,12765709902292852490266),(1187,114363102093451),(1188,9335079442422691332250),(1189,16443138194),(1190,132506990272685),(1191,13577312604388730871887),(1192,43433863675926),(1193,51679194202134),(1194,423371354281426970),(1195,123151745212439),(1196,563003285842886688),(1197,896344759033901351275193958474),(1199,563013732344250460),(1200,423370803921633306),(1201,51680737902614),(1202,98416425255046),(1203,1950088878576943126),(1205,130307229155533),(1206,1612350795918622790),(1207,11585037213481465954351),(1208,1558296054712582203),(1209,8412728726285708402833),(1210,8412701699742960402574),(1211,436900847076114464),(1212,8707921672962785788108),(1215,423381797829787665),(1216,1288072926284955665),(1217,12765709907790410670109),(1218,1139543212648267957),(1219,6308626464),(1220,1085491220019650705),(1221,123708816728209),(1222,123616539322239865447612450),(1223,175928370495513),(1224,102816082509963),(1225,103366642786331),(1227,139104060408020),(1228,132505111232621),(1229,1139544860908806301),(1230,117269494126185788209430562),(1231,10551960978765352484889),(1234,123151745032221),(1235,1135039063399309484),(1236,792729753094414482),(1237,1062978719844114637),(1238,7383693401798483610300883088785451),(1239,76473450479738995181469900),(1240,517249969260297448407461202620828797698114),(1241,1026944424931434653),(1242,34458075586179676921987090),(1243,71032730817082911062605962),(1244,132505044336841),(1245,1693476612979171424),(1246,2089335797133173826439968242941962),(1247,114363102224523),(1248,9335115471769533120691),(1250,1878064824006098994),(1251,423364756406353958),(1252,15089945614031377539106),(1253,1612345298024587305),(1254,109415461452963107158966287),(1255,8634058125577939419337),(1256,131951865233441),(1257,1396179110363324454),(1258,29922832695026112912244742),(1260,9298244509316563935374),(1261,68917073748281311054004381),(1262,13651113095330943262770),(1263,129207784546474),(1264,1085491219280551951),(1266,13651725653608265285682),(1267,1135030261869445181),(1268,927843788289327131),(1269,1085496717980688557),(1270,623989789920938291659305222299),(1271,12322934001327489499150),(1272,163425616307353245215308726278),(1273,98967590600818),(1274,846779546095444138),(1275,139104060145844),(1276,231454983200871),(1278,9298244509318241452204),(1279,986399381686542483),(1280,139104395583661),(1281,8892375604000980631728),(1282,981886983817609243),(1283,1139543212648366256),(1284,12322906976431257542726),(1285,827014676003563426205791600654),(1286,6899847980176555196550),(1287,63229100056630),(1288,1026944424327389329),(1289,96768768532615),(1290,12987016787981905813536),(1291,1657386792527913007),(1292,8892357587952868196564),(1293,1139544862318485692),(1294,1067478468093370536),(1295,990912328639144093),(1296,4243233078744483184682),(1297,1058466322915647630),(1298,792729752825061391),(1299,626471413208890032881357258924),(1300,128104850071694),(1301,846779546430816403),(1302,6936818041062713122950),(1303,1080977166776803382),(1304,113253321924623),(1305,9335137989217175961781),(1306,13356040359),(1307,1080994218401956011),(1308,13208386729564038815782),(1309,15637995687),(1310,76169927396920719559073873),(1311,8855139796093801996316),(1312,59485062437019639940388342522091995207),(1313,16175112368),(1314,7651336297),(1315,128650444619881),(1316,13355924648408021327914),(1317,117111814414470),(1318,1058449279075877039),(1319,981870491076845706),(1321,124806650757288),(1322,138554572185712),(1323,950362888018804883),(1324,206715971575911),(1325,990912328102273181),(1326,76473450448211049077776560),(1327,120410617364555),(1328,1085495068646301872),(1329,8080516174183870578843),(1330,1396179110363324438),(1331,119857236893723),(1332,86446239585475346231984142),(1333,981847947866824794),(1334,8265123242997524987979),(1335,837755298705260571),(1336,6845554711),(1337,98967590600806),(1338,10551960980966120595481),(1339,15033172001),(1340,21475328025),(1341,1053900590612340775),(1342,747805852612901954708832616486),(1343,123315045737123898500644930),(1344,10847144907794660253719),(1345,8670956117324985655441),(1346,932341891634380939),(1347,1058466873409659027),(1348,1085487920612253835),(1349,2028404386283927211470834052063238),(1350,1085497267669303441),(1351,96768768655375),(1352,792729753093464079),(1353,14351864157160289263626),(1354,15637733519),(1355,8412728728488490205391),(1356,10884029392041627942946),(1357,1139543212648267893),(1358,9335079445721628868768),(1359,14942159963120948363279),(1360,1139543212648169648),(1361,508958438966288416),(1362,936862535235256395),(1363,10551947481162623344672),(1364,8892380107599735521449),(1365,9335133493863080362101),(1367,932356183070220359),(1368,175924612169745),(1369,1825612478804273427330400673480719),(1370,932341341542989959),(1371,9298140877039728304144),(1372,1135039057962598461),(1373,1080983767806246939),(1374,13466420430076284846086),(1375,3579091738697572548634),(1376,2535548817784198423396314847182882),(1377,102260688732187),(1378,8855491110951476633678),(1380,594245071879327059109264850984),(1381,37783212016547851070570576),(1382,12765628837499559862301),(1383,856725236208822016331158773818),(1384,108203104088588605979025455),(1385,1693485413769838650),(1387,86447494243346117275418638),(1388,927843781712404495),(1389,1135026965348057115),(1390,4169401061505166336032),(1391,106393072833217414673694752),(1392,138546787393625),(1393,927820695726727249),(1394,1135039055009661016),(1395,86446239585475346231984150),(1396,4612208498113751269468),(1397,8670987639219748421766),(1398,8634085101539662078048),(1399,8892357587952935330001),(1400,289712729499793042214287368198),(1401,9298212923639857995875),(1402,109411771653780155100643355),(1403,1414163272303001629),(1404,8633913992243559088167),(1405,1612398075589746786),(1406,623994324019996159026714984582),(1407,76171182131347190535807123),(1408,76472970792327787375550618),(1409,1548385),(1410,1139531116342124698),(1411,1441184319774482464),(1412,8043721780623295242378),(1413,109412029908202684592807978),(1414,1085481321395208337),(1415,14631419999),(1416,8670996655768945770638),(1419,14630568031),(1420,138553095848031),(1421,15369715807),(1423,131956025983071),(1424,14630666335),(1426,128657491050591),(1432,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521993,get4 s2521993 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521993 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49c58c85411595 0x45c1bc8395090a 0x2c940828b1f096a 0x2c3c01a842b0046) (w 0x10c58b8b211636 0x45e02684dc820b 0x2c6426f854105dd 0xd4215888310fe)) (q (w 0x22dc43481230742 0x2c3c58d8901116a 0x8b208cc0430046 0xa2c26a81b70376) (w 0x5244388299065a 0x27b423385410212 0xe8401a842b1632 0x2c6c45b88690246))) (q (q (w 0x2c3c4dc82d10046 0x2242c341278086 0x49c550887b03ea 0x46416882e706ea) (w 0xe8445a88b710d2 0x2c8458d8b0f0046 0x1c22044c0431202 0x8fc13e829d01d2)) (q (w 0x208425384ae8233 0xcb40dd863b02fe 0x137c26c81a10232 0x197444f88450aba) (w 0x1a4c34a85d70b1e 0x20ec35185530d3e 0x220c58c86c30a82 0x2c3c01a842b0046)))) (q (q (q (w 0x2c7c25a80cf1636 0x6ec33441198086 0x183419682c111aa 0x154c34f88710532) (w 0x119c4f685410292 0xb3c01a842b1632 0x102c246812305a2 0x211a093c0430046)) (q (w 0x2fc46b41b78c1a 0x33c11f8a650a76 0x159402641c18086 0xcb4026c1bb09b2) (w 0x1ac40db863b0382 0x154c34f86930be2 0x117c25a80431642 0x211a0e0c0350046))) (q (q (w 0x274c0ebc88d0c06 0x10c58f80cf02fe 0x117c0a5422d8246 0x2c7c25a8127006a) (w 0x1234116863b00f6 0xb9c1ba80230816 0x2c5c08280890232 0x10c5878b211202)) (q (w 0x98a0a5c043065a 0x198c256853103ae 0x2c7c067817f036e 0x18ea0dbc1230086) (w 0x7040a581b7009a 0xdbc091812708be 0x46420582e7091a 0x2c8458780350046))))) (q (q (q (q (w 0x22458f84b51202 0x1360218b17020a 0xcb40bf81bb0c75 0x1a7c2f88a6504ce) (w 0xfe426c80bf0aa6 0x1504472836909be 0x22041f18b190d86 0xde424284810bd6)) (q (w 0x22458f84b5009a 0x2c844808b17020a 0x2c3c01a842b0046 0x8e02180cf1636) (w 0x120a01ac17f04c5 0x1f7a021c409112a 0x2bf201ac76f006a 0x19b2026c15d02c6))) (q (q (w 0xd43ab4089854e 0x1c0c469875c806b 0xe1c3b740cf8eda 0x4660dc8752820b) (w 0x11ba093c023103d 0x31c37e414b8ca6 0x8c074841482c7 0x70601186b8836f)) (q (w 0x4dc3cd41d78ca2 0xa7609b87c0845b 0x1c22177c0230ca5 0x4bc36f43118252) (w 0xcae011891c862b 0x8c53c80c71005 0x8c0bf85d4865b 0xd5609b87aa866b)))) (q (q (q (w 0x1f021a9c3530cf9 0x52e011879b0296 0xd66099812f0d79 0x25da1b8c17b04cd) (w 0x4a418a43878046 0xe6e57687c2862b 0x1c2a1d6caa70f55 0x29da095c12b134a)) (q (w 0x13d418543d7826e 0xfbe205888287c7 0x101636a817f0d89 0x3c407681591351) (w 0x106e01185aa882b 0x133a223c2250311 0x11663d487a3158a 0x5621cdc39b0f8d))) (q (q (w 0xa444fa44678372 0x1be2238c2bd040a 0x5fc3b74473818e 0x95415444818fbe) (w 0x124e01186b48907 0xb02253c023130d 0x8c405447188e2 0x132e0118922898b)) (q (w 0x228427a846510fd 0x99c1028a9089ab 0x16cc2f882c1023e 0x46a27dc0230c1a) (w 0x8c08f411b8046 0x11ee011847a823f 0x48208ec0230239 0x8c20b41218046)))))) (q (q (q (q (q (w 0x104e0118412882f 0x106223ec02308f9 0x8c1b244198046 0xd9e011836686cb) (w 0x231a1b1c02306c5 0x8c48945058046 0x15de01189428acf 0x258a2c3c0230c9d)) (q (w 0x8c41145898046 0x15ce01185728b23 0x190a2d5c0230d65 0x8c4b045ad8046) (w 0x174e01189528ba3 0x72a02dc02300b5 0x8c41441cb8046 0x179e01188308bab))) (q (q (w 0x267a2ffc02311f1 0x8c505462b8046 0x18ee011895e8c73 0x1a9a321c02314d1) (w 0x8c23b464f8046 0x194e0118a7488ef 0x288232ec0230d5d 0x8c4e346638046)) (q (w 0x19a6011889a8ccb 0x2afa2d1c0230b45 0x8c4aa46738046 0x182e011860a8cfb) (w 0x2b7a340c02312fd 0x8c1d846838046 0x8a601182288763 0x17d2342c0231545)))) (q (q (q (w 0x8c23f45f58046 0x1a26011885c88ff 0x2b92345c02311f5 0x8c574468f8046) (w 0x1a6e0118ae68d2b 0x9b234fc0231065 0x8c56e426d8046 0xeee01183ba8d4f)) (q (w 0x2122355c023107d 0x8c1d346af8046 0xe9e49d81c08047 0x11da358c2010395) (w 0xa40c640df81be 0x2a540ff46b383fe 0x203453746b583f6 0x17c08f46b98236))) (q (q (w 0x45e0dd81168d87 0xc3c246c3e70919 0x1c9e20186fa8d97 0x1cb61bd842f08f9) (w 0x1cf63f782a70e2d 0x4723a4c21d0db5 0x294308475781b6 0x26430840a587a6)) (q (w 0x15b43f743d387ba 0x10ac14884df0ab6 0x34404c811a87bb 0x22c08740998182) (w 0x43e2d985728117 0x227c2d541218242 0x1d6e30685728c23 0x1a323e5c12f0df5))))) (q (q (q (q (w 0x1f860e587db8376 0x19723fac1a70ba1 0xd3458447ff8522 0x2ad403e815a9007) (w 0x3dc05788e882b7 0x136427c88d49013 0x202e11281ca89f3 0xce240bcabd09e5)) (q (w 0x7bc0e54339869e 0x20862d9811c903f 0xc5c06a83650c62 0x2c00381568c63) (w 0x55e35981fa8017 0x1e12359c2870f09 0x80c0e54823847e 0x6ac0d288169053))) (q (q (w 0x116e22d84bc902f 0x20ae22f81490911 0x220a418c86d1539 0x2522419c4490a5a) (w 0xd92211c4230c62 0x10ac316848706f2 0xc7408e841b0b5e 0x16be02e811c8837)) (q (w 0x215c3c086690eb9 0x20de3ad82bc8c63 0x20e63bd86490e15 0x1de241dc291106d) (w 0xcb234dc69b0d72 0x1ae63b286ef1182 0x25e241ec4f508c9 0xcb21a6c4d7069a)))) (q (q (q (w 0x49c33f432d825e 0x18442af483f8a3e 0x21264e285aa8c23 0x215e0a8815509a5) (w 0x16b242ec0dd0c55 0xe9429448698c5a 0x162e2c585ac90d7 0x16b2438c43108f5)) (q (w 0x138430848818cde 0x77c0ee8a4c8c23 0x22261488aaa83bf 0x92a445c82f0b59) (w 0xe4423e4891816a 0x93c04f857e8723 0x17c415e826304ce 0x15cc10d82170c1a))) (q (q (w 0x93c2bf4893894e 0x225e0dd84708aff 0x15a2410c0551041 0x21ea44dc2ad1282) (w 0x1a1c34f48ad8376 0x65418046878baa 0x22be10284a68603 0x162a41ac1271069)) (q (w 0x32c06b458b863a 0x24d206bc11d023e 0x43c08e475b8eb6 0x23060bf86649177) (w 0xd42463c31d0831 0x15408e48cf87e6 0xe041be861a91a7 0xe740fa837486fb))))))) (q (q (q (q (q (q (w 0x18da1c0c2e707c6 0x11041c3439d916e 0x734129890a91ab 0x26406881930026) (w 0x26608f80d30582 0x22920c9c5410c75 0x102c021425389ea 0x229609486488087)) (q (w 0x238e07680f1001d 0x134a04cc0990579 0x25c438248819102 0xc4442748e58e12) (w 0x37420b43118ef2 0x1834453831111ca 0x1e12188c5730b56 0x15ca427c7b501d2))) (q (q (w 0x24642d548e592ce 0x23be2a0892891db 0x140e0b385031189 0xfa247bc23f0ba1) (w 0x15f2447ca65111e 0x45454982790526 0x15cc2c782330b12 0x64458382628467)) (q (w 0x17de19785f691f3 0xed247dc0c70ee1 0x67443243b5926e 0x4bc114419d9542) (w 0x126024880291ff 0xf9a045c08d0115 0x88431a43e78ff2 0x240e09b87be9007)))) (q (q (q (w 0x1eca45cc8b90f7d 0x2ae415f490b93ba 0x247609b87bc9227 0x1362491c2b10629) (w 0x43c42849298376 0xe8c3cf82da821f 0xc447043af875e 0x24de03d837490a3)) (q (w 0x1faa49dc3a10941 0xa0453149418762 0xabe0b682ae9287 0x28624a9caa91405) (w 0x14224aac449116e 0xdda284ca37055e 0x257603f82ed0652 0x252616883c91291))) (q (q (w 0x72a4afc4a31439 0xac430b4847908e 0x22fe16a88be8c2f 0x12f21d4c3a9075d) (w 0x2440443af88a2 0x77e0ef892888a3 0x25221f3ca4307cd 0x128449f44bd85b2)) (q (w 0x21fe250887e9013 0xc32232c8a108c9 0x5440d7430d8742 0xc0624c8300835f) (w 0x292283c5090a0d 0xb441da40a58592 0x14260a88816876b 0xed2211c89d0845))))) (q (q (q (q (w 0x6ec27c43b585aa 0x62603f818889f3 0x205e01c80190d41 0x255244ec205151d) (w 0x76446248a18792 0x175451e832a83b3 0x24fe12e8634918b 0xd3429481d50a49)) (q (w 0x1dda0eac9df09ee 0x231a27bc79901d2 0x281408e48c781d2 0x2404146438c86) (w 0xe141c34949800a 0xf444da4135826a 0x25564dd87c287a3 0xd920eac1d5135d))) (q (q (w 0x1e22182c4cd060a 0x22c64588705054e 0x200a180c6910601 0x56c1014803844a) (w 0x135c4af84dc82b7 0x114e198845292bf 0x17524b0c3a1137d 0x8fc3f741438286)) (q (w 0x9ee13d827d0532 0x29fa04cc0390131 0x258e23d869706fe 0xed650883b30769) (w 0x117c41588d91151 0x22dc1d183b49153 0x4921dac98b09b6 0xc741b2412588be)))) (q (q (q (w 0x259e270851891b3 0x25a622f870f1105 0x211a4bbca671409 0x1c1a423c6f9112e) (w 0x69c33e497b852e 0x25fe561876292fb 0x72a4c3ca290395 0x22fc45b4995949a)) (q (w 0x267e52084aa917f 0xd061a083490999 0xd263c1848f0f01 0x210a4d0ca0f0ed9) (w 0xbec1e949a3834e 0x26a648084dc934b 0x26ba4dac5cd0361 0x50a4d5c4f51356))) (q (q (w 0x12cc3fe4143870a 0x1ff627087e2870b 0x129a4ddc7cb094d 0x16dc19241338266) (w 0x74624d834503a2 0x256a192c20f1021 0x16de3e187c11172 0x256e3f182a70e21)) (q (w 0x1be249fc895127d 0x1f408c49bf8776 0x9643a841198006 0x5a443a425989fe) (w 0x1a4c52c871090eb 0x14324e1c541024e 0xde422641df83be 0x5545248734889b)))))) (q (q (q (q (q (w 0x76435a450d82a2 0x46c02c80e083b3 0x5241da49c5823e 0x5440aa84ce876b) (w 0xfac0288a26938f 0x122c4c58a111152 0x7ec0e5405188be 0xfae0a4874883f7)) (q (w 0x77a380c7011515 0x17dc4db41df8376 0x141433789cc8e93 0xec43ac48a98b5a) (w 0xbe4180498b828a 0x1a7c12a81cd07b6 0xd1c41b84a70b22 0x1cec0eb847b0d2e))) (q (q (w 0x262c20181450f2e 0x115452d41458df6 0x504136875883af 0x1c5a0a0c6fb0db6) (w 0x122a180c1490eb6 0x1f5c36543db891a 0x1fbc18081450f8a 0xecc4dd82051542)) (q (w 0x1bec0a287c5025e 0x4bc3ac89410282 0xa7c41b41418df6 0x1c5c06c85750bfa) (w 0x47406080c5076a 0x1f5c03789511022 0x1f5419286db0b66 0x4bc2b9873b0f2e)))) (q (q (q (w 0x1d6437d81450f8a 0x14140f288a881b3 0x81443584df11f6 0xe8c1d884a70fd6) (w 0xc9436d80d90f4e 0x4bc0a087e70ae6 0x1d6437d81450f8a 0x174c050841881b3)) (q (w 0x5060e0864501c6 0x8a0a2c4030775 0x117c415830187f6 0x22cc36d81450f8a) (w 0x3641608897043a 0x1bec09386030f96 0x264406c41458fd6 0xe8e08c80d8864b))) (q (q (w 0xafa199c3330509 0x28541c1851d07ba 0x1d3c03987eb040a 0x180c325867f00aa) (w 0x1a0409385050db6 0x2fc3e583a30f4e 0xcca1d1c0d90372 0x80c102802d12ca)) (q (w 0x180c06a805503fe 0x36409385d30a0a 0xf4449841ff817e 0xdcc454831709ce) (w 0x141402a87e70faa 0x256441282f706f2 0x195a199c7cb0f6e 0xccc3d3872d07a2))))) (q (q (q (q (w 0x20944ac843105ee 0x192c3f387d50f6e 0xe4a199c7cb024e 0x16ec2c1863300b2) (w 0xbdc27383d90c36 0xe1c26885610cda 0x10ac18b82910656 0x9ac1ad8975145a)) (q (w 0x1e5c39d833308a2 0x1f9c06c87d70faa 0x2ac04b81ff0342 0x1a941d18621015e) (w 0x1542d6866f024e 0x2fc2e985050072 0x145426840598f96 0x10ac18b87eb070e))) (q (q (w 0x1edc135842914ba 0x197438b820501ba 0x1fbc51682910562 0x16b42e9866f00b2) (w 0x1f5c31080ab015e 0x6843f380bf01b2 0x1663e583a303fe 0x2b8c50a82270fd5)) (q (w 0xe1c1bc88f30f4e 0x49c32587cb01b2 0x134426f86a88667 0xccc2158427062e) (w 0x174c301866f01aa 0x1f9c05f81270b5a 0x1f2c1d181ff0342 0x36402c8a13040a)))) (q (q (q (w 0xdfc16f8a0887a3 0x196444085b102e6 0x10b420887a70aea 0x2384071842f0cc2) (w 0x1f543cb873b0f6e 0x5ce0e0862f0fce 0xc5c268855b0cb9 0x5cc1e884270fde)) (q (w 0x19bc06a80390856 0x16b42e985050666 0xbc0138a13040a 0x2fc06c80590022) (w 0xe8c0ff81a10fce 0x9c42040118f96 0x2ac27f402f805a 0xbe017862112ca))) (q (q (w 0x4606c83a30022 0xc94017c02f01b1 0x164480891e80b3 0x1f2c2e9402f805e) (w 0x1e9a02cc0d5017e 0x1cc54286db0d86 0x1dc2039c0d90372 0x5d405f823104d2)) (q (w 0x5cc3ff828482e7 0x81428280550406 0x15cc2c685f100e6 0x3640dc80bf0382) (w 0x283202cc7cb00b2 0x1ce02c86210156 0x87a0b9c85d0df5 0x1384274865d031e)))))))) (q (q (q (q (q (q (q (w 0xac415587ef13e6 0x198406e85db0e2e 0x1414340811b00d6 0x3640f087970e76) (w 0x162c0e0858d0522 0x1f2c3d384510f6e 0x68401787e7017e 0x36451680730366)) (q (w 0x7fe02c86210156 0x1fac2708af50cd9 0x1974514820514c2 0xac415587ef13e6) (w 0x36414880dd0e2e 0x16b433781270d4a 0xc1c39987ea843f 0x22f43f783750cda))) (q (q (w 0x218421584490c4e 0x15410f87b7084a 0x163435285050236 0x1f2c3eb81c1024e) (w 0x2bc01787e7017e 0xa4403981b30342 0x16431080ab145a 0x3640ff80110f8a)) (q (w 0x47c40b811a8023 0x22bc509402f8f2e 0x463e5801101b2 0x235202cc205057d) (w 0xf8c41e40738706 0xc2c23285288157 0x1f5c1f58050815f 0x6cc15740518a1e)))) (q (q (q (w 0x31c017826483ff 0xa5c14f87711126 0x1b6c02886fb0e2e 0x70410e886f0b1a) (w 0x1cec0a284a70926 0xbe148850f0faa 0x2382028c42b0045 0x1752027c377009e)) (q (w 0x1e1a10fc7cb0e4e 0x1f2c06c889707d2 0xc9643b8836850b 0xeec259852b0fd5) (w 0x204c3e587270aae 0x81410f83790926 0x95443e421f9376 0x154c0e682f707fa))) (q (q (w 0x124c40982bd0d3e 0xcaa17bc1270c06 0x57c33c861907fa 0x2ac410a838f0716) (w 0xcce09386030b9e 0x8061008a3b06e9 0xdda055c0ab1541 0xe3e19782ed00fe)) (q (w 0x243a100c2010a55 0x249443c80291266 0x21b433840299146 0x20dc13985888747) (w 0x19c439e42738ba6 0x87c3e287d71106 0x1f2c244883707a3 0x259a1ecc21f0f8a))))) (q (q (q (q (w 0x1faa1eec379148a 0xf643fc83dd061e 0x1f9c10f87c50fae 0xc3a1ecc1270cfe) (w 0xf7610f87c50fae 0x10461fd8a450d3d 0x114636d821d1375 0x12241ee84110fd5)) (q (w 0x1f5c1ec87ef1106 0x1faa1ecc21f0f8a 0xa444c943dd88a2 0x194c53c85890f0e) (w 0x1c5c37d80c70c56 0x180c10f87c50292 0x10462b985b3024e 0x31c3e586810f4d))) (q (q (w 0x1b6c1ee83a10df6 0x87c3e283d90822 0x158c02c899887b3 0x10ac44183d10fde) (w 0x87c3e287cb0fae 0x121c1fd86b680b3 0x49c30186a500b2 0x87c3e283d90f96)) (q (w 0x7042c6817280b3 0x1a8c45e87170f6e 0x87c3e287d7090e 0x1a94044417387b2) (w 0x19c43f78717024e 0x1f143eb842b1106 0x1643f587e7043e 0x18ac04c811e8113)))) (q (q (q (w 0xfac38b86fb018e 0x26ec301859d0b66 0x22424581270ae6 0x1e5c39d817307f6) (w 0x87c3e287cb0faa 0x16602c87eb07b2 0x1fbc49a83b50e2d 0x1f2c3eb8837005e)) (q (w 0x49c301821f0f8a 0x1b6c10e84a6805f 0xf32017c7cb005e 0xfe4224841d14ae) (w 0x232400883071432 0x81414888b30a56 0x8f43e584a7106e 0x164168802f0fd6))) (q (q (w 0x463eb821f0f8a 0x4422f840b090d 0xb4401787eb047a 0x1f5c10f87c500b2) (w 0x8140ec84c68023 0x4439984c3094e 0x1f5c01787eb047a 0x87c3e287cb01b2)) (q (w 0x4602c82d1059e 0xc1c50c83751065 0x21ec432830903ea 0x512017c2d11542) (w 0xa4410287ef0156 0x180c41b84a7050a 0x443e587d7024e 0x16629086b48023)))))) (q (q (q (q (q (w 0x21fa008c0110ee1 0x9d2044c2cf0a02 0x11541de8427062e 0xf0429e4099960a) (w 0x19dc2ba86130476 0x144c27984790cea 0xf400d81cf032a 0x28e40f8866505ea)) (q (w 0x16b441785730bae 0x22041a285ab1232 0x150430840d9891e 0x5ce1fd869e828b) (w 0x73e37a86f9096a 0x10240e7823d072d 0xfec2c841cf8de6 0x87e2a0801083b3))) (q (q (w 0x73e0e786fd03b2 0x21b41858123115d 0x137c15386df0ce2 0x1bcc215855d0ac2) (w 0x3aa11dc6fd039e 0xd9446c809d0642 0x3fc02f89810d02 0x15cc2d986e90dc2)) (q (w 0xa1609185ad0c5a 0x16c14289350dbd 0x1bac1bc83b30d7a 0x122431b84870246) (w 0x1834352862d0476 0x73c2b981270b5a 0x1bd437b821f04de 0x148c4fa405b8dfa)))) (q (q (q (w 0x157c2158291090e 0x49c26f86a50c76 0x240400889290a82 0x8ee37e81cf0376) (w 0xd940d083171351 0xecc35e8061066a 0xc3424386eb06f2 0x16b431681cf0de6)) (q (w 0x2bbc1d0834c80c3 0x68442182050a52 0x10ac2ae84df09b2 0x49c2eb86a500c2) (w 0x1bf437989010ae6 0x87c11d86e30dca 0x16e37a805b0dfa 0x1584091842b061d))) (q (q (w 0x1a94379829907d2 0x1bf42b981270c1a 0x1bf410f805b0dce 0x1864348a0880b7) (w 0x1bdc11dc2ef1279 0x220c21586eb0a5a 0x117c36f84490dda 0x16c37981cf1432)) (q (w 0x1b8c06e8688850b 0xbc02a81a1040a 0xdd427a84d907c6 0x1b7c14282e706a2) (w 0x220c224845f0dda 0x20c4091823d1432 0x24040e786f300b6 0x1b7c3a686e6805f))))) (q (q (q (q (w 0xc1406e80e909be 0x1bdc247831d0836 0x20c409186ed135e 0xb5448080110de6) (w 0x1af402f86f506f2 0x18dc37584870766 0x73c02d802f08ae 0xa141e48422850b)) (q (w 0x1bcc418812300be 0x18dc375837905a2 0x115c24383b30d7a 0xbe0e7805b005e) (w 0x16e372823f0021 0x1b7c37e819f14b1 0xa4414b82990d26 0xafa0cfc5f5024e))) (q (q (w 0x18fc14889231392 0xbcc0ff84070126 0x123c56884ab0396 0x11d437886e10dee) (w 0x16b4417847f096a 0x151429f85730c1a 0x29642a086fd0a86 0x1bd437284931026)) (q (w 0xa16008802f0df2 0xc5424483b50249 0x1bf414288470246 0x204c3068a590a82) (w 0x73c37984930ae6 0xbc37c86f50022 0x20dc25f86fc824b 0x4441f48a590dda)))) (q (q (q (w 0x1624301869301d2 0x1b9c02d8127033e 0x1b9400886f5024a 0x16c2017c02f0df2) (w 0x1d8202dc42d085e 0xc3a088c6c500be 0xba092c83107de 0x1124212402f818e)) (q (w 0x73e1d08372833f 0x8e614d823904f1 0x25aa13cc0bf07f1 0x1ce40304285919e) (w 0x27c42e582e10c26 0x197c18e8881035a 0x1bc45d40618926 0xa6e52387e4835b))) (q (q (w 0xb3e3c2896d0f01 0x23dc11f81e911c9 0xbbe3f9881e85ab 0x154a179ca6d0b6d) (w 0x123c46142f58a82 0x1e843d183058b5a 0x162c53584ce860f 0x28e2184c5ad0cde)) (q (w 0x2b443ae430f896a 0xe221a6c7830f02 0x10ac1954389871a 0x1dec3538776872f) (w 0x8fc3fa43c18f0a 0xf6620e83f887a3 0xe5a1eec8970395 0x1da41f7876507f6))))))) (q (q (q (q (q (q (w 0x1da41f78765027a 0x1dcc153864e827b 0x4f6381842b027a 0x1dca153c3fb0acd) (w 0xfec09482a70046 0x1dba094c13d0e06 0x117c180413d8d4e 0x1da41da86c5025a)) (q (w 0x1b9409482a70ee6 0xa544c684a68603 0x150c2a288370c36 0xfae0a48972872f) (w 0xfa21f7c7690769 0xa6441b440790e6 0x102e4ed84888813 0x19fc3b481050ec2))) (q (q (w 0x4163b78127096a 0xc0408283ef0d89 0x206436241058ed6 0x49c30181050292) (w 0x1d8a082c76f10e6 0x35416f84bd0632 0x18bc4c0836506ce 0x70406280c10b1a)) (q (w 0x1d8408883cf0a0a 0x121c31b8a1906f2 0x1da438f876708be 0x1b941f786c510e6) (w 0x101c18c80ea8823 0xd941b3804105be 0x121c50c8379079e 0x180c2c6862f1302)))) (q (q (q (w 0x49c0e080c50182 0x18dc3b081110a0a 0x1da43af871f0ece 0x3ae37286c510e6) (w 0x43c18cc8790eb9 0x21cc1ad805f0c72 0xd9c4dc876086cf 0xcda1b3c1c10c5e)) (q (w 0x25c43ae8751139e 0x18219bc763062e 0xd04266876109d2 0x1d443b689a11372) (w 0x104c3ae80e7077e 0x1d9c4b88141082e 0x19143b588730ebe 0x1d0c2d6866f0382))) (q (q (w 0x43c18c876c80c3 0x21cc3b08111063a 0xcdc1b380611372 0x70413686450e86) (w 0x1d8c362890110e6 0x112c24281070212 0x3ac215867108ba 0x3fc3b484110ee6)) (q (w 0x4141f7876b0602 0x1841d1848880c3 0x1861808769020a 0x3ae302889f0abd) (w 0x4aa030c0610021 0x48c0b781250566 0x22bc2814105892a 0x6cc0ab4105820a))))) (q (q (q (q (w 0x20542a9412582ce 0x59e102865c82af 0xace1328a8104c5 0xc663ae810f0ec5) (w 0xf5a16ac2d50241 0x7ba19bc31508be 0x2a4c2be8177041a 0xe5c24141778226)) (q (w 0x16440ca81cd05f2 0x1b94160898f0d3e 0x17544ac842f0c06 0xfec3b1832b024e) (w 0x21cc3af871f0ece 0xc043b2812901fe 0x1a7c17c833a841b 0x1d7c3b382a71222))) (q (q (w 0x124c409812901fe 0x1d9419585d5068e 0x103443983fb0602 0x3cc3904129841a) (w 0x28a4005420d81de 0x96c054824a854f 0x1d92054c289021a 0x4364398761027a)) (q (w 0x129a09ec4491129 0x290c1d9820506b2 0x204c52c87d310fe 0xb4c53987410926) (w 0x5c40b7816b0946 0xd9e4fc84928603 0x10ac169823b12d1 0xc0409e87af112a)))) (q (q (q (w 0x874369423b8f9e 0x1aec1bc83a90a3e 0x123c25a896d05ba 0x5bc0b5817114e6) (w 0x124c32f82d905ae 0x24ec3e985ad1196 0x4f43e7823b0f3e 0xcdc342423b8602)) (q (w 0x1f4c3bf89290396 0xc5c0d0893b01be 0x8ec4af84d912f2 0xb5c0b5849f02e2) (w 0x15a414882d312d2 0x225421584a3094a 0x44180813d0f5e 0x6840748476827b))) (q (q (w 0x5c44af84d9062e 0x15a4148816b093e 0x225421584a3094a 0x165211dc7af0efe) (w 0x5c0508323010a 0x20340db897110a6 0xd6c48e865d070e 0x4f43de878f0e5e)) (q (w 0x229c2b985b30522 0x1ebc11d87cf0b56 0xad422a842b0efe 0x12942b4816f02e2) (w 0x2160f088950946 0x2143cf831d12e1 0x8ec3e785ab114e 0x1154215877f0f5e)))))) (q (q (q (q (q (w 0x15a40b78171056a 0x21644a84a3094a 0x2140e580e912f9 0x11543d7823b0f9e) (w 0x5bc0b8877f056a 0x128c25285690522 0x4fc41d4085912a 0x12942b482b10e1e)) (q (w 0x21409e87bd0946 0x4fe2708304810b 0x5ac042874106cd 0x12843e9817102de) (w 0x5bc0b58a7306f2 0x100c379408582e2 0x5ae09e87bd0baa 0x5aa0b7c4bb0aa5))) (q (q (w 0x4f448e4085810a 0x10ac2b84085810a 0x5ae49481ca827b 0xe1a0b8c44b143d) (w 0xbc28241b78712 0xad61d887848477 0x11f2043c087090d 0xe1a169c6cf156e)) (q (w 0x17ac04342d78856 0x268a043c0850792 0x1efc3bd87c30426 0x175c3b287c10d9e) (w 0xcd2109c573070e 0x2141da42d9834e 0xb6e04282da8603 0x2da19bc0851105)))) (q (q (q (w 0x21445b40b7810a 0x8f6042823c872f 0x1a006c0850019 0x2144784007810a) (w 0xea604284608747 0x18d21dac08512e9 0x21449743ef810a 0x10460428a18880f)) (q (w 0x17a220dc0850c4d 0x2144754423810a 0x114604287548897 0x8aa22ec0851601) (w 0x214186422b810a 0x3ee04280fa861b 0x26ca230c0851179 0x2141d54475810a))) (q (q (w 0x2e042800a8757 0xe6223bc08509b5 0x2142fb4399810a 0x121604289528907) (w 0x22fa246c0851141 0x2142294495810a 0x127e042880288a7 0x752250c0851621)) (q (w 0x21454b41d5810a 0x129604287488947 0xfaa055c0850155 0x21420543eb810a) (w 0xe76042839c8817 0xa9a25fc0851009 0x26940694085810a 0x2aa153c34701a2))))) (q (q (q (q (w 0xb0415e82050522 0xea454d8156868f 0x2ac1f184b30522 0x24aa0abc4f50a4e) (w 0xb2647682c90596 0x4cc36443e38022 0x1642958205044e 0xf8c3ba81bb1252)) (q (w 0xb243ba43e39202 0x1e2c43483628593 0xb1449485230052 0xb241bc8901058e) (w 0x12c2014c01107c6 0xa43a3817f1116 0xa63c882cb058a 0x12ac1b1844d0999))) (q (q (w 0x16b432f862d0cde 0xb2c16382c50926 0xb2601487930f22 0x15cc30681470581) (w 0xe943648527040a 0x12cc29283a10f1a 0xb14249865f0956 0x16b433784cd09be)) (q (w 0x1e4401487930596 0xa6164878b058e 0xb14249865f12d9 0x1e4401487950596) (w 0xa5c57b40298ebe 0xb0444e811e828f 0x472162c60d0b66 0x28aa163c06501ce)))) (q (q (q (w 0x31c2e942ab8556 0x87409942c98dde 0x14f416e88d68267 0xdec23e42cb8956) (w 0x21043ed818c86c7 0xb6c1e48406831b 0x101e12e824a87c7 0x1f6c0ed871d0015)) (q (w 0xe9403c41db8376 0xb1616281ca80f3 0x1136218864d10e1 0x6de01482b9036d) (w 0x85c10d82a90866 0x4ee09d86488573 0x15d226dc3b10f49 0x19e014806d00ce))) (q (q (w 0x7c40d082710d65 0x27c12785fd00ce 0x99c13184a70462 0x1f4439b876f0902) (w 0x124c43784db0762 0x20dc14885ad110e 0x7c401f811c80cf 0x17f438d8a93153e)) (q (w 0xd4133809f049e 0x129c43788870b1a 0x124c2d681c1106e 0x1cdc3e881e10902) (w 0x154201ac0290ede 0x26ac4c2406d8972 0x6f60de887a84e3 0x16a240c25f132d))))))))) (q (q (q (q (q (q (q (q (w 0x16341bf82c71526 0xa40e085d50656 0x75613881d480b7 0x46a138c2250a55) (w 0x13ba1bfc2651132 0xd1401e81d30b02 0x40c2b180a1002e 0x227c08d88d1082e)) (q (w 0x181440086410b4e 0x74e01484370c06 0x1e142b9860d1149 0x3bc07b84378e2a) (w 0x130633384c081df 0x21bc3b7847304c9 0x1f0a239c2310926 0x5c64e8813702e2))) (q (q (w 0x223a26dc60307b9 0x4437c80c7025e 0xf2c58287ed0f0a 0x10de3b7843701de) (w 0x20dc21b83cb02e1 0x10dc07782890522 0x123c3f240ef88e6 0x4be097883a82e3)) (q (w 0x1e1442782990659 0xcb613681ca8533 0xe5421bc6810f49 0x4b41cb84750916) (w 0xe542058436872b 0x1b64096876f005e 0x2332096c3010df2 0xa640768589025e)))) (q (q (q (w 0x141a097c76f01de 0xac42b6875112d6 0xdfa14cc45f01da 0xe563c2884f047e) (w 0xa644cd82ab1241 0x1fb214cc0ed08be 0x182c0e58299025e 0x1be41ca81490db2)) (q (w 0x1dbc017812d0246 0x174a096c0ef0022 0x2744077812d1576 0x4b63b7802f025a) (w 0x2922097c02f0ba5 0x243214cc31d135a 0xa400042ab8052 0x102e01485808003))) (q (q (w 0xb9221bc0290b05 0xa419d42e58052 0xb3601482cc8677 0x16c2239c0290c31) (w 0xa430d44758052 0x13a601485ba8917 0x15e2277c0290ae9 0xa433044f38052)) (q (w 0x140e01485108a03 0x26f2288c02913e1 0xa434845218052 0x14b601486788a4b) (w 0x2a7a2a8c02914fd 0xa4549455b8052 0x38601480e08ac3 0x26c221fc029087d))))) (q (q (q (q (w 0xa435045638052 0x15e60148ab28aeb 0xf4a284c0290a11 0xa411943d38052) (w 0x35e01480d68467 0x16521bec02906f9 0xa41c445818052 0x160e01489628713)) (q (w 0x16a22c8c0290e01 0xa44e245958052 0xbde01482f68b4f 0xcca06cc02901b1) (w 0xa456043338052 0x5de01481768b53 0x1492014c029054d 0x1f400742a7854a))) (q (q (w 0x10e25f80428b63 0x1ae225fc4fd09f1 0x36c33e44f98256 0x16de19883b489fb) (w 0x1f4001804b0ea5 0xe03e8331076a 0x1f62db807506b1 0x16fc230841b10a9)) (q (w 0x207410945bb8662 0x24228836f06f2 0x120c1e4804700ea 0xcc4213842b1202) (w 0x72c2db807d0b76 0x101417742138006 0x1834335832d1226 0x1540e585730bae)))) (q (q (q (w 0xc03e85b700ea 0x18c4102835280eb 0x1d440e85730bae 0x1174173845305b6) (w 0x109c48084830426 0x15400181cb0012 0xf2419885b7008e 0x26a2004c3310852)) (q (w 0x11e004804b0662 0x1b5c20285e70da9 0x440e0858d0b5e 0xddc0e7813905ba) (w 0x3cc06a83311512 0x72c0238009008a 0x2dc3b9404b8006 0x11407980d5019e))) (q (q (w 0x2407c85730b1e 0x11600181cb008e 0x10dc25b86230bcd 0x1e04391834d02fe) (w 0x1bdc03ac3d10f0a 0x5c02280c9018e 0x174c2c6865f023a 0xd6c00881c10926)) (q (w 0xc0e580d5006e 0x2407c80470096 0x1f61208268808b 0x1e0c034817f00ea) (w 0x17c416a81210f02 0x2de249865f0ae6 0x1c4c104823902ed 0x18c439a87cd0f06)))))) (q (q (q (q (q (w 0x324065811300ea 0x175c2c7865f016e 0x274400885730926 0x11c025804510e6) (w 0xc0e5803706b6 0x2407c80f301aa 0xc5438aea8007 0x26426800302ba)) (q (w 0x244412084ef08e9 0x246c0e5404584ca 0x12e4458a38808f 0x95a03ac32109e1) (w 0xa4c2a380b9046e 0x170c27984e90b6a 0x30c37c40b7830a 0x1e14149857d09de))) (q (q (w 0xe5205cc7370fa2 0xec0d740c3818e 0x30e06186f8819f 0xbec009842f07a5) (w 0x34c068847b0d2e 0xe42f7859f0ca2 0x4c4114826506fe 0x39c0144039818e)) (q (w 0x217c23d86970026 0x163432880d30236 0x4e06381310b3e 0x39c217853308d1) (w 0x177427782cd048e 0xf7c05e85970b32 0x34417f80150136 0x56128813101a6)))) (q (q (q (w 0x10bc17c80450ae9 0x11ec34b80e70032 0x200432a811b10be 0x94400a859d0b42) (w 0x17bc48a855704ce 0x31c01c80130d3a 0x15f2009c4030262 0xcbc004401589de)) (q (w 0x36418240098056 0xae26f83048053 0x10da01cc8230edd 0x5c1e1848b0646) (w 0x174c2658673082e 0x70432280dd074e 0x26e01e8580808b 0xdec1b28343070d))) (q (q (w 0xaf205ec1c10c5e 0x332068c245049e 0xff423a40cd89e6 0x1634163856100b6) (w 0x6442ec40d38382 0x129c1318293052a 0x100c34f40d9857a 0x1c644e1871481bb)) (q (w 0xc54180835881e7 0x2c340e5411387ae 0x4c603d81ca8243 0x34a09cc2270395) (w 0x49c32586af0e5a 0x5de035850282bb 0x14fc2a0856b0fd1 0x12a424842098856))))) (q (q (q (q (w 0x10bc15483b713a6 0x1874239865b087e 0x1f72109c15f0b0a 0x8d413185390952) (w 0x154c0ca85a90426 0x1a4c3e687350412 0x17c42d58919024e 0xa441fe84010ae6)) (q (w 0x14ac3f24209839a 0x8142a984b30a2e 0x12b43ee421386f2 0x15cc2f882630a62) (w 0x89e2a784930cbe 0xbdc1c58a7b0bb1 0x15140db82270322 0x8241c382130a9e))) (q (q (w 0xff41608837039a 0x1a4c30187cd0e6a 0x6c2f34209824e 0x10444040198032) (w 0x6cc0e54213807e 0x146028832a8367 0x72a113c4710395 0x21e40e541db83b6)) (q (w 0x8de40d87aa8453 0x1752092c2210249 0x53c0f84221871a 0x2a64159423982a2) (w 0xe1c1ae8416848f 0x1d7423580d284a3 0x704328872d0efa 0x125c14c87cc81a7)))) (q (q (q (w 0x8fc06c42578cea 0x1dec1f487c68533 0x34e069877a859b 0x11d418e814109dd) (w 0x163416387670eda 0x158412b42d58382 0x10b423582d502ba 0x1434328872d04a2)) (q (w 0x47403585d3058e 0x1c0a128c1c10b1a 0x5241ed4257914a 0x4c37342d58766) (w 0x15cc30683468027 0x6440d5823285df 0x23dc4e980cb052a 0x1abc0878863094e))) (q (q (w 0x1ddc27b87a30ec2 0x15cc2f8879d0e4a 0x1ddc1f487a885ef 0xbee2b3878885f3) (w 0x16a17fc5610af9 0x1dba02dc15d0802 0x87442d40c38186 0x117c0a488aa82bb)) (q (w 0x8761dd877a8293 0x16c202dc05b0d5d 0x8140fe431580fe 0xdec21e847c8643) (w 0xa4c10d82468647 0xec415e84a7052a 0x1ac1194247847e 0x141410b821b00ca))))))) (q (q (q (q (q (q (w 0xec401a432b894e 0xcc627a8996865b 0xe1a1a6c297106d 0x1ddc3bd87850706) (w 0x1cfc3ec829886b3 0xa7c4e442998ee6 0x126c4a7437b887e 0xff42c1437f8932)) (q (w 0xc8e191846b0916 0x1d5c2bb80650ac1 0x47a1c5c33b08ea 0x7ac39b438d8196) (w 0x5dc2e941eb829e 0x2b3c3bd41778a0a 0x1eaa1cac7790eee 0xc24183414b8296))) (q (q (w 0x1d844bf8250876f 0x65c3ae87630eca 0x7540e085ab0c8a 0x75628785591202) (w 0x19f21e1c29709f9 0xf941488b0501aa 0x115419889270ada 0x6843ae83c30e06)) (q (w 0x75448084f510f6 0x49c301825687a7 0x14fc581856a84af 0x115418f83bd0a6e) (w 0x1d743b289a104ae 0xebc1e9849311b6 0x1c3402d41d583aa 0xd344bd81510e12)))) (q (q (q (w 0xe5441c808111ee 0x1914093860312ee 0x16e2b9858f0382 0x272c2c481c50b71) (w 0x34c25382bd1616 0x1ddc3c187810692 0x180c3bc877d0e46 0x65c249865f024e)) (q (w 0x16e02d80ff0b56 0x70432280e904a1 0x4d405e838a8103 0x364235854300be) (w 0x1ca43d687b11216 0x49c32586030102 0x236c43781c10b1a 0x1e6205ec23f0926))) (q (q (w 0x1bc16c40d385ee 0x20405e87b10f66 0xeb44c080d88103 0x20411b872b0f76) (w 0x180c02d823f01a6 0x21bc0e0858d024e 0x2062d581970926 0x1614239843f06c5)) (q (w 0x14e205ec29f02be 0x4d61548545049e 0x272c0e683fd017a 0x129c15e846b00a2) (w 0x1ddc3bd87810692 0x180c2ac877d0e46 0x236c32f81270c96 0x32400a42518926))))) (q (q (q (q (w 0xa540bd818300ea 0x98c24782730526 0x1c4c37f870d057a 0x21bc09386030e22) (w 0x561a6823f0926 0xc7c1de833f0a75 0x124c46d81270c06 0x115400a870684af)) (q (w 0x94411f834d04ae 0x16ac0cb8081075e 0x143c2ac81d505de 0x25dc2a68416802b) (w 0x3fc00941d58ef2 0xd1c301864103aa 0x1df4391877b0eba 0x219c19783170ef2))) (q (q (w 0x37a009c0151202 0x281a06fc433052e 0x21fc1128049010a 0xcc44c282d10e8a) (w 0x240443381b509ea 0x2141c083a8810b 0x2404433832f10f6 0x1d943b180df0e06)) (q (w 0xc5c43d81a1037e 0x2164808867065e 0x9f42f98603068d 0xda443f40df92ee) (w 0xef419883f905a2 0x25c420c80bf0856 0x17ec2c686450236 0x21ec0d080e904fa)))) (q (q (q (w 0x22d427a83a3062e 0x75611f890110ce 0x5ec0c180e11339 0x98c13e8277049a) (w 0x7d444685f30016 0xd1c0ab8603044a 0x75439487ad0f62 0x4c042823f01be)) (q (w 0x6d443381a1065e 0x5448081bf10f6 0x153402287048027 0x1de43bd87230efa) (w 0x11407f8134808b 0x73434383fd0802 0x129c4e582bd040a 0x1c8c3be85590eba))) (q (q (w 0xd243c087830ef6 0x236c32f85730c1a 0xf8a022c0130926 0x37e18b80859372) (w 0xa4405784df099a 0xebc25382bd040a 0x16ac3068197008a 0x543c183490ae6)) (q (w 0x50428440458026 0x43c00b8881099a 0x25c41a581358d5e 0x170423a4157899a) (w 0x212c55884b9030a 0x1b3c1e785e70956 0xddc1d2842305ba 0x55c18b831b06e6)))))) (q (q (q (q (q (w 0x15400b865f032e 0x124c2d586450c1a 0x7042b9810f0d5e 0x1eac3e087bb0f7e) (w 0x24b20abc50f1172 0xe1c2ea84ab081e 0xdcc1bb837905ba 0x236c0cb8135062e)) (q (w 0x124c2d586730cbe 0x1db44d0831900aa 0x55c3b5876312fe 0x4c00a850f0ab2) (w 0x7f40e54135808a 0x25bc47b805502af 0x163c11f80e9021e 0x153c16541858ae6))) (q (q (w 0x6143d8890b091e 0x1a1c0ba83fb0412 0x236c10280bf04c6 0x129c139886f0cbe) (w 0x4d4009823f0926 0x2ac42c041b5808a 0x6940d586030466 0xf4409380190192)) (q (w 0x1efc08786af11ee 0x8dc3e0872b0f76 0xd6c09a81b50f56 0x4d60228013002a) (w 0x26841fc83bd04e9 0x15408f80bf0252 0x12f4211845d06ea 0x236c0e0858d01aa)))) (q (q (q (w 0x90c06641a58926 0x832066c1470276 0x62c25e8745088e 0x3343818455132e) (w 0x6ac26f81cb129a 0x268444084cd034e 0x174c08e801700aa 0x16340938603034a)) (q (w 0x215c2b9858f0382 0x3361d780df0eda 0x133426881ab13a9 0x32426f8085062e) (w 0x740c880af0412 0xa4c14a805104e6 0xaf413182050522 0x65c066823f094e))) (q (q (w 0x124c2d5860310de 0x11409a83af024e 0x1c2a042c0150026 0x26606a80db0132) (w 0x70c10281f90395 0x41425383d113a6 0x26408e80550eca 0x163443788db032e)) (q (w 0x1f040e084930b56 0x4d400180851172 0x4e00a8013008a 0x2b4c1fe85450571) (w 0x5610e84a7057a 0x1de409386030d26 0x1df4391877b0f0a 0xb92022c0130ab2))))) (q (q (q (q (w 0x285423583fd0706 0x1d843b3810d0ede 0x192c00985590ed6 0x15f2042c1270cfe) (w 0x13dc42780e106fe 0x47451288f6819b 0x53c00e8191019a 0x9cc149829502ea)) (q (w 0x129c15e8263040a 0x21411f80670396 0x49c33f86030026 0x124c43781c10b1a) (w 0x71447c81ae810b 0x255447b84a70a8a 0x1e6c1d682c70eca 0x2143d582370f76))) (q (q (w 0x49c34986030026 0x124c43781c10b1a 0x14cc036899e810b 0x10642e8842d0a6a) (w 0x1a4c01e803b12e2 0x197c0e08645024e 0x183c193403d8926 0x160403881410b26)) (q (w 0x57400b803d0762 0x12d408786af0ce6 0x1c7c3b1897f0ede 0xf6093876b0ece) (w 0x3a407087ad0af9 0x1540f3815680e3 0x644038811d11ee 0xa540ba814f003a)))) (q (q (q (w 0x98c10282730526 0xf411f84a7057a 0x7042c681270c06 0x761ad849310de) (w 0x151410b821b019d 0x255425388f70762 0x1eec3e1810f0eca 0x21400e87ab046e)) (q (w 0x132400981270d26 0x161c373401d808a 0x1e143c087770706 0xde4541403d8026) (w 0x19fc0ae85190d8e 0xcbc26b84df024e 0x1e0425a803d094a 0x4c00e89010f0a))) (q (q (w 0x260407280b8807b 0x36414a80cb02f6 0xe415e827313a6 0x1f443ef80670ede) (w 0x49c30187a50e6e 0x124c43781c10b1a 0x32c14981868073 0xaf413182170436)) (q (w 0x1dac11f84a70656 0x180c3d087c90e62 0x116249886f024e 0x285423583fd05c9) (w 0x3361bf83830d4e 0x10040db838905c9 0xaf41dd829307fa 0x1fdc066879d094e)))))))) (q (q (q (q (q (q (w 0xe41d88045096a 0x180c00984c90ab2 0x197c093867f0c96 0x3a01cc03d0926) (w 0xc077831511ea 0x35425040cf865e 0x1dac36a88f700f6 0x1ec22a8a3e81b3)) (q (w 0x14641bc8a230012 0x33c0ae80d9096a 0x137426f81a10786 0xe4252832f09ae) (w 0x240401e81270cfe 0x146201cc013003a 0x15bc4e484df06fa 0x14fc2a285430522))) (q (q (w 0x255425382bd08aa 0x1eec395879b1072 0x1f0c00e87bf096a 0x1a4c33f86030026) (w 0x2201ec039024e 0xf0c1bc870b08aa 0x137426f81a10a32 0x19fc01e832f09ae)) (q (w 0x1efc3e18127096a 0x4c48080390ef6 0x16c3ae4009803a 0x1dba00ec0090ab2) (w 0x2400985590102 0x2dc2b081768073 0x118c17084750916 0x85c10d80750956)))) (q (q (q (w 0xff425a848f029e 0x2854022830f094e 0x21401c837f0d4e 0x19c069846b003a) (w 0x197c093867f0c96 0x242d581970926 0x543bc401d8026 0x180c3be87230f0a)) (q (w 0x160200ac1270d26 0xddc01b83170282 0x1541ad81e111c2 0xe61d881ca806f) (w 0x25b400c82dd006e 0x1c7c3b189a10632 0x124c32f876d0ed6 0x49c00e80c302ba))) (q (q (w 0x160200cc0130012 0x1c447b811d0356 0x53c06580c90412 0x85c10d83bb0526) (w 0xec415e826304ca 0x57400c823f094e 0x741ad80150186 0x163409386030ab2)) (q (w 0x24249886f0382 0xefc23a40158026 0xb7c231814109de 0x52c5368075118e) (w 0x1eac0e086450f36 0x663dd872b0f82 0x148200ec04f0405 0x18c27282930486))))) (q (q (q (q (w 0xde50b868512de 0x6401b801d0395 0xb74010805502ea 0x1f0c4b6810f061e) (w 0x1f043bd87bb0f7e 0x5445c87ab046e 0x124c32f81270cfe 0x16ac0cb85730b1e)) (q (w 0xcea00ac0130012 0x272c1fe8217017a 0x11ac23184a7057a 0x1ddc1ac875d0782) (w 0x1e0c3c287810692 0x192c301877d0e46 0x66249865f024e 0x1d406582950171))) (q (q (w 0x123c13988371396 0x1e943ef87e50ede 0x16ac0cb84930cbe 0x86c01080b6803b) (w 0x25b403a8463042e 0x11ac1c18a15107e 0x1d843b389a1061e 0x65c093864b0eda)) (q (w 0x124c32f84b50fee 0xf624782ca806f 0xeec05f83fb0412 0xdc11f826500b7) (w 0x6400e8045096a 0x197c437855900ce 0x16ac0cb849311b6 0x5420680130012)))) (q (q (q (w 0x9542f282e28033 0x2b4c2008021042e 0xc3c4e584a7057a 0xd243ae821d059e) (w 0x1c8c3c187850f02 0x49c34986030efa 0x1daa00ec4930cbe 0x1f7c3e48731048e)) (q (w 0x124c43781270c06 0x274c03f8af8806f 0xd43b7800f0396 0xc249886f01de) (w 0x1004231861e801f 0xe642ea8387079e 0x742022c35b06f2 0x5e4440829300c6))) (q (q (w 0x11449b803880cf 0xc3c4b682dd0042 0x1db43b386c51342 0x49c0ae85ab032e) (w 0x86249865f006e 0x8411f805b04e5 0x7401b800f096a 0x236c32f801906b6)) (q (w 0x5400980090926 0x147c19084d2801f 0xec41af83610396 0x154093867f0f36) (w 0x69c03386848033 0x11c093867f142e 0x15400c835b0006 0xc3c403811d02ea)))))) (q (q (q (q (q (w 0x1efc3e1809912da 0x22e43e0877b0e56 0x65c00a840d001e 0x16ac2c6865f11b6) (w 0x4c00481c10926 0xc8c0b783248013 0x1e243c087770a82 0x1a4c325877d0e46)) (q (w 0x2602007c009024e 0x5fc2ec857d01c2 0xa4c14a81830322 0x1cfc11f82bd04c6) (w 0xfa43f187730fb2 0x143c00782f9094e 0x7042c681270c06 0xb34004849310de))) (q (q (w 0x3e00481270c06 0x25641fe84010ac5 0x49c3528431104a 0x64c25d85a88027) (w 0x137c20082bd0aa6 0x1de419784d705f6 0x1e243c085410026 0x1324480877d0e46)) (q (w 0x4e09386930c06 0xa5401d88f905fd 0x1dcc15e827b0526 0x1cfc56b86af094e) (w 0x180c3dc8adb0fb2 0x21bc0e0858d024e 0x562b9858f0926 0x66093860307d2)))) (q (q (q (w 0xa4c06580e10af9 0x299413d8ab1042a 0x1cfc3b98299057a 0x137c0d088ef0fb2) (w 0x78426b84dd094e 0x4c00c84a5065e 0x49c35286031202 0x15cc2c7849310de)) (q (w 0x240938603059a 0x20d2007c00f0a1e 0x1e243c084b50a82 0xe3c02640138f0a) (w 0x5457f84a50006 0x192c33f80cd0f52 0x24043f187ed024e 0x4c20480130992))) (q (q (w 0x1f1a001c009001e 0xc007c77b0812 0xccc1c940038012 0x129c0c9838709ce) (w 0x178c30a852d0646 0xe1a00ac5df0bc2 0x16a41fe85250682 0x272c17d8553054a)) (q (w 0x29c00a8245057a 0x65c2e7806d0a72 0x1944349865f11b6 0x124c2d5850f0c1a) (w 0x15040e085ff024e 0x1e041a480130ae6 0x1df439187830f12 0x61431e83c48027))))) (q (q (q (q (w 0x5d406483d50b0a 0x14f429c8293052a 0x274c4e582050b12 0x1dcc253823f057a) (w 0x18342f8865f11b6 0x1fa42b9848f0926 0x4c3f187d90e7e 0x4c30480090006)) (q (w 0x2400780090006 0x260c8804a8007 0x164420580570239 0x17642d380c50182) (w 0xfaa007c15f0afa 0x1a7c009c6dd07f6 0x1b7200ac4bb0432 0x54007826d05aa))) (q (q (w 0xa5437e84a7040a 0x1e2428788b10526 0x49c301873f0fb2 0x5641b81c10b1a) (w 0x1f8a00cc02f14c9 0xc1778015802a 0x27a44b081c2803b 0x18ac2ec868109f6)) (q (w 0xa7c3ae89cb005e 0x16342b9850f0e0a 0x1df4249865f0382 0x129c0e686e70e46) (w 0x93c2c4402183c2 0x1d744e5802f0552 0x197c500802101fe 0x1e04391877d0926)))) (w 0x8625381cd0692 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,123157785501728),(3,98967590600839),(4,4243233079294842773545),(5,810744151738220686),(6,98967590600851),(7,29233221905644565170501606532614594302341791612953),(8,114),(9,9298172409385757384720),(10,9298244504367351693344),(12,1396239587260981303),(14,8892389091703339769888),(16,344405803064003722109283161251636555759648),(17,139102985584672),(20,20605366676720917908702815054700265506),(21,1067416340786896938),(23,15099944983),(26,131948911910944),(30,7505377983706775189522187048247346),(33,1139539913442287833),(36,119860794843279),(37,517972787999858726),(39,8634058125027579355278),(40,139094731194400),(44,1085497817961980074),(48,15100780598),(54,13873563895874768879689),(57,4612194978516896579613),(60,132505043869831),(62,11437499269896189689875),(67,68010158000120707742744718),(68,139104395854029),(69,66498631664601462463430801),(71,435806883542358030672054009992),(73,9335151511563211866284),(77,193141315184890684246576979974),(82,2028471242300489109506482273075206),(84,8117414171977224265882),(85,1139543212648005808),(87,1139543212715114672),(88,103366643761299),(93,10183021592041931055122),(94,3925067284006751415210772587647460635234795549),(102,7464798281412341473378472091574304),(104,96725355237781912846336018),(107,123623216840922668328001550),(110,6980116505),(117,1445724207648178236),(121,1135039057962623004),(125,1058469622054510795),(126,119857237680263),(130,16980517037),(136,113259361779727),(137,33),(139,71032730812568866141888668),(140,113812004266123),(141,157232310468630),(142,157232310468622),(143,157232310435854),(144,1085481321059459118),(146,132503701938349),(147,413),(148,14563565622),(149,15033663521),(150,131956496031856),(151,123698749374490),(152,113809185431598),(153,925713),(156,132503030603822),(158,1139544861982556253),(159,4612203994514123972650),(160,50032745381907),(161,436897547668365329),(162,563013182924087356),(164,1139534414675681425),(172,94018043199622),(173,7637758287067730985106),(174,226506978885649),(175,14905419600110310195234),(176,8670956114573656211590),(177,138546787049495),(178,99515601338502),(179,11878760480),(181,1062978719843835950),(184,8855491060922825105507),(185,1777768),(196,932341891634372743),(198,1058448728514478214),(201,68727195140188),(203,3416427),(206,1139543212648169641),(207,1139534415481421978),(214,43433863675930),(216,10994736881380184383498),(217,102815948431406),(222,9335137998015013806219),(224,428),(229,1425454),(231,1085491219147604110),(233,436943330585811472800078864689718356033551),(235,1139531115805499549),(236,1777780),(237,1058448727105191982),(239,9298240006267967332527),(245,1360219032015683619),(253,96768433111086),(255,139100771705005),(256,8892267506061763010702),(260,70726403676027652705542176),(265,58830448975883),(271,1024117),(272,508960090112991264),(275,1441254696504639520),(276,1058470170803527726),(277,1013430327245922507),(278,123159127375905),(284,166029410197518),(285,123698749374478),(286,132506252378321),(290,11289668611578937106450),(293,12081062034),(297,9335137998013403193519),(300,76170997447705630625464474),(302,139102986346675),(303,130305953980587),(309,990912328639144083),(310,3154378769),(312,1085495067505189033),(316,118761350283287),(322,596758736424455115552935502029),(333,131957099675753),(334,128657893703713),(339,309516747924517576079019769890),(340,2515266397298923014271456770277404),(341,264949393471234821048244518918),(343,139100771688618),(345,93702598165046504173453352),(346,1080966169043001376),(349,1085481323139809415),(353,16443400371),(354,1950149901203800086),(355,1288079526508888075),(356,1008859096780374042),(361,871585958248666644077842006032),(363,121502545084448),(365,14228750536),(377,60152678570769512752397334941371555936),(378,206716575572072),(383,247604632505755320172889169930),(384,15100780689),(386,517973337956999210),(387,8634004031248475471914),(388,8043298389475321307178),(389,132506990485680),(390,1085496717913850063),(391,13208386732862775025702),(392,981886983817887818),(399,8634067138824709456076),(401,123323420671525002857275424),(406,16106512416),(409,309515236545868603263935578129),(410,463901001343385614),(411,139103322218696),(412,995415378242396298),(413,307039356319764441765379637276),(416,1630361895557537869),(424,8892384605701536342214),(425,132505983885488),(426,123159932780577),(427,71032730812578761746538634),(434,1504246261309063182),(435,7785554023),(440,1396172513025007638),(445,2292159902540378378306198247325725),(446,15053052125886106181711),(450,1612416773058781282),(451,53332488618016),(454,1288059732145324039),(456,12987016787981905428497),(459,15101272268),(461,9298240005718076661856),(462,1085491220020060364),(463,9335133493863080427692),(467,50029926785038),(468,139103053611165),(469,132505379938449),(471,139104395944141),(472,7583686688),(474,986402131404865678),(475,70730204155676696490369066),(477,62128917250080),(482,1522266157712302098),(483,1522279351851835410),(491,1835041),(492,995414278193504406),(494,1441281085924556832),(496,1396179110094872614),(499,132505983983792),(500,175930249535520),(501,123709554925713),(503,98968060395688),(515,139102986330258),(516,8389091360),(517,1823976541990764550),(520,1085491220020134100),(521,1558296054712647754),(522,6899875013319594303622),(523,1558296054712582170),(524,1558295504352788506),(525,1013431426891784399),(526,14832787611),(529,132505379938511),(539,1841990940500246534),(543,15052993577442286829597),(545,6973711486325084610614),(547,1085463728806281351),(549,98967590625448),(550,37783211994024354503131168),(556,896344759624742151614636867626),(557,139104395993293),(558,9335038906177552965786),(560,123709890977992),(562,1139540462124204220),(563,842269349062525062),(565,1585320400450560032),(566,794684),(567,12765628834750780792858),(571,123709018439840),(572,307042983687456028022492430370),(575,7584145496),(576,9335043409777113260203),(578,8892344070006086434985),(581,1837523629186318408),(582,9335137992516986101964),(584,194620672491619),(585,420),(586,1085496718383653081),(591,1085466478256726191),(592,1058466322848104590),(593,1013430876934668495),(595,393248),(599,1612350795918393382),(606,139102919499930),(607,8670987630975357657242),(608,15053047625036465766440),(610,1080977166776893472),(611,9298244509314483323048),(618,1139543212648104124),(621,1855612251642642464),(629,132506990485703),(630,14020088509202183315548),(631,1751918947952836614),(636,1008926173768187964),(639,1058448728716075162),(640,1824007879146037254),(642,2147663886),(643,1080994218401956027),(645,1135037413930541228),(648,17531121683048928624328710),(653,13577884622014814830640),(656,255045873156951779398740230154),(658,31738103172507353634668578),(663,21476384800),(677,123155772022812),(680,15053106169082507141192),(685,1823983689890152463),(688,1751930493898776586),(691,8389550168),(697,432),(698,34456525915544701768908806),(700,222853085496281288740656267279),(701,932341891634348167),(702,14315123789751604543522),(703,2312442301262406305528384630046738),(706,15089887040847405711394),(708,3691397142),(709,486447589735653418),(710,3514655),(714,143617366974359995321851920390),(717,1135030259252355168),(721,3288653839),(724,309515236545922659105659748386),(725,416),(726,424),(727,1288055334098911249),(729,3547423),(734,3187043),(739,3350823),(740,3186987),(743,175930249486368),(745,2147696662),(746,53332220182560),(750,3186995),(755,517972787932479526),(758,1914056233065988110),(760,3547447),(764,1135020363647705166),(766,14315123789751940145186),(767,63779392733266),(768,80273610948710),(774,3547457),(779,1139531114798792861),(782,3318099),(786,9298244509316631060680),(788,9298244509316631068872),(789,1288059731944095769),(790,3481935),(791,3514703),(795,1085491220020134095),(800,3383643),(801,10552519497145680920590),(802,3514715),(803,12685041810),(807,68727195009084),(808,3514721),(815,3449191),(817,517972787932512298),(820,463901001410535438),(821,131951059410991),(823,3481963),(829,33067857343278268256500813882572209388418291269666),(833,12987435648586110173216),(837,16913399896),(838,96218677321870),(839,138554572144728),(842,563013732679901276),(844,203417369329699),(845,10552519497145680920598),(851,508960090113040416),(853,62129319837744),(856,96768164479022),(858,128104917229738),(861,8634058125577939419334),(909,14905419600110645796898),(910,102816485294234),(933,1139531114798727325),(935,1085463728873414798),(936,1058449279075868826),(937,96218677100678),(1008,1058448728111824942),(1016,120410080764051),(1021,8634058125027780444298),(1022,1134969235820077158),(1024,3383583),(1027,123152886472800),(1028,9298244509318241820880),(1029,132503030800430),(1031,9298244509318241714379),(1032,29058531360),(1033,3449209),(1038,102815746965650),(1040,238053864243226),(1042,563003285842821152),(1043,9298240005716868702286),(1044,93469629595694),(1045,1139534415279661201),(1046,1080943082252017745),(1047,3481959),(1051,491552),(1053,1548320),(1057,11142297321521979711530),(1058,1711436585595797564),(1060,63779392602162),(1064,70730204160208885702017159),(1068,15033565217),(1075,1139543212648317130),(1077,1085497266461343889),(1079,3449143),(1082,131953543487632),(1083,15089999657227509891106),(1085,1139543212648317098),(1087,132506990543048),(1088,58830449360938),(1090,1139531116141191322),(1091,3481903),(1092,9335133493862006169661),(1096,14161445043),(1101,1139540460647653546),(1103,3416445),(1110,9335137998015013806255),(1111,1450016),(1112,138550948626493),(1114,1085496717980852429),(1116,1053965465825337440),(1117,2147696654),(1120,463901001410535466),(1122,76169927396920719559032864),(1124,132505715417264),(1127,8892384605702140330191),(1129,157239759601690),(1130,563003285104230429),(1133,3449203),(1134,13208332681418425950255),(1135,103366643843242),(1136,8634058125027579117706),(1137,8855279414832968810608),(1139,114363101986951),(1140,8634062630277010899082),(1150,1135037413930401964),(1151,30239925411854),(1152,227),(1153,15033221153),(1154,1139544861244612796),(1155,79168461463567),(1156,932341891634348177),(1163,1666400589322010674),(1167,129207784136843),(1170,1058448728581857422),(1178,175930249314333),(1179,936862535235526801),(1180,13356005721448725102666),(1183,1139531664017686696),(1185,8080525187430506422427),(1186,12765709902292852490266),(1187,114363102093451),(1188,113259563843727),(1189,16443138194),(1194,1693485416319975520),(1195,123151745212439),(1197,138548934918205),(1198,986402131606364295),(1202,98416425255046),(1205,130307229155533),(1206,1612350795918622790),(1216,1288072926284955665),(1217,12765709907790410670109),(1219,128104447197230),(1220,1085491220019650705),(1224,102816082509963),(1226,1058449279075876910),(1227,139104060408020),(1232,128650578780214),(1235,1135039063399309484),(1242,14905446625006609326090),(1244,132505044336841),(1247,1080917242788708376),(1248,9335115471769533120691),(1251,199018853261347),(1253,1612345298024587305),(1258,29922832695026112912244742),(1260,9298244509316563935374),(1262,13651113095330943262770),(1263,129207784546474),(1264,1085491219280551951),(1266,13651725653608265285682),(1267,1135030261869445181),(1269,1085496717980688557),(1271,12322934001327489499150),(1274,846779546095444138),(1275,139104060145844),(1278,9298244509318241452204),(1279,986399381686542483),(1289,96768768532615),(1290,12987016787981905813536),(1293,1139544862318485692),(1297,1058466322915647630),(1303,1080977166776803382),(1304,113253321924623),(1305,9335137989217175961781),(1306,13356040359),(1317,117111814414470),(1319,981870491076845706),(1321,124806650757288),(1322,138554572185712),(1324,206715971575911),(1327,120410617364555),(1328,1085495068646301872),(1329,8080516174183870578843),(1334,8265123242997524987979),(1336,6845554711),(1337,98967590600806),(1342,747805852612901954708832616486),(1350,1085497267669303441),(1362,936862535235256395),(1367,932356183070220359),(1368,175924612169745),(1370,932341341542989959),(1371,9298140877039728304144),(1380,594245071879327059109264850984),(1382,12765628837499559862301),(1384,108203104088588605979025455),(1385,1693485413769838650),(1388,927843781712404495),(1392,138546787393625),(1400,289712729499793042214287368198),(1401,9298212923639857995875),(1405,1612398075589746786),(1409,1548385),(1410,1139531116342124698),(1413,109412029908202684592807978),(1432,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521993 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xebc224848d063d 0xe656c8643006f 0x137c02581e30609 0x814530886b0966) (w 0x1141808038808b 0x840e5826d0d8e 0x1e0c0e0858d094e 0x7400188370f02)) (q (w 0x3c25d80088043 0x1c4437f870d0dbe 0x143c00c80610e26 0x7042c681270c06) (w 0x784253849310de 0x123c0d3867a8013 0x1c4437f870d0073 0x1b4401c40458e26))) (q (q (w 0x262436b86d50d82 0x83c105804508be 0xa5425380090396 0x143c00182970526) (w 0x842d58197003a 0x260018015106e 0x304188837d0135 0x10ac3738519018a)) (q (w 0x20ac26f869b0c86 0x16142b489050ad6 0x15142a183fb0d8e 0x4cc10b821b0a7e) (w 0xad42538ad308fe 0x49c349867f0522 0x1df400181c10b1a 0x243c284b50e46)))) (q (q (q (w 0x1b5200ac8370f02 0x1f7c38881330602 0x12ec335800e803b 0x20ac39b87d10df2) (w 0x14fc1fd8a590aa6 0x1c0c22f856b0046 0x1a4c3018019003a 0x21bc0e0858d024e)) (q (w 0xa4c14b82910926 0x2441b84a7052a 0x4a007c0150006 0x1fb4458868b0266) (w 0x240078003106e 0xd0427185188013 0x64c1a18364801f 0xde43bb84df00be))) (q (q (w 0x14ac53085270d8e 0xffc259852507d6 0x22c4152820507f6 0x20dc25385670aa6) (w 0x1a4c00185590dce 0x173c2a081c10c5e 0x1c8c00481270c06 0x49c30183e90f02)) (q (w 0x3ac15e40038012 0x1e041b387848027 0x2400184090a82 0x2621c85248007) (w 0x98a001c0030021 0x108c1ba401582f6 0xf1c21b863c8033 0x8619b84a2803b))))) (q (q (q (q (w 0x72011c0770395 0x11bc0a08419086a 0x5c3228065063a 0x174c0e0858d023a) (w 0x276431281ce803b 0x15fc13240398742 0x542be404586e2 0x11406585610aea)) (q (w 0x129a00ac0e701c6 0x180c2e7855b0e36 0x1c6c15f4045824e 0x14140518578808f) (w 0x44c001404d8b12 0x15e10d82c08007 0x174a02dc06b0719 0xf541e2404d809a))) (q (q (w 0x1a5202fc53d0a72 0x1f8c3ef8431043e 0x10ac26240678f62 0x141400d84ae80d7) (w 0x124c32f80cb0306 0x1c620082208037 0x1d61d2807b0401 0x1a412082350555)) (q (w 0x124c437850504d2 0x71420589b480ef 0x45419a8669007e 0x27ba03dc0c90196) (w 0x106032811d0082 0x1963d085f913b9 0x2202040c8250ec5 0x236c29e83bd14be)))) (q (q (q (w 0x50c38340858926 0x26636f86bf0a96 0x26457084410d05 0x26e0e08651118a) (w 0x72a051c1bb0395 0x6e40e5407f80fe 0x2e60fb81ca816f 0x72a060c1f50395)) (q (w 0x7cc0e540c38446 0x33e34681ca818b 0x72a069c7530395 0x26440e540d99212) (w 0x37e4fa81ca81b7 0x72a070c3570395 0x284c0e540e38e9e 0x39e53181ca81cb))) (q (q (w 0x72a074cab50395 0x1ad40e540eb882a 0x2e00581ca81df 0x72a07fc1170395) (w 0x13fc0e5410d8ea2 0x45625f81ca821f 0x72a08bc8ad0395 0x111c0e5413384a6)) (q (w 0x4ee4a181ca826b 0x72a0a1c9250395 0x6240e5414792ba 0x55e0ad81ca8297) (w 0x72a0adc49f0395 0x77c0e541198232 0x5de12c81ca82df 0x72a0bcc57b0395)))))) (q (q (q (q (q (w 0x1640e5417b83fe 0x60e10081ca80b3 0x72a0c2c4670395 0x6340e54125824a) (w 0x62613881ca830f 0x72a03ac0750395 0x5d4414418b926e 0x127424b8538831b)) (q (w 0x1d609c80748323 0x1f943d180cd0fb9 0x49c33f864b0f82 0x5c60b887de819b) (w 0x13020c9c15103d5 0x203c1b941a590ee 0x2060408772834f 0x136a0d5c26f0005))) (q (q (w 0x1d2c0958003024e 0xc051890102de 0xcbc4808228835f 0x252c04941b58006) (w 0x115412e839e836f 0x6e600182b10c2e 0xc5c41686630dad 0xe441bc836f0316)) (q (w 0x11744cb842b070e 0x192c44284bd0a0e 0x265a0ddc003024e 0x51c1bb8507083e) (w 0x5642a482ed00fe 0xa0407b8093073e 0x6fe00180b70366 0x22041a2829f08f1)))) (q (q (q (w 0xc1415e81c38546 0x1c543f281711396 0x180c3b787370fbe 0x72e2d6882f024e) (w 0x6c255800f15e1 0x1f0440388b912aa 0x6ec3b287bf0f76 0x12f416d82f10396)) (q (w 0x19fc0dc81bf110a 0x19bc41781270d26 0xd6c0d985590b5a 0x3e00181af0342) (w 0x221416185070ae1 0xac430b8455160a 0x10fa00dc00301ea 0x6ee50a836101ae))) (q (q (w 0x214118883b0511 0x28520e7c003091e 0x129c15e846b06f6 0x73c3e487110f42) (w 0x180c47483bd0d32 0x124c46d81270c96 0x137c0358996839f 0xbfa035c1a1060a)) (q (w 0x15c2e98041042e 0x1cc43e487a1094e 0x1524126806b0ed6 0x3541408093073e) (w 0x16cc0938603039e 0x72c2d6862d0ae6 0xc2ac81a10372 0x255444482bc8083))))) (q (q (q (q (w 0x49c02086930c06 0x2702020c559019a 0x185c22a8b0504be 0xc07a82b103ae) (w 0x6bc007804080d7 0x3e00180b70366 0x3c095801b00d5 0x180c113400f835e)) (q (w 0x6e001812b024e 0x3e001800f0e96 0xddc3f8807f02b1 0x22044b6831705ba) (w 0x6842d6882f091e 0xbd2020c003016e 0x49c34987e90536 0x1c42d484ec8373))) (q (q (w 0x1efc3f18057057a 0x180c02087310f92 0x2b22020c1270d4a 0x173c4e582a509ce) (w 0xaf41fe8401060a 0x1f7c3e187ed02e2 0x6e4020876f0d1e 0x16b441781270c06)) (q (w 0x6ea020c1130342 0x25b424d87730e7e 0xc1409f84591102 0x16cc093864b091e) (w 0x16b4337882f0ae6 0x1cc3d041bb80e2 0x35a039c1bb0fc6 0xc8c46a888106ba)))) (q (q (q (w 0x1f443d287ed02e2 0x192c039876f0e6e 0x1ce2b985b3024e 0xc3c02682610109) (w 0x1dcc3d487e3091e 0x6ac2d6882f081a 0x1f2402b85a8809b 0x13409f84ed028a)) (q (w 0x49c352860300e2 0x5c452a85fe809b 0x23a41de8699009a 0x236c03980f301ea) (w 0x13600181b90926 0x35e3df839b0609 0x6e406b81130099 0xc0d080b70082))) (q (q (w 0x180c08982268083 0x3c0d78041024e 0x2244474400f8006 0xc38e828f01b6) (w 0x13624787e28083 0xa06bc0d70f81 0xab400141af8492 0x28e05180028377)) (q (w 0xa07cc0f90005 0x3d400140f781ee 0x73e141800281eb 0xa078c0f10005) (w 0xa1c00140ed81da 0x756145800283a3 0xa0ebc28d0005 0xac400141df8512))))))) (q (q (q (q (q (q (w 0x7ae147800283c3 0x9120d8c1ab0361 0x6cc00141f38356 0x2de05b80028367) (w 0xa0fac27f0005 0x110c00141f78502 0x7f6135800283f3 0xa058c0b10005)) (q (w 0x6ac28840db81b6 0x37e06f800283ff 0xa070c0e10005 0x6ac53e420193fe) (w 0x39e07380028407 0xa106c1ab0551 0x89c00140eb81d6 0x85646f8002841f))) (q (q (w 0xa07fc0ff0005 0x43c001410d821a 0x45608a8002821f 0xa10bc89b0005) (w 0x5ac001421b91c6 0x45e08b800282d7 0xa10ec9950005 0x1f8400141338266)) (q (w 0x8861ee8002843f 0xa111c5070005 0x4ec00142259662 0x50e0a180028277) (w 0xa113c81d0005 0xabc001422993d6 0x46608c80028467 0xa11bc1ab0b29)))) (q (q (q (w 0x5dc001416f82de 0x5ee0bd800282ef 0xa11fc71d0005 0x2a40014185830a) (w 0x49609280028153 0xa121c7f10005 0x76c0014187830e 0xe0de800283b7)) (q (w 0x1ea068c1ab01a1 0x6ac00a407b8356 0x2e067800a802b 0x27c05089a10a79) (w 0x3c008409f8192 0x180c29781d4801f 0x20ec0ef40a1824e 0x6f641085728357))) (q (q (w 0xdd4212837905ad 0x52a122c2ed0792 0x91416d414b9016 0x1fc15d83b50652) (w 0x1dcc2a08536848b 0x9e42e942479342 0xf241bc85d507f6 0x51c17682db06ea)) (q (w 0x3c03f82bb00fe 0x51c4f38836828f 0x52c15d80071466 0x1e007812500fe) (w 0x2ac40ca80dd0d79 0x264341843b017a 0x534160808f039a 0x14fc34c8537092e))))) (q (q (q (q (w 0x94183856b077a 0x1ac426f83d907f2 0x68405780e51192 0x236c093864b0c06) (w 0x20dc17582f10926 0x7dc00381251466 0x2dc07b81590146 0x234c00780d501ea)) (q (w 0x3542b985b3115e 0x964698134800f 0x3c09280070896 0x3dc0ac85730b66) (w 0x92003c0d5016e 0x131a012c5730b66 0x4940038025115e 0x2dc07b8159001e))) (q (q (w 0x70a003c0a301aa 0x1c2c18289351396 0x1cac3e088b9106e 0x20bc00387650f7e) (w 0x3d409385ad0c06 0x684007850f0356 0x60a003c0110146 0xf9c1fc836d06d2)) (q (w 0x8040fe88e902b6 0x6144b280b5035e 0x7d40e780b7001e 0x914012c0a3000e) (w 0x23e0078007039e 0x2663e088b90109 0x1a0c1bc80230121 0x10ac4578387029a)))) (q (q (q (w 0x1ac49f83af00a6 0x2dc002824b02d2 0x1f8a011c1270c96 0x14f4011854115e6) (w 0xef4249884911b6 0x9404c808f11d2 0x28c0d0800f024a 0x1c0e78231016e)) (q (w 0x59c09d40078022 0x8e0e881eb0522 0xadc08581090129 0xeac2278176804b) (w 0x7f40fd8199004a 0x252405a815b001a 0x76c0868227047e 0x1e6c4c086ce804b))) (q (q (w 0x4e42b9809b0b66 0x9406a80f501ce 0x49448081170046 0x8e0da8007001e) (w 0x10a4077836b0311 0x2d40ad800d0016 0x89c020823f03d6 0x22bc0734025824a)) (q (w 0x8c003800f004a 0x26fc27c400787ae 0xfe41fd812911fe 0xdb444880ad10b2) (w 0x4c414881e10462 0x137411f822700aa 0x28c0ed810d021e 0x6bc1cf400f9202)))))) (q (q (q (q (q (w 0x960d581f50047 0x614003800f0366 0x1fc428817880a7 0x1ac089805280d7) (w 0x14e003800f01b6 0xea4054408f915e 0x23c091812b03c2 0x36c02980c10ff6)) (q (w 0x6a007c007001e 0x3e00781d503c2 0x77c0d980230309 0x36c48080e11076) (w 0x6da00dc007001e 0x77c0d9801b000a 0x36c48080e11076 0xd5200dc007001e))) (q (q (w 0xa7411689031616 0x16b433781a10036 0x36c480800f01c2 0x4ac41d400f800e) (w 0x3e00781d503c2 0x6e18782630ed5 0x8e55b84ed0db9 0xbb41f781af0309)) (q (w 0x4c406c88e10186 0x57400d81750046 0xa440ef823113ca 0x17c430681b9057a) (w 0x20bc09386a50ae6 0x1c24988db0b5a 0x68406b80b70366 0x14e480800f02de)))) (q (q (q (w 0x154c1fe8341054d 0x5c43f68825046a 0x1dbc52a89e50d1e 0x1a4c39b87df0f6a) (w 0x236c2d6866f024e 0x18340dc82bd0926 0x4fc3b9408f8ae6 0x44c02940918ed6)) (q (w 0xcec58587e280a7 0xc241fe834b09c2 0x1943538a1500e2 0x49c32589e50322) (w 0x124c46d85ad0cde 0x139402b820c80cb 0x194127815309c2 0x183403982bd011e))) (q (q (w 0x6e41db849b0ae6 0x35c029813700af 0x2404007816f0342 0x63400d4053800e) (w 0x75c01182310262 0xaf4047829102ba 0x1a942b985f10c1a 0x6e42d6882f024e)) (q (w 0x8e09b890102de 0x1a4c011859b12a9 0x4dc0504023824e 0x14c01181b905e6) (w 0x3c0b785ad0cde 0x3e00880071202 0x1b52011ca2f0101 0x14fc51a8a5901b2))))) (q (q (q (q (w 0xfe41cf809302d2 0x3ac0c28a4f0166 0xeec10283fb00d6 0x7dc0d98119094e) (w 0x28c093815d0d26 0x86c102806a80a7 0x46402981cb094e 0x1c2ac80a30342)) (q (w 0x2bec4704053801e 0x4740338055091e 0x16b441785730b66 0x14c0dc808f0232) (w 0x28c00780d5000e 0x22a029c1130022 0xc420b818b0856 0x59443a825b0a36))) (q (q (w 0x2c410a820502ae 0x191410e80ff03a2 0x49c0e08b030cfe 0xc5c26c84df0232) (w 0xc606a890109ba 0x55c0b280b910a1 0x744058821501be 0x1c01881191606)) (q (w 0x742018c053001e 0x2c2c3b040539076 0x4f2032c76b0ec6 0x14542a983870a7e) (w 0x137c09386930a26 0x1ed458587a480cf 0x19c253406b8fbe 0x156406683b700d6)))) (q (q (q (w 0x68405181f700ae 0x1c2d6866f001e 0x247c07040678062 0x2c40db81d080e3) (w 0x19c1198b0300e7 0x3c018890100e2 0x71c15f4067800e 0xec04f81ff038a)) (q (w 0x15c2e9811d0196 0x236c03880670046 0x15cc249860d0b66 0x3c06a80071202) (w 0x8e08980110062 0x3c3b280d50591 0x382007c3d70046 0xc1a011c07101b6))) (q (q (w 0x1540ed4031904e 0x15e08d811f01aa 0x294c00580490339 0x21ec27a8133042e) (w 0x10f4004400b8146 0x227c409855d0aa6 0x181430382a50542 0x1ee42a082210026)) (q (w 0x76a004c7290f62 0xef406a83f906da 0x4e18b8413082e 0x180c400816300ad) (w 0x2fc00940678442 0x1a942d9864100ae 0x11342ae83fb0d5a 0x1dca009c5410862)))))))) (q (q (q (q (q (q (q (w 0x137c004801300ce 0x2c48084d909ba 0x3c00880a3024a 0x255c02b4009800e) (w 0x1d9411086031002 0x48442c40098012 0x26051800f0012 0x83a005c9010045)) (q (w 0x2a009c5730c1a 0x2ba004c0070012 0x83c14881a10056 0x129c306846d040a) (w 0x8e3d887b30ae6 0x171c2c282350565 0x1b5418d82190916 0xc144e384d10f92))) (q (q (w 0x8241fe80af09be 0x81414881cd0802 0x11b402885f10cde 0xae2b985ad094e) (w 0x32c2d185010239 0xacc13282630b8a 0xaa02bc5f10b66 0x4c0d0802300ea)) (q (w 0x11940fc83868027 0xc5c4dc887f06f2 0x19bc26784d309be 0x684107402b8b5a) (w 0x26842b9860d0056 0x1c009876d0ec6 0x4e008800f0012 0x68426f83050021)))) (q (q (q (w 0x1834102820f015e 0x20dc2b984a70522 0x2400987bf0f82 0x15441c34013801e) (w 0x2ac4199887700da 0x129c15e848f0a82 0x1ec43d987b90d9a 0x15cc30687290f5a)) (q (w 0x16b441781270d26 0xe9c39f820c8057 0x15424e854104aa 0x12cc4c3818f0aa6) (w 0x734033c9fd098e 0x1c625382bd040a 0x49c34985730c1a 0x3c09280750056))) (q (q (w 0x4400380090026 0x20611881de8057 0xa9410280670021 0x1eac0928837094e) (w 0xac09386930f8e 0x3c00480070026 0x4e007807510b2 0x137c1db820900a1)) (q (w 0x83c14881a1015e 0xae2b9860d08da 0x68438181e101bd 0x1db43b08065159a) (w 0x191400780230056 0x1c2d6866f0382 0x4445780090026 0xc8c4e588768047))))) (q (q (q (q (w 0x1ecc3dc82bd091e 0x1e6439487ad0f62 0x192c2b9860d0ec6 0xae2d6882f024e) (w 0x15cc306812500e1 0x3c01581270d26 0x2400980070046 0x5400e40238022)) (q (w 0x137c05787c70542 0x7340ff8b0b0b16 0x129c02d82c7040a 0x5042d985f10cde) (w 0x29b42b985ad0522 0x1eac3cd87c1106e 0x1d943df87bb0e56 0x4c00780070046))) (q (q (w 0x592003c3d70012 0xdd2004c0f101da 0x123c007c1a7070a 0x15405f85048027) (w 0x1184173837507f2 0x90c112822b0836 0x560c280070796 0x10ac422823b0ee5)) (q (w 0x49c212819f0d4a 0x7ac14880551122 0x5411f821501a6 0x106c2124015800e) (w 0x8ac1768375010e 0x1c00a807f076a 0x6141e588e8802b 0x30c242401d8146)))) (q (q (q (w 0x20c0cf8445134e 0x4541e58225001a 0x8fc0ed89df02d6 0x36c00e8041044e) (w 0x3600a8901000e 0x762248481084d 0x8c404289170099 0x6e415e829103be)) (q (w 0x7409386030342 0x236c1de80070792 0x89c05188e90926 0x34002801501b6) (w 0x30406280328047 0x142c404830b0626 0x8c11e841108c2 0x6cc1fb83f107ea))) (q (q (w 0x28c47483c9003a 0x34002822701b6 0x360088007002a 0x562b280fb090d) (w 0x5bc0ad80ef14c1 0x5ac11f8049002a 0x76c087810d09ba 0x7648080a30016)) (q (w 0x1c0d9800d004a 0x1aec17383368047 0xae1d0845b073a 0xce03f82ed009d) (w 0x740158023030a 0x1212011c007001a 0x112c0ad83f91496 0x6ac0d780b512ca)))))) (q (q (q (q (q (w 0x614012845b072e 0x2dc0d98007003a 0x6ac32381b6804b 0x13629781de8083) (w 0xfe405f802d0589 0xcdc22b82eb079a 0x116c1cb81ab080e 0x15cc01280050082)) (q (w 0x1c006801d0046 0x4fc3d940238366 0xf2012c7b10f72 0x1a2c02b83fb096a) (w 0x24400d84a7029e 0x2594225818f0372 0x940d58231035e 0x6cc0d08185025a))) (q (q (w 0x15cc2f88023016e 0x124c46d85ad105e 0x6e0068007003a 0x1c006801d0066) (w 0x14a414288fc805b 0xb41d080390182 0x6cc003800d003a 0x2c2c3fe402d8046)) (q (w 0x131c0cd86b08067 0x5cc4b5403d93fa 0x25241d98a8d0c52 0x131c01e84b30986) (w 0x6c457800713fa 0xb401181b3030a 0x6e0068007003a 0x1aa012c0250f69)))) (q (q (q (w 0x940dc83b70066 0x16b433781a10062 0x92c0264025803a 0x129c10284c702d2) (w 0x180c00d8005004a 0x6cc011802d024e 0x16003800d003a 0x282006c85101d1)) (q (w 0x1d82002c011000a 0x1db438187731306 0x6fa00dc76300c2 0x2443b7401d8146) (w 0x9609780238eda 0x1406a8007003a 0x8200ec0a30342 0x28c47087fb07e6))) (q (q (w 0xe7c2a488d3016e 0x6cc06a80070126 0x7042c6800503ee 0x1a00ec01d0146) (w 0x28c01180d5025e 0x76002801d0342 0x18a2010c07f11cd 0xb9c31b80c106a6)) (q (w 0xac1a888cf0072 0xe84010818501ee 0x140518007003a 0x88c0ec896a803b) (w 0x1124049856d0a7e 0x22bc01e4025804a 0x7042c6811d00aa 0x1c01280370057))))) (q (q (q (q (w 0x7dc0d981a101aa 0xb6051801d000a 0x174c01780650ed9 0x742d6866f005a) (w 0x35400381a10146 0x9c1fc401d800a 0x8bc181821f02c2 0x121c244808d0772)) (q (w 0x6d400381170086 0x5ac0ee89df09ba 0x125424340279202 0x9c0b780590a46) (w 0x5ac073841f0842 0x3dc480800709ba 0x11242038052804f 0x1400e80f7000e))) (q (q (w 0x1dcc0a2876e805b 0xa4401780318eda 0x40431580ba8067 0x71c0e480310206) (w 0xec27781ff0b2e 0x5b4126802502a2 0x27c00b8033042a 0x354003811d0ba6)) (q (w 0x7042c681270b4a 0x74013849311b6 0x1407a802d01e6 0x5c092802a802f) (w 0x1406a8027005a 0x5241174017803a 0x61c067814301fa 0x121c22f80fe804b)))) (q (q (q (w 0x3ec0128049002a 0x5ac26e816f02f6 0x293c1fc40159202 0x34c20e810706da) (w 0x11dc0108495061a 0x5ac00a83a100b2 0x240400384dd13be 0x3406940158232)) (q (w 0x35400a81bd0232 0x3600b801d000a 0x740bd883b00e5 0x5600b800d0016) (w 0x354003812f0035 0x2c0e08645000a 0x2e00a8017001a 0x154071802f0221))) (q (q (w 0x35400385d3023a 0x3400581c10b1a 0x44c0088005003a 0x1e1488080800b) (w 0x2e07b80f902c9 0x44c006c32d0009 0x141403d811c802b 0x13d441d89f6802f)) (q (w 0x29c4282401b802a 0x5fc25381e7003b 0x9042ad4021800a 0x1f3438d802584c6) (w 0xddc39240278e6a 0xb7424c83170052 0x123c2f3804b1102 0x210c02a806f004e))))))) (q (q (q (q (q (q (w 0xf842d68887066a 0xaaa013c49310de 0x32c105804b0932 0x14143348017013e) (w 0xf8446d81c10b1a 0xae0a8849310de 0x9c01581e5094d 0xaac2ad81f0804f)) (q (w 0x99c120871b0196 0x29cc13184a7031e 0x9c39887c90fba 0x1564082802107c2) (w 0x124c43785ad110e 0x14bc4fb4021800a 0x49c301830509be 0xb60f188108057))) (q (q (w 0x15142ef80d10a71 0x27c00f82ab0002 0x49c30181e50a0a 0x6a438f849311b6) (w 0x12b425d84b10eda 0x26842b98767005a 0x20443b585ad105e 0x843b5876d0056)) (q (w 0x6c000c0050ae6 0x15842fe401b802a 0x5c1f0826700c6 0x163439f87d9094e) (w 0x5fc249886f0382 0x163411c80168043 0x5e2d688870382 0x5fc15e800704c5)))) (q (q (q (w 0x49c301849310de 0x15841334007800a 0x1c941f084a70bfa 0x1bc249886f0f3a) (w 0xbf40d2402b80c6 0x63c2b38553005f 0x1f8c5398541057a 0x1a4c00387310f92)) (q (w 0x6c28781270c06 0x1e48080150452 0xaf42a9802f0aa9 0x154a017c6030d26) (w 0xfc0d840318952 0x7cc29c803103e2 0x81c2fe85c90bba 0x141408e8811013a))) (q (q (w 0x15cc3b3871f0992 0x49c34981c10b1a 0x124c46d85ad110e 0xdcc18b81408063) (w 0x11425083a50ec6 0x173c01880551462 0x49c13686030d8a 0x1dac018c7730a82)) (q (w 0x14003871f0ece 0x1da003c01b002a 0xa40d481a305fe 0x1fa424785e71396) (w 0x16b4417873f0fb2 0x124c437817f07c2 0x272c24c815e8067 0x68c2478ad10816))))) (q (q (q (q (w 0x5c04f80cb0352 0x221c2828239066a 0xf8446d85ad105e 0xde249886f02fe) (w 0x27c02284990aa5 0x124c46d81270d26 0x98c0a980370a82 0x124c437803304ce)) (q (w 0x82c017403382fe 0x1f243f18541094e 0x49c28780330e62 0xd2c0524037800a) (w 0x8dc127864f0abe 0x7c2f3403b814e 0x474109803b0302 0x1a940e0858d0a0a))) (q (q (w 0x1b424988db0a72 0x49c34985ad105e 0x93c2a8864e8077 0xe411b84370eca) (w 0x15403480631462 0x14e403680a70076 0x1dcc4d085410eda 0x1c7c3b3876b048e)) (q (w 0x1a4c41788db006e 0x1c09385ad0926 0x1e00d8015000a 0xde44f083a505a5) (w 0x15400284a106ea 0x241c1d28012802b 0x1a009c0551462 0xec43ef40078226)))) (q (q (q (w 0xe61d8876e8037 0xb741bc8aa51101 0xc3c4b686ab03d2 0xf602a85ad105e) (w 0x17a01fc5ed0b59 0x47406482610a02 0x18740be81e70a0a 0x124c46d81c10b1a)) (q (w 0x156c2b0807c8083 0x21bc02081f100c6 0x12442d68493110e 0x129c38d85fd0b7a) (w 0x1324003824d000a 0x1412020c7c90e62 0x1bd406384a703ca 0x1f2020c0050082))) (q (q (w 0x5401540438192 0x10c4ea84b105ba 0x174253820b040e 0x93400b806900c6) (w 0x5fc264800d000e 0x16b441781c10ca2 0x14020849310de 0x68410288c0802b)) (q (w 0x540dd887b0156 0x1c48080050082 0x17341014015801a 0x1c7c018800c8057) (w 0x1400a876b0ece 0x28c427580188063 0x15240f684d500aa 0x2ac50d81a1040a)))))) (q (q (q (q (q (w 0xc40dd887b09ea 0x1400a85ad110e 0x5600680071202 0x1c6c00e81e70049) (w 0x21bc003824d094e 0x1f2439880050926 0x5401b800c8033 0x15640bf8026803b)) (q (w 0x5400c801d004b 0x27c2904019800a 0x7bc28281a90346 0x236c2d68887007e) (w 0x20bc009401d8926 0xea009c76d0b5a 0x1dcc00982470a82 0x1d9c38f849311b6))) (q (q (w 0x4e3b689a10ed6 0xb74269802d0bcd 0xe941b98375062e 0x7402a8a31120e) (w 0x16b43378573049a 0x1db44d0876b0ece 0x148400f84b0803b 0x47404f82130816)) (q (w 0x20bc0e0858d0a0a 0x7e24988db0b5a 0x79c0f280290961 0x74103871b003e) (w 0x26843b680130ab2 0x6438f87670ed6 0x3400a85ad105e 0x44c003824d000a)))) (q (q (q (w 0x36538811a800f 0x4e00380d51175 0x256c2ad81d3008d 0x180400480970e22) (w 0xe9451187b100f2 0x4c02a805d0daa 0x247c28784c9049a 0x1f8c3e487311202)) (q (w 0x35400281ad0f42 0x15040174009800e 0x4c400800c8027 0x1f8c0048a73031e) (w 0x8a428787310f92 0x2600380d51202 0x17436086d10089 0x55424b8044801b))) (q (q (w 0xe941ba82dd11ba 0x5c02a8021001a 0x3242d6882f0992 0x31c37580050ba6) (w 0x140d680090ba6 0x1d92004c00701aa 0x105c4a2842b073a 0x288c1b98763062e)) (q (w 0x22d41d2811d00aa 0x1d84362858d0c8a 0x1dcc0d6826d0382 0x35448080050012) (w 0x8440154009800e 0x20dc01a855b054a 0x221c26480210326 0x4742e980c90b5a))))) (q (q (q (q (w 0x5fc06a81c10b1a 0x24003801b000a 0x140048039000a 0xdd402a803e8013) (w 0x81416d842309d6 0x107c1a7833907da 0x7dc2b685690156 0x13d400188670342)) (q (w 0xcb4480800510f6 0xe00380050012 0xcc06a8a710ba5 0x2600380050006) (w 0x174c06380250de9 0x1c004800501aa 0x84401e40098006 0x28cc174800a801b))) (q (q (w 0xdd41b981bb067a 0xe9400089470112 0x1dac4d0800d0ede 0x1d842d786c50eda) (w 0x35408e8055035a 0x142b985b3000e 0x12c2000c0090006 0x79428e8317155e)) (q (w 0x8c270893903d2 0x197c093867f0ede 0x26842d581970926 0x1dcc02a876d0ed6) (w 0x2c1d2800e8017 0x1b143b080550002 0x1dac2d781ad023a 0x16cc32f80091342)))) (w 0xc06a85730926 0x440898005000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h28 h31 h32 h55 h59 h60 h61 h76 h79 h95 h96 h97 h107 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2521993 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1180 u95 95) u119 119),(R u60 Z2240 60),Z3613⟩,⟨(R Z347 u79 79),Z1481,Z2472,Z3827⟩,⟨Z692,Z1824,Z2793,Z3943⟩,⟨Z936,Z2017,Z3325,(R Z4059 u115 115)⟩⟩,⟨⟨(R u1 Z104 1),Z1212,Z2320,Z3649⟩,⟨(R u1 Z421 1),(R u32 Z1513 32),(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R (R u15 Z750 15) u31 31),Z1868,Z2898,(R Z3984 u91 91)⟩,⟨Z1023,Z2045,Z3439,(R Z4108 u115 115)⟩⟩,⟨⟨(R u1 Z212 1),Z1251,Z2345,Z3733⟩,⟨(R u15 Z513 15),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2670,Z3898⟩,⟨(R u32 Z794 32),(R u34 Z1906 34),(R u60 Z2966 60),Z4016⟩,⟨Z1072,Z2074,Z3498,Z4136⟩⟩,⟨⟨Z310,Z1355,Z2374,Z3789⟩,⟨(R u15 Z630 15),Z1765,Z2755,(R Z3920 u76 76)⟩,⟨(R u82 Z901 82),Z1971,(R (R Z3200 u61 61) u64 64),(R Z4038 u91 91)⟩,⟨Z1129,(R u98 Z2145 98),Z3560,(R (R Z4155 u115 115) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1186,(R u107 Z2250 107),Z3617⟩,⟨Z387,(R (R Z1496 u95 95) u125 125),(R (R Z2484 u111 111) u128 128),Z3832⟩,⟨Z713,(R u98 Z1836 98),Z2802,Z3951⟩,⟨Z949,Z2025,Z3333,Z4064⟩⟩,⟨⟨(R u65 Z126 65),Z1224,(R (R Z2328 u111 111) u125 125),Z3663⟩,⟨(R u65 Z440 65),Z1525,Z2598,Z3875⟩,⟨(R u32 (R u15 Z780 15) 32),Z1880,(R (R Z2909 u119 119) u128 128),Z3997⟩,⟨Z1039,Z2052,Z3460,Z4113⟩⟩,⟨⟨(R u65 Z233 65),Z1267,Z2358,Z3756⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1668 1) 34),Z2700,Z3904⟩,⟨Z818,(R u34 Z1917 34),Z3010,Z4022⟩,⟨(R u18 Z1082 18),(R u107 Z2091 107),Z3517,(R Z4141 u115 115)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1367 u31 31) u59 59),(R u63 Z2385 63),Z3801⟩,⟨(R u15 Z634 15),Z1779,Z2762,(R Z3926 u76 76)⟩,⟨(R u82 Z907 82),Z1985,(R (R Z3225 u125 125) u128 128),(R Z4043 u91 91)⟩,⟨Z1141,(R u98 Z2157 98),Z3574,Z4161⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1191 32),Z2285,Z3632⟩,⟨Z403,Z1500,Z2511,Z3854⟩,⟨(R u15 Z725 15),(R u98 Z1840 98),Z2871,(R Z3955 u115 115)⟩,⟨(R u18 Z971 18),Z2031,Z3341,(R Z4091 u115 115)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2332,Z3688⟩,⟨(R u65 Z449 65),Z1536,(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨(R u15 Z784 15),Z1893,Z2921,(R Z4005 u115 115)⟩,⟨Z1048,Z2056,Z3465,(R Z4127 u115 115)⟩⟩,⟨⟨Z287,(R u18 Z1297 18),Z2363,Z3762⟩,⟨(R Z588 u28 28),(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3910⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4027⟩,⟨(R u18 Z1094 18),(R u34 Z2119 34),Z3538,Z4145⟩⟩,⟨⟨Z323,Z1452,(R u63 (R u15 Z2398 15) 63),Z3808⟩,⟨Z652,Z1799,Z2778,(R Z3932 u76 76)⟩,⟨(R u82 Z914 82),(R Z2006 u111 111),(R Z3229 u128 128),(R (R Z4047 u91 91) u121 121)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u123 (R u107 Z2199 107) 123),Z3579,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1199 32),(R Z2302 u61 61),Z3639⟩,⟨(R u1 Z411 1),(R u32 Z1504 32),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨(R (R u15 Z745 15) u31 31),Z1854,(R (R Z2880 u55 55) u64 64),Z3960⟩,⟨(R u82 Z999 82),Z2041,Z3417,Z4104⟩⟩,⟨⟨(R u1 Z205 1),Z1242,Z2341,Z3703⟩,⟨Z469,(R u32 Z1620 32),(R u60 Z2655 60),Z3885⟩,⟨Z788,(R Z1900 u97 97),(R (R Z2934 u59 59) u61 61),Z4010⟩,⟨Z1063,Z2060,Z3491,Z4132⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1319 82),Z2368,Z3773⟩,⟨(R u15 Z620 15),(R u98 Z1742 98),(R (R Z2748 u119 119) u125 125),Z3914⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),Z3177,(R Z4031 u121 121)⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),Z3546,Z4151⟩⟩,⟨⟨Z333,(R (R Z1470 u31 31) u61 61),(R Z2456 u64 64),Z3816⟩,⟨Z664,(R u34 Z1811 34),Z2783,(R Z3936 u76 76)⟩,⟨Z924,Z2011,Z3319,Z4055⟩,⟨(R Z1176 u95 95),(R (R u107 Z2218 107) u111 111),Z3594,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1181 u95 95) u119 119),(R u60 Z2242 60),Z3614⟩,⟨(R Z348 u79 79),Z1490,Z2474,Z3828⟩,⟨Z695,(R u98 Z1826 98),Z2794,(R Z3944 u91 91)⟩,⟨Z937,Z2019,Z3327,Z4060⟩⟩,⟨⟨(R u65 Z116 65),Z1214,(R (R Z2323 u111 111) u125 125),Z3651⟩,⟨(R u1 Z423 1),(R u32 Z1514 32),(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨Z777,Z1872,Z2901,Z3985⟩,⟨Z1027,Z2046,Z3445,Z4109⟩⟩,⟨⟨(R u1 Z213 1),Z1254,Z2354,Z3735⟩,⟨Z515,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2692,Z3900⟩,⟨Z795,(R u34 Z1910 34),(R u60 Z2968 60),(R Z4017 u91 91)⟩,⟨Z1074,Z2083,Z3500,Z4137⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2375,Z3792⟩,⟨(R u15 Z631 15),(R Z1768 u43 43),Z2756,(R Z3922 u76 76)⟩,⟨(R u82 Z902 82),(R Z1979 u55 55),(R (R Z3201 u61 61) u64 64),(R Z4040 u91 91)⟩,⟨Z1130,(R u98 Z2148 98),Z3561,(R Z4157 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1187 32),(R u107 Z2254 107),Z3618⟩,⟨Z395,(R (R Z1497 u95 95) u125 125),(R (R Z2485 u111 111) u128 128),Z3833⟩,⟨Z717,(R u98 Z1837 98),Z2804,Z3952⟩,⟨(R (R Z965 u91 91) u115 115),Z2026,Z3335,Z4079⟩⟩,⟨⟨(R u65 Z127 65),Z1227,Z2329,Z3665⟩,⟨(R u65 Z443 65),Z1532,(R (R Z2615 u55 55) u59 59),Z3876⟩,⟨(R u15 Z781 15),Z1881,(R (R Z2910 u119 119) u128 128),Z3999⟩,⟨Z1043,Z2053,Z3462,Z4124⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1285 u91 91) u121 121),Z2359,Z3758⟩,⟨(R u15 Z529 15),(R u34 (R u1 Z1669 1) 34),Z2707,Z3906⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u34 Z1922 34),(R (R Z3013 u121 121) u124 124),Z4024⟩,⟨(R u18 Z1083 18),(R u107 Z2103 107),Z3521,(R Z4142 u115 115)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),(R u63 Z2390 63),Z3803⟩,⟨Z643,(R u107 Z1781 107),Z2767,(R Z3928 u76 76)⟩,⟨(R u82 Z909 82),Z1988,(R (R Z3226 u125 125) u128 128),(R (R Z4044 u91 91) u115 115)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2158 98),Z3575,(R Z4162 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1192,(R Z2297 u61 61),Z3633⟩,⟨Z404,(R u32 Z1501 32),Z2512,Z3858⟩,⟨(R u15 Z729 15),(R u98 Z1841 98),Z2872,Z3956⟩,⟨(R u18 Z982 18),Z2034,Z3384,Z4093⟩⟩,⟨⟨Z139,Z1236,Z2333,Z3690⟩,⟨(R u65 Z450 65),Z1546,Z2647,Z3882⟩,⟨(R u32 (R u15 Z785 15) 32),Z1894,Z2922,(R Z4006 u115 115)⟩,⟨Z1051,Z2057,Z3467,Z4128⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1305 18),Z2364,Z3763⟩,⟨(R Z590 u28 28),(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3911⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),(R Z4028 u115 115)⟩,⟨(R u18 Z1095 18),(R u34 Z2122 34),Z3539,Z4146⟩⟩,⟨⟨Z329,Z1453,(R u63 (R u15 Z2402 15) 63),Z3809⟩,⟨Z653,(R u34 Z1801 34),Z2779,(R Z3933 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2008 u111 111) u119 119),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4049 u91 91)⟩,⟨Z1156,(R u123 (R u107 Z2204 107) 123),Z3589,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1200 32),Z2307,Z3641⟩,⟨(R u1 Z414 1),Z1506,(R u34 (R u18 Z2560 18) 34),Z3862⟩,⟨(R (R u15 Z747 15) u31 31),Z1860,(R (R Z2881 u55 55) u64 64),Z3981⟩,⟨(R u82 Z1000 82),Z2042,Z3424,Z4105⟩⟩,⟨⟨(R u1 Z206 1),Z1245,Z2342,Z3704⟩,⟨(R Z483 u2 2),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u60 Z2656 60),Z3886⟩,⟨(R u32 Z789 32),(R Z1901 u97 97),(R (R Z2935 u59 59) u61 61),(R Z4011 u121 121)⟩,⟨Z1064,Z2063,Z3493,Z4133⟩⟩,⟨⟨Z307,(R u82 Z1322 82),Z2369,Z3774⟩,⟨(R u15 Z621 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2750 u119 119) u125 125),(R Z3915 u121 121)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1958,Z3197,Z4033⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3550,Z4152⟩⟩,⟨⟨Z336,(R (R Z1471 u31 31) u61 61),(R Z2458 u64 64),Z3817⟩,⟨(R Z665 u79 79),(R u34 Z1812 34),Z2787,(R (R Z3937 u76 76) u121 121)⟩,⟨Z926,Z2013,Z3321,Z4056⟩,⟨(R (R Z1177 u95 95) u119 119),Z2223,Z3595,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,(R u60 Z2243 60),Z3615⟩,⟨Z363,(R Z1494 u95 95),Z2476,Z3829⟩,⟨Z700,(R u98 Z1827 98),Z2799,Z3945⟩,⟨Z938,Z2020,Z3328,Z4061⟩⟩,⟨⟨(R u65 Z117 65),Z1215,(R (R Z2325 u111 111) u125 125),Z3654⟩,⟨(R u1 Z424 1),(R u32 Z1515 32),(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨(R u15 Z778 15),Z1874,(R (R Z2906 u119 119) u128 128),Z3993⟩,⟨Z1032,Z2047,Z3451,Z4110⟩⟩,⟨⟨(R u65 Z231 65),Z1256,Z2356,Z3739⟩,⟨(R u15 Z517 15),(R u34 (R u1 Z1663 1) 34),(R (R Z2695 u115 115) u124 124),(R Z3901 u91 91)⟩,⟨(R u32 Z796 32),(R u34 Z1911 34),(R u60 Z2969 60),Z4018⟩,⟨(R u18 Z1077 18),(R Z2086 u43 43),Z3505,(R Z4138 u121 121)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2377,Z3794⟩,⟨(R u15 Z632 15),(R Z1770 u43 43),Z2757,(R (R Z3923 u76 76) u91 91)⟩,⟨(R u82 Z903 82),(R Z1982 u55 55),Z3223,(R Z4041 u91 91)⟩,⟨Z1132,(R u98 Z2151 98),Z3564,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1189,Z2276,Z3619⟩,⟨Z399,(R Z1498 u125 125),(R (R Z2486 u111 111) u128 128),Z3835⟩,⟨Z720,(R u98 Z1838 98),Z2805,Z3953⟩,⟨(R (R Z967 u91 91) u115 115),Z2028,Z3337,Z4085⟩⟩,⟨⟨(R u65 Z128 65),(R Z1229 u96 96),Z2330,Z3684⟩,⟨(R u65 Z446 65),Z1533,(R (R Z2616 u55 55) u59 59),Z3879⟩,⟨(R u15 Z782 15),Z1886,(R Z2911 u128 128),Z4000⟩,⟨Z1044,Z2054,Z3463,Z4125⟩⟩,⟨⟨(R u65 Z238 65),Z1288,Z2361,Z3759⟩,⟨(R Z536 u43 43),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),(R u98 Z1932 98),(R (R Z3015 u121 121) u124 124),Z4025⟩,⟨(R u18 Z1087 18),(R (R Z2115 u97 97) u121 121),Z3524,Z4143⟩⟩,⟨⟨Z319,(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),(R u63 (R u15 Z2392 15) 63),Z3805⟩,⟨Z650,(R u107 Z1790 107),Z2768,(R Z3930 u76 76)⟩,⟨(R u82 Z910 82),Z1997,(R (R Z3227 u125 125) u128 128),(R Z4045 u91 91)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),Z3577,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u32 Z1196 32),(R Z2299 u61 61),Z3635⟩,⟨Z405,(R u32 Z1502 32),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3859⟩,⟨(R u15 Z735 15),Z1850,Z2875,Z3957⟩,⟨(R u18 Z983 18),Z2039,Z3385,Z4095⟩⟩,⟨⟨Z159,Z1239,Z2335,Z3692⟩,⟨(R u65 Z452 65),(R Z1547 u96 96),(R u60 Z2652 60),Z3883⟩,⟨(R u15 Z786 15),Z1898,Z2932,Z4007⟩,⟨Z1053,Z2058,Z3488,Z4129⟩⟩,⟨⟨Z300,(R u18 Z1306 18),Z2365,Z3764⟩,⟨Z618,(R u98 Z1739 98),Z2736,(R Z3912 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4029⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),Z3540,(R Z4147 u121 121)⟩⟩,⟨⟨Z330,Z1464,Z2435,Z3810⟩,⟨Z654,(R u34 Z1802 34),Z2781,(R (R Z3934 u76 76) u115 115)⟩,⟨Z917,(R (R Z2009 u111 111) u119 119),Z3317,Z4051⟩,⟨Z1158,(R u123 (R u107 Z2210 107) 123),Z3591,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1202 32),Z2309,Z3642⟩,⟨(R u1 Z417 1),Z1510,(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨(R (R u15 Z748 15) u31 31),Z1866,(R (R Z2883 u55 55) u64 64),Z3982⟩,⟨(R u82 Z1009 82),Z2043,Z3432,Z4106⟩⟩,⟨⟨(R u1 Z207 1),Z1247,Z2343,Z3706⟩,⟨(R Z484 u2 2),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u60 Z2664 60),(R Z3895 u76 76)⟩,⟨Z790,(R Z1903 u97 97),(R (R Z2938 u59 59) u61 61),(R Z4012 u121 121)⟩,⟨Z1069,Z2064,Z3495,Z4134⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1323 82),Z2370,Z3784⟩,⟨(R u15 Z622 15),Z1746,(R (R Z2752 u119 119) u125 125),Z3917⟩,⟨(R u82 (R u65 Z866 65) 82),Z1962,(R (R Z3198 u61 61) u64 64),(R Z4034 u91 91)⟩,⟨(R u82 Z1115 82),(R u34 Z2135 34),Z3553,(R Z4153 u115 115)⟩⟩,⟨⟨Z342,(R (R Z1473 u31 31) u61 61),(R Z2459 u64 64),Z3823⟩,⟨(R Z666 u79 79),(R u34 Z1813 34),Z2788,(R Z3939 u76 76)⟩,⟨Z934,Z2014,Z3323,Z4057⟩,⟨(R Z1178 u119 119),(R u60 Z2235 60),Z3596,(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1184 32),(R Z2245 u43 43),Z3616⟩,⟨Z384,(R (R Z1495 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3830⟩,⟨Z701,(R u98 Z1828 98),Z2800,Z3949⟩,⟨Z940,Z2021,Z3331,(R Z4062 u121 121)⟩⟩,⟨⟨(R u65 Z125 65),Z1218,(R (R Z2326 u111 111) u125 125),Z3661⟩,⟨(R u1 Z426 1),(R u32 Z1516 32),Z2597,Z3874⟩,⟨(R u15 Z779 15),Z1875,(R (R Z2907 u119 119) u128 128),Z3994⟩,⟨Z1038,Z2051,Z3452,(R Z4111 u121 121)⟩⟩,⟨⟨(R u65 Z232 65),Z1260,Z2357,Z3745⟩,⟨(R u15 Z518 15),(R u34 (R u1 Z1666 1) 34),(R (R Z2697 u115 115) u124 124),Z3902⟩,⟨(R u32 Z797 32),(R u34 Z1916 34),(R u60 Z2981 60),Z4020⟩,⟨(R u18 Z1081 18),(R Z2088 u43 43),Z3506,Z4140⟩⟩,⟨⟨Z316,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2380,Z3800⟩,⟨(R u15 Z633 15),(R u107 Z1777 107),Z2761,(R Z3924 u76 76)⟩,⟨(R u82 Z906 82),(R Z1983 u55 55),(R (R Z3224 u125 125) u128 128),(R Z4042 u91 91)⟩,⟨Z1135,(R u98 Z2154 98),Z3572,(R Z4159 u121 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1190 32),Z2281,Z3620⟩,⟨Z400,(R (R Z1499 u95 95) u125 125),Z2499,Z3837⟩,⟨Z723,(R u98 Z1839 98),Z2859,Z3954⟩,⟨Z970,Z2029,Z3339,Z4088⟩⟩,⟨⟨(R u65 Z129 65),(R Z1234 u96 96),Z2331,Z3686⟩,⟨(R u65 Z447 65),Z1535,(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨(R u32 (R u15 Z783 15) 32),Z1892,Z2920,Z4002⟩,⟨Z1046,Z2055,Z3464,Z4126⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1293 18),Z2362,Z3760⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3909⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),(R u60 Z3085 60),Z4026⟩,⟨(R u18 Z1089 18),Z2117,Z3536,Z4144⟩⟩,⟨⟨(R u15 Z320 15),Z1447,(R u63 Z2396 63),Z3806⟩,⟨Z651,(R (R Z1795 u97 97) u115 115),Z2776,(R Z3931 u76 76)⟩,⟨(R u82 Z912 82),(R (R Z2005 u111 111) u119 119),(R Z3228 u125 125),(R Z4046 u91 91)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u107 Z2198 107),Z3578,(R Z4166 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1197 32),(R Z2300 u61 61),Z3637⟩,⟨Z406,(R u32 Z1503 32),(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨(R u15 Z737 15),Z1852,Z2878,(R Z3958 u121 121)⟩,⟨(R u82 Z997 82),Z2040,Z3412,(R Z4097 u121 121)⟩⟩,⟨⟨Z194,Z1241,Z2339,Z3697⟩,⟨Z455,(R Z1552 u96 96),Z2653,Z3884⟩,⟨(R u32 (R u15 Z787 15) 32),(R Z1899 u97 97),(R (R Z2933 u59 59) u61 61),Z4009⟩,⟨Z1058,Z2059,Z3489,(R Z4130 u121 121)⟩⟩,⟨⟨(R u15 Z302 15),(R Z1311 u28 28),Z2367,Z3765⟩,⟨(R u15 Z619 15),(R u98 Z1740 98),(R (R Z2747 u119 119) u125 125),Z3913⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1944 98),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4030⟩,⟨(R u82 Z1107 82),(R u34 Z2128 34),Z3543,(R Z4148 u121 121)⟩⟩,⟨⟨Z332,(R (R Z1469 u31 31) u61 61),Z2446,Z3813⟩,⟨Z663,(R u34 Z1810 34),Z2782,(R Z3935 u76 76)⟩,⟨Z922,(R (R Z2010 u111 111) u119 119),Z3318,Z4053⟩,⟨Z1161,(R u123 (R u107 Z2212 107) 123),Z3593,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1205,Z2311,Z3644⟩,⟨(R u1 Z420 1),(R u32 Z1512 32),(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨(R (R u15 Z749 15) u31 31),Z1867,(R (R Z2884 u55 55) u64 64),(R Z3983 u91 91)⟩,⟨Z1021,Z2044,Z3437,Z4107⟩⟩,⟨⟨(R u1 Z211 1),Z1248,Z2344,Z3732⟩,⟨Z512,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u60 Z2665 60),Z3896⟩,⟨(R u32 Z793 32),Z1905,Z2965,Z4015⟩,⟨Z1070,Z2070,Z3496,(R Z4135 u115 115)⟩⟩,⟨⟨(R u15 Z309 15),(R u82 Z1332 82),Z2371,Z3787⟩,⟨Z628,Z1752,Z2753,(R Z3918 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1965,(R (R Z3199 u61 61) u64 64),(R Z4036 u91 91)⟩,⟨(R u82 Z1120 82),(R u34 Z2137 34),Z3559,(R Z4154 u115 115)⟩⟩,⟨⟨Z345,Z1478,(R Z2460 u64 64),Z3826⟩,⟨Z671,(R u34 Z1815 34),Z2789,Z3941⟩,⟨Z935,Z2016,Z3324,Z4058⟩,⟨(R (R Z1179 u95 95) u119 119),(R u60 Z2239 60),Z3602,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
