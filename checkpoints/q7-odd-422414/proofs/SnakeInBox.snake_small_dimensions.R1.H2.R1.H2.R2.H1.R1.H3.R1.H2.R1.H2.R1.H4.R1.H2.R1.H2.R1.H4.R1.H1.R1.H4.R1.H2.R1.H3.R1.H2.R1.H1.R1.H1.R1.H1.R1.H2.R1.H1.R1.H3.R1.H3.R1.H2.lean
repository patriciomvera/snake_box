import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2545692 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279077) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225878437907) (lf 12617996333166656798742) (lf 3350935)) (node (lf 9731956875) (lf 864792845495992488) (lf 778319) (lf 3285391)) (node (lf 14698373275) (lf 811075) (lf 129757943038128) (lf 100066027552796)) (node (lf 15637749927) (lf 14027432077) (lf 139104597278908) (lf 12214681654))) (node (node (lf 10134560903) (lf 3825639475) (lf 8120901705) (lf 3424585)) (node (lf 10403111059) (lf 103366643761306) (lf 1876069) (lf 3219847)) (node (lf 1269903) (lf 98531217785703672605851654) (lf 66528306159701) (lf 12214255651)) (node (lf 102266125508770) (lf 5436465169) (lf 3350935) (lf 12885450816))) (node (node (lf 1138699) (lf 31339772698647) (lf 121510733439131) (lf 3490135)) (node (lf 47832446984199) (lf 95509714816837451367415836) (lf 1612345298024710182) (lf 102264245534736)) (node (lf 1859747) (lf 13490512009) (lf 9298276040562678857908) (lf 1335398)) (node (lf 11879686285) (lf 102157552558725185994768402) (lf 3522845) (lf 868419))) (node (node (lf 15944059559947) (lf 35737953558553) (lf 6241755165) (lf 3424615)) (node (lf 50029725442067) (lf 7084401006900703232156) (lf 1941613) (lf 12214255640)) (node (lf 56628003266567) (lf 13691871370) (lf 136904768684216) (lf 827438)) (node (lf 35737416622097) (lf 6241820755) (lf 3162419) (lf 14362132566)))) (node (node (node (node (lf 1204363) (lf 16912449637) (lf 1204363) (lf 1204363)) (lf 102816619602099) (lf 118761685926038) (lf 3473729)) (node (lf 10035244958226898321416) (lf 33539064487979) (lf 6241853521) (lf 3424627)) (node (lf 1286173) (lf 1876169) (lf 1666395641519816754) (lf 10469621788)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 25636634718) (lf 105565599039546))) (node (node (lf 11208351879) (lf 3825639445) (lf 136903762043081) (lf 3440975)) (node (lf 14161240211) (lf 35738222026805) (lf 958565) (lf 3359103)) (node (lf 1581213) (lf 5436416071) (lf 112434676557187076642734132) (lf 12885426211)) (node (lf 4094009387) (lf 14027432081) (lf 3547567) (lf 12885729344))) (node (node (lf 2885902347) (lf 1396146124410372118) (lf 120960977617050) (lf 3490139)) (node (lf 118209782145171) (lf 139101174472891) (lf 13282128667113555558440) (lf 117657408552976)) (node (lf 1417379) (lf 14564270217) (lf 13872528070710125199448) (lf 16241680498)) (node (lf 8707709976289488486540) (lf 133605092925651) (lf 3260709) (lf 14362001486))) (node (node (lf 95118293049483) (lf 35737953542169) (lf 139103053766861) (lf 3309929)) (node (lf 50031738707979) (lf 35738222010417) (lf 13429788191944442740780) (lf 639000)) (node (lf 92370185240710) (lf 6241755211) (lf 68727329366077) (lf 16241279022)) (node (lf 11879686289) (lf 7852499029) (lf 3408183) (lf 138552827412566)))) (node (node (node (node (lf 1105927) (lf 16643981414) (lf 1105927) (lf 1105927)) (lf 133603213631667) (lf 1777753) (lf 3178821)) (node (lf 7674638247921714299016) (lf 1414163272303001626) (lf 1585337443887579224) (lf 3277173)) (node (lf 10478020865789331144716) (lf 125358554317000) (lf 134156727894226) (lf 15369207836)) (node (lf 32438747504683) (lf 43435743043599) (lf 1056889) (lf 119859250413626))) (node (node (lf 13356032135) (lf 12685058227) (lf 51133398278219) (lf 3211601)) (node (lf 116558702747794) (lf 68723570860085) (lf 2007269) (lf 3473791)) (node (lf 1335331) (lf 7047094345) (lf 139104664576213) (lf 1335374)) (node (lf 3288702989) (lf 50033618231379) (lf 3490065) (lf 133053792796736))) (node (node (lf 13624254603) (lf 101167352135846) (lf 6241869909) (lf 3375457)) (node (lf 118209782145159) (lf 139100906021037) (lf 136904835670185) (lf 9664544784)) (node (lf 1876137) (lf 50033081294923) (lf 136905641238745) (lf 16912769148)) (node (lf 1360113478899417102) (lf 133605092909203) (lf 3260711) (lf 835662))) (node (node (lf 918828892453707914) (lf 66524816023577) (lf 139103053652125) (lf 3441003)) (node (lf 12550643867) (lf 1441222253865271344) (lf 1135037413527748780) (lf 835608)) (node (lf 2751782921) (lf 5436448781) (lf 14020102025498824769596) (lf 105565330604086)) (node (lf 1466419) (lf 14832836821) (lf 3522871) (lf 14630600794)))) (node (node (node (node (lf 2617368583) (lf 16912449642) (lf 2617368583) (lf 2617368583)) (lf 8929061901273753084066) (lf 5973401625) (lf 3293509)) (node (lf 3422773267) (lf 103916399648923) (lf 1859683) (lf 3375481)) (node (lf 14832345243) (lf 47834057990151) (lf 1099011914909499570) (lf 136349911810076)) (node (lf 58827831894059) (lf 12322848423038629232654) (lf 3187075) (lf 12483117114))) (node (node (lf 110510650499207) (lf 16443220149) (lf 12765570287955625000986) (lf 3342675)) (node (lf 47830433718291) (lf 68723839311925) (lf 56631493189671) (lf 85771570872336)) (node (lf 811043) (lf 99135754527527676485877768) (lf 139104664330421) (lf 14631067738)) (node (lf 12684992683) (lf 63228026216531) (lf 3162395) (lf 14362001475))) (node (node (lf 13624369291) (lf 100617260679318) (lf 68725718605853) (lf 3514795)) (node (lf 48932092846089) (lf 139101174472877) (lf 1630362445917470794) (lf 10469212184)) (node (lf 1026919682631073954) (lf 58829174300683) (lf 136905574121688) (lf 548910)) (node (lf 35737416622125) (lf 1089988771796639890) (lf 3457327) (lf 16912449614))) (node (node (lf 43431850270727) (lf 136902151184567) (lf 1135028616763637916) (lf 3178861)) (node (lf 12550627475) (lf 106115490054320) (lf 1908945) (lf 16912449560)) (node (lf 7046897705) (lf 14832738507) (lf 139104664395965) (lf 119858981978166)) (node (lf 63225475784723) (lf 1761367) (lf 3473723) (lf 835685))))) (node (node (node (node (node (lf 1138823) (lf 16242221170) (lf 1138823) (lf 1138823)) (lf 92484965266054652776169490) (lf 12617996332616565440534) (lf 3375425)) (node (lf 9731956871) (lf 1116994424628740264) (lf 6376087639) (lf 3482023)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 1990771) (lf 102265050841116)) (node (lf 12416589993) (lf 15906611405) (lf 139104060407996) (lf 133053121708086))) (node (node (lf 11208302727) (lf 4094074931) (lf 5973286937) (lf 3244363)) (node (lf 12013723795) (lf 846779546229620890) (lf 827491) (lf 3375485)) (node (lf 1237135) (lf 118210990497927) (lf 66528306159669) (lf 12215148598)) (node (lf 94569476931722) (lf 5436448785) (lf 3449251) (lf 12885540928))) (node (node (lf 1812062219) (lf 1396146674501828646) (lf 121510733373595) (lf 3539287)) (node (lf 10256777027746147745798) (lf 106115557187765) (lf 1908841) (lf 105562780467216)) (node (lf 434221) (lf 14564335817) (lf 2039929) (lf 868387)) (node (lf 15906250925) (lf 102158438002440724053245970) (lf 3178789) (lf 16241279043))) (node (node (lf 24740957921293) (lf 66524816023607) (lf 8389369885) (lf 3457383)) (node (lf 32437539397643) (lf 9298010295745849426076) (lf 68726792478797) (lf 12482723864)) (node (lf 88858040197222780681601030) (lf 14631395466) (lf 1121530463204868280) (lf 1876014)) (node (lf 35737416572945) (lf 7852433491) (lf 3277107) (lf 14362165334)))) (node (node (node (node (lf 1335435) (lf 16913309820) (lf 1335435) (lf 1335435)) (lf 133602945179827) (lf 972895731106496662) (lf 3506497)) (node (lf 10035389090457605750796) (lf 33539064422427) (lf 8657805393) (lf 3473779)) (node (lf 51129237069845) (lf 1745101) (lf 1666395641519685682) (lf 117658213859356)) (node (lf 15637749897) (lf 44535523139655) (lf 8658067577) (lf 12482797626))) (node (node (lf 13355835527) (lf 7852204085) (lf 119311374647496) (lf 3457359)) (node (lf 14161436819) (lf 35738222026797) (lf 1876195) (lf 3383707)) (node (lf 1581201) (lf 5973286983) (lf 139104933028083) (lf 12886237248)) (node (lf 3020251149) (lf 14027399313) (lf 3383707) (lf 15369502784))) (node (node (lf 5033385995) (lf 101717107957911) (lf 120960977551514) (lf 3539291)) (node (lf 12282159239) (lf 103916399665309) (lf 13282196222757233557544) (lf 119856431841296)) (node (lf 1482915) (lf 15638012041) (lf 13872528070710125199416) (lf 16643981347)) (node (lf 26941189349415) (lf 133605361361107) (lf 3309861) (lf 14630469710))) (node (node (lf 112710479126669) (lf 66524816023605) (lf 121510733389981) (lf 3342697)) (node (lf 10404368996933625331722) (lf 11806492703664571351088) (lf 16980484301) (lf 14362001432)) (node (lf 100066766635142) (lf 7315497035) (lf 68727329235005) (lf 16643981358)) (node (lf 12953460905) (lf 14564368595) (lf 3424567) (lf 14630559834)))) (node (node (node (node (lf 1006706695) (lf 16912449638) (lf 1006706695) (lf 1006706695)) (lf 133602945163411) (lf 5973401685) (lf 3195205)) (node (lf 1204243) (lf 1414163272302936090) (lf 1585337443887579216) (lf 3309941)) (node (lf 10478164980977407000588) (lf 1630279) (lf 134156727894194) (lf 10469818396)) (node (lf 58827026571307) (lf 12322848423588720623686) (lf 8658034753) (lf 12483076154))) (node (node (lf 7305658333200028598407) (lf 16443154611) (lf 51133398278171) (lf 3162451)) (node (lf 116560313360530) (lf 68723570860077) (lf 57731273482311) (lf 3506559)) (node (lf 319523) (lf 7047159881) (lf 139104664576181) (lf 14362001443)) (node (lf 7315267629) (lf 63227757764691) (lf 3162391) (lf 136352327729216))) (node (node (lf 11476787339) (lf 101167352135830) (lf 6241869901) (lf 3408225)) (node (lf 963870385950048390) (lf 139100906021021) (lf 1117020815994978472) (lf 133050571571216)) (node (lf 1482925) (lf 58829174317131) (lf 136905641238713) (lf 12214255662)) (node (lf 1360113478899384334) (lf 133605361344659) (lf 3359023) (lf 868430))) (node (node (lf 1171471) (lf 106115288719541) (lf 1135028616763703500) (lf 3457387)) (node (lf 14698127515) (lf 12953559225) (lf 1941737) (lf 868376)) (node (lf 7046766631) (lf 7315628109) (lf 14020102025498287898684) (lf 12214362166)) (node (lf 32439284441139) (lf 16443449557) (lf 3359035) (lf 133055537627226)))) (node (node (node (node (lf 4764852231) (lf 136355683172466) (lf 4764852231) (lf 4764852231)) (lf 8929043885775664726162) (lf 66526426882073) (lf 3342661)) (node (lf 5570256915) (lf 102816351084699) (lf 63229100089443) (lf 3424633)) (node (lf 14832607389) (lf 56630151012359) (lf 133605831098546) (lf 138548935098396)) (node (lf 58827026554891) (lf 1712209) (lf 3285391) (lf 133053390143546))) (node (node (lf 109960827576454) (lf 9002857885867424759956) (lf 12765570287955624935450) (lf 3359063)) (node (lf 30238247673863) (lf 35738221912093) (lf 1612345848116297798) (lf 10939924496)) (node (lf 1368227) (lf 14027399367) (lf 9298276040563618513076) (lf 1876003)) (node (lf 11611234445) (lf 50033618214931) (lf 3293467) (lf 14630469699))) (node (node (lf 13624500363) (lf 1515577) (lf 8389369941) (lf 3539297)) (node (lf 10330573028832560988180) (lf 139101174472861) (lf 1630362445917470762) (lf 286744)) (node (lf 1368103) (lf 99740291233316286277107722) (lf 136905574121656) (lf 639022)) (node (lf 26941189365777) (lf 1089990970819895442) (lf 3506479) (lf 119861129461846))) (node (node (lf 43433863553039) (lf 136901614297257) (lf 1135028616360984732) (lf 3244397)) (node (lf 14698111123) (lf 581699) (lf 1908913) (lf 10469269532)) (node (lf 11879653543) (lf 15906480331) (lf 139104127525053) (lf 12214640694)) (node (lf 32439284424723) (lf 47834326425623) (lf 3506491) (lf 1876070))))) (node (node (node (node (node (lf 1204359) (lf 16643981413) (lf 1204359) (lf 1204359)) (lf 92487031301390908245950482) (lf 119311441748119) (lf 3408193)) (node (lf 79174434898054) (lf 1116998273120764072) (lf 6376087631) (lf 3359091)) (node (lf 120409073868939) (lf 1679561) (lf 64329148555347) (lf 105563585773596)) (node (lf 15637815465) (lf 14832738445) (lf 1139544861982818492) (lf 136351656640566))) (node (node (lf 13355786375) (lf 7852171315) (lf 8120901657) (lf 3359055)) (node (lf 14161207443) (lf 102816283967642) (lf 860261) (lf 3391869)) (node (lf 10335993998) (lf 13423403142) (lf 112434528969722038816768052) (lf 12482723875)) (node (lf 102266058326154) (lf 5436416017) (lf 3482023) (lf 117660629778496))) (node (node (lf 2885804043) (lf 1396146674501828630) (lf 120960977617098) (lf 3359067)) (node (lf 12282159251) (lf 106115557187757) (lf 66527500755017) (lf 9664225296)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 66528305946681) (lf 1335402)) (node (lf 12684992653) (lf 102158438020455122562727954) (lf 3195173) (lf 16643981379))) (node (node (lf 86321394720907) (lf 31339772715033) (lf 105181121517887267174711324) (lf 3506535)) (node (lf 50031738724379) (lf 9298023808193998979228) (lf 68726792478765) (lf 12885426200)) (node (lf 100616656707719) (lf 1679437) (lf 2072701) (lf 835630)) (node (lf 11215908654132547092496) (lf 7852466261) (lf 3326259) (lf 133055269191766)))) (node (node (node (node (lf 1335443) (lf 868454) (lf 1335443) (lf 1335443)) (lf 133603213615283) (lf 118761685827734) (lf 3522881)) (node (lf 10035389090457605750792) (lf 32439015923739) (lf 12987084340327049003088) (lf 3506547)) (node (lf 51131384569883) (lf 1876173) (lf 1666395090623021106) (lf 119857237147676)) (node (lf 8560118009301034123400) (lf 44535523139599) (lf 1056893) (lf 12482887738))) (node (node (lf 11208417415) (lf 7852236853) (lf 136354006204616) (lf 3490127)) (node (lf 15944596496403) (lf 35738222026781) (lf 1908965) (lf 3408255)) (node (lf 12953297041) (lf 7047028807) (lf 136905641320661) (lf 1335363)) (node (lf 7315234859) (lf 114912656949392) (lf 3293449) (lf 12885737536))) (node (node (lf 9597722763) (lf 100617327796375) (lf 120410617757850) (lf 3244381)) (node (lf 14429642887) (lf 139100906021045) (lf 16712016073) (lf 15369109520)) (node (lf 1417385) (lf 8560262142083443769480) (lf 13872528070710125068344) (lf 16644333688)) (node (lf 26941189349391) (lf 133605361377491) (lf 3326245) (lf 827470))) (node (node (lf 112711552868493) (lf 35737953443865) (lf 139103053766813) (lf 3359083)) (node (lf 10537361555) (lf 1441222253865304120) (lf 16980484269) (lf 14630469656)) (node (lf 1384489) (lf 6241787981) (lf 14020102025498824900700) (lf 16912449582)) (node (lf 11879653521) (lf 14832804051) (lf 3473719) (lf 15369715802)))) (node (node (node (node (lf 2617319431) (lf 16241279082) (lf 2617319431) (lf 2617319431)) (lf 133603213598867) (lf 5973401673) (lf 3227973)) (node (lf 3422740499) (lf 1414162721943142426) (lf 1585337443887546448) (lf 3342709)) (node (lf 10478164998020038606868) (lf 56630151028807) (lf 134156727763122) (lf 10469851164)) (node (lf 58827831877675) (lf 12322848423588720623630) (lf 1056833) (lf 15369453626))) (node (node (lf 9740205152083657170950) (lf 12685090997) (lf 51133398212635) (lf 3277139)) (node (lf 1237015) (lf 68723570860061) (lf 57731273482279) (lf 3539327)) (node (lf 352291) (lf 5973286921) (lf 139104933028053) (lf 14362632278)) (node (lf 7315365933) (lf 63228026200147) (lf 3424537) (lf 138551351017536))) (node (node (lf 13624270987) (lf 828762948696850582) (lf 8389369947) (lf 3440993)) (node (lf 31337759301653) (lf 139101174472885) (lf 59930565173323) (lf 136349106503696)) (node (lf 1876141) (lf 58829979639883) (lf 136905641107641) (lf 12482723886)) (node (lf 1360112928808026126) (lf 1089990970954121427) (lf 3408175) (lf 16241279054))) (node (node (lf 25839664226315) (lf 136901614297269) (lf 995415378645057692) (lf 3506539)) (node (lf 120407060603019) (lf 12953559217) (lf 1941713) (lf 16241279000)) (node (lf 3825606697) (lf 6241755149) (lf 139104664527069) (lf 12214452278)) (node (lf 63225610018867) (lf 16443482325) (lf 3391803) (lf 136354072559706)))) (node (node (node (node (lf 4764917767) (lf 138554706460786) (lf 4764917767) (lf 4764917767)) (lf 8929061900174174208146) (lf 8120901717) (lf 3162439)) (node (lf 5570453523) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 8117414155484147122316) (lf 56630687883271) (lf 2007157) (lf 376867)) (node (lf 58827831861259) (lf 5436465229) (lf 3293443) (lf 136351925076026))) (node (node (lf 109962438189190) (lf 1499191) (lf 12765570287405265141786) (lf 3424599)) (node (lf 47832447000599) (lf 68723839311917) (lf 1612345848116297766) (lf 9664053264)) (node (lf 1400995) (lf 14564270279) (lf 9150688575524852891828) (lf 1335397)) (node (lf 15906218155) (lf 63227757748243) (lf 3391773) (lf 1876035))) (node (node (lf 7453250302387237781643) (lf 35737953558581) (lf 6241820701) (lf 3162467)) (node (lf 10330573028832560988168) (lf 139100905971869) (lf 1630362445917274154) (lf 1335320)) (node (lf 56628003282983) (lf 120410282221707) (lf 136905573990584) (lf 14362001454)) (node (lf 35737416622121) (lf 1744981) (lf 3522863) (lf 14362124374))) (node (node (lf 43433863536651) (lf 136902151184565) (lf 778331) (lf 3309933)) (node (lf 12550627467) (lf 614467) (lf 1712305) (lf 10940022812)) (node (lf 12416524455) (lf 14832771277) (lf 139104597410012) (lf 15369420854)) (node (lf 63225878470707) (lf 12617996333166656897094) (lf 3522875) (lf 868453))))) (node (node (node (node (node (lf 1335431) (lf 16644874360) (lf 1335431) (lf 1335431)) (lf 92487031319405306755432466) (lf 118761685926086) (lf 3440961)) (node (lf 26939175854093) (lf 1531963) (lf 6376054863) (lf 3391859)) (node (lf 8043618171440365453450) (lf 1745097) (lf 1666395641519816786) (lf 10469531676)) (node (lf 12416524425) (lf 15906480269) (lf 1056863) (lf 138550679928886))) (node (node (lf 10134610055) (lf 4094107701) (lf 136903762043093) (lf 3408207)) (node (lf 12013756563) (lf 1548349) (lf 893029) (lf 3416479)) (node (lf 1286289) (lf 1646665) (lf 112434676543674628493180980) (lf 12483584058)) (node (lf 1417261) (lf 12396576851988690042896) (lf 3514795) (lf 119859653066816))) (node (node (lf 5033287691) (lf 1396146674501730326) (lf 990912328639266970) (lf 3391835)) (node (lf 14429642899) (lf 106115557187741) (lf 66527500754985) (lf 9664315408)) (node (lf 1384611) (lf 15638143177) (lf 66527500640313) (lf 16241279011)) (node (lf 15906349229) (lf 120410953392339) (lf 3227941) (lf 16912449603))) (node (node (lf 95117487743115) (lf 66524279136281) (lf 139103053766869) (lf 3211625)) (node (lf 50031738707987) (lf 1581121) (lf 13429720636300764741676) (lf 548888)) (node (lf 100066833784994) (lf 5436448843) (lf 68727329366109) (lf 868398)) (node (lf 12953460909) (lf 5973385237) (lf 3359031) (lf 136353804124246)))) (node (node (node (node (lf 89070240874630) (lf 16241279078) (lf 89070240874630) (lf 89070240874630)) (lf 102816619585683) (lf 118211594469526) (lf 3547567)) (node (lf 10035389090457605734408) (lf 1414163272303001642) (lf 1585318752055656528) (lf 3539315)) (node (lf 51131384569877) (lf 1876181) (lf 134706483585203) (lf 10469810204)) (node (lf 1400875) (lf 44535523106831) (lf 8658067521) (lf 117660227125306))) (node (node (lf 13355901063) (lf 12416622771) (lf 1794139) (lf 3539279)) (node (lf 29139004497941) (lf 68723839311931) (lf 1941733) (lf 3441023)) (node (lf 12886179984) (lf 5973352521) (lf 136905641320629) (lf 639011)) (node (lf 4094042157) (lf 1728595) (lf 3375377) (lf 12885770304))) (node (node (lf 11476770955) (lf 828762948696850582) (lf 1810525) (lf 3318163)) (node (lf 14429905047) (lf 103916399599773) (lf 16712016041) (lf 9664512016)) (node (lf 1482921) (lf 1663051) (lf 13872528070709319761976) (lf 16912449571)) (node (lf 1360113478899417126) (lf 120410953375891) (lf 3211559) (lf 1876046))) (node (node (lf 918820095555379338) (lf 66524816023593) (lf 139103053717661) (lf 3391851)) (node (lf 10537361547) (lf 1441222253865304112) (lf 15906480301) (lf 827416)) (node (lf 3288670247) (lf 7315529805) (lf 14020102025498824900668) (lf 102266795671606)) (node (lf 12953460881) (lf 16443416787) (lf 3506487) (lf 14630568026)))) (node (node (node (node (lf 1543626759) (lf 16643981418) (lf 1543626759) (lf 1543626759)) (lf 6863008549520194945170) (lf 8120901719) (lf 3260741)) (node (lf 5570224147) (lf 103916399648939) (lf 1585337443753328720) (lf 3252619)) (node (lf 10478164998020038606860) (lf 56630687948871) (lf 1099011914909499570) (lf 133051376877596)) (node (lf 32438747488267) (lf 12322848423588720590862) (lf 3162371) (lf 12483084346))) (node (node (lf 92918464454791) (lf 16443187381) (lf 12765570287955625001034) (lf 3293523)) (node (lf 30238247673875) (lf 35738221977629) (lf 57731273252903) (lf 9663873040)) (node (lf 417827) (lf 7047028745) (lf 139104933028021) (lf 14630469667)) (node (lf 11879686315) (lf 63227623530515) (lf 3490073) (lf 639043))) (node (node (lf 11476885643) (lf 101167352037526) (lf 6241869853) (lf 3490145)) (node (lf 31337759301641) (lf 106115557073053) (lf 59930564976683) (lf 138548129792016)) (node (lf 1876149) (lf 50033081278475) (lf 136904835801273) (lf 12885426222)) (node (lf 1450033) (lf 981902380739747986) (lf 3440943) (lf 16643981390))) (node (node (lf 25839664226311) (lf 106115288719529) (lf 1135028616763703452) (lf 3539307)) (node (lf 120409073885339) (lf 12953526449) (lf 1941681) (lf 16643981336)) (node (lf 7046832169) (lf 14027432139) (lf 139104664527037) (lf 117659958689846)) (node (lf 63225878454323) (lf 16443416725) (lf 3440955) (lf 138553095848026)))) (node (node (node (node (lf 9597689991) (lf 138555109113976) (lf 9597689991) (lf 9597689991)) (lf 1482805) (lf 5973385241) (lf 3211591)) (node (lf 14161191059) (lf 103366643826842) (lf 15302680738) (lf 3187075)) (node (lf 1269911) (lf 98530627489893313900199942) (lf 68727597867123) (lf 1335342)) (node (lf 102815948431499) (lf 5436465225) (lf 3326211) (lf 138550948364346))) (node (node (lf 109962438246537) (lf 31339772796967) (lf 121510733439179) (lf 3473751)) (node (lf 47832446984211) (lf 68723839311901) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 1466531) (lf 15638012103) (lf 9298262528114529304756) (lf 835619)) (node (lf 12685025453) (lf 63228026183699) (lf 3490077) (lf 835651))) (node (node (lf 1155085) (lf 35737953558569) (lf 8389369933) (lf 3408231)) (node (lf 1269787) (lf 139100905906333) (lf 1630361895557480490) (lf 376856)) (node (lf 56628540203047) (lf 14631403723) (lf 1121530463204868280) (lf 14630469678)) (node (lf 26941189333009) (lf 5973385299) (lf 3244337) (lf 15369683030))) (node (node (lf 43433863536647) (lf 136902151184553) (lf 778327) (lf 3342701)) (node (lf 14698111115) (lf 680003) (lf 15906709713) (lf 10469359644)) (node (lf 11342766217) (lf 15906513101) (lf 139104597409980) (lf 12214648886)) (node (lf 63225610002451) (lf 12617996333166656897046) (lf 3277117) (lf 1876074))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe4a410c3cd080d 0xc0425d48238902 0x4e425e482585f6 0xd0c18848278266) (w 0x20ae34e85d69053 0x1094378482d8cc2 0x20c63558602905f 0x2042306c5a90c19)) (q (w 0x37c14f482f905e 0x20d634e869a9067 0xd0c21648378c0e 0x20ee35585d29073) (w 0x1a6c41ec69d0ca9 0x16ac35485888d37 0x20fe35586a88b57 0x1254420c5890ca2))) (q (q (w 0x17ce35585f29087 0x1304422c5a50cc5 0x21260be8252908f 0x162441fc83f0d31) (w 0x174e41885d29097 0x94a426c4250dd5 0x194424a484f84b6 0x16c632c85b090a3)) (q (w 0xa72429c15f039d 0x1acc2c448558422 0x21660cc81d090af 0x170c2f0c69f0bc1) (w 0x492102c145040a 0x98c121485b819e 0x217e15782ea90bb 0xf2430c2370a81)))) (q (q (q (w 0xd0c20648638046 0x8bc10b48658676 0x6e40de857e90cf 0x21ae2f9860290d3) (w 0x21b63da82c70f3d 0x21b416d82d30f11 0x21be266855890db 0x3a438c2d3053d)) (q (w 0x196432b48738e6a 0x124c43ac60b0caf 0x18ae341862a90ef 0x176c316c6590c59) (w 0x168e2d185ea90f3 0x21ee35286a70c09 0x1944322c6ab0c89 0x169e2d385fa90fb))) (q (q (w 0x192243fc6a70be9 0x16543c445a78b4e 0x220e2ca87a69103 0x3a39cc739001d) (w 0x1cac00748858ea2 0x1c9e393800e8e57 0x173418185a10c35 0x1abe3578588910f)) (q (w 0x74c444c5a50bb1 0x3fc00746098c12 0x1aac2f3488b81f6 0x20de41b854c8bcf) (w 0x15f2446c5e70c05 0x18f2447c4af0962 0x1aac31d48918d3a 0x1c8e391800e8c77))))) (q (q (q (q (w 0x16242ec86830d61 0x1772449c1d30bb3 0x224431445dd8b52 0x1ddc13187e6912b) (w 0x11a418848978f4a 0x1ddc20b87849133 0x227631d86509137 0x1a9c352489f8802)) (q (w 0x228e0c081589143 0x1724103859b0bc5 0x1f7c39a81588b37 0x1cd630883028bc7) (w 0x229625784b10afd 0x1d46405875102b1 0x16860a285a10b99 0x8a618182290c36))) (q (q (w 0xa722e6c52b0ab9 0x229e16282f9036e 0x1584258852f1145 0x144a451c13b0aba) (w 0x22ae25588a98962 0x22b614f80570539 0xbba457c0530549 0x40409248b190ea)) (q (w 0x22d61e784089167 0x22de09d813f04b1 0x40407e80f90e71 0x22ee43f85e89173) (w 0x1ba245ec52b0a25 0x1aac31248bf8902 0x191a460c6510c4b 0x14ac2ac46478d4e)))) (q (q (q (w 0x16542c887b29187 0x231e2c88784918b 0x1fba2f5c82b0bd5 0x1c6a415c80f0772) (w 0x1aa2464c2af055a 0x1aa62c482ef1062 0x20c63cb82ad0e25 0x232e38b82ad0f35)) (q (w 0x233637f82bf0ed9 0x233e38a82bf1031 0x3a468c71f001d 0x1cc400748b7916e) (w 0x234e2c888108e63 0x235625584b10a21 0x1aca0b4c13b02d1 0x82414e46b38cb2))) (q (q (w 0x12c42ad48d78586 0x105c3b548d9895a 0x1aac33648db8eba 0x23760cc82928cdb) (w 0x54c14148df856a 0x78417848e1829a 0xd3c1d7844c91c7 0x239e34e868891cb)) (q (w 0x1aac34248e98bee 0x11341bc83608d0b 0x16a434746ab8892 0x59e0be816691d7) (w 0x23b62b8887b05d9 0x23be34386a70bd1 0x23c606680c7001d 0xa7a479c4af09e1)))))) (q (q (q (q (q (w 0x90a47ac22f046a 0x68a47bc1d50bd6 0x23e614f82a50372 0x170c47dc69f0b2d) (w 0x66c47ec1450002 0x20c36548ff8326 0x1532480c1011172 0x1a9c3434903884a)) (q (w 0x241e0cc81d4920b 0x242634386a70cbd 0x242e40b82630f5d 0xbba486c2610dd5) (w 0x2487c1d10ba6 0x197a2cbc5990b2e 0x14742b7459990fe 0x244628f850a8cbf))) (q (q (w 0x17d4489c6a70ba9 0x245e08d847a922b 0xbb248cc2710dd5 0xfb423d491b921a) (w 0x98413186f6923b 0x21ae4358292923f 0x7ac171c2e305f1 0x248e0a6814f1243)) (q (w 0x24963ce81990ed5 0x1dd2493c4810fa9 0x12043eb49298902 0x24b624087d89257) (w 0x1f2a497c1010891 0x91a498c47d0902 0x7f414a493382be 0x24de0af81d4926b)))) (q (q (q (w 0x15c22d4c5a90bf9 0x99c48145fd8a3e 0x24e605a81249207 0x1a8a49dc15f0981) (w 0x16942f6493d8be6 0x24fe23f87c88b4b 0x153a4a0c26305e1 0x11b409749438d36)) (q (w 0x251e28e857c928b 0x252628e82a70b01 0x22624a5c2670dd5 0x2536222889988ce) (w 0x14f249fc481127d 0x2234122494f87e6 0x244c343488d85da 0x141c27089468d0f))) (q (q (w 0x254628e8580928f 0x40c2244953889e 0x19ce341867292ab 0x255e26f86838bf2) (w 0x25662c182390af9 0x14f22d2c5a50cc5 0x198e2c1857d0472 0x66426085991269)) (q (w 0xa422ccc49b02be 0x66426e495b83fa 0x257e353866e92bb 0x120439849618bd2) (w 0xa4c34184da92c7 0x25961f783d88d07 0x137a4b3c27705f1 0x13842c149698936))))) (q (q (q (q (w 0x1a2434e867092d7 0x25b628384d90d13 0x19ba4b7c5a9051d 0x12043c6466f9226) (w 0x25c608082a49227 0x160a4b9c15f0485 0x12043e8497587ea 0x24ac13388be92ef)) (q (w 0x18ce34f863292f3 0x147c3ec497b8c22 0xa9409e88f892fb 0x25fe164858091f3) (w 0x1eca4c0c4c30ab1 0xcf4192498384ce 0x261e2078409130b 0x11324c4c4810f45))) (q (q (w 0x1a74330498b879a 0x212642481688cc3 0x103a4c6c2b50e09 0xc424c7c02d0062) (w 0x2194204899187e2 0x23ac286499386fa 0x23ae124849b0be2 0x4924cac3790891)) (q (w 0xd24188499781f6 0x6fc170499987e6 0x17ae2f581ce9337 0xa124cec1f104b1) (w 0x6643c4499f829a 0x158411b853e9343 0x126c3d749a38ab2 0x189a4d3c7ad134b)))) (q (q (q (w 0x13624d4c5f50d4e 0x16941234947928e 0x26b628e85589357 0x13724d7c22f0501) (w 0x5f40b449b18ce6 0x26d642482589367 0x184236ec6dd001d 0x1846181800111f6)) (q (w 0x23ee0f981fb11f9 0x26de2bc82390a81 0x268a0a3c147001d 0x144a4dcc5590962) (w 0x84412c49bb8932 0x26fe261855a937b 0xa824e0c2110549 0x221c0a249c3858a))) (q (q (w 0x27160eb8500910f 0x15f24e3c2a70b05 0x14ac2be49c987e6 0x27362d482909397) (w 0x273e36381e10eb5 0xb922f5c5eb0491 0x127a4e8c5790472 0x12043e9449f8956)) (q (w 0x2756240875a93a7 0x275e2c685950f69 0x11e2458c8b10921 0x102223bc4770616) (w 0xfd42884479879a 0x276e1e5844913b3 0x277626884290ab1 0x277e2ac81890ab9))))))) (q (q (q (q (q (q (w 0x2786207833d0811 0x2422cdc59b0289 0x11324f1c37d070a 0x84428d4995932a) (w 0x162441f854c93cb 0x12424f3c51f107f 0x191c35649e99082 0x27b62c4843713d7)) (q (w 0x27be23e858d08aa 0xd461a883570c21 0x1124222805906c1 0x163c15f82ec86af) (w 0x8cc287853c93e3 0x164c41b82ec93e7 0x13c61c184f0906f 0x14324fac101053d))) (q (q (w 0x12524fbc4df051a 0x184244ec401113a 0xa724fcc3bb0762 0x10ea4fdc2330472) (w 0x21f424849fd88aa 0x196434649ff8872 0x144a500c6490a0e 0x23041c94a038422)) (q (w 0x20f42484a05892a 0xa943aa463d8c7a 0x281e22b89e8907b 0x1242504c39f0929) (w 0x113c4f44a0b884a 0x283e0bd8168941b 0x1ace2c486b30c81 0x1622508c3170802)))) (q (q (q (w 0x118c4f44a138d5a 0x1db416986fe942b 0x27a250bc45508ae 0x109436f4a1988aa) (w 0x1a9435386ac9437 0x28762b686ad8b12 0x124230dc61b0605 0x194e35286a70ca6)) (q (w 0x156a352c4190dbd 0x19643204a1f899e 0x288601d818c8c83 0x162414a85a90d69) (w 0x196c30689f09447 0x17c630785f0944b 0x289e2c482450d6a 0x1022445c71f1115))) (q (q (w 0x1622514c407005e 0x7ac17c46b18d62 0x28b62c6876c9457 0x28be5148325080d) (w 0x28c6018802f04ad 0x5a2519c27b0ac1 0x9441298a35805a 0x94c0a78a34946f)) (q (w 0x9c436f4a3584a2 0x28ee0c182569473 0x144a51ec27704a1 0xc0a51fc52f0416) (w 0x1a9c50946158c2a 0x290614985f58bea 0x1d5a521c239053d 0x1c7c4784a458252))))) (q (q (q (q (w 0x23c62aa82528e3f 0xc0a523c51d0ae1 0x8cc2a046198c32 0x132a524c5110a36) (w 0x5ce25d84c102e6 0x19224bdc97b0605 0x41422646498cb2 0x289651284909497)) (q (w 0xa4251cca390ead 0x15f43b645f58bea 0x124a526c44f08aa 0x27ac21c48419082) (w 0x62417c49eb8b12 0x294618b8392949f 0x1d52529c0850249 0x1acc1fe4a558526))) (q (q (w 0x296613c855c94af 0x127a0bfc17f10c5 0x4fc10e449f8282 0x5ae09d816a843b) (w 0x14fa29ec4b10a79 0x4fc10d453f8962 0x68609e81a08437 0x14ea0d1c13d0345)) (q (w 0x4fc10c453b8962 0x85e09f82168433 0x1502430c4b110c1 0x4f40d245418962) (w 0x134e25684d2834b 0x59a431c13f10cd 0x12c44cc41678276 0x253e258894e90cf)))) (q (q (q (w 0x26da4ccc4b113e5 0x129426449b787ea 0x149e25485268993 0x132a1adc2fd06b5) (w 0x12a429444cb894a 0x149625485248a53 0x80a103c137040d 0x4cc0b14203826e)) (q (w 0x13a625384e882c7 0xf12273c4a709cd 0xbfc1e043c585fe 0xf0e17f83c28783) (w 0xc7a190c2fb0641 0x4e424e431f85f6 0x240e2c88902893b 0x8124f9c47d13f9))) (q (q (w 0x4d447f4205826e 0x227623f889c91ff 0x22c21a8c2fd06a1 0x120450248b18b2a) (w 0x281623e8a1893fb 0x27fa4fcc2ff13f1 0x167400049ff88fa 0x62cf80008b3b)) (q (w 0x5122cfc5c30289 0x171c0a245c38b8a 0x171e2e481448b8b 0xc0a0a2c5cb0289) (w 0x185c18145c98c26 0xce631083388607 0x16f22c4c6b50b11 0x1a742da45bd8d4e)))))) (q (q (q (q (q (w 0xce634e83388b6b 0x16fa2dbc6590b6d 0x183c2e045bf8cb2 0x172e34f865c8b83) (w 0x16ca307c69f0c39 0x1a7c2dc45b38d3e 0x170e35085c28b73 0x17122e4c6a10b91)) (q (w 0x1a5c30a45c58d2e 0x174634085d08c27 0xc0a2e3c6810b8d 0x193c2d643038d02) (w 0x16ee32785ba8b5b 0x167230ac64f0c6d 0x193c30c459d8c9e 0x179630085e48c2f))) (q (q (w 0x3a000c6010001 0x52c007413b8276 0x5060a0800e8297 0x3a098c131001d) (w 0x4fc007413d827a 0x5260a4800e827f 0x3a300c72d001d 0x1d0400746198e7a)) (q (w 0x18863a4800e8c3b 0x3a31bc6fd001d 0x1d14007464f8e9a 0x3e35d800e8cb3) (w 0x562003c00702b1 0x340ac400b8016 0x128c180849c801b 0x12761f7899882b3)))) (q (q (q (w 0x217a32ec4b1136d 0x163450246818b1e 0x1a761aa8a508d2f 0x218a34fc6470c4d) (w 0x2ac28946a18496 0x1ad601482588d4f 0x1aee0058007027d 0x1a9e28886a707ad)) (q (w 0x284a37ec2ad05d9 0xd544f6472d8c8e 0x131426388868e7b 0x1d162a982f88e83) (w 0x94c12880cb141d 0x1d3602b81a28e93 0x26d242fc9b304b1 0x68a4ccc005014a))) (q (q (w 0x2a447c49b38372 0x16ac30149b78012 0x4041ae844a93db 0x283e2f88244940b) (w 0x146a4ecc3ed13b1 0xa7a50cc51307de 0xaf42d04a5181e2 0x29764f682f094b7)) (q (w 0x68a52fc0a507ad 0x1c4684a6180a6 0x41a531c00b001a 0x7c44dd4a65800a) (w 0x1cb6396843a9377 0x24f62b9893d0525 0x299e10980c504a5 0x160a534c1f1109d))))) (q (q (q (q (w 0x239c3144a6b8592 0xc6c1cb4a6d8a0e 0x1ab42b8407980f2 0xa7407c821a94df) (w 0x19243324a718542 0xd5418b84bb086e 0x9f413f8a6294e7 0x27b41764a758ec6)) (q (w 0x141c26a856c94ef 0x160226ac8a1086e 0x96c17c4a7987de 0x29f605e83fe94f7) (w 0x19a253fc51d0a0d 0x43354a818c2e 0x2a1618b87649507 0x185c33e4a8787fa))) (q (q (w 0x1322273c4e71513 0x18fa545c5c30cce 0x126c1fe84d90ce6 0x2a361dc8355062e) (w 0xd3c547c1010895 0x28a405088d09523 0x1644684a938812 0x28a422284490142)) (q (w 0x14d42be48d18812 0x2a5e1d78408952b 0x15c412d851d0ab9 0x2a6e15786a89533) (w 0x14f24ccc0ab1331 0x7c414f4a9d8472 0x280421b4a9f81be 0x2a86015840e9403)))) (q (q (q (w 0x2a762be8a9d0b05 0xc4c551c3af080d 0x13640d684e8954b 0x1d8c53141ad89be) (w 0xf0e4bd83c294c7 0x1d9c1d78355086d 0x2a9e5098647145e 0x285e2278a170b05)) (q (w 0x138426c849b0ec9 0x1322554c76706aa 0x132641f854902f2 0x1abc41a849b0a0a) (w 0x184c333867b035a 0xd5439e83b50b92 0x1d5a0d6ca1312be 0x11c4188450585da))) (q (q (w 0xc2c2164aab88de 0x2abe2d0867e955b 0x298a4e4c3f11391 0x27dc21e4ab183d2) (w 0xe7c1ce81ac93ef 0x2941ed41ad891a 0x1daa559c40d080e 0x13940a24ab59436)) (q (w 0x15b42b8822702f2 0x147c4f386170a92 0x1d9c39e81ad076a 0x2ad4246839f073a) (w 0x284c32b88351142 0x1d643b088570d5e 0x28ba0d6c76b0e3a 0x15f418389c907de)))))))) (q (q (q (q (q (q (q (w 0x140c3b18aa90cc6 0xee45434aa98eda 0x19044af8aa90eba 0x115422788571426) (w 0x1d5a0d6cab5035a 0x2a1e0eb81ef05e2 0xe62554cab513d1 0xc6618c8401002e)) (q (w 0x2ade2a7822b0a4d 0x2ae629883c90a21 0x141255bcab70a91 0x149c2c0822d05b6) (w 0x18343b6883f0a3a 0x4b451c4abb8b12 0xe4c1d086bd1576 0xc0c3488ab70966))) (q (q (w 0x136455c8311064e 0x13ac3b3849f06aa 0x1d643b0876309c2 0x1144229844f0ed2) (w 0x11543b684570dfe 0x284c4af86af106a 0x2aee3b288570c5a 0x147441f8a390ed5)) (q (w 0x2aec2c18a4d05b6 0x115c37f844f0ed6 0x6b455484550eda 0x13743b341ad956a) (w 0xa9c52a4a3989c2 0x11451c8583142e 0xe4c1cc839f13f2 0xff421884330632)))) (q (q (q (w 0x16a4448895f0c5a 0x16243578a1310ae 0x6b43ae8765062e 0x114c227871d0ec2) (w 0x2ad455484550eda 0x28e62998512835b 0x58a52ac4eb06ad 0x153c0b880130482)) (q (w 0x131419c8397097e 0x1d842e88303073e 0x4e41a86610eb2 0x185c0a282bd1489) (w 0x15bc0bc84c5044e 0xf1428f89e70a92 0x117c37f80130c6a 0x138452a876d08c6))) (q (q (w 0x1d7c38e87590ec2 0x284c4508835089e 0xf841d788570c5a 0x22441fe8401012e) (w 0xe4a0b8c3170d5e 0xd5a113c36d06d2 0x1302120ca9d0616 0x126c131831902c6)) (q (w 0x11143b38757069e 0xe8428086bd03de 0xff41d7876b0736 0x58e3ae831711b6) (w 0xe4c02380170001 0x25c0b18339872e 0xc5c46d840107fa 0x173c3ac871d0eba))))) (q (q (q (q (w 0x130c26285c90c36 0x147c4f3854902f2 0xf1428182410eda 0x5c411380130c6a) (w 0x10041d783e1012e 0x198441a862d07fa 0xc5c35788571122 0x1d7c3b587590ec2)) (q (w 0x236c3ae844f035a 0xaec13781448027 0x298c17782f1043e 0x75c0f781ed0eae) (w 0xf120b1c71d0ec2 0x5c61fe8401012e 0x25c1e283390c71 0xd8215dc3fd0802))) (q (q (w 0xe7c30b433986f6 0x1abc41a84c8878b 0x15f41f78a9c8993 0x199c26442418482) (w 0x4c3b244c98b92 0x173e4bd81708027 0x11220b1c1e902c5 0x193423245d181e6)) (q (w 0xebc28844658c26 0x141c04e83c08c73 0x6cc17743c18a12 0x9ac0a282bd0ade) (w 0xaf40968756857b 0x1c743b083a10d7a 0xd6a15ec4630dfe 0x126c1cb8393008e)))) (q (q (q (w 0x18cc15e83c10966 0x184c30b87350c46 0x147c2a484c7098a 0x18343ac876113ce) (w 0x1abc41a88e70b12 0x215c3168a131142 0x174215ec45b08be 0x118c37f844f079a)) (q (w 0xe7c15e84c886b7 0x116c22f87590ec2 0xd6c3b484950a3e 0xfe40d6875f0ed6) (w 0xaf642b86570026 0x20c19180390065 0x13040ad888b019a 0x12541d0838b0d7a))) (q (q (w 0x126c26c834f0896 0xd5c1e383110eca 0x90427084eb0ece 0x1984009844f0ec6) (w 0x195c509895f0d5e 0x1d7c15e876d10ae 0x140201cc503035a 0x130c1ab84eb02c6)) (q (w 0x119430b8693156e 0x1d7c22787590ec2 0xc1421641638eda 0x1af40b183dd06ae) (w 0xe6c1cf839d0742 0x111402c8a930ed6 0x1da41e6844f0892 0x1c7c20741638ebe)))))) (q (q (q (q (q (w 0x1640b183930626 0xf342228449069e 0x18b415e80390ed2 0x1abc42b860d106a) (w 0x1d7c009844f0b12 0xcf42164013835a 0xdcc1b484d88073 0x1dac50d801282c7)) (q (w 0x6b61e688d08027 0x27a2120c5a10cd5 0x127c28840138026 0xbb443a8490857b) (w 0x1dac50d80128993 0x188e28e85128027 0x193615282d10345 0x28d238fc2c90541))) (q (q (w 0xa7a468c54110c2 0x8c410d48db81ee 0x286e15282a112f7 0x91251ac3051559) (w 0x180c1784a4583e2 0x112c05483d89527 0x2ab605382529553 0xff255ac31707f9)) (q (w 0x15142b84abb875e 0x26de05589b6957b 0xcec5594abf87b2 0x13ac54e4ac1860e) (w 0x2b0e1b0844a953b 0xd5c1ec80090152 0x2b1e1088250958b 0xbb2311c4990c45)))) (q (q (q (w 0x1742564c83f1292 0x118c1fe86ff075e 0xc5c35789e91122 0x2b2e12d82ec8ba3) (w 0xbe2566c3230819 0x159c26c4acf84f2 0x112c1e0834f15a3 0x1cd42e880f30c66)) (q (w 0x118c22d84890dfe 0x126c3af87590ec2 0x284c4af86af11ce 0x27c22e8c39d073e) (w 0x22843b688cd1532 0x1bfc2c4860d1426 0x23340958756919b 0x23364f48411024e))) (q (q (w 0x1db41d086bd0ba2 0x2b4428345d18026 0x112422583af069e 0x2b4623186ff01e6) (w 0x195c56885d10925 0x284c42b88e712be 0x1d7c3b2849b0d5e 0x1bfa2e8c76d0ece)) (q (w 0xe8435e8463024e 0x1af43b68013119a 0x17443b448cd8742 0x2b46275857c8ba3) (w 0xebc28e8ad386ae 0x251a56ac50d0a12 0x112422583af069e 0x96c37e8756928f))))) (q (q (q (q (w 0x1d4c06582530256 0x404445875503fa 0x7c409386ff128e 0x239c4af860d15aa) (w 0x126c3578a130b12 0x1d9c1d086bd0eca 0x95c117821c95ab 0xc5c3ae4ad784b2)) (q (w 0x56c01884c1081a 0x7f43a980cb04b2 0x25242844ad983e2 0x10443aa8ad90522) (w 0x125406f81011116 0x21fc4af8657128e 0x284c42b866111ce 0x2b543b2849b0d5e))) (q (q (w 0x17443af87670ed2 0x195c46684928ba3 0x2336227888b90ae 0x96c4a4c4110ab9) (w 0x2b6617689e915ab 0x15d412d8a870a01 0x1af426685590ac2 0x27a41cd83a10822)) (q (w 0x195c009844f0926 0x22642c4860d10ae 0x1d7c3b185d1119a 0x10a421383108ba3) (w 0x116c209848c919b 0xfc41be8828950f 0xc1c26689a29053 0x2aa6554844495b7)))) (q (q (q (w 0xbb256ec23514c5 0xabc1774adf855e 0x14dc13a855a95c3 0x14dc166858095c7) (w 0x1abc473850695cb 0x2ba6107825895cf 0x1572575c4c3097d 0x8e429f4aed84ea)) (q (w 0x2bc616f858295df 0x1842579c1830ac1 0xc6c18a804909c6 0x126c25d84df09b2) (w 0x19844af89f30eca 0x284c1da83bf0c92 0x1d8439e88570d5e 0xd543b4871d0eb2))) (q (q (w 0x130c2e884550ece 0x268c1838a2e95eb 0x1cf41d783b90eba 0x1d9c3b480130ec6) (w 0x1db457a85d108aa 0x6741df80009347 0x285c30d875513ee 0x1d643b0845308a2)) (q (w 0x136427084df0e3a 0x27dc551873c93ef 0xc5c18d83150eba 0x1d9424d84bb0626) (w 0x192433088e712be 0x1da442b86af1426 0x268c2e8876706aa 0x9e42824aa38986))))))) (q (q (q (q (q (q (w 0x142414481fd0ea6 0x15642b0851d04b6 0x137c2708a170eaa 0x257c3b2849b09b2) (w 0x1abc509860311ce 0x1d9c1aa87690b56 0x2a8c00989a30ba2 0x7c4146883c8a0b)) (q (w 0x63c2ac851d0a12 0x257c21d84df01be 0x1abc509864911ce 0x14143b2849b10ae) (w 0xd543b480131546 0x22c2146c5d10ece 0xee455a4505855e 0x268e2088696907b))) (q (q (w 0x27a250bc5d1051a 0xa361468aa38822 0xd5418d831513ed 0x644fb4ab58936) (w 0xe4c1cc84c1073e 0x285c3b6828d156a 0x257c3b383550936 0x18b4324866111ce)) (q (w 0x1d9442b86af1426 0x20f2146c7690ba2 0x23c428945d18d66 0x23c62978aec8d67) (w 0x14024fbc8991395 0x13be2778a1783d2 0x1602526c4eb1499 0x8444194ab5838e)))) (q (q (q (w 0xabc32287550876 0x12444768651054e 0x9e436f87570832 0x15642b0851d04b6) (w 0x20ce22a8013051a 0x2bb61c1837b0889 0x233257ac4691395 0xc42576c3cd15da)) (q (w 0x84414f4af786fa 0x10441ad89e895f3 0xd6e14689a30ebe 0x127c18b8abb0a21) (w 0x2a1c15d4abb8eca 0x27a422d85ce8577 0xc5c15d839f073a 0x194431686410eca))) (q (q (w 0xd6c3ae85ab10ae 0x1d643b0876d1346 0x104414685030e3a 0xebc526873c86b7) (w 0x1d8c466849f0a22 0xa341ad80130a56 0x2aec3ae49a38ece 0x104442b86411346)) (q (w 0xa341ad80130a56 0x23345768af49347 0x14441d78a56949b 0x1d743b2849f062e) (w 0x14ac4d1875f149a 0xa343b1841106b6 0x18e439e435b8026 0x28ba4d1c767093e))))) (q (q (q (q (w 0x13345534a57875e 0x1d7422a835b0026 0xcac1e14a878eda 0xcae246839307be) (w 0x140435e81831561 0x26c195839b0742 0xd5439e84e313e6 0x14bc2b684e10ece)) (q (w 0x2a1c2ac85610a3a 0x1944351862d0c92 0x1d643b085ab10ae 0xd6c009828d0a06) (w 0x1842195c76d08aa 0xe7c1ce80430032 0x27cc1cc83b10776 0x11541aa873d0d3a))) (q (q (w 0xc5c42b86490c5a 0xc5c25f87670763 0x130c35787650cc2 0xeee38e87590ec2) (w 0xec428d81f10485 0x96c3a98765093e 0x1cf41d785611066 0x1abc2d1876706aa)) (q (w 0xa3438e87590ec2 0xeec22a835b0026 0xaea195c76d0656 0x140c38e8759150a) (w 0x1d742d586510d4a 0x19043b6844f035a 0x1d7c44588570c5a 0xaee146832b06b6)))) (q (q (q (w 0xc0c31a8a8502e1 0x1d7415d839f0912 0x113c22d845f035a 0x1d8442b888b0c82) (w 0x1d7c3b685030eb2 0x6b6146835b0656 0x272c2bf82d308e9 0x13b42bf42bb8a56)) (q (w 0xa3429589a28657 0x272a1d8c013035a 0x22641ddc31109d6 0xec43af448d8796) (w 0x133424f8511091a 0x6b429585590ec6 0xec6009828d06b6 0x272c2c081c715b9))) (q (q (w 0x277c2ae83b1089e 0xa341ad81ad0a56 0xb1417c40138026 0xa361088a36835b) (w 0xc42009c0130eb5 0x133c0b4435b87de 0x138e29a83108763 0xc42352c41914f9)) (q (w 0xc8238ec899152a 0xc861ff83fd003a 0x12422c2c49d0b09 0x172430f469b8d36) (w 0xb6416a8a628c3f 0x20ce18384748ec3 0x1492110c2210409 0x2642292c6170d26)))))) (q (q (q (q (q (w 0xf94292437986f2 0x14b4288488b845a 0x15b24d1c3c90a5b 0x10222b6c5731116) (w 0x8c410b488b87a2 0x2a1610a82a494fb 0x1122425c84b0a9d 0xf2c2c085190532)) (q (w 0x185c3494a878a62 0x2a9e20b8494952b 0xf6a0cec19d09bd 0x19043464ab187d6) (w 0x2a761858a9c9577 0xff256ec3b907fd 0x169c1494aed8772 0x80c2f2861a8b4f))) (q (q (w 0x15722f2c2250407 0xe0c2bf4af58a6e 0x133c2a883110ec2 0x2bee1f88763068e) (w 0x160c2c084eb09c5 0x1d8c26684cf0ec2 0x15fc1fa831089c7 0x133c271876106fa)) (q (w 0x2bf63b1834509fe 0x15fa57fc57705f1 0x13cc27d87610e8a 0x14dc2ad4745899e) (w 0x79c0f58a7514c6 0x29d457f855a9603 0x156257fcb0109da 0x123a581c57d1052)))) (q (q (q (w 0x39422b843b10fa 0xb6c16486ff0eaa 0x1d8c20888290b06 0x16343b685950eae) (w 0x2b043ae46ff8736 0xdf450083110772 0x9fc3b08583089e 0x1da424d86ff0ac2)) (q (w 0x2c0c28e852b0a6a 0x1d145808aff0a02 0x1db43b2876706aa 0x16442c687570ed6) (w 0x1d6c3af87630b2a 0x2b06299857e8dff 0x19d227fc4ff0af9 0x33c1404b058c5a))) (q (q (w 0x1bfe37f8012960f 0x2bfe5808aff0a01 0x2f444f44e389c6 0x2bfa44fc48f062e) (w 0x16543ab84e315f6 0x16343b685910ed6 0x2bee1f5835689c7 0x2732584c4eb0622)) (q (w 0x141c3a9868f03fa 0x101424d821d04a6 0x1d5406f83af079e 0x112c22287650ece) (w 0xb2428e85551552 0xddc3b482a705aa 0x27244e585830afa 0xd0c4148b090e3a))))) (q (q (q (q (w 0x1d5c3b5876d09c6 0x1d8c2ca85910b1a 0x1daa271c6ff0026 0x1d1457f4b098b22) (w 0x16343ab876b0eda 0x1d1600985950b22 0x1582516ca2d0025 0x160c3b08aff84fe)) (q (w 0x13b453a85608ec3 0x283a3b0cafd0ec2 0x141c3aa868f03fa 0x47c1d7821b053e) (w 0x219420380b5018e 0x1d563a987690676 0x1d543ae8419113d 0x1d9c3b487530936))) (q (q (w 0x15e412d82790eca 0x1b7c28e852b0a6e 0xe6c3ad85590ac2 0x1d8444c844f15fa) (w 0x28b427185950eae 0x4c3a286ff0ec6 0x14fa009c0131612 0x1bfe2ad86df87e6)) (q (w 0x94412b80c50439 0x1d4e0c784da8e8b 0x4ea3aac0e50871 0x4923abc02d014a) (w 0x11542824761819a 0x1e1421286e08a0b 0xdc41f38228913f 0x45c08a81750362)))) (q (q (q (w 0x8a62318a248363 0x2b821b8c2710f09 0x27a21f3c45510ee 0x2641024877884a) (w 0x109413884c8840b 0x9ac15c82ec8993 0xbb41158570941f 0x7742cf422b8572)) (q (w 0xdbc2744a2583b2 0xaa413482ec945b 0x7640ee814494eb 0xa8411882a495fb) (w 0x3400587229613 0x3dc1504b0b8efa 0x2c2e0038b0a961b 0x2c3e1f983eb0a21))) (q (q (w 0xf5a588c2d30541 0x8c42c04b1387d6 0x297e1f58a5e962b 0x21f6248887d086d) (w 0xe5258bc20d0539 0x2a5455b48c19182 0x2ade3be8b0a952b 0x144a585c215053d)) (q (w 0x34a58cc20d0a5e 0x16344f440d38012 0x2c7607288de9637 0x29fa01fc187007d) (w 0xa9c338858111ce 0x2c7e44c844894ff 0x2c864af8905128d 0x86a484c9090a0d))))))))) (q (q (q (q (q (q (q (q (w 0x23bc1234b238466 0x158428e825b0a0e 0x1d5c20648ef8ab2 0xfc42244757880e) (w 0x28c0538409164b 0x16962d284c0964f 0xeb2594c5dd03a1 0x2c941884b2b86ee)) (q (w 0x103c204833d132a 0x265e0638996964b 0x2232435c86b05dd 0xb92446c58704c2) (w 0x9341524b2d8462 0x2cc6558840c965f 0x2bda599c0a3027d 0x2bde226844b07da))) (q (q (w 0x146c2888233042d 0x2cde17b812e966b 0x146a59cc4e50add 0x8cc28d4b3b879a) (w 0x23f259ec3cd0a22 0x85c28d4b3f8352 0x10b25a0c3cd167a 0x10241f985550646)) (q (w 0x8741e68511081e 0x2d0e066825904ae 0x24c407f80fb12c5 0x126c2d28248968b) (w 0x33406387388b4b 0x2d2648a8292968f 0x7c40fe82591251 0xa94161821a9697)))) (q (q (q (w 0x24541474b4d8542 0x1bac06386dc922b 0x2d4610e8252969f 0x2b5c0b4814f02fa) (w 0x5840ae88fc96a7 0x15fc1c1847482c3 0x144c14c8b558b02 0xa4c474850696af)) (q (w 0x2d6e3b7878316b3 0x1e6c5aec49b0a0d 0x23a42854b5f8526 0x20540fe829111d3) (w 0x2d625b0c7810f32 0x160c2be82a70a3a 0x2d8e46c880696b3 0xc7e17d861f063d))) (q (q (w 0x7f430fc9050a15 0x17740e74b658bd2 0x2da60fe824296cf 0x73a5b5c2330afd) (w 0x128c47e45d38ba6 0x126c4ab4b6d8602 0x2dbe0f381ac92af 0x2bda5b8c4810f9d)) (q (w 0xcfc2064b7390ca 0x2d044934b75868e 0x82c24f8b4296ef 0x24f25a1cad704b2) (w 0x24f62c38463056a 0x136c3418a7f0fb1 0x1b1a341c481127a 0x21c02f839b0122))))) (q (q (q (q (w 0x75408b849703ae 0x22242df8657039e 0xad446f85f90bf6 0x13845ac892d08c6) (w 0x274c0cc849b0d06 0x11041e68411124e 0x263c3ab8977075e 0x2d0c0ad80230062)) (q (w 0x2d1406f89d50b0e 0x1c24080878d01fe 0x24c409280f30902 0x125e24d897680bf) (w 0x24d42fb88e70a1a 0x274c0fe89d50332 0x24c41d783cd124e 0x127c2cc8b768d07))) (q (q (w 0x103c189897713a6 0x1e344ea89310d06 0x40402f89290902 0x265c498812501be) (w 0x127c5a0405f9262 0x17c0638287019e 0x57c2d245999262 0x2334203831312ee)) (q (w 0x7f405a8b7113aa 0x17c0678929124e 0x19cc24b84de8b4b 0x16944bc82450bda) (w 0x6642cc892703fa 0x33c49480b513aa 0x11344e9834f132a 0x125e498805f023e)))) (q (q (q (w 0xb2423d849f13b1 0x46c10d888d1312 0xa840f88231054e 0x16c24b8913054a) (w 0x24c42268449132a 0x33c494811f016a 0x22fc06380cd12c6 0x57c475449780be)) (q (w 0x7c42ccc9d312ee 0x33c49480b513aa 0xf34493805f075e 0x24b22d2c931092e) (w 0xbb44c482c90bfa 0x17a42f388a10c06 0xa02341c2a70b0e 0x15744ef823505e6))) (q (q (w 0x22fe2bc8aee911b 0x25e4341893312ed 0x223422789d51256 0xa7c02d844b117e) (w 0x47c05a85a5054a 0x3344b180cf1252 0xf1c02f8405018e 0x24c424b83cd124e)) (q (w 0x2d42cc89d48b4b 0x169448981fd075e 0x24c424b83cd124e 0x17e02f80cf1252) (w 0x262409484810e11 0x140224bc2af056a 0x102449585571326 0xebc28f8257088e)))))) (q (q (q (q (q (w 0x75c0ad834f09c2 0x137c26d850d0a12 0x19cc47381d103aa 0xa3c2fc85f71112) (w 0x17c091812100e6 0x27540cc8b711262 0xa44da4447892e 0x48c22381f11696)) (q (w 0x111e4bb849b00be 0x24a449b81fd1229 0x1cc0cc8497088e 0x111e4bb89d500be) (w 0x241426f88e50a19 0x126c49b85d512be 0x2c9c4ca8916892f 0x8c410d83cf12aa))) (q (q (w 0x125c0c782a50542 0x17c09080731252 0x1666498892713aa 0x103c204802b1309) (w 0xbcc50f800a8b4b 0x17f4495812f058a 0x154225844f0236 0x4842c389630102)) (q (w 0x111c489805f16e2 0x1a0e1538931125a 0x96c17982ed1311 0x2bbc341802904ae) (w 0xa841078209054e 0xf1c0908587054a 0x111c48985991262 0x1a8c347860d125a)))) (q (q (q (w 0x16941d7850d0d0a 0x25dc24d805f0246 0x9e44954683924e 0x161c17685fd1312) (w 0x155c280488d84b6 0x22342b4854d1256 0x103412d844f0822 0xac12b844b16e6)) (q (w 0x6f40db815b069e 0x75426f84db12c6 0x1a0c0c780530346 0x177433986990d46) (w 0x1a3c34586850c1a 0x1cc2c385990a1a 0xebc5b889d50242 0x17c09185a5079e))) (q (q (w 0x111c48989770936 0x1666498892d124e 0xa9414f80531365 0x111c489859903e2) (w 0x24b402f8121124e 0x48c2d283cd13a6 0x2b5a223c93100be 0x7522cccb530052)) (q (w 0x66424b4683922a 0x166449481fd13a6 0x275409080731226 0xf3449383cf12ee) (w 0x24c402f81230b4a 0xbbc24089ce892f 0xb244b189890106 0x160c02a8605054e))))) (q (q (q (q (w 0x11a4275844b1642 0x161e49881210b0e 0x14c22588bf0541 0x1564015896300aa) (w 0xc444668b75081a 0xf3c1e38b710242 0x17c09185a5079a 0x161a342c4971262)) (q (w 0x25dc34289d30936 0x16941e68927079e 0x24c4223805f0246 0x10b42064587892e) (w 0x112c02a89630056 0xf1c090830508d2 0x17c09185a5079e 0x1a162c38931088e))) (q (q (w 0xd84446c9450895 0x17c09080030106 0x1a163428931088e 0x258c04080551119) (w 0x16941e781210d0a 0x111c02f81231262 0x68c24e88688d0b 0xb24150829f00a6)) (q (w 0x111c24b85870d0a 0x17c09181210b4a 0x111e02981a480bf 0x144224bc1e115c1) (w 0x11b422545878a56 0x314439468581e6 0xc069488d8196 0x1936326829e81a7)))) (q (q (q (w 0x292c1ec83ed0895 0x2396446812491bf 0x2cca475c96b09b9 0x244e12b82510196) (w 0x24fa48ac3ed07b1 0x29e458f405f80be 0xb8a48bc30708ce 0x5a40a7814d02f6)) (q (w 0xb8e12982510196 0xac60f982b1051d 0x249e0cc849b09b5 0x56c4ce49298fe2) (w 0x24b624d87f09257 0x23f2498c1c90015 0x1422030c06100c6 0x14ac50140638936))) (q (q (w 0x24de14c844a926b 0x75249ec317072d 0x17c00945d98bb2 0x224e0af8892927f) (w 0x138a4a2c6970f4d 0x118c24844e392e6 0x25ce1a1842a92c7 0xa820c1c1830ab5)) (q (w 0xd142af49778202 0x25bc2c4455f8686 0x18824bcc2af12df 0x2616401800b000e) (w 0x1e5400580070e4d 0x1a7e34f83949313 0x26224c9c3b913fd 0xfb41ed4989801a))))))) (q (q (q (q (q (q (w 0xfd429e49978882 0x1caa4cec5830afe 0x1eac003800b001a 0x144c50c88609367) (w 0x1a6e34d854c90c3 0x274e07c80fd0e55 0x27563d683170f49 0x29c250fc2350539)) (q (w 0xfb41eb4a4b85a2 0x25d64ba853c94f3 0x15f2434c8690345 0x12742208a7f956a) (w 0x287e1178a1e956b 0x1c6a29dc9750a75 0x1b624bac45508ae 0x1bb2577c719084a))) (q (q (w 0x134a590c7f5084a 0x10a401f4b2796ea 0x1442019c40d0066 0x1c0a01fc4090aaa) (w 0x18941ca4b3388ae 0x2d161aa83929687 0x2d2e4c780311661 0x1a5acc0cf116d)) (q (w 0x22da5b8c27d04fe 0x2dce06780810106 0xa7a5bbc02b0249 0x3345bb4b798436) (w 0x2de647a8b7896ef 0x25d438684630fed 0x2dee28586f492eb 0xa924bec97d0fa9)))) (q (q (q (w 0x14ac2bf4b7d8436 0x18f631e8adc96ff 0x1afa5c0c49b0efd 0xb3414e4b8380f6) (w 0x2c2c0548514970b 0x2e1e2208a789617 0x2aac1be889908e9 0x5401a4b8987ea)) (q (w 0x16b40a24015866a 0x22c04681ab002a 0xd618583ac802b 0x22e1fe88950725) (w 0xbe2046c2d31619 0x2e242c141ab8592 0x134c28043358afe 0x14dc166857e8727))) (q (q (w 0x2c362ca89e88b5b 0xd5421d4b8980be 0x2e361d583109717 0x12ea5c7c0f70891) (w 0x1419249099212 0x14125c8c3db1566 0xb742c0450580be 0x2e564668b129727)) (q (w 0x74a5cbc19909b5 0x17842cf4b9990f2 0x6b613c81ac8bc3 0x2e6e2c68591103d) (w 0x29725cec27904a1 0x1ac25cfc59504c2 0x1cb2423c49b108e 0x106c371472d81ca))))) (q (q (q (q (w 0x9e42b04ba18f3a 0x2e9609d89129747 0x1bda5d3c41716c5 0x8725d4c4170832) (w 0x8cc2878bab8156 0x3ec07f813a975b 0x2ea442687e6975f 0x2ea61aa8818909b)) (q (w 0x2ec637484190f91 0x28ba5d9c23304a1 0x1bd25dac407067e 0x2aec2864bb78832) (w 0x22da55dc3b915ba 0x33c42d80fd01f2 0x2c00686589773 0x9fc13e87ff16e2))) (q (q (w 0x101c19f856096e3 0xeac5c187749777 0x1ac17085829707 0x101452f406b870e) (w 0x22fe1fa88be870f 0x13c24cbc0a9132d 0x33c44644f1895e 0x297e2c78ae0911b)) (q (w 0x1aea277c3a909dd 0x162c2fe46bb801a 0x2b762418adc8bfb 0x20f234ec4850d39) (w 0xc2456d483d890a 0x283e2c58a0e95b7 0x2db2472c85b11c9 0x16541764ae18272)))) (q (q (q (w 0x2eee2148bba96db 0xf0a524c8d51491 0x12a429243c385fe 0x174624285d08a4b) (w 0x279a48bc30f122d 0x121c18c49e78b16 0x23b62c788ec8633 0x13221f3c47d07cd)) (q (w 0x163c11544c98b22 0x2a1e2338a868457 0x1d020b0c13302c1 0x121c0454741894a) (w 0x1ae036806a8117 0x1a92036c48714e5 0x120c57646a588fe 0x2bb610a8b0a94e7))) (q (q (w 0x1cf224bc58f092d 0x16541f3473d890a 0x2a6e2c78a9a87cf 0x2a324bcc58f12f1) (w 0xe140354a8d890e 0xe1615686a880d7 0xc5c1d0807b072d 0x8dc17c447f88fe)) (q (w 0x26263ca89889617 0x2ef650c85410a25 0x23b2550c0271541 0x1cc49c48ed857e) (w 0x2f062278448977f 0x264e22b80e51325 0x29925e1c49b0979 0xe843ad4a658006)))))) (q (q (q (q (q (w 0xb5417c46bd8d7a 0xe8436b4bc584e6 0xe843844bc78fb2 0x9cc17c4bc98d72) (w 0x2f3618b84be9797 0x2f3e13b827314c5 0x5a25e8c0a70439 0x204a5e9c21d000a)) (q (w 0x10325eac7d9062e 0x9c12b4bd7864a 0x94c1198bd097b3 0x31409e4bd1824a) (w 0x33c2cc885a97b7 0x2f7e27d855a97bb 0x5a400280cb16a1 0x94a5a8c74502f6))) (q (q (w 0x16025f0c55b0466 0x343274be385c2 0x2f9640380070016 0x1fa2556c0c51559) (w 0x137a5f3c7e50a3e 0xfbc2044be986aa 0xf61a5803c97d7 0xa7a0d6c1e70359)) (q (w 0x54c46b834b8e9a 0x7ac4b3474d8586 0x259e108886091af 0x141a5f6c4ed0b05) (w 0x14ec1954bef8772 0x5ec563453b89da 0x147c4054bf1851a 0x722405c8071006)))) (q (q (q (w 0x340a0406f80de 0x2fce25580070016 0x1aea5fac18f0539 0x3409d4bf78412) (w 0x2fee1f7853e97f3 0x1822ffc5c70bfd 0x45c08a80ad015e 0x45e1e68510822b)) (q (w 0x112a5fec3cd1451 0x5941274bff81ee 0xa841678bf69803 0xb41294c03854a) (w 0x94a563c211158e 0xb6016816517ee 0x301624e89970b01 0x1024207833d1321))) (q (q (w 0x301e22083d69323 0x15825ecc02917b1 0x14fa1a2c3450686 0x2f0229fc2110412) (w 0x1ab42fe4bc1875e 0x1bfc5d1458b8b16 0x105c4f446ad899e 0x156c36f85609813)) (q (w 0x9160fe82448dbf 0x280a605c2cd053d 0x16c4c54a439486 0x3345a74c0d80ae) (w 0x32c36e4b4f87f2 0x26dc28a46dd818a 0xebc4748294981f 0xa56225844501be))))) (q (q (q (q (w 0x3400580070cb1 0x1c09e48e98ffe 0x1c3984c11801a 0x304e3e7800d0016) (w 0x30563e8815f0ee9 0x23f260bc15b1226 0x21c08880af015a 0x22242df81d500ea)) (q (w 0x76c14985f90bf6 0x13ac1bb8500810f 0x157c28040ad86c2 0x112c2bd88990af2) (w 0x21c06f80e50f96 0x1f3c36386e9182e 0xa9c3db87cd0e5e 0x9fc0b682db0e12))) (q (q (w 0x1d6c0cc8011015a 0x304c0f584cf0fa6 0xb243c682d905aa 0xfec1f1831e810f) (w 0x1434284832d06d6 0x12f426f84db0492 0x19cc2d188e70982 0xa3c2fc85f7108a)) (q (w 0x22f43ea81fd0936 0x1dd410b87d1093e 0x1f4c3e6815b02ca 0x2d22056c0110f1a) (w 0x305c09281cf01be 0xdc00f8021010e 0x1e340cc80ad031a 0xa9c16487d30eb6)))) (q (q (q (w 0x1cc4267827f03d6 0x7e16c82d51826 0x1ec1aa88c1091d 0x2b6067842a810f) (w 0x126c5cb86890a11 0x73a088c1fd015f 0x21620edc5090d0e 0x123c393865b0bba)) (q (w 0x3c03d83a1053a 0x1c4748c13027a 0x17c35d800d0016 0x158422785370822) (w 0x160c5b1855b1602 0x7bc0f384fb09ee 0x150c51582f903ae 0x13041c884de8abf))) (q (q (w 0x2224422867303aa 0x57c0cc828f0bf2 0x18744748c130936 0x262415381fd14c6) (w 0x1aec45e89850592 0x34005800717e6 0xb5416c854316c6 0x94455b46878abe)) (q (w 0x34003813b0d0e 0x150c5b1800b0d76 0x1a1e2af82d505b2 0x31c0c68bd102d5) (w 0x214002842b0076 0x14041a283110752 0x15842bb852b0a6a 0xb2400280090ab6)))))))) (q (q (q (q (q (q (q (w 0x7ac2af84cf02a2 0x14ac2ad46898d0e 0x28ae54084ca9183 0x1b043c68457010d) (w 0x17c3cc87030f22 0x1740918986810f 0x2ddc2074b018006 0xf6c5808147019a)) (q (w 0x261a580c15115ee 0x2d261ed81070006 0x2d7e43f890516bd 0xe5c0af84b916b5) (w 0x2d7c2ea862703aa 0x1e5c360807b16b7 0x1ec5ae86d296bf 0x7f414a4b5b96b6))) (q (q (w 0x239c5ad877f101e 0xebc5af82930bee 0xc545154295888a 0x4541cb84bd08ba) (w 0x1a2c2e0862b108a 0x1ec0af85070d1e 0x1b04371876f0936 0x1e4c3c587030f2e)) (q (w 0xa5409a81990f36 0x2d8422283af00be 0xebc0a3801f0022 0x2f445a4844501fe) (w 0x2c0406f811f0242 0xeb421583650702 0x2cac2b081a10026 0x14d4280839b068a)))) (q (q (q (w 0x156c28e85790aee 0xb6416482a70a86 0x7ac2af816d05b6 0x1a1c26788c10d12) (w 0x90a00fc12b00be 0x4560af8b9712c2 0x9fc13e84ed14c5 0x126c08a4295803e)) (q (w 0xb2414e411583fa 0x187408a89890703 0x22f4310813d052a 0x1aec006800711d2) (w 0x13b455b8bf30016 0x9f412d84af09c2 0xa5600f827f04f2 0x132c1b583e31501))) (q (q (w 0x1434284832d02ee 0x73c25e84c109be 0x222424d8199022a 0x24142f68673108a) (w 0x57c0fe82430bd2 0x26242afcb71022b 0x187445e89850702 0x4fc09e86190c02)) (q (w 0x9e455b825b0a86 0x7c13e827f17e6 0x22f42af89848b83 0x150c143855f90c6) (w 0x2fcc13c8ab704b6 0x1a1e00f827d04fe 0x1e54344c2c90afd 0x12843de87fb0d0e))))) (q (q (q (q (w 0x9f42e080070962 0x170614a801f04fe 0x1fec344855f1311 0x2c25884a10f7a) (w 0xa5412d85430b82 0x9fc5f98279156e 0x200a2afc01f04fa 0x15f408a8475022e)) (q (w 0x96c2a182db11d2 0xc345f98279156e 0x10ac3fd87bd0942 0xc242568559061e) (w 0x3425886891312 0x9f413f82950abe 0x34258857f003e 0x9fc13e82950abe))) (q (q (w 0x9fc13e8a63003e 0x154c195455f803e 0x14d409484748b83 0x15fc2a9850106fa) (w 0x157c0f3801f05b2 0x2ac3554687852a 0x4040cf829f16f2 0x7c13c868712ee)) (q (w 0xa542af82d916fe 0x1be0d2806e8d0f 0x142c24d81fd0f31 0x1ec3ea41a591de) (w 0x1b4c0cc81d50d13 0x24140d288150f36 0x91c2f685e91112 0x2d9412241a582be)))) (q (q (q (w 0x6960d28797101e 0xd4c274841f1511 0x195c1ca84db091e 0x1a2c346862b0ce6) (w 0x664346c49b0a0e 0x1dfc5c186e10eea 0x1e043c187730ef6 0x2d41d781a50ede)) (q (w 0x1340288125089a 0x23be193839b00be 0x2e0c370868d0ee9 0x1e0c3b9877b0efe) (w 0x2d41d781a50f02 0x111c02d8125089a 0x17c47781c9031e 0xc9c280839b034e))) (q (q (w 0xeb423a806f01fe 0xdf4227812b0252 0x155429a81e70a02 0x15942bf851d0aa6) (w 0x2dfc00f827904b6 0x24fc14a855f05b2 0x6643c0401f8d0e 0x7c2c141a58ede)) (q (w 0x7e14a855f05b2 0x1b8c14ac59110ed 0xa5437a444780be 0x115c39c429580be) (w 0x1644421455f8c6e 0x18a62d186288d0f 0x2c00680070c39 0x344c2468d8ff6)))))) (q (q (q (q (q (w 0x74443c839490ef 0x23be5b3858890f3 0x25863c2815f1021 0x1b043c683a1010d) (w 0x26161e68b24810f 0xcfe19f83471041 0x298e19d83431041 0x262c19f83791769)) (q (w 0x2cfa1bcc3cd0892 0x1160e981cf008a 0x217425e851d1375 0x20d42d186610a96) (w 0x2a061068a389377 0x2312544c1fb0491 0x1602580c9d70a6e 0x1fa43ed870b08da))) (q (q (w 0x252628e8948964b 0x2cfe25884ad0ab1 0x136029804d1261 0xe5418b83551019) (w 0x98c52e4931872e 0x267e0a9899e94bb 0x19522d3c5a70875 0x18345b645b58b6a)) (q (w 0x2d2622d86168cab 0x296a5adc27116d9 0x2d6c3754a5b8572 0x153a5afc5890c1a) (w 0x116c30d4b61909a 0xf942924b6588be 0x28262108a0896cf 0x1d125a4c45f1691)))) (q (q (q (w 0x24641784b718a06 0x2e0e426883e9233 0x136a60bc09b0785 0x2af44f44c198ce6) (w 0x16845b285ab0d46 0x194450782ed1412 0x2af62d586030b56 0x49260dc84d13d1)) (q (w 0xf5a60ec0b501be 0x21021ebc51b1432 0x307e38584630742 0x30862b984d70875) (w 0x308e297827d0ab9 0x162430682af1235 0xb7c2f1491b8b1e 0x115c3aa4c2585ba))) (q (q (w 0xf8e1f18528984f 0x16225c1c05f1705 0x17c2d54c2980be 0xbb4616c6031857) (w 0x30c62958580985f 0x1562619c1fd0be9 0x115c4204c358aea 0x197e270865e986f)) (q (w 0x754260819902b1 0x16cc0618017003a 0x7cc0fd8a250b96 0x57c121824716d2) (w 0x16243068ad88187 0x130419684ca82b3 0x13845cb45b3897a 0x1e3c02f891a8b97))))) (q (q (q (q (w 0x246e3d287e90eee 0x188e5cb86230add 0x91a56cc88903a9 0xe843e4494b9296) (w 0x1b2438584631082 0x163402f812b0252 0x15c248dc91b0fd2 0x6644b74c3988aa)) (q (w 0x2d6c06182ea92df 0x18342ee85f10cc2 0x225c2ca85890d5e 0x17c39987dd0fce) (w 0x25ba61dc7770f4a 0x126445e87e303e2 0x14ac2ad84c3097a 0x1ddc357866102be))) (q (q (w 0x7f44b787e2987b 0x2db412d8c3d0fca 0x165402f85890c1a 0x1d743c78c3b0eee) (w 0x143261dc7a51236 0x1f821f1c50907c6 0xfa42934c3b9876 0x30c2128903161a)) (q (w 0x73c0ee85a10d2a 0x198442e8b690512 0x1abc2ee85f1106a 0xaac2ca815f0b12) (w 0xdac27440c38552 0x1f8261ec4df09b6 0x30ec3f388970186 0x246c2b2805f0f4a)))) (q (q (q (w 0x1ccc3c787770eba 0x127c35340c38fba 0x14ac618846f08da 0xf941f489fe987f) (w 0x142c28e8529164a 0xa2c00b859d012e 0x73c0e98695032e 0x97c17481450b42)) (q (w 0x1f940fe8b690492 0x24142ee85f1187e 0x1ee40af8a130b12 0x17c2b287330fba) (w 0xaa415582a70b2a 0xa2e2a182ad0e16 0x1f824b5c46d12d5 0x1e9461d80c30516))) (q (q (w 0x246c3ae87770f1e 0xa2e0398c1c8187 0x66414981d51296 0x21fc2ee85f10fc6) (w 0x1f840af8a130b12 0x1d743bb878f0b22 0x16024a5c7e700be 0x7c4a549ff9132)) (q (w 0x73a4a5c0c31236 0x30760d78b258322 0x2d863f3859116c1 0x23ec2ef807503c9) (w 0x5c5b084c70b8a 0x1ccc3ee87b9048e 0x7cc3f3815f05ce 0x7540e781d714f6))))))) (q (q (q (q (q (q (w 0x307441a82a70512 0xa2c0ea41e582be 0x9243f181991446 0x1abc2ee85f103ca) (w 0x17c3f385910b12 0x2ac10b41e582be 0x1e3c00f81e483e7 0x1ddc4a580c31236)) (q (w 0x1602061c7e10eba 0x19fc27441e58a62 0x171648687768517 0xabc2ca805f16bd) (w 0x177e3f487e70f1e 0x178a48dcb4915f9 0x2e324a5c27504f6 0x197c2804a7b8752))) (q (q (w 0x664147465f8ab6 0x50c11284e716bf 0x15c41b783e50a4a 0xcbc2f988a10ae6) (w 0xf9c28286030c0a 0x1154157859505de 0x7b40f485e28287 0x243c03d86c90a0b)) (q (w 0x17c54d457383ae 0x13bc5c6850096c3 0x144c311855309c2 0x228414781f11432) (w 0x180c30285f30cda 0x1f7c12d894b05da 0x1e3c0cc80c3055e 0x28cc4b9865e8c47)))) (q (q (q (w 0x7c451b8a19099e 0x18142f988a1051e 0x26411046058c06 0x2d9a110c293051e) (w 0x8ac2b8839f073a 0x197e2ca84930922 0x118c336c1270e15 0x17cc32b86a30cbe)) (q (w 0x181417682210bf6 0x7740ec86c90c46 0x6642b98b6103c2 0x28fc3ae87c90fc6) (w 0x8f43ee87b9093e 0x1fa4157859500be 0x140c2ef85430f1e 0x291c0ac45738186))) (q (q (w 0x2d2433441598b2a 0x211c25e85b3065a 0x1a8c0ac46058936 0x56615785950b56) (w 0x137c302804b02c1 0x7644af86610526 0x8040fb85a903ba 0x162454d8a130d5e)) (q (w 0x126c0ac819912de 0x1f743dc87e10fc6 0x150c157859500be 0x1fa43c7875d0fca) (w 0x5663d285730bbe 0x15ce11b82350afd 0x2aaa2efc49b0a19 0x17344608c31068e))))) (q (q (q (q (w 0x188e03d83948c0b 0x160232fc20b1471 0x8841764669889e 0x291e55784e892e7) (w 0x14ac302832b1295 0x5745234aaf8fbe 0x2e5c26f81cf06d6 0x284c358895f1112)) (q (w 0x1c2c55787e50936 0xa9c15582ad0552 0x30c39987dd0d52 0x2d9e3c781990aca) (w 0x1684145c36b0515 0x137a5c6cb9709be 0x307624d8a1312be 0x30742d0828b172d))) (q (q (w 0x257c4b981f70936 0x7740ec860310fe 0x25bc35485ab1426 0x8f439987dd0fc2) (w 0x1e3c0cc85950186 0xdb43a0428b8eba 0x27a4343854f07d2 0x2464174884d1706)) (q (w 0x1f842d586030d32 0x165402f87330f72 0x1e3c15482ab0fce 0x17c3f185650516) (w 0x210c1c68ad88517 0x104460e86b102b6 0x230451987e50e8a 0x309416e827b099e)))) (q (q (q (w 0xb763c781990186 0x124412d84110b99 0x195c301844f05da 0x13b42fd85f31396) (w 0x197c0f882e1051e 0xe361538595117a 0x153e2d0866b0b65 0x8040fb866102c2)) (q (w 0x30744b786af06b2 0xb741c687e50936 0x1aa40ee81d90f92 0x1f743dc87e1093e) (w 0x150c2ca80c30e66 0x1e3c3ae81990516 0x1e9402f81590fc6 0x25ac5cb42dd854e))) (q (q (w 0x284c1aa895f0fb6 0x2abc3f2849b183a 0xe363c781990186 0xcac279894b1181) (w 0x2e5a2f9c52b16fe 0xd4c4af81f7148e 0x126c60e8a1312de 0x1c2c15685f30fca)) (q (w 0x1f240ee81d9071a 0x1ccc3ee87e116ce 0x1e3c0cc85650186 0xa2c3ae82dd0fc6) (w 0x5643d2859500be 0x8c411a825082b3 0xb761aa895c8517 0x1ed21c6c5370e89)))))) (q (q (q (q (q (w 0xe8442845f3928a 0x21460f089408bf7 0x1f5a48cc1bb0239 0x124424984170742) (w 0xa940dc82e49283 0x167457e4945853e 0xbec17f84029297 0x78e0f182f092bb)) (q (w 0x17fc160496b84be 0x17fe15f87088583 0x1b524b9c3171275 0x25064a08491082e) (w 0x2abe38c8bc9154d 0x118c40f8bc7154d 0x1b3a4a0c941155e 0xfd429f4aa78742))) (q (q (w 0x2b661d087ca955f 0x2d9e248849508aa 0x21044f483a11761 0xfc41a3842a9707) (w 0x29ba612c55d0ab6 0xdc43704a6f88aa 0x260c3724371923e 0xe84365491f923e)) (q (w 0x30460058c109307 0x1a9a61dc4af0afd 0x7b435d4c3f8a56 0x23544014c4183d2) (w 0x57c18b88469887 0xd2e1a5829c988b 0x243a43bc80310ed 0x2fb2487c1e100f6)))) (q (q (q (w 0x98c35f4bed85a2 0xbbc17681e10daa 0x271e22789c6988f 0x1b0a19cc05b0671) (w 0x1d92624c7a300f6 0x1d7c3ad8769107a 0x1b5c22a86ca9897 0x313e30b8afc989b)) (q (w 0x3146230845d0c35 0xbfc3dd873d0f81 0x315615b85a098a7 0x24f262bc5950f49) (w 0x11fa5ccc15f1732 0xca40b84c598c4a 0x12a4252854898b7 0x56c12d825698bb))) (q (q (w 0x1b4262fc1d305e2 0x28da630c4e105ba 0x2fdc6054c6397ee 0x8cc35d4c658016) (w 0x31a615381c898cf 0x205a0c0c1810e89 0xc1924925924a 0xb04111885c98d7)) (q (w 0x31be23f881098db 0x206c22b83b913d5 0x2f32638c7e70e32 0xc5c2604c7382be) (w 0x31de16585e298eb 0x31e63ba82630fad 0x2ade55b826317c9 0x2c003800d0c6d))))) (q (q (q (q (w 0x10541cf884298f7 0x31fe0f486c698fb 0x221a640c5950709 0x320e3f587370f76) (w 0x321640c84550fe1 0x144428980ab10c5 0x39c074859c990f 0x322e297855a9913)) (q (w 0xa4a646c4570e09 0x3042647c19901ca 0x57c5e14c91836e 0x22940f586ba9927) (w 0xb6429d4c958592 0x1b2460f87e8992f 0x206400f8816983f 0x326e20b883e9933))) (q (q (w 0x3276406847f0da1 0x327e3cb847f0d81 0x328616c82d517e5 0x328e3ce8199102d) (w 0x144a652c1990da1 0x2c743fa42398472 0x1e7440b881f0e32 0x307e60f87c8963b)) (q (w 0x1c4a341c1990d05 0x79c17c4ca7924e 0x14dc61285809953 0x2c00387389957) (w 0x10943eb4cad801a 0x1fb46564caf8dd2 0x32c6212879c995b 0xe8436a84250d6d)))) (q (q (q (w 0x32ce2488493195e 0xe0265ac27515e9 0x109440f4cb79822 0x32c43714cb98df2) (w 0x32ee23187189963 0x32f638484630fb1 0x12542488455178d 0x330622a8cb8997f)) (q (w 0x10643f44cc39966 0x32ec40f4cc58df2 0x330e6618cbe9977 0x331e3e5807b0d95) (w 0x1d12664c0f10541 0x31bc3f34ccb8516 0x2f9c2b84c6f8daa 0x1aea666c7e90fce))) (q (q (w 0x333e24f8a37147e 0x22f2668cb630d75 0x2c3c3534cd38d76 0x2c3c268842a8d4f) (w 0x2c3a268c8c10b9a 0xd1c618842b1942 0x14ac46085cd184a 0x325e0a98c969943)) (q (w 0x261a66ac0271379 0x335e12b840f0062 0xd8a587cb0f1491 0x95c1c481690006) (w 0x10145ca84f908ee 0x156c16b81c5038e 0x79c5d682f914b2 0x9e446c8ccf146e)))))))))) (w 0x2d787a2 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,770094),(10,24846642993039092099235815724867576662424989868046),(15,16980582593),(22,68915671629080378624761991),(25,5050852365374812762992500056113287),(26,117112015749264),(28,136354006204615),(30,128104380047494),(31,75264598406562216347639958),(34,3367548648892260790728930442054176270729756678),(38,584376614251204040031361687691),(47,95),(48,16616688715103144019930474951534026758),(49,13651113095330943262770),(53,76472122120488911333630093),(54,2170475350252355925755882562535503),(55,4787153802824199158615353953747082),(60,100949106390483070995275783),(67,65893320060433422587740207),(69,26599578134329822517215302),(70,1139531114798727325),(86,977397680795213975),(87,287236849716500806075570077743),(97,117660227911766),(105,117659959222411),(136,287236849716500806075570118703),(138,19940752678828459972228400124432670767),(139,1099011914909573335),(152,80273610948643),(157,91819019944070),(158,94018043199622),(159,98416089710726),(160,124804368777350),(161,20771621605572304174734622122035249199),(162,14905419600110310195234),(163,92918531571846),(164,95117554827398),(165,99515601338502),(172,117660630597718),(176,2089335797133173826439968242941962),(177,1630361895557636173),(179,12416630951),(180,11275657350),(181,12215181446),(184,6937420966373282454330931436748870),(185,891425031574011810672575840326),(191,13423141001),(192,73148609107194111763841193),(193,1121530463204548777),(206,13355924648406880313355),(208,12483657899),(209,11544125578),(210,837769589873303595),(213,1139516821147680944),(214,1121502422638190765),(216,25942769225122153660684405521167855167062856146970),(237,287236849347309189185243791398),(241,11806492703664302792721),(242,1139544311153205436),(249,950361788171845811),(257,16617053857906804222975521130776256530),(258,282280554095039643588122443803),(259,11289920815357093109778),(267,837769598330101906),(268,1089973376620331187),(269,1089971177462849682),(270,1089973376486105234),(272,52174511276858908223245567086349860904),(275,12322848430735546228806),(276,38690238337073308825485341),(277,14020966716625669070901),(284,1094498966950027442),(288,13318999609771288756258),(290,11437499272096421175318),(325,103916131229862),(326,1094477526137757864),(330,133049028067420),(344,11585118260682304167978),(349,626472924476854018960980017339),(350,16376553682),(352,2515266397298923014271456770277404),(363,41875732788920912745319613487235129512),(366,109411771653779054783848495),(369,76169447916704787936460956),(385,14794739153262386675778),(396,103375480398456633684475911),(399,247614002861602096447494873094),(400,6937391252185562137352696987500616),(405,139104597016749),(410,9335115476167445512380),(412,15906463915),(415,1094502817254269129),(418,136903225057464),(421,103366643826860),(424,2028466290842674116885172300431366),(427,120960977617100),(429,1103507267192979656),(440,136351656190009),(444,8966167083895043580058),(448,1139516821147631786),(450,4722789856972705759261),(451,119861331779735),(454,626472924550667999259517182118),(457,9150648024434629542056),(472,136904835391622),(477,76473745663674071199154376),(480,916177787583101432530488442964),(481,282280555275775397087943393298),(482,122407428963142850071593026),(491,8966135553199758000274),(497,921139219441970303187357696050),(499,4612095889978306289712),(547,102262702309434),(562,2515266406971510306941989988876316),(571,138553297944732),(572,1094495120471548054),(575,12322888959833657434129),(582,76473745663674071132037320),(587,11806479192865622056977),(590,136355885244595),(591,227),(612,4464535454784581763097),(613,1621361843598065704),(616,76473745663672971284644009),(617,136355079848104),(618,4650209049288385189583074884517069763633700946),(625,93699757370984193409343538),(627,269902968788159846498022473772),(628,1639378441399271468),(631,127557107556497),(632,138554371711148),(639,1139544861781491921),(642,963869288183242838),(658,297140974714950986839901093940),(659,13724936101522781667380),(660,13724936103172250435636),(662,1121529913046376658),(669,9335169527058145902765),(670,1117027414004367540),(671,9298262511619103187123),(672,1135043461982617780),(679,59485386955573298366970991795922845730),(687,8043483057952845250653),(694,4237315833064303522959802078134545244209348674),(697,139104060121269),(706,76473708738656327737770163),(707,1139547611231699154),(708,28992077918),(709,4612231017210527318076),(715,14351864145614343323654),(716,8929061901821495361679),(717,2312442300355490579888528234397714),(718,14942159955973048975366),(719,14315123789751604543522),(720,15089887040847405711394),(721,3449143),(722,118211594076303),(723,232760536037143348928926007322),(724,3547451),(725,27717009502),(726,1139547610761617589),(728,3514641),(729,108816532174561988472799270),(730,2892057),(731,3514649),(732,3186971),(733,3318043),(734,3416349),(735,3514653),(736,9335174025709970989229),(737,14499591230488700059682),(738,963870381587308601),(739,14794739135668052885538),(740,14499591248083033849922),(741,13356510121307851415599),(742,1139547611231617208),(743,3813582614325309221811945441273082303073534018),(744,38689869442725882091987023),(745,1445681871819456550),(748,4722789847075960176654),(750,3547439),(751,13651108587333000773682),(752,11326751249810657181730),(753,963869287847886934),(754,19441987887311658655405553198144315410),(755,3383607),(757,16624574910307145563291670),(760,3547447),(761,1135026965750415424),(762,4722789854223926706202),(765,15200693629171926687761),(766,14020088512500852293692),(767,702630266581557309),(768,80273610948675),(770,76473745663674069051441309),(772,1445681871819423758),(774,3547457),(775,3187015),(776,2028448957264014187361744988487686),(777,14647165200672710262850),(778,3318099),(779,14942313105852063088706),(780,80273610948709),(781,15052993570294320398402),(782,80273610948710),(783,1878064824006098994),(784,1089951383434608754),(785,100948774286038799349047313),(786,3383631),(788,2744631),(789,3481935),(790,3514703),(793,3187027),(795,702641815480746012),(796,134156727894099),(797,3383639),(798,316947410142773538019747749910),(800,3514711),(802,3383643),(803,3416411),(804,3514715),(806,1139513522008572042),(807,1116972981198831736),(809,1715941833081323608),(810,238048629981240),(811,3514721),(812,80273610948714),(814,136355885326525),(815,1139544311555612853),(816,3449191),(817,76473708765686722736128212),(820,139104597016669),(822,117657475661852),(823,2973999),(825,3481963),(832,11806479192865622130736),(833,32340979549720044529565710),(834,139102919409821),(835,66526762434640),(836,1089933785140699151),(838,98967590600806),(843,8389353560),(845,38690090862203211298308152),(846,100949254004974105169363023),(847,12802463769505168965646),(848,837771247530205330),(850,1540278906819895321),(851,9003105606939157668054),(852,576512433712496688),(853,120410617364618),(854,623997044361196096786141708457),(855,28186771550),(856,28455207006),(857,75264598406563314047271062),(858,824256598411174023),(861,1026919683100868776),(862,9664340014),(878,100615448510488),(879,9298280542513306992820),(894,11806492703664504242205),(895,76171514204269013099806900),(910,76473745632148873740386504),(911,1139516821147566234),(913,819735405792378934),(915,837749804301860922),(917,864771402066083904),(918,38689094629935189449990173),(920,80273610948686),(922,14315123807345938333762),(924,981864992377716826),(926,4722848418613416312911),(928,2454431560583041301546289728946210),(930,8929061902373466046630),(932,101167352135857),(934,869297544702107826),(936,1135006073687965820),(937,1630397080600928354),(938,104575551798932480008347677),(939,972895730300936330),(944,118207835914375),(1029,1135043461781430389),(1040,1094495120471548102),(1041,1504246261309063238),(1042,196819561537603),(1043,196819561537571),(1044,125359158403281),(1045,1089990963436904531),(1046,2941231),(1047,16643833945),(1048,837755299443515453),(1049,995415378108162204),(1050,3449209),(1051,4464634531777360658488),(1052,136354006204625),(1053,3383599),(1054,103367400792108542938767439),(1055,4722911482202540408888),(1056,70375053164624),(1057,70375053131856),(1058,3481959),(1059,38689869460746878073749542),(1060,824256599552082054),(1061,4722911475605470642232),(1062,16644751449),(1063,100617260548153),(1064,96718788480624496352813073),(1065,11142297321521979711530),(1066,1094478076094898346),(1067,28723642462),(1068,11142315338119512449038),(1069,118209782169742),(1070,11437526296992653131814),(1071,833266548324089990),(1072,9298276039463032791218),(1073,837771247731761298),(1074,118211527385238),(1075,134704738697353),(1076,139104596877450),(1077,38688024574646132289126426),(1078,851266649557827642),(1079,136905573990601),(1080,1139513522008596634),(1081,963850593868234838),(1082,2892097),(1083,1089970077414260850),(1084,232756908816962640674497576974),(1085,3121473),(1086,38689094629935190389702730),(1087,3416379),(1088,105565599572026),(1089,119859653386330),(1090,1134987379708313724),(1091,2028448957264014187371642338213922),(1092,3481903),(1093,1094493471136465043),(1094,100615448510550),(1095,16980418780),(1096,3449175),(1097,38689426680315922522431502),(1098,2810191),(1099,9150548936445525671993),(1100,1139536064883155144),(1101,1117010367546597430),(1102,4722762847470978908182),(1103,136351656386614),(1104,3416445),(1105,9187573042176412975271),(1106,16980418748),(1107,869297544769192109),(1108,133606032556210),(1109,16309330098),(1110,103366643826827),(1111,842270997189091467),(1112,3468402265405987979312),(1113,120409073827982),(1114,986407080079573139),(1115,824241204979908742),(1116,102814740168794),(1117,2580791),(1118,1139547611231699122),(1119,134706416558269),(1120,1139547611231748280),(1121,1139547611231748312),(1122,16644571265),(1123,136351656714294),(1124,1134992872366907451),(1125,8929061886975671803965),(1126,1121521666105204940),(1127,1134992875118403645),(1128,9298276040561604878514),(1129,16644055142),(1130,16309330130),(1131,106115490046121),(1132,16711983288),(1133,986391685037965469),(1134,11585037196439035699226),(1135,599229175598864247485581377675),(1136,136351858475181),(1137,11806492703664302841873),(1138,824243403734728790),(1139,3449203),(1140,98967590600810),(1141,109417121718520516639801386),(1142,4612208486566060294173),(1143,4722789847626051567654),(1144,1121529912375042229),(1145,138554371571884),(1146,102816753819802),(1147,16926990841658739207225358),(1148,102816283836554),(1149,16616688732438838669006218255830958086),(1150,2028404384168011861222355525255174),(1151,2170465435547780508135207559380998),(1152,842258352066740240),(1153,1693419988129865753),(1154,3416435),(1155,11142315338119445266446),(1156,35063091988392191936053318),(1157,1116998267818156087),(1158,963817603619823671),(1159,38688541105998743982129169),(1160,13651153631026661179442),(1161,101167352037514),(1162,1089992620221554834),(1163,1139531116543705242),(1164,66497856833793073716871316),(1165,20771215905378286088261154794421739554),(1166,1135028616293875868),(1167,136352327213111),(1168,623980117333645621125818163356),(1169,9298028310144627318940),(1170,136351925076011),(1171,109412029912708484048576559),(1172,896334479143021898660829421615),(1173,100615380688935),(1174,981847947598389338),(1175,120960977617083),(1176,100948774335582793699549198),(1177,11437445227251558113302),(1178,9335174031210079281335),(1179,8117553791813956362419),(1180,10335928343),(1181,13208332681418425950255),(1182,100949106390486919353589774),(1183,46),(1184,871585959133831136442225246295),(1185,13023977843318680387640),(1186,76169411027718040785748122),(1187,7505387898412236316570225952514146),(1188,136901546647641),(1189,16616688747293212372292601787174699014),(1190,9335079442422691348680),(1191,1117027414004408500),(1192,139102986403957),(1193,139100838338653),(1194,990912328639144083),(1195,11621966739224950030378),(1196,139104060407989),(1197,11585073225236054728730),(1198,1540282755446235158),(1199,3416427),(1200,1116992771199459367),(1201,12987084357369613451293),(1202,1103514963975757970),(1203,76171477315281164759933111),(1204,13355960682153647882282),(1205,11806492703664235683857),(1206,35063092006408789468790858),(1207,38689574254271261716135983),(1208,120409074057386),(1209,108202661326189092844003375),(1210,138553096110173),(1211,120409141239978),(1212,4612109392530448465962),(1213,1089975025887764626),(1214,1135040155125456974),(1215,1139544860908855483),(1216,136905573990505),(1217,981863889644429391),(1218,8966144560948835467414),(1219,118211594076294),(1220,837768498281513018),(1221,1094495120404332698),(1222,7084252354570109820987),(1223,118211594215559),(1224,8412710711340798935190),(1225,38689869388681037228761117),(1226,120410617782426),(1227,133055739748507),(1228,14161469587),(1229,7084401006900703273116),(1230,9335169527061367193780),(1231,136352328261805),(1232,7084387452663326171179),(1233,1121529913046393045),(1234,864754357286756416),(1235,105560834596928),(1236,2744635),(1237,1616823056242884630),(1238,136904768684149),(1239,864792845495984296),(1240,1914089222441615402),(1241,864790096045736000),(1242,100617260548230),(1243,14161502355),(1244,9298280542513307254996),(1245,69955552220664109067963232467118645286),(1246,1094477526070509718),(1247,136905573728361),(1248,1094477526070542490),(1249,869297544030929050),(1250,129757943038001),(1251,139104059367485),(1252,139104060383445),(1253,1139547611231781084),(1254,1950091627960090650),(1255,79170072223793),(1256,9039899997201130422428),(1257,864793943195304000),(1258,963875878675734592),(1259,16913006721),(1260,133605831188693),(1261,1094498968963555482),(1262,1121530462063894697),(1263,136905573990569),(1264,118211594494102),(1265,8154384215269987958920),(1266,1094498968359362743),(1267,4612231017210527285304),(1268,70375053164632),(1269,4722789871818260496410),(1270,21542994014),(1271,68725584314442),(1272,1441220604597829661),(1273,1558314196654440474),(1274,120409141239986),(1275,76473745663678469782593736),(1276,2028466291749516060052333485178886),(1277,134702725243050),(1278,4722762843622621134918),(1279,9335151504965135564988),(1280,287236849347507371761057022026),(1281,1099011914909311159),(1282,990912328303599755),(1283,576512435457556509),(1284,12987084355170590122057),(1285,12987084355170590228505),(1286,121504625573976),(1287,1441220608355999797),(1288,38689426680334067081797654),(1289,27918336094),(1290,576529478089113629),(1291,1062977069368320145),(1292,133605831123122),(1293,8929066404872709161106),(1294,4722929496601989464156),(1295,102816753819818),(1296,574464631308591724591334948998),(1297,4722789853673566847002),(1298,117269494144196338226946082),(1299,4722789852024635015190),(1300,118761685926023),(1301,297137347420983308888509530152),(1302,1639378441399312428),(1303,118761685926088),(1304,109413756493959),(1305,1121523865061089449),(1306,16644776141),(1307,101167352135848),(1308,1139544311555596466),(1309,824256049930616982),(1310,869295345343209638),(1311,1121529913046130869),(1312,4722789854223926640666),(1313,73450582312183786861117594),(1314,1396214294534086678),(1315,307042076661049923723839471650),(1316,9298276039463033012434),(1317,76473487157030168680571050),(1318,76473745663674071132086487),(1319,1049444828667314345),(1320,103366643826845),(1321,693636815651946630),(1322,1139541012618371282),(1323,118761685844051),(1324,1121530462130938039),(1325,123617277192009961460531234),(1326,4722911470105966075952),(1327,1441220604597854256),(1328,11544125583),(1329,1094495120404390089),(1330,981886983818403975),(1331,133603012305043),(1332,100615380738099),(1333,1139540462862344379),(1334,1508769654561849426),(1335,4722929496601049915452),(1336,8929070911221921120426),(1337,12618090910408166268998),(1338,11806492703664504217625),(1339,576512433712496696),(1340,995415378779332754),(1341,125358554357905),(1342,851282596369686674),(1343,139104597278893),(1344,1139544311555645621),(1345,13318846477486608433158),(1346,1094477525197996179),(1347,9335147000265996673211),(1348,11437247068317056942099),(1349,259998239548003133278107533346),(1350,284758853980834210783664201807),(1351,120960977551547),(1352,120960977428555),(1353,1855553419583356976),(1354,4192714342501109059612010883309064809450373186),(1355,118761685434451),(1356,940909693458729988909940834361),(1357,563001634830377008),(1358,1139547061408727245),(1359,103366642786331),(1360,118211594018951),(1361,119305602318428),(1362,118761684885575),(1363,79171682967631),(1364,8929215044004330766538),(1365,1139536064882999453),(1366,101167351947411),(1367,9298262516566905512115),(1368,1089990971155439762),(1369,8929206035155875692742),(1370,76473708662090184122540187),(1371,74960116241692341310070841),(1372,1139544311555875029),(1373,284755831186615783449415794710),(1374,1427417853996022260253841507317552833334935586),(1375,1089988771796639931),(1376,1139544312226742453),(1377,990912328236220554),(1378,8929215044004330766540),(1379,1094477526137757831),(1380,6490997537324055928356931486883896),(1381,1441253594174595132),(1382,972895730502123655),(1383,1121502422705299632),(1384,139104597278925),(1385,1139544860909068498),(1386,136905572950073),(1387,8929061901822569136274),(1388,119852807888913),(1389,1135044011537137865),(1390,12618090910408166268950),(1391,11806492736650255753272),(1392,29922832695026112912244742),(1393,1139547610493149365),(1394,1139547609687875765),(1395,4722888963654916227154),(1396,842273746773524627),(1397,1612416766616059942),(1398,1099011912359174291),(1399,136349911556124),(1400,1139540462862180509),(1401,1121523865061040297),(1402,1139547609419415733),(1403,8412701700842472407194),(1404,1094478076094898330),(1405,990912329109119180),(1406,122105197422654854925770786),(1407,1121523865061171369),(1408,134703060787329),(1409,76473745668182069678473425),(1410,2974031),(1411,7932964744540468871319),(1412,102816485294234),(1413,1103488024195801264),(1414,51683221241921),(1415,9298276039463033053394),(1416,1139513521471725722),(1417,981904030141407378),(1418,1139544860908757171),(1419,1094478076094881962),(1420,1121529913046163637),(1421,68725785722968),(1422,777502516148421481818412220463),(1423,9335079442422691332250),(1424,136354072313945),(1425,1103514961828012178),(1426,11142099159290017587238),(1427,1117020815122301078),(1428,1950085030084952078),(1429,114912589840528),(1430,9298023808193931870364),(1431,6899906535768877908119),(1432,73148055835491134084399250),(1433,837755298839748666),(1434,8966135548799832473746),(1435,101716705116304),(1436,114852675792886373519163437),(1437,1094498968963571890),(1438,1094498968963571893),(1439,16711983320),(1440,73450582456316567458594962),(1441,15237433987234829778958),(1442,100949253964441708053258310),(1443,981902926401323098),(1444,14942425704639981224002),(1445,73148055835466941607329927),(1446,73147133372170714242826386),(1447,118207634554904),(1448,8929061902373466046641),(1449,8929061901821495361670),(1450,9335151499467107565724),(1451,5132053817913626334644123978662043),(1452,968374534997622918),(1453,1441218405574606873),(1454,13651113095330943262802),(1455,11585037196439035723823),(1456,68723839295536),(1457,15369437304),(1458,15053106169082238533698),(1459,106393515483032982827761681),(1460,11437499272096421175334),(1461,1139540460714762419),(1462,175926223011896),(1463,106115422945453),(1464,6863017558368784269427),(1465,968374534997680271),(1466,128107534688406),(1467,118210855911559),(1468,73146948904731627220058258),(1469,13651680549432069603352),(1470,73146911988722732079726738),(1471,1139547611231781052),(1472,819718361281486902),(1473,963840695310450705),(1474,1139513522210095274),(1475,995413179554291858),(1476,6174736449),(1477,104576031423286146071388186),(1478,4036603678768488501333539082732380446903304226),(1479,990912328639144093),(1480,73148055839996933675049160),(1481,1139544860908757149),(1483,13355929156955920621615),(1484,2089320948200596116642836349575182),(1485,16913465473),(1486,1121502422369714342),(1487,423374102792110105),(1488,1116994968142667834),(1489,1121523865061171383),(1490,828762946549137542),(1491,125906430140503),(1492,1134975281925840971),(1493,1089987120784113843),(1494,134704335896755),(1495,120407731691654),(1496,14362026062),(1497,1103483076057931942),(1498,128107601912018),(1499,133048558100567),(1500,968376736503939206),(1501,1121514518809747640),(1502,9298276039463032750258),(1503,10334953487),(1504,120406858768467),(1505,13208386729564038815782),(1506,1139516820879220912),(1507,138548129792081),(1508,85771571306524),(1509,869298094457921712),(1510,13208337187767973437478),(1511,869296445190406190),(1512,74055635513298410416554126),(1513,8929061900174174257319),(1514,138546787311687),(1515,972895730435014790),(1516,101167351849095),(1517,824252750187544710),(1518,8929192507862171205778),(1519,136905573728433),(1520,9187523484988258820246),(1521,626471412470831097305934168220),(1522,1116991675178483832),(1523,9298249001915302977622),(1524,13355924648408021327914),(1525,1103500670391722134),(1526,139102986395821),(1527,13651113095330339184727),(1528,1094477526137757873),(1529,124806650757288),(1530,103366643826731),(1531,8412557571359201657000),(1532,68915413320611904489603206),(1533,1135041812513841332),(1534,1094495120471548039),(1535,990912328102273181),(1536,6789226075724801294471),(1537,68915671624569631903293594),(1538,76473708765672976156090523),(1539,8154424767462272884882),(1540,576527279065890903),(1541,1139513522210095258),(1542,1094495120404078731),(1543,1099011912291991699),(1544,1026919682631098536),(1545,98967590600782),(1546,100060793004071),(1547,282280555275775397087943393307),(1548,1914089222441812010),(1549,1117010363922759772),(1550,38689869460746878073782314),(1551,76170222544825900992282710),(1552,517286689427102108695301729244003095109658),(1553,1121529912375124149),(1554,1121530462466654392),(1555,12765570287405265018909),(1556,3539072),(1557,3383424),(1558,2629760),(1559,70373106745400),(1560,1139547611231649980),(1561,38689869402176441069002778),(1562,9335174027911947329752),(1563,576512435457490973),(1564,14020102025498824761404),(1565,139104597352636),(1566,110025605586145804856688682),(1567,76473745663672971553325268),(1568,1026919683100909713),(1569,15369650290),(1570,2596433187819015579085188584890415),(1571,792356585258722914493996171311),(1572,864770297587687439),(1573,12618662937379830685742),(1574,1135026962529230864),(1575,16617053857906804223007045228454862882),(1576,15052993575241854238749),(1577,981855093685608515),(1578,1012665177679282903948303024157),(1579,117660630130774),(1580,15237474523479766589457),(1581,56831352556529929865878990329846833225),(1582,1693423836756484184),(1583,6491118844266153752437046743785486),(1584,896340222610499650034677964816),(1585,8412557571909225906344),(1586,626466575550026989830371754123),(1587,1103507265045233832),(1588,8707655931444491026493),(1589,13423403147),(1590,28317977034201835197020367066700613680192880394268),(1591,100954456486731589173764143),(1592,5030636809367915699252357032009754),(1593,108202698242195238399959087),(1594,13208332681419566997542),(1595,64684505060910222651138134),(1596,1116992768381034553),(1597,8412526040113757782044),(1598,576512435189047369),(1599,97318389530640),(1600,423374103060545565),(1601,539769061058762446553242501160),(1602,138553095700573),(1603,9003105606937009922230),(1604,122407096840672632358789126),(1605,1121529913448792245),(1606,864776896603971648),(1607,94904624852840719457837085),(1608,1026919682966642856),(1609,108203104088588605979025455),(1610,76471679376109845565808812),(1611,1139547061408506029),(1612,106111194562666),(1613,4722911482202540400696),(1614,12323073617864277221423),(1615,100952168775183136440401967),(1616,76473745663666372805591208),(1617,1116994970222714923),(1618,648550785088839696),(1619,896315740792817874105564258332),(1620,106115490054317),(1621,9335174015264610517173),(1622,981883686357368922),(1623,16643727438),(1624,136351924822074),(1625,12987624799772540125276),(1626,1139547609419407541),(1627,626466575771405937512113602728),(1628,138555109113945),(1629,1135043456009175133),(1630,138548934844494),(1631,106394769933689238382665816),(1632,1135043451781079129),(1633,106394770402072398003945563),(1634,138552827412569),(1635,981863889644150799),(1636,103366643761309),(1637,8929075414271926919334),(1638,7707939646129764596837884078243900),(1640,6789212565475876470904),(1641,626472924476817994559859818664),(1642,8965959893569615552647),(1643,968389380955103382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545692,get4 s2545692 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545692 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31343fb8b2116cd 0x259a1b1ccb31986 0x8441298279093e 0x1f541d086d28713) (w 0x1e7c0cc881892cf 0x2b5c0188b5296cf 0x6b46314b959332 0x1d32626c27911b2)) (q (w 0x53c356474d8412 0xe845a146ad84ee 0xb646544b438ca2 0x1404432833498c7) (w 0x26d2654c4ed03ce 0x32a2661c6bb000e 0x127c32f8cc305b2 0x2fe2593c01f164e))) (q (q (w 0x103a5fcc00b000e 0x160201cc4090072 0x2ccc3c84a0d941a 0x253c5f5853c9667) (w 0x95c0bd8bf697d7 0xb2445281ab04a6 0x333e13b8cc29953 0x31320c0c1810a01)) (q (w 0x2f4c3a24cd98d5a 0x25bc3684bd3946e 0x25bc4064cdb8d82 0x126c4a34cdd8f2e) (w 0x338624d86f299bf 0x16ac3288941183d 0x1c463888c7a9283 0x2476225891d0899)))) (q (q (q (w 0xb5a62ccc590ca1 0xb5e0678cd7079a 0x2e0c316847f1979 0x215c66e8cdb183e) (w 0x2b3c15381f105ae 0x82c2a18cd103ce 0x239216bc12905c6 0x5a40018bd9020e)) (q (w 0x33c66b8257079a 0x2504472ca6707f2 0x248216bc12905ae 0xb8c10582d7029a) (w 0x118c5e442d78252 0x27a44218921978e 0x2e0e1198bde9283 0x248c5e9823105f2))) (q (q (w 0x2bba171c12905c6 0x25046598cb908c6 0xb8c4a0c5ab0ca2 0x1e3216bc2d70252) (w 0x1e3a171c78f193e 0x1c2a5efc6e30832 0x1bb260fc6d90832 0x4ac16b4c7b8832)) (q (w 0x327664e87d285af 0x9e44a0c1291281 0x140216bc12b05ae 0xc141a28c9f91e6) (w 0x2fc426788a30856 0x9e462681ad173a 0xe245de8a19019e 0xe26108874d093e))))) (q (q (q (q (w 0x228e36a807b0fad 0xf2344c6890da5 0x12b41bc403d8316 0x24f6243893c86f3) (w 0x309a5a2c4851689 0x7c64b4bf188fa 0x2f8613a8be0984f 0x2822521c2091485)) (q (w 0x7c35644818902 0x14ee0a9853a8d5b 0x303a273c4a709cd 0x129c5234a09842a) (w 0x24c62418930948f 0x29ba47dc13711f5 0x16341144a6f8b1a 0x18f623e863c8453))) (q (q (w 0x2a52243c4871889 0x4d400a4a9598ba 0x12062c88480802b 0x2e2a607c58d1871) (w 0x164c4284485890a 0x120e2418aba90a3 0x29ba52ec59314b9 0x4ac4a0447d88fa)) (q (w 0xb5e16b838919b2 0xe521c4cc6f0fad 0xe8449e49418742 0x2aee02a88de94df) (w 0x140201ac3070069 0x2f6a5c5c38306fa 0xc2c5614bdb8196 0x2b0e35583d907da)))) (q (q (q (w 0xbec3e18a730f71 0x4045a58bb89873 0x2cc25a5c0cf0242 0x3252598caa10056) (w 0x1c7c14f81b70412 0xa72622c2d70592 0x26740e181a3192a 0x311407e82c90e9a)) (q (w 0xb5c00f82d70356 0x6f60de8c108387 0x6f414e84ed17ed 0x9dc1398279133a) (w 0xb5c16488a50386 0x311635d8cb68387 0x21dc38889931311 0x28da388ccad0bc6))) (q (q (w 0x1c524c4c57f0466 0x1fca4c9c717194e 0x264c22b87ef1252 0x262627b89889253) (w 0x14f450649938e22 0x7ac4c989171312 0xbe4426812918c6 0x16024c4c1c305ae)) (q (w 0x27a448b844f0a7a 0x6042708928922f 0x210c599895f0736 0x60642689e91426) (w 0xffc3f18cdf0fc1 0x259c0b28b53016a 0x11241d787451332 0x113c44888e712be)))))) (q (q (q (q (q (w 0x27a43578a131086 0x262416a82f50302 0x70c094812b109a 0x126c30e492985ae) (w 0x251c006800b000e 0x113c473895f111e 0x23a44f486af1426 0x70c494871110ee)) (q (w 0xb6416a884d0252 0x221a006c2d71312 0x245c38845218a42 0x9dc13982f30a76) (w 0x4a40e182d7001a 0x30040a3400d909a 0x60407f80fb043a 0x47c094814f03d6))) (q (q (w 0x2f2a0c0c1c3001a 0x4a438882d51326 0xb5c63181c3109a 0x223c00347118302) (w 0x93c4f48169089e 0x18942fd421d843a 0x2b122fdc2e30f1a 0x113c2c08a9d0a72)) (q (w 0x3ec10e82d513d2 0x3408f884d0e22 0x60416b8c630386 0x178c4a88c9a801b) (w 0x27a4227853b17ca 0x96c13b827305e6 0x3616b884d001a 0x320c0c15b049d)))) (q (q (q (w 0xf5a006c2d7003e 0xa7c08080f9093e 0x1b020e1c2c90422 0xc5c2e7421d8bf6) (w 0x1b1436786c718fa 0x27a4421836d0d92 0x144a29cc8570c82 0x25bc0f885010aee)) (q (w 0x173e15382f50fa6 0x1f4c25985cb0b05 0x130c31a81710b9e 0x1f443db8a950606) (w 0x14e41d083a50f92 0x115c22e838918ba 0x18b4320895f089e 0xe6c1b68bc90d32))) (q (q (w 0x16ac42b8a1313d2 0x87428185651086 0x70c0958129093e 0x70e42682d7001a) (w 0x9e4650849f09a1 0x3616b800d0386 0x32a20e1c1b70345 0x87616488a5199e)) (q (w 0x8740a68b270a75 0x87616488a50e9a 0xc0e1298bab19ad 0x9dc1798c3b1985) (w 0x2daa181cbeb0606 0xb545e5825309ee 0x874613830304e6 0x12ce07287148607))))) (q (q (q (q (w 0x1a0a29cc96f0bea 0x21c29c87f1198e 0x3944e6864a810f 0x2bbc6588b2117e2) (w 0x56c5aa82a7010e 0x94c12b81f10a1e 0xf341d7849f1572 0x2c9c2588b54810f)) (q (w 0xf34043827705e6 0x127c1818ab90072 0x33c10e812b0252 0xb5c00f82d7001a) (w 0x21e0048aba801b 0x876323890509a9 0x1f5a16bc4c30a01 0x126c2414303862e))) (q (q (w 0x13565d0878e8907 0x2e3a29cc0e50e35 0xc5c3f745cb875e 0x1ee22e7c40115ba) (w 0x3943f745fb92ba 0x83c09f46358e26 0x1c4620b87e88d8b 0x23ba3c7c00d0025)) (q (w 0xf2451744b5896a 0x221e1e684448793 0x288a474c411152d 0x115c3fa49178332) (w 0x143449584c09253 0x102420683af0626 0x251e09487189257 0x22d24a8c35510f1)))) (q (q (q (w 0x290c5de48b58192 0x26f24aec211093e 0x26d24c4c2111092 0x1aa24c9c20f0192) (w 0x2d945a48a5b15fa 0x96c12a49cd93d2 0x11543298c0e84ab 0xbb4157879a8ca7)) (q (w 0x2ba2506c5450a3e 0x1b92424c20f1092 0x15e42254a43884a 0x127c02d8a0307ae) (w 0x319254ac29f054a 0x18f254bc2a105a2 0x84454a463d88ae 0x2aee0408124952b))) (q (q (w 0x67c6324b8f93a6 0x2454a4a97952e 0x14c588812e952b 0x4f2588c1250102) (w 0x2e86150829f041e 0x2eae07c80f10c6d 0x5622e9c5d305dd 0x2f2e20884170812)) (q (w 0x300607d888d116d 0xa1261dc20f0549 0x2e965d281470296 0x1122632cc8d0f4d) (w 0xb4c5d04c6f88da 0x212c1558740991b 0x180c1388b5b14ea 0xa9c5654b5b8b56))))))) (q (q (q (q (q (q (w 0x325609386d49597 0x19244f488e90871 0x2a544ae48e990ae 0x328606788e8992f) (w 0x1b0c3d1847f1895 0x19445c786250c76 0x115c31e8491016a 0x18f63d387b10f5a)) (q (w 0x27541d083550115 0x1b0c3d283b90f46 0x18f438287af024e 0x1ec43d387a5082e) (w 0x105c2e887088117 0x115c389870b0e2e 0x173c05a8b108c7b 0x105c42b86410f96))) (q (q (w 0x25d431e87db0fe6 0x2e3e3c78c971836 0x13c1fbc3f70239 0xa8414f82330a7a) (w 0x32fc22782d30b02 0x49c2d5865113d2 0x14f664b8b8f109a 0x238a60dc3170fa9)) (q (w 0x9c43af89ed93da 0x49c29e86ed0d96 0x325c3c7808b171e 0xc1c1f58bd68117) (w 0x26242d2853d87b6 0x2626004885b019e 0x105c503408b8116 0x1432503c7a50e0a)))) (q (q (q (w 0x80a5c7c1370272 0x287428483bf06de 0x1c445f382b9043a 0x1abc4738a13199a) (w 0x1f743dc85ab0d46 0x9c4376421d8fca 0x2126062884897af 0x1f843f1849b0439)) (q (w 0x210420b841d0842 0x21ca625c97513d2 0x1f92604c55f1812 0x25d462589e9082e) (w 0x281c604820f0c9a 0x2e92604c287047a 0x290c34b4c4b9326 0x148c1014ca78f6a))) (q (q (w 0x24c573850d0652 0x221424d83b907fa 0x32143f4881d1026 0x30e462e845108a6) (w 0x19044f486870d2e 0x1abc473883510ae 0x126c10e88408407 0x1f843f287e308aa)) (q (w 0x105c20e84210e22 0x1e3c11e8ca70406 0x8761dc85de8407 0xa1c6048c8d0405) (w 0x80e045878f1896 0x1eb43d888470f5d 0x80c10888f88a47 0x13144e642038116))))) (q (q (q (q (w 0x279c507854904de 0x180c35788350a3e 0x212439c4c098b56 0x203a045c08b0406) (w 0x2d456e84011836 0x1904004820396a6 0x1e3c0ac841710ae 0x33c5a948498116)) (q (w 0x22c42480091837 0x14f629e89869093 0x1c920f1c26f03c5 0x321609a81371446) (w 0x1e5c40681e110b1 0xc7400d83a70f5a 0x18c464289f90632 0xca421984310b92))) (q (q (w 0x5642fd840107fe 0x1f1c5ad86f8874f 0x1ed43cf84338e9e 0x18c62298451082e) (w 0xb8e599812705c5 0x27e63d1847f0d85 0x7844e78c610b05 0x32744b78859054e)) (q (w 0x494039808113f2 0x18c41eb81f105c6 0x284c4af849f0012 0xe9c05a844f0d2e) (w 0x20d462e845108a6 0x17744f486870d5e 0x215c31686410b12 0x1040098159082e)))) (q (q (q (w 0xc64073861085c7 0x1f445118c7d06aa 0x20340cc83d703e2 0xb8c39f87bf0f2e) (w 0x18b424f80410012 0x20d462e88570c82 0x27a422984510d5e 0x39e0098159082e)) (q (w 0x288c153843511d5 0xb8e227819912de 0x2bf2073c78f01cd 0xe9e53b86a904d6) (w 0x12042c08617054e 0x26d44c3878d093a 0x1e2c392879f019e 0x215c32b80130f12))) (q (q (w 0x1abc41a8c5d0d2e 0x27a42298451089e 0x10cc3da44358f1e 0x1bca219c45308a2) (w 0x1ebc3a187c116b6 0x33c4da81f105c6 0x114422984350866 0x284c4af869713d2)) (q (w 0x10ce3c7808b0026 0x1e3439e84891689 0x10d642b862d0f32 0x1cf43d189791971) (w 0x3304379878f0332 0x1ba439e86f28c63 0x23ac17186f291d7 0x7c418984350c62)))))) (q (q (q (q (q (w 0x2f2c4da840d075e 0x39c2088425019e 0x4c509895f1092 0xb8a21ac78f0116) (w 0x33c40989b503e2 0x27a42198797101a 0x212407384350d2e 0x22c0098a1312be)) (q (w 0x2b9c19485e481cf 0x19041dc8a730a1a 0xb8e35788e710ae 0x324219c999130d) (w 0x114c1718159086b 0x8f4248849508a2 0x1e4c3c785ab0ca2 0x1e6424d80930f16))) (q (q (w 0x33c49542e38f2e 0x1984171841109aa 0x126c39386af11ce 0xb8e3cd87970f32) (w 0x281c37d8b5b0db1 0x3140928085024e 0x114c22b84510406 0x5642d586510922)) (q (w 0xb8c42b86411872 0x80e3c7808b01ce 0xc8407483590879 0xca439a860f0b2e) (w 0x24c56e8a73003a 0x1874407882b101a 0x56461c82030e7e 0xb8c42b86490c82)))) (q (q (q (w 0x1a6462e849501ce 0x1944248845308a2 0x3a6045878f0b56 0x39c07484351749) (w 0x2e545e540e98f1e 0x105c0ac80cf081a 0x22c3c780e90822 0x84c4cc851a81d3)) (q (w 0x1cac0988b5a8407 0x2d406286dd0bf6 0x2e92171c8570c82 0x127c07382038406) (w 0xe9a073c78f01d2 0xf741538c7d0c2e 0x138433185830f96 0xdb40cc849b09b6))) (q (q (w 0x210c3f8895f089e 0x30243fb8a1313d2 0x1fb439b87eb0f76 0x105c3f987910fde) (w 0x1e3c3d381590026 0xc8604580e701d3 0x283c2c584211235 0x180c1578c091536)) (q (w 0x10d460d43a78b56 0x316a190c08b0642 0x77457e89cd0c2a 0x27a454d845b141e) (w 0x16ac30184171086 0x12d221ac8570c82 0x326c2a48b9705d2 0x16042c1851d09c2))))) (q (q (q (q (w 0x16ac34c8417054e 0x12d60cc8a1312be 0x9ac13781d90409 0x29dc354896f0526) (w 0x1fdc3f88199096a 0x27a42d4844f086a 0x1cdc3f587bb0b12 0x81620b85030f22)) (q (w 0x1d046418329097d 0x4a2f2c7370f76 0x1e9c11e8159040a 0x72c2f242058fde) (w 0xbb40ec81dd0442 0xabc54d8a0f08b6 0x19842d586030fd6 0xdb42c485a90d5e))) (q (q (w 0x2b222f2c9e91086 0x2f5c307c5ab0c06 0x27a422785e50fee 0x140c3c787a7047a) (w 0x2d242b845e58fde 0x283c1768afd0a8a 0x1a8c30182af1536 0x179230ac4210b56)) (q (w 0x17963c880131642 0x22e04580e70642 0x2e8402d800911bd 0x113c2e540e792ee) (w 0x28544f48ae70e0a 0x1ec43d687af0936 0x1ec428f808b0f1e 0x1e3c3da8a430f1e)))) (q (q (q (w 0x172e08d812e8643 0x1ccc3f28c090fd1 0x17ee1ff85fb0fc2 0x25f43e187471579) (w 0x1d1c4e646318a3e 0x152428583310f86 0x1abc47388430c62 0x7740ec869918ba)) (q (w 0x180c176826b0d52 0x2f541fe45498b56 0xa9c0f885490fd2 0x190402d82a1054a) (w 0x3024442463190ae 0x187409886010c42 0x31741d789b70c62 0x113c34c84490896))) (q (q (w 0x22c00989e90b56 0x302431046318642 0x186430e81310c02 0x20742ef88188263) (w 0xa9c0f885491026 0xebc02d82a1054a 0x113c47384490896 0x312c00989e90d5e)) (q (w 0x18c4190808b0f1e 0x15c448d86a88a93 0x1f745f38a0f054e 0x1c4407387330f72) (w 0x1a8c3018421082e 0x244465c45df8b56 0x112c1d7844f052a 0xa7c02d81f1089a)))))))) (q (q (q (q (q (q (q (w 0x152435788e70542 0x2af43ea46218116 0x7c428587c30e8e 0x112c1d7805b054a) (w 0x15bc22784a70892 0x1abc47386a30ae2 0x7742a28cb90b56 0xa9c35482ed03b2)) (q (w 0x180c2ef8c4b0c42 0x22c3c780130b56 0x1eba190c5490642 0x113c473895f19be) (w 0x1ec44f486af1426 0xffc37545498f5a 0x190402a8125016a 0x188609f864c8bbf))) (q (q (w 0x14822efc3af0bbd 0x143428581390602 0xf1c18883270dea 0x7c435481d90bbe) (w 0x16c15082a5054e 0x9ac13782710c42 0x183c62e83af136e 0x11242258a9d111e)) (q (w 0x113c1b6869911ce 0x210c2d588570d5e 0xc84009854913d2 0x1f8a137c78f0116) (w 0x289431983c10936 0x239c176854504d6 0x1aa42d586af0c06 0x1ccc3f287dd054e)))) (q (q (q (w 0x105c21780e70fc2 0x338428643c1883a 0x2b9a290c29f03e2 0xa9c176854519c2) (w 0x239c2d586030a42 0x113c14a45218d5e 0x177c290882e8bbf 0x1094226844b075e)) (q (w 0x11241d78b7a8a43 0x18c61cd85008bbf 0x10fc2bd8841176a 0x75c2a285df089e) (w 0xa9c0f886a905da 0x148402d82a1054a 0x16ac357860311ce 0x4c37283c11896))) (q (q (w 0x1e3c1378411084a 0x2b9a137c3210116 0x113c22483af134a 0x1ed4521851f13d2) (w 0x2d4a190c7ad0f62 0x215c32085fb016a 0x4c2d5869918ba 0x2402a885b075e)) (q (w 0x1e3c137808b0642 0x244409b8c088783 0x2d9c60e8818887f 0x283c48d443f887e) (w 0x1cfc3cb881314be 0x20743a384348a43 0xca4290843f0f36 0x27a40ac83fd05f6))))) (q (q (q (q (w 0x215c32086031086 0x1a6462e86af11ce 0x4c4442443f8b56 0xd3c1e0843f079e) (w 0x113c224844b075e 0xc84009842f13d2 0x4c6045878f04de 0x1e5c3cd8b5d0f31)) (q (w 0xf065068571055e 0x112c1d7844f0df2 0x16ac3518603089a 0x1e6221fc6af11ce) (w 0xc04251849b074e 0xe9e4888507026e 0x20043e187470c29 0x128c29045458f36))) (q (q (w 0x151428383a70602 0x180c2108a0d0782 0x1abc47385ab0d46 0x2d9c4b48818874f) (w 0x32c21e0c813103a 0x1124227858b055e 0xf042a283a7075e 0x284c4af843f069e)) (q (w 0xc840098131084a 0x4c63c7808b04de 0x1bc437a8cdf0de5 0xe9e1198b148643) (w 0x113c30782710641 0x239c045854913d2 0x4c4509895f0d5e 0x22d460d41318f1e)))) (q (q (q (w 0x4c420b81590822 0x4c6045826f0f1e 0x56418b852113a9 0x10d43c6426f85f6) (w 0xbec5ea87a30e5e 0x31741fe832904de 0x210c30186990c82 0x10bc2d5885713d2)) (q (w 0x9be0098159082e 0x9ba190c9d50f45 0x11241d783cd12ba 0x22c09885030f1e) (w 0xf06067840884df 0x104420b8159079a 0x4c44ae843f93d2 0x1e3c137844f0116))) (q (q (w 0x19346068a9484df 0x492290c2111382 0xffc05a844b00aa 0xf3442b864102b2) (w 0x11241d7878f0a42 0x4fc12a860e8a8b 0x2d42a2872b0276 0x215c20b864107fe)) (q (w 0xebc1e983cd02b2 0x4c413785210892 0x10fa12ac78f0116 0x9bc2908255089e) (w 0x22e3c7808b0262 0x3e45d2413181fa 0x4c6045878f0262 0x9563da84630e09)))))) (q (q (q (q (q (w 0x105c137c0ff1801 0x4c431e80e887a7 0x3a4067853c81d3 0x3bc5d240e993d2) (w 0x3a6045878f01d2 0x3a420b8c1b02b1 0x2ab2074c78f0262 0x10fe05080a710be)) (q (w 0x3a22a2cad90d95 0x93a074c08b087e 0xbb40f8825b175e 0xab430182e30bea) (w 0x27a42d5845d08c2 0x1c9c395861d0c6e 0x93e06f80ff01e6 0x18740cc84b51481))) (q (q (w 0xb8e32c87270e56 0x1e3c074824f0115 0x3a404580fb0262 0x9be1fc826e849f) (w 0x1eb43c489270f61 0x9bc045443f8f5e 0x22c1e980e9049e 0x3bc4ba40e981d2)) (q (w 0x245c38a424f910a 0xf4e0f880ef1666 0x127c12782e307ae 0x115c22780df0d2e) (w 0x105c009820513d2 0x213c64d420582b2 0x28405485170a3a 0x56424f8205014e)))) (q (q (q (w 0x4c4074808b0f1e 0x80c1e989b48143 0x127c06f878f019e 0x33c47484570026) (w 0x1794050808b01be 0x146a050c13101d2 0x10d2101c0a70152 0x1c9c39586190c02)) (q (w 0x37c07f8c85110a 0x2ad45f14205885e 0xffc05a89b5093a 0x16407a8445075e) (w 0x27a4448844f05c6 0x197c20b80df0d5e 0x22c28180a1040a 0x16624f80e90f1e))) (q (q (w 0x3d61d7844f0889 0x4c4009805902b1 0x284101826f0f1e 0x16604580e9093e) (w 0x1e8c045c49b17d1 0x1ec43d387af0143 0xe244c48bdc81d3 0x1dac32786b10c56)) (q (w 0x262464b413180b2 0x228c1d08950840b 0x81440b89250fae 0x1fd436a81e10262) (w 0x1643d9876b0c9e 0x115c58641318f1e 0x49c42d8719109a 0x1e3c3d981310102))))) (q (q (q (q (w 0x4c602c864f0fea 0xbb40ea825b0301 0x2e8415282a7031e 0x7420c0c009041e) (w 0x8163b581e1124a 0x115c0728ca118e1 0x81436a81270e32 0x180c2ee81810f3a)) (q (w 0x1cc3fa85ab0b12 0x1ecc09880c5024a 0x93e02c876b0f1e 0x93c109885f14cd) (w 0x216a098c131018a 0x93e073897700a6 0x2d43f383030801 0x204092885b109a))) (q (q (w 0x1aa432081e10daa 0x193c12782a710ae 0xb8e3b5878f0f66 0xc0e36a88a30409) (w 0xef42cb43d38ed6 0x10041ff8a25063a 0x2d43f38c8114ea 0x216c38c86f7109a)) (q (w 0xf4c0408127024a 0x162430186410bba 0xb8c3ce85ab10ae 0x20143e2874b1036) (w 0x1ecc32780410262 0x164408876b0f1e 0xc76290895c85c7 0x18b463783cd0711)))) (q (q (q (w 0x320442b881f0e32 0x1b540f081311536 0xe263c780590f66 0x1e721e9c0cf1309) (w 0x1f5a1c4c0590712 0x49442680b51422 0xf4c3f383890102 0x201c3b582e3063a)) (q (w 0x16432781311022 0x180c2ee818085c7 0x49403985ab0b12 0x1dac3c787b3018a) (w 0x31f462889e88303 0x20143e287e7109a 0xc741e785a4863b 0x29d40ec81dd0b42))) (q (q (w 0x1c6437b87d71902 0x177410286d5024e 0x1e742d585890c06 0x4c4402874b0302) (w 0xb8c062812500e6 0x1643b5878f0f66 0x5860fb81608263 0x2b5a0c0ca7f17c5)) (q (w 0x145984205800a 0x84c1e8851a85c7 0xc76107864c8427 0xe26004810511bd) (w 0x2aa21aec35d0889 0x22da1bdc30b06f6 0x49422583cf00aa 0xf4e067826f130e))))))) (q (q (q (q (q (q (w 0xd5a21ac3cf12a9 0x3f4457435d86ba 0xa0225acbb90422 0x15842ac8237030e) (w 0x14860af885c830f 0x1ba22a4c1f510b9 0x31c445458b8836 0x34e06981248bbf)) (q (w 0x144a2f2c18f12ed 0x17ee2ae89df135e 0x55c0a8828111b1 0x18560fa88fc8c03) (w 0x1dc230cc09f0165 0x12143fb4637923e 0x1fda31ec8190fb2 0x9c20645398a72))) (q (q (w 0xebc39e46638056 0x1b441d083e68dbb 0x198c19243e78f5e 0xc96067885b081a) (w 0x169a1f3c73d07cd 0xd5402f80e5056a 0x13240f081428e23 0x1f3409386e90d8e)) (q (w 0x50e02f82af0f6e 0x2126182830708e5 0x11dc281844f0285 0x1e8c02f80130f96) (w 0x78439e86d08287 0x66448743e787ce 0xebc1f387f10d96 0x11dc2278127145e)))) (q (q (q (w 0x4c0a189d71092 0x124a1f3c05f055e 0x17c1d0807b1686 0x213c09386c2909f) (w 0x4c4eb8477089e 0x17c3d387af06aa 0x11dc094814307ce 0x1f6436e8a2e8287)) (q (w 0x1fdc424844f1032 0x1b5a0a1c14313ae 0x17c3ec8bc70c46 0x11dc094814287cf) (w 0x17c0af85d88287 0xe7c11585248bb3 0x183445083e5073a 0x284c23e86971082))) (q (q (w 0x28ca1f2c05f0b12 0xf4410b4623899e 0x217e08c83248dbb 0x1444289827d0db9) (w 0x210236eca590aba 0x22be227888b80be 0x2c6a31cc6390e79 0x22de20888b580be)) (q (w 0x88246fc44f0286 0x1ec00748e984c2 0x113c58687b491d7 0x17c0a188df0822) (w 0x1c520a1c4770252 0x1d5602f873d0eaa 0x177c20480cf1669 0x284c323875491bf))))) (q (q (q (q (w 0x266c2bf475580be 0xebc46f48fd8a02 0x41c635840c921f 0x1bca083c325019e) (w 0x1cf432b88171416 0x2c32192c05f10ae 0x17c22787a3195e 0xc9622783249223)) (q (w 0x17c3d38b211619 0x2444462844f064a 0x127c46f8325875e 0x2fc438448df850e) (w 0x28c28d49118f96 0x20ca48bc409166a 0x3445664833860a 0x41c431851281a3))) (q (q (w 0x173429585df093e 0x50c46f82871066 0x144c1e886a09237 0x2aac5ba849f176a) (w 0x2cfc2e682871236 0x50c46f852b0ab2 0xb5408382168d43 0xf442898ab916aa)) (q (w 0x1a84143849f0a22 0x1a82083c8330286 0x41e08388df8252 0x1fd43bc89030dd9) (w 0x1a6432489110eaa 0x1d5602f85ab10ae 0x1402481c5910fad 0x2f92488c393149e)))) (q (q (q (w 0x7ac0f3891b8b22 0x113c19a87551222 0x127c48b83af1066 0x19742ba84b10a3a) (w 0x1a840a181070a66 0x33c5934755850e 0x12c4350875511ae 0x41e0a181070cba)) (q (w 0xa1c3aac5911249 0x24ae2c887f4924f 0x1402083c8df020d 0x127c36e48df83ce) (w 0xa1c35081070a56 0x20cc21641078286 0x2a8a350c10707e2 0x41c02f844f118a))) (q (q (w 0x254602f89e88dbb 0x1a8246fc4ed11bd 0x2392350c6dd0252 0x23f410b8557099e) (w 0x22f4288823107a2 0x14ac5aa8287093e 0x11d41c1837d0286 0x85e08386a107e2)) (q (w 0x85a36ec05f0921 0x85e3508143003e 0x10dc3d586550c95 0x96c1aa82a705b6) (w 0x23643ff88a5075e 0x2aac3f687cf11aa 0x10a40a1844f042e 0x41e02f81070d42)))))) (q (q (q (q (q (w 0x50e501821111a1 0x1e9a10bc5ff0fb1 0x31322ffc7f70b1e 0x1afa325cba3099e) (w 0x213a32ac6cf02be 0x1e8c3d786c306aa 0x27641928a488d43 0x10444874325893e)) (q (w 0x127c02f8b1b13de 0x113c3c6879906aa 0x273a468c1070f3e 0x1dd43748b9f024e) (w 0x139a46ac05f0f46 0x15b41f2841f036a 0xcbc40c87fd0de6 0x2104629873d1142))) (q (q (w 0x140c02f8a1313d2 0x28ba1f2c9d70a86 0xf94273c3af1546 0x1a821f2c05f13ae) (w 0x4c46a83e5024e 0xd944eb8849089e 0x11dc24f89d908e6 0x1aca1f2c05f064a)) (q (w 0xf9442f8211019e 0x127c19288d11092 0xe1c359432588ee 0x131c0da85e087cb) (w 0x152c50e8571040e 0x144c5de851d043e 0x217412381f1012a 0x57c45086990b46)))) (q (q (q (w 0x284c2d586af04c6 0x1fd43af81430ef2 0x1fac4ec8503089e 0x1e9c3c887f70e6e) (w 0x50e02f85ff0fde 0x108c20f822b189d 0x1eec3768b9f161a 0x17c3d387370fd6)) (q (w 0x284c2d588a10c06 0x6dc28041b580be 0xa341678553053a 0x280c1f28623195a) (w 0x6d43bc821113ca 0xd941be83830ebe 0x17fc0a18b1908e6 0x276419287f70f22))) (q (q (w 0x11dc083844f093e 0x1f620a1c4770252 0x3c43b041b58b1a 0x1cf45528398840f) (w 0x111a146c05f06aa 0x41c192c79d089e 0xfb41f88a2e87cb 0x11ce13189ba888f)) (q (w 0x14ac3cc849f0c71 0x50c2278881064a 0xc96083878d0f22 0xc941f2801f0285) (w 0x17c4f686ce88ef 0x178602f86ae898f 0x1cf432c865d1159 0x146c20683af0646))))) (q (q (q (q (w 0x91c0f880b50a26 0x57c2f085a310ba 0x177c24f844f098e 0x1ac4315828c898f) (w 0x131c3d786c300f6 0x2142146c05f089e 0x1b2c0af81e10c12 0xa343d38cc70fde)) (q (w 0x17c405a8a44851b 0xebc2c489910a36 0x131e02f844f0e7a 0x11ca2efc05f14b9) (w 0x297435781d705ae 0x1f5c3ba87d1182a 0x17fe02f88c50f46 0x139e02f84e70e79))) (q (q (w 0x1f404a841d0c21 0x91c262849100fe 0x11cc32b81d310ba 0x181c305883b0bce) (w 0x98c0af82f10c06 0x2a1432c449180be 0x298409080830102 0x1b440c5814d13c6)) (q (w 0x75c0f085010726 0xdf41b2844f0922 0x1ff43a180130706 0x20343d7881700be) (w 0x181e462844f09ce 0x20c0408a850c41 0x5344f1890114c2 0x14041c986cb0316)))) (q (q (q (w 0x1fbc24881d703c2 0x1fac39b87f50f4e 0x314c1b284770c0e 0xe0c41980130bfe) (w 0x127c55c847506fa 0x17c462844f0286 0x1de427387808317 0x231400985ff0316)) (q (w 0xe0c1be844f1066 0x50c24f8ab908ea 0x31b4176418b80be 0x7740ec86030be2) (w 0x305452e85ab0b12 0x1f3439787d718f2 0x138c367449180be 0x196c30685f110a2))) (q (q (w 0x49c0f88cb3051a 0xb4c22780f1053e 0x98c0098143118a 0xb4c4528aab00be) (w 0x3104280428d8286 0x144428d8bb50aea 0xebc1cd84110daa 0x1cf442089e9109e)) (q (w 0xa343fa881706aa 0x41c22780130922 0x229446281090aca 0x127c540818b05a6) (w 0x4e02f84770286 0x113c009889f13d1 0x131a009c05f118a 0x1eac24f87af123e))))))))) (q (q (q (q (q (q (q (q (w 0x1e9c46284710f46 0x50c0c580130ee2 0x62e61586508027 0x24440f581e71889) (w 0x2a0423a837d0706 0xb24452849f088e 0x11dc009828d8286 0x17c4f543839066)) (q (w 0x4c09483828923 0x51c041812e8027 0xb440928b110d76 0x2d5c2fd8b55070e) (w 0x111c45e8b190a22 0x1804419852b093e 0x28240a1801308ee 0x50c00984770a56))) (q (q (w 0x131e5f98cd28707 0x50c009801f0705 0x233424f85fa8707 0x11c429582d3114a) (w 0x6f408c871e89cf 0x18144ee84e704fa 0xb4c15d88a51556 0x14ac1c1847108de)) (q (w 0x4e0a184770026 0x17c1aa869f086d 0x68c4cf8ac6837b 0x2be442a8057174a) (w 0x127c1098a030cba 0x2be402b88548427 0x4c10983e480af 0xf94419828c8427)))) (q (q (q (w 0x84414f81190426 0x84c1f282c90026 0xe1c12941198286 0xa3624f89348427) (w 0x464146801f0649 0x1f5a009c1430026 0x17c34d411992fa 0xa3602f83fc8287)) (q (w 0x10ea15dc05f0929 0x17c21c432580be 0xe1e02f84368707 0x123a1f2c05f0925) (w 0x17c20043fd80be 0x100e02f84028803 0x10f21ffc05f07fd 0x17c1ca443780be))) (q (q (w 0xe5e02f8396872b 0x22c21ccc05f0731 0x17c4f3443980be 0x10f602f8a268877) (w 0x284a23bc05f107d 0x17c42b448f80be 0x125602f86b08927 0x288a273c05f1401)) (q (w 0x17c0b8458980be 0x1e602f807882e3 0x1322113c05f044d 0x17c42144c980be) (w 0x138e02f84e28b57 0x1cb22ffc05f12f1 0x17c423460180be 0x181e02f8ae68c0b))))) (q (q (q (q (w 0xe12304c05f173d 0x17c43c438580be 0x18e602f8a1c8c17 0x169a2fac05f0be9) (w 0x17c34345a780be 0x1a1e02f8c208cb7 0x1aa234dc05f12dd 0x17c61b469f80be)) (q (w 0x1aa602f8c1c8d43 0x224a357c05f11dd 0x17c5cc46b180be 0x8a602f82288d67) (w 0x32ca396c05f1481 0x17c640473780be 0x20ee02f8c328ec3 0x173a006c05f0019))) (q (q (w 0x17c4a045cf80be 0x210602f8962907f 0x212a1b1c05f06c5 0x17c50a484380be) (w 0x1e3e02f878e908f 0x27b202cc05f00b1 0x17c291484980be 0x194e02f86528a47)) (q (w 0x21f2307c05f0c1d 0x17c098484b80be 0x163400f881c80bf 0x21562678afe8263) (w 0x53c267827f0dfe 0x223c1dd427f803e 0x1bfe32084008777 0x145a42bc20b19a1)))) (q (q (q (w 0x21bc1dd42138426 0xad45af485f8a56 0x1ed43d787050f12 0x169e07285a690df) (w 0x21e61aa89310fc5 0x21f63f7893d0fb5 0x186a013c02705c5 0xa02171c41f0846)) (q (w 0x6643054893846e 0x21d415d460b86aa 0x9d45d9855c90eb 0x13341ad48ad8e8a) (w 0x21da1adc5610aba 0x114c1f248b1834e 0x3dc60148d1873a 0x10ce002843291ab))) (q (q (w 0x317a43ac87511c5 0x882472c60d0bba 0x6642c448ef83b2 0x24062c9860e91fb) (w 0xfc420882710c1d 0x1372307c6f50b2a 0x5c425f84310396 0x185c1948331051a)) (q (w 0x203c5128afd0c66 0x19041b682ed04d2 0x1a7c30188450ce6 0x125424985ab12a2) (w 0x23343f286f51856 0xa9c2ca860f1036 0x20542be858109c2 0x1d1c3e188011006)))))) (q (q (q (q (q (w 0xfcc1ee830b0822 0x4c440d443187e2 0x1ad44da41318b22 0x1ad65638b4a8c1f) (w 0x1ed2487c0590f65 0x225441e451f8a3e 0x1ad412b483d927a 0x124235ac0cd01f2)) (q (w 0xea438e48958772 0x1d4c53849118756 0x1b624d806c8ea7 0x1dc2498c5951365) (w 0x1eb43d787b1022a 0x25062ca87a90f42 0x55c0a881551261 0x15fc168893092ab))) (q (q (w 0x133c4aec9d70b5a 0x25a62ca87ac92c7 0x169e2ca85a70e09 0x29c24b7c5950f5d) (w 0x165421f4979943e 0x25f62ca8770887f 0x30d24c4c2d10541 0x16543d8499b899a)) (q (w 0x9ec13a8930934b 0x2d7c25949af9282 0xa465af82910fe2 0x19d4259c6490909) (w 0x1c143d180e901ca 0x233408384710b2a 0x220c4aa88c513ae 0x3a64b78199089e)))) (q (q (q (w 0x1ea2083c5950f45 0xef454149bb8b2a 0x1f400c813305fe 0x21640e7828d02e6) (w 0x19c42ee88910cc2 0x150c0cc843f0cee 0x126c14389bb118a 0x25a418b896f134a)) (q (w 0x14ac3534173820e 0x275c4418a8d134a 0x315c08388c50822 0xe2602d8388887f) (w 0x15d456246a78346 0x9ec43149cd8a56 0x144411780ab1262 0x218e46289d7117a))) (q (q (w 0x26ba4e7c27b1261 0x150c2ad825b10c6 0x220449f849f118a 0xe261c48868935f) (w 0xe2450f89cf14e1 0x27342768ac50af6 0x25f21c4c9d7118a 0xa3432185f109c6)) (q (w 0x144450181f1075e 0x26bc12d8389117a 0x275c27689cd0ab6 0xc5c24f88c50822) (w 0xe26083896918ae 0x60e462818312b9 0x138e0a686a712ed 0x138c49881b712ed))))) (q (q (q (q (w 0x60c2958ac50af2 0xe2446289d70b5a 0x16b60df89ae89c7 0x22040b9852b16fe) (w 0xe2428081d709c6 0xd1c2148c57087e 0x275c1828307064e 0x25a424f88c50822)) (q (w 0x26ba0b9c93f12de 0x22642be8a7f09e6 0x2b42193c95513ae 0xc9c21f88cd01d2) (w 0x127c4aa88c513ae 0x220449f896f12d2 0x7c43a4897c81d3 0x13ac08880af0a02))) (q (q (w 0x15442aa8311134a 0x3a428e85350a56 0x255446289d71102 0x5cc49f896f12d2) (w 0x1fc18a8610815f 0x73c0e984c10336 0x19c41da85dd0cc2 0xd5426c896d0cee)) (q (w 0x40447c40e98936 0x3a43d38899140a 0x26ec08389550f42 0xd9449f896f12d2) (w 0x7fc2ca81d713ae 0x24fc4b4815f026e 0x13041c884d881d3 0x1774422867303a6)))) (q (q (q (w 0x3a4284868f0d16 0x41c3a4897d02be 0x25bc4b4849b127e 0x24dc2c140e983ae) (w 0xd3c1aa88831132 0x1424345867309b2 0x126c28080e903e2 0x155418889a509d6)) (q (w 0x147429a852b0aa2 0x41c4aa88c513ae 0x2bc0b9896f12d2 0x13ec27b818281d3) (w 0x23144b185008307 0x10fc1f88afa862b 0xc5427588cd0622 0x5cc05780e90306))) (q (q (w 0x127c4aa88c513ae 0x169a057c96f12d2 0x2204441819906aa 0xa9c227847108d2) (w 0x15fc2be83150622 0x23142808551068e 0x24fc4b7810712aa 0x275c05784e11392)) (q (w 0x60c2d6857e81d3 0x76a0b9c4fb13ae 0x25f20c1c15f03fa 0x22040cc818316a2) (w 0x269424d81d7127e 0x165462441db92d2 0x1a3c2ee81d1062b 0x25540f88c410a12))))))) (q (q (q (q (q (q (w 0x10a44a6432783ae 0xd3c44183af18ae 0x137c5f4850712e6 0x175c4af89050cc2) (w 0x25f40af81cf0baa 0x41c4aa83270e92 0x14dc28e81d7127e 0x14ac4d2849b0aaa)) (q (w 0x2bc27080e902e6 0x25bc4b488c513ae 0x23343598c56864f 0x23fc1b2836f00fe) (w 0xbfc04e81f5148e 0x25542b285070a12 0x126c0eb89bb020e 0x64c09a8969134a))) (q (q (w 0x24c40b6897d127e 0x76c193818f1496 0x25bc28e852b0aaa 0x138407481730a6e) (w 0x2764eb88c5015e 0x1a3c2ee831503a5 0x57c49881ed013a 0x24fc4b4897d1496)) (q (w 0x14ac2aa81db03ae 0x14744eb88c50a6e 0x3a405784e102e6 0x276193818f12de) (w 0xc5c12b80cf18ad 0xc540e9839902b6 0x1a3c34585dd0c56 0x1d240f88c410a12)))) (q (q (q (w 0x126c19384d7013a 0x14dc2958555134a 0x3a40eb81730a3a 0x25bc49f80af09c2) (w 0x255446289d712d2 0x20f4441409d820e 0x272c4888969134a 0x41c4aa88c513ae)) (q (w 0x109c62b84f50736 0x255441488c514f6 0x2202057c09d0822 0x1a3c2d48a8f11ba) (w 0xa9c28e849b0a0e 0x15f44b783af01be 0x25542228af7066a 0x26941d6837f1656))) (q (q (w 0x23144eb80350776 0xa4c0cc896e81d3 0x137a0b9c881054e 0xd540cc8395160a) (w 0x41c440896f0936 0x76c169812e83b7 0x25a407488830b06 0xeb41dd837f134a)) (q (w 0x23144eb80af006a 0xd0c4aa88290736 0x13d404e4035813a 0x255404e8a7b1392) (w 0x24fc01a831513ae 0x1b9405e8770806b 0x1bdc05e8784813b 0x76e1b88636815f))))) (q (q (q (q (w 0xee434e849b14d9 0x130412d89aa862b 0x28bc0af849b1776 0xc4c49f87af0f5a) (w 0xd420480b5080e 0x33c3b888c5064f 0xd42ca87a50812 0x15621a3c3b9075e)) (q (w 0x16541934371976a 0xd420480cf12fa 0x269429582bc864f 0xd1c46282bd93ae) (w 0x255c0b94347875e 0x66442f8583134a 0x25bc4b4830b09d6 0x11141a7803506ae))) (q (q (w 0x22044eb844901be 0x2cda1bfc92f127e 0x16c02881c903d2 0xeac09741c986c2) (w 0x8140188023069a 0x3ec07f81490196 0x188c49881c9089a 0x14dc2bc825b1282)) (q (w 0x150c2ac8561127e 0x1334461846d08d2 0xd44aa837f1132 0x158a011c88113ae) (w 0xd44eb8b010ae6 0x231401188828393 0x1aaa102c3af068e 0x1134168897700b6)))) (q (q (q (w 0x16c5be434d8202 0x188c35583898012 0x404226834d1262 0x133446181c9040a) (w 0x220c4aa837f1132 0xebc1a388c5006a 0x22642668c3513ae 0x23144aa888306fe)) (q (w 0xd44eb83af068e 0x231401a899a840b 0xdfc44c802313ae 0x4044eb88c512aa) (w 0x188c4984347889a 0x1334461834d0712 0x275c01a89551132 0x8c462837f0886))) (q (q (w 0x255444c84cd0392 0x23141bf846906c2 0x133461a834713ae 0xd44eb837f1132) (w 0x25b2011c955118a 0x15644b4851d0936 0x230c4d2896f09c2 0x275c1a788c5006a)) (q (w 0x231401a8558868f 0x25f4088893e869b 0x2a3c311888112d2 0x147429b85751262) (w 0x230c4d28347069a 0x13b427088c5006a 0x81427989d712de 0x26402581608223)))))) (q (q (q (q (q (w 0x5cc14784bd09be 0x1a2c2d488450ce6 0x141c0cc82fb0d1e 0x69c440893f1212) (w 0x24c415382d10936 0x160c4d2851d12de 0x12344b48ad112b2 0x1334267871d1132)) (q (w 0x26ec4aa88c50986 0x3a449f416193ae 0x160c0df89690a02 0x275c182846909de) (w 0x1034583856081d3 0x6fc280833b158a 0x72401a88c30b06 0x3a438e8307029a))) (q (q (w 0x5ce4aa88c513ae 0x183a19dc5790ab1 0x26641ec885b019e 0x158449f825b1282) (w 0x231401a88c30a86 0x15fc5d6834793ae 0xc1c0b989970676 0x230c4aa80e90e3a)) (q (w 0x22044eb88c5006a 0x119c4cb834681d3 0x24c431182191102 0x72401a88c301d2) (w 0xd1a19dc8c513ae 0x160c29a82e101e6 0x188c10c833b0afa 0x72444080e91262)))) (q (q (q (w 0x8c08881611186 0x275c4628035040a 0x26dc59188f881d3 0x2a3c49886230712) (w 0xd4461857d02e6 0x81401181610392 0x40446289d70222 0x34409f417381d2)) (q (w 0x2de414f8623152e 0x15844db8abf0af2 0x226423388c30ab2 0x584074810102e6) (w 0xd44eb80230222 0x8e4aa88c5040a 0x2ac1a388f91101 0xfb44cb83db0012))) (q (q (w 0x275c46280351186 0x26dc1a3888081d3 0x14d41ed80ab0152 0x231401a88c30afa) (w 0x3a601180e913ae 0x14d4088cb9107a9 0x275c4e5857d02c3 0x3a42668023006a)) (q (w 0x127c61f4173918a 0x5cc1f681110026 0xd44eb80e9099a 0x1732074c023118a) (w 0x231401a89d710c6 0x10dc18d8c888223 0x1a4c25d8827104a 0x19d429486610c92))))) (q (q (q (q (w 0x126c26c896d0ce2 0x2b944408111134a 0xf7429a83ed043e 0xc444988969093e) (w 0x159426184cd099e 0x23142a1895513ae 0x25b2088c96f06aa 0x26941aa849b135a)) (q (w 0x275c46280351186 0x25bc088896902e7 0x3a427084ed09d6 0x8c441820513ae) (w 0x6fc16b890881d3 0x315c28e8931062e 0xc9c2c1857d12b2 0x25bc24d820513ae))) (q (q (w 0x231407482bd12d2 0x315c28e83148223 0xe6c0e4c3270afa 0x25a444189d70222) (w 0x231407482bd12de 0x7244eb41118046 0xaf44b789691106 0x72601188c501d2)) (q (w 0x7241cd8af30a01 0x231401a8111099e 0x14744c0806c8223 0x113c19384e718ae) (w 0x25bc1aa849b0222 0x25a44418205006a 0x8c46280e9057a 0xc5c1b88c5680db)))) (q (q (q (w 0x147433886610976 0x5cc4b684d90986 0x13844b783550936 0x3a415e896900da) (w 0xd446280231106 0x30d42804023840a 0x1b635381a0806b 0x158a074c4ed15e1)) (q (w 0x8c083411189fe 0x41e6158a928047 0xe0a0b9c0fd152d 0xee420141a18772) (w 0x140658ad68393 0x127c4ec8c3e840b 0x13b44e589f70026 0x230c47884cd1826))) (q (q (w 0x1e3210cc6230f9e 0xb7c1688709191e 0xf043e442bd854e 0x304a16bc3af0772) (w 0x15742bf8275057a 0x16a416b86070a3a 0x133444c42bd9852 0x31fa16bc5590afa)) (q (w 0x96c2a985011092 0x142460981f1146e 0x1f2c16b851d0a6e 0x126c2f088e7057a) (w 0x1f443e787d30eb6 0x86610c87d50c46 0xcac15ec2a7185d 0x32d4609855d04b6)))))))) (q (q (q (q (q (q (w 0x57435742d78c46 0x137c1b58a4703ba 0x123c4af8199172e 0x14240fb815d8eb6) (w 0x178447387d30936 0xc560d3872f0aca 0xd40f88553146d 0x239c0f48a7b0a12)) (q (w 0x126c42485e10d8e 0x13b42c187cf0fa6 0xc543c682d10eb6 0x147429a852b0faa) (w 0x32d460987d105ae 0xcd410c43158c46 0x188c65a8c1309da 0x96c2b084cd0f9e))) (q (q (w 0x86601187a3062a 0x864168815d0f19 0xc5413487d30936 0x69c3e8872f0aca) (w 0x1e8c16b852b0faa 0x188c65a8c130046 0x142447385e082bb 0x5760ae86e88433)) (q (w 0x2d41fd840b0f91 0x96c25d843d0626 0x19842ac855d0986 0x143428e83af0bc2) (w 0x239c3e881fd0a12 0x8c0ae87750bc2 0x13842bb875285af 0xddc4e2869e862b)))) (q (q (q (w 0x304c2228357099e 0xc542c182a705a2 0xb5c3c6848f12be 0x147430383af0a6e) (w 0x1f543d1815d0046 0xc4c60a8604862b 0x1f543e88ab30eb6 0xc543e583b90f92)) (q (w 0x8c28e86070a6a 0x252a18ac15d0faa 0x73c302801b008e 0x63c60a85d909be) (w 0xc542bc8a710eb6 0x14dc28481ff03ea 0x1cbc3db87cd0a3a 0x257c2f088e70fa2))) (q (q (w 0x8c24a8889091e 0x1e340ae87a30eea 0x1d6a16bc7d505ae 0x156426184bd182a) (w 0x178433087d105ae 0x17ea16bc02302ba 0xb5a0aec15d0a56 0x127c0ae87d50936)) (q (w 0xe520aec7d30fa2 0x187c24742d790f2 0xc9e4d88494862b 0x1b7219dc2c70541) (w 0xd5441f434788aa 0xdde1678c76869b 0x322a1bfc90d05e1 0xb142f1438984fa))))) (q (q (q (q (w 0x224c2b043bb8586 0x9f417c43c18ab2 0xf76339849487ab 0x30921f6c90d020d) (w 0x211c38543fb8a56 0xfb43bb4403909a 0x101e422849487db 0x17c4614440b897a)) (q (w 0x1e941308848887f 0x90a221c6eb0d92 0x119e0f8843f887e 0x166a238c0950b35) (w 0x115c192448d8446 0xb344fd857e864b 0x138e0bb8a8a89af 0x11da273c23f0b65))) (q (q (w 0xdfc3bb44f384ce 0x13fe52d8b6c86ff 0x117c375826105c6 0x1ddc3dc87330fba) (w 0x160456581108a0f 0x141c3f4884d0a6a 0x1f7c53d875d03ba 0x180c1f68411089e)) (q (w 0xe6c2d5888b1856 0xfb600f884c8223 0x1fa4231812d0e15 0x16ac08887a507da) (w 0x1f82088c39b1116 0x7bc364807b0d62 0x4b63ae877703ae 0x1f943f184071925)))) (q (q (q (w 0x23cc278837a87db 0x54c0e38a7086f7 0x63c1aa87db06f6 0x30c27084db09b2) (w 0x1f843f1849b0f92 0xdee24a86730fca 0x75c096837f0f49 0x130c3e4837b0a02)) (q (w 0x1ddc3ae87e107da 0x1412096cc2b0c06 0x1ec0c786c909ae 0x75c27b86b1039e) (w 0xdee3f0815f0f92 0xe2c3ed88af151d 0x138426c834f06aa 0x30c096837b0a02))) (q (q (w 0x1f8c302849b0f92 0xfb426187e502be 0x17743bb875d0fc2 0x4b624a86731852) (w 0xcec38f830708f5 0x2a3c080837d15ee 0xd3c1aa87a50fb6 0x74c1ca818f03c2)) (q (w 0x444364807b0bb2 0x1774316812d0736 0x1f240af8c290926 0x1ddc06187e10fc6) (w 0x1f9a088c75d0fbe 0x16343f4801f0b22 0x11da088c1110046 0x21342c8895112a6)))))) (q (q (q (w 0x178c0f582f904b6 0x7c3f380c30592 0xcee4708c62825b 0x2bb45c3437b803e) (w 0x14cc605897f0a2a 0xb241bd812d041a 0xc9a096c0c30222 0x225c617432786aa)) (q (w 0x225c26788c086ff 0xe2e096811104b6 0x30c3bb84670695 0x178c1c582bd0046) (w 0x127c3f08a8102be 0x30c08887770eba 0xaf609687a50046 0xa7c28d8203180d))) (q (q (w 0xfb653d85008717 0x152c0eb86c90986 0x180c34c82f111c6 0xe2c0f882430bce) (w 0x225c24f87e102be 0x1474298875d0fce 0x13b41958b7f0b06 0x1f7c3bb82bd05a2)) (w 0x1e9401180c30222 0x12d825a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,106115154051119),(7,657604719695413264),(9,133605495619799),(10,3033037474736217297269997036726999103628779534),(15,16980582593),(17,1572993),(19,1089990971020664967),(22,68915671629080378624761991),(25,5050852365374812762992500056113287),(26,76473745614130626738913456),(28,1117010919316668566),(30,15637487750),(31,75264598406562216347639958),(34,3367548648892260790728930442054176270729756678),(38,584376614251204040031361687691),(43,1094478076094898315),(44,1116993321895460985),(47,1116993323237687424),(48,16616688715103144019930474951534026758),(49,13651113095330943262770),(53,76472122120488911333630093),(54,1089991520709607595),(55,4787153802824199158615353953747082),(60,12322888955985366491143),(67,73148092724462484783751307),(69,109412029908202684592807978),(70,1139531114798727325),(78,864791189852258327),(80,896326621125189899971633610794),(86,977397680795213975),(87,1116992771199787031),(97,117660227911766),(104,972895730502393991),(105,963870386151342219),(115,599229175598801197092744413318),(116,139102986281117),(122,120410079993939),(131,70373106712624),(136,133055269748822),(138,19940752678828459972228400124432670767),(139,1099011914909573335),(140,1135043461780512846),(150,139102583701590),(152,133053860028530),(157,91819019944070),(158,94018043199622),(159,98416089710726),(160,124804368777350),(161,4722911482202406191160),(162,14905419600110310195234),(163,92918531571846),(164,95117554827398),(165,99515601338502),(172,117660630597718),(174,1139547609419481166),(176,626472924550668016853850939592),(177,1630361895557636173),(179,12416630951),(180,11275657350),(181,12215181446),(184,846853145309220565352855535686),(185,9335079424828693086347),(191,13423141001),(192,76473561092630749182853276),(193,2353044271366085089298874074783786),(195,9187523502581048852617),(197,2891904),(206,13355924648406880313355),(208,12765664863547799822362),(209,11544125578),(210,837769589873303595),(213,1139516821147680944),(214,1121502422638190765),(216,25942769225122153660684405521167855167062856146970),(218,16912490574),(222,32342160285473544417697806),(225,11879669898),(228,12618090910408099020822),(237,136352328237113),(241,11806492734451232350225),(242,1139544311153205436),(249,950361788171845811),(257,133605830647955),(258,1089973376687325319),(259,968376734759108743),(265,604188189753717388217981264050),(267,1134992873239355453),(268,576524531696156722),(269,1089971177462849682),(270,111829881547431942942285874),(272,52174511276858908223245567086349860904),(275,1504253408134668358),(276,562998336295469085),(277,14020966716625669070901),(284,1094498966950027442),(288,13318999609771288756258),(290,11437499272096421175318),(295,599229174639565999459250823302),(298,1135012669683376192),(311,986406528176316550),(319,136905439584425),(325,103916131229862),(326,1540279456911474758),(328,94908720322759058757402671),(330,133049028067420),(344,11585118260682304167978),(349,193522637144144),(352,2515266397298923014271456770277404),(363,12323388861591386185742),(366,109411771653779054783848495),(369,15052993573043099418649),(385,91283049803713766209626159),(394,576524531696025650),(396,103375480398456633684475911),(398,9334894775043001311370),(399,247614002861602096447494873094),(400,117660629655616),(402,1558295503815548954),(403,4722852930459380867114),(410,9335115476167445512380),(412,15906463915),(413,1139547058120081581),(415,1094502817254269129),(418,136903225057464),(419,1585337445967945816),(421,103366643826860),(422,12322906976431189925902),(424,2028466290842674116885172300431366),(427,120960977617100),(429,9187505488183814619320),(430,120960977617035),(433,12987642871351694459008),(440,1121530462131118290),(443,7896057746692873887830),(444,1094502817254269082),(445,139101174415533),(447,614082944101267448821977718844),(448,1139516821147631786),(449,1558296054712647706),(450,576496490391142429),(451,1558296054712647754),(452,1121529913448865973),(453,601707171555927807610074914994),(454,626472924550667999259517182118),(457,9150648024434629542056),(458,1504246261309063182),(459,1504246261309030414),(460,1504245711217672206),(467,139102986346675),(472,136904835391622),(477,7896075762192170156118),(480,9187523502581048852648),(481,282280555275775397087943393298),(482,122407428963142850071593026),(484,1094493471136981192),(489,990912328974655622),(490,1121502422705283248),(491,8966135553199758000274),(494,2973824),(497,921139219441970303187357696050),(498,193522637176912),(499,12323560027517237149743),(502,8707908163263012405393),(507,74054823978158554413744268),(509,9335174031209743958200),(510,193520221225040),(511,1540279456911474710),(512,1540279456911376406),(513,9150548916650692812886),(517,576517933821083686),(536,76473487292155195501846575),(537,118209782136979),(538,990912328974688403),(539,1558295504352788506),(540,414379548592275504),(541,563016481593032760),(542,576491542320398358),(543,576491542320398374),(545,64684615547695686171942959),(547,121510465020104),(562,2515266406971510306941989988876316),(568,2312442300355490579888528234397719),(569,8539496120686536751460355525763110),(571,576527280542253112),(572,1094495120471548054),(574,68727262109756),(575,12322888959833657434129),(576,193522167308361),(577,284758551601751309691830812694),(578,12765628834750780792858),(579,316947410622438421332469669935),(582,2312442301262406305528384630046738),(583,3408000),(584,576511335945879578),(585,3506304),(586,3473536),(587,11806479192865622056977),(590,136355885244595),(591,227),(601,15827788350986566361114),(602,8966085996559346000006),(611,76473745663674068514472104),(612,544986136809275417),(613,1621361843598065704),(616,76473745663672971284644009),(617,136355079848104),(618,1117010367815032890),(619,1139540460647653546),(625,259998239548003133278443110434),(627,7302553858654304744000000899833896),(628,1639378441399271468),(631,127557107556497),(632,138554371711148),(633,4722911482202137485337),(639,1012731670813146649329471389730),(642,963869288183242838),(655,9298023770806375309376),(656,93696215596106098189680687),(657,8929088893177320439846),(658,297140974714950986839901093940),(659,13724936101522781667380),(662,1121529913046376658),(668,9298140883638609731611),(669,1139547061408465069),(670,8929206034601757261958),(671,9298262511619103187123),(672,1135043461982617780),(674,119856431841361),(676,93696215650149293718151206),(679,59485386955573298366970991795922845730),(687,8043483057952845250653),(694,4237315833064303522959802078134545244209348674),(697,139104060121269),(706,76473708738656327737770163),(707,1139547611231699154),(708,576493191252230170),(709,66526426882126),(715,14351864145614343323654),(716,8929061901821495361679),(718,14942159955973048975366),(719,14315123789751604543522),(720,15089887040847405711394),(721,3449143),(722,118211594076303),(724,3547451),(725,8590655568),(728,3514641),(729,108816532174561988472799270),(730,2892057),(731,3514649),(732,3186971),(733,3318043),(734,3416349),(735,3514653),(736,9335174025709970989229),(737,14499591230488700059682),(738,963870381587308601),(739,14794739135668052885538),(740,14499591248083033849922),(741,121508921319568),(742,1139547611231617208),(743,103371200875429273300230166),(744,38689869442725882091987023),(745,38688024574640084908064806),(748,4722830383870988599310),(750,3547439),(751,66524816007216),(752,3440768),(753,963869287847886934),(754,120409141239851),(755,3383607),(757,16624574910307145563291670),(760,3547447),(761,1135026965750415424),(762,576493741612089370),(766,14020088512500852293692),(767,562985691509047338),(768,4722780864068108902429),(770,4722884455657577693222),(771,576524531696156754),(772,35737819283481),(773,264946674421302480245042307086),(774,3547457),(776,2028448957264014187361744988487686),(777,14647165200672710262850),(778,156546505472354227302322950545310788698118),(779,14942313105852063088706),(780,116562393989269),(781,15052993570294320398402),(782,80273610948710),(784,9334894759099545763974),(785,136903694672041),(786,3383631),(788,2744631),(789,3481935),(790,3514703),(792,129757942775889),(793,3187027),(794,981870487519322139),(796,576529479565672540),(797,3383639),(798,12766281925968196763674),(800,3514711),(802,3383643),(803,3416411),(804,3514715),(805,1121515067424596151),(806,1139513522008572042),(807,1116972981198831736),(809,4722929496600848564284),(810,819734300173066256),(811,3514721),(812,80273610948714),(813,8120893520),(814,136355885326525),(815,1139544311555612853),(816,3449191),(817,118761685377159),(820,139104597016669),(822,117657475661852),(823,2973999),(825,3481963),(832,11806479192865622130736),(833,32340979549720044529565710),(834,139102919409821),(835,63145347830456800377835441619514777626),(836,1089950282311655439),(838,98967590600806),(843,8389353560),(845,4722848401019082522671),(847,70373106745392),(848,70374851739677),(850,1540278906819895321),(852,4722884455657577725994),(853,120410617364618),(854,1121529361075724457),(855,576487143736950822),(856,4722830383871055749134),(857,255041945181199821217651351566),(858,7932942225992777425031),(861,1026919683100868776),(862,9664340014),(866,842273747645841542),(878,193522637176920),(879,9298280542513306992820),(894,11806492703664504242205),(895,1932092624492609558),(904,309517351981630540618521722909),(910,76473745632148873740386504),(911,1139516821147566234),(913,819735405792378934),(915,837749804301860922),(917,864771402066083904),(918,576493741612023834),(920,80273610948686),(922,14315123807345938333762),(923,1585403417940983900),(924,981864992377716826),(926,4722848418613416312911),(928,2454431560583041301546289728946210),(930,8929061902373466046630),(932,101167352135857),(934,106115422937269),(936,1135006073687965820),(938,136351925149739),(939,972895730300936330),(944,35738087718941),(967,12953510016),(1029,1135043461781430389),(1040,1094495120471548102),(1041,1504246261309063238),(1045,1089990963436904531),(1046,2941231),(1047,16643833945),(1048,837755299443515453),(1049,121510666248348),(1050,3449209),(1051,4464634531777360658488),(1052,136354006204625),(1053,4722884429816101527578),(1055,1504245711217238030),(1056,1585337445967921181),(1057,576527279736946744),(1058,3481959),(1059,70377133506589),(1060,576496490189807633),(1061,4722780864069048614986),(1062,16644751449),(1063,4722780857471039037457),(1064,11806461178466844139537),(1065,11142297321521979711530),(1066,136903694753961),(1067,73449032767664997121982584),(1068,11142315338119512449038),(1069,118209782169742),(1070,11437526296992653131814),(1072,9298276039463032791218),(1074,118211527385238),(1075,134704738697353),(1077,38688024574646132289126426),(1078,851266649557827642),(1079,777502514082242013876017578031),(1080,1139513522008596634),(1081,963850593868234838),(1082,38688873214948814547705873),(1083,1089970077414260850),(1085,3121473),(1086,100953349682057477102362638),(1087,3416379),(1090,1134987379708313724),(1091,1094495670428688586),(1092,3481903),(1093,8590688336),(1094,100615448510550),(1095,16980418780),(1096,3449175),(1098,4722884447410435317786),(1099,9150548936445525671993),(1100,1139536064883155144),(1101,1117010367546597430),(1102,4722762847470978908182),(1103,136351656386614),(1104,3416445),(1105,1116971880478531599),(1106,16980418748),(1107,869297544769192109),(1108,133606032556210),(1109,16309330098),(1110,75264561468022127991382182),(1112,1089970077145382957),(1113,120409073827982),(1114,8389361752),(1115,14563647580),(1116,102814740168794),(1117,2580791),(1118,1139547611231699122),(1119,134706416558269),(1123,136351656714294),(1124,1134992872366907451),(1125,8929061886975671803965),(1126,1121521666105204940),(1127,1134992875118403645),(1128,1585337443686146125),(1129,16644055142),(1130,68916852234211894783967389),(1131,106115490046121),(1132,16711983288),(1133,986391685037965469),(1135,1139538263033782445),(1137,11806492703664302841873),(1138,1072111387911986405949902807054),(1139,3449203),(1140,427413596380040555867525794764878065762329),(1141,44131105699797614385815567),(1142,4612208486566060294173),(1143,3501372181545292233666771310758920959759302696),(1144,1121529912375042229),(1145,138554371571884),(1146,102816753819802),(1147,16926990841658739207225358),(1148,102816283836554),(1149,2028404386284037923462673126735878),(1150,4722848400468722704410),(1151,2170465435547780508135207559380998),(1152,9335043359741414219832),(1153,16644055118),(1154,3416435),(1155,11142315338119445266446),(1157,1116998267818156087),(1158,963817603619823671),(1159,9150449852302700314688),(1161,101167352037514),(1162,1089992620221554834),(1163,73450582442805770187129014),(1164,66497856833793073716871316),(1165,1116991675178483841),(1166,9298145413631751454874),(1167,136352327213111),(1168,1134992877668769873),(1169,9298028310144627318940),(1170,136351925076011),(1171,136348099371051),(1172,1117012562409136157),(1173,136354072633434),(1174,981847947598389338),(1175,120960977617083),(1177,11437445227251558113302),(1178,9335174031210079281335),(1180,10335928343),(1181,13208332681418425950255),(1182,12322888959833724805134),(1183,46),(1185,13023977843318680387640),(1186,76169411027718040785748122),(1187,136352394838044),(1188,136901546647641),(1191,1117027414004408500),(1192,8590688344),(1193,139100838338653),(1197,11585073225236054728730),(1199,3416427),(1200,1116992771199459367),(1202,1103514963975757970),(1203,133050571571281),(1205,11806492703664235683857),(1208,120409074057386),(1209,108202661326189092844003375),(1210,138553096110173),(1211,120409141239978),(1212,8929070911222122463402),(1213,1089975025887764626),(1215,1139544860908855483),(1217,981863889644429391),(1218,8966144560948835467414),(1219,118211594076294),(1220,1139513521673158810),(1221,1094495120404332698),(1222,7084252354570109820987),(1223,118211594215559),(1224,8412710711340798935190),(1225,968376736503980166),(1226,120410617782426),(1228,14161469587),(1230,9335169527061367193780),(1231,136352328261805),(1232,7084387452663326171179),(1233,1121529913046393045),(1235,105560834596928),(1236,2744635),(1241,864790096045736000),(1242,100617260548230),(1243,14161502355),(1244,9298280542513307254996),(1246,1094477526070509718),(1247,136905573728361),(1248,1094477526070542490),(1249,869297544030929050),(1251,139104059367485),(1253,1139547611231781084),(1256,9039899997201130422428),(1257,864793943195304000),(1258,963875878675734592),(1260,133605831188693),(1261,1094498968963555482),(1262,1121530462063894697),(1263,136905573990569),(1264,118211594494102),(1266,1094498968359362743),(1271,68725584314442),(1272,1441220604597829661),(1273,1558314196654440474),(1274,120409141239986),(1278,4722762843622621134918),(1279,9335151504965135564988),(1281,1099011914909311159),(1287,1441220608355999797),(1291,1062977069368320145),(1292,133605831123122),(1293,8929066404872709161106),(1296,574464631308591724591334948998),(1298,117269494144196338226946082),(1300,118761685926023),(1301,297137347420983308888509530152),(1302,1639378441399312428),(1303,118761685926088),(1304,109413756493959),(1305,1121523865061089449),(1306,16644776141),(1307,101167352135848),(1308,1139544311555596466),(1309,824256049930616982),(1310,869295345343209638),(1311,1121529913046130869),(1313,105561237168192),(1315,37480722140563735033741346),(1316,9298276039463033012434),(1317,76473487157030168680571050),(1318,76473745663674071132086487),(1320,103366643826845),(1321,693636815651946630),(1322,1139541012618371282),(1323,118761685844051),(1325,123617277192009961460531234),(1327,1441220604597854256),(1328,11544125583),(1329,1094495120404390089),(1330,981886983818403975),(1332,100615380738099),(1333,1139540462862344379),(1335,12322888959833657188366),(1336,8929070911221921120426),(1338,11806492703664504217625),(1340,995415378779332754),(1341,125358554357905),(1342,851282596369686674),(1343,139104597278893),(1345,13318846477486608433158),(1347,9335147000265996673211),(1348,11437247068317056942099),(1351,120960977551547),(1352,120960977428555),(1355,76472970648196653763477643),(1356,940909693458729988909940834361),(1358,1139547061408727245),(1359,103366642786331),(1360,118211594018951),(1363,79171682967631),(1364,8929215044004330766538),(1365,1139536064882999453),(1367,9298262516566905512115),(1368,1089990971155439762),(1371,74960116241692341310070841),(1372,1139544311555875029),(1373,84672462856331),(1376,1139544312226742453),(1377,8929210537651897254026),(1378,8929215044004330766540),(1383,1121502422705299632),(1384,139104597278925),(1385,1139544860909068498),(1386,136905572950073),(1387,8929061901822569136274),(1388,119852807888913),(1389,1135044011537137865),(1390,12618090910408166268950),(1391,11806492736650255753272),(1392,29922832695026112912244742),(1393,1139547610493149365),(1394,1139547609687875765),(1396,842273746773524627),(1397,1612416766616059942),(1399,136349911556124),(1402,1139547609419415733),(1404,1094478076094898330),(1406,122105197422654854925770786),(1409,76473745668182069678473425),(1412,102816485294234),(1413,1103488024195801264),(1415,9298276039463033053394),(1417,981904030141407378),(1419,1094478076094881962),(1420,1121529913046163637),(1422,777502516148421481818412220463),(1423,9335079442422691332250),(1424,136354072313945),(1425,1103514961828012178),(1426,11142099159290017587238),(1428,1950085030084952078),(1429,114912589840528),(1430,9298023808193931870364),(1431,6899906535768877908119),(1433,981886983817895994),(1434,8966135548799832473746),(1436,114852675792886373519163437),(1437,1094498968963571890),(1438,1094498968963571893),(1439,16711983320),(1440,73450582456316567458594962),(1443,981902926401323098),(1444,14942425704639981224002),(1446,73147133372170714242826386),(1447,118207634554904),(1449,8929061901821495361670),(1450,9335151499467107565724),(1452,968374534997622918),(1455,11585037196439035723823),(1456,68723839295536),(1457,15369437304),(1458,15053106169082238533698),(1459,1135009369000632363),(1460,11437499272096421175334),(1461,1139540460714762419),(1462,175926223011896),(1463,106115422945453),(1464,6863017558368784269427),(1465,968374534997680271),(1466,128107534688406),(1467,118210855911559),(1471,1139547611231781052),(1472,819718361281486902),(1473,1121497474433179825),(1474,1139513522210095274),(1476,6174736449),(1477,127558181560496),(1478,4036603678768488501333539082732380446903304226),(1479,203417369329699),(1481,1139544860908757149),(1483,13355929156955920621615),(1485,16913465473),(1486,1121502422369714342),(1491,125906430140503),(1492,1134975281925840971),(1493,842258351731556380),(1496,14362026062),(1498,128107601912018),(1499,133048558100567),(1502,9298276039463032750258),(1503,10334953487),(1504,120406858768467),(1505,13208386729564038815782),(1506,1139516820879220912),(1507,138548129792081),(1508,85771571306524),(1510,13208337187767973437478),(1511,869296445190406190),(1512,74055635513298410416554126),(1513,8929061902373466046632),(1514,138546787311687),(1516,101167351849095),(1517,100616790794378),(1519,117660227149882),(1520,1121523862846480534),(1522,1116991675178483832),(1524,13355924648408021327914),(1525,9150688575523980214422),(1526,139102986395821),(1527,13651113095330339184727),(1528,1558295504352665629),(1529,124806650757288),(1530,103366643826731),(1531,8412557571359201657000),(1532,1026919682631073959),(1533,1135041812513841332),(1534,1094495120471548039),(1535,990912328102273181),(1538,76473708765672976156090523),(1542,1094495120404078731),(1543,1711436585662898236),(1544,1026919682631098536),(1545,98967590600782),(1546,100060793004071),(1547,282280555275775397087943393307),(1548,1914089222441812010),(1551,117658213883932),(1553,1121529912375124149),(1554,1121530462466654392),(1555,139104462839981),(1556,3539072),(1557,3383424),(1558,2629760),(1559,70373106745400),(1560,1139547611231649980),(1565,842273747041992851),(1566,110025605586145804856688682),(1567,76473745663672971553325268),(1568,1026919683100909713),(1569,15369650290),(1570,76472970675220451356410024),(1571,792356585258722914493996171311),(1572,864770297587687439),(1574,1121502422638190760),(1576,15052993575241854238749),(1578,1012665177679282903948303024157),(1580,13023865234634620395537),(1582,1693423836756484184),(1585,139101174431917),(1586,981890282352779328),(1587,1103507265045233832),(1588,8707655931444491026493),(1591,1139531116342124698),(1593,108202698242195238399959087),(1594,13208332681419566997542),(1597,119852807954519),(1603,9003105606937009922230),(1608,1026919682966642856),(1609,108203104088588605979025455),(1610,136349978918928),(1612,106111194562666),(1615,9298203962626064908460),(1617,1116994970222714923),(1618,648550785088839696),(1621,9335174015264610517173),(1622,981883686357368922),(1623,16643727438),(1624,136351924822074),(1626,1139547609419407541),(1628,138555109113945),(1629,1135043456009175133),(1630,138548934844494),(1634,138552827412569),(1636,103366643761309),(1637,8929075414271926919334),(1640,6789212565475876470904),(1642,8965959893569615552647),(1643,968389380955103382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545692 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa42c684cf06fd 0x27c215ec7a5025a 0x1e943f4858d185a 0xaf448683770e16) (w 0x30c09687770f4a 0x133c20142bd854e 0x163415e83bb058e 0xaf6061812d0fd2)) (q (w 0x213438589431081 0xbe412d87e70252 0x130c09687e90b1a 0x27c433642c7857a) (w 0x212461586c90c06 0x1e9409687e90b1a 0xb1c49f832b912e 0xdde24c840a858f))) (q (q (w 0x96c5b7890d0f49 0x1ddc28981f10486 0x4440618b190bc6 0x2944385437f899e) (w 0x171412189f103e2 0xdfc2a98b6f0f4a 0x30a430185e30be2 0x57c24f8c2b1632)) (q (w 0x1fa42c681110eee 0x133c15e80c3025a 0xb1e49f82c70fc2 0x110a1bbc3771631) (w 0xddc2f1850503ce 0x1ddc3f0875d02be 0x4b43f4858d0222 0xb1c0c284c30186)))) (q (q (q (w 0x1f840af86ae86ef 0x178c106829d031e 0x4443bb832b03ce 0x30c09687e90b1a) (w 0xb1c0c281d7057a 0x222a088c93f06ee 0x98421f418588aa 0x4b43f4858d0dd6)) (q (w 0xaf60f8877702be 0x115441f8a910fb5 0x124c445862d089e 0x16343e4807b0742) (w 0x1e94163c12b0d92 0x30c09687e9057a 0x1fa42c68c28857b 0xa9c528432b825a))) (q (q (w 0x1634375826105da 0x1ddc061812d0fd2 0x22dc2b043778c1a 0x118c4f8825b112e) (w 0x1fa43d283770e16 0xcac3068111025a 0x30c09687e9058e 0x8e41a540c3857a)) (q (w 0x4461068153093e 0x30e3ae80c30fc1 0x4b61dc8355086d 0x83620984150c35) (w 0x222a11cc01f0f0d 0xc9215ec58d08c6 0xab439642c781ca 0x1bfc249432581ca))))) (q (q (q (q (w 0x75c083432b862e 0xdfe1ee84de86ef 0xeee3ce82630f11 0xf760e3857b09e1) (w 0x1b52201c1fd0b11 0x1aba203c6b704ce 0x102e3cd88150332 0x2408189b70d55)) (q (w 0x10fe1698cc88207 0x862221c261048d 0x1ab462642198936 0x1f4410e87c888cf) (w 0x13c63e587d50fa6 0x1416177887b181d 0x2fec1ec83eb0ab9 0x141e20c86b687b3))) (q (q (w 0x22444a88bc107fd 0xc5c0e445158bc2 0x2440dd81a28393 0x14c606586c48a53) (w 0xec27583a90a01 0xee0c6834910ce 0x14fa031c0630e29 0x1720c6caaf07ee)) (q (w 0xfc4224812306be 0x83c1ec80fd0616 0x1aec298819f019e 0x82446c86df099e) (w 0x1d7a02ec2110496 0x1d743b387650906 0xcac36441238ed2 0x20ac1ff430b8d9e)))) (q (q (q (w 0x71415043498656 0x133407e842b00ba 0x1aec298819f019e 0x82446c86df099e) (w 0x4ba02ec2110496 0x6320e2c21108ce 0x242034c2cf00d2 0x3104040806709f2)) (q (w 0x82435d8003007a 0x1742ae8069038a 0x84436f84cf0d76 0x3f412588d90412) (w 0xbbc3d2405d8a62 0x239c30184f10692 0x8c2f08c2b1122 0x10fc15389d1125e))) (q (q (w 0x7c06780b50542 0x1ec18540678822 0x239c2ee81d109e2 0x39c09185e11852) (w 0x7b4033818f052e 0x104401d896503ae 0x133c31180230ab6 0x1740b9801f029a)) (q (w 0x7c446c80cf01fa 0x92c05a820f0422 0xee2988003049a 0x1f2a02ec0230925) (w 0xfbc1ed40678b9e 0x1b7a034cab10aba 0x84435d827b099e 0x164400640e78412)))))) (q (q (q (q (q (w 0x9dc1398be5179e 0x50e2c881428247 0x6d20c6cc5907f9 0x30420e2c903003e) (w 0x23c2125c17d11ea 0x9d4105852f0426 0x84e05e84008417 0x2e6c3c742738832)) (q (w 0xd262c886d484ef 0xd7e49f81c50019 0x4a1ecc03b04ad 0x160c57c838b0882) (w 0x28644f282d109da 0xbc4de438b8422 0xa466a402f8062 0x92c5f988a887b7))) (q (q (w 0x5f410889c10372 0x94c12c8af9046a 0x8743d3424b8422 0x1ebc3d687a50f62) (w 0x1eb410c87b087df 0x86a10cc0230f5e 0x286c02d864d074e 0x24bc0808a8f136e)) (q (w 0xff60a98a4a87ef 0x119e183853513fd 0x942241c4170db9 0xfb436843d987b2) (w 0x233406843ed83c2 0x9ec1ec40d18622 0xb4c46d44f982ca 0x4c609880228a63)))) (q (q (q (w 0x57229bc0fd1755 0x714011415d803e 0x14fe2348a9c838b 0xd1a2a9c58f15bd) (w 0x9e409143478b1a 0x119e18784668247 0x194a02cc59100b1 0xc25a45598b1a)) (q (w 0x158e22c8710896b 0x78a18ec0090639 0x229419a41e38b26 0x111e1838446866b) (w 0x138a2bac023121d 0x163442344e3894a 0x93e07e824e8b13 0x14122c7c4eb0b05))) (q (q (w 0x75c1f645058b2a 0x5862a8816087db 0xbba239c59308e5 0x162173c2e70046) (w 0x8c29140598a86 0x21e08280868a47 0xfb2064c0c90865 0x14ac0b043ed8ffe)) (q (w 0xb441668bf282c3 0x129425e42cd8b02 0x164e28e897e8867 0x298402986630291) (w 0x166e1598b388b2b 0x13742d3c66f03a9 0x17162c8878e8b5b 0x189c32382c7128d))))) (q (q (q (q (w 0x20fc09586d4858f 0x228a2e7c3550b22 0x164416385cf0256 0x169c5cb42c786aa) (w 0x206c3a2849b02b6 0x26a414745a78f3a 0x144c3f381f108fe 0x15dc1ab85a7079a)) (q (w 0x48c17c82a707ba 0x204427084eb09da 0xb1c3fa849f124e 0x228c3c7879d102e) (w 0x2f1436a835f0ed6 0x7c451e43dd84ee 0x16a40ea8b5f02b6 0x15e408b45778bba))) (q (q (w 0x11fc1a787e7110e 0xa9c2bb862f072a 0x20440918be505f2 0xb1c3fa849f124e) (w 0x228c3c7879d102e 0xd7c36a83a10ed6 0x6322bbc277178a 0x3fc42d87e7109a)) (q (w 0x11a4236806f009a 0x53416c8583089e 0x205c16387f51022 0x1e3c3ce88070ed6) (w 0x2f141af86d50742 0x2a0a026c3dd04ee 0xa4c2d9807901c6 0x176c43f86610c5a)))) (q (q (q (w 0x75410085d50bae 0x126c0ad87190d06 0x206c3a282a705b6 0x2f942bb82f902da) (w 0x1f145e2804d0246 0x1e7449388110e96 0x228c13b88170f1e 0xd7c36a83a10ed6)) (q (w 0x1d242708b6a809b 0x257c40d849b172e 0x7445f285d50cbe 0xbd417b81e703d6) (w 0x2044451804d03ae 0x1e3c3ce89270ed6 0x4ac13b849f102e 0x14ec24f838a809b))) (q (q (w 0x1d345f2406f8592 0x13416488d700de 0x1db2026c5c504ee 0xa4a037c1d710b2) (w 0xb5c43e407996ce 0xb244528c448247 0x6360ad83d882db 0x2d8c6688bf904a1)) (q (w 0x9de02682790a86 0x16ac66282bd183d 0x23cc3a4850085af 0x7c13c8305068a) (w 0xfcc05642db809a 0x192c1d8855b05b6 0x6b401680e704a6 0x9e42a18b6307b2))))))) (q (q (q (q (q (q (w 0x1b5a056c04d003e 0x28da073c07b0256 0x32620d6c04d04f2 0x248c0d681f10d06) (w 0x2b3c15385430252 0x9e407380ad0f3e 0x6b61af804d003e 0x6b416dc58d0019)) (q (w 0x9e43a441ad82b6 0x2f0c4094345809a 0x215c5f081310986 0x150c40c8345049a) (w 0x74c2eb866104f2 0x7ac13b82db01ce 0x75c026801f03ce 0x6b41af800d02b6))) (q (q (w 0x18b423f87e8801b 0x204c36b85db019e 0xbe407381ef00de 0x9e412b835f1996) (w 0x7c16d88190f3e 0x7ac42b406f809a 0x13413c854303ce 0x1fa45ea8396835b)) (q (w 0x18ac09580cf178e 0xa9c0738b5f0bf2 0x206403781ad159e 0x2b400f82db0f3e) (w 0x95c5ce81f106be 0x24fc0268279001a 0x16ac4908950801b 0x331422a86ec809b)))) (q (q (q (w 0xfe415d83e50832 0x1b8c138879c80df 0xf4410a851a815b 0x9364668a32835b) (w 0x1fda0bdc17b1475 0x7142c682779752 0x26c1ef83c284f3 0x272c0e386ba85b7)) (q (w 0x1dba1a2c8bd1862 0x71c4e5435f8776 0x98c2a941c79862 0xeee22a87d88717) (w 0x232438182bf0f3d 0xf762998b9287a3 0x138a1ddc3bb0f95 0xc5c14643df8e82))) (q (q (w 0x15de13682f089c7 0x15e622589150899 0x169e07f80fb0e55 0x30a2e2c0bd0de1) (w 0x1dfa0acc159001a 0x171627183ff0b8a 0x2d922e7c1270d81 0x17e636e82bb073e)) (q (w 0xc420d8c32f0361 0x5622fdcaab0b1e 0x183e208841717fa 0x125430fc62b0731) (w 0x18de1aa83948c5f 0x1e8a325c52b13bd 0x1f4a329c709055a 0x7843b0466d8332))))) (q (q (q (q (w 0x19d60cc872c8ce3 0x1a2e37682610f4d 0xee444a8a9f0629 0x1c040068704862b) (w 0x1512347c26704e2 0x25442d58bc908ae 0x1a3e34786d88a8b 0x167a34ec50315b5)) (q (w 0x97412f8a25164a 0x65c03e85d88b3f 0x2fe05f8a888d4f 0x1362356c3af070d) (w 0x131a35dc36706de 0x17343258b3f046a 0x247c5b642359862 0x11bc0f244c78f66))) (q (q (w 0x180c11f868083cb 0x664615869b0d5e 0x321c2ae446f855e 0x18e62c686388b9b) (w 0x71c618893505c1 0x126c3cb42e18cbe 0x2e043c0465f8f32 0x1bfe20b85aa8dd7)) (q (w 0x261a388c19910a5 0x10bc01382a50156 0x9c29e8503024a 0x2ae092842f0a06) (w 0x1eb2396c62d0731 0x2ac0c7893f0bb2 0x49403980230ee2 0x14c4c9813c8157)))) (q (q (q (w 0x10bc28180ab004e 0x5340b440ab824a 0x15d23a2c85b0052 0x2cb45fb889913ba) (w 0x93c152811b117e 0x33c12587ab151e 0x14f442d80550052 0xa461d872b0e8a)) (q (w 0x15d642d80cf0496 0x9e06780270a79 0x1d16143886d025d 0x1ecc37284250875) (w 0x4ba3a4c25b04f6 0x25dc3a2874911aa 0x2ba412b8b73004e 0x1ec442d87ab0aea))) (q (q (w 0x472013c0cf0496 0x267c05980d108d6 0x2a845ec812f07d6 0x6ec5b9872b0b2a) (w 0x29841078209052e 0x14c05587a711f2 0x216c12587b1004e 0x18ba013c7ab019e)) (q (w 0x8d2055c02313aa 0xd5405540d1838e 0x18420ddc7a70f5e 0xed45f480490636) (w 0xe6435d8329077e 0x18dc39e849b090a 0x1254339862b06aa 0x2c5a024c4930c92)))))) (q (q (q (q (q (w 0xdf4222420f8586 0x298c1e683ad1656 0xca6521865a846b 0x14a21dac3a10b55) (w 0xafc38943bf8386 0x2fbc3ee45299026 0x12a425187eb1002 0x165620c8b888aeb)) (q (w 0xbc417681d718d1 0x2a4052824a8c23 0x29610889e507ae 0x8c2c8858d1931) (w 0x18be5878a288153 0x3be07780ed0c9d 0xc1e18384270791 0xf2632886251045))) (q (q (w 0x612312cbf10e29 0x9a461741858b1a 0x20043a385a114b6 0x1a8409589668c9f) (w 0x1fcc09881290e2e 0x1f9408f840c8e8b 0x2edc22783130896 0x222c1cb834f0822)) (q (w 0x259c344883f076a 0x124c316812b0da6 0x1f543a281310ed2 0x4c4011818a8263) (w 0xfa419883de8317 0x11dc421822d035e 0xaec1b68c2f020e 0x1f0c3a3818b0dba)))) (q (q (q (w 0x4c43d882710046 0xe741ef418b884a 0x8b40d783e90662 0x41c23b88430b56) (w 0x1f0c3a38c2f052a 0x10943d882710046 0x62c37a42958dea 0xe5e2368bfe8317)) (q (w 0x139457e85770b41 0x1f0c3a3856d0456 0x1ec401187691002 0x133c45843df8262) (w 0x9a42b08af50b42 0x20043a3825b04da 0xd84032811c8adb 0x10d45ff83050166))) (q (q (w 0x1c5c07b846d0bf6 0x2bf4233821f056e 0x15b46178107054e 0x185c40a83df103a) (w 0x2284301839d05c6 0x222c208841f0846 0x1f544a8848f1856 0x200c40087c30e8e)) (q (w 0x1ec437a80230ed2 0x1960c5881b0262 0x1bd403285950fc9 0x2072032c1310f62) (w 0x2bf41ef82f10ada 0x1f0c3a382e30c2e 0x1ec401187691002 0x107c208881b0262))))) (q (q (q (q (w 0xdbc26e40b38846 0x20540cc80b306ce 0x19cc450860314ea 0x12542478c2b1116) (w 0x1da4032879b12a2 0x4c43d886f50046 0x10fc3cd40658316 0x207426e818f0332)) (q (w 0x118422f83730e2e 0x2a441ca40b386d2 0x4c401184930c5a 0x2d41308932823b) (w 0x40442d81250f06 0x1f54407811d00e6 0x8c61485f10f62 0x119208ec7690262))) (q (q (w 0x29d457e838514be 0x2cc30b811d0f36 0x2edc21184890fca 0x20043e18747083e) (w 0x113c21787b10dea 0x19cc614860d00ca 0x8c3b48815092a 0x56c45640b38262)) (q (w 0xbc4205878304b6 0x30a430687b10c12 0x4763b481310046 0x21da1b3c2e90441) (w 0x232c40e8cb501d2 0x188c1b38c2f0aa6 0x1ec401188010f06 0x11c26e4369850e)))) (q (q (q (w 0x7ec00b8a4715c2 0x176412385530b66 0xda4130815f0486 0x7742e1880f0cce) (w 0x20043a3811d03b2 0x19842d485f11036 0xa1c24a86730bc2 0x183453a88150332)) (q (w 0x8c3d887691852 0x163c40e40178262 0x8c6178553054e 0x9841b3411d8f62) (w 0x20040ec81dd023a 0x30a42d4860d0f62 0x20540cc81310046 0x17ec40e411d8ed2))) (q (q (w 0xbbc52f82a71196 0x109c4668429023a 0x30a430687b11006 0xd9e14381310046) (w 0x56c40e838d0b01 0x297c3c182a704b6 0x182417782f10816 0x8c614860d0f62)) (q (w 0xda614387690262 0x1ec43b484311589 0x23a42a9436f8262 0x4741b7881d055e) (w 0xd9c1b481d903ba 0x206c4008199002e 0x16a430688150f62 0x1da409880231852)))))))) (q (q (q (q (q (q (q (w 0x1f0c32785f8802f 0x1f543d880231002 0x76401184930cae 0x4c43d8876903ba) (w 0x1f9412683f6823b 0x295427583af09c6 0x2fb443b84cf0a02 0x47440e8ae50faa)) (q (w 0x206c40181d7101e 0x5c3cd84930c82 0x8c2d5839b06da 0x1aba08ec44f0262) (w 0x96c1ec815b0bca 0xbbc1788783054e 0x5c3cd811d0c12 0x113c05985ab06da))) (q (q (w 0x206c37a87b100ca 0x8c614860d0316 0xc9a032c7690262 0x88c12187d50396) (w 0x30bc0ec81dd0582 0x205461485f10c12 0xa1c169858309c2 0x1c5c22788010e8e)) (q (w 0x98422a881d08ae 0x4c401187b10ed2 0xb8c1cf85aa8167 0xaa457e85a10c2e) (w 0x182461781d903ba 0x2cc3cd87d504c2 0x1f0c3a3845108a6 0x8c3d887691002)))) (q (q (q (w 0x88c12140b38262 0x186c40785a102be 0x168c1ce81d903ba 0x1824617841f0846) (w 0x1d1c4a885e11116 0x1da413088010f86 0x4c401187b10dea 0x1bd43f980b30faa)) (q (w 0x296c17140b380ca 0x1704280411d868e 0x14d4334418b89da 0x62c1cd8a7b1116) (w 0x774153811d103a 0xbc45b6887703ae 0x1d1c12d827504f6 0x1da440188010f86))) (q (q (w 0x180c24986570f62 0x47609880231856 0x107c5db8423182d 0x205436e873d090a) (w 0x21dc2768583089e 0x195c46886491002 0x1f5409880230926 0xbbe37a80650fe6)) (q (w 0x1f9426581cb1799 0x13841268667064e 0x203c280858f0b92 0x29ec2278451073e) (w 0x205429a89510b56 0x133c311855b0822 0x198440188010f86 0x124c32b88d10bc2))))) (q (q (q (q (w 0x7740eb881b0046 0x93609887b10ed2 0x205422b82dd0581 0x32d4523841112a2) (w 0xa9c12682ef043e 0x125433988010e8e 0x234414a881b023a 0x1f5401184930cae)) (q (w 0x1943f980b30f06 0x7740ec881d0dea 0x93609887b10ed2 0x25442d584510789) (w 0x9a457e85a105c6 0x7640ee824d05da 0x180c40087c30e8e 0x124c32b88d11856))) (q (q (w 0x1fcc3d886f50ed2 0x4c401187d500ca 0x1e6c0c681ce849b 0x1ec43b482ab0352) (w 0xe7c30d418d8262 0xb8c4a885ab08a2 0x6a6249865711a2 0x1da40ec818d0d3d)) (q (w 0x8c24a88890f62 0x296c126418d8262 0x168413482f116da 0x6a461586030e8e) (w 0x4740c687c31002 0x8c249865711a2 0x1f5414a881b0fe6 0x1bd403280b30f06)))) (q (q (q (w 0x41a032c1310f62 0x194059c1dd04da 0x1ec437a80230ed2 0xdd404740658262) (w 0x222c2d580d905c6 0xb0206cc4930b62 0x117422787f3002e 0x185c4a8845108b6)) (q (w 0x3641d183a505c6 0x206c0c685a1028a 0x96c13882690f06 0x1d1c42486090d3e) (w 0x78401188010f86 0x1da409887b10da6 0x9c42128874802f 0x19400b86f481b3))) (q (q (w 0x9b442486d2802f 0x1da437a8065002e 0x5e09880230f62 0x19618b84170801) (w 0xaf461785bf0361 0x47623184930b12 0x5e419985471455 0x63619c85828263)) (q (w 0x84a126c267048d 0x106c48042138836 0x274c013426d84e2 0x3943824027801a) (w 0x7e41db850c852b 0x19e433d85970c26 0x6cc0bb84e9148e 0x1abc19680470036)))))) (q (q (q (q (q (w 0x30a42ee8bc303aa 0x123c4828495108a 0x11e24d837f06d6 0x154a0fcc6630109) (w 0xb72176c2af1532 0x72c14742dd89c2 0x5a177c1fd16d2 0x7c37b42f19676)) (q (w 0x163437c83338b22 0x8ee13e823a86cf 0x7c42683330b55 0xccc1d086e88667) (w 0x1dd2199c12b0d6e 0x1afc2d5800d0742 0x213419980bd118e 0x3409580c3003e))) (q (q (w 0x91c23f84068667 0x190c31f85f10c56 0xda60af83170802 0x164a1b7c2670fad) (w 0x1f5c36e854d089e 0x179c32b86991206 0xda41b782470bde 0x7c426893f02be)) (q (w 0x4ac199800d0186 0x1b3c1da87d086df 0x2134095836f11a6 0xda4374436f803e) (w 0xdbc37883330256 0x30c00f884d127e 0xe8444e4369801a 0x4ac35f8775062e)))) (q (q (q (w 0xccc1b488c70efe 0x3400f80c3109a 0xd2c14d84d68667 0xb240f584f702da) (w 0xda600f875482db 0x8c1b4858d16cd 0xdbe2c6875086d3 0x1f1a1b9c58d1025)) (q (w 0xdd6011801f0b1a 0x1b5a1c2c58d1011 0xb0c1b7438d8b1a 0x231c2c68238876f) (w 0x5b211cc023001a 0x63c5cd871f03ce 0xe20b6c02306d2 0x4c55c897f093a))) (q (q (w 0x5b40d58979093e 0xe0438f8977023e 0x345cd82c90666 0x5b60118369031e) (w 0xcc2f683130c3d 0x96c0b3813f0486 0x48408f80fd05f2 0x8c095800d0532)) (q (w 0x1694092403383e2 0x3340b58a20823f 0x156c214850f023e 0xdbc17984cf10aa) (w 0x7c00689c30542 0x486011820f0256 0x48408082790065 0xdcc0da815f00f6))))) (q (q (q (q (w 0xda40c78239042a 0x8c00f812b071a 0x25e417c403382da 0x59e011800d0532) (w 0x8c58489c306dd 0xcc13f816702d7 0x5b400f8369031e 0xd0c64f40338046)) (q (w 0x156c1f9842b060a 0x5ac17984cf10aa 0x8c00f82a11386 0x90c314839882cf) (w 0x6d40af807b062e 0xbe413c825b06e6 0x30c0b382990202 0x8e400681f10066))) (q (q (w 0x4ac1c68369031e 0xce011816d003e 0x4040b5c279107d 0xcc15281b500f6) (w 0x4ac1c68369031e 0x83e011816d003e 0x189c323858d0c79 0x37c0808975041e)) (q (w 0x4a41b4818f054a 0xcc011816d003e 0x8c16283b6841f 0xbce1b380228473) (w 0xdba1a1cbbf0491 0xcc17b81e71706 0x5b6011816d003e 0x5b217bcbf506d1)))) (q (q (q (w 0xce011803303d6 0x5b601182f5041d 0xce0b6803305ed 0x5b6429882d1925) (w 0x8c006858d0f0d 0xbde4df816c841f 0xbdc00b84fb0711 0x9f41198373041e)) (q (w 0x7ac0eb8b9b06de 0x44a17bc02303ce 0x1cc245893901be 0x9940308089011e) (w 0x2dc05d80d701aa 0x1f14402874b0e32 0x4a42c882f3080e 0x16f42d185b10486))) (q (q (w 0x73c2ea85d70bb6 0x7c46381ef03ae 0x186011821f001a 0x184044c15f11a5) (w 0xbdc00f88c703e2 0x8c00680330152 0x2a417b801f1236 0x8c0f581e70066)) (q (w 0x18404485ea80c3 0x2a417b801f118e 0x75c0f88033001a 0x12c463340618046) (w 0x4ac2c888a28113 0x90c2f6888903aa 0x3446388d302be 0x7c4019801f0046))))))) (q (q (q (q (q (q (w 0x18401182f904b6 0x35603d81b4811f 0x23c011812b071a 0x23dc0af837281af) (w 0xbe412d820f01ae 0x1840f880330046 0x16443ce4061811e 0x35e2c6879e811f)) (q (w 0x57c089c3430d05 0xa3c2fb85a311a6 0x29f4463808f014e 0x7c400682c9003e) (w 0x44a0e7c023054e 0x35c053828f1176 0x7c4011800d14fa 0x59a089c20f054e))) (q (q (w 0x8e40f5827f0242 0x57c08982970532 0x73c5cd820f06e6 0xcc01180610152) (w 0x30c59d816a80c3 0x176c448862d0b8a 0x1ec1d781d50bae 0x6d41c6851b0822)) (q (w 0x34095827f10aa 0x8c5cd80610066 0x44e24f820f02be 0x16345e381bd0fed) (w 0x2cec4ba81b500f6 0x146c1d7838d0152 0x2244352412180c2 0x3540af81d50bae)))) (q (q (q (w 0x146c1d781210186 0x83c0308033001a 0x4ac1c68129093e 0x1a0a090c2f30046) (w 0x48400b81fd01aa 0x2a4011812b071a 0x35c107815f054e 0x3561b981130472)) (q (w 0x14740c1834b01ad 0x126c0a980610ab6 0xdcc0548389002e 0x2e6c13e82f903ae) (w 0xcc107802301aa 0xfac04f80b08227 0x14bc611823b0a2e 0x44c261816d002e))) (q (q (w 0xbe40eb849f06e6 0x184019827d0252 0x8c1078b9b0152 0x4dc30a409f81aa) (w 0x1d603b8075016e 0x2c6054827909bd 0x91c12181df00e9 0x17742f8885303aa)) (q (w 0x35c4fa80b10cee 0xdd412d82f3022a 0x57c24d82f9071a 0xdcc0d381e70256) (w 0xcc281827f06de 0x83c1c280a900c2 0x3540118b9b0a86 0x48400b4075813e))))) (q (q (q (q (w 0x5a03ac37300ea 0x2fa4656409f90c2 0xa0c63140b19826 0x7c006833a81ab) (w 0xb6416a891a81af 0x309c1a541138046 0x486281899c822b 0x59e0a78023003e)) (q (w 0x176c061862d1279 0x1ec23a81d5046a 0xe6c53d83490252 0xbe40c485011716) (w 0x5c2c1857f07ea 0x57c0f5815102ce 0x3400f88c711a6 0x262c49541678046))) (q (q (w 0x18dc06f80c3069e 0x18b4149893d072a 0x7542ea85db10fe 0xe6c53d834900f6) (w 0x8c00688c702be 0xde4163892a82d7 0xa4c63980df0186 0x17542eb887f0cc2)) (q (w 0x130c011800d118e 0x1ec095834882db 0x14040b681d50313 0x5440308a1902d6) (w 0x234c0af849f03d6 0x23c153800d118e 0x71405481670592 0x8c03a801f0066)))) (q (q (q (w 0x7f40c4868282d7 0x8c00688c702be 0x5b40b5801682db 0xb2404782a711a6) (w 0xcc0e280a902ce 0x59e0118075003e 0x138a0b5c1890045 0x146c0b6c3af109a)) (q (w 0x22444958b3b0186 0x7542d685d706aa 0x714030803302d6 0x57c0b384e10152) (w 0x3403a801f118e 0x7c469849f0046 0x136a0c4c0750046 0x57c24d81d50cde))) (q (q (w 0x5c0b588d3036b 0xcc0b384e10312 0x7c46380a9038a 0x59e011800d00ea) (w 0x13d417c85730505 0x59c089800d09fa 0x62603a8023003e 0x246c299816d0a31)) (q (w 0x30c63984c311be 0x2244330892b1676 0x16b400b85d706aa 0x234c0af81b503aa) (w 0x7140308033093e 0x59c00688c70152 0x62403a8023003e 0xd2c0c1808e82db)))))) (q (q (q (q (q (w 0x234c24d857f0a3a 0x3446380a900c2 0x2b0400b803303ae 0x5b427081e71236) (w 0x59c08981c502d6 0xce03a8023003e 0x309c2bf8b0b1235 0x140c011801f0226)) (q (w 0x2b0419d891a80c3 0x13840198061002e 0x59c089816b02da 0x8c03a801f001a) (w 0x8bc17c4023838a 0x8e011893e8067 0x30a2030c5cd002d 0x23e2f880758046))) (q (q (w 0x136439e85670c0d 0x8c1aa84950ce6 0x44e01184928153 0x30520b3c8eb0e61) (w 0x15820b5c65500f6 0x5ac3e8816d95d6 0x106433083a3063e 0xaf4208841f0846)) (q (w 0x1ba43e685890bc2 0x1f6401186c700ee 0x4a413e800d0e12 0x5b43674077803e) (w 0x1044330838f02d6 0x1ae42c485e1057a 0x3403b807b01ce 0x8c00f812904fa)))) (q (q (q (w 0x254c4a840778256 0x39e011842509e6 0x1adc212843b0dae 0x3403d86bf080e) (w 0x32f40a1416d802e 0x1ba413380e70232 0x4a40b68775195e 0x1dc00688a305ea)) (q (w 0xf3400b41198256 0x60e289801682db 0xbaa0c4c511002d 0x140c10d41b58046) (w 0x71601182ba837b 0x5a0e7c0230db9 0x8c2a541d58a56 0x7ae1e5801683bf))) (q (q (w 0x15ba0f7c50f002d 0x8c1f2420f8046 0x87e01185708437 0x5a108c211002d) (w 0x262c00b4215842a 0x8e6281894e846b 0x254211dc5031371 0x276c00b42658046)) (q (w 0xa0e524801684f3 0x10f214bc02313f9 0x26f400b42bb8046 0xb5655c8016858f) (w 0x11da175c0231855 0x8c2f042f38046 0xbde011848e85eb 0x1cf217cc0230929))))) (q (q (q (q (w 0x276400b431f8046 0xd0e4d180168677 0x5a1a4c821002d 0x140c5544367949a) (w 0xdbe01185d086d3 0x29d21b9c5031539 0x2a1c00b43758046 0xe165a0801686f3)) (q (w 0x5a1c4c50316a5 0x140c56b438d967a 0xe5649a8016871f 0x5a1d1c0230b55) (w 0x140c5a643b79632 0xf2e2818598878b 0x180201fc03f002d 0x8c30243cd8046))) (q (q (w 0xf9645e801687bf 0x5a1f9cbbd002d 0x45c00b43f797fa 0x1006011888a822f) (w 0x14ea203c5031015 0x280c00b440b8a06 0x10ae5bf80168837 0x5a218c50317a1)) (q (w 0x140c60244359472 0x10f659a80168877 0x17d2233cc0d002d 0x298c00b44778046) (w 0x123e4c280168917 0x1a1a19fc33f002d 0x8c34d44938046 0x1276011869e892b)))) (q (q (q (w 0x5a267cc31002d 0xf5c00b44d9947e 0x137601186a087af 0x1aba274c0230d51) (w 0x8c62e44f58046 0x143e01188e289fb 0x25aa288c0230d61 0x8c24345138046)) (q (w 0x145e0118736890f 0x20ea28cc50314e1 0x140c5e9451b8046 0x14be2818bea8a57) (w 0x309a299c5031995 0x8c1b1453b8a06 0x1346268801686c7 0x21a2a3c0231085))) (q (q (w 0x8c42440878a06 0x148e28185228a97 0x14fa2a6c0230ba5 0x140c29e453f8a06) (w 0x156e011884a8a7b 0x93a02fc02300bd 0x12d400b424f8a06 0x80e1018016896b)) (q (w 0x5a2b3c023109d 0x8c2ec40138026 0x15be48b80168adb 0x25ea02bc057002d) (w 0x11cc00b45718a06 0x1246011849088e7 0x81213fc50304fd 0x8c44a42058a06))))))))) (q (q (q (q (q (q (q (q (w 0x1b6281806c8ae7 0x41a2bbc5031585 0x8c47241078046 0x163e61f80168b1b) (w 0x2c8a2c3c587002d 0x8c20145918a06 0x164e01186fc8807 0xcaa2cac023188d)) (q (w 0x8c1bf432b8046 0xc9e011832686ff 0x120a088c111002d 0x8c28a44838046) (w 0xc2e011830a8a2b 0xfba037c02300dd 0x140c36f43ef8a06 0x1a628180688b33))) (q (q (w 0x862278c50309e1 0x8c16b42198a06 0x92e125801685af 0x2ac22d2c5031435) (w 0x8c02645ab8a06 0xf6e1ed8016809b 0x166a2d6c8ab002d 0x82c00b459b8046)) (q (w 0xbe01780168417 0x5a1fec50307f9 0x140c2bc452d8a5a 0x71e0e380168af3) (w 0x5a2a2c0230a89 0xd1400b43dd87ba 0xc960118324868b 0x23f22d8c023185d)))) (q (q (q (w 0x8c27945b38046 0x16f6325801689e7 0x5a2e0c0230bf1 0x6b400b45c38c1e) (w 0xc560118314835b 0xdda2e4c0230d4d 0x79400b43778046 0x2ce01180b283cb)) (q (w 0x19d21fdc3fb002d 0x8c06c45cd8046 0x126011804881b3 0x6a22bac5030ae9) (w 0x34400b41a98046 0x11e623c801681a3 0x5a2e8c0230c21 0x8c23745d38c5e))) (q (q (w 0xb86170801688df 0x4721dac0230769 0xc1c00b411d8046 0x5e0528016860f) (w 0x1bfa052c02310d5 0x8c02345d58046 0x8e01182ec808f 0x46208ac5030229)) (q (w 0xab42d841198a06 0x1eb405087a685db 0x140e63284848143 0x12ce22c84b30225) (w 0x1aaa2ebc2610b61 0x20fc36b45d982da 0x1c8a2edc7d904ee 0x124c14945e196b2))))) (q (q (q (q (w 0x11660728459056a 0x1e8c249c3a10801 0x179e1cd821a8bcb 0x1dd22f5c2610dc5) (w 0x126c60c45ed864e 0x158c38245f585f2 0x1e022b1c7af0f46 0x127c10545ed8bda)) (q (w 0x17de17586028417 0x17e638a83df0e25 0x18063cc83df0f2d 0x1dba302cbf10e31) (w 0x181e3cc87971926 0x862307c44f04c9 0x992308c77103fa 0x1a441f146139666))) (q (q (w 0x187e0fe85b28c2b 0x992313c4110c1d 0xfac1b446298822 0x224417a4369888a) (w 0x1c8a222cadd07d7 0x622317c0810106 0x1ec3054189875e 0xb9c2898c548c17)) (q (w 0x1c643d986d5041a 0x105c3e288050e96 0x18de17582650c06 0x1e7231fc41704c9) (w 0x1c643d9876112ee 0x79c64881bf0c7e 0x5540a6815303ae 0x1aca0f3c46d089e)))) (q (q (q (w 0x1b5445183a103c2 0x9cc37b464b8fae 0x130c63986650c82 0x1ecc32583ab0a02) (w 0x204406a87d7062e 0x30c0a681530ed6 0x79c31f84ed047a 0x2264227823d0186)) (q (w 0x32444bb40d582aa 0x28c280865d087a 0xcfc245811705e2 0x127c06a816d1322) (w 0x5340a9823d1132 0x35623484ed02aa 0x79e21e82030891 0xbcc13183210519))) (q (q (w 0xbd4448823d0186 0x9ce11e80c3082e 0x2db42cf807f0b2d 0x1e7448385c9017e) (w 0x1f5c40889610f66 0x1f14402874b102e 0x17c42ee860d047a 0x24fc061827300ea)) (q (w 0x79c1d7816d047a 0x147416c82a7093e 0x160c11e8bed14fe 0x140206ac4ed01aa) (w 0x6fc38e84cd1606 0x71c0ea842b08d2 0x356276815501aa 0x1584361825b0ba1)))))) (q (q (q (q (q (w 0x14040f48c910382 0x54c200839b0742 0x18342668155029a 0x22640ae81c180ea) (w 0x14ec2768155089e 0x10440e741e781aa 0xbac328844f03ce 0x9ce1d58a1683cf)) (q (w 0x142c06f83af163d 0x24fc30381fd0a36 0x55411e84c3099a 0xbd447386610a3a) (w 0x13b42c182a714fe 0xb6606a81e717da 0x1844173849507d9 0x127219fc23d03fa))) (q (q (w 0xcfc3c486c103c2 0xb642808a7b127e 0x147429a80750c1a 0x2fb453f82a7037e) (w 0x13b40aa81e70b06 0x16c20dfc0d50a76 0xb663c481e786be 0x24943d785211019)) (q (w 0xb640fe828f092a 0x24fc03a85f10b52 0xb44153853b047a 0x35606a81bf0816) (w 0x4820dfc2df0815 0xe4a090c15305a2 0xb6623a88330752 0x70219fc4cd04e5)))) (q (q (q (w 0x2aac0ae801f09da 0x18a4074844f02aa 0x20420aec0e9089e 0x6fa0e0c79d0e22) (w 0x39c37241bf82ba 0x179c28043a985be 0x98c0ef83770986 0xbac41a86510752)) (q (w 0x14742c1844f05ea 0x77e27682df0afe 0x4c2618c730185 0x9ce11e82730fae) (w 0x144c12e87110581 0x165436a850f03c2 0x18342ee866104e6 0x20442fd807505ea))) (q (q (w 0x20143a587b3102e 0x8f42b2893f03be 0x42406a81a702aa 0x6fc2c181e502ba) (w 0xbe20aec2df09da 0x35c0ae41bf908a 0x57611e837a81af 0x1c620efc6050fe9)) (q (w 0x79620085d51252 0x1e8c38482ed0f19 0x19ac27383e284e7 0x97c2e385a10d22) (w 0x73402442df84ba 0x113c3c6893f17d2 0x41c2d882a70b06 0x1c943cc879105be))))) (q (q (q (q (w 0x69c2b287930f16 0xbd4473866109da 0xbb606a82f90ce6 0x57c1bdc1dd0a9d) (w 0x41c49f815f0866 0xea617a8661034e 0xea416f823f0865 0x1474284813703ea)) (q (w 0x159417682d10afe 0x239c33084ed034e 0x5845da42ed85ea 0xfb426681618aa2) (w 0xc540c780c309ea 0x14d449f815f07fa 0x160c2bf844f0a3a 0x126c32f87f105a2))) (q (q (w 0x150c276823d05da 0x63c28c42ed81aa 0x126c3d187af17d2 0x1e9c3c487af05a2) (w 0x19cc0a9823d05da 0xbb606a815d05f2 0xd7c15385b10f11 0x486276840b0242)) (q (w 0xc5428081610185 0x152c367833f14f6 0x113c3f7815506ee 0x15fc29a851d0b06) (w 0x1bc20b0c2d109da 0x1eb449f816104c2 0x8f409082ed0f2e 0x146a090c0d502ba)))) (q (q (q (w 0x18d438987ad055a 0x1fac49682de82c3 0xa3c13180e5026a 0x1594156859312b6) (w 0x16a430681fd034e 0xbd4473866100ea 0x35c0ae812102c2 0x1474308413581aa)) (q (w 0x39428d82a70afe 0x13b411e81350f4e 0x4d609080d502ba 0x18a176c49b0e29) (w 0x18e276857f0a3a 0x16c413182ed05bd 0x1c143878063054e 0x239c0b081350df6))) (q (q (w 0x4840fe82f50cc2 0x57406b81a70aca 0xa543d3406381aa 0x1c6407287f48243) (w 0x9942088060826b 0x113c0ea8161893e 0x98c2d84295838e 0x8f40908295026a)) (q (w 0x18c0ae80d701aa 0x242c2d84135850e 0x57449f85cd0f5e 0xa1c0b04135826a) (w 0x4d40e3844f03aa 0xb6209ac063047a 0x160c361833b03d2 0x1e2463285e505a2))))))) (q (q (q (q (q (q (w 0x58624f84ed029a 0x11d45c581d70939 0x71e419833b09a6 0x5840e38bed03cd) (w 0x3540a6823d093e 0x4d4031815d01ae 0x58631b80c2826b 0x4d421582d10529)) (q (w 0x4d603184ed047a 0x71e3d18c490375 0x113c0d3801302c1 0x7a411e81d706ca) (w 0x11d41be839302ba 0x20cc0a6857f07ea 0x10ac06b858301aa 0x18c2768135054e))) (q (q (w 0x97c0ee81b480c7 0x7fc14e88ff054e 0x3560c781f103ea 0xbc410180a3091d) (w 0x119c0e140a3870a 0x96c0ed81ab0542 0x1e1432e82830286 0x45c28e8411119a)) (q (w 0x127c13c877d0146 0x5b4224844f132a 0x1afc620809081af 0x86a09ac77d0742) (w 0x15402881350792 0x1c8c18983410eea 0x122c06b83f70692 0x2654188844f069e)))) (q (q (q (w 0x5b413c8449046a 0x28c1788215071a 0x28a028c77d093e 0x127c028877d0202) (w 0x35e2aa823880a3 0x152a09ac8e705e9 0x98c5b6414384e2 0x5762fb81b4829b)) (q (w 0x3ee07d80ff0e4d 0x5861e8898d0f69 0x1a3424d80a90f9d 0x178c3f683b90ea2) (w 0x106c0a8815702aa 0x572054c4ab0962 0x96c5d3415d84b6 0x22440af84e30486))) (q (q (w 0x24fc34687cf0b46 0xebc3be85e305ea 0x310c20d811703e2 0x54425581570b5a) (w 0x15b20d3c1550962 0x16940c784df0722 0xf7c1a582e501ee 0x55c11e815f037a)) (q (w 0x1ffc24d893f02aa 0x16c20dac2f712be 0xd2c51b82a704b6 0x5540ab81511366) (w 0x113c2088b888387 0xebc20383570476 0x70c0f8850d0a12 0xbd447381b50efa))))) (q (q (q (q (w 0x1a343e781030936 0x12b4187830d0ffe 0x5540a881a71366 0x37c42d41a782ae) (w 0x1f3c024848500e6 0x1ef439d84a10152 0x1d440d387ed08aa 0x191c0ab815502a2)) (q (w 0x2c2024c7ff05ee 0x126c1ef801d01aa 0x57c12182470ffe 0x1ef425080490efa) (w 0x55c0aa81511366 0xbd42d1893f034e 0xbac30182f712be 0x1243fd40a98ff6))) (q (q (w 0x2a412d88d9156e 0x55c0aa81511366 0x217412d8b628093 0x57c17a85a30486) (w 0x5444d9893f0d1a 0x7c43be815502ae 0x12ac02485ad0836 0x57429540498962)) (q (w 0x55c0a881551366 0x16b40f885fe8153 0x11bc3be80a901ab 0x55c0a889b3055e) (w 0x24fc3ca819902aa 0x54406a89b28153 0x1e540cc815502ae 0x16ec08480ea81ab)))) (q (q (q (w 0xd540588afd123a 0x7dc06f834f0096 0x17341bf895f0132 0x35424d82f7092a) (w 0x1a343e781990152 0x1e54157893f0ffe 0x128418687510092 0x55c0a889b30e76)) (q (w 0x75c318404982aa 0x12bc256849d0802 0x2294447844f054e 0x55c0a889b30092) (w 0x75c288404982aa 0x1b341d6807b0a02 0x12bc256830d0612 0x1a34024800d0efa))) (q (q (w 0x1d8c0ab815502a2 0x1263e780490256 0x1e22025c5d50f65 0x1e7204cc16107a2) (w 0x5ac59440a983be 0xc42058c4f500ea 0x12444c40d58092 0x2e024800a82a3)) (q (w 0x2332003c049000d 0x1241b341558092 0x5760248b1e82af 0xb20b0c04917ed) (w 0x124247402d8092 0x69e0248c1082d7 0x31020dac049152d 0x12453d41c38092)))))) (q (q (q (q (q (w 0x79e02488d483bf 0xd6a0b9c04902e5 0x1241a242038092 0x12602480a2842b) (w 0xf62051c0bd0499 0xb60a98275005a 0xbf449f819906fd 0x1b9a11cc78b0602)) (q (w 0x6fc260423b8832 0x1efc3ac815f049b 0xa3213cc30105f6 0x4d4286428387d6) (w 0xbfc17d8282826b 0x1ac1ab423b8476 0x1f1c1cd809102a2 0x4bc11482970386))) (q (q (w 0x1edc12c825b045e 0x940158a310e0e 0x3cc208833d0062 0x11e4207826f0202) (w 0xbec0b680cf02d6 0x1dcc00687a105fa 0x8ec3dc402584f2 0xbf44f74025804a)) (q (w 0x8e43e0406b85fe 0x8bc1088870845f 0x10dc22b80df0e0e 0xbf402e8649070e) (w 0x943dd800d05fe 0x552117c2790ee6 0x8e60ea80d115a2 0x1f1a011c4110045)))) (q (q (q (w 0x943dd822f00d6 0xbfc1808134804b 0x932012c1f1004a 0x56c3df830105f6) (w 0x1ee4067802504b2 0x9613c87730476 0x2b52035c47b06ad 0x269c1bf41358a3a)) (q (w 0xf344e385cc845f 0x48621787050242 0x31241cc84b9120d 0x1384090823b824e) (w 0xdfc193862d0bba 0x6643d6805d00ea 0x4c11c412186aa 0x18b42ee823a8473))) (q (q (w 0x158c02e807506fe 0x6643d681210f6a 0x5dc570412186aa 0x93627c80068477) (w 0x492137c39d0435 0xe9c0de42798106 0xa5621282648507 0xa5e20483f10071)) (q (w 0x291a14ec49f09a1 0x294a0d9c1b303ba 0x3b40048005024e 0x88c2d040ed818a) (w 0xaec2d880b303b2 0x9413086090352 0x1fc03e85968543 0xb412642d9804a))))) (q (q (q (q (w 0x7c428e8182805b 0x4e463a873e849b 0xe8428341338266 0x71209cc2d7009a) (w 0xbb61d082e58832 0x58600381611709 0xb9c5b681750441 0xa12110c60d0b52)) (q (w 0x28a17dc3e5086a 0x9447f42fd82be 0xc06012859c85ff 0x1192000c0250001) (w 0x9430b4309804a 0xc3e0128734861b 0x165a188c0250c35 0x942924315804a))) (q (q (w 0xcf60128740864f 0x11219fc0251691 0x9447d4045804a 0xd160128c508683) (w 0x832171c02505c5 0x940d8420d804a 0xd2601285c08363 0x4c20d4c0250351)) (q (w 0x9408e4131804a 0x960128046823b 0x11e03a85f1048d 0x4c206bc23701ad) (w 0x341e24131894a 0xb8600682e0846f 0x45202bc24f00ad 0xf7c36741158592)))) (q (q (q (w 0x1122127c6d10caa 0xc54187435b82da 0xd7e0d68048862b 0xd9e0f0807b03a1) (w 0xe8a0dfc1bf1785 0x1b5a1bbc3a1198a 0x14740c443858aa6 0x6761ac819c8313)) (q (w 0x9221acc9a10f5d 0x942fa4393816a 0xd4620983508733 0x47615f811d0939) (w 0xea618b872d0225 0x148a1d5c44f1201 0x4fc1f943ad82b6 0x16ac20741418282))) (q (q (w 0x278406a43c5881a 0xf360a581408793 0x2d3c0af8261008d 0xf40c34047816a) (w 0x61e0948714807b 0xaf41d0812b0da1 0x150c09487151932 0x65c14943d18fa6)) (q (w 0x39c3cc82a701c6 0x206443f800112fe 0xcc428e844f068a 0x151c132858905ee) (w 0x1ff43a1865b09e6 0x205c2128267127e 0x2dc05d818707a2 0x2ee379800d0f02)))))))) (q (q (q (q (q (q (w 0x1a4c29382250575 0x16d406e40e3861a 0x38c1988337038a 0x2ec21282670a8e) (w 0x1e0437983d1102e 0x118422e87fd001a 0x1094279818708c6 0x1e0437983d1102e)) (q (w 0x205c2128265001a 0x205a06ec6f307a2 0x38e37983d1052a 0x36c085810f12b5) (w 0x17bc2f485b710fe 0xb2407340db848a 0x118c40c80db0f32 0x61c05d80dd01c6))) (q (q (w 0xf4440b8267084a 0x2ee00687810de6 0x6600c801b07bd 0x175a00dc1050369) (w 0xdbc3bf40db855e 0x99206ec7750ef2 0x15ac2d840e38756 0x39e138826505e6)) (q (w 0x14b2082c32b0f59 0x18cc187410b83d6 0x89c22d839f02e2 0x9941d188910c56) (w 0x19a087c2f505f2 0x2f44488067888a 0x260a06ec0dd05ea 0x11b41ee418786de)))) (q (q (q (w 0x6d60ec8220832f 0xabc5b0819900ea 0x89e27e8804838b 0xd1a122c2710b25) (w 0x6d45b0426789aa 0x1144186427180ea 0x16841064293828a 0xe7422f821a841b)) (q (w 0xb8e17183488437 0xcc610d82690b42 0x1204188841d0691 0xa9c2e643118436) (w 0x60e24c8182866f 0x166c272851d09b6 0x18943f84195832a 0x1fd409687d68693))) (q (q (w 0x4b602f805901be 0x1684186834504dd 0x1b5a0a2c2b7028a 0xa2461e426f86ee) (w 0x168433f869507c6 0xbd447382a90556 0x5dc0b781be8513 0x126c2d881070512)) (q (w 0x126c0cc8b8c82df 0x1c5438986fb0e1e 0x1074186867c837f 0x99435d832f145a) (w 0x80400043778802 0xf4624f80488757 0x170c24180f509c5 0x129c10740f580b2))))) (q (q (q (q (w 0xd541d4420f8952 0x10e40c8829287c7 0x133401a40a5814a 0xf1c2138a2e806b) (w 0xa4e214869c8323 0x5b40ea815706e1 0x15841018bb482af 0xfae2ff88128407)) (q (w 0xfb63e984590e11 0xfb21f8c58b0fad 0xfb6450864710fe 0xfce25284a30979) (w 0xfb63e583ed0fb1 0x1e7a012c0251275 0x2e5a133c79104ce 0xeec2414025804a))) (q (q (w 0x75c05843bb8fae 0xfde658861287eb 0x43a1f6c3ed0f19 0xff618b810f8d2e) (w 0x24fc30f810d0929 0x16244a4821e880f 0xbac3518463056a 0x2c841d78bf08817)) (q (w 0x104442680490ade 0xf940f98586881f 0x13409c8bb083e7 0x1622213c1590273) (w 0x10a63cf87031962 0x1b5c35c84590d95 0x1e3465883b4885f 0xed438444338d82)))) (q (q (q (w 0x101a21ac6b915de 0x195c28b80bb03fa 0x7c21a84330226 0x1ba2203c12b0252) (w 0x1af221bc6a50b8a 0x11242c180df066e 0x56421b83af14aa 0x103c1d185450092)) (q (w 0x113c2198435080e 0x190432486570a2e 0x127c05d800d0226 0xcde00f81290256) (w 0x1c0c3c683a10579 0x145a203c79f0d82 0x13421a8cb908c6 0xa4c52b850c881f))) (q (q (w 0x10443898c1f0936 0x4345e38400886b 0x16a4201828f056a 0x24fa086c1fd00ea) (w 0x43421a42b58332 0xbd4473804d03fa 0x10bc24983ec809b 0x1d42d482f712ea)) (q (w 0x43620382eb0d46 0x1340868049084d 0x195c203840f056a 0x4a419b81130c92) (w 0x2ec006849f0256 0x44c32b840e809b 0x28c25b8546821b 0xebc2e240a38426)))))) (q (q (q (q (q (w 0x6540f884948427 0x7c3c241958566 0x1dd437083b5084a 0x34026812b0d7e) (w 0x7c15e8786803f 0x1dd41d081290e02 0x34026812b0d7e 0x13609386ce803f)) (q (w 0x90a0b8c63302e1 0xfc4051424d849a 0x190403a85f10dd2 0xa9c26740a38226) (w 0x128c28442b3889e 0x102c07542b58952 0x1154011869681d7 0x8e17586a30c06))) (q (q (w 0x55434e819101a9 0x6462a5838481ab 0x17c42d482ef0d01 0x93215ec2af0c1a) (w 0x93603a82f30be2 0xbfc2e381ff0c29 0x1c441748b6885df 0xba60fe849502be)) (q (w 0xcde0fe819907d6 0x131a1c2c5cf0131 0x1eb21f5c719055a 0x8f40ed8b6902be) (w 0x24fc03a85f10f12 0x4843d143ed803e 0x1eb40af824c87e3 0x1b94126c425093e)))) (q (q (q (w 0x1ecc11e83ed03b6 0x15221f6c01f127e 0x1e4c3cb82c102be 0x49c32a44038e4a) (w 0x159411e840316d2 0x17c413185b10a96 0x177c0ee81d900ea 0x100e08483ed127e)) (q (w 0xd1417f83770be9 0x7d42d084c5003a 0x1c0c3038601012a 0x1c943c987990cbe) (w 0x57c5b4824710ba 0x98c2d8823d1062 0xbd433080750be2 0x7740ec82f712be))) (q (q (w 0x51438142ff8bbe 0xbfa0a2c7250f26 0xfb449f85650806 0x1b2c16e858285ff) (w 0x12400986d10d8e 0xb7649f823d024e 0x30c1bbc41701c5 0x257c11e849f05ba)) (q (w 0xbfc2e782a705ee 0x98c2d8893f0a96 0xb6448342dd87da 0x25409b8223144a) (w 0x217425281450692 0x11cc13983af048e 0x20c41e8856f02be 0x19242d882f5093e))))) (q (q (q (q (w 0x17c42ee805d0cae 0x177c0ee81d900ea 0x108420e8411127e 0xb741bb80c301c6) (w 0x8f41f68263003e 0x78464a409585fe 0xfb400f81c107d6 0x180c49f88170f3a)) (q (w 0x25403a85dd05d6 0x2e5c0f88182812b 0x15f415384e1092a 0x65c0f941458b02) (w 0x65e0fa82c08307 0x65a0e0c2410995 0x41c12181af03ba 0x65e03a85f10b62))) (q (q (w 0x6be0c981d910a5 0x41c0cb82b706f5 0x159432f82df0b62 0x57c3c987250a86) (w 0x6bc17a88e70cc2 0x1e5c04a80750bba 0x65e3cc801f0f12 0x7cc0308627074d)) (q (w 0x65c030c1d507ca 0x65e04a823d093e 0x24fa0abc1570471 0x57c0124197832e) (w 0x1ebc3d689a70332 0xbdc4af86610e52 0xbd447381fd056a 0x1b3c0938712804b)))) (q (q (q (w 0x2da42a5859302be 0x1d42f882eb0c06 0x15940cb893f004a 0xba43794223803e) (w 0x98403a85f10bba 0x88c13086f10473 0x65c2b2801f004a 0x8f424f8061127e)) (q (w 0x183c0a24061812a 0x25617b895f0f5e 0x65e3d9851f0431 0x2db408382b906f5) (w 0xbd433082eb0c06 0x97412f854e8447 0x1e7c0af81af0446 0x1e643c4865f0f2e))) (q (w 0x177400f87250f26 0x18417a866100ea 0x12542b48b968447 0x1ebc10c89a7004a) (w 0x960fe82f712be 0x206440682390579 0x12c025066e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(3,98967590600839),(5,98967590600843),(6,1581239),(7,657604719695413264),(9,121510666362994),(10,3033037474736217297269997036726999103628779534),(11,8338910223695779127410),(12,517972787932028935),(13,9335038892432046751883),(15,1581242),(17,1121465032799428667),(18,8783050972488727634011603901800495),(19,968376736503873600),(22,1121499123834781831),(23,896319142465953906),(25,869298094323687600),(26,76473745564588281521840304),(28,1117010919316668566),(29,1121499123834839191),(30,9187451431792199934086),(31,75263971167721363864731762),(34,411077715827796721407849408258558233034758),(35,64985334342549956213530671),(36,8338914727845095194738),(37,1116998266543276096),(38,10536927248),(40,986406528108871734),(43,8080520683831348519046),(44,12282019961),(46,3506368),(47,136351724028038),(48,16980066359),(49,16979959863),(50,12618117938602933084182),(51,12618554794363924963350),(52,9187460449436949430387),(53,9298145418030335230108),(54,986405977682436211),(55,1585405621929959504),(58,432),(59,1121502422234423311),(60,777502513860601809037712285722),(67,8080637777418975797363),(68,134702188298408),(69,109412029908202684592807978),(70,1139531114798727325),(71,311),(74,626471411437462094523409063983),(76,1135012671697158205),(78,864791189852258327),(79,9298276030114432434290),(80,109415830320294435230318634),(81,74957865392091442153193527),(82,74837197103240795461637797672142737817596374309683226),(84,104581233963612967367802962),(85,7896071198111819104270),(86,1116994966531817529),(87,1116992771199787031),(88,819734300240240682),(89,35737282355225),(93,1581162),(95,11437373171306787553299),(97,14362787926),(100,14429905043),(104,1139547609688113266),(105,963870386151342219),(106,9298280529867782586483),(107,134704738541683),(108,4464472389545183354897),(109,562985691509088281),(110,8043600134497370824729),(113,1139477232084328504),(115,563016479780904985),(116,139102986281117),(117,5720256057984534972577797919358986),(118,12282208403),(119,1116979029653635192),(122,479174401563849048907387866900732211552335),(125,986390583378493498),(129,14698373267),(130,7083946088905734357014),(131,4362534960),(133,1121520566727778418),(134,138555109376144),(135,37783138171014314575126598),(136,12550840434),(137,428),(138,1139516821147631731),(139,1099002568590942322),(140,7121258461298937946127),(142,4612136414126534795290),(143,118211594109078),(144,58032387354604975325405231),(145,12323406943609860775950),(150,856729468629903905783196508247),(152,472926894779105337),(153,196818420490275),(154,136897050124345),(156,1135024764311699543),(157,91819019944070),(158,94018043199622),(159,98416089710726),(160,76171477031510404481728626),(161,544971292194054161),(162,896345062003707906889892716591),(163,92918531571846),(164,95117554827398),(165,99515601338502),(166,1441218405574606903),(168,139103053766856),(170,136903762043084),(171,139104932782194),(172,14362820694),(174,1139531116342476954),(176,76471457997162163891142791),(177,1630361895557636173),(179,5387097863744825712655),(180,11275657350),(181,986406526230118514),(182,120410953375858),(183,492749472769627472280798683273747084279842),(184,963220717927865925822547918918),(185,1139513522344231051),(189,100617193595030),(191,13423141001),(192,76473561092630749182853276),(193,626472923849588141666990268530),(194,8389353552),(195,539785382701146982605474373711),(196,124252666609747),(197,76473745506026091659526317),(198,1139531665628430507),(200,96723363376737568019644463),(202,940943842255763620476385353773),(203,9298276011418036207666),(206,13355924648407215857675),(208,12765664863547799822362),(209,11544125578),(210,837769589873303595),(211,98967590625448),(212,1837523629656104985),(213,1139516821147680944),(214,1017931725836279922),(215,91277847448042775972798509),(216,386577386038335467288713041540026365878298),(217,307042075775556668590215520290),(218,71946777714161043026866710741497798698),(221,8043744292016040181774),(222,819754100241612915),(223,60150731172209501446521647732468547612),(224,297137347420929252496962289698),(225,98968060436625),(226,309519468155257713130929045551),(227,8043744292020402257967),(228,103367400792108542871592982),(231,23623073880),(234,139104933027954),(237,136352328237113),(239,14228791441),(241,1441218405574451217),(242,1117012564825006160),(243,8080516178031825715357),(245,120410819158130),(247,134704335839346),(249,76473745587089785239273586),(252,972895726676861066),(257,1121515068901130424),(258,837770147146031219),(259,968376734759108743),(261,1121516166265086066),(262,247614909666638251466359636002),(263,208915598712892),(264,102816619585650),(265,12618523306000172900431),(266,76473745587108476802629746),(267,1134992873239355453),(269,193522435743821),(270,111829881547431942942285874),(271,1711436585662906428),(272,8782565638935674197615565276020778),(273,6862729290601049022511),(275,206724829847640),(276,562998336295469085),(277,14020966716625669070901),(279,7084067697090454093866),(282,986406529451376754),(283,7121285479051029528691),(285,259997331082647404038888439814),(290,11806461178467112427545),(293,842273745968218226),(294,475405549297775278065744994329),(295,6715263424403234742288),(298,1135012669683376192),(306,753752),(307,106394770402113085706289210),(310,9335043359741347110937),(311,1135024763506229327),(312,2535583481010959707039811879952426),(315,1135026961186938955),(316,84672462856327),(319,136902151053427),(321,9335043393282626437235),(324,4036603680928788252923396045226849947414233122),(325,103916131229862),(326,1540279456911474758),(328,94908720322759058757402671),(329,1135044009725075571),(330,8120926233),(331,1117014218052878486),(334,9335174015264341958770),(336,2028466289331000243447085521903638),(344,11585118260682304167978),(345,1139547602573566013),(346,203417369485362),(349,30790016974870),(355,842273746773524594),(358,9335151504415446753448),(362,1139534964968824946),(363,138552827674704),(364,14351922699557398528015),(365,282280555386464868729455443995),(368,76473745587108477003858034),(369,123323420671525001649291289),(370,193519885615129),(371,175926223011888),(373,413),(374,1585314902892027921),(375,2268186199260011093222982293004695722995455806136694095878),(376,1017933926738837618),(377,66528238829624),(378,420),(379,416),(380,424),(381,76472896883739457244954738),(382,93696215596118192817561625),(384,1823976541990764550),(385,91283049803713766209626159),(387,136903627808882),(388,307039356319764441765379637276),(389,7895855030277842845712),(390,1824012830304206920),(391,1747451636638908488),(392,15054128499943426261071),(394,247613398103517339262421909510),(396,103375480398456633684475911),(398,1139513522344116371),(399,481935743771099215),(400,117660629655616),(402,409863304178384925),(403,36272091640008665385730100),(404,105561237094464),(405,463919145969901590),(408,58488567363348641406917406917713477657),(409,139102583791803),(410,1139540462124204220),(412,15906463915),(413,124259646742642),(414,299613227610234533879222730786),(415,1824026575273435208),(416,247605841542286926641138581510),(417,1121520566459342962),(418,1837523629790265373),(419,193522435842136),(421,103366643826860),(422,12322906976431189925902),(424,16617195866965004757603847772827697158),(427,120960977617100),(428,864793387331870763),(429,990912328974418034),(430,120960977617035),(431,8338914727844826472562),(433,1585405623944298640),(435,11142189240628413808657),(436,8117553800061971415155),(439,4243215057748501389391),(440,1121530462131118290),(441,1139547059932209267),(442,1441187618846318617),(443,1139477232017219640),(444,9335070435223637811314),(447,58830449360938),(448,1139516821147631786),(449,1558296054712647706),(450,9298023806536744648720),(451,1558296054712647754),(452,6863013036624933077107),(453,11806479223652350386231),(454,1017933926738862194),(455,6863013045421294633075),(457,1396198901304148006),(458,9335174021861613166706),(459,1139531115805499549),(460,20605366676720917908702815054700265506),(465,720976),(468,463918595677175822),(469,123616908072473204153729030),(470,864782945394147392),(472,136904835391622),(474,5906227217),(475,1121520564580032626),(477,12987642871351693992014),(479,7674615729923577430152),(480,9187523502581048852648),(481,282280555275775397087943393298),(482,8043748798918967836787),(484,968390482211733654),(485,6863013036624933150835),(486,9298275986130812846194),(489,990912328974655622),(490,1121502422705283248),(491,8338910223695174844530),(492,1121499123901980838),(493,842273745229897842),(494,1139531664151781490),(495,517972787932479526),(497,3948067152569081389070),(498,1139547610090455154),(499,12323560027517237149743),(503,111833682058645217116422194),(504,7084031659496670978095),(505,196819494412326),(506,819752448624549930),(507,1117012566838837306),(509,9335174019114646044786),(510,37783138184531710594179151),(511,1540279456911474710),(512,753744),(517,1121497470674100253),(519,1585405623943790736),(525,1099002566443196530),(532,1135043458022735930),(533,1139547610761625714),(536,74053569468954403721560179),(537,136351925272634),(541,76473708626048742719709299),(543,139100771664029),(545,11437274089914821189654),(547,14832820437),(563,986406527370879090),(568,2312442300355490579888528234397719),(571,32989308665882),(572,986407080079573106),(574,68727262109756),(575,12322888959833657434129),(576,193522167308361),(577,193522167414871),(578,12765628834750780792858),(579,34760565381070958293868591),(582,2312442301262406305528384630046738),(584,50583642456090),(586,481918149437308975),(587,11806479192865622056977),(590,4362567728),(591,227),(601,4612167953620597448730),(602,968376736503914610),(612,544986136809275417),(616,76473745587105178536190066),(619,1139540460647653546),(620,1121520564311597170),(622,6107562013),(625,12618036865563303231567),(628,517972787932512298),(631,127557107556497),(632,13651572516919297294386),(636,1121499123834757255),(639,1012731670813146649329471389730),(641,7018253522754801600073995938955290),(642,4612208486016304513072),(643,79170810601488),(647,1441187618644942865),(648,463901001410535438),(650,986372986695770134),(657,864754355071877158),(660,1134992874849968189),(661,6863017558368784285811),(663,9150688560678224183411),(664,1139531114798792861),(665,6973707030560253460595),(667,102814740168732),(668,9298140883638609731611),(670,8043748772530420236403),(671,1139547059865100403),(672,1135043461982617780),(674,119857237590104),(675,66527433523256),(677,35737886384145),(678,2398346971951317467174),(681,1441220604597854264),(684,563013731203350588),(685,414381199403401290),(687,8043483057952845250653),(691,414374601393823761),(694,463901001343385614),(696,851280397144834163),(697,517964540790104090),(698,1666451723256750181),(699,8080637759277235257459),(700,8080637785666051260531),(706,76473708738656327737770163),(707,1139547610090717298),(708,8389328925),(710,130872972157190267312922638),(711,76473745587107379573063794),(712,1103481976277581939),(713,1441187618846343197),(714,96723215973965195295293487),(716,9298280537012527595635),(719,64473683330876377718920003313610309666),(720,15089887040847405711394),(721,3449143),(722,6899902032168378056819),(723,986393881913376832),(724,3547451),(728,4362567736),(729,481917599077490714),(732,3186971),(734,1139547609419292786),(735,3514653),(738,12618392649933865500751),(740,3800385095994014294027),(741,121508921319568),(742,481918149437284378),(745,76171477238713925323776114),(746,8120885328),(747,35738154885145),(748,986406526230020210),(749,12323560068200509964302),(750,3547439),(751,66524816007216),(752,968354193495605302),(757,837705268711596087),(758,819714511916679210),(760,3547447),(761,1135026965750415424),(762,517973337956999210),(764,702624768486326300),(766,14020088512500852293692),(768,837732757307605030),(772,35737819283481),(773,264946674421302480245042307089),(774,3547457),(777,981886983817855034),(780,116562393989269),(782,80273610948710),(784,9334894759099545763974),(785,136903694672041),(789,3481935),(790,3514703),(791,819735406262214710),(796,68727262249052),(797,3383639),(798,12766281925968196763674),(800,3514711),(802,3383643),(803,3416411),(804,3514715),(806,1139513522008572042),(809,864776895597092923),(811,3514721),(812,80273610948714),(813,8120893520),(814,136355885326525),(815,102262299713594),(816,3449191),(817,118761685377159),(822,42884913291307),(824,292766414526455825),(825,3481963),(834,139102919409821),(837,981890277923299383),(839,85770027606044),(853,120410617364618),(854,1558361475721683018),(858,7932942225992777425031),(866,842273747645841542),(885,100063276458038),(904,91277847448039477437923375),(911,1139516821147566234),(917,864771402066083904),(920,80273610948686),(924,981864992377716826),(936,1135006073687965820),(939,972895730300936330),(944,35738087718941),(1047,16643833945),(1048,837755299443515453),(1051,4464634531777360658488),(1052,136354006204625),(1055,1504245711217238030),(1058,3481959),(1062,16644751449),(1064,11806461178466844139537),(1066,136903694753961),(1069,118209782169742),(1070,11437526296992653131814),(1074,118211527385238),(1079,777502514082242013876017578031),(1081,963850593868234838),(1090,1134987379708313724),(1092,3481903),(1094,100615448510550),(1101,1117010367546597430),(1103,136351656386614),(1107,869297544769192109),(1113,120409073827982),(1114,8389361752),(1115,14563647580),(1116,102814740168794),(1127,1134992875118403645),(1139,3449203),(1142,4612208486566060294173),(1143,3501372181545292233666771310758920959759302696),(1148,102816283836554),(1152,9335043359741414219832),(1155,11142315338119445266446),(1161,101167352037514),(1164,66497856833793073716871316),(1177,11437445227251558113302),(1180,10335928343),(1181,13208332681418425950255),(1183,46),(1186,76169411027718040785748122),(1199,3416427),(1208,120409074057386),(1209,108202661326189092844003375),(1210,138553096110173),(1211,120409141239978),(1220,1139513521673158810),(1223,118211594215559),(1226,120410617782426),(1228,14161469587),(1231,136352328261805),(1235,105560834596928),(1242,100617260548230),(1243,14161502355),(1249,869297544030929050),(1271,68725584314442),(1272,1441220604597829661),(1273,1558314196654440474),(1274,120409141239986),(1287,1441220608355999797),(1298,117269494144196338226946082),(1300,118761685926023),(1303,118761685926088),(1306,16644776141),(1307,101167352135848),(1328,11544125583),(1330,981886983818403975),(1332,100615380738099),(1333,1139540462862344379),(1335,12322888959833657188366),(1340,995415378779332754),(1351,120960977551547),(1363,79171682967631),(1373,84672462856331),(1384,139104597278925),(1385,1139544860909068498),(1388,119852807888913),(1390,12618090910408166268950),(1393,1139547610493149365),(1406,122105197422654854925770786),(1417,981904030141407378),(1422,777502516148421481818412220463),(1431,6899906535768877908119),(1443,981902926401323098),(1450,9335151499467107565724),(1456,68723839295536),(1459,1135009369000632363),(1462,175926223011896),(1464,6863017558368784269427),(1466,128107534688406),(1467,118210855911559),(1476,6174736449),(1479,203417369329699),(1483,13355929156955920621615),(1496,14362026062),(1504,120406858768467),(1507,138548129792081),(1508,85771571306524),(1514,138546787311687),(1516,101167351849095),(1517,100616790794378),(1519,117660227149882),(1526,139102986395821),(1545,98967590600782),(1546,100060793004071),(1551,117658213883932),(1554,1121530462466654392),(1572,864770297587687439),(1591,1139531116342124698),(1593,108202698242195238399959087),(1597,119852807954519),(1609,108203104088588605979025455),(1615,9298203962626064908460),(1617,1116994970222714923),(1618,648550785088839696),(1621,9335174015264610517173),(1624,136351924822074),(1629,1135043456009175133),(1643,968389380955103382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2545692 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5320fec1270131 0x1e241118851070a 0x1841758603003e 0x177400f8025127e) (w 0x24fc03080750be2 0xae40ee8470804b 0x2db40838243048e 0x1d42f882eb0c06)) (q (w 0x57c0d785eb0433 0x1e243cb879f127e 0x7c39287930f32 0x18403a85dd004a) (w 0x25cc03f823a8447 0x2fc3d185c918e6 0x8f402481950186 0x17c417586a3093e))) (q (q (w 0xbdc4af82f50cc2 0xac40af85dd0e22 0x15b43da80750b52 0x1eb411187af0332) (w 0x9449f8061003e 0x6541f887a6832b 0x24fc111801f0f5e 0x207c17e86f8832b)) (q (w 0x18403a85f11026 0x127c02480c3127e 0x1bda11cc23d004a 0x65411c838b01b6) (w 0x8e611182eb0c06 0x21440a681fd0dad 0xbac3018195103e 0x53649f8061003e)))) (q (q (q (w 0xe2c2ca81271639 0x8f411c814d055e 0x1d42d482eb0c06 0x65449f822300c2) (w 0xd042cf8242829b 0x1f642e4807f05b2 0x8f402480c3017e 0x1d3c2f88025093e)) (q (w 0x7740d7815f1012 0x177411188190e22 0x204c2b6819500ea 0x9649f806116ce) (w 0x1fdc19281270e35 0x1c440f086d7004a 0x177440c8b671026 0x24fc111806100ea))) (q (q (w 0x8c0754025832a 0x289448385b90086 0x125409b81fb047e 0x1d42ee86f30b9a) (w 0x36c35182af041e 0x154c12e825b16c2 0x1fc2021c2eb0c06 0x8c3e540498046)) (q (w 0x534021802480c3 0x960ca893f0446 0xc7c1e1809b0909 0x9e40938a648087) (w 0x7c1ac407f8196 0x2fe0ad82048137 0x39426e81b1039d 0xab43b0859308ae))))) (q (q (q (q (w 0x180c08986570b7e 0x3bc38c80db85d6 0x17c402874b0fea 0x29e406840e580b2) (w 0x12440c40d19626 0x3ae15782708093 0x1782077c1e10b19 0x57422583cf00aa)) (q (w 0x19b43c6414d82a2 0x65616c830e82bb 0x1ba207fc0ff1575 0x1cc20d8c7d704da) (w 0xbea0fdc7390392 0xc41c7417d82fa 0x33c06483c50a7a 0x17f419f8afc83fb))) (q (q (w 0x88e5b08a0f055e 0xcc211cc5a10689 0x8ee5b0855303b2 0xd8a11fc21b05c5) (w 0x97e17582418ca2 0x1f4c36883a10ba9 0x9ac0d9426d902e 0x1a1438085930ec2)) (q (w 0x22c1b5834f0ef2 0x1e040d28b9709be 0x120411187870dd6 0x180c32886a30ce6) (w 0x1dfc3c282eb05f2 0x1dbc390877b0eea 0x88e012801f0ee2 0x1bdc40f80b30475)))) (q (q (q (w 0x20143d9874b0fae 0xf2c09242718f3a 0x1174100831484e7 0x120414a819d02c6) (w 0x269c38287af0b66 0x1ca43d487a30dca 0x7c02e86570f12 0x1bca0b1c2f90ce6)) (q (w 0x8063cc8715048a 0x9160568cb101c5 0xab436c80b3037d 0x16cc2e681f70556) (w 0x37c0b18201048a 0x44065812704f2 0x19cc175860300b2 0xb9a0dfc56505f2))) (q (q (w 0x137c14483530366 0x126c2fa80b306ea 0x204437b88171946 0x20143d9874b0fae) (w 0x7c2b281bf0f3a 0xbe433982eb0c06 0x58c2e68200837f 0x9e404c842901be)) (q (w 0x16400880cb024e 0x9c41758603003e 0x7c02e8657037e 0x241a0b1c2eb0c06) (w 0x1e2462487af017e 0x19c438a40bf803e 0x19c438441bf8da2 0x29a414742018d8e)))))) (q (q (q (q (q (w 0xd9c35c82ad0b26 0x180c0df81990402 0x1d42d485dd05d6 0x1a1405f8433037f) (w 0x16400180cb06c2 0x88c0b180750bba 0xc0c3d940bf8a7e 0x6741d54201803e)) (q (w 0x269c0cb87af0622 0x1ca43d487a30f6a 0xbe4339801f0f12 0x6fc0798272832f) (w 0x4406581970866 0x80402c80bf000a 0x1d432b85dd02c6 0x24fc111801f00ba))) (q (q (w 0x1640968816817f 0x17432481fd02b2 0x176111807f003e 0x1b1a096c01f038d) (w 0x2a9a0a1c6e90286 0x17540968143030e 0x177402e8201082e 0x2fc0fe815900ea)) (q (w 0x2bf202ec93f0446 0xe8419440bf861a 0x241c3d7412d8d86 0x1e24067838f02b6) (w 0x2b42874143803e 0x180c0c841638d82 0x1ec1f1418785d6 0x1b043c887970f32)))) (q (q (q (w 0xbb436141918f1a 0x65e00f87a30dca 0x1ba435b8a6f0de1 0x1bb40e486f0833b) (w 0x190403341bf8dd2 0x6cc24e40678226 0x2e5c14484df06d6 0x8ec3758781034a)) (q (w 0x19cc37080b306ea 0xbac17c86030ca2 0x1dbc00f87710a86 0x1dd402e877b0e42) (w 0xe220e4c93f004a 0xc22111c0ed019e 0xe9424b836d0766 0x9941d18add07fe))) (q (q (w 0x1e343e68bb10d8e 0x65c08986410c06 0x8ee0ac82eb0ca2 0x672138c5070615) (w 0x9c403d83a105ca 0x194408481270476 0x56417c862b05d6 0x88c0768389016a)) (q (w 0x2920cec93f0392 0xe9405c8453008a 0xe8c059837503c2 0x1b1c11d87cb04ca) (w 0x1e343978bb10dd2 0x65c03a85dd0c06 0x15d40ac82eb0ca2 0x1b2a022c2f511ce))))) (q (q (q (q (w 0x296367850706de 0x2e6052807b01dd 0x5643288197008a 0x3cc0fe82eb00ea) (w 0xf2c0ad812501be 0x440658127040a 0x24fc0e480ed033a 0x5bc38a40118212)) (q (w 0x1c2406d87ca808b 0x14aa077c78d0e5e 0x188c2ae8a370466 0xe3c1c883ac8213) (w 0x1e8c06780c90286 0x26642bc4143803e 0x8142d3816f889a 0x50c190852302b6))) (q (q (w 0x1ebc11780a1069e 0x1d42ee801f0136 0x10c204dc2f90ce6 0x197c28640d781ae) (w 0x96c12981f108ee 0x35c56880990b62 0x10341d7844102aa 0x216c018898f01be)) (q (w 0x3241e58389071e 0x724008801f019e 0x35e02e82f511ce 0x13a41b581f70365) (w 0x1d8424d8b97092a 0x1c2432987d302ba 0x7c3c6872f0fa2 0x13a20a1c2f90ce6)))) (q (q (q (w 0x96c1a781070396 0x2b8c07d8b7102de 0x12ec0ad84c3040a 0x197c3cc83170c02) (w 0x56417c88450f2e 0x2dc42998caa81f7 0x1c3c022871282df 0x19cc17586030b26)) (q (w 0x1ff418a404585f2 0xf7c1de83e100fa 0x1f618b84e30752 0x7740ec81f70b41) (w 0x20341a2849d092a 0x1f43fc88310e26 0xe7c1b4834f0632 0x9941d1844f06da))) (q (q (w 0x4cc08986410c56 0x10440ac82f9108a 0x96c084816f02b6 0x50c09980fb008a) (w 0xbe442285430aca 0x1f6203ec1590136 0x204a07dc7090b12 0xcac37882b50662)) (q (w 0x95c12880b503e2 0x2f541ef414384b6 0x17e20b7c8131032 0x16240cec713062e) (w 0x4cc0a1815b02de 0x96c084841101f6 0x12742d881dd03b2 0x35c0ac807d0132))))))) (q (q (q (q (q (q (w 0x21141758651003e 0x26c17a88e705f2 0x174008893f0392 0x104405a806680fb) (w 0x184a06bc10904ae 0x150c12d804517be 0x239c2ba80ef0266 0x56417c884505ea)) (q (w 0x94c0f88290808b 0x19c0ce80b5055a 0x35c208815b0c26 0x35e03a85a90212) (w 0x1142d885650131 0x56407780d704b6 0x26c03e81fd0aea 0x4400f82f511ce))) (q (q (w 0x460e4805d127e 0x74c06c80150cb5 0x78c1d083670552 0x1afc2ca807b03c2) (w 0x16bc30187850ef6 0x49c03a85dd05d6 0x1dd43b7801f0ee2 0x8e200ac93f004a)) (q (w 0x9940ee81d904d6 0x11615687610b62 0x14444d83a3073e 0x24fc3ba877b0e42) (w 0x1dc400a87010f0a 0x44012876f003e 0x1dc406d877880bb 0x1dec390876f003e)))) (q (q (q (w 0x54380805d004a 0x20fc3674015804a 0x6c4093807309c6 0xa3405a8321024a) (w 0x44c315864107fe 0x21340ac801f05f2 0x31bc1a7835b075e 0x3cc008868508da)) (q (w 0x1ee067816a80bb 0x2f6203ec127032d 0x10cc0c383cd04b6 0x112c092812700aa) (w 0x99428a844f016a 0x44079807b02b2 0x194449f807d01da 0x1ec426815905d6))) (q (q (w 0x17400a80f30022 0xa5c51a835680bb 0x54067847902da 0x654055407d8022) (w 0xe741a7845d012e 0x105c2418065051a 0xc84025848101ea 0x1e8c3d987050f5a)) (q (w 0x56400f87290f52 0x44c32082eb0ca2 0x116022868e8097 0x1a64113824501c6) (w 0xab4477406585d6 0x1c642c980b30ec2 0x1943ce86f71946 0x113c0d88133073e))))) (q (q (q (q (w 0x213411382650746 0x1a643018159004a 0x211403a85a905d6 0x1f449f804b05f2) (w 0x196008801500ba 0xe7c09980451975 0xb5c07d822704ca 0x1a640ac884d015a)) (q (w 0x16c417c884505d6 0x24fc025801f0132 0x174008801500ca 0x1fc096404580fa) (w 0x7c3d187b300b2 0x1b42025c015008a 0x7bc12d81450a1e 0x59401c825704b2))) (q (q (w 0x58c16a8059000e 0x24fc074849f0402 0x1774175860307ba 0x4c17c867300ea) (w 0x33c0258011008a 0x97a003c127002a 0x1e0228007024e 0xe603f80e507ed)) (q (w 0x2a402c8a6516ed 0x1044204840d075e 0x44c32480390a8a 0x1140258007019e) (w 0x5940444007802a 0x6440748913028a 0x1fc227825b04da 0x16424183770006)))) (q (q (q (w 0xbe433982eb0ca2 0x127c1eb804b02b2 0x54022893f01da 0x39202ec0070022) (w 0x1743ce820100fe 0x1d42ee8045127e 0x90202ec04b002a 0x17413380e500fe)) (q (w 0x541758651008a 0x24fa02ec04b000e 0xe42a284170402 0x1d42ee804500ba) (w 0x12c0038159002a 0x560f0860a800f 0x1b041aa84550acd 0xe63c887990f3e))) (q (q (w 0x206436b8bc70029 0x14e403c40158fee 0x1e1a022c01f0132 0x69424f80eb0306) (w 0x1dec3b7801f0ee2 0x44003893f004a 0x10ac11881f28097 0x1e1c270849907ca)) (q (w 0x1c01185ed06fe 0x1dbc00f87710022 0x943ba878106aa 0x2db415981ce80bb) (w 0x24fc0d2805c80cb 0x12e012804b0ef2 0xab403a81b50ec1 0x1dc4008893f034a)))))) (q (q (q (q (q (w 0x1c043bd876f003e 0x562025c0250096 0x3cc361807b08fe 0x443d687a3024e) (w 0x335a02ec01f0096 0xfe067816d007e 0x5440e184110069 0x75417083e5012a)) (q (w 0x77c02e84d90f12 0xfc0ac847f0d86 0xbe431587a3127e 0x127c085801f0f5a) (w 0xd600380110096 0x10542098225064d 0x21bc2c4821b043e 0xd43da82550132))) (q (q (w 0x16a4315805d0e0a 0x1d417c86510d46 0x24fc3d1854305d6 0x127c01f8159003e) (w 0xd600880070096 0x24fc01a81210f4d 0x7c3c487a30f5e 0x2e245e084e2806b)) (q (w 0x5643c68bdf0f2e 0x134202ec1130c82 0x1364236821504f6 0x1f640ae80ea80f3) (w 0x17449f80250f9a 0xfc0798079006a 0x44003804b093e 0x83c65280ea80f7)))) (q (q (q (w 0x49c13782af092e 0x1a8c301893f004a 0x1e401a805d05d6 0x12c24f803f01e6) (w 0x1e603d8011000e 0xb842c3844100b9 0x12c24f803f006a 0x17603c8011000e)) (q (w 0x5d40ec822b0419 0x127423185890436 0x17404c879f0b62 0x1c943c9878d0e06) (w 0x56449f8035003e 0x1944301849f007e 0x4402582eb0d46 0x99202ec079000e))) (q (q (w 0xfec12d8593183e 0xfc01a82e1089e 0x12c1758603093e 0x17403c80070022) (w 0x20245b38220807f 0x1ee01a8011004a 0x3ac0cc840b0e29 0x96c0ec807b041e)) (q (w 0xfc04c85b1093a 0x1d4351807900ba 0xd4012801f05d6 0xfe0038011127e) (w 0xe202ec0610fb1 0x1c01f8157024e 0x64201cc78d0022 0xfc01c8159024e))))) (q (q (q (q (w 0x1b2c01186d68073 0x12402e819906ce 0xfc01a8157024e 0x4449f80750bba) (w 0x3442c34023800e 0xd4093801480c3 0x83c0754015807e 0x5417586a3055e)) (q (w 0x184024805d0332 0x9424f80390046 0x44003803f006a 0x56025893f01da) (w 0x1e7c2d8813508f9 0xd400387910c26 0x7c00a8099007e 0x8c0ab8bde8047))) (q (q (w 0x1c00a803f0c26 0xcec2c740238022 0x55c0ea8181093e 0x1c008820b003e) (w 0x83c0e240398096 0xe404c80450092 0x1d435185a90046 0x7c00a893f05d6)) (q (w 0xd40038011004a 0x461438007807e 0x11b463783390b09 0x3dc16983970a62) (w 0x8240034015800e 0x8e1618006803f 0x1a012c2cb000d 0x3f400340358202)))) (q (q (q (w 0xfe14d80068073 0x1a022c299000d 0x3e4003404981e2 0x17615180068097) (w 0x1a030c29f000d 0xa94003407985a6 0x1f6108800680f7 0x1a03fc2c9000d)) (q (w 0x67c0034089858a 0x25e1688006812b 0x1a04cc2cf000d 0x229c003409b9172) (w 0x2ae16380068153 0x1a056c9b7000d 0xde400340d19166 0x3661ca800681af))) (q (q (w 0x1a06dca6b000d 0x8dc00340e3876e 0x3a638f800681cb 0x1a075c64d000d) (w 0x6ac00340ed92ee 0x3c64e1800681df 0x1a046c08d000d 0xe0400340f38836)) (q (w 0x21e043800681eb 0x1a07bc621000d 0x81c00340f98a6e 0x3f64a2800681f7) (w 0x1a080c8f9000d 0x2a3c003410983ce 0x48635a80068217 0x1a096c31d000d)))))))) (q (q (q (q (q (q (q (w 0x135c003413582e6 0x51621f80068287 0x1a0a8c34b000d 0x44400341038206) (w 0x56627c80068223 0x1a0aec3d9000d 0x92c003403b8076 0x5be2d2800682c7)) (q (w 0x1a0b9c9f5000d 0xbc003417587b6 0x6061668006805f 0x1a0c1c1ad000d) (w 0x5c003418797da 0x6461998006802f 0x1a08ac115000d 0x9c0034195896a))) (q (q (w 0x65e4b88006804f 0x1a02bc057000d 0xb400341998d8a 0x6765978006805b) (w 0x1a0cfc989000d 0x6c003416182c2 0x6e008848c800f 0x632008c0110431)) (q (w 0x1e603c868508da 0xd7c1c685d30281 0xcec1ae414182da 0x45c0b681410a82) (w 0x22c3ba4141871a 0x18e20c6c77f0ef2 0x20d2c4a9094e 0x9b43f1400183fe)))) (q (q (q (w 0x6b622b85728357 0x1cc20d8c4570909 0x37c07c809b0966 0x1c2a07cc04b0072) (w 0x1f8c3ed87c90362 0x1f2c0d687088367 0x1e603c808c835b 0x1e8a06ec41901b9)) (q (w 0x7ec30e41b58376 0x6fe06e81be8377 0x37c04d855f0341 0x68602580390092) (w 0x4240128099034d 0x2660d08872804b 0x6f2050c0a10f5d 0x1e02019c5710066))) (q (q (w 0x12cc3da418d831a 0x1ebc3d187a70e0a 0x32c0dd888c8343 0x97412141bb816a) (w 0x64c0e041c383ea 0x5de288856d02ee 0x742030c08900c1 0xf520e0c2f91112)) (q (w 0x13dc0a140238046 0x29c01f81bd0066 0xe641ef403f822a 0x41c0bc82ee814f) (w 0x239c00c81cd0bbe 0x64c17a86611926 0x17c40af81c3014e 0x74180401980ea))))) (q (q (q (q (w 0x98c42e824703fe 0x640e98afd02ee 0x1d42f885dd0386 0x324c19680a70336) (w 0x57c1ef82f50cc2 0xcc03081a68033 0x63c0e081d70046 0x23200ec10301ca)) (q (w 0xcc427f4015802a 0x18611f81d903ba 0x1aac226805b00f5 0x5a40a78598811b) (w 0x207a0a1c15d0762 0x1b20a7c7f5068e 0x4f40b74169812a 0x34e04080d282ef))) (q (q (w 0x54c0d1417981ee 0x54e080816f037a 0x17609e813f00b9 0xf020c9c18f02dd) (w 0x66e04881ed09f6 0x35603c846b01a9 0x35409781df0335 0x49420283c7007a)) (q (w 0x14c2bc844d0216 0x5bc0bb805b009e 0x1874023853c807b 0x6a2023c5e10e56) (w 0x1b94124831b0002 0x1eb44d3815f1276 0x1d417a85f10cc2 0x1ea43b887a30f4e)))) (q (q (q (w 0xa8437840018e52 0x66e3fc873f0fde 0x6a660a84430dd1 0x1a2c130808b0de5) (w 0x6a40cd815f048e 0x257c03a85f1031a 0x40c9808b85ee 0x11c29e80b50082)) (q (w 0x1b42000c03d127e 0x78436386cf090e 0x1ba020c18d0162 0x37437486b70742) (w 0x71c0c98040808f 0xbdc4af817701a6 0x24fc01e80010186 0x31c056811e8003))) (q (q (w 0x1060818000807b 0xee422a8351070d 0x1be4060839f06de 0x1b8437486f10dda) (w 0x3740df806f0db6 0x44c32b86490c82 0x1bc424386f280df 0x30606e80ad8dc2)) (q (w 0x30c17a88e709e2 0x7c4075806e823f 0xbd44738575023e 0x24c01e80c30082) (w 0x649f80010012 0x99444f8933105d 0x76c03a85f1016a 0x14c0858125089e)))))) (q (q (q (q (q (w 0x24fc0b7817700b6 0x49405a808a8083 0x5dc0c780530142 0xbdc4af893f02de) (w 0x1ba2000c0010082 0x30c08180dd015a 0x649f8001007a 0xf6002800302a5)) (q (w 0x2dd428040018002 0x5340bd857b10ca 0x8f4067885b07a6 0x16428a87e68083) (w 0x65c05a803b109a 0x21c0368059824a 0x15c00380970082 0x4ba003c10301ee))) (q (q (w 0x1e400380cb04f2 0x172c08540078002 0x178407f805500ae 0x40c11e80cf10b6) (w 0x21c02d80588083 0x40c02085770af2 0x9448c81088083 0x960ac802d01aa)) (q (w 0x267c5ba817b193d 0x28d441c842d050a 0x2f640978619004a 0x4940fc83c7003e) (w 0x9e435585770202 0x1c02080030196 0x14f2003c0010206 0x29c3f04025819e)))) (q (q (q (w 0x19c0c787330fc6 0x239c2ba80b5033a 0x1512020c15b05ea 0x4940408053028a) (w 0x9ec208815d0082 0x17c09a85650c46 0x24fc09680f7004a 0x67c0db818a8083)) (q (w 0x14e016815d012e 0x1b3c365821d0d91 0x239c27881ab0742 0x48c1cd805305ea) (w 0xbd431688e709e2 0xac01483c50226 0x40409281f100e6 0x10400180cb04f2))) (q (q (w 0x3240124003825a 0x1ea012c001000e 0xec0dd800b012a 0xee0898641018a) (w 0x13c405c854b0d91 0x7c40cc808107de 0x239c01d89b5024a 0x9d413d807505ea)) (q (w 0xc49f814304b6 0x17c0128001000e 0x29436440258002 0x96c08381e10d8e) (w 0xf1412f815d036a 0x494039802b0052 0x9400280cb04f2 0x24fc00080070006))))) (q (q (q (q (w 0x192424286588003 0x26c398855f0226 0x12c024803901be 0x4743864003806a) (w 0x1e9c28187ae800b 0x126c00c40078f46 0x1bbc37986f10db6 0xa0c2238b548033)) (q (w 0x175c15381510b22 0x662b280630032 0x1c043bc81b10f01 0x12c00c40258eea) (w 0x44c3248025000e 0x6606f80350092 0x239c5c784910009 0x28a2002c1a505ea))) (q (q (w 0x9942088005075e 0xc00c89750c7a 0x1240898649000e 0x6b2001c0df006a) (w 0x24fc00180c30182 0x401a804901be 0x13b419a818a8007 0xa5c2c04005805a)) (q (w 0x7c022852f0876 0xd41e2803104b2 0x12c11e80390bc2 0x7a40974007819e) (w 0x124003802d000a 0x96402283230242 0x178401a83c50062 0x33c025823d0072)))) (q (q (q (w 0x12144f8870c800b 0x183410b88cf0c7a 0x44c03a85b10c92 0x96c00289750342) (w 0xe406f85e10242 0x401a804b0092 0x262002c003047a 0x1e01a804b0072)) (q (w 0x73c0d9857318f5 0x6608986570c92 0x20c01b81ed0121 0x7941cd84890a8a) (w 0x1c408986490366 0xb40d1816106e6 0x642278975030e 0x140898649000e))) (q (q (w 0x12401c80df0006 0x4e2000c001006a 0x30c0c881290256 0xfd2002c00d0007) (w 0x3a4019818f0256 0x1e006893f022a 0x5dc04a8077034d 0x3449f80e5003a)) (q (w 0x3c1a68b468033 0x8a007c73102ce 0x2540d380b103ae 0x28ba00ec00d031e) (w 0x46403485db116e 0x3c4005827d0046 0x3c0948975003a 0xa4c13f80190a7a))))))) (q (q (q (q (q (q (w 0x1c089862d0176 0x2e49f80010256 0x44c32b8129081d 0x1c095800b0002) (w 0x4ac04240078002 0x1c00480c7024a 0x5a40bb40078002 0x5da004c00d01ca)) (q (w 0x24023800d01a6 0x30c17586510322 0x26000800d000e 0x24c081857500dd) (w 0x30c17a88e70012 0x400680070322 0x1e000800d007a 0x3d43a880f90175))) (q (q (w 0x4f40a3814b0292 0x12c01c8001027e 0x3401f4009800e 0x93c2488ad88017) (w 0xf142048313075e 0x18f445a84010822 0x1924095800b12ea 0x3449f80cd0226)) (q (w 0x12c02480df0002 0x260048007006a 0x25d42b980dd0dd9 0x12400481910186) (w 0x3400380df006a 0x3e444240018002 0x1e02580390cb2 0x263fc80611025)))) (q (q (q (w 0x1dec37080610f0d 0x30940c082148017 0xe4a007c1d5053a 0xd4178816b03e2) (w 0x107c21180428033 0x643d385f308aa 0x192432b85f10436 0x1eb40af811300ea)) (q (w 0x1ebc0ab87b5093e 0x24fc3d187a90002 0x9343d9401987f2 0x24fc000801903b6) (w 0x1e8a00cc7710dca 0x30c20c809d020a 0x4ba00cc6e50032 0x1d5c2ab815509de))) (q (q (w 0x5d4017802d01f6 0x33c01380ab04a6 0x400c807d032a 0x65c5ed8162803b) (w 0x7e000807d006a 0x5c05a803502c5 0x10643d6849f0656 0x1e8c000801d0f4a)) (q (w 0x27a00ec0190dca 0x94c0b2849f05f6 0x1f406780270156 0xc3c19081708047) (w 0x12041ce845708ba 0x49c38285d504ca 0xed432086570d86 0x109401187a50226))))) (q (q (q (q (w 0x1e8c3d4801d0f66 0x6600080190dca 0x16c035811b01d9 0x8d41ad85d9132a) (w 0x14a200ec03502da 0xfcc00d4023809a 0x91c12180b7026e 0x175c0ec802302be)) (q (w 0x984304854b0166 0x1d42f88001127e 0xb6a00dc2f50cc2 0xd1c4f789f3073e) (w 0x1bb410d8355030a 0x6c37786f90de6 0xbac08986510c92 0xdc2011c3f90002))) (q (q (w 0x104428e86450d5a 0x27c411488ed0c06 0x2fc282402588aa 0x1574101851d06ca) (w 0x9e208841f0846 0x9c2ad81890ab1 0xafc012825b04d2 0x159c35f81270e02)) (q (w 0x1e1c3bc835508aa 0x1c843bd87810dc2 0x7424f893f0046 0x960008157060e) (w 0x94374801b0ee9 0x192012c00102ae 0x190c31d860d0ca2 0xebc2de84110b8a)))) (q (q (q (w 0x3c2c3825b0502 0x4dc004400f8186 0xaec19586030ca2 0x2f413082eb0c12) (w 0x4c400840098832 0x12fc10d81af0826 0x195c2ee8661021e 0x1d417a831702be)) (q (w 0x1be437986f10226 0x400486ef0db6 0x10641fe4009927e 0x1dec370877f0f0e) (w 0x44424f800f0012 0x400c80250186 0x2f404781a8801f 0x24fc00786e90eea))) (q (q (w 0x3e00c80250186 0xd407684670bb1 0xaec05a83c88023 0x54427581f103de) (w 0x18c16a85830b02 0x6c37440258002 0x4c24f80250046 0x42d882a70022)) (q (w 0x2c21289008037 0x1c843ba86e10f0a 0x194430181070036 0xa9c008801305d6) (w 0x64000893f0b62 0x204a005c00f03b6 0x15ac1168133067a 0x7641dd836d07d2)))))) (q (q (q (q (q (w 0x175417985470906 0x19440a785b1020e 0x24fc17a866105d6 0x4bc06981a28037) (w 0x18c2d882a701da 0x76c0058035002a 0x1f5a011c019001e 0x8c00487d10146)) (q (w 0x3c06181db0032 0x84c56940098016 0x180c28e844f0c76 0x8e5b688370992) (w 0x77c0688021077d 0x4bc31780d302f2 0x35c01182a701da 0x39c24f8787002a))) (q (q (w 0x243ba86e10f0a 0x6400080350206 0x3c42680c303b6 0xddc05740098016) (w 0xa9c0a881f10576 0x5600d80630b62 0x543c283770035 0x2c061884d0012)) (q (w 0x2600c800f03b6 0x2ac129849f02f9 0x4004807d019e 0x16c32e844a8017) (w 0xd400f819702e6 0x127c079801701b2 0x4004807d0016 0x27c2aa87568017)))) (q (q (q (w 0x4ec24f802f01e6 0x40405582530096 0x403e8195019e 0x56c0eb854c801f) (w 0xdf4145817f0122 0x11ec09780fd060a 0xa9c0f5810b0236 0x6e402d8a61009e)) (q (w 0x65c0b9808d031e 0x403e8035003e 0x64004800b127e 0x5424f8016802b) (w 0x4004800b001e 0x96c05481508013 0x2e124824703e2 0xf9a002c0050011))) (q (q (w 0x2d52007c7d904ee 0xd0c03f81d5022e 0x5e000801c802b 0x12cc20f80e10785) (w 0xe7436586b7063e 0x24e200cc32f0742 0x254005805d0cc6 0x3054609808901e2)) (q (w 0x3c5e481a50032 0x18ac20888550256 0xbe420082650b46 0x38c05d800d05ea) (w 0x5c4ba818307f2 0x4a424f80150686 0x2e49f80010012 0x69400c83830f95))))) (q (q (q (w 0x28a431e8bc9075e 0x1c32384110256 0xfe417b840104ca 0x25d405d800b01be) (w 0x127c00a8343002e 0xc00080090252 0x502001c009001a 0x34000801100fe)) (q (w 0x13dc12d80ee800f 0x2e03f80db004a 0x4c005812b0219 0x127c0048129000e) (w 0xe00280010006 0x1afc3ba83550acd 0x1de422b893f0256 0x4094870100a2))) (q (w 0xc00480bb001a 0x1e1c20c85888003 0x1b8400081910186 0x3409480030e02) (w 0x12 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h48 h55 h56 h59 h61 h76 h79 h80 h95 h97 h111 h112 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2545692 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4147,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1254,(R Z2195 u59 59),Z3613⟩,⟨(R u79 Z328 79),(R Z1441 u76 76),(R u63 (R u48 Z2390 48) 63),Z3823⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1669 1) 34),(R (R u120 Z2911 120) u128 128),Z3944⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),(R (R Z3226 u125 125) u128 128),(R Z4045 u117 117)⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1290 18),(R u48 Z2240 48),Z3654⟩,⟨(R u65 Z443 65),(R (R Z1497 u95 95) u125 125),Z2541,Z3868⟩,⟨(R u80 (R u79 Z752 79) 80),Z1769,Z2968,Z3983⟩,⟨(R (R Z1071 u87 87) u117 117),(R u48 Z2020 48),Z3328,Z4065⟩⟩,⟨⟨Z194,Z1349,Z2309,Z3722⟩,⟨Z532,Z1525,(R (R Z2620 u55 55) u59 59),Z3902⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),Z3017,(R Z4006 u115 115)⟩,⟨(R u82 Z1114 82),Z2086,Z3458,(R Z4093 u117 117)⟩⟩,⟨⟨Z249,Z1400,(R u48 Z2344 48),Z3787⟩,⟨Z625,Z1547,Z2753,(R Z3923 u76 76)⟩,⟨Z936,(R (R (R Z1901 u97 97) u103 103) u117 117),(R (R Z3122 u123 123) u128 128),(R Z4026 u87 87)⟩,⟨Z1190,(R u34 Z2122 34),Z3553,(R Z4118 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4151,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1262,(R (R Z2219 u111 111) u123 123),Z3617⟩,⟨(R Z374 u16 16),Z1452,(R u48 Z2446 48),Z3837⟩,⟨Z671,(R u98 Z1737 98),(R (R Z2934 u59 59) u61 61),(R Z3949 u103 103)⟩,⟨(R u82 Z1011 82),Z1955,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4050⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1302 18),Z2257,Z3683⟩,⟨(R u65 Z450 65),Z1501,(R u34 (R u18 Z2561 18) 34),Z3880⟩,⟨(R u80 (R u79 Z806 79) 80),(R u34 Z1800 34),Z2991,Z3987⟩,⟨(R u18 Z1081 18),(R u120 Z2053 120),Z3339,Z4071⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1367 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3739⟩,⟨Z554,Z1530,(R Z2670 u56 56),Z3907⟩,⟨(R u82 Z902 82),(R u98 Z1840 98),(R Z3092 u59 59),Z4012⟩,⟨Z1126,Z2093,Z3493,(R Z4103 u103 103)⟩⟩,⟨⟨Z281,Z1406,Z2363,Z3799⟩,⟨Z638,Z1617,(R Z2779 u56 56),(R (R Z3928 u76 76) u103 103)⟩,⟨(R (R Z966 u87 87) u115 115),(R u34 Z1910 34),Z3195,(R Z4031 u87 87)⟩,⟨(R u120 Z1224 120),(R u34 Z2134 34),Z3574,Z4123⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4156 u115 115),Z88,Z88⟩,Z1274,Z2223,Z3632⟩,⟨Z402,(R (R Z1470 u31 31) u61 61),(R u48 (R Z2458 u16 16) 48),Z3847⟩,⟨(R Z692 u16 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2959 u123 123) u125 125),Z3954⟩,⟨Z1025,Z1971,(R u63 (R u48 Z3270 48) 63),Z4055⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1319 82),Z2281,Z3690⟩,⟨(R (R Z507 u66 66) u76 76),Z1507,(R u98 (R u82 Z2587 82) 98),Z3884⟩,⟨Z830,(R u34 Z1811 34),Z2997,(R Z3994 u103 103)⟩,⟨(R u18 Z1088 18),Z2065,Z3397,Z4076⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1389 u95 95) u123 123),(R u48 Z2330 48),Z3758⟩,⟨Z558,Z1535,Z2693,(R Z3913 u117 117)⟩,⟨(R u82 Z909 82),Z1854,Z3111,Z4016⟩,⟨(R (R Z1153 u31 31) u55 55),Z2106,Z3503,(R (R Z4108 u103 103) u115 115)⟩⟩,⟨⟨(R Z298 u66 66),Z1413,Z2375,Z3805⟩,⟨(R u79 Z647 79),(R (R Z1631 u16 16) u31 31),(R Z2804 u117 117),(R (R Z3934 u76 76) u115 115)⟩,⟨(R u18 Z973 18),(R u34 Z1918 34),(R Z3200 u61 61),Z4035⟩,⟨Z1235,(R u98 Z2154 98),Z3579,(R Z4128 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4161 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1283,(R u48 Z2230 48),Z3639⟩,⟨(R u1 Z423 1),Z1479,Z2488,Z3858⟩,⟨(R u80 Z701 80),Z1764,(R Z2963 u125 125),Z3959⟩,⟨Z1038,(R Z1984 u55 55),Z3318,(R Z4060 u117 117)⟩⟩,⟨⟨Z174,(R u82 Z1332 82),(R Z2299 u61 61),Z3706⟩,⟨Z516,Z1513,Z2610,Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),Z1824,Z3010,Z3998⟩,⟨(R u82 Z1107 82),Z2076,Z3441,Z4081⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1393 u95 95) u123 123),Z2339,Z3763⟩,⟨Z585,Z1541,(R (R Z2721 u55 55) u61 61),(R Z3918 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1868,(R (R Z3118 u123 123) u128 128),(R Z4020 u87 87)⟩,⟨Z1184,(R Z2114 u97 97),Z3540,(R Z4113 u103 103)⟩⟩,⟨⟨Z307,Z1427,(R Z2379 u112 112),Z3810⟩,⟨(R u79 Z656 79),(R (R Z1654 u95 95) u128 128),(R u120 (R u119 Z2891 119) 120),(R Z3939 u76 76)⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z3222,Z4040⟩,⟨Z1245,Z2170,Z3594,(R Z4141 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4148,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1256,(R Z2196 u59 59),Z3614⟩,⟨(R u79 Z331 79),(R Z1444 u76 76),(R u63 Z2394 63),Z3830⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),Z2912,Z3945⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R (R Z3227 u125 125) u128 128),Z4047⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1293 18),(R u48 Z2241 48),Z3665⟩,⟨(R u65 Z446 65),(R Z1498 u125 125),(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨(R u80 (R u79 Z755 79) 80),Z1781,Z2969,Z3984⟩,⟨(R (R Z1072 u87 87) u117 117),(R u48 Z2026 48),Z3333,(R Z4067 u103 103)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1363 u31 31) u59 59),Z2311,Z3724⟩,⟨(R Z534 u15 15),Z1527,Z2647,Z3903⟩,⟨(R u18 Z894 18),(R u98 Z1836 98),Z3071,(R Z4007 u117 117)⟩,⟨(R u82 Z1115 82),Z2088,Z3488,Z4097⟩⟩,⟨⟨Z261,Z1401,(R u48 Z2345 48),Z3789⟩,⟨Z626,Z1551,Z2761,(R Z3924 u76 76)⟩,⟨Z938,(R (R (R Z1904 u97 97) u103 103) u117 117),(R Z3123 u128 128),(R Z4027 u87 87)⟩,⟨Z1199,(R u34 Z2125 34),Z3559,(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4152,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1265,(R Z2220 u123 123),Z3618⟩,⟨(R Z377 u16 16),Z1455,(R u48 Z2449 48),Z3839⟩,⟨Z678,(R u98 Z1739 98),(R (R Z2935 u59 59) u61 61),Z3950⟩,⟨(R u82 Z1012 82),Z1959,(R u63 Z3265 63),Z4051⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1303 18),(R (R Z2271 u76 76) u112 112),Z3684⟩,⟨(R u65 Z452 65),Z1502,(R u98 (R u82 Z2577 82) 98),Z3881⟩,⟨(R u80 (R u79 Z811 79) 80),(R u34 Z1801 34),Z2992,Z3988⟩,⟨(R u18 Z1082 18),(R u120 Z2056 120),Z3341,Z4072⟩⟩,⟨⟨(R u1 Z212 1),Z1370,(R (R Z2326 u111 111) u125 125),Z3741⟩,⟨(R u79 Z555 79),Z1532,(R Z2673 u56 56),Z3908⟩,⟨(R u82 Z903 82),(R u98 Z1841 98),(R Z3093 u59 59),Z4013⟩,⟨Z1130,Z2096,Z3495,(R Z4104 u103 103)⟩⟩,⟨⟨Z288,Z1407,Z2364,Z3800⟩,⟨(R Z640 u15 15),(R Z1628 u31 31),(R u120 Z2793 120),(R Z3929 u76 76)⟩,⟨(R (R Z969 u87 87) u115 115),(R u34 Z1911 34),Z3196,(R Z4032 u87 87)⟩,⟨(R u120 Z1226 120),(R u98 Z2145 98),Z3575,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4157 u115 115),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1277,(R u48 Z2224 48),Z3633⟩,⟨Z406,(R (R Z1471 u31 31) u61 61),(R u48 (R Z2459 u16 16) 48),Z3848⟩,⟨(R Z693 u16 16),Z1746,(R (R Z2960 u123 123) u125 125),(R Z3955 u115 115)⟩,⟨Z1027,(R Z1979 u55 55),(R u63 Z3271 63),Z4057⟩⟩,⟨⟨Z139,(R u82 Z1323 82),Z2283,Z3697⟩,⟨(R (R Z509 u66 66) u76 76),Z1509,Z2597,Z3885⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),Z2998,Z3995⟩,⟨(R u18 Z1089 18),Z2067,Z3422,Z4077⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1390 u95 95) u123 123),(R u48 Z2331 48),Z3759⟩,⟨(R Z562 u76 76),Z1536,(R Z2697 u115 115),Z3915⟩,⟨(R u82 Z910 82),Z1855,Z3112,(R Z4017 u87 87)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2109,Z3536,(R (R Z4109 u103 103) u117 117)⟩⟩,⟨⟨Z300,Z1421,(R Z2376 u112 112),Z3806⟩,⟨(R u79 Z648 79),(R u80 Z1644 80),(R u120 (R u119 Z2886 119) 120),(R (R Z3935 u76 76) u117 117)⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R Z3201 u61 61),Z4036⟩,⟨Z1236,(R u98 Z2157 98),Z3589,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4165,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1285,Z2233,Z3641⟩,⟨(R u1 Z424 1),Z1490,Z2499,Z3860⟩,⟨(R u80 Z713 80),Z1765,(R (R Z2964 u123 123) u125 125),Z3960⟩,⟨Z1039,Z2011,Z3324,Z4062⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1337,(R Z2300 u61 61),Z3716⟩,⟨Z520,Z1514,(R (R Z2615 u55 55) u59 59),Z3899⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z3013,Z4002⟩,⟨(R u82 Z1108 82),Z2077,Z3447,Z4083⟩⟩,⟨⟨(R u65 Z239 65),Z1394,(R u48 Z2341 48),Z3764⟩,⟨(R Z588 u16 16),Z1542,(R (R Z2722 u55 55) u61 61),(R Z3920 u76 76)⟩,⟨Z917,Z1877,(R (R Z3119 u123 123) u128 128),(R (R Z4022 u87 87) u103 103)⟩,⟨Z1185,(R Z2115 u97 97),Z3542,Z4114⟩⟩,⟨⟨Z310,Z1429,(R Z2381 u112 112),Z3813⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1663 1) 34),(R u120 (R u119 Z2892 119) 120),Z3941⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z3223,Z4042⟩,⟨Z1247,Z2185,Z3595,(R Z4142 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4149,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1259,Z2200,Z3615⟩,⟨(R (R Z349 u87 87) u103 103),(R Z1446 u76 76),(R u63 Z2396 63),Z3833⟩,⟨Z664,(R u98 Z1735 98),Z2920,Z3946⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),(R Z3228 u125 125),Z4048⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1297 18),(R u48 Z2242 48),Z3680⟩,⟨(R u65 Z447 65),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R Z1795 u97 97) u103 103) u115 115),Z2989,Z3985⟩,⟨(R (R Z1075 u87 87) u117 117),(R u48 Z2029 48),Z3335,Z4068⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3733⟩,⟨(R u79 Z550 79),Z1528,Z2655,Z3904⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),Z3087,(R Z4008 u117 117)⟩,⟨(R u82 Z1119 82),Z2089,Z3489,Z4099⟩⟩,⟨⟨Z275,Z1402,Z2354,Z3791⟩,⟨Z628,Z1552,Z2762,(R Z3925 u76 76)⟩,⟨Z951,Z1905,Z3177,(R (R Z4028 u87 87) u115 115)⟩,⟨(R Z1208 u56 56),(R u34 Z2131 34),Z3561,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4153 u115 115) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1268,(R (R Z2221 u111 111) u123 123),Z3619⟩,⟨(R Z378 u16 16),Z1464,(R u48 Z2456 48),Z3840⟩,⟨Z681,(R u98 Z1740 98),(R (R Z2938 u59 59) u61 61),Z3951⟩,⟨Z1021,Z1962,(R u63 (R u48 Z3267 48) 63),(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1306 18),(R (R Z2275 u76 76) u112 112),Z3686⟩,⟨Z460,Z1503,(R u98 (R u82 Z2583 82) 98),Z3882⟩,⟨(R u80 Z817 80),(R u34 Z1802 34),Z2994,Z3991⟩,⟨(R u18 Z1083 18),(R (R Z2059 u103 103) u112 112),Z3357,(R Z4073 u115 115)⟩⟩,⟨⟨(R u65 Z221 65),Z1381,(R (R Z2328 u111 111) u125 125),Z3745⟩,⟨(R u79 Z556 79),Z1533,(R u120 Z2690 120),Z3911⟩,⟨(R u82 Z906 82),Z1850,(R Z3094 u59 59),Z4014⟩,⟨Z1132,Z2102,Z3496,(R Z4106 u103 103)⟩⟩,⟨⟨Z289,Z1411,Z2365,Z3801⟩,⟨(R u79 Z645 79),(R (R Z1629 u16 16) u31 31),(R u120 Z2794 120),(R Z3930 u76 76)⟩,⟨Z970,(R u34 Z1916 34),(R Z3198 u61 61),(R Z4033 u87 87)⟩,⟨(R u120 Z1227 120),(R u98 Z2148 98),Z3577,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4159 u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1280,(R u48 Z2228 48),Z3635⟩,⟨(R u1 Z420 1),(R (R Z1473 u31 31) u61 61),(R u48 (R Z2460 u16 16) 48),Z3849⟩,⟨(R Z694 u16 16),Z1752,(R (R Z2961 u123 123) u125 125),(R Z3956 u117 117)⟩,⟨Z1032,(R Z1982 u55 55),(R u63 (R u48 Z3274 48) 63),Z4058⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1325 82),Z2285,Z3703⟩,⟨Z512,Z1510,Z2598,Z3886⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1814 34),Z3003,Z3996⟩,⟨(R u18 Z1094 18),Z2070,Z3434,Z4078⟩⟩,⟨⟨(R u65 Z233 65),(R Z1391 u123 123),(R u48 Z2332 48),Z3760⟩,⟨Z568,Z1539,Z2706,Z3916⟩,⟨(R u82 Z912 82),Z1866,Z3113,(R Z4018 u87 87)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2111 u97 97),Z3538,(R Z4111 u103 103)⟩⟩,⟨⟨Z303,Z1424,(R Z2377 u112 112),Z3808⟩,⟨Z653,(R u80 Z1646 80),(R u120 (R u119 Z2888 119) 120),(R Z3937 u76 76)⟩,⟨(R u18 Z981 18),(R u34 Z1923 34),Z3220,(R Z4038 u103 103)⟩,⟨Z1239,(R u98 Z2160 98),Z3591,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4166,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1286,(R u48 Z2235 48),Z3642⟩,⟨(R u1 Z426 1),(R (R Z1495 u95 95) u125 125),Z2513,Z3861⟩,⟨Z722,Z1766,Z2965,(R Z3981 u87 87)⟩,⟨Z1043,(R u48 Z2013 48),Z3325,Z4063⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1341,(R Z2302 u61 61),Z3719⟩,⟨Z522,Z1515,(R (R Z2616 u55 55) u59 59),(R Z3900 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z3015,Z4003⟩,⟨(R u82 Z1109 82),Z2080,Z3452,Z4088⟩⟩,⟨⟨Z244,Z1395,(R u48 Z2342 48),Z3765⟩,⟨(R Z590 u16 16),Z1545,(R (R Z2724 u55 55) u61 61),(R Z3921 u76 76)⟩,⟨Z924,Z1887,(R (R Z3120 u123 123) u128 128),(R Z4023 u87 87)⟩,⟨Z1187,Z2117,Z3543,Z4116⟩⟩,⟨⟨Z316,Z1433,(R u63 (R u48 Z2385 48) 63),Z3816⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1666 1) 34),(R u120 (R u119 Z2895 119) 120),Z3942⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),(R (R Z3224 u125 125) u128 128),Z4043⟩,⟨Z1248,(R Z2191 u59 59),Z3596,(R Z4143 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4150,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1260,(R (R Z2217 u111 111) u123 123),Z3616⟩,⟨Z356,Z1447,(R u63 Z2399 63),Z3835⟩,⟨Z669,(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),Z3947⟩,⟨(R u82 Z1010 82),(R u98 Z1950 98),(R u63 Z3235 63),Z4049⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1299 18),Z2252,Z3682⟩,⟨(R u65 Z449 65),Z1500,(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R u80 (R u79 Z805 79) 80),Z1799,Z2990,Z3986⟩,⟨Z1076,(R Z2034 u56 56),Z3337,Z4069⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1366 u31 31) u59 59),(R Z2324 u111 111),Z3735⟩,⟨(R u79 Z551 79),Z1529,Z2656,(R Z3906 u103 103)⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),Z3091,Z4011⟩,⟨(R u82 Z1120 82),Z2091,Z3491,Z4101⟩⟩,⟨⟨Z276,Z1404,Z2361,Z3794⟩,⟨Z637,Z1606,(R Z2776 u56 56),(R Z3926 u76 76)⟩,⟨(R (R Z965 u87 87) u115 115),(R u34 Z1906 34),Z3194,(R (R Z4029 u87 87) u117 117)⟩,⟨(R u120 Z1223 120),(R u34 Z2132 34),Z3572,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4155 u115 115),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1273,(R (R Z2222 u111 111) u123 123),Z3620⟩,⟨(R Z379 u16 16),(R (R Z1469 u31 31) u61 61),(R u48 (R Z2457 u16 16) 48),Z3841⟩,⟨Z690,(R u98 Z1742 98),Z2948,Z3953⟩,⟨Z1023,Z1965,(R u63 Z3268 63),Z4054⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1316 82),Z2276,Z3688⟩,⟨Z471,Z1504,(R u98 (R u82 Z2586 82) 98),Z3883⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R u34 Z1810 34),Z2995,(R Z3993 u103 103)⟩,⟨(R u18 Z1087 18),Z2064,Z3392,(R Z4074 u117 117)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1388 u95 95),Z2329,Z3756⟩,⟨(R u79 Z557 79),Z1534,(R u120 Z2691 120),(R Z3912 u115 115)⟩,⟨(R u82 Z907 82),Z1852,(R Z3096 u59 59),Z4015⟩,⟨(R (R Z1151 u31 31) u55 55),Z2103,Z3500,(R Z4107 u103 103)⟩⟩,⟨⟨(R Z295 u66 66),Z1412,Z2374,Z3803⟩,⟨(R u79 Z646 79),(R (R Z1630 u16 16) u31 31),(R u120 Z2795 120),(R Z3932 u76 76)⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),(R Z3199 u61 61),Z4034⟩,⟨(R u120 Z1228 120),(R u98 Z2151 98),Z3578,(R Z4127 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4160 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1282,(R u48 Z2229 48),Z3637⟩,⟨(R u1 Z421 1),Z1478,(R u48 (R Z2461 u16 16) 48),Z3854⟩,⟨(R Z695 u16 16),Z1763,(R Z2962 u123 123),Z3958⟩,⟨Z1037,(R Z1983 u55 55),Z3317,(R Z4059 u115 115)⟩⟩,⟨⟨Z173,(R u82 Z1329 82),(R Z2297 u61 61),Z3704⟩,⟨Z515,Z1512,Z2604,(R Z3895 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1815 34),Z3004,Z3997⟩,⟨(R u82 Z1103 82),Z2074,Z3437,(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1392 u95 95) u123 123),(R u48 Z2333 48),Z3762⟩,⟨Z573,Z1540,Z2710,Z3917⟩,⟨(R u82 Z914 82),Z1867,Z3117,(R Z4019 u87 87)⟩,⟨Z1182,(R Z2112 u97 97),Z3539,(R Z4112 u103 103)⟩⟩,⟨⟨Z306,Z1425,(R Z2378 u112 112),Z3809⟩,⟨Z654,(R u80 Z1649 80),(R u120 (R u119 Z2889 119) 120),(R Z3938 u76 76)⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z3221,Z4039⟩,⟨Z1242,(R u98 Z2163 98),Z3593,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4167,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1288,(R u48 Z2236 48),Z3644⟩,⟨(R u65 Z441 65),(R (R Z1496 u95 95) u125 125),(R (R (R Z2537 u97 97) u115 115) u117 117),Z3866⟩,⟨(R u80 (R u79 Z751 79) 80),Z1768,Z2966,(R Z3982 u87 87)⟩,⟨Z1057,(R u48 Z2016 48),Z3327,Z4064⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1343,Z2307,Z3721⟩,⟨Z528,Z1516,(R (R Z2619 u55 55) u59 59),Z3901⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z3016,(R Z4005 u115 115)⟩,⟨(R u82 Z1113 82),Z2083,Z3456,(R Z4091 u115 115)⟩⟩,⟨⟨Z247,Z1399,(R u48 Z2343 48),Z3786⟩,⟨Z618,Z1546,(R (R Z2726 u55 55) u61 61),(R (R Z3922 u76 76) u87 87)⟩,⟨Z935,(R (R (R Z1899 u97 97) u103 103) u117 117),(R Z3121 u123 123),(R Z4024 u87 87)⟩,⟨Z1188,(R u34 Z2119 34),Z3547,Z4117⟩⟩,⟨⟨Z319,Z1438,(R u63 (R u48 Z2388 48) 63),Z3817⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1668 1) 34),(R u120 Z2897 120),(R Z3943 u87 87)⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),(R (R Z3225 u125 125) u128 128),(R Z4044 u115 115)⟩,⟨Z1251,(R Z2193 u59 59),Z3602,(R Z4144 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
