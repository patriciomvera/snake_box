import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 16107618358) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 3288670225) (lf 133055269994707) (lf 16980549821)) (node (node (lf 3422773267) (lf 128658296356966) (lf 3422773267) (lf 3422773267)) (lf 3825655849) (lf 120960977551514) (lf 3391803)) (node (lf 6936696433977169445004) (lf 4094107681) (lf 1612345848116068390) (lf 3506535)) (node (lf 3825606697) (lf 129206509478091) (lf 16175177905) (lf 100065759117336))) (node (node (node (lf 13490135177) (lf 13825065027) (lf 13490135177) (lf 13490135177)) (lf 63225878470707) (lf 16443482325) (lf 3326211)) (node (lf 47832446984211) (lf 136901614280857) (lf 121510733455517) (lf 3260741)) (node (lf 2214830105) (lf 1876169) (lf 136905372803303) (lf 3473779)) (node (lf 58827831877675) (lf 15906480331) (lf 134156727894226) (lf 100066027552796))) (node (node (node (lf 112161730035853) (lf 133054732320846) (lf 112161730035853) (lf 112161730035853)) (lf 4094107701) (lf 118211594469526) (lf 3244315)) (node (lf 84628054252200188107210772) (lf 103916399583387) (lf 6241853521) (lf 3539279)) (node (lf 811043) (lf 15503794375) (lf 1630362445917470762) (lf 3391869)) (node (lf 4094042157) (lf 114363102478478) (lf 136905641320629) (lf 12482723875))) (node (node (node (lf 13892968591) (lf 16107913306) (lf 13892968591) (lf 13892968591)) (lf 31339772796951) (lf 136903762043033) (lf 3440943)) (node (lf 10404368996933625331722) (lf 8389107757) (lf 133056343867619) (lf 3490139)) (node (lf 10847144907794660253730) (lf 14564270279) (lf 59930564993069) (lf 102264245534736)) (node (lf 25841409253391) (lf 1728595) (lf 16712114361) (lf 15369355310)))) (node (node (node (node (lf 1630345) (lf 12482797626) (lf 1630345) (lf 1630345)) (lf 97318524493969) (lf 6241820755) (lf 25636356158)) (node (node (lf 29139004497941) (lf 138553901154406) (lf 29139004497941) (lf 29139004497941)) (lf 66524279136281) (lf 6241869909) (lf 3522875)) (node (lf 8117414157133615890572) (lf 1441185969646010400) (lf 127008828350631) (lf 3342697)) (node (lf 11879653543) (lf 128656686547147) (lf 1085497268139327664) (lf 117657945423896))) (node (node (node (lf 2885804043) (lf 15704342595) (lf 2885804043) (lf 2885804043)) (lf 92487031319405306755432466) (lf 1761367) (lf 3514795)) (node (lf 12282175639) (lf 1116994424628641944) (lf 139103053717661) (lf 3211591)) (node (lf 2214797329) (lf 125358554317000) (lf 136904835915945) (lf 3277173)) (node (lf 58827831861259) (lf 15906611405) (lf 2007157) (lf 117658213859356))) (node (node (node (lf 43433863536651) (lf 14362124374) (lf 43433863536651) (lf 43433863536651)) (lf 7852171285) (lf 8120901719) (lf 3195173)) (node (lf 119309428072601) (lf 103366643761306) (lf 1585318752055656528) (lf 3293523)) (node (lf 1482921) (lf 15503909063) (lf 130307900334283) (lf 3359103)) (node (lf 11879686315) (lf 5436465229) (lf 9150688575524852891828) (lf 15435874339))) (node (node (node (lf 82209907429036952849055752) (lf 15435874405) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11437260579666835947542) (lf 1117012018962432152) (lf 3211569)) (node (lf 14698373275) (lf 103916399599773) (lf 893029) (lf 3408225)) (node (lf 127005338443943) (lf 14027399305) (lf 139104396091627) (lf 119856431841296)) (node (lf 11142112669538808283150) (lf 63228026216531) (lf 16711884985) (lf 133052584837166)))) (node (node (node (node (lf 1368215) (lf 12483076154) (lf 1368215) (lf 1368215)) (lf 132503030800529) (lf 5973385237) (lf 16913465584)) (node (node (lf 99516339658901) (lf 138554169589866) (lf 99516339658901) (lf 99516339658901)) (lf 8120639529) (lf 68725718605901) (lf 3440961)) (node (lf 10403111055) (lf 581699) (lf 1044962122311188646) (lf 3506539)) (node (lf 15637815465) (lf 6241755211) (lf 63228563054643) (lf 126454038577176))) (node (node (node (lf 1155085) (lf 16912449603) (lf 1155085) (lf 1155085)) (lf 133603213631667) (lf 12617996333166656897046) (lf 3211535)) (node (lf 1761431) (lf 33539064422427) (lf 1135028616763703452) (lf 3342667)) (node (lf 10805813401) (lf 56630687899719) (lf 9150634525732254580904) (lf 3375481)) (node (lf 129205167038635) (lf 44535523139599) (lf 68727329415221) (lf 126454307012636))) (node (node (node (lf 11745239183) (lf 16107880534) (lf 11745239183) (lf 11745239183)) (lf 16443154611) (lf 5973385241) (lf 3326245)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 1585317652275527712) (lf 3424599)) (node (lf 1876149) (lf 7047028807) (lf 129758144512202) (lf 3473791)) (node (lf 12685025453) (lf 5436416017) (lf 66528306077785) (lf 16912449571))) (node (node (node (lf 7674638256168252850312) (lf 1966181) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101717107957911) (lf 12765570287955625001034) (lf 3309875)) (node (lf 85837127663781805736280084) (lf 516155) (lf 1941733) (lf 3539297)) (node (lf 12282355879) (lf 50033081294923) (lf 139104127639725) (lf 128652524994576)) (node (lf 96768768688270) (lf 102157552558725185994768402) (lf 68727329366077) (lf 12214362166)))) (node (node (node (node (lf 22541666230281) (lf 16107651130) (lf 22541666230281) (lf 22541666230281)) (lf 1080961228892078224) (lf 16443416787) (lf 3227907)) (node (node (lf 1237015) (lf 136355683172466) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 8389369933) (lf 3547567)) (node (lf 10738647182) (lf 696393) (lf 66527500755017) (lf 3482023)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 1666395090623021106) (lf 136349643374616))) (node (node (node (lf 24740957921293) (lf 15369617486) (lf 24740957921293) (lf 24740957921293)) (lf 1482805) (lf 118211661586583) (lf 3277077)) (node (lf 48929945346069) (lf 11584834534455803985946) (lf 778319) (lf 3408207)) (node (lf 88521156264080) (lf 127007486189767) (lf 59930565173291) (lf 3539321)) (node (lf 128655344107691) (lf 12322848423038629232654) (lf 112434676543674628493180980) (lf 136349911810076))) (node (node (node (lf 113811198713999) (lf 14630559834) (lf 113811198713999) (lf 113811198713999)) (lf 16443220149) (lf 136903762043093) (lf 3309863)) (node (lf 50031738724379) (lf 68723570860077) (lf 106994141352965631956762658) (lf 3359067)) (node (lf 56628003282983) (lf 7047159881) (lf 129207784521898) (lf 85771570872336)) (node (lf 15906218125) (lf 132505178595529) (lf 1693419988130267192) (lf 113261375242286))) (node (node (node (lf 5570207763) (lf 16643981413) (lf 5570207763) (lf 5570207763)) (lf 101167352037526) (lf 121510733439179) (lf 3473719)) (node (lf 121506572230805) (lf 4228341807) (lf 57731273482279) (lf 3359079)) (node (lf 1384489) (lf 50033081278475) (lf 9298226494919463764140) (lf 138548129792016)) (node (lf 3288719405) (lf 133605092925651) (lf 1711436585663037500) (lf 12214640694))))) (node (node (node (node (node (lf 1171593) (lf 133053121708086) (lf 1171593) (lf 1171593)) (lf 11215841098488869093392) (lf 133055538430163) (lf 139104664395965)) (node (node (lf 5570256915) (lf 16108011622) (lf 5570256915) (lf 5570256915)) (lf 3825655833) (lf 990912328639266970) (lf 3440955)) (node (lf 8117414157133615939732) (lf 4094042145) (lf 1612345298024710182) (lf 3539303)) (node (lf 7046832169) (lf 129207314784459) (lf 16175145169) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 14362001475) (lf 110511187435657) (lf 110511187435657)) (lf 63225878437907) (lf 14832803989) (lf 3350935)) (node (lf 1253527) (lf 136901614182553) (lf 139103053766861) (lf 3293509)) (node (lf 2214830097) (lf 1745101) (lf 132506789404873) (lf 3506547)) (node (lf 32438747488267) (lf 13758980237) (lf 134156727894194) (lf 102265050841116))) (node (node (node (lf 1171471) (lf 136353267253326) (lf 1171471) (lf 1171471)) (lf 3825639445) (lf 1777753) (lf 3490077)) (node (lf 84628054252200188107210760) (lf 102816351084699) (lf 6241853473) (lf 3244369)) (node (lf 434217) (lf 127008023109831) (lf 1630362445917274154) (lf 3416479)) (node (lf 3288702989) (lf 114363102445710) (lf 139104664576213) (lf 13825064995))) (node (node (node (lf 1187857) (lf 133055537627226) (lf 1187857) (lf 1187857)) (lf 31339772698647) (lf 136903762026649) (lf 3457327)) (node (lf 12550643867) (lf 8389107741) (lf 133056612303075) (lf 3539291)) (node (lf 10847144912192706764834) (lf 15638012103) (lf 68726792233005) (lf 9664225296)) (node (lf 11142112670088899674150) (lf 50033618231379) (lf 136905641107641) (lf 126455514972206)))) (node (node (node (node (lf 1237135) (lf 113262180548666) (lf 1237135) (lf 1237135)) (lf 132503030849705) (lf 7852433491) (lf 2072825)) (node (node (lf 46731190542357) (lf 16108044394) (lf 46731190542357) (lf 46731190542357)) (lf 3825639449) (lf 6241869901) (lf 3350935)) (node (lf 10805797015) (lf 1441185969645944864) (lf 127558852821190) (lf 3359083)) (node (lf 12416524455) (lf 128657491853515) (lf 1990771) (lf 119856968712216))) (node (node (node (lf 5033287691) (lf 1966147) (lf 5033287691) (lf 5033287691)) (lf 102816619602099) (lf 48934106587207) (lf 3547567)) (node (lf 14429659287) (lf 1116994424494424216) (lf 139103053652125) (lf 3424585)) (node (lf 2214797329) (lf 1630279) (lf 9150666052579048063176) (lf 3309941)) (node (lf 90068884478223274941366282) (lf 14832738445) (lf 68727597867123) (lf 119857237147676))) (node (node (node (lf 1215997189231337482) (lf 15369683030) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 12416622771) (lf 5973401625) (lf 3227941)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 1585318752055656480) (lf 3342675)) (node (lf 1876137) (lf 1646665) (lf 130307900334251) (lf 3383707)) (node (lf 12684992683) (lf 5436465225) (lf 9298262528114529304756) (lf 1966115))) (node (node (node (lf 114909770817673) (lf 15436914790) (lf 114909770817673) (lf 114909770817673)) (lf 11437260579666835849238) (lf 1117012018828214424) (lf 3244337)) (node (lf 119859250954395) (lf 139100906021037) (lf 958565) (lf 3440993)) (node (lf 12282306727) (lf 15638143177) (lf 132507057873101) (lf 9664503824)) (node (lf 97318524510375) (lf 50033618214931) (lf 1121530463204868280) (lf 136351119769646)))) (node (node (node (node (lf 1630359) (lf 15369453626) (lf 1630359) (lf 1630359)) (lf 1080961229026328744) (lf 7852499029) (lf 3162371)) (node (node (lf 117108525703317) (lf 16242311282) (lf 117108525703317) (lf 117108525703317)) (lf 8120639513) (lf 68725718605853) (lf 3473729)) (node (lf 87971266216078) (lf 614467) (lf 127558852591782) (lf 3244397)) (node (lf 12416524425) (lf 6241787981) (lf 1666395641519816786) (lf 128653061865496))) (node (node (node (lf 15944059559947) (lf 117661569302606) (lf 15944059559947) (lf 15944059559947)) (lf 102266796671155) (lf 12617996333166656798742) (lf 3244303)) (node (lf 14429905047) (lf 32439015923739) (lf 1135028616763637916) (lf 3391821)) (node (lf 10805813393) (lf 56630687948871) (lf 9150666052578913616040) (lf 3408249)) (node (lf 129205167055019) (lf 12322848423588720623686) (lf 68727597867093) (lf 128653330300956))) (node (node (node (lf 13892722831) (lf 133055269191766) (lf 13892722831) (lf 13892722831)) (lf 12685090997) (lf 8120901705) (lf 3162407)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 1859683) (lf 3473751)) (node (lf 125356406571176) (lf 4899528713) (lf 129758144512170) (lf 3506559)) (node (lf 15906250925) (lf 12396576851988690042896) (lf 66528305946681) (lf 100067235512366))) (node (node (node (lf 7674638256168252833928) (lf 1966309) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 516151) (lf 2007269) (lf 3162467)) (node (lf 127005875364007) (lf 58829174317131) (lf 130307900154029) (lf 16107307024)) (node (lf 96768768655502) (lf 102158438002440724053245970) (lf 68727329235005) (lf 113261912113206)))) (node (node (node (node (lf 40133852274697) (lf 133053390143546) (lf 40133852274697) (lf 40133852274697)) (lf 1466419) (lf 14295916693) (lf 3260675)) (node (node (lf 30238247673875) (lf 138554706460786) (lf 30238247673875) (lf 30238247673875)) (lf 101717107875993) (lf 6241755165) (lf 3178821)) (node (lf 10335993998) (lf 11953940565911115726914) (lf 66527500754985) (lf 3359091)) (node (lf 1400875) (lf 100344827939109294114947084) (lf 134706483716275) (lf 138548666662936))) (node (node (node (lf 42333143965709) (lf 126457662455886) (lf 42333143965709) (lf 42333143965709)) (lf 3825639475) (lf 118761685926086) (lf 3424537)) (node (lf 31338296188951) (lf 11584825526706189451290) (lf 6376087639) (lf 3440975)) (node (lf 319523) (lf 13893181639) (lf 59930564976683) (lf 3187075)) (node (lf 1417261) (lf 114912858300559) (lf 112434676557187076642734132) (lf 138548935098396))) (node (node (node (lf 1433743) (lf 15369715802) (lf 1433743) (lf 1433743)) (lf 9002857885867424759956) (lf 119311441764505) (lf 3244331)) (node (lf 50031738707987) (lf 68723570860061) (lf 106994141370980030466244642) (lf 3391835)) (node (lf 56628540153895) (lf 7047028745) (lf 1941613) (lf 9663963152)) (node (lf 1433647) (lf 114912858284177) (lf 1693419988130136120) (lf 117659421818926))) (node (node (node (lf 1812127763) (lf 16644874360) (lf 1812127763) (lf 1812127763)) (lf 100617260679318) (lf 120410684874907) (lf 3506487)) (node (lf 121508719730843) (lf 4228309039) (lf 57731273252903) (lf 3408231)) (node (lf 3288670247) (lf 58829174300683) (lf 9298240007367613317292) (lf 85772107743256)) (node (lf 3288719401) (lf 133605361361107) (lf 1711436585662906428) (lf 15369420854))))) (node (node (node (node (node (lf 1237129) (lf 136351656640566) (lf 1237129) (lf 1237129)) (lf 97318524526737) (lf 133055538446547) (lf 1139544861982818492)) (node (node (lf 5570453523) (lf 133056342933606) (lf 5570453523) (lf 5570453523)) (lf 8120639543) (lf 120410617757850) (lf 3473723)) (node (lf 8117414157133615939724) (lf 3825606689) (lf 128108608643271) (lf 3211625)) (node (lf 7046897705) (lf 129207314800843) (lf 16175145137) (lf 10201096216))) (node (node (node (lf 900812294652559497) (lf 14630469699) (lf 900812294652559497) (lf 900812294652559497)) (lf 92484965266054652776169490) (lf 16443416725) (lf 3449251)) (node (lf 12282175639) (lf 1116994424628740264) (lf 121510733389981) (lf 3342661)) (node (lf 2214830097) (lf 1876173) (lf 132506789404841) (lf 3539315)) (node (lf 58827831894059) (lf 14832771277) (lf 134156727763122) (lf 10469531676))) (node (node (node (lf 25839664226315) (lf 138552290541646) (lf 25839664226315) (lf 25839664226315)) (lf 7852204085) (lf 5973401685) (lf 3522845)) (node (lf 119307817394325) (lf 103366643826858) (lf 6241787937) (lf 3162451)) (node (lf 10773348927599370633250) (lf 14430101703) (lf 13355929156955920744490) (lf 3441021)) (node (lf 7315267629) (lf 113813011087502) (lf 139104664576181) (lf 14362001443))) (node (node (node (lf 26939175854093) (lf 136354072559706) (lf 26939175854093) (lf 26939175854093)) (lf 34638307581975) (lf 136903761928345) (lf 3506479)) (node (lf 14698127515) (lf 103916399665309) (lf 827491) (lf 3318163)) (node (lf 100617059377319) (lf 14564335817) (lf 13429720636300764741676) (lf 113259361976336)) (node (lf 11142112670088899674126) (lf 63227757764691) (lf 16712016089) (lf 128654538260526)))) (node (node (node (node (lf 1368207) (lf 117660227125306) (lf 1368207) (lf 1368207)) (lf 132503030849681) (lf 5704933397) (lf 2072817)) (node (node (lf 10182981059645284720658) (lf 133056611369066) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8120639541) (lf 8389369947) (lf 3375425)) (node (lf 10805797007) (lf 1441185969377509408) (lf 127558852821158) (lf 3391851)) (node (lf 15637749927) (lf 1679437) (lf 64329148555315) (lf 10201374744))) (node (node (node (lf 2885902347) (lf 16241279043) (lf 2885902347) (lf 2885902347)) (lf 133602945179827) (lf 48934106587159) (lf 3383707)) (node (lf 118209782161559) (lf 1531963) (lf 1135028616763703500) (lf 3162443)) (node (lf 270361) (lf 47834058006599) (lf 9150666052579048063144) (lf 3342709)) (node (lf 102816082665643) (lf 1695823) (lf 66528306159669) (lf 10469810204))) (node (node (node (lf 1216014781417381898) (lf 126458199326806) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 12685058227) (lf 66526426882073) (lf 3260709)) (node (lf 7969714099905612644488) (lf 1548349) (lf 1585318752055590944) (lf 3359063)) (node (lf 1482925) (lf 5436416071) (lf 130307900137643) (lf 3408255)) (node (lf 11611234445) (lf 5436465169) (lf 9298276040562678857908) (lf 16241279011))) (node (node (node (lf 114910844690577) (lf 15704342629) (lf 114910844690577) (lf 114910844690577)) (lf 11437260579116744491030) (lf 1794139) (lf 3162419)) (node (lf 1286173) (lf 139100906021021) (lf 1876195) (lf 3490145)) (node (lf 127005875314855) (lf 15638012041) (lf 132507057873069) (lf 15369109520)) (node (lf 792729753094504590) (lf 63227757748243) (lf 2072701) (lf 138550143057966)))) (node (node (node (node (lf 1630375) (lf 126456320278586) (lf 1630375) (lf 1630375)) (lf 1080961229026328720) (lf 14564368595) (lf 3187075)) (node (node (lf 116560313385109) (lf 16644964472) (lf 116560313385109) (lf 116560313385109)) (lf 66524279021593) (lf 8389369941) (lf 3506497)) (node (lf 10738679958) (lf 680003) (lf 127008761233574) (lf 3309933)) (node (lf 15637881001) (lf 7315529805) (lf 1666395641519816754) (lf 16107372568))) (node (node (node (lf 42332338626571) (lf 119860592590926) (lf 42332338626571) (lf 42332338626571)) (lf 133053122248883) (lf 12617996332616565440534) (lf 3522833)) (node (lf 14429905047) (lf 11584834534455804051498) (lf 778331) (lf 3440973)) (node (lf 10805780625) (lf 12027736550504451858498) (lf 1925227) (lf 3424633)) (node (lf 102266259734699) (lf 12322848423588720623630) (lf 68727597867061) (lf 16107405340))) (node (node (node (lf 11745239183) (lf 136353804124246) (lf 11745239183) (lf 11745239183)) (lf 12416622741) (lf 5973286937) (lf 3211559)) (node (lf 1269787) (lf 8389107771) (lf 63229100089443) (lf 3490135)) (node (lf 1368103) (lf 5973352521) (lf 129758144315562) (lf 3539327)) (node (lf 12684992653) (lf 132505178595533) (lf 66527500640313) (lf 102266258800686))) (node (node (node (lf 1543675923) (lf 16241279077) (lf 1543675923) (lf 1543675923)) (lf 101167352135846) (lf 12765570287955624935450) (lf 3408183)) (node (lf 88521223397525) (lf 516143) (lf 1892455) (lf 3309923)) (node (lf 15503581351) (lf 50032947060747) (lf 139104396091597) (lf 133050571571216)) (node (lf 96218677297294) (lf 102158438020455122562727954) (lf 68726792364093) (lf 117659958689846)))) (node (node (node (node (lf 1188989886728896521) (lf 136351925076026) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 32439284441139) (lf 14832836821) (lf 3285391)) (node (node (lf 47830433718291) (lf 138555109113976) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297257) (lf 8389369885) (lf 3195205)) (node (lf 1318945) (lf 1679561) (lf 13282128667113555558440) (lf 3391859)) (node (lf 32438747504683) (lf 14027432139) (lf 134706483585203) (lf 10469269532))) (node (node (node (lf 112711552966797) (lf 128656685744206) (lf 112711552966797) (lf 112711552966797)) (lf 4094074931) (lf 118761685926038) (lf 3522841)) (node (lf 48932092911641) (lf 11584834533905444192282) (lf 6376087631) (lf 3457359)) (node (lf 352291) (lf 127008023060679) (lf 58830516477995) (lf 3219847)) (node (lf 3288703019) (lf 114363102478534) (lf 139104933028083) (lf 11677319203))) (node (node (node (lf 1695887) (lf 126458467762266) (lf 1695887) (lf 1695887)) (lf 1499191) (lf 136903762043081) (lf 3359023)) (node (lf 50031738707979) (lf 4094074909) (lf 133606435250403) (lf 3440987)) (node (lf 56628540203047) (lf 99135754527527676485877768) (lf 68726792478797) (lf 95667175669776)) (node (lf 26941189349415) (lf 132505178595473) (lf 1693419987324829752) (lf 119858445107246))) (node (node (node (lf 3422740499) (lf 16912449637) (lf 3422740499) (lf 3422740499)) (lf 1515577) (lf 120960977617098) (lf 3522871)) (node (lf 121508719763613) (lf 4228325409) (lf 1612345848116297798) (lf 3424615)) (node (lf 2751782921) (lf 99740291233316286277107722) (lf 16175177961) (lf 10200834072)) (node (lf 3288719377) (lf 133605361377491) (lf 1711436585126035516) (lf 126456051843126))))) (node (node (node (node (node (lf 1368201) (lf 138550679928886) (lf 1368201) (lf 1368201)) (lf 132503030849709) (lf 1744981) (lf 778303)) (node (node (lf 15944596496403) (lf 136354877866086) (lf 15944596496403) (lf 15944596496403)) (lf 66524279136297) (lf 1810525) (lf 3506491)) (node (lf 8117414155484147122316) (lf 1441185969646010416) (lf 128108608413863) (lf 3309929)) (node (lf 7046766601) (lf 119860593524939) (lf 16174948529) (lf 113259898847256))) (node (node (node (lf 1812062219) (lf 15435874371) (lf 1812062219) (lf 1812062219)) (lf 92487031301390908245950482) (lf 9003002018649834406036) (lf 3482023)) (node (lf 14429659287) (lf 1116994424628740248) (lf 139103053766813) (lf 3162439)) (node (lf 270365) (lf 1876181) (lf 136904835915977) (lf 3178869)) (node (lf 58827026554891) (lf 15906513101) (lf 133605831098546) (lf 113260167282716))) (node (node (node (lf 43433863553039) (lf 119861129461846) (lf 43433863553039) (lf 43433863553039)) (lf 7852236853) (lf 5973401673) (lf 3178789)) (node (lf 119309428007061) (lf 103366643826842) (lf 5973352481) (lf 3277139)) (node (lf 1417385) (lf 15503843527) (lf 1630361895557480490) (lf 3506557)) (node (lf 7315365933) (lf 1712209) (lf 134706483601589) (lf 14630469667))) (node (node (node (lf 44532435656719) (lf 138553095848026) (lf 44532435656719) (lf 44532435656719)) (lf 11437260579666835947558) (lf 1117012018962530504) (lf 3522863)) (node (lf 120409073885339) (lf 139100906021045) (lf 860261) (lf 3375457)) (node (lf 11745435815) (lf 15638077641) (lf 13429788191944442740780) (lf 117657408552976)) (node (lf 11142112670088899641358) (lf 63228026200147) (lf 16712016057) (lf 16107552814)))) (node (node (node (node (lf 1630351) (lf 119859250413626) (lf 1630351) (lf 1630351)) (lf 132503030833297) (lf 7852466261) (lf 2040049)) (node (node (lf 10182981059645553156114) (lf 136355146301546) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3825541145) (lf 6241869853) (lf 3408193)) (node (lf 10805764239) (lf 1441184869865881632) (lf 1044962122311188646) (lf 3457387)) (node (lf 12416589993) (lf 5436448843) (lf 64329148424243) (lf 15369175064))) (node (node (node (lf 5033385995) (lf 16643981379) (lf 5033385995) (lf 5033385995)) (lf 133603213615283) (lf 12617996333166656897094) (lf 3211529)) (node (lf 1499287) (lf 33539064487979) (lf 995415378645057692) (lf 3244363)) (node (lf 270353) (lf 56630151028807) (lf 8855486620552901755048) (lf 3252619)) (node (lf 129204361732267) (lf 44535523139655) (lf 68727329415253) (lf 15369207836))) (node (node (node (lf 1187983) (lf 128657222615126) (lf 1187983) (lf 1187983)) (lf 12148170901) (lf 8120901717) (lf 3309861)) (node (lf 7969822190145161576596) (lf 4094124085) (lf 1585318751787155488) (lf 3408215)) (node (lf 1876141) (lf 5973286983) (lf 129207851638955) (lf 3441023)) (node (lf 15906218155) (lf 5436448785) (lf 2039929) (lf 16643981347))) (node (node (node (lf 7674638247921714299016) (lf 15705350250) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107957927) (lf 51133398278219) (lf 3277107)) (node (lf 33537319477275) (lf 139100905906333) (lf 1908965) (lf 3514795)) (node (lf 15503532199) (lf 1663051) (lf 139104127639757) (lf 126453501706256)) (node (lf 96768768688294) (lf 63228026183699) (lf 68727329366109) (lf 102266795671606)))) (node (node (node (node (lf 891803995751956616) (lf 128655343566906) (lf 891803995751956616) (lf 891803995751956616)) (lf 1080961229026295952) (lf 14832804051) (lf 3195139)) (node (node (lf 116560313417877) (lf 16913399932) (lf 116560313417877) (lf 116560313417877)) (lf 101717107974297) (lf 6241820701) (lf 3522881)) (node (lf 10738679950) (lf 811075) (lf 1908841) (lf 3285391)) (node (lf 15637749897) (lf 5436448781) (lf 1666395641519685682) (lf 133051108442136))) (node (node (node (lf 24740957888523) (lf 13825253454) (lf 24740957888523) (lf 24740957888523)) (lf 133053390684339) (lf 119311441748119) (lf 3178773)) (node (lf 1253401) (lf 11584834534455804051482) (lf 778327) (lf 3359055)) (node (lf 88521223381137) (lf 118211393167559) (lf 59930565173323) (lf 3449251)) (node (lf 128654538801323) (lf 12322848423588720590862) (lf 112434528969722038816768052) (lf 133051376877596))) (node (node (node (lf 13892722831) (lf 138552827412566) (lf 13892722831) (lf 13892722831)) (lf 16443187381) (lf 8120901657) (lf 3260711)) (node (lf 50029725442067) (lf 68723570860085) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 30239724216359) (lf 7047094345) (lf 1062978719843958954) (lf 83572547584016)) (node (lf 15906349229) (lf 114912858316945) (lf 1693419988130267224) (lf 11677491246))) (node (node (node (lf 3422724115) (lf 16242221170) (lf 3422724115) (lf 3422724115)) (lf 101167352135830) (lf 12765570287405265141786) (lf 3424567)) (node (lf 121506840682651) (lf 4228341815) (lf 57731273482311) (lf 3342691)) (node (lf 15503646887) (lf 58829979639883) (lf 132507057627309) (lf 136349106503696)) (node (lf 1450033) (lf 120410953392339) (lf 1711436585663037532) (lf 119858981978166)))) (node (node (node (node (lf 10268844169) (lf 138550948364346) (lf 10268844169) (lf 10268844169)) (lf 32439284424723) (lf 16443449557) (lf 3293443)) (node (lf 47832447000599) (lf 136901614297241) (lf 139103053766869) (lf 3227973)) (node (lf 2214830105) (lf 1745097) (lf 13282196222757233557544) (lf 3424627)) (node (lf 58827026571307) (lf 14832738507) (lf 133605898215603) (lf 95667980976156))) (node (node (node (lf 112161729937549) (lf 16107814990) (lf 112161729937549) (lf 112161729937549)) (lf 7852171315) (lf 118761685827734) (lf 3162395)) (node (lf 84628054144109948558278664) (lf 103916399648923) (lf 6376054863) (lf 3490127)) (node (lf 417827) (lf 14430052551) (lf 1630362445917470794) (lf 3375485)) (node (lf 4094009387) (lf 936862535504150670) (lf 136905641320661) (lf 12214255651))) (node (node (node (lf 13892968591) (lf 128657491050586) (lf 13892968591) (lf 13892968591)) (lf 31339772796967) (lf 119311441666201) (lf 3408175)) (node (lf 10404224881745549475850) (lf 8389107765) (lf 128658297356515) (lf 3473755)) (node (lf 10846928735012546469922) (lf 14027399367) (lf 68726792478765) (lf 100065222246416)) (node (lf 26941189349391) (lf 1080978823225868432) (lf 16712114393) (lf 11677769774))) (node (node (node (lf 5570224147) (lf 16913309820) (lf 5570224147) (lf 5570224147)) (lf 3825655861) (lf 120960977617050) (lf 3359035)) (node (lf 121506572181645) (lf 4094107697) (lf 1612345848116297766) (lf 3457383)) (node (lf 7046766631) (lf 120410416455883) (lf 16175177937) (lf 95667712540696)) (node (lf 3288702993) (lf 119861130461395) (lf 16980549869) (lf 128655075131446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeca44fc3fd0875 0xd9419448a18972 0xf141e183811147 0xf141af83c0914b) (w 0x1be63a586f8914f 0x1e42454c0a70879 0x1d2c34648ab88ae 0x225422b8794915b)) (q (w 0x1a5e3158696915f 0x22ac44348b1861a 0x22ce39b87349157 0x2c421f48b58d22) (w 0x22e61b2846a916f 0xca245dc4dd0a15 0x1d2c32e48bd88be 0xbd417987d2917f))) (q (q (w 0x13cc02e88a49183 0x230e39b86ea914b 0x176c26788c58e6a 0x170c45288b6918f) (w 0x23263a98608914b 0x1d2430448cb8c52 0x233e39888cd8c5a 0x1d22468c74b0dcd)) (q (w 0x234e30486e70e96 0x1d2c33f48d5899e 0x193a46bc6e70cff 0x23660a286a30dca) (w 0x233c2ed48db8636 0x176c45a830c91bb 0x238631386fe91bf 0xd1445248e38a06)))) (q (q (q (w 0x239600683c2914b 0x1ea232ec8ad0cb9 0x29413b48e78262 0x23ae00583c491d3) (w 0x2142476c38508f9 0x9da452c60d114a 0x63429948ef84fa 0x1834452888a91e3)) (q (w 0x23ce00583c2914b 0xf0c451c39d1145 0x23de02e83c291eb 0xca247cc2f503cd) (w 0x23ee1eb83db87b6 0x222a47ec0130231 0xa1446348ff8c1a 0x12dc4008773025e))) (q (q (w 0xf5c13d88950892 0x15441e0859b078e 0x4c00783290702 0x16a4279833b002a) (w 0x17fc2e1860d0c16 0xeec1b480169203 0xf0c1c083da86d3 0x7d21ddc053078a)) (q (w 0x240e0b883db8366 0x2252482c15d03c5 0x2002483c60d0c16 0x237c13e828504f2) (w 0x17c00687e703fa 0x235246fc3c30016 0x18342d488df078e 0x237e0978449096e))))) (q (q (q (q (w 0x2004484c05f1205 0xbc417987e71032 0x240430688df05ea 0x242e11882c491bf) (w 0x183448388df0ee5 0x23fc45289010776 0x1ed21ddc4f30b86 0x1d52452c861091e)) (q (w 0x1ed246fc6090c56 0xcac1e148ff85a6 0x241e05181189203 0x1fba486c0ab087d) (w 0x211a487c2f105e6 0xf12488c4b5096e 0x65413a48f591ea 0x1f52489c16d0a26))) (q (q (w 0x239a48ac2f505e2 0x115c4238789091e 0x47426784cd0892 0x245e0ba851291cf) (w 0x191c336c73b0cd9 0x46a113c145044e 0xa1413349198166 0x10f420f85a09237)) (q (w 0x141c298491d87f2 0xb54183450786c6 0x248612b85cc923f 0x1a32491c24b0465) (w 0x105445149258cfe 0x249e0b9850c9147 0x24a63a087430dd1 0x45405280a70fe9)))) (q (q (q (w 0x24b603081169257 0x332497c62d0e7d 0xc2a22fc0a708be 0x1bbc376493185e2) (w 0x133449ac6951267 0x24e638c86bc926f 0x199435fc6ef0d7d 0x19de31286769277)) (q (w 0x1a3e3a087430d1d 0x1b9c49ec74b0db1 0x25063148686927f 0x1b824a1c7430d01) (w 0x1d3c30449419282 0x237e46f867c928b 0x198a45ec45b1179 0x1a4c0f389478c4e))) (q (q (w 0x252625b87da8d27 0x252e3fa84bb0fed 0x19ca4a6c4b510b5 0x22d42ed494f8e96) (w 0x9ac4a7868c916b 0x18a6314867a92a3 0x1b324a9c7370da1 0x1c643a849558e96)) (q (w 0x79c331c6090cc6 0x199e315866692af 0x215235dc9530d75 0x9ea4acc7f5050a) (w 0x128c194495b82e6 0x1fd4224880492bb 0x25864aa86e692bf 0x9da4b1c7430e81)))))) (q (q (q (q (q (w 0x1840f84965853e 0x8a430e866e92cf 0x212c0a9461d8c9a 0x25ae34d831a92d3) (w 0x19424b6c87f02a5 0x2362311c1450c46 0x168a121c31b0486 0x2366276865189e6)) (q (w 0x46a4b7c9350615 0x12dc406497181d2 0x25d60d9855492e7 0x168a4bbc0610235) (w 0x13742a949798b7a 0x1a4e349830a92f7 0x1ada4bec4b70999 0x2606373897f8e96))) (q (q (w 0x1d0c36d4983876e 0x11cc4c3c6cf130b 0xcde19b83c29313 0x262e0b485250a25) (w 0x1eea4c6c17303e9 0x1d224c7c2d505a6 0x22b6304830b115a 0xb8c3f6499185c6)) (q (w 0x93c04b49938f3e 0x13b427985a0932b 0x26663778752932f 0xf141b2839d07bd) (w 0x11243f5499b8786 0xc8c1ef499d8fb6 0x16ac2ed499f863e 0x1c2e3a5870a9343)))) (q (q (q (w 0xae24d1c3470785 0xa9a4d2c2db034a 0xc32153c2a90292 0xf8424242a983fa) (w 0x1c7a4d4c36f134f 0xe741c5471f8e6e 0x26b63a5871a9357 0x29c4d7c1310229)) (q (w 0x51c0a682a49363 0x12141cf8388854b 0x1a3c18449b388fe 0x1d0c33a468f8bf6) (w 0x24bc38d46758e3a 0x17ec31287448e37 0x13c42bc46258e6a 0x92c12982c68af3))) (q (q (w 0x26d649282b6925f 0x1cec30949b78612 0x51400086471373 0x67e0cf81a71377) (w 0x1d824dec5170bb1 0x176a4dfc80b00ae 0xb3416349c188ae 0x27163a1871c9387)) (q (w 0x7a24e3c9ad0e61 0x1d0c37d49c9834a 0x1c762cc85030e3a 0x19760f2865d0615) (w 0x272e30381fd05aa 0x24e6c21b04e5 0xf0a309c6150c26 0x16ac2cb46158026))))) (q (q (q (q (w 0x27460e481b8939f 0x274e34087430cbd 0x275614182850f31 0xc244ebc9250571) (w 0x20740d287ea93b3 0x277614287d293b7 0x1fca4efc4b91081 0x12e442149e18972)) (q (w 0x279625c884493c7 0x20d24f3c0e908fd 0xca24f4c4b50972 0x88415e49eb87b2) (w 0x5740f449ed8c0e 0x18ae315868893df 0x1e22344c5ab0bf5 0xe142a849f18506))) (q (q (w 0x270614489c093e7 0x13824fac15d0a05 0x17408c44e189da 0x189e313867893ef) (w 0x165a33cc3850789 0x20ca33ac2670cea 0x24441c289f9896e 0xa1418649fb8972)) (q (w 0x27fe46285dc93fb 0x26de30382d3136d 0x26da500c1b303e1 0x127c4ae4a038442) (w 0x27e2502c47d12bb 0x181c4f749f98972 0x1c3e38c870e93df 0x281e4f685470d0a)))) (q (q (q (w 0x28260e581d103e1 0x1bfa505c18903e1 0x181c28182670c4e 0x1bfe11082b68c4f) (w 0xf0a386c7430e19 0x4d43b34a0d87b2 0x283e14981fd0f12 0x4e2508c62b0569)) (q (w 0x2782509c11500ae 0x12e44054a1580ba 0x286602e89e8942f 0x278a50dc4b91075) (w 0x1cec3624a1d850a 0x176a50fc69b0d8b 0x1cec3564a218b52 0x288e2d588448d5b))) (q (q (w 0x1dca287c5170a1d 0x289e3f38a2583fa 0x28a602e80110235 0x1bf2515c3fd0909) (w 0xd0c1e24a2d8e6e 0x28c600a8440945f 0x10741944a338022 0x28de03083c0946b)) (q (w 0xefe0068015077d 0x10f251cc015087d 0xe7c23f4a3b86c2 0x28fe0a68218947b) (w 0x281a451c8a3087d 0xd142204a0789aa 0x290e0a382aa9483 0x16ac2ed89c70b2d))))))) (q (q (q (q (q (q (w 0x291e02e83c4948b 0x1b3a524c4170651 0x11342ed4a4b8e86 0x852527c5ab149b) (w 0xf1210ac217028e 0x1cfc2fe421780c2 0x26e434d462d8c5a 0x26ea4dcc31b0002)) (q (w 0x168a528c21d043e 0x8c413d4a5389a6 0x295e4e989ec94ab 0x1f6a52cc2310595) (w 0x1f7252dc7d9097e 0x137a52ec7db0976 0x12e441e44df89da 0x298625c87d894bf))) (q (q (w 0x12ca4b7c96f0995 0x10f2258c4b10646 0xe0c2404a6387fa 0x22f448644a38946) (w 0x299e21085a094cb 0x24c2534c3fb08fe 0x1102535c2d3136a 0x18740a24a3b9476)) (q (w 0xe941d5806e8c3b 0x28f651e848494db 0x1382537c2310b4d 0x16ac46e45098a12) (w 0x29ce46984ca94e3 0x11c453ac9850e99 0x12d42468a778c12 0x6414a80c294f3)))) (q (q (q (w 0xdc41bc89b88033 0xd9c1af8512852b 0x29f626e85a094f7 0xc2253fc38908f9) (w 0x16742e44a8185c6 0x22d418445c984a2 0x2a0e07482c6916b 0x18b6238862d0db1)) (q (w 0x168428b85a90bad 0x258426746d98a16 0xb5440349618866 0xf8c4dc4a858c16) (w 0xc042ed4a8787d6 0xfdc1c34a898996 0xd0c2204a8b8652 0x2a3e2468474951b))) (q (q (w 0x1822505ca0b03e9 0x2a242fd4a918e9a 0x24fc2654a898b56 0x232c3704a9388e6) (w 0x2a562b785509197 0x15c1e14a978702 0x2a6e09a81189533 0x2a7e0518a9d80ae)) (q (w 0x46a550c2310b45 0x38c08b4aa3815e 0x45a552c0570266 0x29c54e4aa781ca) (w 0x54c2b68532953b 0x9a2554c5c70b7e 0x2aae10d88df91be 0x2ab626789810765))))) (q (q (q (q (w 0x1d72314c6290da9 0x1d443044aaf825e 0x2ace2b487ec9563 0x1f9a55ac2f304d1) (w 0x230c2654ab39566 0x149428648c38da2 0x2ae61e584ce956f 0x2aca55dc4570995)) (q (w 0x2afe5398abd891a 0x1962560c3cd0eb9 0x5fc0af861f0dca 0x5fe28184fd0002) (w 0x196630489990da9 0x1e7a4ccc49d14e5 0x123424787ed05da 0x2b163a18a909587))) (q (q (w 0x2b262fb8ac78e82 0x2b2e0b5829b04f1 0x1d32566c48d14e5 0xc6a567c7410e86) (w 0x33c3bf46a58d4a 0x10cc13e80bb023a 0x1ba436785db0996 0x17dc3a087430e66)) (q (w 0x170c21287ed091a 0x132a05dc5a9083e 0x5ac0a94abd957a 0x1f9c04c82790ada) (w 0x1b442ed843304fa 0x1d3c3a587370e62 0x16a42e386090e92 0x292c2194ad18fc2)))) (q (q (q (w 0x2ec2fb80990e82 0x16a42e187ed091a 0x140c13284328177 0x1bbc3a587010d9a) (w 0x2ada132c6ed0dce 0x292e0a9857b02de 0x2ade28580150a19 0x170c52581471552)) (q (w 0xc8c26e85a10b8e 0x17ac307852e9497 0x248e11989230292 0x9a426588d10ce5) (w 0x132449485f68ce7 0x16a42e187ed091a 0x2b4e16a87d49553 0x12f4460812d157d))) (q (q (w 0x2b5e08e811495ab 0x23463a488d10991 0x2a3a56cc6ef0da9 0xf2c08a829501aa) (w 0x10cc26480990142 0x47436a86e10dda 0x23044648abf0dde 0x1f7c3de87d70fa6)) (q (w 0x15a43f6848d097a 0x17f236ac3330fce 0x245416a8609159e 0x123436a82310faa) (w 0x16943f385690fda 0x12f419980bb080e 0x26421946d58ab6 0x47439b81190da2)))))) (q (q (q (q (q (w 0x12f43048abf0e9e 0xaf43158754959f 0x1a5c54042bd8c12 0x47408b4adb8de2) (w 0x19f634c867c95bb 0x2b7e04f828911bd 0x29ca570c11d0231 0x12341188ae1122a)) (q (w 0x10f4007841f0b4a 0x10f2571c0b50882 0x1f62572c43b0026 0x2b8c0588a4115aa) (w 0x12d4572845b0efe 0xef256acae50886 0x2aa43ec832b078e 0x1fac2ad86d50176))) (q (q (w 0x1b563f180bb8b7e 0x2454554c12d14e5 0x118c573c77f15c7 0x54c2b6861095d3) (w 0x11a4575c0a91596 0x17aa574c7e115d2 0x2b8c297877f053e 0x1f84307857b028e)) (q (w 0x2b8c5758ae695c7 0x17b419187e115d2 0x8b43ee8a5d091a 0x297436a85a50462) (w 0x1b563ee8ad50fb6 0x2b8e1e0800f0779 0x1824132832b148d 0x132437686ef0ea6)))) (q (q (q (w 0x1d72132cae3078e 0x2afc567812f009e 0x9943ec83331182 0x123405d85a109a6) (w 0x1f6c52e86d50fa6 0x2ee3f187dd15aa 0x2674132c60f0fcd 0x1f7405d8ad50dab)) (q (w 0x29041a288ea8177 0x2ee05d8ab28ea7 0x176c26582fd0c11 0x1d0c399874d0dd2) (w 0x16a424685f70e82 0x170c3f685bf0fd6 0x2b9452e899d05fb 0x15242d0841f0b7e))) (q (q (w 0x2ee2ad87dd0176 0x1bb437787470bf9 0x264c09388eb8996 0x12dc3f6879f0ab6) (w 0x2ace16d82b694bb 0x17ac14f80e91245 0x183c2bd81470a5e 0x2674225877f0fc2)) (q (w 0x2b942d287db14ba 0x128424f841d0842 0xc8c242847d090e 0x3a4119449f8176) (w 0x8c448a8ad09247 0xccc3f5899d1246 0x171c3f185bf0fb6 0x1f6420f8ae514b6))))) (q (q (q (q (w 0xe142d085a714d2 0x2ee05d849f0a92 0x2ea24fc0130235 0x1d7205dc7e11496) (w 0x15ac3f3492380ae 0x1f8405d8a4b8652 0x297600882768177 0x24fc2664abf84ea)) (q (w 0x3bc081879e959f 0x3be08e82cd01aa 0x1b7455e85fd08e6 0x1d2c39b86e70e7e) (w 0xccc21786cd0da2 0x26742bf8ae30fb2 0x106c20b87db0c1e 0x1fb4194848d07f2))) (q (q (w 0x1f843f385690ad6 0x1f8c05d83e10ab6 0x8c448a4103896a 0xccc47b87d8957b) (w 0x26742bf842f0656 0x1b6c3a186cf0c1e 0x15a43f6848d08e2 0xca41fc87db0fce)) (q (w 0x12d4081836f0742 0x1f8c05d83e10fc2 0x1f741fd8a4a8207 0x40e05d87e10206) (w 0xc6c379873b0d35 0x292e0c782788d37 0x1562568c01304f5 0x5b42864ad5836a)))) (q (q (q (w 0x1a7e34f831a95cf 0x1452574c3470a29 0x1a02478c50b11e2 0x2b1615c8681958a) (w 0xd1c575c8e50a29 0xe1c56a4aed89ba 0x2adc2928153045e 0x15fc5764ad589ba)) (q (w 0xfec20c85a315aa 0x1f9c2b6856b0652 0x40c26e80bb0fc2 0x40e2218ae48177) (w 0x11d256ac5e304ed 0x2bb614a811501aa 0x2452577c18d0a5d 0x2b42354af181d2))) (q (q (w 0xc6a579c43b0882 0xe0c23e4af58d46 0x169c12885cc95ef 0x248455f4af98b42) (w 0x230448a82310b4a 0x2bf6053844095f7 0x248a57fc3831409 0xf545714923825e)) (q (w 0x1f9c3f083290702 0xf1c46886088703 0x2c06027811891a3 0x4bc3ae8b038162) (w 0x5452a4b05823a 0x230448a80a515e6 0x110c2358b0514e6 0x2645764af395ca)))))))) (q (q (q (q (q (q (q (w 0x10cc1e583eb07c6 0x1b6c36884c9085e 0x1d2c3a187370dce 0x1d243a6874f023a) (w 0x1ef43eb860914e6 0x1b6e19984b50fbe 0x2bcc3ed899d15f6 0x12d424683810fb2)) (q (w 0x1f842f682650fc6 0x1d3630687ec8703 0xa521c0c7e70702 0x10bc28c83eb07c6) (w 0x1adc36684fd0766 0x1b9c377874b0e02 0x1ade19984c90dda 0x11f4243860f15e5))) (q (q (w 0xca41c087dd0706 0x1d4c53087e70fc2 0x1f743f083290706 0x287c18d4aed8702) (w 0x1034579c3f5143f 0x10bc219851900ea 0x191436684fd01e2 0x1bbc34c874b0e02)) (q (w 0xccc37686f10dce 0x296c4ce87d90996 0x49c57687db15c6 0xe943f6879f05c6) (w 0x2bfc06a8487094a 0x1f7c3eb8a3d08fa 0x1544269838d0b16 0x1f7430787eb0706)))) (q (q (q (w 0x1f8419487e70702 0x133a03ac7e30176 0x1bbc37043819306 0x1b8655e88c08d9b) (w 0x1bb616182bd0fa9 0x1554242819b01aa 0x1a0415b47018436 0x267437086da8d03)) (q (w 0x1b6e3ed87e3091a 0x13224c1c3c715c5 0x66c1e382b511ae 0x27da52dc55515c6) (w 0x2bb60988abd8146 0x3dc08d4afb8efe 0x2bfe057805d0232 0x19ca56dcadb0995))) (q (q (w 0x277457d809f025a 0x1f6c2598aff0fa6 0x1b843ec85ed0436 0x1e7c0938acc8967) (w 0x4b456646738dc2 0x19cc049877f15f7 0x267437084b3084e 0x1d419186db091a)) (q (w 0x169423682650fd6 0x109e30687e68127 0x24e04984b38fda 0x175a339c3870aa1) (w 0x16243a185170e66 0x54c2fd82110e82 0x1c542b281bb038e 0xc6c3ae86a30dca))))) (q (q (q (q (w 0xf1c1e583c9079a 0x19cc26987e70d6e 0x1f7c3de87d70fb2 0x123423685350fc2) (w 0x2a3c07785fa8d47 0x1bac36e87450996 0x4c407540ef891a 0x17405780cf0236)) (q (w 0x27741498a6f0efe 0x1cdc39a85db04fa 0x166c2a8836f01de 0x260a067c5a908da) (w 0x1bac07784c906de 0x2943bf46b7891a 0x9f44ee829304ee 0x1adc39b87350bb6))) (q (q (w 0x267417e86a3019e 0x170c21284210fda 0x2ec04985a90b8e 0x1fac03a84070646) (w 0x24e3ed87e304ca 0x2a7c3ae812f1599 0x1b6c3ec84690dc2 0x107c2d284b30886)) (q (w 0x24e13280750126 0x22f43bf86e115f5 0x1f842d28ae50886 0x33e04980750646) (w 0x33c17ec41f15c9 0x24e259809300ea 0x1fc28c83c915e5 0x10cc21784fd0766)))) (q (q (q (w 0x1c6436886fd0d7a 0xccc3a787510e6e 0x1c041b780cf8c12 0x101c2c587df0fae) (w 0x296c3ea44698fba 0x155424289930586 0x23b41c284870942 0x183437084690fb2)) (q (w 0x134c10d899d0fce 0x1d405d85a10b4a 0x1f743f182650fd6 0x33a234c7db0126) (w 0x101c2c587df0fae 0xdbc13287eb00ea 0x24c3ee8af10fc6 0x86c0cd86ec819f))) (q (q (w 0x33c26985a70aa6 0x3543ec899d15e2 0x108423e847f11da 0x99403a80bb08d2) (w 0x33e3ed80930fba 0xc22203c3850ea5 0x1e7c34680e715a6 0x29cc3a4849d0e96)) (q (w 0x1dfc149812d0c12 0x110c20e88bd08fe 0x1fb419187e115ca 0x107457244698dc2) (w 0x1f9c30684688b8f 0x33c13287eb0b4a 0xbf403a80930fba 0x1f7203ac075019e)))))) (q (q (q (q (q (w 0x29844a484b5080e 0x234c266407580ea 0x182453a84728127 0xbf62a783c4819f) (w 0x2adc4ce85170bad 0xb5415d44078fd6 0x101c39a87370d06 0x35416187d515ca)) (q (w 0x86c2d4819b14d2 0x1fb42df841f0b4e 0xc8c1c385a10b86 0x1cd41a386d888d3) (w 0x16a44ce80ef0e6e 0x3be25a87eb0b42 0x1f7407783430875 0x16fc3f68469070a))) (q (q (w 0x107c2e184250842 0x15441b785a112f6 0x3be03a80bb09ba 0x1f9c306860f15f1) (w 0x1d426e87e101de 0x3be06a811480eb 0x172a234c01504f5 0x13bc28345bf89e6)) (q (w 0x172e27989208a0f 0x14b22e6c4f30b99 0x13bc295452d89de 0x14be277852e8a57) (w 0x15ea299c4ef0a65 0x13bc298457b89e2 0x172627985c88a63 0x14720d5c13d0355)))) (q (q (q (w 0x13ac2dc451d89ce 0xcd618883348b73 0x147a1bec31306f9 0x13ac2dd451f89ce) (w 0x16de27585b68b77 0x892114c13f0451 0x4ec0af4225827e 0x159e274856682bf)) (q (w 0xfd22b2c4e90ac9 0xc541f843f5862a 0xfce18a83f287e3 0x5820b1c13b02c5) (w 0x50426c41618276 0x135e0a084d689b3 0x2b2a26dc14109b5 0x12d454746a38152))) (q (q (w 0xda619d83688d6f 0x246a35ec2f1123d 0x4fc11346d185e6 0x1b6e48888e6844f) (w 0x25820cfc13d033d 0xc4c14a46ed896e 0x1bf625c8aac852b 0x2a1a380c4b51599)) (q (w 0x12d45494719862a 0x187e30f80008e67 0x2310c6210001 0x186400046178c2e) (w 0x630d80008c33 0x51230dc6470289 0x192c0a246478c92 0x192e32681448c93))))) (q (q (q (q (w 0xc6a0a2c64f0289 0x1a8418d464d8d3a 0xd76355835c8637 0xe6a327c6b30735) (w 0x1d54304439b8d6a 0x193e3a1864e8c13 0xd7231dc7370c75 0x1bbc321435d8e6e)) (q (w 0x18d634c86348c87 0x191231ec6990c79 0x1cec37946458d32 0x1a7639d86a68d33) (w 0x194a31fc73b0c7d 0x1cf430b46538e76 0x191e39e86468c2f 0x1862326c73d0c99))) (q (q (w 0x1cbc32446198e5e 0x1a7e397869e8c93 0x232bc7170cad 0x1c5c32540018e2e) (w 0xc6e38b831a8c97 0x187a350c6e50d91 0x1b9457a461f8dca 0x188634586208d4f)) (q (w 0x135a26cc31709b1 0xc5c26d44d7862e 0x136627284d889b7 0x136a26bc4e509ad) (w 0x13b427144db89ca 0x141e0c6850689c7 0x26922e4c4190b91 0xcac1de42f985f2)))) (q (q (q (w 0x1aae4c286b88d17 0x1682359c0d91565 0x3413d46b589be 0x1b2616983088d73) (w 0x1b9628c851b11b5 0xb1c377c1cb036d 0x233434646f38596 0x19c630f86708e2f)) (q (w 0x299a397c6bb0771 0x10642d34735882e 0x261c23b47378b46 0x1cf61c583bc8e77) (w 0x188a3a0c0e3058d 0xcb44dc474385c2 0x1d2638b830c8e8b 0x16923a5c4d30b4d))) (q (q (w 0x264089474f87c2 0x86c1f0874a8ea3 0x1d4e10d8a528e97 0x1f523aac21b11dd) (w 0xc243cf82d501ce 0xf8423f48d39502 0xd2422048e781aa 0xa5248dc0b111df)) (q (w 0x1a5c184491f87de 0x258656385fa9243 0xc3a4c1c7170611 0x163c23949878d2e) (w 0x15ea359c5fb0d66 0x15442ac89a5839e 0x296e04f843094a7 0x124c17186250bb5))))))) (q (q (q (q (q (q (w 0x1a9c38a46258b56 0x1472533c1c70aca 0x120253ac6470e0a 0x23a44ee4a87870a) (w 0x233434688d304fa 0x2a3e23d8ae291a7 0x462549c0af0231 0x26408a4aad8132)) (q (w 0xdbc23e4ab381aa 0x294e1c28a529597 0x1aca566c2d51159 0x13f2359c49301b2) (w 0x3c2204af38666 0x29de1bb8a7695eb 0x25ba57dc7e102a5 0xebc2644aff824e))) (q (q (w 0x2614499842f08e2 0x251454888c912a6 0x2c260c2851c960f 0x22a2585c8dd0bae) (w 0x12ac1944b0d87c2 0x2c3453b44a98952 0x2c4658284cc961f 0xf842a8836f08e1)) (q (w 0xc22589c07509ba 0x16ac5644b15825a 0x17ec0e38564962f 0x1c4c2b24b198bee) (w 0x17ec1e48a668acb 0x2c142d584cd0bee 0x1f5c3ef860d0fda 0x267454889630fce)))) (q (q (q (w 0x1c4e3f5844f08a6 0x2c6e19e85230a15 0x115c3bf8b0f0e25 0x23244998443133a) (w 0x2a243f647138fd6 0x258c3898a898c1a 0x251454889331166 0x1c4e3f387eb1192)) (q (w 0x1f9c389848d0e99 0x2c76195890c8e27 0xfca58dc4dd1635 0xb840a243f38106) (w 0x2c8658d80ba963f 0x11c2591c1f70619 0xeca1f9c6b707e6 0xebc27e46b7866a))) (q (q (w 0x1b1c37a83f309b6 0x17441e4831b0d4e 0x258c49985f7099a 0x2a444648a2d130a) (w 0x156c59087e3128a 0x1f943f487d70fbe 0x113c22b877f161e 0x2c8622184530892)) (q (w 0x145c2ea8b230b11 0xf1c2eac3af09fa 0x24cc58984cd0fc6 0x29e434b8a2d130a) (w 0x18244a28a911192 0x2432589c07507c2 0x136c5894b238692 0xca41c686a70dea))))) (q (q (q (q (w 0x1f7c3f0807507f2 0x2c3c3f287e90fae 0x114c22784570efe 0xfca589cb210886) (w 0xf2418d86c70baa 0x261449984cd078e 0x2a444648697145a 0x1f8c2698609128a)) (q (w 0x2c4c18e8b1b0ce6 0x1f7c58787e51642 0x1fa423683ad0fae 0x113c22484530886) (w 0x1fb458284570efe 0x1fac4ce87e70c1a 0x2c1453943f38e26 0x2be2587c3f30bab))) (q (q (w 0x9c1dc4b1389ba 0x25ac14a861308ea 0x1afc49984c90792 0xfac54888c9130a) (w 0x2c861998b0707c6 0xc7c1a58b130fc6 0x1f7c3f085690176 0x1c4c3f487bd0fae)) (q (w 0x1f6c58383e10fce 0x1c62589c3f3161e 0x132401683cb0792 0x1c3449984750a86) (w 0xddc54888c9130a 0x1f7c2ad8b130fca 0x2c3c3ed8b070f7a 0x13743f14b1387e6)))) (q (q (q (w 0xc741a586731642 0x1ef43eb87df00ea 0xf843f4846d075a 0xccc26c4b21960e) (w 0x9c01683b90a8e 0x1a9c4b586f50c26 0x11d426483cb0792 0x261438686bf1266)) (q (w 0x1f941bb8a911192 0xfac1f18b131642 0x1f7c58787db160e 0xfcc38987bd0fae) (w 0x1c4e26e855087e7 0x12ca583c7171261 0x16e21f9c3f3091a 0x133a587c5dd048a))) (q (q (w 0xfe42d04b13960a 0x2c3c2eb4b218b86 0x2c96056843e961f 0x168a593c33d0a25) (w 0x15d453f45c58b8a 0x57a2b4c3ad0ad2 0x14042ee817d04c6 0xc6c1e5851906ba)) (q (w 0x28b43eb87df0cae 0x1a9c58f417d9166 0x17e40c285190482 0xfd42d58a710bae) (w 0x1fb424c817d0d8e 0x1f5c3ef855b0ad2 0x22cc24387dd0f7a 0x10241f08a9112c6)))))) (q (q (q (q (q (w 0x254c217843300fe 0xeca131c333128a 0x18821aec3930722 0x14061db83b30056) (w 0x7dc1468b1f0615 0x14041e384c50b12 0x145c28c86a70d4a 0x16ac53885d7030a)) (q (w 0x1b1c1fa860d0fda 0x1fc131835d02fa 0x1afc21784330812 0x232434b89531166) (w 0x1f7c1998609128a 0xfcc3f587bd0fae 0x23720bec99d0fb6 0x14740a181850b72))) (q (q (w 0x1a9c382872b161e 0x50e4a288b30c9a 0x10bc219807f07e9 0x1c9c28b8b0e84c7) (w 0x1f8c26c86990a16 0x394089440989a6 0xfd428086ca8ad3 0x1fe217843300fe)) (q (w 0x13743f28acb0a7d 0x251445983e10db2 0x1fa43ee8a910e1a 0x148c45d45018656) (w 0x14fc3f240bb8176 0x98c19583af0176 0x25ac37a86c509b2 0x1f5c3ef83cb0d4e)))) (q (q (q (w 0x15d63f4855b0fc6 0x2ec24083a10711 0x15d403f832b01ca 0xeb43de87d70fd2) (w 0x1a9a2bac7e30fba 0xb8426781450796 0x17e4148828d0602 0x1e7c2ba85ab14e2)) (q (w 0x1fb424e8499092a 0x1f5c3ef855b0c1a 0x121c1f987eb0f7a 0x254c0be899d0fb6) (w 0x2a444b1870d128a 0x15d646489330d7e 0x1fe1e5832d00fd 0xf8432bc0e508fd))) (q (q (w 0x25144598b0a8d97 0x6ec1168afa8db3 0x16240a282770a4a 0x7dc0c0827d13ba) (w 0x16d42f9830b0612 0x1b2c21880990db2 0x1ef43ef83c7098a 0x254c3048697090e)) (q (w 0x12743cf87e3128a 0x47402185688e4f 0x39424045698132 0x10c42b483b506de) (w 0x133c36c85ef0a02 0x1364131879f0e4e 0x1c1437a86c5093a 0x1934353896b0286))))) (q (q (q (q (w 0x24cc3f184870fbe 0x1afc03f87dd0fd2 0x1ef44a289531192 0x1404218407f8fae) (w 0xed419585690812 0xe441ae879f099e 0x126424d83990726 0x1f8c24387dd00fe)) (q (w 0x1afc4a288b312a6 0x1b6203fc8c91266 0xeda0a1c64d0e0a 0xcb426784330ad2) (w 0x16ac3cf81430796 0x18343f6849d0932 0x1fac3eb87df00fe 0x26743ed83f30fba))) (q (q (w 0x1afc4a2895302fa 0x1fe2ba88c91266 0x1fe03f84950e99 0xc6a0beca1f04c5) (w 0xf8436380750696 0x1f5c3ef842f04c6 0xfec03a44098fd2 0x176a280c7e10652)) (q (w 0x1c142b4c5d71612 0x13c08b45758c9a 0x1fe03f87e68d8f 0x16542c9808507e1) (w 0xff458d807487e3 0x15ac1c185508e4f 0x50c1e58b1293bb 0x24cc3eb87df0b56)))) (q (q (q (w 0x2bf20a1c4f51192 0xc8c572846b0692 0xff43938a7f063a 0x1fac1d681430fd2) (w 0xfcc3ee807f090e 0xc2a0a1c4950932 0x51417085f9038a 0x1ef43ef84c5051a)) (q (w 0xecc015837c8e4f 0x13dc26a837d876e 0x1abc362872707e2 0x146434f86a712d6) (w 0x29c42d585d70a36 0x182434b87d70fbe 0x258c4a288b30e3e 0x126446486bf1522))) (q (q (w 0xff432b44f7892a 0x195e24e879f090e 0x1fac0a184f70fc5 0x1fc32b87e90852) (w 0x1d343f383f30fba 0x2c8c3f141438fce 0x13de22184570efe 0x13dc26a8b1d06f9)) (q (w 0x1f7c34f86af0982 0x1dfc229844f0fae 0xfc424c844308ae 0x2514464871f0d7e) (w 0x12642d5896b0d8a 0x114c21487d70fbe 0xe4429f44c1889e 0x130425943998732))))))))) (q (q (q (q (q (q (q (q (w 0x1fac0a183f300fe 0x13de1fe8ae48983 0x110c27b84c10fd1 0xfcc3ee807f0286) (w 0x258c4998a8880ff 0x251454888c91166 0x50e03f87e70fd6 0x1402203c4070fc5)) (q (w 0x2ec29187130706 0x16cc20440bb9176 0x137405d84070656 0x1fa43ed87dd0fd6) (w 0x188a05dc7e70fc6 0x614384855f0482 0x1b642fb85fb0bae 0x258c4a288b311ba))) (q (q (w 0x60c18341859522 0x157c0a282910bba 0x98c1d7853f0be2 0x25ac37a86c509b2) (w 0x6142da85b30d4e 0x1f5c3ef80bb0fca 0x1f6c1f987eb0f7a 0x254c30486970286)) (q (w 0x2a4438689451166 0x24cc26483c90796 0x17ea05dc07f1192 0x2a444b188dd0602) (w 0x6142d9817c830b 0x1f5c3ef80bb0666 0x50c3ed83f30fd6 0xf2c4a2895314e6)))) (q (q (q (w 0x232449984c90792 0x175205dc4b300fe 0x132a05dc0bb00fe 0x5f62fd81439252) (w 0x90618489350995 0x135c58c871b07e1 0x25ac37a87150d8a 0xcf448644078d4e)) (q (w 0xfdc203838d0652 0x1f7c3f085350206 0x112422984430fae 0x115c3bf87dd089e) (w 0x22a2203c4f50b56 0xb1c56944098886 0xf842cb821b11a6 0x16ac22b877f0206))) (q (q (w 0x131c16689450e3e 0x1b141f885370d6e 0x1574326896b0d52 0x258c35f85f70bf6) (w 0x251454888c90e3e 0x1f7c27a84070fca 0x112422987dd0fae 0x101e3f485ab089e)) (q (w 0x12ce35387151631 0x14d425983c91621 0x113c22987d70fbe 0x287c1f844b38b56) (w 0x12cc3f284d50aba 0x1c7c4b189330bee 0x1f8c4a28a911192 0x1f7c3f485ab080e))))) (q (q (q (q (w 0x113c22484530fae 0xfc41fe810287e3 0xfcc3ee899d00fe 0x1f9c3a687eb0176) (w 0x2ee1a0851480ff 0xb1a081c04f0225 0x2afa1a0c5a50c06 0xb4c57f43f18b96)) (q (w 0x1c4c1cf867287e7 0xd2421f440789ba 0xb2412682348967 0xccc21744c18596) (w 0x14de2e985fa8a03 0x12022aec2cd0bf5 0x8c413a43898712 0x1aa61758afa8c07))) (q (q (w 0xc22357c6230e59 0x128419446b784fa 0x2c08a46d9894a 0x1c9e072871b822e) (w 0x15442ac83a91349 0x192432d81aa8e9b 0x196e05884b28357 0x452469c33f116d)) (q (w 0x1ab44b5490d8162 0x17bc29f46ad86fa 0x24a609986c68bdf 0xf841b785ef0b25) (w 0x1e7c072847f0902 0x92c11b45ef893a 0x5dc4d2c27b04f2 0x11641944a1f815e)))) (q (q (q (w 0x15cc0da4acb88ba 0x12ca569c5510ab2 0x118c1944afd816a 0x100423e446388ca) (w 0x2bfe16a830888cb 0x2732584c2d51261 0xe0c54a49cd84fa 0x251438f8592952b)) (q (w 0xb9411582c69617 0x2c4e1b78556961f 0x25ba48fc3e7123d 0x24fc23a4b1985aa) (w 0xfa42804b1b8996 0x2ada32cc6590a03 0x2b542d14b1d89ba 0x8c40d882c495ab))) (q (q (w 0x2c8e0968b18963f 0x11f2490c2cd1241 0xca2594c3a90742 0x8c416343a5874a) (w 0x170411785a49657 0x1fe132807e965b 0x1aa2597c69b09b5 0xffc2d046a984a6)) (q (w 0x136c34c861a9663 0x1a2e1b7868a9667 0x45a359c2db0d65 0x11c259ac0570266) (w 0x255449e842f0d16 0x10c455984728d17 0x2ace08e8ad90d9a 0x29ca59bc3430a15)))))) (q (q (q (q (q (w 0x2ace1f488c91566 0x236a59cc1cf0369 0x191c3344b3b82f6 0x23cc21f46698406) (w 0xd0c45b48f3868a 0x2cfe49183c2967b 0x23ca52dc44b14b5 0x233437384cd078e)) (q (w 0x2d0603f87d9160a 0xf125a1c9231345 0xf1c0494b45868e 0x2d2636c8480968f) (w 0x2c14265844311e5 0x2324499807f0fb2 0x23cc1e38b1091e7 0x2b8a479c8c91266))) (q (q (w 0x2d0c2654b05870a 0x1f641f4868b0dce 0x2a3c240468b80fe 0x5f2476c38511da) (w 0x1fb42d589231326 0xce4476895d0db2 0x1f741c283bd0782 0x1f643f487e10d16)) (q (w 0xce646887db00fe 0x1b9c398873f1511 0x2c142bf87e68d17 0x2acc3ee83850aa2) (w 0x1f6c4ce833909c2 0x1fa403f87d911e6 0x2baa19cc2650fd6 0xd9c47848ed8686)))) (q (q (q (w 0xd0c59b88ed0b06 0x2d0c53948ed8fc2 0x132a479c07f0fb2 0x234447948c5918a) (w 0x1fc3ec88ed133a 0x23b619c84e304ca 0x2334345c68b0fcd 0x16ac586859291e7)) (q (w 0x1dfc3f3860d0fda 0x1c7c479844308ae 0x267434548f3928a 0x1f8c26a88cd11e6) (w 0x1fac19c87e511da 0x12ba19cc7e904ca 0x56c27f468b863e 0x8ec113415b8a36))) (q (q (w 0x23b602e811a8477 0x1cae353872b0b6d 0x144a479c39f1469 0x15c4d149238a2e) (w 0x28d608e8aac92bb 0x1572357c6af0b6d 0x105403a455d8b52 0xf561ea89ea80eb)) (q (w 0x1bc2132c2650fd5 0x110c2ea48b19162 0xc7419184668bab 0x2a262218a7293d7) (w 0x2cfa03ac07508cd 0x105435a4a8f86c2 0x2a3c2338075083e 0x1fc3ec8a891686))))) (q (q (q (q (w 0x175413285cf0672 0x1d7203ac44311a2 0x4b4097877f153e 0x267403f87d914e6) (w 0x99403a8b410b9e 0x9961cf8a4880eb 0x89219cc8cf0bb9 0x15742d244678cde)) (q (w 0x86c2d1455d858e 0x19be22484ce8bab 0x133c2eb83570ae9 0x151a2bac6e70e62) (w 0xf6419b41a98352 0x1f9c1fb832900ba 0x12041bf847f0fc2 0x121c24e879f01ca))) (q (q (w 0x12343ee807f0fb2 0x23b219bc0750fda 0x15d44aa84310132 0x13d430787eb0b56) (w 0x1f6c3f387d70fbe 0x39423f83e1066e 0x1fc3ec87dd090e 0x126424e879f0fd2)) (q (w 0x1fb403a848d092a 0x1c344e285ee87b3 0xe143f284d51522 0x12743cf80e50902) (w 0x1d424687dd090e 0xf622bac07f0fb2 0xcdc2ba87e30daa 0x1f7432b87ed0fd2)))) (q (q (q (w 0xcde03a87ed091a 0x5dc1ecc3470a25 0x10bc19588f68aeb 0x2b6426783c70d96) (w 0x1f6c46688c90dce 0x1e7c03f87d9066e 0x1fb424687dd093a 0xcdc36a8075090e)) (q (w 0xcde20a840280eb 0x23c203ac42700e9 0x1c8a2f7c50b06d6 0xf1c4d1465795b2) (w 0xfa421846b580ba 0x1b561f4842e8d97 0x1d40968a9f0efd 0x1d4557807f0fb2))) (q (q (w 0x1fe2d588b480eb 0x1c42467c9410571 0x127447547118d7e 0x23ae24e817c91a3) (w 0x5f624e812502f9 0x14ca47bc0a50231 0xfa4a0c36b0322 0x3642394a498746)) (q (w 0x2a3e22587da9513 0x137a478c4dd11e1 0x2a7e0d981f302ea 0x12dc08d80b10fe9) (w 0x2ace058811a955f 0x1d1c49984cb12be 0x201424e85ab0bf6 0x2b74171860f155e))))))) (q (q (q (q (q (q (w 0x18344004aaf9002 0x1274575c80715bb 0x27841e684cd1623 0x2cfe34a89330fe6) (w 0x110c5a0c345087d 0x25f64be84d10fea 0x1fd44af84b712dd 0x25f41e383c3068a)) (q (w 0x18343078807093a 0x4d43af8b3f1002 0x2cfe18586951266 0x1fd44af84b70995) (w 0x25f41e383c3068a 0x18343078807093a 0x1a54499880112fb 0x1e8424e88069687))) (q (q (w 0x1d7c40081330c1a 0xb243f74b4b879a 0x123458c4b4d859a 0x201c246896e9633) (w 0x90a5a7c60b150a 0x6040e183970822 0x201a0e1c0f301e2 0x13c48342438c1a)) (q (w 0x4bc096875f0f02 0x2c245a64397823a 0x66c0f244118616 0x104634b86670822) (w 0x121c24684810fed 0x1bc41da84cd06de 0x45408e84110d82 0x241e25f86088823)))) (q (q (q (w 0x1fbc17180e30f41 0x241c34b8b090616 0x2bac25f8411072e 0x1d7c1e681fd05ea) (w 0x16c02787f30fa6 0x1046021800b00ba 0x2b6a483c2d3160d 0x12744b74adb893a)) (q (w 0xe5c46a4b0785c6 0x2d461498804969b 0x1a5c4008a810c1e 0x127417a84cb0de2) (w 0x4d409987810f42 0xf3417a8b4c96a7 0x10fc3f9875f0886 0x2c02e804f001e))) (q (q (w 0x104620887f5142a 0x1104221832b0701 0x201a50ac4b9087a 0x1f4a5a6c8050c16) (w 0x1fba208c41100b6 0x11cc3fb80e91612 0x54a5aac0d507c2 0xb042d4820b04b6)) (q (w 0x7d40f982c3035a 0x28cc3f7817d0c22 0xb8c23080c9018a 0x11c3e981391612) (w 0x2d5421e8a150886 0x1bc43738697127a 0x4743fd849d099a 0x1e8403184110232))))) (q (q (q (q (w 0x25aa062cadd100e 0xcc3098503065e 0x3c403b858d0076 0xaec2fd85af01e6) (w 0xff43f7880305b6 0x18ac37c896301d2 0x1b9c37487f70c8a 0x127426787330de2)) (q (w 0xf8421f87fd0886 0x554519801502ea 0x1f4c0f881f30336 0x201c06281f703fa) (w 0x1efc3f887a115ba 0x46408e80d50ff2 0x115c380403b8822 0x18343078807100a))) (q (q (w 0x24dc58440779002 0x243c03b40c5891a 0x38c09887f70f02 0x46408e803b01ca) (w 0x440f9403b8822 0x7dc0fe87d300ef 0xb0638b86bc8577 0xe4c326862f0039)) (q (w 0x132c1ab840b030e 0x17742ed80c3099e 0x22cc31d89330862 0x1a34348869512aa) (w 0x1fc44028293061a 0x112c09684b70ff2 0x2a9c3d0401d8fea 0x201c3fb896f093a)))) (q (q (q (w 0x743058b4f150a 0x104425b812d0896 0x2c43fa810b0132 0x201a2c6c0a30f02) (w 0x123c305896f05c6 0x47c3fa844b003a 0x3a43d087f71296 0x2642c687ef01c6)) (q (w 0x7605187810162 0xe2a2c6c3c30fe5 0x20021ebc3c507ae 0x7446081f3041a) (w 0x763af84110022 0x1c2317c3970999 0x1234575463b800a 0x7cc46088c8926f))) (q (q (w 0x444a5c41103ee 0xf1c49b862f1266 0x104408581f70c76 0x285616d85fc8c5f) (w 0x252a317c4b50c5d 0x112c09084cf1266 0x443fa8781096e 0x2a9c3d080b10146)) (q (w 0x18ec1e3862f0fee 0x1044085801d03ee 0x66c0f8401d8ebe 0x18ee30788008c5f) (w 0xc24149894b900a 0x4d43c0811d0d2e 0x1e843f782d3121e 0x104400e81190266)))))) (q (q (q (q (q (w 0x12745a64a858ebe 0x2d3626784cd08ae 0xc245a58b430fe5 0x201422b82930996) (w 0x4d43c08b4d0c76 0x1fbc169890f023a 0x7408c81330f42 0x2a14378875f0822)) (q (w 0x11ec1e24a8581d2 0x1fd45a7ca41068a 0x7454289e1096e 0x105447a4a858822) (w 0x2d565208345087e 0x201c402845716a5 0x1f4c400860d0c1e 0x1e0408e841103e6))) (q (q (w 0x169a5abc1f7026a 0x200c0f88a9f0586 0x2d4c31283e10fa6 0x201422b82930e66) (w 0x354306860f100e 0x7dc09a8781023a 0x1e843fb848f096a 0x7408c813301d6)) (q (w 0x2004542875f0822 0x2a1622b894a8c4b 0x7408c81350f02 0x2baa5acc75f0822) (w 0x252c149830f05c6 0x252e26586f10d2e 0x4d43c0848f16b2 0x1d7c31281330f42)))) (q (q (q (w 0x104400e8119023a 0x2d2c54283f296b3 0x24cc5a68b430fe6 0x243c16989310d2a) (w 0x2d643fb80e90fde 0x4cc3d081350f02 0x46408e875f0c4a 0x1fd2312c411003a)) (q (w 0x2a164f084b716aa 0x10443fd801d0c4a 0x10443fd8a84803b 0x20044be87f28c4b) (w 0x257a4bec4cd079a 0x20043f9860f16aa 0x1fca542c7fb079a 0x10443fd8b550076))) (q (q (w 0x18ec4af4b43803a 0x742088a851686 0x89a31dc10b0c4a 0xadc0ff8201047e) (w 0x2bac16a8b230bf6 0x1e0439983eb07d2 0x38c09887ef121e 0x18ac00e80d50ff2)) (q (w 0x132c37489630de2 0x2a1608586250c76 0x92430986370119 0x1ccc1f583e302fa) (w 0x1914079803301e2 0x201c17184cb0de2 0x1e8409c80b715ba 0x1efc3f887f5150a))))) (q (q (q (q (w 0x189400e806301aa 0xea019c63b0216 0xcc5aa87f3079a 0x189400e84110ff6) (w 0x25f2019c9370216 0x201c24e82b911ae 0x20040f8860d0336 0x2cfc0fb81fd0fa6)) (q (w 0x243c3d0813905a6 0x1fdc07480e50fde 0x104408586250066 0xce00e806301aa) (w 0x1e843f7890f07e5 0x46415d8aa701d2 0x51201dc411003a 0xa2c147808f0072))) (q (q (w 0x18dc03480c3017e 0xa5430f86130036 0xf143f983cd06f2 0x11d41f583e306de) (w 0x24f401d87f70e66 0x1bc437386350c7a 0x1fe43df87f10996 0x7415d809901aa)) (q (w 0x1fd422584b70026 0x46405187810162 0x24dc00dc4110066 0x2a9c58887a08073) (w 0xcc00d80390fee 0x28c3c0401b8822 0x6c08e81190252 0x193a00dc411003a)))) (q (q (q (w 0x12441ba80350ac6 0x184c18d864b07ea 0x23c31b86390d8a 0x92420680790b56) (w 0x30421885db06a6 0x255445980190186 0x1b9c37486eb0c7a 0x12dc26786ed0de2)) (q (w 0xf342c640198896 0x20141498019078e 0x2004306860f100e 0x1fc4031813901da) (w 0x47404c87f90f7e 0x2c43fa8013022e 0x6c08d80a30f02 0x2d2c4a540198822))) (q (q (w 0x4741e383c30fe6 0x28c3c0844b0026 0x2c43fa84b716ae 0x4cc3d0811b0022) (w 0x6c08b80190ebe 0x8bc0a940338822 0x6b410483e10aba 0x1fbc0fa81f30862)) (q (w 0x127458487d31006 0x2643fd8b53155e 0x4cc3d0801116ae 0x1bc434b80190ebe) (w 0x1ba44b186e712aa 0x1e042258033099e 0x12dc08b811d0146 0x6c08d80b10fea)))))))) (q (q (q (q (q (q (q (w 0x29ca00ccaeb0822 0x204113403388ae 0x115c1498240806b 0xa3416f83088073) (w 0xc2412285fa8077 0x7ec30d406985be 0x275c584407983f2 0xe542b3408d85aa)) (q (w 0xb3c1458308811f 0x7e40fd8144817f 0x906074848482fb 0x916164824d0595) (w 0x1cca124c5ab0b25 0x10542d0424d891e 0x1440f942bb883e 0xd4e0d982c88637))) (q (q (w 0xffa1bac4dd0575 0xfa44c443f3882a 0x27440fa43f58daa 0x1841e1440d83e6) (w 0x132c49f84708823 0xccc3978500883f 0xfa439d85008923 0x154c1d083868a03)) (q (w 0x1fec0a9455d8ab2 0x8bc2e085a28acf 0x1706007843e8b1b 0x36417c46258232) (w 0x9e42f4843e8c6b 0xca420e847e8c6f 0x18ee008843e8c73 0x164a327c15503e9)))) (q (q (q (w 0x199c0f2472f938e 0xb4c4eb89308e77 0x7cc0fa81f70336 0x29aa46bc11d0c0e) (w 0x24de08e860703ee 0x88449b862f13d9 0x252e4a8830c8c5f 0xe924a8c337087d)) (q (w 0xd7c2428481082e 0x85c4fd840c874b 0x25f605880130022 0x169c2d082510465) (w 0x85c4d583c29313 0x228e45183c29357 0x271e1a28a41042e 0x4624e8c55f0bf1))) (q (q (w 0x16c4fc89d78162 0x168412885a693db 0x8cc2d34a6b87fa 0x26da535c3fd14d6) (w 0x9ec13c821b04fa 0x11841418786936f 0x1a0c33b8267143a 0xff44ef862f0442)) (q (w 0x55400a8a33087e 0x3544f6860711ae 0x3943d380e91016 0x12dc41980b10236) (w 0x18be25c89e900b6 0x10f451e83610c71 0x28f431c4a858882 0x278c50e89a08c73))))) (q (q (q (q (w 0x1e9c0b888d69343 0x3a4072810d1016 0x27b44f484b901aa 0x24624f6c62f13c2) (w 0x18bc4f089ed00b6 0x18be25b84b91066 0x21424f6c17304f1 0x441e181f30b0e)) (q (w 0x12dc08d80b10026 0x214a51ec62f00c2 0x53411985a7140e 0x213c3fa819b0372) (w 0x8842d38852940f 0x281c0f889370436 0xdbc1c2847b09be 0x5d43fa8217109a))) (q (q (w 0x1ea446b8171002a 0x39406a84b712e6 0x28f4074897d0232 0x85a46bc62f00c2) (w 0x235c1a28a4108f6 0x18451e80e912fa 0x2c44e348d78c5e 0xa0c4a5493780c2)) (q (w 0x216c49b88469297 0x12dc25a862f11ae 0x2c450c81188c5f 0x4b43c548d79222) (w 0x290420a843e92fb 0x17454949c7868a 0x5f40d1861e940f 0x1a5c31583070572)))) (q (q (q (w 0x189c381821f043a 0x189e0ae86070a06 0x86c110827b13c1 0x274e4e982b48e07) (w 0x28663038a5703c9 0x28f62ac8b390aa1 0x1384289857d107d 0x69452f85550ab2)) (q (w 0x12e431787d90336 0x15f40fe8a188afb 0xff44ef89a50032 0x3c3b2844108f6) (w 0x444405804f001a 0x10c46b80d501d2 0x18bc3ec84b71066 0x44600581150972))) (q (q (w 0x4422bec3430a29 0x189c50d411180ba 0x1104269832b0692 0x280c4ef83fd14d6) (w 0x462313c2d313c2 0xb4c4ec4a038222 0x3540748973034a 0x1f6c08b89d98c0e)) (q (w 0xe1442781210c5e 0x12dc4fc88d7078a 0x12dc4f84a198222 0x286455387a893e3) (w 0x28c009878913e2 0x44625b811111ae 0xe961e283a50781 0x12dc05781110fe9)))))) (q (q (q (q (q (w 0x44650180b11406 0x26da46bc9510881 0x15fc2aa49b7823a 0x42c4a68b548aff) (w 0x4440858b4f0222 0x25364e285968217 0x99a4f8c66703c5 0x42c5594a038442)) (q (w 0x13bc59b886a8217 0x228c5464a1989da 0x26ea451c343145e 0x144a4ddc31709ca) (w 0x12e441c4a2f8686 0xdac1b1843e94af 0x189e50e8626955f 0x20fa4dbc9b70221))) (q (q (w 0x1bc3b24aeb8972 0x7dc0328031078e 0x78c0f480f309a2 0x1a1c4a386431266) (w 0x127416d82f90d0a 0x297c0d2860d13ca 0x110c2708aeb147a 0x28cc31d847b07fa)) (q (w 0x5540038177002a 0x44408e8607136e 0x202c06a862f14c2 0x39425c87a701d2) (w 0xc608589e90236 0x44408e860f0c4d 0x27843178a6113d2 0x202c3e18821106e)))) (q (q (q (w 0xc441f84b90f4e 0x3544f480e901ca 0xc608584b90236 0xc2012c06b0049) (w 0x17a44f140318162 0xf842d58279087a 0x7a42cc859502aa 0x1a1434189470e3e)) (q (w 0x43c0218607056a 0x29840d281110062 0x1c0a032c2d50c5e 0xc40878065001a) (w 0x19650d84d50222 0x27844f7822113a5 0x181c0d282d500ca 0x18bc53080310086))) (q (q (w 0x26a42cc40659436 0x197c38689c50a8e 0x1302035c4d513de 0x10c4f0806b0336) (w 0x29840888031021a 0x1ae4f489df0c5e 0xb3400686b704f1 0x43408e86070592)) (q (w 0x27940328a1700d6 0xf842cc87250d2e 0xc4088810f15ea 0x3ce4ef8a1b09aa) (w 0x44408e86070611 0x18dc4f1410b84fa 0x110c08585f10bb6 0x3c13c843f04fa))))) (q (q (q (q (w 0x66c0f4854102aa 0x199c387873101e6 0x1c9439089ad0d2e 0x10c303806b0b32) (w 0x2bd41f0862f14c2 0x13540188111021e 0x277c0328a171436 0x86c379406b93ca)) (q (w 0x277c0328a1700d6 0x444018810d0c5e 0x2baa032c53513ca 0x198445989a10c1e) (w 0x2784221806b93de 0x34007827b087e 0x10c10d82cb0336 0x286c3178a61021a))) (q (q (w 0x2bd41fe89e513be 0x27a40188111021e 0x9ec03589e081e7 0x286c3178a610086) (w 0x66c1fe89e513be 0x3c21f8443001a 0xc408789e915ea 0x1d34240406b8222)) (q (w 0x2684565860f0706 0x27844f786611166 0x18bc530810d0086 0x13844ef8a1b14ae) (w 0xff40328a5f13ca 0xc4088810f15ea 0x278a085c44313d2 0x9f40a9829d148a)))) (q (q (q (w 0x1ac08582790456 0x34007843f0886 0xf8452b819b0362 0x19452f89e513be) (w 0x4440878af507fa 0x1ae07989e90062 0x1cfc2fc855b0aa5 0xf842d58597135a)) (q (w 0x3cc4f284e113be 0x297c03582c9059a 0x43c57a83fd00ca 0x444018810d13d2) (w 0x12041d4855681e7 0x75c2bd410b8706 0x278c307810b0aa6 0x43403582c901e6))) (q (q (w 0xff40328a5f09c2 0xc4088810f15ea 0x2b2c2e0406b93d2 0x13840328a5f0216) (w 0x2bd452b810d07fa 0x444018810f13d2 0x88450e867480cb 0x18bc530860702ba)) (q (w 0x42e00689a481e7 0x3ce4f185ab01e5 0x1940cd89d303d1 0x27840ae822101e6) (w 0x1ac50b82d50216 0x2984021860713ca 0x277c1f08a1b0c5e 0x4440878af507fa))))))) (q (q (q (q (q (w 0x2baa032c9e90062 0x1452032c0650c1a 0x273a035c00d001e 0x138a079c3e10436) (w 0x3c035844107fa 0x10f419e863885f3 0x1cbc2eb44d18882 0x144c22184d30a2e)) (q (w 0x3400784b300d6 0xf841fe89df0b56 0x295c087810d09a2 0x278c032860d13ca) (w 0x44401889e90c1e 0x144c2f286108aaf 0x12cc007800d0aae 0x444018810f00ca))) (q (q (w 0x144c55783288aaf 0x3c2ab82f90946 0x19426883f7001a 0x43c08689e914ae) (w 0xc2a032c1110062 0x192087c1fd05aa 0x2522018c03100ba 0x1202032c0310c5e)) (q (w 0x145217cc0e5094e 0x27ec1d244a38026 0x3a442584d193f2 0x24422abc0311222) (w 0x9e2268c03109a2 0x105c2004627815e 0x3a437782ca8c6f 0xc425b88508c73)))) (q (q (q (w 0x27ec2bf83c08cbf 0x15fe01889f90cbe 0xf7404681fd0ecd 0x27ec2bf83c10336) (w 0x215c032811d0c0e 0x27e432f860d096e 0x25cc088810d01aa 0x436018891101d2)) (q (w 0x6944ec8a0f0119 0x25cc3d4810d109e 0x181c06a80e901ca 0x215c0328111023a) (w 0x12dc42a89110c1a 0x43632f80310c1e 0x15c1ee86150235 0x55c10e861a8aff))) (q (q (w 0x2042af87f50c26 0x78c15a85431546 0x22fc33f870b06de 0x10c022868d074a) (w 0x7f44e5810f011a 0xb540d2857f0ece 0x1f14425811d0c0e 0x183442b88491046)) (q (w 0x86c31c82c6808b 0xc34346894f04d2 0x2a8c04c87f512b2 0x181c02e811d0236) (w 0x1742ab408d83fa 0x183c032862f011a 0x197c086857f0ece 0x12dc08889f91222))))) (q (q (q (w 0x174268408d8062 0x2344b98045109e 0x19448889f90222 0xc425b884b0cbe) (w 0xcec5064031821a 0x196290850c808b 0xbdc10e82d70569 0x43602e89a2811b)) (q (w 0x7d4088c2c304f5 0x35c04380f085af 0x154c1d0855885ef 0x134619983b68743) (w 0x1d2290c66303d1 0x4bc3b945578062 0x18be24e84ca8aff 0xb2231cc56d0aa5))) (w 0x2844304465f81d2 0x11d2331c2d50cc3 0x19d6303848f159e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(12,1490998),(13,12215083062),(14,100065960443920),(18,7711639835105849180297),(24,95),(25,4464535454784380207129),(26,282280554095039643588122443803),(28,36573474445593644535906329),(29,11806479223652149010464),(34,132505044328590),(50,1121528813870399654),(52,114859759342597480827494432),(53,15503999119),(58,95663820357678),(59,96768768532622),(60,14315123789751940145186),(63,309521584070535899066608844832),(70,11585118260682304167978),(71,1639378441399312428),(73,423388947876921376),(93,127008761258150),(95,11806195462790160056345),(98,37782400260714569620914208),(103,3468402267056396288026),(119,10738647067),(121,13651540972481123655795),(129,87971266216081),(133,1089973376687194255),(134,15503851727),(135,96718677534444377008766993),(136,6899906536318566621334),(161,1715923141249400864),(162,14905419600110310195234),(173,13208413748962376736809),(175,1324087980348211239),(176,1324114368627277863),(177,1324114369164148775),(190,14905419600110645796898),(191,59485042142221567771490259805801693194),(194,309521584107456425306345685025),(207,264949393987766175309473579026),(212,13355924648406880313355),(213,2150183021712667094620374800023562),(225,212523165492200682788326650029407069528578917757329434),(266,131953275027600),(267,113813011087535),(274,11289668611578937106450),(275,282280554095039643588122443794),(276,11289920815357093109778),(285,282280554205729115229634494482),(288,120410617757883),(289,132503365976118),(290,102816485294234),(292,13651153631026661310546),(294,3357703783264471457818),(305,6937420966373282454330931436748870),(306,1026942225236975816),(330,247615514018881117783834509330),(338,136351858475181),(339,136351858475160),(340,11806195461140489961489),(349,133605831155925),(350,3468267141473241481242),(352,4612109390881181073456),(363,56524034363536096271450254),(379,703177750965524787600633831443),(380,139102919409821),(382,8670992145571644792974),(397,96768768655505),(410,1468229559387750471),(411,133055538471123),(412,4464580491881910616120),(416,76473524203656097062863002),(425,1058449279075868826),(430,12322848430735546228806),(436,7711671379547378729110),(442,1094503917571219669),(446,6775141880085588885621298107613254),(448,28413003748232164083499022),(452,8634067138824441004186),(459,12214255649),(460,1630361895557636173),(461,126941195970631135958482956),(464,129207784546474),(466,8412701699742960402574),(477,1139545412208287850),(479,114363102478503),(490,1085492868750647503),(491,70730204169238078947467406),(492,127558852665510),(493,1058448728514674830),(504,9298276040561604878514),(505,119861331804371),(506,284754622187009192525403045914),(515,73450951463264434129682638),(516,118211594100825),(518,1053944579131490446),(520,114363102445743),(527,28413151371729298268962848),(531,16979968046),(559,7933005263191407755400),(561,1121521666105114777),(562,8929215044004330766538),(563,14757656497436332810258),(564,109413689344150),(584,2332732148481149351820365128089614),(591,13355925646),(593,127008760971415),(596,1139536064882999453),(600,138553297944732),(601,127008090284182),(608,1089973926376063130),(616,100949106390486919353589774),(619,194620672491619),(620,194621209362531),(621,194621209395299),(623,15705358563),(624,16242229475),(625,16242262243),(635,133605361385687),(640,2332732148481149351820365128089626),(643,136355079839911),(644,133056142303399),(647,1040455772025438313),(654,1621353597059530792),(655,1621361843598065704),(656,3468267134875634810894),(661,1117024664621465800),(662,1117024664621465768),(663,1080992019110232232),(664,1117020816129196200),(665,1117024664621220008),(667,114852565094394337404878905),(683,11677450286),(686,1058470171877425322),(690,1783485382936592428),(691,819754099772031030),(692,113652309244507546731610184),(698,127558852665527),(700,1135037413930401964),(701,1135039063399170220),(702,1040455773166624934),(703,16107307041),(710,1121529913046163637),(731,13724918087124272185396),(732,13724936101522781667380),(733,13724936103172250435636),(735,1135041812513849524),(736,118761685434511),(738,1139544311555596466),(739,121510465020114),(740,136355885244595),(741,1135043461982617785),(742,1135043461982617780),(746,134156727894067),(759,74962256293719262833090758),(769,1094477526137757862),(772,28991799358),(777,1751936541212688394),(778,114363102060686),(779,1769950939722170378),(780,1787965338231652362),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(783,1823994135250616330),(784,1842008533760098314),(785,15089887040847405711394),(786,118761685516438),(787,12349530278),(788,2810167),(789,3547451),(790,309517654286876930768894509116),(791,12987070829527897997341),(794,94905289007702009469853725),(795,133055739773139),(796,1085496717980573866),(797,118761685827751),(798,3547417),(799,3186971),(801,3514653),(802,3547421),(803,14499591230488700059682),(804,14647165183078376472610),(805,14794739135668052885538),(806,14499591248083033849922),(807,96218677100583),(808,133606032556210),(809,3186983),(811,3039575),(812,284757342343890301735884415038),(813,15503917271),(814,18740564029514220810010638),(815,120409141239978),(816,3468267142023601340458),(817,4612109390881181024298),(819,3547439),(820,247603725700719154157431570448),(822,3186995),(823,12987052815129321799712),(824,1382641371768307722),(825,8707921672962785788108),(826,27506014208585616442236954),(827,3449143),(828,1058466322848465038),(830,3547447),(831,3383611),(832,3468267142023601340442),(836,14020088512500852293692),(837,995415378108162204),(839,37783211921947516931080224),(841,18740564029514220541575182),(843,3547457),(844,3187043),(845,13097638698481107927106),(846,3187015),(847,14647165200672710262850),(848,3318099),(849,12282306713),(850,15052993570294320398402),(851,14942313105852063088706),(852,76471531802160004332847150),(853,2842959),(854,3724368744495445259213762556098501381221564482),(855,2434178864865468816020628893401122),(857,63145348290970495287153816260730904605),(858,15503843409),(860,100617260548239),(861,2810191),(862,1441220604195176496),(863,3514703),(866,3187027),(867,10738679953),(868,11806195462790361382941),(869,103367400751576146292432918),(870,3514715),(872,1396182408629731366),(874,103367400751576146292432966),(876,1026942225773822109),(877,12987489730268840796240),(880,133602676686911),(882,20106703344301110340738612848971055138),(886,3247018814125625311254),(889,1053945129088696474),(892,3383655),(894,3246987288378746650656),(895,94904919870141509616984090),(896,562999987106463776),(901,3383659),(902,3416427),(903,3481963),(904,2974031),(905,1094504467595583690),(907,21542715454),(908,247615514129579597174357114890),(909,1310874),(910,34760417784597621097512998),(911,3449203),(915,14698152093),(917,2434178864865468816033824912195636),(921,3394610785512663023642),(922,133605831188693),(923,133605831123122),(925,15975159617400802197518),(926,8634058125577939419334),(928,103366643826845),(929,123617277192007761833295906),(930,16617114724944771795730637837180223498),(932,423372453591777312),(933,133597307232307),(934,9298240006267967611082),(935,134156727500883),(936,87971266150423),(937,134156726853683),(938,100615380738099),(1103,1094495120471548102),(1104,1504246261309063238),(1105,8523422700980246069390),(1106,131956026343517),(1107,113813011112078),(1108,118761685926041),(1109,1117019161626460249),(1110,423372453860212768),(1111,136355549216857),(1112,1589804757080735776),(1113,3449209),(1114,36574286084318489246892064),(1115,14497276102),(1116,1117012018828288152),(1117,1094503917638443206),(1118,1026940026482163865),(1119,3383599),(1120,12215238719),(1121,1544786355409322016),(1122,1697908742739918880),(1123,36574286111354382004453408),(1124,28723363902),(1125,23287545918),(1126,27716730942),(1127,12802319643320634392602),(1128,37782916783063830483959837),(1129,14497276105),(1130,423386748853665824),(1131,1089990971021115542),(1132,16309330098),(1133,2028448957264014187371642338213922),(1134,4464634535077439062072),(1135,3468267139824309649430),(1136,3481959),(1137,1914086473058533414),(1138,114363102445735),(1139,120960976576539),(1140,101167352135833),(1141,37783211930969009836785693),(1142,13892796566),(1143,127008023134358),(1144,614091710584585833374241325254),(1145,1026942225639629000),(1146,8412692695292820635790),(1147,100616052613262),(1148,1360113478899384334),(1149,1026937277300465809),(1150,13355974798),(1151,131951864815675),(1152,114363101986887),(1153,1058448729051619470),(1154,91277699689437103546294314),(1155,3468267141473107181597),(1156,1058459724436398255),(1157,1094478076094898346),(1158,14429716634),(1159,12483739711),(1161,1040440377856114857),(1162,12483674175),(1163,127558852591791),(1164,118209782169742),(1165,15503909074),(1166,1094498968695120022),(1167,284756435538809092576119423010),(1168,1950162546661457952),(1169,127006881923177),(1170,2629947),(1171,1044962122311065775),(1172,10537353361),(1173,720660613042978870),(1174,113811198836890),(1175,102816753819802),(1176,1441184870067208224),(1177,3514721),(1178,2892097),(1179,125358755668143),(1180,3481935),(1181,2744623),(1182,3383643),(1183,2892123),(1184,1117024664621359281),(1185,3416379),(1186,28186492990),(1187,3481903),(1189,18740379562068535241023510),(1190,1878064824006098994),(1191,3383607),(1192,8929206034605851328662),(1193,3449175),(1194,3383639),(1195,3468267135425726169102),(1196,1117010367546572857),(1197,1040432131183337622),(1198,127007553347729),(1199,1117010367546597430),(1200,4612208487667383910460),(1201,3416445),(1202,1121496924475826326),(1203,113811266068650),(1204,963869287847886934),(1205,14315123807345938333762),(1206,1135006073687965820),(1207,28413151358204204259082272),(1208,120409073827982),(1210,1062978718233223343),(1211,113811198787734),(1212,1139547611231699122),(1213,1094504467595583658),(1214,119856968712225),(1215,3383631),(1216,2892111),(1217,423372453860278304),(1218,3416411),(1219,1950091627758747680),(1220,1094498968359354550),(1221,1085494517078286505),(1222,1040432130981970062),(1223,138548934582331),(1224,4612109390880442679325),(1225,1135002774078464046),(1226,116560246309013),(1227,16309330130),(1228,4612109405175033364509),(1229,8855414550312466382990),(1230,1117010367009726510),(1231,131955691233424),(1233,127007553347726),(1234,1089973376687325334),(1235,120410080493651),(1237,8634058125027579388046),(1238,3383667),(1239,86321998798998),(1240,118208037339289),(1241,1053962723422486682),(1242,11843088951487737774106),(1244,247613398103517356855681761290),(1245,29922832695026113986052106),(1246,1693481561117065272),(1247,837748151007264784),(1248,1693419988129865753),(1249,102816283836477),(1250,3416435),(1251,118211795869846),(1252,91277847263391892178780174),(1254,824250001340702771),(1255,13651153631026661179442),(1256,14020088509751536091181),(1258,136349642858551),(1259,14429716622),(1261,9150422825756194070571),(1262,1085496717980950733),(1267,120960977617083),(1269,136354006221005),(1270,1040432681274695830),(1272,15975159617400802197542),(1273,1062978719844098255),(1274,13208332681418425950255),(1275,13892845718),(1278,11806461176817576706080),(1279,1589837195895308344),(1280,1058448728581857422),(1281,93695994050526330485137446),(1282,9335079442422691348680),(1283,13893034144),(1284,103915594293390),(1285,96218677321870),(1289,7637654692730221281423),(1290,14020088505352482938909),(1292,125908511481958),(1295,133056410632375),(1296,1693488158186602552),(1297,9298086821201158496334),(1298,131951059410991),(1299,131953073455153),(1300,13892903066),(1301,1094495120404332698),(1302,3449191),(1303,1044962121573064870),(1304,118211594215574),(1305,14430126247),(1306,9529729047),(1307,114363102478511),(1308,118761685573782),(1309,118211594494102),(1310,1058470170803519662),(1311,1080963428250878096),(1312,118211594543254),(1313,1116994424494465176),(1315,13893189830),(1316,111611974123661),(1317,824256049930616982),(1318,13872496542762007986201),(1319,113643639274792352479641625),(1320,2028404386284037923462673126932490),(1321,76171182131347190535807180),(1322,1094477526070509718),(1324,1094477526070542490),(1325,12617996332616565317657),(1326,101167352135847),(1329,1094495120471548054),(1330,1026938926232289433),(1331,269902968788159846498022473789),(1332,1094498968963555482),(1333,8966135553749580988598),(1334,8154384215269987958920),(1335,1094498968359362743),(1336,37783396492988639521259576),(1337,423388948413792288),(1338,259998239548003133278107533346),(1339,32342234076958386819817534),(1340,562999986703908926),(1341,127007620407462),(1342,1099011915513651410),(1343,8634067138824709456076),(1344,11806479191216153165853),(1345,120409141239986),(1346,8412701704141543784598),(1347,1058466873409659034),(1348,104575551798932480008347677),(1349,68916704768358342830153928),(1350,1040449725517127830),(1351,963865983741968409),(1352,27918057534),(1353,12282232974),(1354,1139539913509396685),(1355,1139539913509298381),(1356,114363102445713),(1357,84122707042446),(1358,118211392774289),(1359,8375664079363223412878),(1360,1099011914909311159),(1361,12282183822),(1362,113812004118673),(1363,120407261945998),(1364,423388948413792281),(1365,6604357750841611313174),(1366,10738581527),(1367,128107534688406),(1368,28454928446),(1369,14429667470),(1370,1396146674501828630),(1371,15571149026),(1372,12986931214640310984736),(1373,12987052815129656950809),(1374,13892845721),(1375,12349530290),(1376,783705505436131374),(1377,6973711528656282279982),(1378,3468267142023601274906),(1379,25569247294),(1380,4612208495364099768382),(1381,1121521666105204940),(1382,4612109390881181007904),(1384,109413689344166),(1385,8670987640872774353070),(1386,75264598406563314047271062),(1387,10335993889),(1388,3514711),(1389,37782400247193874932695069),(1390,16980033590),(1391,36573474423075646063656985),(1392,10067492897),(1393,13960339658),(1394,14497276114),(1395,1044962122311065769),(1396,127008761307302),(1398,13892821145),(1399,8855486620552901755047),(1400,120408201453631),(1401,13208337187768711700559),(1402,118211594076303),(1403,1058466873409683661),(1404,76171477315282266889027794),(1405,810743601982406702),(1406,127008090284215),(1407,11806479191216354689056),(1408,10738647185),(1409,14429716625),(1410,129207314809039),(1411,37782400247193874395824157),(1412,1441220604195110944),(1413,4280162592940142247998),(1414,118761685459027),(1415,842273747780214938),(1417,1062978719843696715),(1418,1441185969646010393),(1419,37783396492996336505552958),(1420,309513422935809784781553926176),(1421,28413151371729297731747866),(1422,133606435258599),(1423,8966176069101918019757),(1424,1139544311555875029),(1426,972895730301067417),(1427,1044962121573015718),(1428,130306826453197),(1429,1094478076094898330),(1430,1121529911972421813),(1431,282282369181081207639739269186),(1432,9003105606939157643476),(1433,282282369181081190045405478946),(1434,113809990828177),(1437,16617053857906804222948496783695994914),(1438,127008090284239),(1440,118761685901462),(1442,127007486197902),(1443,941304005341462560),(1444,8412701696994047139994),(1448,1116992766971658265),(1450,1026938926433222798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2a341c81302a5 0x16c08c468581d2 0xed235bc0a30d0f 0x24cc39146ab8d56) (w 0x1c0e22487328ddf 0x1cbe0f8800d03dd 0x1f0e0b880a904f5 0x172e2d187370b95)) (q (w 0x19d61bb83cd0ce9 0x81c41bc05b03e5 0x252606481189223 0x23142ed48a99152) (w 0x19d60928674918b 0x14324b9c4dd0a29 0x94c16249a189ba 0x63c0c581ee9353))) (q (q (w 0x272e09a8b00936f 0x28824e9c32b0a29 0xfa438149d99166 0x277e47186de8e07) (w 0x10324f0c41707fd 0x154a4f1c1f5035e 0x16c08d49e58ae2 0x6b450482c893d3)) (q (w 0x22cc49185dc93df 0x12cc4ce84cf0dd6 0xe024fcc7eb0c0e 0x181c3ed899d0666) (w 0x3c4fc87e3087e 0xf344fcc043001a 0x47409a80c90eba 0x1f6414f827d022a)))) (q (q (q (w 0x46c4f482f500ba 0x2836179801893f7 0x26a24fdc0a313f6 0xf8439949a98496) (w 0x27ec179801a941f 0x28461e6883e8037 0x285e246848f0f75 0x286e00d817103e9)) (q (w 0x286a50ec519165d 0x283c57a4a1b80b6 0x1c0c4fc87db0886 0x48c3f4848f079a) (w 0x343ec875d14aa 0x35413e805d009e 0x6c14f87eb014a 0x38c3cf8af10fba))) (q (q (w 0x286c17a89fb122a 0x272c56084cc93f3 0x181c239893d0dce 0x22a605288a8941f) (w 0x1bac11889d90b49 0x26741f484cb0fd2 0x181c1f088a90fb6 0x123c14f87eb04fa)) (q (w 0x6c0938af10fba 0x27ec48a80e30f3e 0x2d043ec49d985ea 0x1ccc5078443133a) (w 0x27e4247812713b2 0x24543ee80e30f3e 0x35417a8a1b15e2 0x6c052829f13f6))))) (q (q (q (q (w 0x123c093870293f3 0x21ec3d7885b10ee 0x2940b8815314aa 0x3a407182f515f6) (w 0x35417889690d06 0x49c4ce87328e07 0x1f7406a89d9091e 0xbd4071879f01d2)) (q (w 0xa6c4fc8703035a 0x27ec00d8297053e 0x1f6433a875c93b3 0x1f944ec805d009e) (w 0x6c40d687dd0f3e 0x35417a80e901c6 0xa7c14d89f90e06 0x19d64fd801b052e))) (q (q (w 0x19d448a8171106d 0xa7c14d87030392 0x27e44fd801b052e 0x344a4863a8ceb) (w 0x294161827b002a 0x22a41fe80ea8e07 0x1adc02d82370262 0x1c0c48a82970f86)) (q (w 0x27ec00d89f90cea 0x8de22b824c8037 0x19d63dc84570ef5 0x1c0e43284570f15) (w 0x1f743cf82370efd 0x2abc29842378fd6 0x276600d81389153 0xe0630383cd0701)))) (q (q (q (w 0xaac0b8824b04f5 0x24524fcc01b122a 0x20de0c7818b106e 0x27e641b80b313f1) (w 0x16824fdc2f10d05 0x27ea507c43d0bc6 0x24540b8805b13c6 0x27e641b89f90532)) (q (w 0x13624fdc48f0f45 0x243a50dc6230dee 0x544a849f993f2 0xbcc00e4a219466) (w 0x7602d80b10236 0x74522c17105ad 0x27e402d80b10236 0x295e05889e8803b))) (q (q (w 0x7600e806313b1 0x295a4ecc17104f5 0x27e400e8a5f81c6 0x298602d89d6803b) (w 0x2982560c0b30d0d 0x1234399401d803a 0x2b3e17987f694c3 0x1cca575c2f515f5)) (q (w 0x110c17a87dd1586 0x4641f0843f023a 0x3a40068a33002a 0x9bc16582c501aa) (w 0x7446080b313f2 0x170620a85c09587 0x133c2cbc6ef0b2d 0x1fa43ec85ab079a)))))) (q (q (q (q (q (w 0xbd43f5875d0fda 0x174007843f0886 0xba41768aeb053a 0x295430383e10272) (w 0x45408e824b0436 0x9ec15f811b009e 0x23044fc801b0166 0xafc08d8af5003a)) (q (w 0x2304059827b13f2 0x12c1db46ef803a 0x247c30c83cb0c66 0x25fc49e847506f2) (w 0x123c1f784cb0dce 0x1fa43ec879f049a 0x1f7c3eb87bd0fba 0x110c19582f50c0e))) (q (q (w 0x12e21e84411482 0x166426a85590fc9 0x123c23986dd0e3e 0x1f8c3ee87e90f3e) (w 0x2a2c57e84e105ea 0xc9c1918415138e 0x12c1f08403063e 0x3a4071813900c6)) (q (w 0x46448c811d01aa 0x86c4fc8a550c0e 0x2cc00d8ac304f6 0x1702025c01d1182) (w 0x197c57a84030166 0x2b0c52a86ef0096 0x7446080b313f2 0xb0c519827a8097)))) (q (q (q (w 0x2cc220800f1232 0x73436c81068b83 0x2bac09c845d029e 0x165a22ec01b0556) (w 0x1fb43f584cb0b56 0x121c25382f50fd2 0x11ac18e803f020e 0x4e4221811d0c0e)) (q (w 0x25422e8147053a 0x1bbc201821b0496 0x3420a8a5504f6 0x46c027800f087e) (w 0x17041f080b3022a 0x27e400e88c10096 0xbd411b403f8036 0x137a11bc11d0036))) (q (q (w 0xa6456a8aeb0362 0x46420a8403046e 0x62c00a800d087e 0x38c161827b02ee) (w 0xf8401f80d501d2 0x2304059804b0b82 0x46a00ec01d13f2 0x219a01fc0b1001e)) (q (w 0x12e50b87ab093a 0x1b2a11bca231081 0x13543fe445d9186 0xde41b88718894f) (w 0x165e17382c486e3 0x159a2aec1b30ab9 0xbcc3d045c185e6 0x1bbe00883da8c67))))) (q (q (q (q (w 0x54a3a7c5a90e9d 0xbcc40348c3936e 0x288e0ba81f293f3 0x59c18d4a8b80d6) (w 0x7b602881ec8637 0x1da561c20902ce 0x6bc31c40778016 0x51c0dc89b695e3)) (q (w 0x10bc35d83b2936f 0x1a7634e861a8767 0x2cea35dc04303e1 0xbcc5544afb871e) (w 0xddc23a4afd8062 0x2c8e073847e9623 0x22ea58cc0311631 0x14321b0c36b06c2))) (q (q (w 0x24ec0f34b2f8a52 0x2cde2f382789277 0x16e2336c66d0c35 0xe141e04b398e5a) (w 0x4b414187489677 0x13544718ab0967f 0x2d0e1b3853291c7 0x16c0578171002d)) (q (w 0x112422587989697 0x215422b8788969b 0x112c4194b4f969a 0x112c3c94b538f0e) (w 0x2d66225879696af 0xfa436586570b31 0x6440c681f28caf 0x1bb619986ec96b7)))) (q (q (q (w 0xddc26a89df08ed 0xbcc3fa49df8c0e 0x121c23f804a96bb 0x12340c2870096bf) (w 0xfce21b83f2830b 0x1b2a21bc4ef15dd 0x28c4e546cb8976 0x2fe17880be9397)) (q (w 0x2be24ddc1411375 0x13ac3954997932e 0x196625e86588e57 0x2c1a087c2f5021d) (w 0x2c57a4aef824e 0x140625e850095f3 0x1972062c4b50189 0xbc4566465d85ea))) (q (q (w 0x252e179894a959b 0x1b92331c2f10cc5 0x12fc1d946e589ce 0x2c1e1798b3e8767) (w 0x1b5252dc4b714b5 0x12f453b46d58976 0xe6096803894ef 0x12421fac4bb07e9)) (q (w 0x1844d54491897e 0xf3402383b6967f 0x168a5b0c4b70666 0x26922e6c7370b9a) (w 0x4408c4b6382e2 0x9361f4824c96cb 0x132a5b3c48708fd 0x181c4684b699266))))))) (q (q (q (q (q (q (w 0x21141e6877891a3 0x1d641e687a696d7 0x23ae30388ea96db 0x2dbe28680bb0a65) (w 0x154a5b8c0a50229 0x5c43134b73836a 0x2c6e2478b1a96eb 0x15ea5bbc05f0c29)) (q (w 0x9ca5bcc5530742 0x54a139c171015e 0x16ac42b4b7b90f6 0xddc2a34b7d90a6) (w 0x1bb61e686ec96ff 0x9da58dc6071635 0x6cc3974b81803a 0x7cc28383c29707))) (q (q (w 0x2e1605682768a0f 0x164a5c3c2310b95 0x16ac43f4b8987d2 0x54c5c5c87b10ee) (w 0x2e3e2768152971b 0x16fa5c8c22b02a5 0x124c4324b938832 0x106412d4b958f72)) (q (w 0x16ac402425b8836 0x2d1602f8b448833 0x12025cbc3fd0b41 0xba41644b9981ce) (w 0x8340f84b9b9722 0x2e6e5cd82ca973b 0x180a5cfc01304f1 0x9da301c23114ba)))) (q (q (q (w 0x2976008816b1722 0x9e2287c32b0a1d 0x154a5d0c00d0016 0x9d25d1cb7903a6) (w 0xf845b34ba582e6 0x9e40b68b9096cf 0x2b1c3444ba784ee 0x11cc3a785fa9753)) (q (w 0x2334366873f0e9f 0x2cc4f64bab9192 0x2ebe1108268975b 0x2ec614c829d171d) (w 0x54a5d9c2e7058d 0x5743f94bb58f1e 0x245403a4bb79076 0xc401987829773))) (q (q (w 0x49409087568067 0x280e1788a02824b 0x18225ddc86b02a5 0x57444349f193e2) (w 0xff45424bbd900a 0xd8c1b5889e950b 0xd7c1b2889e86d7 0xdac47984f686bf)) (q (w 0xd961fe847f1456 0x7d21b5c2f10d01 0x16a43a9468180b6 0x28b42ec86d109fe) (w 0x17123a9c8b30cee 0x6c44f2489f845e 0x2e1c2f08aa093cb 0xb240cd81e28bc3))))) (q (q (q (q (w 0x2f061ee8588977f 0x2e8e2a985811745 0x9b25e1ca5d04f1 0xddc4404bc5843e) (w 0x2f1e1db83b50666 0x1d22109c18f0425 0x8c42d24749850a 0x2e7602a8b9c9793)) (q (w 0x11d2521c14d1485 0x59c0f948cf919e 0x2f3601888cc9797 0xac2e682391375) (w 0x1f410d81fb03f2 0x9ac36881e303d2 0x134c3fa895902ba 0x172c55f4bcf8b9e))) (q (q (w 0x8c4331880c97a3 0x19f45e78bd10436 0xbd401886090cce 0x14f426988570b9e) (w 0x1b4229ec4d510a6 0x272c5a74bcf8cfa 0x17c42e9898297a3 0x136c1ca8b169307)) (q (w 0x186c0a286990d4e 0x182434b803b099a 0x114c22788c91266 0x2f4e4e58788962f) (w 0x136a5eac0311552 0x1b9434c85d70b56 0x16d446e4bd78c36 0x126424a8bd7051a)))) (q (q (q (w 0x25144598bd117aa 0x7ec0fc81fd0ece 0x1f14424882305ea 0x183442b803110aa) (w 0x141c2a68bc097ab 0xf7402c81f10782 0x2df4550880c8a0f 0xc242ec82d50b52)) (q (w 0x18244a286971166 0x153630688570062 0x2df25e0c29716e9 0x176410d85a90b46) (w 0x251433e88b30da2 0x2f66018860d0c12 0x54c5ec8bc10fe9 0x5e428d817b0522))) (q (q (w 0x5e657888551096 0x2cce2d585b51665 0x215c16a8b831019 0x7145994b838c1a) (w 0x17e25e0c5fb0bfa 0xc240a285d3038a 0x126426186a70076 0x2a4434b89631782)) (q (w 0x5e4229844f0c12 0x21543e288491046 0x1f6c5c188570062 0x213c30681f717aa) (w 0x2f6e4288b4f09a6 0x2d745eec01b16e9 0x2f543ed8b4f17b6 0x1a5c58a4bdb90a2)))))) (q (q (q (q (q (w 0x5e42ee87890e72 0x2e0c42a851b0522 0x1254353417983ee 0x2f861498b1497bf) (w 0x28762ee8a711439 0x20cc26d83cb0d35 0x1d9c2fc85070b56 0x2f5c46a81ff038a)) (q (w 0x125450e828d060a 0x258c4598bc10932 0x208c0bc8a91128a 0xc442a87c51092) (w 0x2f543ed8b8310ae 0x134c427860d03ee 0x2dd44d488c282f3 0xbc45ae880d0366))) (q (q (w 0x1f6c5788bdb02f2 0x213c269884b17aa 0x158c2fe417990a2 0x136c37a86a70932) (w 0x114c22785ab1666 0x141c26185fa8a0f 0x4bc56645078616 0x8340d98767101a)) (q (w 0x2dd44ac45639746 0x182434b830704fa 0x134c2b180311706 0x183442b8031109e) (w 0x2df22b1c17910a2 0x17640cd82cd1216 0x1fd440681e3060e 0xb044a386971166)))) (q (q (q (w 0x2ac4304894517b2 0xa4430688570062 0x215426981590a36 0x158c3ed817910a2) (w 0x4bc5e8876682b3 0x5143538499162e 0x258c28382df05c2 0x208c3048a910d2e)) (q (w 0x215c01887c51092 0x113c0ac81790c1a 0xb0642a885108a6 0x1d9a283c2df0e85) (w 0x4bc3c4869b9396 0x21541858be10e87 0x13e40738bbe9187 0x2ccc0c285d7108e))) (q (q (w 0xb3416a82e1101a 0xb0457787a91186 0x25144a386971166 0x1f6c0ac8ab10c12) (w 0x21543e288490ac6 0x214430688570062 0x6c155415982f2 0x7bc5ba81651352)) (q (w 0x20343ed81b31746 0x56417882f516ba 0x213c26988510c1a 0x6cc5d1872e82b3) (w 0x1e2408e86b682f3 0x2f343464185825a 0x158e097869a8583 0x47434dc0e30e35))))) (q (q (q (q (w 0x16a45508b7c943b 0x2bc617a87da95df 0x1ea258bc18f16e9 0x1540f84b338d36) (w 0x2efe0cd85429747 0x2cca5e0c2670fe9 0xc34599c11d024e 0x9f4301895897a3)) (q (w 0x1af45e8880c97ab 0x215c16a88c297a3 0x180c40648c38c1a 0x9f44ac88c317af) (w 0x230e306885717a2 0xb545f087430611 0x24c57d8bd897b7 0x260c2f987f50a86))) (q (q (w 0x17642a6844f08a6 0x1f1442488230bba 0x25144598ab10e1e 0x1a5c18481c10076) (w 0xc430688570c12 0x17d45a385888a9b 0x1b924c1c0310ab6 0x24c2278afb8932)) (q (w 0x2b8c4194b4791aa 0xdbc5a383c7079a 0x19ac10189830a86 0x153428b851b0c92) (w 0xc240e0872f0336 0x208c0ed81850076 0x2ac438787c51092 0xc4304869703ee)))) (q (q (q (w 0x1536428860d10ae 0x2bbc3fa815d17b1 0x2514459860d0bb2 0x2ccc1844b478062) (w 0x242c10d8bc097b3 0x14f42a1819b058a 0x2f6416683031306 0x1f6c5a3851709f2)) (q (w 0x21545ed880d0a9a 0x7dc33e8ab10e1e 0x215c30486971186 0x214c42880310c1a) (w 0x14f6269815909aa 0x71433180350571 0x5c40f740358a72 0x6941e882028a87))) (q (q (w 0x19240a2866b0d4e 0x133c10d8663037a 0x16cc2e984990b46 0xd42fc85fd0b52) (w 0x24cc304862b09a6 0xa1454889631192 0xc1414682ff0522 0x14f413e895917ae)) (q (w 0x215c30486971186 0x208c428860d0062 0x214c42a87c51092 0xffa01ac15909aa) (w 0x1732101c2c701d2 0x1cdc101860104b2 0x2d74550823114de 0xd4101c2f1101a)))))))) (q (q (q (q (q (q (q (w 0x134c0ac84d510a6 0x5660968742806b 0x1254352453d9612 0x183c428454d8932) (w 0x175201ac0350cd7 0x123442345d58b52 0x230e2298ab88e87 0x14f255cc49917bd)) (q (w 0x9e229ec80d0582 0x2f060bb8b478152 0xa0414787f50f12 0xc2c16f82e10c46) (w 0x1f144248bd104fa 0x213429e82c11666 0x14f601a84d70dee 0x2f5e2ec84530a39))) (q (q (w 0x25640b984a313d9 0x1f6c0c2830904fa 0x19ac16a884d09a6 0x2f4a5ecc0350582) (w 0x7f43b38bd397c2 0xb54335885517b2 0x25625ecc2c10a7a 0x2e0c0f7830902e6)) (q (w 0xec03c87db0366 0x214430788551666 0x21241608bd9101a 0x1a64427884d0f8a) (w 0x14f40fb803509ae 0x145400781f28a7b 0x2134269817317b3 0x16d450d4bdb806a)))) (q (q (q (w 0x5d45744a1b8b56 0x158e2b18b0897bf 0x6145ed89590611 0x136434c80790fb6) (w 0x1f1442485ab0b6a 0x2f6e0fb8855006a 0xc2413e8ba512b1 0xd5c2eb4ba5830a)) (q (w 0x4dc110892a97c7 0x12743d481fd0ece 0x1bdc11c86229257 0x24ac42984d90b9a) (w 0x3545d287db03f6 0x198c315821b0572 0x17ec29c81c50c12 0x134c3e288490bf2))) (q (q (w 0x14f42f68035109a 0x1e242b18bdb0062 0x2144307885517c2 0x2b1c160880d05aa) (w 0x1dc4f645638062 0x114c5f184ce9257 0x1cc439f85fb1572 0x1f6c0be88cd0dce)) (q (w 0x2f6c13e89591256 0xc2c01d830903ee 0x19ac42a80311666 0x21343e288491046) (w 0x2b1e2b182c1006a 0x2e962f6866b0c21 0x134c49385851255 0x78a495c035109a))))) (q (q (q (q (w 0x39c3a1416382c6 0x66c29c82c91592 0x1f6c304866702c6 0x2bbc30d86531256) (w 0x9f44ac82850522 0x21245d2803117a2 0x21542f684d30f8a 0xb8417187a90cd6)) (q (w 0x158c56382cd05be 0x58e01a853d0582 0xd442684d31515 0x23743848bd68a73) (w 0x233450d86230e62 0xc429c87db03f6 0x21540b181f705fe 0x2b1c16f82e10cd6))) (q (q (w 0x58e01a87c51092 0x143229cc2c10619 0x1834428453d82ee 0x58e0b188570ac7) (w 0x19ae2868b5b16dd 0x2f623a1c5e70c4d 0x1f6c49381730b0a 0x58c4288b5d05ea)) (q (w 0xd62698035109a 0xca20b1c0e7150d 0x58c3d4492b8176 0x121c246849d108e) (w 0x896336822482c7 0xdf250dc1af1761 0x58c2a68833069e 0x133c266848d0932)))) (q (q (q (w 0x1ac442788491046 0x1ac613e860286fb 0x1502543c055022d 0x18842a64ac78e1e) (w 0xc40ac8acc95df 0x566428860d10ae 0xa4417080850449 0x2f44185803b0b2a)) (q (w 0x2a443a4868d138a 0x1f144248b0b119a 0x10325d2c031006a 0x5644064bd780be) (w 0x1fd43588bd082b3 0xc446687490d1a 0x183442b860f10aa 0x1ac642881591666))) (q (q (w 0x2ccc1568ba510ad 0x1ac45be885302b2 0x2144306860f10aa 0x1ac60b881f282b3) (w 0x2e843584ba580be 0x1a34184827d12b2 0x7dc3078031119a 0x215c40682d502b2)) (q (w 0x61642881850c1a 0x233439f853714e5 0xc2446186230a9a 0x14de46686e70076) (w 0x183c42a82c117a5 0x183442b880d05aa 0x6143ed81fd0ece 0x14da0c2c85102b2)))))) (q (q (q (q (q (w 0xc2229bc8cd0d1a 0xc4466868d17aa 0x21440c28b330c1e 0x2409b807092b3) (w 0x14c53983c3169e 0x2ccc307803102c6 0x183442b82e30f52 0x1f6c0fe8767030a)) (q (w 0x5644ac81f71706 0x113c539407190a2 0x230c1e48ab90d4e 0xdf41e380711066) (w 0x233455886e71272 0x183c42a80311046 0x188c0be81851666 0x213c5c187db03f6))) (q (q (w 0xb84424815903ee 0x215c4ac82df0f8a 0x260a038c8510c1a 0x233439885f1137a) (w 0x77413341638062 0xb143ed87f50436 0x15040cd872f1216 0x2ac433e870f02c6)) (q (w 0xb3417f80710c12 0x215c018803512b2 0x7dc30788550c1a 0x21440c28b3302b2) (w 0x211c59187a880e3 0x121c246849d07c2 0xc401a8b0b1752 0x183c42a8b7d030a)))) (q (q (q (w 0x183442b807110a6 0x60c0a2437d90a2 0x1cc45648ab90bb2 0x2374466816308a6) (w 0xdf416f82e105fe 0x614599807116fa 0x2124411815903ee 0x183442b80310f8a)) (q (w 0x1c6428860f10aa 0x2034057817114a9 0xbd43ed8b5d05e2 0x16c4c6415980e2) (w 0xbc440681b316ba 0x61603882f50fb6 0x5640c284e102f1 0xbd43ed82f1101a))) (q (q (w 0x2bc52a415980e2 0x80c26f817302f3 0x1f6c5ae82f1101a 0x23a20c2c07105ea) (w 0x132c10d8b4f0036 0x1d1c4d689330b2a 0x80e30386890e7e 0x66c5cd820b0a85)) (q (w 0x164c390870f0a8e 0x2c8c24083e106de 0x127442387a901ce 0x2df41018487091a) (w 0x183c42a818510a6 0x1f6c5ae80351096 0x17b40ac884f05ea 0x1c4178880d1666))))) (q (q (q (q (w 0x2a8c0068a54806b 0x21420c2c0af02b3 0x16c5514035806a 0xdf600d8a428407) (w 0x80a2a1cb5d00e1 0x203417187a901c6 0x215c01a807105e2 0x1c457885430ac6)) (q (w 0x1c60b48b2e806b 0x2cfa2a1c6490ac9 0x46a2b1c1f5002a 0x2f3439f456581aa) (w 0x169c39b83fe8c0f 0x17f429d84748c93 0x258c4c2874e8a77 0xc45a788d48e43))) (q (q (w 0x1d3e0aa86d08e8f 0x16ea3e2c2f11159 0x194c30d45bb8816 0x1fd617889b48ca7) (w 0x1822474c2f11799 0xb4c3e249598062 0x1bfe17886fe8f8b 0x3544c1c03106d5)) (q (w 0x26f61608308936b 0x8841b54af185e2 0x140c1a8851e965f 0x114c264451f89fe) (w 0xbc40d286609667 0x1d4602187508cc3 0x16ee2ca85bb0b31 0x188c34c872d09ae)))) (q (q (q (w 0x6740f14b5d8c36 0x2df604c8ad683c7 0x170c4954b8381aa 0x172c13b45c389ba) (w 0x7240e985548b97 0x2f460d282b49257 0x8ea5e9c0311599 0xbc415c82b50102)) (q (w 0x2f5626a85988477 0x1712573c19515cd 0x15bc2e14bd9845a 0x177420785b88adf) (w 0x1c342a345c38bb2 0x1eea5edc4d51522 0x1e825f2c7b70b56 0x1c043fb4be7850a))) (q (q (w 0x19c6338822897d3 0x2fae44e848d10c9 0xc245f6c5f30bb5 0x2fc63468bef8e62) (w 0x210a5f9c1fd13f9 0x132c2668449079a 0x1a9c1ca85fc97eb 0x7ca5fbc27f02fa)) (q (w 0x2043384bf980be 0x17c5114081827e 0x2fee100830c8ce3 0x12342fd4bfd8502) (w 0x15ce2b9855497ff 0x27d2600c2e30f4d 0x14543d84c038666 0x15ce0d88572980b))))))) (q (q (q (q (q (q (w 0x1dda603c05f03e9 0x2fd42658c098892 0x1ee45b6866e97eb 0x22745b5866e9817) (w 0x19be5fa8c0b093a 0x144a508ca110ee5 0x1a341544bf58a52 0xf3441a4c0b919a)) (q (w 0x132c267848d181b 0x25862468960981f 0x2d464ea8b510f01 0x18e25f4cbe9100d) (w 0xbd43bf4c118362 0x8240b281f29827 0x255e0ae8956982b 0x83e107821102a5))) (q (q (w 0x7f43bb82850ebd 0x2672108c30b0612 0x1da24cec42905ea 0x225a60bc779091a) (w 0x5f260cc7b505c6 0x125c3524c1b8d4e 0x20c309449b8936 0x1241d8847508e2)) (q (w 0x57449d84d08763 0x30760cd86389277 0x175a1b5c21b06d5 0x9e260fc4eb09ce) (w 0x79c186815504fa 0x17ec1ca8a669843 0x306418445f78bee 0x308e0d8855294cf)))) (q (q (q (w 0x1532332cb690cc9 0x2440654b698a0e 0x1a7c36183d28123 0x1a7e4ed888e87a7) (w 0x1b0e14b822d1709 0x37a4edc0991555 0x20c06fc6190c82 0x49c09787588c33)) (q (w 0x2aae0bb84de8c83 0x11ca599c3cb1665 0x177248fc475123e 0x29e25c2c2850892) (w 0xccc2814c2587d2 0x30a60518102984f 0x2dea5f3cbe70f71 0x22722b3c567050a))) (q (q (w 0x9fc3114c2b850a 0x1a4e17a8692985b 0x1e9a483c127120d 0xfa42cc4c2f824e) (w 0x209446d4c318442 0x236a619c8590f8e 0x236e3e588711056 0x1c7261ac0dd0c3d)) (q (w 0x30d238ec33309aa 0x7240a940db81b6 0x20740d2888e8393 0x1ee431a8864986b) (w 0x18d640e888f113a 0x30de40c81a51115 0x1e52241c36f0905 0xccc4414c39825a))))) (q (q (q (q (w 0x1e1c22b88429877 0x30fe42d8152987b 0x1d5a620c4571039 0x30f41e6877708ae) (w 0x1d62621c4cb099a 0x496092877b0256 0x31163cd84571139 0x1ee2620cc410f05)) (q (w 0x12744224c47893a 0x12345b54c498f4e 0x1ed2625c4cf0996 0x3112626c897093a) (w 0x215a627cc43091a 0x2272628c79b0896 0x313c6254c47988e 0x314e45784ca989f))) (q (q (w 0x1ed262ac44b0f21 0x1eba62bc7950242 0x4860a98bb50242 0x40408284230129) (w 0x4160058a548203 0x265a211ca3104f1 0x1c0c60742bb8576 0x310c6278c1710ce)) (q (w 0x303e2f7843e9463 0x11aa627c05316a9 0x29c44494c598646 0x28646074c5b912e) (w 0x6944484a198686 0x2d0c1e14c0f903e 0x286627a8a1898bb 0x142a62fc0151349)))) (q (q (q (w 0x316c44a4c6189de 0x23d61a188f498b7 0x2e1a4fdc9fb101d 0x54a631cb1f09be) (w 0x1d342324c658f5e 0x2db2232c3230706 0x21423a6cb6b093a 0x2842633c7950896)) (q (w 0x213a634c3c70786 0x112c4064b5796ae 0x112c3d44c6b8f06 0x2e8408c4c6d8ef6) (w 0x189a638c0af18df 0x2bc5804c7382ee 0x13c05981189603 0x31de019881c98eb))) (q (q (w 0x31e63bb80471085 0xd925c0c0b31701 0xbc415b436589de 0xae617882b8856f) (w 0x134215ac2f10569 0x12e446144bf897e 0xaa617a82a889a3 0x2c62461c2f317f9)) (q (w 0xbc44674b1985e2 0x150e2748542919f 0x2fca2b7c4f30add 0xbec4ab4bf385ea) (w 0xaf617882bc92af 0x1d225e3c4bb178d 0x4fc528474985e6 0x2b161788ac494a3)))))) (q (q (q (q (q (w 0x1aca22ec4b508b9 0x12dc33746b385e2 0xec625e83b0896f 0x2cca337c2f1175d) (w 0x12f458844b98972 0x2cce1788bd09623 0x258225dc4bb0cad 0x49c56d44b5896a)) (q (w 0x24ee17d893a8caf 0x247a232c9dd08c9 0xf341da44bd897a 0x105c1918388923f) (w 0x28821c4c9b30802 0x25424b0c0b301d2 0x54a4a8caf9001e 0x2d8441f41cf839e))) (q (q (w 0x2cc6374a219106 0x203c24987a295b7 0x2f46199885c975f 0x1e4a5fec4330d96) (w 0x2032637c84f089a 0x4233480d8892 0x119e22488568003 0x45263dc01d16e9)) (q (w 0xf842414c7d81d6 0x25a42248b7a8907 0x2254224885098ff 0x320e406881c9903) (w 0x2b6a642c48f10c9 0x6b40a94c87803a 0x322e09687829913 0x20643ca82d517c1)))) (q (q (q (w 0xbd43f34c8d912e 0x324602a8a9a991f 0x50e246814317fd 0x19760cd82cd0cb9) (w 0xd2649c3851479 0x32562218449087a 0x1dea64bc1350f29 0x12fa64cc127025a)) (q (w 0x4c45b849819302 0x302e17a8c0a96e3 0x2fea5eac3e917a9 0xbc438042918522) (w 0x326e14b827697f7 0x5f42e98ab90bf5 0xb54566803b0612 0xbc4466873f0d1a))) (q (q (w 0xf343b04acd88a6 0x89e0de8226993b 0x1622606cc0d0ed1 0x4b43ab4c9f878e) (w 0x1cd42564ca1825e 0x3296306889c9947 0x2ba2653c3850749 0x2e1c3014ae982ee)) (q (w 0x32ae0b88bd69953 0x7cc0fa818f1911 0x271c2018a40995b 0x17be63085ee938f) (w 0x3242630c15d0da1 0x31844414caf814e 0x1f9e3f38c619002 0x23b2658c0b10c49))))) (q (q (q (q (w 0xe9c2a84cb38162 0x1e0c08f87a2874f 0x21145888866996b 0x2c21f4cb79122) (w 0xb5401c4cb9801e 0xbc444787931977 0x32e448c4cbd8062 0xc409784cc997f)) (q (w 0x219465d878a9983 0x1d9265dc03105e2 0x4bc3b44cc3825e 0x331e0978770998b) (w 0x1c5c57fc2f115fd 0x1e2c08f87aa8e2f 0x332e09687929993 0x21c4205855f0d5d))) (q (q (w 0x2ffc2fe81810f96 0xbc416a806915fe 0x1a5c1bb84711632 0x258c373893d0de2) (w 0x157e01884cb0dd2 0x322c09789cb0ec1 0xbc41b58baa8d5f 0x1a5c57f436b8062)) (q (w 0xbc43fb8609050a 0x12b25ffc03110ca 0x1892666c31d063e 0x33460988ccf814e) (w 0x183c42180390f0e 0x12c4178848705aa 0x1d2c2384cd38062 0xddc0d28b330a8e)))) (q (q (q (w 0xc4385893d0cfe 0xbc45a887168e97 0x3dc52b47178062 0x1adc56087169667) (w 0x1ada560c4b11666 0x33562588b338262 0x1dda560c60f1581 0x1d6c3b587630a6e)) (q (w 0x14de01882d505e2 0x2bfc08a80a716a1 0x1d2c467868d01aa 0xc416a8377034a) (w 0x1d2c4e58cbc8e97 0x7e429b813318ea 0x2ee45e981fd03f6 0x12c415684871582))) (q (q (w 0x14de018860f19a6 0x33545398acd1771 0x21643e388651976 0xbc42438537104a) (w 0x14de018860f055a 0x32823a5c05513ad 0x24323b5c11d199e 0x272c65d48cf823a)) (q (w 0x1dac46780d506d6 0x183c24382d50a6e 0x15442cf84688a6f 0x105c25683a9073e) (w 0x11a6059843d087e 0x11a42588cd10e2d 0x32c2234c5370c1e 0x1de2234c469023a))))))))) (q (q (q (q (q (q (q (q (w 0x3544948b6b1982 0x23244c2893308e6 0x121c57283e11522 0x11a443384b105e2) (w 0x57429044698062 0xea465145218062 0x1caa29bc40709ba 0x103c1e483cb00d2)) (q (w 0x1c04049869712c6 0xc43048a91096a 0x1dae4658cb68e2f 0x17ea465c2d506d5) (w 0x18922eac2b70baa 0x32e4089462581ee 0xbc464680a70262 0x1a5c1b580d5055a))) (q (q (w 0xb5401882f10c12 0x11a424384b1112a 0x54427685cc86d7 0x11a41b58860919f) (w 0xbc408e871686d7 0xc4c2e7871b107e 0xf8423980d508e2 0xbc4548898515ca)) (q (w 0x162c24382d50062 0x32fa1b5c46906d6 0x2182312c0b30c4a 0x11a444b846906d6) (w 0x29c07788ca86d7 0x167c13d44698262 0x1c5e57c806b001a 0x11ac258848708d1)))) (q (q (q (w 0x11a61b58ccd083a 0x1c5c0278cc517fd 0x11a409880a70232 0x107466684b108d6) (w 0x30e42af446986d6 0x183c41f88611116 0x14dc23485cf08c2 0xdac221858b090e)) (q (w 0x232c09880ee88d3 0x175406a810281df 0x250c4b1811d198a 0x3bc16a8a9114e6) (w 0xbc426f899707e6 0x3be018846b0886 0x6d4065827b0549 0x167c02d8003001a))) (q (q (w 0x45408c80f915ea 0x29c09885510aaa 0x121c23580ef0197 0xea466684b1055a) (w 0xdac20e84ad073e 0x183c43040ef88d2 0x40e554878a81f3 0x110c5fd860f1871)) (q (w 0x3dc08c43f388c2 0x3ba07bc0b31232 0x121c081836b07e6 0x3bc230844305e2) (w 0x1daa077c03106d6 0x4c4053811501aa 0x11ac06582f10062 0x23cc25882ad090e))))) (q (q (q (q (w 0x12b41d4887f199a 0x32e077836b083a 0x32c2308aa90f35 0x3bc22182f1090e) (w 0x2992065c03106d6 0x2aec3c940ef867e 0x232453b8933111e 0x2aa2081c4870062)) (q (w 0xcfe018878b0e06 0xcfc0818a771995 0x18340654103890e 0x23244998c52867f) (w 0xfce09387aa86d7 0x7ca234ca771115 0x2c84257455f841a 0x101e20384dd0752))) (q (q (w 0x2a242eac60d0f69 0x2b941f08a91130a 0x1c0e01882f1090e 0x2182345c31d0d15) (w 0x1c0e06587030c1a 0x13b427982330b45 0x12a631284a902a2 0x3fc152821300e5)) (q (w 0x31d422f874b01a6 0x284409880a70046 0xf1c499860d18a6 0xc424380931192) (w 0x1c0c15682f10952 0x2a243da40238196 0xc417888c90d9a 0x183457283e107e6)))) (q (q (q (w 0x8e0658023090e 0x8c15688d30951 0x8e065860b0196 0x1ce3f98afd0f0d) (w 0x29cc07fc1270f69 0xbc424382138062 0x117e011833f0886 0xc42218c3914e5)) (q (w 0x12a443988bc8953 0xcfc01182f1090e 0x8e065845f0956 0x22b2065cb510619) (w 0x245453b433f8062 0x2a8411883f088bf 0x12a6600884487e3 0x1d7a255ca3914a9))) (q (q (w 0x11aa381c76f02ba 0x196c666841d0c1e 0x322220ec4b10262 0x30f40394717845e) (w 0x2c44013861880e7 0x25fc49e83b508e2 0xddc1e684cd0dce 0x1d2c3b046198062)) (q (w 0x20243e080ed0c32 0x1d8230cc817090e 0x1864645812f195e 0x8c258841d1016) (w 0xb2438b82c68c33 0x107434d86188e2f 0x1a6c40746198962 0x107425880230c32)))))) (q (q (q (q (q (w 0x29dc2218b0c8c33 0x202c40b8c7714e6 0x186448a84870062 0x107434d860f0046) (w 0x2d452a474b8962 0x1a4619476b82ee 0x114c1e489630d1a 0x23340fd81f9089e)) (q (w 0x1d2453980931522 0xc443282f50fee 0x183c3ee880f0ed6 0x121c3a5883510ce) (w 0x1a6a30cc6190046 0x8c35784b1083a 0x110c312441d8c32 0xddc53b841f121e))) (q (q (w 0xc4243880b102e 0x16c1058bca8c33 0x38c34d80fd0e2e 0xc9425886190e97) (w 0x8c4cb83e1095a 0x186620e84df0e6a 0xc9430c874b0d5d 0x1cd42588023095a)) (q (w 0x205a30cc41d09be 0x1ca22fc80b08be 0xf8424389b10206 0x2a444c2847301aa) (w 0x186422f83f11182 0x8c243899707c2 0x107426f87350962 0x2b52039c60f0062)))) (q (q (q (w 0x40e31282310166 0x19b222fc85b0e95 0x17ec114851b038e 0x16a411c85d91592) (w 0x86c03e85a30b9a 0x1cc433b86d104d6 0x2514142815d12c6 0xbd43fb8a91119a)) (q (w 0x219422f87dd07e2 0x216439a858b090e 0x217440788670f8e 0x1a460d41c78062) (w 0x2c1c554845508a2 0x2164412878b12fa 0x1a601882f50f8e 0x1a4114c0e31361))) (q (q (w 0x2a4446689630d1a 0x1a601882f5101e 0x137c039860f038d 0x1ce2588023083a) (w 0x8a423541c78c22 0x10761a489168473 0x2fd222fc65b0bca 0x5d428a45cd82d2)) (q (w 0x117c0e346198692 0x246c2cf874088bf 0x8c03984b11032 0x167c57c81168cdb) (w 0x19b407d80fd0de6 0x12c403980231032 0x19940f240fb88be 0x289408d819b0086))))) (q (q (q (q (w 0x47409980b10592 0x1d407181010062 0xeac243876b1182 0xc423084430b1a) (w 0x14a40b785108203 0x404174834902a6 0xc9440c858d0cb6 0x117c07d8735095a)) (q (w 0x1cc2588023038e 0x4060718ab281f7 0x20620b7c05b01ed 0x12c4039802314be) (w 0x117e1f084688757 0x117c2d0446995ca 0x230426f84690bbe 0x71c243883f0756))) (q (q (w 0x2064081807301f6 0x8c2588073038e 0x1cc43080fb09be 0x1abc66a803280e7) (w 0x243c011881d090e 0x28f207dc4b102de 0x994195850309a6 0x1c02081cae5087e)) (q (w 0x204c08184430d5e 0x9ac04c8a2d199a 0x19dc142881502ba 0x2ee40398537128a) (w 0x2454011881f103a 0x8c3f7803101f6 0x110c3578c4a8207 0xc407b8625009e)))) (q (q (q (w 0xc448a88c91266 0x3ec01184b10206 0x3ee0fb872e81ef 0x40e1d4839f12e9) (w 0x12b40b7c4170b8d 0x9961428752838f 0x5bc11c8cb90201 0x3de66680f70962)) (q (w 0x11ac0b586c3171d 0x15cc05a84ab14aa 0x5bc25683f1073e 0x2f2211cc073199a) (w 0x20621d5c4170842 0x3dc01183f18c1e 0xb2407e890c882f 0x57440040fd81c6))) (q (q (w 0x10c0f484219106 0x1d407e819b0202 0x230401886090cce 0x12c420b81030c1e) (w 0x14dc0b784ad01ee 0x5c413c40fd80e6 0x15cc5d886028203 0xea41cf8551082e)) (q (w 0x1cc07b816f095a 0x1a43ee40f781fa 0x203c243838d0206 0x219c03984b1038e) (w 0x1a607b87f70046 0x203c03480f90471 0x2062034c0f70046 0x8c03480738c1a))))))) (q (q (q (q (q (q (w 0x3de0b784ae8047 0x1d2207cc0311289 0x183403440fd8062 0x84c2048c52838f) (w 0x29dc1f088cd0dce 0x8e6243888b0062 0x3541a089db0229 0xf8454889851622)) (q (w 0xd06018848714ee 0x4741a081270f65 0x225443082850472 0x71c011883f00d2) (w 0x26e20e3c06915ba 0x132c024807d089e 0x79c368826b0a32 0x22fc4a782651266))) (q (q (w 0xc3434686910d2a 0x8e6018828502ba 0x1a20e3ca0d038d 0x113c46d4341880e) (w 0xc2426584b905ba 0xb7601886910dd6 0x10fc0048cb914d9 0xea422182128753)) (q (w 0xb7433b826b0132 0x7dc51281fb03f2 0x220c142815d0472 0x21c43e5882b0f6a) (w 0x20fc1c68487112a 0x8e60538a9a8427 0xc32109c2131001 0x272c3bd40fb81f6)))) (q (q (q (w 0x84a16ec1270c82 0x40c03a860d01fe 0x1a41a0816f095e 0x1d60188023038e) (w 0x1d4460810301ed 0xdaa03ac023038e 0x18341148031090e 0x2874011807500d2)) (q (w 0xdaa07bc0750046 0x297c46041038062 0x1d6011807501ee 0x4e2067c031019d) (w 0x182c03440f7809e 0x1aac238407580ea 0x11aa0b7c03106ee 0x12ac13b800d1292))) (q (q (w 0x71e11880b314aa 0x71a109c2eb163d 0x1d401183ab0d16 0xbb40718b2a838f) (w 0x1a403a8023038e 0x210a011c0690c16 0xc44624069846e 0x71e018842e80eb)) (q (w 0x132a11bc031099d 0xc423a43418062 0xea6018847286d7 0x13321d5c03108e1) (w 0xc426444078062 0x105e01884328813 0x10c2217c0310869 0xc423b44318062))))) (q (q (q (q (w 0xed601883b48867 0xee21dbc031076d 0xc44c843b98062 0x117e018862c886b) (w 0x25ba234c03114e5 0xc453844718062 0x11d601888de88e7 0x237223bc03115bd)) (q (w 0xc454844ab8062 0x12be01888c8895b 0xaf2258c0311561 0xc413142bd8062) (w 0x132601886b284c7 0x1ab21aec03106b9 0xc401c44cb8062 0x133601888d48073))) (q (q (w 0x238a267c0310cc5 0xc458545118062 0x14de01888c68a53 0x2c1a2b9c0311551) (w 0xc43e245c78062 0x24e01880928bbf 0x2ee2304c0311591 0xc45d446258062)) (q (w 0x198e0188baa8c5b 0x198229dc0310a75 0xc439046618062 0x19b60188bda8ccb) (w 0x255a345c03113e1 0xc449d46ab8062 0x195e01886568d5b 0x310a359c0311589)))) (q (q (q (w 0xc448346c38062 0x1cd60188b2e8e43 0x2ff23a4c03118b5 0xc448f474b8062) (w 0x18be018862e8ea7 0xce23b5c0311461 0xc44cc43398062 0x22b60188c0a8f8b)) (q (w 0x107a0a1c0310285 0x2b6420b40318062 0x22f600a8b9e883f 0x2f1c42748bf8786) (w 0x2c4a848c586ee 0x232649086f0918f 0x114622884550d49 0x101a22ac0b51681))) (q (q (w 0x2e4a465c3c90916 0x182c13b843d04a2 0x23360738b9a84a3 0x38c469c1330229) (w 0x1a5c3338c2091ab 0x94612885ea91bb 0x9441b1843704f1 0x946230829f087e)) (q (w 0xc1a1b1c6f1046d 0x187c0a2827f059e 0x7940ab819d0346 0xbcc34b866703ce) (w 0x10de5e686e683cf 0x272c3ba48df8812 0x238e0968797025e 0xc1a46fc44911bd)))))) (q (q (q (q (q (w 0xbd45e648f38582 0x24360d282bc920f 0x141a48dc93f06d5 0x247e186830902f6) (w 0x2582490ca130235 0x8fc11249298c06 0x89617885990b26 0x145249dc00f0a25)) (q (w 0x24a413c494582e6 0xfa406749298162 0x25461e388a09293 0xe1a4abc3e90865) (w 0xa840a94387873e 0xb1440c42a18546 0xe7e11088188547 0x25be3cc809f1009))) (q (q (w 0x124428080430ac9 0x14061f4842e8923 0x155a2b2c935080d 0x2bc4d249359182) (w 0x4a609488ac92eb 0x3ea4bec71f01f1 0xcc427e40fb8366 0x266656c84ae9323)) (q (w 0x16624ebc2ed0589 0x124c332497d92fa 0x276e56c842e8ccb 0xed24f8c67d12b1) (w 0x253425648c5918a 0x284e49c84b0929b 0x155a50ec1fd067d 0x1212518c2a901f6)))) (q (q (q (w 0x12341a04a71870a 0x2a2638784b094e7 0x1872548c8e10961 0x8f430e4a9b80fa) (w 0x2ac60ba8c069553 0xcfa55dc09911a9 0x60c53a4ac1859a 0x1d3e10d874e94eb)) (q (w 0x26f2562c25f0a3d 0xf1c2664ac9850a 0x27fe4ff862e959b 0x1ffc1f483770865) (w 0x17f256ac7f70fe6 0x47419f46078c0e 0x111422386a495bf 0x123c48d840695fb))) (q (q (w 0x2c1e24e80929237 0xcfa585c2f10999 0x12ba091c12305a6 0x2c36199841f883e) (w 0x1822303c2d50c0d 0x1c640e34b218b56 0x12461bb8490965f 0x8ac0b8805b1959)) (q (w 0x26325a0c8730202 0x2d0413d4b9380d6 0x151a5a0c0af02e2 0xa1440e4a899512) (w 0x2e7e0d28a889737 0x19ba15ec2210579 0x14fc41446298c52 0x3425d4c313062e))))) (q (q (q (q (w 0xe144534bab8042 0x7c40c483da914f 0xbb43a041f18366 0x13cc27886048e83) (w 0x81e10381529773 0x20f441d8bd51065 0x1d5a5e3c8351082 0x2d9c2184bcb8896)) (q (w 0x2d9e07c895308d2 0x102280c3330a01 0x6c42aa40418746 0x2f6e5af84688747) (w 0x2a3e60982f5151d 0x31425fac2f5095d 0x1d2c41a4bfb8c16 0x2ffe247809297fb))) (q (q (w 0x1d62600cc190615 0x6cc2a94c0b85c6 0x306e22e88609833 0x54a610c22d1935) (w 0x278a61ec18b125e 0x105a621c17300d6 0x9343cf4c4b813e 0xbc43ea80d501c6)) (q (w 0xb1c13888ec98a7 0x3a462987dc98b7 0x2a3c3ed812d18b6 0x1f5400d801d0efe) (w 0x182c4ce4c5b85e2 0x49c49487db18a6 0x3a407187dd0f3e 0x2a8a4cec2f10faa)))) (q (q (q (w 0x316c4ce8c7780ba 0x248262dc7d90fd2 0x2944764921815e 0xbc43ea82ed1242) (w 0x1f6c5478c529243 0x26743ee8b810036 0x49c49080e9057e 0x1f5462d82ed0f3e)) (q (w 0xbb63f487d905e2 0x242a490cc770fb1 0x5ac26f86a905fa 0x295413b8177002a) (w 0x3a432480af00ba 0xbb41188b811242 0xbb63ec82f10faa 0xf14547836f1635))) (q (q (w 0x180c5c080150036 0x46408e823114aa 0x13fc0c1822485fb 0x156c61187e509aa) (w 0x6ec2fe82f7061e 0x1fac14c8aeb1326 0x62c0aa877f149e 0x9dc13d827d0036)) (q (w 0x1f4c17887d50f7a 0x1e7c3f684930fbe 0x264c2fe422587d2 0x13543f285530ab6) (w 0x89410d82c30b32 0x2384459871f0e7e 0x1b7449e86970c8a 0xfa41d486e30dbe)))))))) (q (q (q (q (q (q (q (w 0x1fb424989c70fb6 0x1f8c3f48119023a 0x38c3cf82fd09c2 0x3a43ee80af00ba) (w 0xbc43ea87d301aa 0xda40ca8024844b 0x144c00b83c50036 0x4341a38c7302ee)) (q (w 0x2bc02e82250232 0x2bc3e940258fa6 0x1f64176802511da 0x9617a82f30fa6) (w 0x54a112c0af1419 0x278c13d818f0496 0x1845ba817103e6 0xbf65ee813885db))) (q (q (w 0xbb6178881305d9 0x301c00d82c304e5 0xbb4071813902e2 0x283411289770232) (w 0x3aa112c02500c2 0x7d408881b9070a 0x28dc030897702e2 0x464099820500da)) (q (w 0x89435880af00c2 0x446506802500c2 0x28341788a451015 0x16c08d8111004a) (w 0x9650680af004a 0x4461e2839d0785 0x318a0dcc01511c9 0x2e3c0bb87a705d2)))) (q (q (q (w 0x9f414b827b0cae 0x1a8c3018ca90152 0x8964228231004a 0x183442188330892) (w 0xf840e342738c1e 0xda60b5817885db 0x39c1f08a611069 0x95c4978bc901aa)) (q (w 0x1e9c30183690556 0x1e1c09682930cae 0x94419844904e6 0x183c421860d108a) (w 0x12342b9878684e7 0xff42218835044a 0x9ec00a8a330c76 0x183c1188025016a))) (q (q (w 0x896139860d108a 0x233c129836902a5 0x180c05b8a430462 0x110c22a8b4e84a7) (w 0x28c434a8933046e 0x2b8c1e383dd0eee 0x2dc129890b0a9e 0x2de301827d1952)) (q (w 0x2e5443280d50cc5 0xba433c82cd0596 0x54c00a8c630362 0x2a414b827b0d72) (w 0x137c05b87990d46 0x32a43018231119e 0x160c4d140b7913a 0xd1c52a85130016))))) (q (q (q (q (w 0x2c043bb425382ee 0x2de05b811d025e 0x1d5a139c11d1601 0x4bc0968273157a) (w 0x4c52a4369823a 0x2324485439d802a 0xf1c2a78663846e 0x2c5a783c3078a)) (q (w 0x180c13e80a9016a 0x112433146a9873a 0xf141e380350a9e 0x9ec00681b916aa) (w 0x233c05b83690d52 0x137c301827d0462 0x18343078ca904a6 0x2de0128225073a))) (q (q (w 0x178423d86011655 0xe2c26f8a6f0b46 0x299a112c6030462 0x12c4fb811d0aca) (w 0x26a45c7821305d2 0x180c13e854f1216 0x9ec006867902d6 0x1782129c39d0462)) (q (w 0x14d412985a30776 0x4441e28225078e 0x9ec00681770372 0xe743018231015e) (w 0x4160068104844b 0x2dc0128225107d 0x8965c78650816f 0x94e14f84631755)))) (q (q (q (w 0x80a1ddc4490681 0xa74313456581d2 0x13c40e745e182d6 0x8961128152839f) (w 0x92328c2fb1209 0xc7407743818702 0x198e17886c881df 0x1192354c2f10e41)) (q (w 0x4f40d54465952a 0x48e17881228357 0x181a358c4e714e9 0x277c012460785e2) (w 0x84617a82108d93 0x247a390c2f514cd 0xbd446e47d38276 0x1f6617f8bf68fab))) (q (q (w 0x1482077c32101dd 0x2a4129452185f6 0x946056825084a7 0x13da3a4c5cf0e91) (w 0x140cc48c988c2 0x237605189e8919f 0x10c2472c0e5135d 0x112403a49058132)) (q (w 0xbac1738b8e923f 0x64402f8c5c85cf 0xbae1a389170ce2 0x1ac204bc0f5012d) (w 0xff447740f583f2 0x245e144807491df 0x1ac1a188f50c75 0xb644e843438afa)))))) (q (q (q (q (q (w 0xedc5e8884685b3 0x11c3b9457d918a 0x31445838c6c918b 0x1d342344921899a) (w 0x12343c5474d899a 0x8dc203844b18a2 0xa0c4de499d8852 0x26be2bd86729353)) (q (w 0x22743cd89c1100d 0x1e0c149881c9383 0x277e0d7872e93a3 0x1fba4f4c1891495) (w 0xa1444a4a319736 0x2bfa525c801148b 0x1c441dc4a61850a 0x1234422471196fe))) (q (q (w 0x1e8c171881e94cf 0x299c41a4a6f931e 0x29d637286b094cf 0x71a103c20b040d) (w 0x4cc5804a958666 0x120431b84849657 0x121602185208903 0x73e2a881cf0ab1)) (q (w 0x256a095c12b0999 0x134c27085990436 0x541ed46378b16 0x2e6e61d883e972b) (w 0x1e425d5cc390681 0x2a5421887fd013e 0x8404b80d29793 0x8612980a9053e)))) (q (q (q (w 0xcfa04bc131154d 0xf2c2a64253944e 0x6aa5e8c341046e 0xadc15a802d037a) (w 0x9f405982768357 0x70e1aa81c2837b 0x11d25fbc1b71215 0x26643654c238132)) (q (w 0x1ffc4fe888e9877 0x314e1bb83b493fb 0x95606982550199 0x1aca62dc1fd0245) (w 0x292c1844c5d834a 0x222c5ea888298c7 0x31b6428889310c2 0xbc400e86030f45))) (q (q (w 0x7540e6890a9913 0x7560978776839b 0x13345b6848f1819 0xa4c3bd490b88d2) (w 0x1e40f1861a981b 0x14820f1c27f0502 0x2f12646c1a30092 0xe5429f4bc58142)) (q (w 0x116c21e438f871e 0x18ec05d445b87f2 0x2ee26e833d06c2 0x14fe3cc89d51629) (w 0x1a2c346825f0d79 0xb540d28bcd0cc2 0x326e093877a962b 0x328e40b84d51029))))) (q (q (q (q (w 0x1332253c4a70ffd 0x1842b14cb18892 0x32de0d286508ac7 0x2be265dc6bf0771) (w 0xb44dc4cbd87fa 0xd341f783e716fe 0x135458883b9071e 0x24e41bb8c5314ee)) (q (w 0x12bc36684b10e1e 0xfbe14f8b4687cf 0x142e28585e50bdd 0xd861ba83610651) (w 0x4aa1bac48d11bd 0x3a463b412b879a 0x26e61d680b68bdf 0x7c0c9822b0555))) (q (q (w 0x5e00b827b04f2 0xa7c06884250bd5 0x3320c9c0a9003e 0xb8c3d840cd882a) (w 0x113425d44159112 0x224c43088950132 0x244c5d387950436 0x2d0c0a381950d46)) (q (w 0x5dc3a184ef0b06 0x2ba42698035021a 0xeb405b83470aea 0x30445c844258bde) (w 0xcec00586b90e7a 0x14c42c1831d008a 0x2dc27085e70a5a 0x17bc0ca84ef075a)))) (q (q (q (w 0x17842974045884a 0x2e24424433b8a56 0x13ac272885910ea 0x8fc03e80008977) (w 0x14ae22481c68003 0x255c43384350f55 0xd9c2c1833a886b 0x1145d088bd0786)) (q (w 0x16fc2f54045884a 0x2afc4cd899f0456 0xf0c1d680b70c16 0x1143088ba1117a) (w 0xf7c1908b908677 0x138455f833b13ca 0xf0c1d680b7084a 0xf142f781110716))) (q (q (w 0x2f0a190cba1117a 0x51c0a5816b119e 0x242402282150642 0xf142f781110716) (w 0x2e4210acba1117a 0x297400282750332 0x309443f41999786 0x30440cc887710b6)) (q (w 0xdbc10a860d0b0e 0x4441e183c50716 0x17bc0128ba1117a 0xeb405b842509c2) (w 0x247a022c035008a 0x21ec5c5812f091a 0x6663b6885b10fe 0x32b44d5822b15a1))))))) (q (q (q (q (q (q (w 0x85602f81711212 0x9d638088ad1811 0x1da2190c8ad0ef1 0xda41908275115a) (w 0x183c0cc82150aae 0xeb405b80250c1a 0xda429c419984fa 0x9d61d68025144a)) (q (w 0x7cc0d6814b0431 0x17c0b88c07042a 0x85413a8556842b 0xd4022827d0332) (w 0x1162f783ad004a 0xb241b780d512ad 0x6545c841998ab2 0x290c277827904f6))) (q (q (w 0x289c29c421584f2 0xf1c1b4874684eb 0x1ee2190c3ad004a 0xd9e247833b9656) (w 0xcc41c9848907a5 0x2d3c36a84cd08d2 0x1e5c5fa8ad906d2 0x1e243c687910f0a)) (q (w 0x18c1d680250f16 0x1b52031c5ef008a 0xeb401289991202 0x70412386e48663) (w 0x12ac19c848b0912 0x221423489bd0a72 0x9419887cd105a 0x30ca198c293075a)))) (q (q (q (w 0xe4c0e081fb0b5a 0x12ac19c841306ae 0x11a426689bd0a72 0xcc401a43d390c6) (w 0x941b48b4f07a6 0x17bc0228053075a 0x11a2031c0630526 0x2d3c031886506ce)) (q (w 0x155c022832106d2 0x26e42f783ad004a 0x5a031c0451396 0x18c0bb8347015e) (w 0x2dd200bc04500a6 0x7dc1b4853904fa 0x5c031c17103e6 0xeb4012804500a6))) (q (q (w 0x66c0fb868a802f 0x23ec23181928643 0x64e02981b90222 0x265418f860f0a5d) (w 0x4de06980d1026e 0x267218fc9cb0089 0xda41e38bf51266 0x189c01a860b0372)) (q (w 0x155c18f80170bde 0x662198c3ad004a 0x218416681998362 0x26f4636889310a2) (w 0x2fd436684e10436 0xeb401284ad138a 0xeb401285570462 0x9f41b485ef0c1e))))) (q (q (q (q (w 0x1784198829902a6 0x2bc13d4367802e 0x188c384851f02aa 0x31b4445823d09aa) (w 0x7ec25888e1137a 0x220c25689c50976 0x66429c87cb1126 0xb34449885110c2)) (q (w 0x13845fa89bd0d9a 0x6ec1b3860f016e 0xcc413e829902a6 0x155c2f085cf0bde) (w 0x5c1b483ad004a 0x5dc3a185748333 0x25b20ccc0170332 0xda4305844b14e6))) (q (q (w 0x24cc18f878f10b6 0x17840a7884b17ea 0x942ab8151002e 0x18c2f78199075a) (w 0xeb4012804500a6 0x25b458c8c3e808b 0x112c307860b14a6 0x2ed43418b8f064a)) (q (w 0x10344f1803502a6 0x5c40f981f7008a 0x7cc58b836900be 0x2dd2031c05f02e2) (w 0x5c41f780630532 0x21bc16a866080c7 0x2afc2a9887f0436 0x13c440981b50c16)))) (q (q (q (w 0x64a0ccc4ed029e 0x5dc14f80a9026e 0x4de003801502d6 0xf7c4ca802116e1) (w 0x2afc1278137133e 0x118c06881b90c1e 0xeb401285570332 0x540068111008a)) (q (w 0x2a41f7800700c6 0x2cac47f4021853e 0x9f413a89bd1032 0x4de267889681a3) (w 0x13320c9c0451031 0xadc1e382d517f6 0x9dc06a83c30436 0x1740578c77117a))) (q (q (w 0x944ac862b0042 0xf1c45f4021875a 0x840c94199899a 0xeb4012806301a2) (w 0x47429c4021808a 0x346005861480c7 0xd14307805d1335 0x64e307802108aa)) (q (w 0x12a0dac60f0041 0x17a422a41b99656 0x2d462741b5836a 0x110c0cc40218042) (w 0x9427984ef0bd6 0x64c0da8053075a 0xda430781930042 0x24614b80908043)))))) (q (q (q (w 0x1812066c41b0199 0x64e177810903b2 0x19220ccc0b51481 0x28e413c41b58462) (w 0x1ed2127c0ad03b3 0x4b416e42ef8c1e 0xc7e02d83da85bb 0x28fa198ca6f1379)) (q (w 0x4d43ac43678292 0xedc021804711ee 0xd4056843f0656 0x1ee422184490cea) (w 0x174c25a43d385de 0xd21f7c9bd08d2 0x1614286441b95ca 0x10960ba806b03e6))) (w 0x247c53781b517cd 0x1eec3d5804b0286 0x112421482dd0c1a 0xa1c2ef0f72))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,289697918608868160677792112650),(11,1117010369225121975),(12,1490998),(13,12416393279),(14,14429921343),(16,16711803063),(17,1094496220117393614),(18,639039),(24,3394610785512663367712),(25,56220658967264800935460896),(26,1753174),(28,544986136607948825),(29,11806479223652149010464),(31,14430036122),(32,111611974221965),(34,117661637238967),(37,138553096110173),(49,88514847244336),(50,1121528813870399654),(52,9298276038911934242894),(53,15503999119),(56,1121523315976298665),(57,16980066362),(58,4464634533977927385120),(59,11812593815),(60,14315123789751940145186),(63,309521584070535899066608844832),(64,34456821090472030252523530),(70,11585118260682304167978),(71,1639378441399312428),(72,55315034689386229911437448),(73,50582904094752),(75,120407060586638),(91,133603213631566),(93,1094503917571203273),(95,1441184319908610073),(98,4612095889977903546400),(101,96723215973969593140379680),(102,7859263322892843270280),(103,414381199000584218),(104,13960339607),(109,14942272563558670942235),(111,19949415999091713996111882),(119,14430052505),(121,13651540972481123655795),(122,31738066224962816346284066),(123,88521156264079),(124,3440702),(125,96722736381154319212675104),(126,66524144861216),(127,16107405345),(128,101167352111254),(129,9150666008039564754976),(130,133603213631631),(133,1089973376687194255),(134,15503851727),(135,11806479189566281744401),(136,113813212414094),(144,6641602578040793268257),(145,32438814482449),(146,85772108693537),(148,30789479899153),(149,396360202078855185),(155,1135039051452530730),(161,601711705212236786813926826012),(162,14905419600110310195234),(172,1094477526070411414),(173,13208413748962376736809),(175,1324087980348211239),(176,1324114368627277863),(177,4888496507157277491977499810660384),(183,32342160285473544417697806),(188,133603213631654),(190,14905419600110645796898),(191,59485042142221567771490259805801693194),(194,133603213631642),(201,76473561092620302077370516),(204,118211594543287),(207,264949393987766175309473579026),(212,13355924648406880313355),(213,52174349017582079009859655311515041832),(218,8966135553199758074039),(220,1135026965146902621),(222,118209782366265),(225,25942769225122153660669548427196984680334556897306),(227,1540279456911474758),(228,1026919682966642856),(230,1094477526070567053),(231,1058470170803470504),(234,136349106503713),(236,972895729361543318),(241,64473683330875471024555292341729280034),(243,71946493676244855658828510660783128590),(246,792729753094504593),(248,1058448728514699406),(257,12282355866),(259,1085492866602901679),(263,1085492866602901649),(264,96723215973965194959642656),(265,9335147005211651268781),(266,74961997841119104256376982),(267,113813011087535),(274,1094473677444317352),(275,2312442299146564760276648040136722),(276,118210050629785),(283,193519952724000),(284,118207768830094),(285,52174511276858908223245567086349860904),(288,120410617757883),(289,132503365976118),(290,102816485294234),(292,13651153631026661310546),(294,34759975017706602023329818),(295,972895729361543321),(296,75264561576132710384459929),(297,8855220860884745682976),(298,7969808679346279465096),(301,7859263338288086687922),(305,846853145309220565352855535686),(306,127248408177052279909048358),(313,12282109985),(314,8855220860884745650208),(328,11806461176816637050897),(330,247615514018881117783834509330),(336,1121521663957368985),(337,1080967276608700474),(338,136351858475181),(339,136351858475160),(340,1441182670238515217),(346,1414163272303001642),(347,1414163272303001626),(348,1414163272302936090),(349,9298276039463033053394),(350,517946396431958042),(352,2629694),(363,56524034363536096271450254),(364,14020088509751536082989),(366,1277985),(371,1139535512979595432),(373,1117024664487059631),(374,1540347076943732806),(375,16711385116),(379,703177750965524787600633831443),(380,139102919409821),(382,6752296549433641926719),(397,96768768680081),(399,129205167055014),(400,797231146449887270),(408,9297996768446373101600),(410,1468229559387750471),(411,133055538471123),(412,544992735422562360),(413,1116993322633592860),(415,34088887386144),(416,193520221224992),(417,8523422707028097401039),(425,1058449279075868826),(430,1504253408134668358),(431,1094495120404390089),(432,8966176092744169758924),(433,237500417835040),(434,1094502817254269082),(435,131953543487632),(436,13893034017),(437,1558296054712582170),(440,247615514129579598823826194466),(442,4612231004015917924414),(446,136351858401343),(448,3246942243583560917006),(451,121510666289355),(452,8929278094399113904282),(455,1630361895557537869),(459,12214255649),(460,1630361895557636173),(461,126941195970631135958482956),(462,133604018970807),(463,1080966172868272179),(464,129207784546474),(465,1062978718233223341),(466,8412701699742960402574),(467,1058470171273437386),(468,1558296054712647706),(469,1558296054712647754),(472,64640729236572871077548868048787881999),(473,26599578134329822517215302),(474,1504246261309063182),(475,1504246261309030414),(476,1504245711217672206),(477,1585333595462623264),(479,114363102478503),(489,826999260354666408267340963868),(490,1085492868750647503),(491,70730204169238078947467406),(492,127558852665510),(493,1058448728514674830),(499,156547669297411121435583051938136097832974),(503,37783396389404197079449632),(504,16711630906),(505,119857237147681),(506,34760011924706101771681818),(515,193520221159456),(516,193520221225040),(518,1053944579131490446),(520,114363102445743),(522,1135033560404377661),(523,1540279456911376406),(524,9150404784419448447030),(525,14497235030),(526,127558852731055),(527,396364600662540310),(528,1080990366620311591),(529,968389380955103382),(530,132506655146159),(531,16979968046),(535,1540278906820018198),(536,1540279456911474710),(537,1558295504352788506),(538,470992670922397623931455498364110084767770),(539,2891838),(552,15052993573043099418649),(554,118761685901495),(557,1094492921246458006),(558,34760011924706101771370518),(559,37782916774058281973399612),(561,1121521666105114777),(562,8929282601847367581901),(563,1135024762164027481),(564,50583440965664),(568,3394597260418653487136),(569,4612231017210124419128),(570,279253966913945622),(571,4464503913093844582425),(576,1089991520709853338),(577,990912324880195659),(578,644071375254183978),(584,371416772350995155627658633295),(589,15052993575241854238749),(591,13355925646),(593,127008760971415),(595,8634112154473641828406),(596,1135020366264647741),(597,544999332492329016),(598,3407934),(599,3506238),(600,3473470),(601,127008090284182),(602,563013731203137596),(603,871585959134056323021737222176),(604,1585333595462557769),(605,1666464917665529957),(606,7017998479299053705295269300813850),(607,12322888959833724805134),(608,1089973926376063130),(612,940939013525403965817992208413),(613,454634856505781752285016908601761049657410),(614,48383880839200),(615,68723436568618),(616,1585333594590093344),(619,194620672491619),(620,194621209362531),(621,194621209395299),(623,15705358563),(624,16242229475),(625,16242262243),(635,133605361385687),(640,103367400792108542871592982),(643,15089999657227509891106),(644,133056142303399),(645,1080990919330308294),(647,1040455769877454919),(648,4243233078742872473638),(654,1621353597059530792),(655,108816532174561988472799270),(656,463901001343385614),(660,522480785270915134),(661,1540297598853333062),(665,1117024664621220008),(667,4464634531778367258656),(668,34088618950688),(669,7708172341677700124820318760296474),(670,127558852821175),(671,96723215838844012133318711),(673,32947139636544433371283490),(678,15053106169082238533698),(683,11677450286),(686,8670987648019868377263),(687,1085463728604979342),(689,1053962173465092266),(690,120409074098351),(691,9150404814659709632569),(692,113652309244507546731610184),(695,76473598089726430331855014),(697,50583440965657),(698,127558852665527),(700,1135037413930401964),(701,1135039063399170220),(702,827014676889565655717609332750),(703,16107307041),(710,1121529913046163637),(715,1139513522210095274),(731,13724918087124272185396),(732,13724936101522781667380),(733,921139219441970303187357696050),(736,819754099772031039),(737,931043344219167655751412285492),(738,1139544311555596466),(739,3691380761),(740,136355885244595),(741,76171477315281164491440278),(742,1121523314097250473),(746,16979820572),(751,32438814507037),(763,63140865388218089759925032312006836290),(769,133603213639863),(771,68726725247035),(772,563013732344234046),(777,1751936541212688394),(779,1769950939722170378),(780,127008761372847),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(783,1823994135250616330),(784,1842008533760098314),(785,15089887040847405711394),(786,12483674158),(787,12349530278),(788,12654984380961251581974),(789,3547451),(790,4612231017210392854588),(791,1585335794216992797),(793,100066027626524),(794,6369300612288459218998474782474287),(795,111834013960417611940257874),(796,1085496717980573866),(797,118761685827751),(798,3547417),(799,3186971),(800,10470162465),(801,3514653),(802,3547421),(803,14499591230488700059682),(804,1094498968896454834),(805,14794739135668052885538),(806,14499591248083033849922),(807,96218677100583),(808,11142297321521979711530),(809,10884029392041627942946),(811,562998336094142493),(812,34760417753075723381891134),(813,15503917271),(814,6973639401789924311054),(815,120409141239978),(816,481918149437308975),(817,1441184320109936669),(818,1032515441575152628214060523546),(819,3547439),(820,247603725700719154157431570448),(821,74962256293718159898493070),(822,4243233078743140909098),(823,11437499272096421175318),(824,127007485984943),(825,8707921672962785788108),(826,1116978479696125980),(827,3449143),(828,1058466322848465038),(830,3547447),(831,3383611),(832,11745444006),(834,120409074057386),(835,11745362070),(836,14020088512500852293692),(837,279249568330498086),(839,37783211921947516931080224),(841,2213825487468333629454),(843,3547457),(844,3187043),(845,12550668445),(846,12064621012759039246370),(847,9150639005139001606187),(848,3318099),(849,12282306713),(850,15052993570294320398402),(851,14942313105852063088706),(852,3959816221),(853,463901001410535438),(854,255041945181199821217651351566),(855,12482723873),(856,31738066224962816346259490),(857,32989308600346),(858,15503843409),(859,11745362073),(861,96768768688143),(862,1441220604195176496),(863,3514703),(865,106394622638973023098208288),(866,3187027),(867,10738679953),(868,2332742054721546701964535277076506),(869,12618090910408166268950),(870,3514715),(872,1396182408629731366),(876,1026942225773822109),(877,12987489730268840796240),(880,133602676686911),(882,2454431560583041301546289728946210),(886,31133086873890274567962641),(887,1058448728514551950),(889,1053945129088696474),(892,3383655),(894,3246987288378746650656),(895,11585073225236054728730),(896,562999987106463776),(897,8486322008206566809616),(901,3383659),(902,3416427),(903,3481963),(904,264948790447315183715521740814),(905,1094504467595583690),(907,73450656103665879947215002),(908,247615514129579597174357114890),(909,1310874),(910,284758551601733291994249576486),(911,3449203),(912,96723363809133159824875552),(915,14698152093),(917,297140974714950986839901093940),(919,11812593834),(921,3394610785512663023642),(922,517946946456313882),(923,133605831123122),(925,15975159617400802197518),(928,139100771729565),(929,136904835522726),(930,16617114724944771795730637837180223498),(932,76171255940783750357958712),(933,846820508149126327687409426454),(934,76169927396920718954840096),(935,1396214301983711287),(936,87971265175567),(937,1504245711217238030),(938,100615380738099),(949,871585959134110393705593700384),(993,100617260753049),(994,562998336093945885),(1001,1012731670813146647680203939872),(1002,130872972157180921396854798),(1004,34712057819312087065533747433496526225899220492322),(1011,93700606493217123155779634),(1018,1445688469694595098),(1030,963872582959571002),(1051,102266997907519),(1103,1139544311555645621),(1104,1504246261309063238),(1105,8523422700980246069390),(1106,131956026343517),(1107,1058466322848489614),(1108,9150634525731381903510),(1109,1117019161626460249),(1110,30789479956497),(1111,136355549216857),(1112,1589804757080735776),(1113,3449209),(1114,36574286084318489246892064),(1115,14497276102),(1116,1117012018828288152),(1117,1094503917638443206),(1118,13356171447),(1120,12215238719),(1121,1441182120080048145),(1122,1080943080708104207),(1123,133055538454671),(1124,1121529912576630937),(1125,1585317101915709472),(1126,68916852234211894783967389),(1128,37782916756028488824389661),(1129,86321998774417),(1130,102814874517649),(1131,1089990971021115542),(1132,16309330098),(1133,72538648572195291275821096),(1134,11745312921),(1135,544986138285834302),(1136,3481959),(1137,16241279009),(1138,120407060586646),(1139,120960976576539),(1140,3383355),(1141,37783211903933668177215517),(1142,13892796566),(1143,1094501717742641302),(1144,614091710584585833374241325254),(1145,34088887451696),(1146,69823878775441777262977166),(1147,100616052613262),(1148,1360113478899384334),(1149,1026937277300465809),(1150,13355974798),(1151,131951864815675),(1153,1058448729051619470),(1154,1540314091594899538),(1155,3383343),(1157,65894057930196370969837600),(1158,481917599077490714),(1159,12483739711),(1160,132502896615590),(1162,12483674175),(1163,36574286102347181071794201),(1164,118209782169742),(1165,3357667750069405982746),(1166,1094498968695120022),(1167,4464634533977860276256),(1168,76170222544830295817306144),(1169,127006881923177),(1170,2629947),(1171,1044962122311065775),(1172,968376736571383963),(1173,129206173704365),(1174,113811198836890),(1175,102816753819802),(1176,1441184870067208224),(1177,3514721),(1178,12215238702),(1179,125358755668143),(1180,3481935),(1181,127558852329615),(1182,3383643),(1183,2892123),(1184,1117024664621359281),(1185,3416379),(1186,1040455772025577647),(1187,3481903),(1188,4243165518152533000218),(1189,2029358041783033077782),(1190,522480784197009458),(1191,3383607),(1192,1504317179809054790),(1193,3449175),(1194,3383639),(1195,12765664862997775466522),(1196,3539006),(1197,1040432131183337622),(1198,127007553347729),(1199,1117010367546597430),(1200,8929192508411927126171),(1201,3416445),(1202,1121496924475826326),(1203,113811266068650),(1204,963869287847886934),(1205,14315123807345938333762),(1206,1135006073687965820),(1207,9150404799263056519191),(1208,120409073827982),(1209,1094503917571063974),(1210,133053390708902),(1211,113811198787734),(1212,1139547611231699122),(1213,1094504467595583658),(1214,517967838720802866),(1215,3383631),(1216,13023865234634687766542),(1217,32989308665882),(1218,3416411),(1219,1950091627758747680),(1220,1094498968359354550),(1221,1085494517078286505),(1222,1040432130981970062),(1223,138548934582331),(1224,13208337187768711700553),(1225,1135002774078464046),(1227,9298276039463033012434),(1228,2809918),(1230,106394770266968804477763616),(1231,131955691233424),(1232,1094503917638443174),(1233,127007553347726),(1234,1089973376687325334),(1235,120410080493651),(1236,279256165937053721),(1237,8634058125027579388046),(1238,3383667),(1239,623994324019996184319509495980),(1240,118208037339289),(1241,1053962723422486682),(1242,85216178167858),(1243,1053944579802652841),(1245,3652689537967054798858),(1246,34088887451680),(1247,837748151007264784),(1248,113648325319781065383968884),(1249,102816283836477),(1250,3416435),(1251,1089990971021189270),(1252,91277847263391892178780174),(1253,1253521),(1254,824250001340702771),(1255,13651153631026661179442),(1256,1116994972370288697),(1257,127008760971335),(1258,136349642858551),(1259,1139513522008703133),(1260,100617260753046),(1261,1932092074401251350),(1262,1085496717980950733),(1263,129204428857517),(1264,121510666354899),(1266,1139539913509134509),(1267,120960977617083),(1268,100617193595030),(1269,136354006221005),(1270,1040432681274695830),(1271,842269349196808334),(1272,2547774),(1273,1062978719844098255),(1274,13208332681418425950255),(1275,13892845718),(1276,138550679928895),(1277,981886983817895994),(1278,792356587177355422850800287776),(1279,37783396443445742937571357),(1280,1058448728581857422),(1281,11437499272096421175334),(1282,9335079442422691348680),(1283,13893034144),(1284,103915594293390),(1285,96218677321870),(1286,1491007),(1287,75264598406562216347639958),(1288,131955220938833),(1289,2744382),(1290,14020088505352482938909),(1291,138548934844507),(1292,74962256293718162583183510),(1293,75264303263144142135746731),(1294,279256165400182801),(1295,133056410632375),(1296,100954161410918086504472593),(1297,127005405601934),(1298,131951059410991),(1299,131953073455153),(1300,13892903066),(1301,1094495120404332698),(1302,3449191),(1303,1044962121573064870),(1304,1116994974383554617),(1305,14430126247),(1306,9529729047),(1307,114363102478511),(1308,118761685573782),(1309,118211594494102),(1310,1058470170803519662),(1313,136351858401432),(1314,136355548438583),(1315,13893189830),(1316,111611974123661),(1317,136355549462585),(1318,13872496542762007986201),(1319,113643639274792352479641625),(1320,247607957310063223078939590666),(1321,76171182131347190535807180),(1322,1094477526070509718),(1323,14429839514),(1324,1094477526070542490),(1325,1540278906819895321),(1326,8412557571909225906343),(1327,118210050777245),(1328,11806479223651947700256),(1329,1094495120471548054),(1330,1026938926232289433),(1331,1135026966689980494),(1332,1094498968963555482),(1333,8966135553749580988598),(1334,8154384215269987958920),(1335,138550948626493),(1336,1058466323049865370),(1337,1585335794418778144),(1338,20106703297252134850209573165670432802),(1339,3948017612972844769342),(1340,562999986703908926),(1341,127007620407462),(1342,1099011915513651410),(1343,8634067138824709456076),(1344,11806479191216153165853),(1345,120409141239986),(1346,8966144560948835467414),(1347,96218006110353),(1348,481939041164967978),(1349,127008761053359),(1350,1040449725517127830),(1351,963865987970179135),(1352,2940990),(1353,12282232974),(1354,12618036865563303231567),(1355,1139539913509298381),(1356,114363102445713),(1357,2312442300355490579888528234397719),(1358,118211392774289),(1359,8375664079363223412878),(1360,1099011914909311159),(1361,12282183822),(1362,113812004118673),(1363,120407261945998),(1364,2312442301262406305528384630046738),(1365,128658095661223),(1366,10738581527),(1367,128107534688406),(1368,127007485976746),(1369,14429667470),(1370,1396146674501828630),(1371,15571149026),(1372,14942425704639981224002),(1373,102814874476567),(1374,13892845721),(1375,12349530290),(1376,103908009967648),(1377,96218677321873),(1378,7302553858654304744000000899833896),(1379,1914089222441812010),(1380,544969643799273504),(1381,1121521666105204940),(1382,114904871190560),(1383,119858981978175),(1385,8670987640872774353070),(1386,7018293144695921571928420030791706),(1387,10335993889),(1388,3514711),(1389,118209849516192),(1390,16980033590),(1391,88514847277104),(1392,10067492897),(1393,13960339658),(1394,14497276114),(1395,1040455771153162409),(1397,810743601982406719),(1398,13892821145),(1399,309515236398254127623461552138),(1400,32989308715040),(1401,13208337187768711700559),(1402,118211594076303),(1403,1058466873409683661),(1404,14430126223),(1405,20771641865699893887500953730400223266),(1406,15052993573043837698114),(1407,1441220604195176480),(1408,12282232977),(1409,14429716625),(1410,129207314809039),(1411,562993938047434781),(1412,1441220604195110944),(1413,48383880814624),(1414,3800425643785434152982),(1415,842273747780214938),(1416,12765628834750780792858),(1417,1062978719843696715),(1418,37782879745444551734984751),(1421,27506309356490795795062810),(1422,133606435258599),(1423,8966176069101918019757),(1424,4612231017211466842174),(1425,990912328639144093),(1426,972895730301067417),(1427,1044962121573015718),(1428,130306826453197),(1429,12282208401),(1430,1121529911972421813),(1431,56826525286097205461726660409856114698),(1432,9003105606939157643476),(1433,11745337497),(1434,113809990828177),(1435,1121524412602171542),(1436,15053101674829869383732),(1437,1058466322915647630),(1438,127008090284239),(1439,1053962173465280687),(1440,131953946189999),(1441,1117024664621293736),(1442,127007486197935),(1444,8412701696994047139994),(1445,108863933505672),(1446,136349643120727),(1447,136353804386393),(1448,136351656902713),(1449,963883580156223566),(1450,1026938926433222798),(1451,1053959970750283865),(1452,1089954680358510679),(1453,128104850071694),(1454,4125806661722910743014263376384913609589063714),(1455,1135022565288525917),(1456,12322888959833657434129),(1457,1089973376687399062),(1458,11208491150),(1459,66194370617440249982484502),(1460,309515236398254127625273671714),(1461,1135020365459718225),(1462,927827294809628700),(1463,9150666051479267508390),(1464,100615851294873),(1465,8707921672960638042284),(1466,12349530287),(1467,114363102257303),(1468,9298240006267967209642),(1469,1116991675178483832),(1470,10335035415),(1471,13355924648408021327914),(1472,118209782366271),(1473,2214813719),(1474,1693419987324821559),(1475,76171477315281164759933111),(1478,76171477310752275358351477),(1479,124806650757288),(1480,8412557571359201657000),(1481,1040455771018879146),(1482,1058455326389821582),(1483,1099011914909573335),(1484,990912328102273181),(1485,1080990368231252039),(1486,132502896590993),(1487,3948044625223417815087),(1488,12349530255),(1489,96768768688273),(1490,113811735838895),(1491,69823878640316744065187990),(1492,199027308986435),(1493,1585399020431048792),(1494,1040449723772100783),(1495,8043618171438351753274),(1496,1121521114201645228),(1497,1139513522210095258),(1499,8486430115490425069607),(1500,139103590645948),(1501,1035926881885814886),(1502,9150620988537844391975),(1503,1630397080600928330),(1504,127005942538393),(1506,93694961032858202682998803),(1507,7505090787060779112545627602010162),(1508,846820506821127387566534443087),(1509,684626314170916880),(1510,3383358),(1511,1950125162796302374),(1512,1010265462141132818458998226976),(1513,68723436552224),(1514,111829881547431942942285874),(1515,1053956124741853350),(1516,1139544311555612853),(1517,76170074970878806189391904),(1518,100617059246143),(1519,127008761307311),(1520,1441218405373280281),(1521,13872496542762075299913),(1522,9298248970029465772060),(1523,1116992773615460380),(1524,76170370235841290225238048),(1525,1135043460169924701),(1526,113643639274780257918885944),(1527,8357145076113027251948350408687648),(1528,1020100375767547252664317706272),(1529,11806461172968749006865),(1530,3506223),(1531,73450877464594764998754476),(1532,113811266068646),(1534,6937153602761000305435512970862614),(1535,409871550716837917),(1536,96723363809133160227536928),(1537,108202661326189092844003375),(1538,8338820125312871612444),(1539,113811198918822),(1541,702640715096104976),(1542,702645112874147868),(1543,9298212957725321977899),(1544,1085496717980688557),(1545,95667712679960),(1546,824254950418817166),(1547,1135026962529230864),(1548,1062978719843836079),(1549,594277109557317045744866426902),(1550,1085496717980573739),(1551,206716307021912),(1552,1094475326912929942),(1553,680077632351952946),(1555,13208332681419566997542),(1556,87971266240657),(1557,1135043453861175351),(1558,123616354661145993307029538),(1559,113260167282721),(1560,111829881506892948957519927),(1562,9150639005135377129515),(1563,1080992565912002603),(1564,16107372577),(1565,4243161012903638188054),(1566,8412557572458243481754),(1568,1116994972370542650),(1569,8523413677836462317741),(1570,1135043455740772441),(1571,1135043456009175133),(1572,1135020366264770638),(1573,12617969311017995788313),(1574,138554572505181),(1576,1135024764043100249),(1578,1035911484024758359),(1579,131951865561121),(1580,1117012018358452376),(1581,32438747373585),(1582,481918149437284378),(1583,1089980523714371734),(1584,93700606493217119598428207),(1585,96723216235194864202383392),(1586,810742502202245148),(1587,131955757875289),(1588,1080972771884908625),(1589,963872585039945786),(1590,916148777938759212642279800882),(1591,8634040080387332194393),(1592,12349530272),(1593,15503655095),(1594,118209782218897),(1595,13893034138),(1596,9150512881256066572303),(1597,118209782341695),(1598,981886984086847638),(1599,9150548929847785488473),(1600,136355549724761),(1601,1117010367815032890),(1602,1117012562409136157),(1603,118209782218815),(1604,8966085994358510182428),(1605,102264782405665),(1606,3800385095994014294027),(1607,16107552831),(1608,96217536315537),(1609,8670987648569691291822),(1610,115458788237401),(1611,131952201048088),(1612,10470228001),(1613,85772107784216),(1614,837748700964577338),(1615,1085497268139065425),(1616,10201727009),(1617,8634112156672665083962),(1618,136355616096376),(1619,8670996655768945770638),(1620,9298276039463032807607),(1621,1053956124741918895),(1623,118209245290641),(1624,544983389036855328),(1625,14430101658),(1626,837755302798901281),(1627,91277847448039477437923375),(1628,14497276047),(1629,1932087675817869326),(1630,133605361377423),(1633,113259361976353),(1634,119856431841313),(1635,128652524994593),(1636,981870490875019297),(1637,128653061865505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b441a687d30a99 0xb1c1f0821b038e 0x1eec3d287ad16be 0x3a417787b90892) (w 0xb3434b867d12aa 0x22d429b87390e62 0x18cc5f3891f0bb6 0xb743068ca90f42)) (q (w 0x50c17787b90892 0x133c60e87b28287 0x155c632852d8cc2 0x172c0b8821b045a) (w 0x2f9c05482790d46 0xbc445a827d181a 0x1eec0a187a314de 0x1ee422482dd0c1a))) (q (q (w 0x14b42ab414385de 0x1a8c13c8c6502e2 0x1ee413e8c0d0152 0x183453787bb05de) (w 0x2bba296c7a305e2 0x8dc016834d00f6 0xad40e384310776 0x19fc4aa8933056e)) (q (w 0xd36224868d0d2a 0x2bfc5f3822d0a59 0x1eb43d18a6f069a 0x18343dd87a50f3a) (w 0x86c17787b905ba 0x16a42d083e10b46 0xcac602434d8286 0x71c5c2815509f6)))) (q (q (q (w 0x253c4aa88b30da2 0x1ee4224868d0d22 0xd44358452d85de 0x1b440e38b8509f6) (w 0x1bac33e89551166 0x17cc1a086f10dce 0x14b4184830d05c2 0x32a43d0863317ce)) (q (w 0x168410d83e1069a 0x50c2d485b50b46 0xbbc3dc879d0892 0x50e16e860d0f76) (w 0xc403d802f0c25 0xff43d5804b0e66 0x26430d891d132e 0x1eb4368826902f6))) (q (q (w 0xb743dc87a50f3a 0xb8416f8143006a 0x2f9c31987a10f76 0xbbc3068a6f1952) (w 0x1cc45f68340869b 0xd3433d894f1266 0x2f9c16e87bb0f72 0xbbc3068a6f1952)) (q (w 0x3e43e98264869b 0x1ec41c686e50d4a 0x3bc22d84b30652 0x19d4229844f0156) (w 0x1e743d687af0886 0x3be17787b90f4a 0x29ca132c2bb15c9 0xb743dd834d1162))))) (q (q (q (q (w 0x9941fe87ab07c2 0x2f9c3198143006a 0xbbc3068a6f1952 0x3be16080ee8577) (w 0xc415d802f0101 0x18cc5f380ef0e66 0x29bc1708ca90f42 0x162c3d2898f05be)) (q (w 0x1eac02583e105ba 0xd4177826507fa 0x20630687bb0286 0xfbc077cc890c65) (w 0x1eac16e804b0102 0x50c01a826507fa 0xbbc3dc860d0f76 0x50e00884a28103))) (q (q (w 0xaee03581750cd5 0xb06286819516dd 0x14ca040c0810f69 0x1eaa0cbc36d032e) (w 0x110422183fd0e02 0x2400282dd087e 0x1ed4077860d0f76 0xd3606a8ad681df)) (q (w 0xbbc13e827917cd 0x1e8c5378af086db 0xdb416e860d14aa 0x1c00283ef8f6a) (w 0x161c1e1874c88b7 0x1ea4224855f03e6 0x128e30682ef0f72 0x19e43d38a911805)))) (q (q (q (w 0x128c3cf87010f56 0x137c22d87a10c66 0x1124001800909ea 0x1eec17787b90f52) (w 0x3bc3da82dd0c1a 0x116e003808109a6 0x7cc39889070f3d 0x144c28b85850bba)) (q (w 0x1ed41b6845b0f62 0xc00380050892 0x3bc3d487b90012 0xd3415c400585de) (w 0x30345e08be681df 0xd3617787b904fa 0xbd43cf839d1695 0x116e17887a30c66))) (q (q (w 0xd340bb8a550661 0xb74002845b0c1a 0x3545af434d8f6a 0x1e8c53784691306) (w 0x86c2cf8231192a 0x183404082ef0f72 0x1ed416e800508b6 0x113c2fb83d28947)) (q (w 0x13fc5e8854d0ba2 0x28b40fd850709a2 0x26f435f89330e7e 0x2fd45e680f90a72) (w 0x1ee43d2879d0f5a 0x14d43dd84d305de 0x2dc0aa808109be 0x128c13b827d0662)))))) (q (q (q (q (q (w 0x1ec41f781710f3e 0x1422d82dd069a 0xd3605787b50c1a 0x153c0cd85450f65) (w 0x1c2c23e82c506de 0x121c02585f5059a 0x176c03a88b50e62 0x1eec04084d30f72)) (q (w 0x2f9c002845b0c1a 0x16a43da82ef069a 0x112420d43d38b4a 0xf4c53743ef8886) (w 0x16942d483ef116a 0x1422d860d0f72 0x1ed4177834d17ce 0x116c30683308837))) (q (q (w 0xbbc1a68be7000a 0x12c399447d8f6a 0x1ed430680e90f56 0x33a251c3e101aa) (w 0xd41fe87ab0096 0xf8423e84a30892 0x18343dc80d50836 0xbbc00287b508b6)) (q (w 0x270c198441b85ba 0x1422d860d137a 0x1ed4177834d17ce 0x2f6a198c41b05ba) (w 0xb74002845b0c1a 0x204198859f192a 0x106e17787b90f6a 0x1e8c53787f515fd)))) (q (q (q (w 0x354234804b01d2 0x116c30687bb0836 0xb741a68be7000a 0xcc42cf8c950436) (w 0xbbc3dc87b50102 0x253c5f884688103 0x1ee410d826905ba 0x1422d860d0f76)) (q (w 0xbbc1a68be70f42 0xcc604080990f6a 0x1b5c4aa869717dd 0xb1c25183d28837) (w 0x1ed430682cd14de 0x10c43d443d38662 0x1eec025841b07fa 0xf8404080990c1a))) (q (q (w 0xf4c45a85a90b4a 0xbbc1a68be70f72 0xcc400287b508b6 0xc2434a89330682) (w 0x2f9c002845b07a6 0xd2002c2ef069a 0x1422486750156 0xbbc3dc808105ba)) (q (w 0x18cc00d824e800b 0x176457d8b208103 0xb7c0fb873102c6 0x26f429c8bcd05c2) (w 0x1eec5f2836d0102 0x543d887b50c1a 0xd4055843f0966 0x1e742248675089e))))) (q (q (q (q (w 0x1ee400287b70f4a 0x20616e844305de 0x16c0b882d70235 0x1e7c127c0af02c7) (w 0xbc43d1863305ea 0xf343ea836285af 0x46c3d3811d0086 0x2bc04088ed0e36)) (q (w 0xb5c031433183fa 0x18e13e875903fa 0x196419c89230f61 0x231c00687a70f52) (w 0x18c08c8a07001e 0xbbc3dc87b704fa 0x3a43d582d70102 0x2bc4e587590662))) (q (q (w 0x18e002824f0f3e 0x5c3d886590f4d 0x18c4948c730f52 0x1d6419880e90f56) (w 0xbbc127879f1396 0xb5c04080050f6e 0x11cc2ea87ba802f 0x143db82ef0f72)) (q (w 0x5c60682d70102 0x2d8a00bc2ef0f72 0x18e0028017015e 0x18343dd8a6f00fd) (w 0x20417787b90f6a 0xcc600287b705ae 0xcc41a6c27d1741 0x2bc08d8115023a)))) (q (q (q (w 0x19045b684cc86c7 0x3445e87b30cf2 0x86c075890d1396 0x9f4606836d04ee) (w 0xb5c04082ef0f72 0xd8c06a87a3015e 0x18e00b80630f3e 0x5c03182dd0661)) (q (w 0x26b4079847e802f 0x121c0258a8301d2 0x1d41668a6f0e62 0x1eec5f2807f0bb6) (w 0x1edc16e87b50c1a 0xb5c04087b9000a 0x16177801717ce 0x2b9200bc7d512b1))) (q (q (w 0x2282031c45907f2 0x23d203ac6e712fe 0xeaa03fc4ed00ba 0x58c50f4081927e) (w 0x2062079c9450026 0x26dc11681531222 0x2bc4f6895b14aa 0x5cc27682f109c6)) (q (w 0x137418f881a85af 0x2834178817305ae 0x5dc0bc891485af 0x283417a82d70fd2) (w 0x8c45c081b485af 0xbbe17a89150fd2 0x2b9c0a9822d12b5 0x251462188bd0026))))))) (q (q (q (q (q (q (w 0x2eb2198c92709de 0x92c0e44363803a 0x2b9c0f9895b06db 0x22f45c9800f0026) (w 0x5cc4a2892709de 0x11b450682d705de 0x4c2f3821485af 0x3cc48a85150a1a)) (q (w 0x5dc00d82d70b16 0x5dc45e8514842b 0x5dc13c4215842a 0x106e00e80b307a7) (w 0x2cc13c850911ad 0xe8c5d84459803a 0x17f41b787eb0ab6 0x1cc439f83ab149e))) (q (q (w 0x166439189ad0d9a 0x1dfc0bb827b0436 0x134c1e9827d0036 0x138c3cf84931326) (w 0x245422c87db07d2 0x11b42f6858b042a 0xe8e05782d705ea 0x7dc40e8a1b03dd)) (q (w 0x1a5c398830f149e 0xfa431b8725135a 0x29bc01a8cb50f06 0x2bc00d827d05e2) (w 0xc7c2f6858b09c6 0xe8c0b983630c4e 0xb5c2c5821509c6 0x138c07941ef941a)))) (q (q (q (w 0x5e60b9831f02f2 0x8560b9805b0819 0x85450f84dd0661 0xde406f417982f2) (w 0x11740188733013a 0x47454780df87d2 0xbc40ac81150fd2 0x1ef43eb80ed004a)) (q (w 0x24540718b710efe 0x2bc10ac2f50fb6 0x28340f781790836 0x27a41b64179891a) (w 0x7cc0f7cb7504f6 0x16c0b8881303ea 0x101a16bc2f1015e 0x12341e6812f1302))) (q (q (w 0xb5c487431f804a 0x37e22580de85af 0x1dd43ab875b0ec6 0x123401282f1063e) (w 0x2dc463d80ed006a 0x47408d804311aa 0xb5c0718159022a 0x564442431f815e)) (q (w 0x2bc246812d01be 0x209c426802505e2 0x2dc43c881790f92 0x38c5068c7b063e) (w 0x37e0bc80ed05ae 0x157a076c24f1419 0x7ba16bc05502e2 0xb5c17e41ef83d6))))) (q (q (q (q (w 0x3b440c80df121e 0xbc41f842d785e2 0x254218fc0ed05fb 0x20640fb8589052a) (w 0x27fc18785170a32 0x102c18f881d13a2 0x25fc4aa82f7152a 0x1b9c2ad86970c8a)) (q (w 0xd0447588d10de2 0x1e8c40887c118d6 0xccc537846d175e 0x17b416b8c87006a) (w 0x940bc8815121e 0x3b43c180df196a 0x2e421742f785e2 0x1b74322895301e2))) (q (q (w 0xfa41fa83a90dc6 0x243c0528c7c8173 0x37c07682d705ee 0x2e8447b40df88da) (w 0x37c17a801b126a 0xfa421187da81db 0x10c1db40f187c2 0x35c14a811b065e)) (q (w 0x3c41d483ab01aa 0x24f44b185fb0b5e 0x101c37386e912fe 0x47409a875d079a) (w 0x29430187e901da 0x1f8c49a80250036 0x1ef43ef891502f2 0x1e7c24985ed1326)))) (q (q (q (w 0x24d206bc0df05ea 0x3b606f82f5015e 0x3b408d80f70229 0x6143f440f181ae) (w 0x3de48a82f5126a 0x5543ed86fb184d 0x29542698b810cca 0x11b43f482ef0dc2)) (q (w 0x1e7c0bc87e3004a 0x3c405780d51326 0x37c49a85ed122a 0xccc05c418585ea) (w 0x7449440b9804a 0x3540c280b90fb6 0x35c3bf811f01e2 0x17b43cf89930926))) (q (q (w 0x5e417a87e3126a 0x246205cc0df122a 0xbd449a87db118e 0x85206bc0f70b16) (w 0x35c214848d01da 0x24d448a80b901c6 0x2e623682f501be 0x2b7a06bc19b1745)) (q (w 0x35c0fb8a8705e2 0x207415880d50eee 0x4bc19f40d78d3e 0x35c39781f705e2) (w 0x2074158869f0336 0x37e0ba868081af 0x93c40140ed8366 0x206c17a82f30fd2)))))) (q (q (q (q (q (w 0x112431740f185e2 0x5e6078843681ef 0x704209835714e9 0x14e42558339048e) (w 0xd0411b8393137a 0x3c441687cd02f2 0x1e5c22b8293025a 0x616306889a82f3)) (q (w 0x5e4449860f1131 0x856306889282f3 0x1a92158c60f1125 0x11a426684890796) (w 0x12bc49988cb08a2 0x7ec147853885af 0xbbe4e58178851f 0x206c3db81310d35))) (q (q (w 0x5e60bc82d505c6 0x3c41778a1d0ee9 0x5e60bc88e30fd2 0x2c1c4de86430385) (w 0x70e24e84af0f8a 0x5e644981790309 0x16c37741859666 0x224c2af877485df)) (q (w 0x5e407888410256 0xbdc56680d085ef 0x2c4008885316b2 0x238c0bc80f100b6) (w 0x9aa17bc0a30f2e 0x1134625430f8512 0x6160c28796863f 0x256a197c46f1141)))) (q (q (q (w 0x49c5ff43318496 0xdb62838ac886c7 0xac444c84570309 0x85444d8b070f6e) (w 0x61647180f1099a 0x3f442981d91005 0x110c15888990892 0x3c417b853904fa)) (q (w 0x2efc44641d991c6 0x39c1b783530592 0x218c24385f51732 0x206c0ec870108d2) (w 0x226c1718b090f6e 0x1c3c5e6868d02f2 0x3c419f82cd0962 0x40440141d991c6))) (q (q (w 0x5e4305889901fa 0x238c078853904fa 0x1ac2080c2f703b2 0x1540bc41d986ae) (w 0x1a9c22784688563 0xf441e781451572 0x1a3401d829103fe 0x2aec40d42f7979a)) (q (w 0x2a0457f826b0f6e 0x5540b88803050a 0x3e433b82b103e6 0x2f34346817903ee) (w 0x183c44c82f70eea 0x61408082151136 0x20b443a80f111c6 0xf0a078c8930f9a))))) (q (q (q (q (w 0x144a080c1f3002a 0x3c20bcc1910312 0xdc4450418592e6 0x2c342178447098e) (w 0x12bc56c86bf0666 0x130c21683a88313 0x1acc181868a8323 0x130c14a83aa842b)) (q (w 0x102214ac447088a 0x1ec0c8407580ea 0xccc54a8295085e 0x64421681888323) (w 0x6462578ad90d9a 0xee214ac32f0811 0x13144b583b106e2 0x24cc14a83cb0792))) (q (q (w 0xccc1f18bf50d9a 0x2641788188852b 0x15407181191916 0x326c3c6877d150e) (w 0xa520c4c11d1942 0x6243bf8bf50d7e 0xa563c687850efa 0xa543c4811d1605)) (q (w 0x2c43c442959942 0x47402a81890232 0x2c0c3c441899942 0xa540c48c130322) (w 0x474650878d0efa 0x4745818ca08313 0x79c18186b28323 0x37602481a301ba)))) (q (q (q (w 0xa5624583c90811 0x1df406e869b1915 0x37608e878d0f0a 0x46400889730819) (w 0x1dfc543805501c6 0x10ac14a871901ba 0x1e343be832b065a 0xfa407883eb023a)) (q (w 0x1314013836a81bb 0xa561bc88a10772 0xf2c1e484c7165d 0x18243cd42b19142) (w 0x29f42ad85a90bfe 0xddc23787930e26 0x37414a82b106de 0x1b9c35f8ad90d9a))) (q (q (w 0x28344ac8bcd095e 0x326c3c6877d0f02 0x6243c883e11942 0x6443c483e901e2) (w 0x62608e86c681bb 0x2c0c08c89050f11 0x12bc0678ad90986 0x13c08e8b01141a)) (q (w 0x2c0406e818901aa 0x1e5206ec11d1942 0x15c08c80d107ba 0x47465080dd0f0e) (w 0x280c0ee82b481bb 0x1c9c3c541898442 0x64664d811d01ba 0x88415e88e71299)))))))) (q (q (q (q (q (q (q (w 0xac61b084f6852b 0xcb63ca809f1001 0xcbe19688a51835 0x3c21a9c5790b11) (w 0x294415a43718b4e 0x134c2c8837086f3 0x21ec49b43a387c2 0xf4e0308a0a8763)) (q (w 0xb245bd805f1411 0x246a1e9c3d3048a 0x27dc1b783c7023a 0x1ee41e283c310ca) (w 0x3a40fa8011002a 0xf4c06a806101c6 0xf8e64a834087a7 0x14a21f5c12d0321))) (q (q (w 0xb945c743f18b56 0x88413f81aa87eb 0x11c5db44098302 0x231441f441b8e06) (w 0x10be4bd80f0885b 0x3c21fec3fd01e1 0x8bc078422d845a 0x11662d180f0845f)) (q (w 0x3c222dc5a501e1 0x162c271445d89ba 0x11f62cd80f088df 0x8d2251c59f01e1) (w 0x162c20142358b16 0x130e2de80f08807 0x3c21fcc3f901e1 0x162c20043fb87f6)))) (q (q (q (w 0x10162c584048803 0x3c2262c59d01e1 0x28ac07842318462 0x13762c584e0898f) (w 0x3c2270ca6901e1 0x295407844e3932e 0x13ee45d80f089ef 0x3c2284c73701e1)) (q (w 0x162c50f452d8e26 0x14c659880f08a5f 0x3c2299c8f101e1 0x162c4d2454594d6) (w 0x16162c680f08af3 0x3c2085c58b0215 0x25e4078458d941e 0x166e5c380f08b23))) (q (q (w 0x3c22cecb1d01e1 0x180c078459f972e 0x168e2c58b8c8b43 0x3c22d2caa101e1) (w 0x2cb407845a78b8a 0x16f64c480f08b5f 0x3c22dfcb1f01e1 0xd7c078436586ca)) (q (w 0x171654280f086bf 0x3c22e5c89f01e1 0x192407845d197b2 0x15be2b780f08ba7) (w 0x317a2eac58b0e91 0x162c23245e18b16 0x179e2c5896088cb 0x271a2f4c58b118d))))) (q (q (q (q (w 0x8c07845ed8b16 0x17be38b80f08047 0x1a2109c21301e1 0x162c4ba40698b16) (w 0x17fe52c80f08beb 0x9421c4c58b0711 0x268407842518b16 0x2de05b80f08c07)) (q (w 0x3c2304c58b178d 0x5640784225844a 0x13062c584c082b3 0x3c219bc58b066d) (w 0x41407846159192 0x18be46c80f0820b 0x12021cec39d01e1 0x162c63644818b16))) (q (q (w 0x18de5fb80f08c67 0x3c20e6c1cd01e1 0x23bc07840bb8176 0xd861b080f08c87) (w 0x2d8a25dc58b0975 0x162c07946458b16 0x162e53180f081e7 0x3c2132c26501e1)) (q (w 0x6d4078406380c6 0x192665e80f0836b 0x3c2158c2b101e1 0x23fc40c40f19842) (w 0x2b3c05c89f88ccb 0x10f41f080ce8cd7 0x19ee234844310c2 0x19ea0b1c0b102c5)))) (q (q (q (w 0x46406a866b023a 0x297c025860f0162 0x3a40b1805b0c16 0x172c112466b94ae) (w 0x1cbc26f81ad0586 0x180422c42259402 0x11a22e5c2c505ce 0x58c00c811d05e6)) (q (w 0x16c05881190886 0x1812300c0150c76 0x17245dc815303a6 0x7ac2e582bf045e) (w 0x1804243804b044a 0x59c31d8a33066e 0x3a452f8175002a 0x7ae335805b14ae))) (q (q (w 0x89600280fd1909 0xec44478b111085 0x12bc07e86cd10ca 0x7dc179822501aa) (w 0x19ac0f581f307b6 0x295c0748a5f0032 0x16c0588119023a 0x2e4403416382c6)) (q (w 0xff44d941eb8fee 0xafe1428338844b 0x124c16d853b0571 0x135456340d981b2) (w 0x2f3c4ac42db8962 0x155c05c87dc8763 0x4b406e44938fda 0x14ee4fd846881bb)))))) (q (q (q (q (q (w 0x12f22e4c2211219 0x12bc36689330972 0xc7618e8c588973 0x24a25ec6e7046d) (w 0xf7408045cb891a 0x35c15a410180b2 0x18060fe86ac81af 0x1e8a335cc9f1141)) (q (w 0xbcc23a467b824e 0x14ea341c2210cff 0x1ee229dc81d101a 0x1a7e0498cb1190a) (w 0x1ca43848ac50b75 0x9fc140864b0c46 0x5860b082668b77 0x1902356c1270f61))) (q (q (w 0x45407186b99396 0x1c1c2b446c7823a 0xf9420985288ad3 0x1b561ab899087cb) (w 0x1fe455c84190ad1 0x54a2b4c8050fe2 0x4bc3b046e196b6 0x66c32782668dd3)) (q (w 0x19dc37f82bd0602 0x884256894301f2 0xcbe633832e8c9f 0x11a20f5c2fb03d5) (w 0xa2423942fb98ce 0x27c61d886710ca 0x11cc130894c8ddf 0x1e641f48c3b0b56)))) (q (q (q (w 0x1bc63c0878b0f36 0x263237dc1b308dd 0x2442383c95b0586 0x11ba385c15302ea) (w 0xb445ae471387b6 0x1c6614988ac8e2f 0x11d217dc04b05f5 0xfa452d4723865a)) (q (w 0x3b423782ba8e4b 0x109e213860b0c1a 0x12ba399c2850611 0x1bec5ef473793b6) (w 0x28c36346fb9562 0x7dc479833f16a2 0x107a363ca0d1446 0xd40518b4f13a6))) (q (q (w 0x107e076846f141a 0x10d4254837710c9 0x47456a89fd01fa 0x46406a80e901c6) (w 0x1a5c25689850236 0x26420f443592b2 0x3b45068035086a 0x1b1c0ba81f303ee)) (q (w 0x107e213805b0df6 0x46c64c80e905f5 0x8640098c9111aa 0x28340f980650a2a) (w 0x3b40ba846f00e2 0x19602d8427083e 0x1940b9871301e5 0x65449d406580b6))))) (q (q (q (q (w 0x46c4978aeb02da 0x1f842ab80af174e 0x19424980e9126a 0x18344394065884e) (w 0x159442d80b910fe 0x170457582f11026 0x3b60a781510296 0x27ca079c67d12b2)) (q (w 0xec20b6c4f109da 0x155c55b8bbb02ba 0x5440a584ef09da 0x6563fd80ed029e) (w 0x26404f88e50f1d 0x195c3d780f304d2 0x3b4307856718fe 0x167c4b4862f0436))) (q (q (w 0x1fec0a58151029e 0x3ce27684f30b4a 0x11cc23483010c59 0xb0c23f83ef090e) (w 0xf8426a886f0aa6 0x3e438f89cf0b2a 0x21ec4b684f109da 0x52c0a781510b46)) (q (w 0x21aa134c21b01da 0x13bc27682690a7a 0x52c4b680f30c1e 0x25a2134c151029e) (w 0x1e3c04c80ad082e 0x11cc13e829304ee 0x254c0a781510296 0x9ea17dc0ed01f2)))) (q (q (q (w 0x115c3c780ad1472 0x54417d844318fe 0x2b643d814f0296 0x2a4221843f18fd) (w 0x2afc13e82ab08e6 0x52c0a880ad0656 0x9a4076887b029e 0x52c4b680f30c1e)) (q (w 0x31fa056c151029e 0x5440a5847302c6 0x21ec07980ed029e 0x52c0a8856712da) (w 0x20e2134c14f015a 0x5b4190836f0cd6 0x14444378553039e 0x9ac04c843f0656))) (q (q (w 0x19dc49c844318fe 0x3e4258847302ba 0x9a42ab8ab71776 0x13bc276887b0ace) (w 0x2b43fd80ed09e2 0x53c0a5896d01e6 0x1eba056c60f02a2 0x31fc171878f0452)) (q (w 0x52c239862d08ae 0x1234076814f02a2 0x2b442d860f10f6 0x5440a7814b12da) (w 0xc0449983e281e7 0x123431684af0152 0x159c149878f0806 0x52c193860f10f6))))))) (q (q (q (q (q (q (w 0x3b442d814f02a2 0x52c4b680ad01e6 0x652054c151029e 0x86c307887b02c6) (w 0x2a431785a50a62 0xc9c27984ed015a 0x133c0cd86808153 0x5440a7814b12da)) (q (w 0x8cc0b880a91026 0x2a40a8862f0436 0x86c3e187fa815b 0x18b424384cf052a) (w 0x2f843c784b510b6 0xb540768bcd0d1a 0x29fc65587fa81e7 0x14a42ca83e10442))) (q (q (w 0x66c2a9886f09aa 0x121c38f885b01e6 0x168c31680f9096a 0x13c419284ed015a) (w 0x2a440982d501da 0x5440a7814b12da 0x216a056c60f10f6 0x121c2948a890906)) (q (w 0x168c31684d5096a 0x317410d80d508b2 0x2dcc4378661034a 0x13cc27680ad0aae) (w 0x204c16a80ed09e2 0x53c0a5896d0152 0x2a6307887b02a2 0x13bc0548ab710d5)))) (q (q (q (w 0x1912054c60d09da 0x2d42f640ad816a 0x2a6054887281db 0x101a079c9990861) (w 0xfec19440818102 0x344088846f14f6 0x2a400585150cf2 0xeb401287368297)) (q (w 0x230c5b48092829f 0x20044388773067e 0x2272049c9590d2e 0xdbc040415188ce) (w 0x4c06883c5078e 0x12f2040c48d0016 0x2cd4524416d92aa 0x2640a740418082))) (q (q (w 0x11e44f0414f87c2 0x10c41e3816c832b 0x26401a8b4f01a2 0x183c058816d87c2) (w 0x4440a5838a839f 0x9a6009805d0022 0x22243cd815d1295 0x1f2c0494295900e)) (q (w 0xd2c51282951056 0xfec305832911f6 0x2a41e383ad004a 0x267c59a89208127) (w 0x9404984010c16 0x41a049c3c7075a 0x267c09c80951582 0x7dc03683670082))))) (q (q (q (q (w 0x2f5c4968bf913de 0xf0c0b680930aae 0x65404c83ad004a 0x9a4009805d0022) (w 0x2c41c5847b039e 0xdfc1ff4041815e 0x2043c540938646 0x25542188a5b18a2)) (q (w 0x182c4ce80190dce 0xe141e183c702da 0x17400980930082 0xf8404c80b1006a) (w 0x53a020c0a3015e 0x20621c80350656 0x1060408041148d 0x1454202845d0715))) (q (q (w 0xf1405880110296 0x20602e80130222 0x1e2a049c0dd10b9 0x10c4219826b017a) (w 0x3e456c86cd0cee 0x354049815d095e 0x4741d68025022e 0x153c33c81f50aae)) (q (w 0xf841d6802509be 0x308a049c3c506de 0x14240c8821b017a 0x1041cb83ad004a) (w 0x9407980a3015e 0xd41f08099075a 0x25605883ff080a 0x24c04a847b022d)))) (q (q (q (w 0x28c1e280350102 0x4402e80130162 0x1041cb811d0132 0x100c0114041815e) (w 0x17742d581508047 0x129401140818bb2 0x106c39d40238646 0x2fa2049c68b12b2)) (q (w 0x7ac37886ef072e 0x2f60548328812b 0x54a079c0a914c9 0x2a456541078152) (w 0x4e605486d88223 0x14ca0a5c0a908c5 0x2a449b414f8152 0x5b60548b5482a7))) (q (q (w 0xe920cac0a91145 0x2a450241cf8152 0xa5605483d484d3 0x297217dc0a91721) (w 0x2a42e243218152 0xc9e0548b48864b 0x83a194c0a90bdd 0x2a4150420f8152)) (q (w 0xd2e05488cc8543 0x30f20e4c0a90391 0x2a41a1437f8152 0x81e05482068687) (w 0xd821c5c0a9194d 0x2a40f743618152 0xac605482b083df 0x1c2a1d2c0a90dc1)))))) (q (q (q (q (q (w 0x27c18740a98152 0xc5418b8248861f 0xc4c5cf86248493 0xec640482f1062e) (w 0x1afc0cd86bb0771 0xc4c18884af1512 0x20ba1eac2f3062e 0x228403380fd0c1e)) (q (w 0xc4425786bf0772 0x8343b182f30626 0x9aa033c3d503ee 0x20bc14280fd146a) (w 0x10c0ef81e10c1e 0x2a2435f867d0772 0xc4c1888bf512b2 0x97449a82f3062e))) (q (q (w 0x208a033c82100ce 0x1b440aa8a2f0a56 0x2fd44ac8ad90cfa 0x97418a8311126a) (w 0x81c33841df85e6 0xc1c2f885d8840f 0xa140ef81dd0a2e 0x1c3441786d11752)) (q (w 0x183c34687310cfa 0x2f344ac84ad1512 0xbcc29a83170626 0x77e12e893500ce) (w 0x77a183cb3d1045 0x8bc3068831040e 0x2cf20efc0670436 0x29e441242078222)))) (q (q (q (w 0x1a141f1c83107ab 0xc4c544819b0c1a 0x77c1798315062e 0x19c42c389a283bf) (w 0x1124183440180be 0x26b439885db0886 0x20c414285ab0492 0x19c307860d105e)) (q (w 0x5d420641df83be 0x77c1d880610a6a 0xb54399406780ce 0x2bfc2048b0883bf) (w 0x2774158424985aa 0x1d3c22c42b188ba 0x176c28b85a90c06 0x255433e8731170a))) (q (q (w 0xa1422481c70dae 0xc54188860f105e 0x208c033882908ba 0x183446083e2860f) (w 0xc4c18381630562 0x19c414825d062a 0x66c07781de8563 0x10bc05386970c56)) (q (w 0xeac2ad87850dc6 0xb54246845f0072 0x183c306882f1062 0x209417883150626) (w 0x19c414845d0a8a 0xc1c158880904ba 0x20bc1f888308073 0xe4307860d05e6))))) (q (q (q (q (w 0xfc201cc315062e 0xf52033c315062e 0xc5418980a70b16 0x1e14221860d1062) (w 0x3be307882f08ae 0x1d410783cd0ec5 0x152441082450b12 0x29c41af84e30a9e)) (q (w 0x4e42508365098e 0xc4459180e7090e 0x1e1203ac3fd0626 0x26f409680e51362) (w 0x209403a880905aa 0x1e9418a831314f2 0x183c07788310cae 0xff413240758c1a))) (q (q (w 0x1d426f8a79104a 0x20c430783150626 0x26640e340758c1a 0x1d4411844901cf) (w 0x20bc418828500ce 0xc44307860d05e6 0xe64158039062a 0x19e18a83110a55)) (q (w 0x25f203ac8a704d1 0xc4407340ef8436 0x183441840e7862a 0x9f400e86570273) (w 0x39422188bd0f4a 0x2cc192858b0882 0x20ac01c87f107fa 0x83e074815883bf)))) (q (q (q (w 0x239432080f70f49 0xb545f087851396 0x2bc107880905e2 0x1b5c4aa86970dce) (w 0x1834417883100ce 0x208c01c87f10c1e 0x2392033c82b03be 0x82c0f940f7814a)) (q (w 0xc541898a7883bf 0x209430688310172 0x32e2033c82b00ce 0x1d8c1e686fd0886) (w 0x246408a811d0266 0x1fc405983130622 0xcdc21f40b98072 0x82e2bc8a33002a))) (q (q (w 0x2cc03380e501c6 0x2e4132c0390fe2 0x1f5c0fe80168173 0x2e4012882100c2) (w 0x1d8c08e89190086 0x2cc13281150266 0x1fc200bc0390fe2 0x71a05cc039140e)) (q (w 0x12bc3c28ad90896 0xeb405c80250262 0x5c41183150622 0x5c07388228173) (w 0x294077896484cb 0x1124225882f0f0a 0x1fc418a831704ca 0x19c00b88230072))))))))) (q (q (q (q (q (q (q (q (w 0x112c5ee878481df 0xe43f882f50fae 0x6b4587810684cb 0x1d8c5ce8055182a) (w 0x9941d983cd1056 0xbd440487d701c6 0x2e441080ef05e2 0xc4c18880171046)) (q (w 0x5e01c87f1062a 0x66c0d985471051 0x20ac3b1870f173a 0xecc0e383cd0da6) (w 0x1f5c63d882304ca 0xbc401282f51012 0xc5418b83130622 0x39c02ac0390fe2))) (q (q (w 0xc5418b897c8173 0x2594033c21b00ce 0x112c4178785014a 0x1fc402a80b90892) (w 0x15403340b98072 0xb8c09c882a80cf 0x19c13b827d137a 0x15405c88230166)) (q (w 0x1fc400b87a5024e 0x2cdc28640178072 0x1560b481de8073 0x462033c3f50651) (w 0x8140f640b98266 0x3be5a0881881cf 0x17742ed85ad0d61 0xe141d38b048273)))) (q (q (q (w 0x3a4559416994a6 0x7b6027811a83bf 0x25fc25e42058162 0x9140834265876a) (w 0x9160d981f113de 0x31d2158c05d02d9 0x1c0444b43078266 0x1c8c400431198ce)) (q (w 0x4bc07e431385ea 0xc5644a88010ee6 0xa3c0fc823d0c45 0x171c16b8475137a) (w 0xb5e00b812d0506 0x201a18bc11f0cc5 0xc42468beb057e 0x219415f87f68063))) (q (q (w 0xdbc57081eb0062 0x145c0a7856b0a5a 0x53c306849309f6 0x5dc1f083fd0bca) (w 0xd8427d81850882 0x1ac30c80bb0886 0xc622e84b30692 0x2ee234848f10c1)) (q (w 0xd2428584a30881 0x1a34631414f8966 0x184a0f5c2f5179a 0xa8a024c0170092) (w 0x7a4151c19b055e 0x1f411e80790092 0x9ac13380fd0436 0x200421088951496))))) (q (q (q (q (w 0x19dc41f88710f96 0xb34258894701f2 0xb3415142bf83d6 0x22941b542a38436) (w 0x2e4332897110c2 0x1484309802b004e 0x9d444180570546 0x26403e84ad130a)) (q (w 0x1e42108a4b04d6 0x3e433b87e7047a 0x76c07e887103d6 0x5c3e588951002) (w 0x13f41a785d6804f 0x3bc647402b8a32 0x92c15540b985e2 0x2452077c27b0036))) (q (q (w 0xbc417987ef02e2 0x2bc0778278847b 0xbc43f782fd047a 0xf8422d40ef85e6) (w 0x3bc0b28626847b 0xbc448a82f30fde 0x2462077c0ef106e 0x9e42d085e7001a)) (q (w 0x3ba0b2c0ef0166 0x27943f242a392e2 0x124c3ee83e90e3a 0x2e84190821b0546) (w 0x940aa80af04ee 0x1f8c0b287db01de 0x189c63984dd05ea 0x5942d080ee82cb)))) (q (q (q (w 0xa4000416596ea 0x2dfc5ea83b90b26 0xbcc178837709aa 0x5c1f480250666) (w 0x6c00e8b568003 0x1c7c000402982ca 0x1b7c36e89390e1e 0xddc36489570276)) (q (w 0x61f480250666 0xa4126c11f0499 0x35400087930f66 0x13d426e855d01c6) (w 0x941d680ef01d2 0x1eca000c1650036 0x10cc1d48377091e 0x428086cf130a))) (q (q (w 0x157407180d507d2 0x3bc07484f509ba 0xe6a000c025075a 0xdec1ae838f0ac2) (w 0x185c3268647006e 0x21c1ad815f0caa 0x13f40c380890116 0x1c3c06180c10a06)) (q (w 0x254c31e893911c2 0xbcc3a586d70da6 0x9419984f505ea 0x1e2a014c01709aa) (w 0x3a40b2801b0896 0x1be40bf403781de 0x8dc37e86e706f6 0x1f1c17a82f3004a)))))) (q (q (q (q (q (w 0x21e00b885f09aa 0xf34430855f0ed1 0x5c402d8087004a 0x217c01b8029013a) (w 0x21643d5878b1992 0x13742ae80010f8e 0x59400d827d075a 0x13d407780e301d2)) (q (w 0x2762000c0250666 0x3bc05780010462 0xa630680b88003 0x2a3a01bc2f50926) (w 0x21e0b2801b003a 0x3bc0748001006d 0x1e7c043824c8003 0x6c17a8c130fba))) (q (q (w 0x38c07480d502ca 0x47c58d408981de 0x1e4442e87b106ee 0x16c48187071102) (w 0x59400d8025015e 0x3bc07180e901aa 0x22c3838c548117 0x3bc04480af00b6)) (q (w 0x22600081650036 0x13dc4ec81770fc5 0x40448231015e 0x7401a80ef05ea) (w 0x226101800182ca 0x59400e82f50fb6 0x941bb87108117 0x30e0008aa28183)))) (q (q (q (w 0x2a541b783e10481 0x1cc44bf89550772 0x2e430687ed149e 0x2bac14e87eb006e) (w 0x6c609827d0362 0x4077815902ca 0x22c17a87e30666 0xe243ee40b9804a)) (q (w 0xeb43f284d50182 0x10c0cd8165003a 0xbd406180af02b2 0xccc00080ef0112) (w 0x1faa060c0250116 0x2e4575844d053a 0x3bc3f180c10362 0x59400d8c130116))) (q (q (w 0xbd406180af0086 0x11bc01c40b98112 0x74032837d0362 0xbd4057815902ca) (w 0x2e201cc00101de 0x5940778039125e 0xe043ae40398002 0x454021811d03da)) (q (w 0x1fac226803712e2 0x6c6098aeb053a 0x22c17a87e30666 0xb2c138892f004a) (w 0x59407780010072 0x1b0451389868037 0x10c08e83b903da 0x155408d811506de))))) (q (q (q (q (w 0xb3400d81d70c72 0x9f416582c904e2 0xe42ff84dd02ca 0x1f8c199800101de) (w 0x6e012808b05ea 0xe243ee80870921 0x59400e8025075a 0xbd43f2808b0002)) (q (w 0xe400080ef0bfe 0x6e17a801b0fc6 0x24ea012c2cb01dd 0x1941be811b0e86) (w 0xbd401282710036 0x401c85ff003a 0x6e04480ef02ca 0x124c54181cb06fd))) (q (q (w 0x9bc04480250052 0xbd40b280010036 0x12da000ca0d01de 0x4509401b8262) (w 0x86c2d48458803b 0xa600089f0804b 0x4ec0a08c270f91 0xe60008436806f)) (q (w 0x2f2a043cc551099 0x4490874d079a 0x22e22482368113 0x256205cc001095d) (w 0x45e640c18002 0x3be22582368187 0x1d120afc0010999 0xbec2cb4165802e)))) (q (q (q (w 0x2abc593417f820e 0x441a48184830f 0x453c40318062 0x22940cd89d683af) (w 0x75c44b8a771512 0x134c000886106ee 0xc4445814f0a16 0x2c422083e10966)) (q (w 0x1740ca414f8692 0x53e058814f107e 0x65600086651379 0x24c418481810475) (w 0x60600086970c56 0x2c1a101c7090a39 0x319c5d5423b8002 0x93616a88968483))) (q (q (w 0x26a2137c0010959 0x135444542718002 0x4d402b81128547 0xb2e01c84068593) (w 0x2522178c00108d1 0x315c1a042f38002 0x4cc54342f5914a 0xbf602187d485f7)) (q (w 0xaaa17acc6705e9 0xc3a190c5910b4e 0x12aa1a4c00102ba 0x40f2434f8002) (w 0x7a600081e883cb 0xc2a186c0010619 0x4135430b8002 0xc26000830884d7))))))) (q (q (q (q (q (q (w 0x9b2133c00104cd 0x5c0cf426d8002 0xd6e0008470833f 0x11ca1afc0011501) (w 0x438043658002 0xdf6000847686d7 0x12c207cc00101f1 0x453b437f8002)) (q (w 0xe6e00b861e8703 0x1a9a1d3c0170c41 0x5c4b543a9802e 0xece00b86a48763) (w 0x185a1dac0170c25 0x5c39543b9802e 0xf8e000868e87ab 0x19621f8c0170995))) (q (q (w 0x42ab43f58002 0xee000803a8807 0x15ca202c0170dc9 0x5c55c44178002) (w 0xce00080328837 0x2f82213c0010c59 0x5c2a6442f8002 0xcfe000833e8867)) (q (w 0x19b221ac01714a1 0x434544378002 0x115e00084b48873 0x1f6222fc0170935) (w 0x5c2fb4463802e 0x11a6000865688cf 0x175206dc01701b5 0x419c44718002)))) (q (q (q (w 0x11ce00087c48673 0x33a065c0010195 0x446f40cf8002 0x114600b845088eb) (w 0x79a23bc0010a71 0x414841e7802e 0x11e60008b0c8523 0x2a22241c01715f9)) (q (w 0x407d44918002 0x124e0008b6681f7 0x1d3224dc0011241 0x44a644a18002) (w 0x12a60008c00894b 0x40a255c0011215 0x412941038002 0x12b600089bc84a7))) (q (q (w 0x2f42257c0011789 0x40f144b1802e 0xa3e000828e83c7 0xf9a13ac00104e9) (w 0xdd21f3c001002e 0x429f43758002 0x12d60008b148967 0x70a095c0010255)) (q (w 0xd8a0e1c0170002 0x410a43638002 0x5c00082f6842b 0x5e00b837885ef) (w 0x32c21bcc0011845 0x41b644bd8002 0x131e000869e86db 0x1cca049c0010125))))) (q (q (q (q (w 0x439b44cb8002 0x138e0008c3a899b 0x172a276c0010c9d 0x425c44ef8002) (w 0xb6e00082da8973 0x23ca278c0011391 0x40b044f38002 0x13f6000853a82c3)) (q (w 0xf92284c0010ddd 0x418743e58002 0xc460008310861f 0x2ea16bc00105ad) (w 0x415f40bb8002 0x60008026857f 0x9e1b5860b112d 0x1084060867d04d5))) (q (q (w 0x58c285c8010806 0xafa286c8010506 0x1ed408f87210986 0x86c26988d508b2) (w 0x4a413385030ee6 0xcac0b184030842 0xa0c2868099087e 0x30c34688011106)) (q (w 0x3e451680c10cfa 0x130e07185fe823f 0x1ed20efc64903bd 0xd1408f450d91aa) (w 0x8a461c411f873a 0x8e4508451181fe 0x2184305889709de 0x7ca11cc1df0a22)))) (q (q (q (w 0x3f428cc40303ee 0x1e5411c8895057e 0xe7400a811f1002 0x10fc1a2814f1972) (w 0x284208fc51103be 0x110c0af80bb0a1a 0x2ee28881df023e 0x286454683f900fd)) (q (w 0xd160b184028473 0xeb405b82390002 0x47c22180270176 0x628881df10c2) (w 0xa0c28582ef1355 0x4c005814f0f2a 0x404c81df0156 0x2e1d680b71002))) (q (q (w 0x21c416b80a70f29 0x2640ef88610f96 0x58c20188010002 0x4059800b107e) (w 0x2e0b1841e8003 0x223a013c49d07c5 0x22443ff881714c2 0x2ee1e382ca8157)) (q (w 0x79208fc04704c9 0x12b20a7c1fd008e 0x9f42df8163859a 0x1e6c622841683bf) (w 0x12c0ef896d052e 0x13dc0c5820f01c6 0x18da0efc81f02b2 0x256a11cc27d02c6)))))) (q (q (q (q (q (w 0x2aac27b4265815e 0x99411c8a43014a 0x207c2cd84df0462 0x8e405781de8473) (w 0xf1c025840683bf 0x11c349406f80de 0x554037877903fa 0x280427b8403000e)) (q (w 0x8408280af108a 0x24cc26182310d0a 0xb340e883090d2a 0x1e0e681b10b7e) (w 0x16940da85e3087d 0x1c27b8aab073a 0x77c14e829912da 0x2bc107827d055a))) (q (q (w 0x4b43cd40078b42 0x1be0038159014a 0x1bc07181270f75 0x31443764007800e) (w 0x215c3cd809f10ae 0x49e023860080df 0x49c0d8c6b70805 0x7360378857079a)) (q (w 0x4c43dd836310cd 0x3a446e41df879a 0x8046168482841f 0xdcc256815f03fe) (w 0x1f4443e88910bbe 0xb2a11cc81f079a 0x111c22283f10722 0x215c19988a110fa)))) (q (q (q (w 0x29bc11c85351616 0x77c236820f103e 0x4c43dd83331142 0x1bc0e681270806) (w 0x1be00e8857079a 0x2274628829f16e9 0x100c42b84bd02be 0x1bc403801d16c2)) (q (w 0x2ad200ec3cd10ae 0x1be14285db0b1e 0x49e2188ad90171 0x157a02dc05b0805) (w 0x2bfc3bc41cd80a2 0xc244e682b683bf 0x2d605a816c841f 0xada0d4c37b0351))) (q (q (w 0x16ea11cc2b5005a 0x135416888e10e3e 0xcfc1bf80f908ee 0x21c444580fd17a6) (w 0x11742de42658f96 0x19bc18082b4852f 0x3e406086770c56 0x70c19f42998442)) (q (w 0x32ec05c41c385c6 0x2e6c18f429d8666 0x17944a0429f8f2a 0xdce1cf880086c7) (w 0x27b21bdc4f90b29 0x245c3c143318662 0x17621c8c81d1882 0x92c22d439f8d62))))) (q (q (q (q (w 0xbac201424b84ae 0xed4275861a85d7 0x8840ce81a30b2a 0x68c21a43e3827a) (w 0x18ac15b86b3033a 0x55413643f18182 0xcf619e80bc87f3 0x1de20a2c41b0289)) (q (w 0x13140c94417825e 0x32e20c9c0c7020e 0x1a7419a441f88c2 0x13cc1a88247037e) (w 0x4ec0ab8339069e 0x307c47c81e5050a 0x1afc3988667076e 0x1aac5fa80c30182))) (q (q (w 0x64c13c41bf8086 0xe5c351809104f6 0x18345128a11037e 0x330c0068003023a) (w 0x64e22181d50c82 0x7f460b816f0ed1 0x18e41e38cc709e6 0xb340e881cb0b12)) (q (w 0x15dc03581091152 0x128c13e80c7007a 0x24413d8279020e 0xc021811d0d46) (w 0xf8432080f3001a 0x107c30885e915f2 0xfc43b04003801e 0xf60fe81fb0606)))) (q (q (q (w 0xf435586bd1029 0xa1419c85170a26 0x30c3468731183e 0x64c20b8003072e) (w 0x8c47282290bd2 0x330c32081d50886 0x35445b80f315f2 0x100c0588429022a)) (q (w 0x13c021811d0d6e 0x107c02e800f001a 0x10fc19b84408007 0xf6097876e8047) (w 0x2c408e80030231 0x2b840278ca08007 0x100a001c0b10006 0x63c0e44091881a))) (q (q (w 0x1cd2063c1f303ea 0x28ec05e410994de 0x63e5ce840282df 0x64e39a83010d05) (w 0x100a02cc0590805 0x4cc58141bf841a 0x47406683fe8393 0xd1c1eb40cd8006)) (q (w 0x97c15a41cb92ba 0x12430d81e3033a 0xa0413f830103ce 0x331a0e8c667060a) (w 0x462106cccb1396 0x124213cc0610082 0x100a016c02d005e 0xccc043402f835a)))))))) (q (q (q (q (q (q (q (w 0x6b60f88402810f 0x9c20f8c5cd0805 0x86c1d1433585aa 0x1fdc1fa87fc866f) (w 0x18a436543a38fe6 0xaee15d8402876f 0xca2122c2450805 0x10c2033c06705d2)) (q (w 0x22cc33b895300de 0x3ee07d840280df 0xec2174c15504d5 0x12541e582630d8a) (w 0x57c4a9893906ba 0xd7607c837f05e2 0x27c4a984e317f9 0x203a1d1c3a301f2))) (q (q (w 0x16542c9822107d2 0xf5e17f84088763 0x12da185c7170615 0x102609883ff8072) (w 0x9bc4e283730c65 0x30c3468248882f 0x7a2124c26f1286 0x27b220fc13d0276)) (q (w 0x2bcc6614461818e 0x194c0b04495807a 0x6060fc818082c3 0x128e26d83a70ded) (w 0x1182261cc1f10f1 0xc5a0b9c1730662 0x29bc25643178526 0xe7a198c60d04fa)))) (q (q (q (w 0x1174212439f85c2 0x227416a86fe884b 0x29844224461900a 0x131640588430fe6) (w 0x20745188365103d 0x14366418a7289f3 0x12b2288c3570271 0xf744ae452985aa)) (q (w 0x112459e80348a57 0x5cc201452d8886 0xf2424c840682e7 0x114622884b08793) (w 0xa2e1e4828b0c46 0x1e8c537849d084d 0x3f44034533903e 0xb7c1cf453997a6))) (q (q (w 0x13e4256873108a6 0x16ac51887c10186 0x100a1cfc81d103e 0xfec14b4425884a) (w 0xfee1dd8894852f 0x3f229dc4830961 0x12c21cfc7ef073e 0xf2426883b3089e)) (q (w 0x12c65f185688767 0x181c2fd839507a9 0x30c39f82d50596 0xf5416c8622872b) (w 0xf56358833885b3 0x30dc5e982d50301 0x30440c8871112e 0x113c22984668303))))) (q (q (q (q (w 0x1cfc24684ef06d6 0x7142a0444f8186 0xa4c3ca41a18342 0xa4e1d48714838b) (w 0x2c1214ac2950785 0xeca1d4c08b078e 0x14420143a7874e 0x114e5d2840280a3)) (q (w 0x119e27584e90bf1 0x180c0c28013166d 0x92444844e982ee 0x133c444453d90da) (w 0x10fc1fb833c8a7f 0x248c19c433d887a 0x27ac1b0454182aa 0xa5c4ee80bc86c3))) (q (q (w 0x139427f429788ba 0xdbc21b44ff89ce 0x5060a084a28a8f 0x13602683b90c61) (w 0xaf21dcc0570cf1 0x18403a44a38346 0x103203ac38504f2 0x113a13cc06116ca)) (q (w 0xfa40eb440d8b56 0x203c286881e889f 0x152655e8b4e8a1b 0x40c1658caf1421) (w 0x153635b87948207 0x300c64684af0281 0x19f429a815d0283 0x154e07c8a2d0182)))) (q (q (q (w 0x155e0a1806b0231 0x157e4218a670775 0x1ed22b0c9cb1421 0x2064430889701b2) (w 0x30431580b90d9a 0x124206cc0c30e7e 0xebc19986f509b2 0x11241dd835d0836)) (q (w 0x2e449984d1097a 0xd761b5835c875f 0x18451b88a707bd 0x2cf44554061870a) (w 0x127450a45658886 0x15a651b84028acf 0x219a2b5c4d70b31 0x2d4a2b9c79b0e4a))) (q (q (w 0x11ca044c4a10112 0x15de40f87a31882 0x1d844058c410255 0x4ac3d345878f06) (w 0x4ae3bd87590cea 0x163e52d8bc90f0d 0x4ac622849d0d85 0x15945a7412b8942)) (q (w 0x8ce1198458893b 0x207444e84c910c9 0x13262ad8b1288b3 0x100a1b8c21b06e1) (w 0x6cc20141af835e 0x5c60b884028367 0x100a02fc05f0805 0x59c201417582ea)))))) (q (q (q (q (q (w 0x7ce0f9840282cf 0x100a0dbc1db036d 0x82420141f583ea 0x85e10b84028413) (w 0x100a2b2c1db15a5 0x2a7c20145919316 0x166e0ed8a3c8b2f 0x100a0a9c1530805)) (q (w 0x2b0c201459f967e 0x168e39784028b43 0x100a2aec55d0805 0x25dc20143db87b6) (w 0x169e5ba84028b4b 0x100a03bc0770805 0x2ddc20144118822 0x16f60ed8b728b77))) (q (q (w 0x324a2e0cc070805 0xca420145c583b6 0x1c603884028653 0x100a2e5c1db0de5) (w 0x107420145cd8c32 0x17565438402883b 0x100a2eec9ab0805 0x24b420145df92ce)) (q (w 0x179660c84028bc7 0x100a2f3ccaf0805 0x76c12945e991ba 0xc6e18d840284a7) (w 0x9d22f6cb950805 0x2a2c201427583b6 0x158e2b184028bdf 0x100a0f7c1ef0805)))) (q (q (q (w 0x2fe4201424f849e 0xbbe17784028be3 0x100a2fbca570805 0x13b420143d387a6) (w 0xe961d2840289db 0x100a2fccbdf0805 0x2a420141018202 0x37e06f84028153)) (q (w 0x100a005c00b0805 0x15420144018802 0x19e033840280ab 0x100a073c0e70805) (w 0xbec20145ff93be 0x76e0ed850a85f7 0x100a063c0c70805 0x1a1c20141cd839a))) (q (q (w 0x2b605684028a17 0x100a03ac0750805 0x9e420141038206 0x18065a2840284f3) (w 0x100a2a6c54d0805 0xc01a406180c2 0x4740d881248807 0x14262258508824b)) (q (w 0x1172309c11d0e35 0x150230bc4d31862 0xf8c15a45418656 0x16a411e84308c33) (w 0xdf4526809f0436 0x30c398803518de 0x8f63c980b915b2 0x1d403680150be1))))) (q (q (q (q (w 0x17140308569042e 0x18626e8a97070a 0x1b440aa815d0be1 0x3f4441867d03ee) (w 0x8da03ac2210182 0x4c40998c69115e 0x1dc0f98119002a 0x1a34373830d03ee)) (q (w 0x1d603a881880ef 0x15641b7895710c1 0x2b5c06a82bd0336 0x2e433f86cd0132) (w 0x884201828509ba 0x18403a8819042f 0x11dc0aa851880c3 0x1d6060867d1406))) (q (q (w 0x17c03a8aed13a9 0x1860308894846f 0xafc218c05b00e9 0x142a28cc28504ba) (w 0x39456b4559823a 0x14642ac815d0d5a 0x1b44142867f0132 0x156611080c10cfa)) (q (w 0x20642ac82170a31 0x186306889500c2 0x1de06180770329 0xbb210bc05f050a) (w 0x1b9c134832b12aa 0xe141d488a70cf2 0x6c41f542698892 0x85e10b82ed823a)))) (q (q (q (w 0x15c28cc1331559 0x97413a819503b6 0x17c610b8559850a 0x30a422d80e50199) (w 0x318404c821b003e 0x16a407f81db0ee6 0x474060834f0cfa 0x6442018449025e)) (q (w 0xa1412e801f825a 0x225403082170be2 0x1de02d8076819b 0x6c40c840ff850a) (w 0x225417680fe842f 0x33412e82be81ff 0x50441f45f181fe 0x19f451688830842))) (q (q (w 0x97440c80c101f2 0x33407f85f10806 0x186306853500c2 0xa1440c824d0959) (w 0x11c400f40cd80c2 0xa14201825d0892 0x2254066806105da 0x96c1f7815e803f)) (q (w 0x104414a8107078e 0x1b4410d801502ce 0x17fc5768155054e 0x19f41668a6f03e6) (w 0x3f406084ad03ee 0xa1400f806104ba 0x136c4fa40cd80be 0x188c501832b0dee))))))) (q (q (w 0x19f451682cf0786 0xf7402b81f903f6 0x3f406080f9095a 0x2224456815d0ef2) (w 0xa1440f87d110fa 0x2cec0e4850c81ff 0x12b41ee86e714de 0x22b43b089bf0186)) (q (w 0x33407f8529075a 0xa1400f80610a6a 0xce40e48c82803f 0xdb4100851b0ec2) (w 0x12b43738a6f0766 0x207c40580fd0186 0xa143e08811102a 0x19b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131955825270898),(1,1761313),(2,1277980),(3,1135009922716500082),(5,9150625494890412138542),(11,6368924221690545846916723656425482),(12,1490998),(13,7140032177226189420717021088899104),(14,76170222400688169639215121),(15,614089292363885597105941045280),(16,16711803063),(17,981902929555538035),(18,124252666609715),(19,4612208468973270073373),(20,311),(21,113652235457531251960594505),(22,58830448975883),(23,102815948431406),(24,129208120172658),(25,6862873409089941487648),(26,1753174),(27,1612415116274950179),(28,353),(29,1441220608355901472),(30,126453501706273),(31,14430036122),(32,14161666199),(34,117661637238967),(36,14351922699557398528015),(37,138553096110173),(38,2877845207782699163658),(40,9731956782),(42,1085494515131858990),(44,113809185431598),(45,1171502),(47,13892706350),(48,9335169523212673826871),(49,136903627808882),(50,8523359635189950996526),(51,68613440102104832433602606),(52,9298276019114752237646),(53,15503999119),(55,127243907144467899847467030),(56,1121523315976249390),(57,16980066362),(58,42921109613199456930742304),(59,9150666026728846376992),(60,14315123789751940145186),(63,8523418198480667705551),(64,931007081019790585770514645048),(67,69521130518900802700566599),(68,623986464931942244692758552608),(69,1585333595127021600),(70,11585118260682304167978),(71,1639378441399312428),(72,1053944578527313966),(73,69520835506133846121111594),(74,5111781304272878963901548773171247),(75,120407060586638),(84,1085494515870269486),(85,792357796619918102712984354848),(86,968376186747904046),(90,118211393020046),(91,102816619053134),(92,428),(93,14026506272),(94,14228750536),(95,1441184319908610073),(96,432),(97,413),(98,4612095889977903546400),(99,833264898251276334),(101,11807033199947459985440),(102,5111781307900542019586658207719456),(103,50583642456090),(104,13960339607),(107,6369290704535133238451958136061979),(108,9298239996919433887851),(109,1824007880823816219),(110,10201292833),(111,15503540270),(115,779216205164716078),(118,981902930159788147),(119,1585314902959194137),(120,824258247879999602),(121,118211191816345),(122,31738066224962816346284066),(123,120408805449881),(124,420),(125,11806974655894640771104),(126,66524144861216),(128,1085481321462112302),(129,74962256221649565173268512),(130,102816619290738),(131,12081004712),(132,76169189527141825707958298),(133,837770146072354931),(134,15503851727),(135,11806479189566281744401),(136,136903762043084),(143,26599319866398691018670097),(144,6641602578040793268257),(145,32438814482449),(146,85771571019809),(147,48384350765078),(148,30789479899153),(149,871585959134056323022274560032),(155,1135039051452530730),(156,62476170258210127769589112657001414690),(161,15503999127),(162,309515236398254119927551426594),(165,136903761952921),(167,1360130521329647633),(168,1135043459901522009),(169,14430101550),(172,842273745968218226),(173,13208413748962376736809),(175,5906235424),(176,421967084667289578646179748031015021772834),(177,12684034080),(178,2028456387322359838346022978994186),(180,9298240006267967594703),(182,118211392749710),(183,968390482211733654),(184,12282290222),(185,1040432129304018990),(186,15503515694),(188,127006882013353),(190,14905419600110645796898),(191,9334894775044209459368),(192,623994323982922495002189094944),(194,1058472919313989746),(195,1040449724912812182),(196,6369444173129812637842476311650351),(199,132502560841774),(200,10200817688),(201,4243016879569996300310),(202,1080966175619743776),(203,136355549880457),(204,118211594543287),(207,32342455257719094366240786),(208,13355924648405873598509),(212,13355924648407215857675),(213,52174349017582079009859655311515041832),(214,1058448728111824942),(215,129204227498030),(216,10738671662),(217,129205167022126),(218,8338910223695779127410),(219,128654404575279),(220,1135026965146902621),(222,118209782366265),(223,132503030603822),(225,4612136397083970347034),(226,131951596871737),(227,1540279456911474758),(228,14429692049),(229,8634116677870652891278),(230,132502292406318),(231,986402131404865678),(232,589421233734336549391709442841101262397458),(234,136349106503713),(235,68725584314442),(236,31738066265495212992593954),(237,8855473083354196598806),(239,96723363376734269283237904),(241,7870322672225898957079418149060642),(242,1360113478899417102),(243,8782530964222715566986650928168974),(244,1360112928808026126),(245,9150666024530091565088),(246,10335994001),(247,824256050064703534),(248,1121523314097201198),(249,96768164479022),(250,93469629595694),(257,1837526379173314600),(258,14429667473),(259,1121523315238363340),(260,97318121644078),(261,8043748792324112695411),(262,15704342561),(263,6491148554827686996450446789574682),(264,96723215973965194959642656),(265,9335110950026084720754),(266,2176927492972508094490),(267,87964017500184),(274,8634062633025789968498),(275,2312442299146564760276648040136722),(276,118210050629785),(278,100617462112370),(279,102816485367922),(280,102816619585650),(281,9003029023752843591794),(282,100067639189619),(283,614080827189509258950987857952),(284,1414163272303001611),(285,68724845707293),(286,579420621525262547955529220151),(288,1585399024592289884),(289,132503365976118),(290,1058448727105191982),(292,309519770349819125342000234528),(293,115461137539186),(295,12550856750),(296,75264487744112170787610739),(297,1080943079433035808),(298,7969808679346279465096),(305,846853145309220565352855535686),(306,594281945260645027912400371744),(307,1396146674501828646),(308,626468692350911006044066603040),(309,1396146674501730326),(310,1396146124410372118),(311,416),(312,32989040082969),(313,12282109985),(314,1080943079164600352),(316,1053956124741730350),(325,58488567363348641111710952743778910233),(327,25841274978329),(328,1441218403963764753),(329,1643868845209387080),(331,596758131850837812301245366386),(332,4243016879570600337430),(334,463918595677175822),(335,846823530906807084782120001591),(336,136901614207129),(337,1080992561147732067),(338,136351858475181),(340,1441182670238515217),(344,14430101654),(346,1414163272303001642),(347,1414163272303001626),(348,1414163272302936090),(349,1117024664487215150),(350,517946396431958042),(351,74962256289203565623631904),(352,9150666051479267647654),(356,932329795529916561),(357,6174670880),(363,247615513834305575259969101846),(364,306084846928036256627459973148713239285882166704406562),(365,517973337956999210),(366,1277985),(371,1139535512979595432),(372,1396207697464320022),(373,1117024664487059502),(374,376865),(375,129205166858286),(376,6174736416),(377,517964540790104090),(378,12987588811663223259288),(379,309521583517102044509360095249),(380,139102919409821),(381,86321998733358),(382,130872972157233148266405920),(387,118209782194321),(388,175925887434784),(389,2268332864237751696078384669001728166583506698423408803872),(390,175925618933792),(391,11437526309087280939033),(392,9298239994718128398368),(393,72542264476315556633788463),(394,1117024661198209072),(395,1441218405171699737),(397,96768365830190),(398,136354006147224),(399,12618117929805699014681),(400,76472896852210410891444338),(402,986406526230118514),(403,986399382491603098),(404,6936818037214422122542),(406,1080963976328306711),(407,4868318111417775994417799922114592),(408,1085469777194090528),(410,562982392705581081),(411,6644457523),(412,66527433523256),(413,1116993322633592860),(414,8523382169133892862102),(415,4026925088),(416,193520221224992),(417,1040455773166665935),(418,14429937710),(420,93696215596118192817561625),(421,8080516178031825715357),(422,12282093625),(423,66528238829624),(425,623994626214584615929455706284),(429,414379548256632864),(430,309519467896949264999437090848),(431,1441220603993653277),(432,9150643533480527052914),(433,131957033476273),(434,563016481593032760),(435,131953543487632),(436,13893034017),(437,68725584363552),(438,1012672735531866478068896120864),(440,124258907734067),(441,1080966177365057587),(442,563016479982411856),(444,83016886444082),(445,111829918476949987696984103),(446,544983387359035417),(447,424),(448,481935743771099215),(451,121510666289355),(452,8634062632476034154611),(453,1058466322848104590),(455,1630361895557537869),(456,614074480144493363152495763488),(458,2535598340523667732527831314759712),(459,12214255649),(460,1630361895557636173),(461,222653386473482),(462,109413957820530),(463,5111781294601472267372927866322976),(464,129207784546474),(465,569518312129322200471960215577),(466,1049437680767713326),(467,7139717702068905082258496086491146),(468,106394143082204136831901728),(469,1558296054712647754),(471,20771641887984023778738863484141125664),(472,916141522391061676920597569591),(473,123323420671536547930693664),(474,213857293451274),(475,284753715345052498620337020950),(476,1058466322848465041),(477,1585333595462623264),(479,114363102478503),(484,1585335793613381664),(489,9150517408498549981230),(490,2454424128408890953772322569682978),(491,6368961373795883984928796530057262),(492,127558852665510),(493,1058448727910498350),(497,61479127524810860449049741262502297618),(498,517967839459205205),(499,2332742054721878788405404268511246),(501,1245217),(504,30225359365397192252915738),(505,119857237147681),(506,4243215057748501389391),(508,1396207697397170198),(509,12987624852546682282016),(510,120410953375858),(511,76171477148609492753768480),(512,132506654990382),(513,704545),(514,299613227610234533879222730786),(515,193520221159456),(516,623996740801431487588636221472),(518,37783396492995237396570144),(520,114363102445614),(522,1135033560404377661),(523,594281949503914164043688362099),(524,9150404784419448447030),(525,1824026575273435208),(526,127558852730926),(527,166029410197518),(528,1080990366620311591),(529,968389380955103382),(530,1085496718315634734),(531,563016481593065532),(534,1080977169930641423),(535,175929981108249),(536,4243016880121228673056),(537,1837537374155546696),(538,30225322453892447099748362),(539,517972787932512298),(540,26391433527334),(551,563013181447528522),(552,1010265462141132813510994296857),(553,113811735838766),(554,118761685901495),(555,68727262109756),(556,63145348291008883589319002928257589277),(557,134154512908402),(558,129208120270962),(559,1837523629790265373),(560,777502516148259315945191202842),(561,4237311745521495003116912528462460427499331618),(562,8670987648570161209459),(563,208915598712892),(564,68725382774813),(567,15705333875),(569,68725382578205),(570,66526628208720),(571,3758489632),(572,463919145969901590),(574,134705409581170),(576,986405979695562867),(577,1837523629521952844),(578,644071375254183978),(584,58830449360938),(585,8080367507011749019670),(586,886434588963667251901177192481),(589,9298122869241979469856),(590,1117006517242740825),(591,13355925646),(592,9298086840444423700512),(593,4243016879570935824395),(594,63779392602162),(595,8634112154473641828406),(596,11807051246232075108384),(597,8043708243432174190624),(598,4026990624),(599,11437373171306787553299),(600,4192877687674215226488315869274474325018812470),(601,11807033183452638183479),(602,4612167936026800947247),(603,871585959134056323021737222176),(604,299616249814139143055070216218),(605,1666451723256750181),(606,66526292607008),(607,12322888959833724805134),(608,842273197286178931),(609,206724829847640),(610,792357796619792001923417751584),(611,9150566931046450462752),(612,1058470168655405131),(613,1441218405239021600),(614,47834259308566),(615,68723436568618),(616,1585333594590093344),(619,194620672491619),(620,194621209362531),(621,194621209395299),(622,15436898419),(623,15705358563),(624,1017933926604423282),(625,517963990832963606),(628,1121525515335164018),(630,42921109613198906570842138),(631,68725584298016),(632,11142315338119445266446),(633,4026990640),(635,842273746773524594),(636,76171477058551791911370810),(637,1058473471284658290),(638,74961444560395731504414752),(639,196819494412326),(640,103367400792108542871592982),(643,15089999657227509891106),(644,76171477202630144468377625),(645,10738647086),(646,871585959134110398105921208352),(647,1040455769877454919),(648,511804786755264798560540500223205111595042),(652,86321394728983),(654,1621353597059530792),(655,108816532174561988472799270),(656,463901001343385614),(660,68723436617760),(661,132506654990481),(662,127007485534297),(663,127006076756083),(664,9003029041347177382002),(665,9297996768450333007930),(667,4464634531778367258656),(668,9297978734806208741408),(669,1010265462141132817909242495008),(670,623992506203507665308861448224),(671,9298194897142962077738),(672,8522940745992001486887),(673,32947139636544433371283490),(674,8338914727845095194738),(675,914293953456300074),(676,1117010369224900697),(678,131952133128216),(681,581866276650408881920485548079),(683,15503999136),(684,594280739729400155699715366944),(686,8670987648019868377134),(687,871585959134110393701231083552),(688,131955221012561),(689,1053962173465051182),(690,8670987640872774352943),(691,1711436585125765149),(692,114363102478382),(693,111838699127129623132520498),(695,76473598062703732787036274),(697,846827157241300861127171432503),(698,127558852665527),(699,76171477058537500742991904),(700,837770147146154099),(701,1135039063399170220),(702,827014676889565655717609332750),(703,16107307041),(706,1121520564580032626),(707,9150512904347959033914),(709,986407080079573106),(710,75263971167721363864731762),(711,6937153599133337569508174022197303),(712,1085494517078237230),(715,8375664079362954739758),(717,1058470170803519535),(718,129208187412594),(719,1053962173465280558),(720,93469830946862),(721,11812552750),(722,113809789468718),(723,12349530158),(727,1121511768487010418),(731,13724918087124272185396),(732,13724936101522781667380),(733,114363102060590),(734,8707921672960638025775),(735,8670816494190054449266),(736,113810863341614),(737,931043344219167655751412285492),(738,8670987648569691291695),(739,3691380761),(740,4243233054552609906714),(741,1053945129088532527),(742,127008761372718),(744,1139534962821079154),(745,1017933376915914866),(746,87971266175022),(750,8634058125027579117614),(751,113811266027566),(752,896318592710262899),(753,113810192154670),(754,1062978719843835950),(755,118207768829998),(756,10336018478),(758,1058455326389551150),(759,127008761053230),(762,102266863665267),(763,14429667374),(764,127008761307182),(768,127007486197806),(769,1058473471284396146),(771,68726725247035),(772,7505070978810781986970028349177906),(777,1261601),(778,1121516718168154226),(779,916146661986501892092209881143),(780,4126065275490658244014179815101666049476853778),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(785,15089887040847405711394),(789,3547451),(794,6369300612288459218998474782474287),(797,118761685827751),(799,3186971),(800,10470162465),(801,1040451924875460722),(803,14499591230488700059682),(805,14794739135668052885538),(808,11142297321521979711530),(813,15503917271),(814,6973639401789924311054),(815,120409141239978),(816,481918149437308975),(817,1441184320109936669),(819,3547439),(820,247603725700719154157431570448),(823,11437499272096421175318),(825,8707921672962785788108),(826,1116978479696125980),(828,1058466322848465038),(829,102265050841121),(830,3547447),(831,30790016974870),(834,120409074057386),(836,14020088512500852293692),(843,3547457),(844,3187043),(845,12550668445),(848,3318099),(849,12282306713),(852,3959816221),(853,463901001410535438),(854,126454307012641),(855,12482723873),(856,31738066224962816346259490),(857,32989308600346),(858,15503843409),(860,10470236193),(862,1441220604195176496),(863,3514703),(870,3514715),(872,1396182408629731366),(874,13208332681419567013961),(877,12987489730268840796240),(884,102264245534753),(897,8486322008206566809616),(902,3416427),(908,544961395582771217),(909,1310874),(911,3449203),(912,96723363809133159824875552),(915,14698152093),(922,517946946456313882),(928,139100771729565),(936,87971265175567),(937,1504245711217238030),(938,100615380738099),(949,871585959134110393705593700384),(1002,130872972157180921396854798),(1030,963872582959571002),(1106,131956026343517),(1110,30789479956497),(1111,136355549216857),(1113,3449209),(1116,1117012018828288152),(1125,1585317101915709472),(1129,86321998774417),(1133,72538648572195291275821096),(1136,3481959),(1138,120407060586646),(1140,3383355),(1142,13892796566),(1147,100616052613262),(1148,1360113478899384334),(1150,13355974798),(1151,131951864815675),(1158,481917599077490714),(1164,118209782169742),(1167,4464634533977860276256),(1170,2629947),(1172,968376736571383963),(1173,129206173704365),(1177,3514721),(1180,3481935),(1187,3481903),(1191,3383607),(1193,3449175),(1194,3383639),(1199,1117010367546597430),(1207,9150404799263056519191),(1208,120409073827982),(1217,32989308665882),(1230,106394770266968804477763616),(1235,120410080493651),(1238,3383667),(1239,623994324019996184319509495980),(1241,1053962723422486682),(1242,85216178167858),(1245,3652689537967054798858),(1247,837748151007264784),(1248,113648325319781065383968884),(1253,1253521),(1255,13651153631026661179442),(1256,1116994972370288697),(1258,136349642858551),(1262,1085496717980950733),(1264,121510666354899),(1267,120960977617083),(1268,100617193595030),(1274,13208332681418425950255),(1275,13892845718),(1281,11437499272096421175334),(1283,13893034144),(1288,131955220938833),(1291,138548934844507),(1296,100954161410918086504472593),(1298,131951059410991),(1300,13892903066),(1302,3449191),(1304,1116994974383554617),(1313,136351858401432),(1314,136355548438583),(1317,136355549462585),(1325,1540278906819895321),(1328,11806479223651947700256),(1334,8154384215269987958920),(1335,138550948626493),(1337,1585335794418778144),(1345,120409141239986),(1353,12282232974),(1354,12618036865563303231567),(1356,114363102445713),(1357,2312442300355490579888528234397719),(1358,118211392774289),(1362,113812004118673),(1363,120407261945998),(1364,2312442301262406305528384630046738),(1365,128658095661223),(1367,128107534688406),(1371,15571149026),(1374,13892845721),(1387,10335993889),(1388,3514711),(1389,118209849516192),(1390,16980033590),(1393,13960339658),(1398,13892821145),(1402,118211594076303),(1403,1058466873409683661),(1404,14430126223),(1407,1441220604195176480),(1410,129207314809039),(1412,1441220604195110944),(1416,12765628834750780792858),(1426,972895730301067417),(1428,130306826453197),(1429,12282208401),(1431,56826525286097205461726660409856114698),(1434,113809990828177),(1436,15053101674829869383732),(1438,127008090284239),(1441,1117024664621293736),(1446,136349643120727),(1447,136353804386393),(1448,136351656902713),(1449,963883580156223566),(1461,1135020365459718225),(1462,927827294809628700),(1463,9150666051479267508390),(1464,100615851294873),(1468,9298240006267967209642),(1470,10335035415),(1473,2214813719),(1474,1693419987324821559),(1479,124806650757288),(1485,1080990368231252039),(1488,12349530255),(1497,1139513522210095258),(1502,9150620988537844391975),(1513,68723436552224),(1523,1116992773615460380),(1525,1135043460169924701),(1529,11806461172968749006865),(1530,3506223),(1537,108202661326189092844003375),(1541,702640715096104976),(1542,702645112874147868),(1543,9298212957725321977899),(1544,1085496717980688557),(1556,87971266240657),(1557,1135043453861175351),(1559,113260167282721),(1562,9150639005135377129515),(1563,1080992565912002603),(1564,16107372577),(1568,1116994972370542650),(1570,1135043455740772441),(1571,1135043456009175133),(1572,1135020366264770638),(1574,138554572505181),(1581,32438747373585),(1582,481918149437284378),(1587,131955757875289),(1592,12349530272),(1593,15503655095),(1595,13893034138),(1596,9150512881256066572303),(1600,136355549724761),(1601,1117010367815032890),(1605,102264782405665),(1606,3800385095994014294027),(1610,115458788237401),(1611,131952201048088),(1612,10470228001),(1614,837748700964577338),(1616,10201727009),(1617,8634112156672665083962),(1618,136355616096376),(1625,14430101658),(1627,91277847448039477437923375),(1628,14497276047),(1633,113259361976353),(1634,119856431841313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ea07fc2850861 0x57c0f98443002a 0x5060e48b6b00b6 0x745c2851b0cd1) (w 0x29bc1678141006a 0x12b40fb81c10e62 0x211444480fd0186 0x33414287d110fa)) (q (w 0x1dba00ec061003e 0x14a400e41418392 0x18400f80cd050a 0x57421a86d0803b) (w 0x131443e8889191a 0x7ec346867d05aa 0x30c06084ad03f2 0x974066801d01fa))) (q (q (w 0x7600f828500c2 0x35415984850225 0x85415783f0803f 0x1b441358099003e) (w 0x30419c867d0a36 0x207c43e888902ba 0x13ca066c285023a 0x1f430e82e103f2)) (q (w 0x146c2da86d104d6 0xce41b2834f0cfa 0x204440a815d0182 0xfc20b3c2850f82) (w 0x9ac04c801f803e 0x30433e815d0da2 0x80614284f303f6 0xd5c350837504c5)))) (q (q (q (w 0x1f24358817d06a2 0x16cc2da81f90402 0xd3c2798ad909ce 0x112405c833906ca) (w 0x59c10ac2d5050a 0x112408e8061019a 0x7600e82ed0806 0x17da126c5291139)) (q (w 0x162c0d8813101d6 0x110c12480350162 0x275444e88790a6a 0x18440e82ed049a) (w 0xf440a2425b803a 0x2f4c0af82f103fe 0x179c3bb825b028b 0x9344ea828104fe))) (q (q (w 0x207443c87cf006a 0x741768061113a 0xa5609881b084b7 0x14d41248395188e) (w 0x1114223889d10f2 0x1ddc0288096854f 0xdac0a287b910ca 0x51643c87cf08e6)) (q (w 0x2754140827f054e 0x2074176825b049a 0x93600e8061113a 0x9b411c807b1375) (w 0x147c26d82210e6a 0x7e434c86470e0a 0x2f4c140827f03c6 0xb5443c87cf095a))))) (q (q (q (q (w 0x304315867d0cce 0x7a12dc0f9145a 0x13cc133809903f6 0x7e060867d04d6) (w 0x10e4153c1a30099 0x7c18281d10d56 0x474201812f095e 0x30433e862b04b6)) (q (w 0x221c16a824d177a 0x20743e78879113a 0x14d412e8061003a 0x960128266803b) (w 0x1652030c60b0039 0x1d820e8c4eb09ca 0x2bb4537424d8392 0xf5c141879b067e))) (q (q (w 0x96e02f80750492 0x1c7c0e88249112d 0x18429a82af81f2 0xb22159c8190442) (w 0x1cd43ca809901aa 0xb5419a826d04a6 0x18412e88970842 0x30433e88190442)) (q (w 0x159c24680e08593 0x18fc2a1807b0c0e 0x1cd40fc81fb04fe 0x78c13683c9191a) (w 0x20fc16a8bd315fe 0x225c3e588830842 0x19f438f81d10592 0x1a34373873f0cce)))) (q (q (q (w 0x30c06080f90442 0x14d412e82b31032 0x6c464540e180c2 0x35427641e3823a) (w 0x47402f85e30567 0xe5608e81b08593 0x3821e8c05b022d 0xfb42b543ef85da)) (q (w 0x188c30d83b50dee 0xa0413f815d07e3 0x3545be867f04da 0x1cd411c813d033a) (w 0x74444b82d5099e 0x18ac38f88190442 0xfbc06080f90cfa 0x18429a80e10806))) (q (q (w 0x1406a81c281c3 0x15343ca81310bd2 0xa0413f81ab027e 0xcd45e98aff08ce) (w 0x14d444b881905aa 0x30c39f868d00c2 0xee20d5c0c10c56 0x220c3b989f50656)) (q (w 0x17142698897021e 0x28b4061868d00c2 0x43e0d5881901f2 0x1e542a986150069) (w 0x225c19a8883107e 0x20640708061021e 0x118a087c01d0356 0xdac246840f06aa)))))) (q (q (q (q (q (w 0x21c4430845709de 0xb545e98aff0f96 0x30c39f868d112e 0xfbe2a186068773) (w 0x6ac40c810f0771 0x144553410f80c2 0x4740d88ca11932 0x219c1ca80dc8357)) (q (w 0xe56176810e81bb 0xee644485531089 0x1944355813d054d 0x574257801f060a) (w 0x19f43338403023a 0x272c01e42a78182 0x4bc0968191054e 0x225c16a8467075a))) (q (q (w 0x18440c80c30e7e 0xa9a210c395021e 0x4bc44184030aa6 0x30c39f82d508ce) (w 0xe5421088190772 0x43c20180e100c2 0x304315825a80c3 0x3e438f822103a2)) (q (w 0x207c227880e81c3 0x34407588ec821f 0xa9e09a81b084b7 0x76030860f0039) (w 0x18640a8c031015 0x18020efc8ad03bd 0x1aa45f34395870a 0x12ec11b807507ae)))) (q (q (q (w 0x30407c862b0e3e 0xe5402f825d0a6a 0x8de0a9801d1032 0x16c20e836303e5) (w 0x196a1b1c65b02ea 0x721cac15f0886 0x12f444a436386c6 0x1d211bc2371422)) (q (w 0x206411b8051148a 0x58203ac363006a 0xb44167817b0276 0x19f425684771406) (w 0x3e438f81d10182 0x1f3c18541618442 0xa14140827f07ae 0x1c7c0e8824902c2))) (q (q (w 0x30407c868d0c56 0x1e620bdc22111d2 0xdf410b4237813e 0xc2e1108403023a) (w 0x75402882b30ba9 0x1d40f1811d0616 0x203c582880a80eb 0x14dc24683c7079a)) (q (w 0x1d8414a8c410722 0x974518881d0392 0x202c17d8c9c8567 0xf1c4078b0501ca) (w 0x320c48f8537091a 0x28c440e82b3006a 0x9c3d142b384ba 0x207c2d582b314de))))) (q (q (q (q (w 0x97440e8a310c1a 0x13d429a817b00ea 0xc52013c2ed003a 0x7240ca4075944a) (w 0x9c142825d00ea 0x2e140aa850e82f7 0x22cc36881c70c2e 0x1a444a78955135a)) (q (w 0x36c25142b38d1a 0xc34167817d0736 0xedc05082b30996 0x36e142822107d2) (w 0xd439381310625 0x320406d8861032a 0x1f2c438817b006a 0x74013825d050a))) (q (q (w 0x36e44a88190442 0xaf418181e103cd 0x4ec56b80d51306 0x2640508a0303a2) (w 0x3e433f867d0e3e 0x5ee11084030182 0xa1406d80271032 0x18ac0c486bc83c3)) (q (w 0x62616a86970cfa 0x8e40f3c19d07e1 0x18ac38f82b50567 0x3e4180828104fe) (w 0x21e4110817b0182 0x100c0f0881d0f9e 0x7427a853501b6 0xe7c40e40db804e)))) (q (q (q (w 0x7427a825d0c1a 0x20428884bc83c3 0x1de40e4803502a2 0x2fcc0fc8a6f0fa2) (w 0x3f430684cb14c2 0x1a3401384f5050a 0x740f088e90e62 0x1ec26b83e28103)) (q (w 0x774311826d0dee 0x133c0fc81fb04fe 0x22742308b0915fe 0x74404087cf0c1a) (w 0x1a3433e862b0e3e 0x88447480c101f2 0x13d429a825d03c2 0x1ee06d8027003a))) (q (q (w 0xc9a040c3dd1531 0x183427c41dd81ca 0x36a0f0c0031906 0xa140bd430b8c1a) (w 0xa0413f82b2862b 0x22740bd82d5099e 0x1c7c0e883150f9e 0x14d406080f90c56)) (q (w 0x78418582210806 0x9c00e84f504ba 0xaea013c07b01b6 0x9c00e845d0c1a) (w 0x7e416783d480f7 0x3f425687cb1902 0xd5c19c40db850a 0xd406d8c81097a))))))) (q (q (q (q (q (q (w 0x183427a80db850a 0x74013807b0062 0x183444a407380e6 0x1094308407380e6) (w 0x13d406d881883c3 0x7401381e10062 0x2ada159c89500e6 0xa5e22e82970a46)) (q (w 0x1f4425e81d91709 0x7e428682d5059e 0x3f43738731095a 0xd427a80c3050a) (w 0xacc14b81e10062 0x1cc12e801d004e 0x111c22284628617 0x13bc5e984ad0e7e))) (q (q (w 0xc5616a80c306d6 0x20743e78879113a 0xa5c185886517d6 0x78401880350566) (w 0x97400e802700e6 0xd3c33e802480e7 0x145c30140258182 0x1174012833902aa)) (q (w 0x11740cb8ab6804b 0xa940c58106832f 0x78605180d304aa 0x28c069425584ba) (w 0x4b40c882550582 0x34e0cb811d08ba 0x65c039811d03c1 0x97400e80270c1a)))) (q (q (q (w 0x16f42b78232832f 0x65c5b78149028e 0x9c03d845d0c1a 0x4b40c8825d003a) (w 0x9c039800306c2 0xd84069407b803a 0x7401380730006 0x100c224802481a7)) (q (w 0x740138073050a 0x19cc1918530804b 0x115c2ad85a90a56 0x21945f582d50c0e) (w 0x9440e81d5113a 0x117412e80d3052e 0x1cc001801d004e 0x7243b9402580f6))) (q (q (w 0x1c7c1d84027832a 0x182c012407381f2 0xbec10c85ee80f7 0xaf415a80d514de) (w 0x1c40cd88190442 0x1ec00e860f16f2 0x16f401280c10c56 0x9403d860f0af6)) (q (w 0x11942b285cc80e3 0x1c600e80710706 0xaf42cc80d5134d 0x34e07c871f0442) (w 0x134c0cd854f1032 0x17ac282843a832f 0x166413e85a907c2 0x134c110866f0b2a))))) (q (q (q (q (w 0x3e438f80c10cfa 0x264038881903c3 0x740128111067a 0x66c2a780d28467) (w 0x7440c80df09a6 0x133c0fd83e281a7 0x1a3444b85b11612 0x16641f685950186)) (q (w 0x95607c871f0442 0xc0413f82810c31 0x1c7c060862b02f6 0xfb412a822101f2) (w 0x34c40c82210b32 0x134c03d80f90e3e 0x183c119803500e2 0x65c2aa40d3804a))) (q (q (w 0x65e069838300e2 0x3e438f83730b31 0x9740cb8b2907c2 0x183c069807109a6) (w 0x14d40704071804a 0xf7a069c2c900f6 0x14141de83c500b2 0x1cc2d485eb0a4e)) (q (w 0x1e0c269814b0542 0xfa41b78a5b0aa2 0x2b64069880f021e 0x1ec2bd80710172) (w 0x9400e8207006a 0x78404c843c80b3 0x134c2cc83e10222 0x1ce07c871f0442)))) (q (q (q (w 0xd41f4824910cd 0x14d4269859900e6 0x1c7c0e8807b003a 0x26bc012822101f2) (w 0x164038881900f6 0x884157405985da 0x1ec29a881900e7 0x33144da82fa81a7)) (q (w 0x38643383f305aa 0x374267819b0741 0x3e438f80e10c2e 0x34c0f182210806) (w 0x1c403d801d00b2 0x203c35a84ee80b3 0x34e03d801d103e 0x52e3ca89cb04a5))) (q (q (w 0x34c44b833505aa 0xcac26640d380f6 0xdbc08983c50132 0x26fc179810f01aa) (w 0x203c097848d07d2 0x100c08e83ad103e 0x8e409e81e6821f 0xc0413f8281056a)) (q (w 0x18ac38f81d102f6 0x88420180c101f2 0x14d4069810f0227 0x34e03d801d09ea) (w 0x6740fd827f07dd 0x2f4c0c4848d0f96 0x218444b88cb099e 0x14d440c8221107e)))))) (q (q (q (q (q (w 0x30c37380c100f6 0x44c40c40d381a6 0x14d402c80d3021f 0x183c038801d09ea) (w 0x14d40394059804a 0x1c419a814a80e3 0x1ec40c889705aa 0xfc2038c0250c1e)) (q (w 0x8e40e882b5027a 0x1c7c180827f0502 0x30407c817b0c56 0x88420185350356) (w 0x1640dd84f50d5e 0x1322039c01d00e2 0xfa42fe83ab0c2e 0x1b3438f82d5091a))) (q (q (w 0x3e406e80e10e7e 0x88420180c30172 0x1ec00e81af03c6 0x43c039807100b2) (w 0x1c400e84f50a6a 0x17e202cc0250c1e 0x123418a407188ba 0xb5423387cb10c2)) (q (w 0x2064061873f112e 0x5a40388031006a 0x74012845d0c16 0x7dc2f7407180b2) (w 0x1174039c89717a6 0x7401288190c16 0x188c29d407b80b2 0x1f2c0fc81fb04fe)))) (q (q (q (w 0xb545e98aff08ce 0x206441f88970792 0x30c34686e70e7e 0x1c403d8031006a) (w 0x7401280590c16 0x7422e855680e3 0x183c038811d00b2 0xb4c002401d804a)) (q (w 0x169406a80e50e6a 0x2440aa826d0132 0x88400e80c10cfa 0x4c2d2402580be) (w 0x66c2ee82bd01aa 0x17c01280598ac6 0xfec01a4025803a 0x68446d40718206))) (q (q (w 0x20fc0ad85ad09a2 0x1c41cc889504ca 0x1c3451680c30dce 0x16542cc840b04de) (w 0x3e438f888309aa 0x2842038c88b0442 0x182c038407b8392 0x9640c801d004a)) (q (w 0x1c606a80e50211 0x1694048809907f1 0xed2069c01d00be 0x9fc140861b0106) (w 0x6842cc81a90e6a 0x20fc26a82d515fe 0x1f2c441889704ca 0x9bc38680c30d1a))))) (q (q (q (q (w 0x14f407c871f03a2 0x1c4060867d01a6 0x206400e80250442 0x7402f805880e3) (w 0x13ba02cc0711032 0x225c43080d900f6 0x16429e825d082e 0x206400e802500e2)) (q (w 0x35404c8192804b 0x16c1c4811900b3 0x45a038c003023a 0x16608e811900b2) (w 0x10c0288a110af9 0x2e435f860900b2 0x88400180f90e3e 0x4740f1827900e2))) (q (q (w 0x220a012c01d004a 0xa0c3c840718546 0x132c06b873480f7 0x30431580c30d1a) (w 0x222a041c221003a 0xbfc50140d3803a 0x884330815d196e 0x2064069888301af)) (q (w 0x94060867d0cce 0x17245c18298804b 0x14fa06cc1a501a7 0x35e11081a501ae) (w 0x275416982950f71 0x13d40b082850106 0x9440c860b01bb 0x78c02d805881c3)))) (q (q (q (w 0x1ca070c0e100b3 0x74070802508de 0x2892039c0591032 0x225407e80db0392) (w 0x9740f582d30f6a 0x1cc012860b09ea 0x69409b40259032 0x2064012888b0442)) (q (w 0x34a012c073003a 0x1cc40c888b186e 0x16da012c025003a 0x1fc1a14073881e) (w 0x1fe1038b3d0646 0x24604c82e90121 0x1dcc268829111b5 0x218441f848b0912))) (q (q (w 0x15140a981030392 0x65437384df004a 0x3f40e0825d1496 0x1a3444a84cb059e) (w 0x34e40c801d0186 0x3861c984130809 0xeec0458b85069e 0xb3c06980351902)) (q (w 0x292c07e84cb0382 0x9743e58883112a 0x1cc4373868d1032 0x156415f40d38186) (w 0x34e12e80d3112a 0x34c08e81b11871 0x8041818cb68207 0x40c4388883112a)))))))) (q (q (q (q (q (q (q (w 0x199c069811d041a 0x34e00e88190182 0x1de12e8a4b00ed 0x1dc456802701b5) (w 0x206412e88951496 0x1dca013c0d309ea 0x9c61c812f1396 0x46203bc60b004f)) (q (w 0x47400e805b0122 0x34e03b88968123 0xd541e7840f11b5 0x11cc11d85fb03fe) (w 0x4d43da8c4d0ee6 0xb5439f827915da 0x2bfc140827f17a6 0xcd43ca80c30d1a))) (q (q (w 0x7440c807701a6 0x218450884ee81b7 0xb62081c5450bce 0x4262418447088a) (w 0x40c01a833306ba 0x1e5406d883f0792 0xa043e588831116 0xcd457f846704fe)) (q (w 0x1b9c39f80d305aa 0x97426f80c30d1a 0x173c00e8819004a 0x13bc4304103804e) (w 0x179c0538a110c86 0x4242b0815e814f 0x20fc1e480a7006a 0x1f2c445879501b6)))) (q (q (q (w 0x1cfc13f828108ce 0x30c19a84ad0dce 0x9c2e7801d004a 0x206406982d50206) (w 0x10c09a8116804b 0x1e5412f80d503d2 0x133c62e84ad0cce 0x289416a80c1066a)) (q (w 0x225c4458c37096a 0x7401280771032 0x289406a8c28804b 0x34c16a84b518ba) (w 0x83408e812d0322 0x9400e881905da 0x9e2a0831e804b 0x9203bc2cd04a5))) (q (q (w 0x12427840a78c1a 0x198403c821f04be 0x9fc0608667067e 0x1d8419580808093) (w 0x328c09789f500c2 0x7e421c4061902a 0x8fc03e861d033e 0xd3c28d86d104d6)) (q (w 0x20546418b8502ba 0x1cc414287c11022 0x1f6060867d0186 0x13e462082950a65) (w 0x206053825d103a 0x20c16a80ff1139 0x14ca040c0a70102 0x13e45f98c83049a))))) (q (q (q (q (w 0x35c053825d103a 0x1a3412e80ab0102 0x30433e86670186 0x94307801d014e) (w 0x9403081e28103 0x3e451680810806 0x1640404061803a 0x199c33e806101ae)) (q (w 0x20410680a70182 0x17cc1a74059803a 0x29bc14a8c410066 0x97440e8a310996) (w 0x29c40f80c30d1a 0x186012860f0067 0x320c3b081c914dd 0x20740b38bf30996))) (q (q (w 0x2a6a040c0a7103e 0x99c13582df03f6 0x30c346830908ee 0x202069c0c10cfa) (w 0x30c34680250c1e 0x384178406180c2 0x31144e0833902be 0xb4453782cf052a)) (q (w 0x222444e82850996 0x1cc4346825d0fa2 0x20603080a70186 0x12642a281090069) (w 0x1cc22b85fb10ca 0x1ddc0ff864b0e52 0x9fc14082a7028a 0x2f4c57f87cf0966)))) (q (q (q (w 0x20416a846714c2 0x16426f825d0156 0x29c061873f0d1a 0x943078061003a) (w 0x29bc04b879a8103 0x148426583490086 0x30433e8889113a 0x30c34680ab034a)) (q (w 0xd40408061014e 0x16400e84df0a8a 0x1524262409784ba 0x35402481350926) (w 0x31743e7879904c2 0xcd457f84cf0422 0x25c16a846714c2 0x16426f8545006a))) (q (q (w 0x1a3405581a50e7e 0x97400e80a70186 0x29ba04bc08100c2 0x10c13587790a32) (w 0x14841428bf30996 0x19f4444889d02ba 0x1a3405581a50182 0x97400e80a70186)) (q (w 0xd206bc08100c2 0x2fac43281c9062a 0x298410887cf0c6a 0x25c06b82d508ce) (w 0x30c39f868d04ba 0x7405380c10c56 0x94307808100c2 0x78c03e881c80c3)))))) (q (q (q (q (q (w 0x834201800300b2 0x75202cc061003a 0x24414289d5054e 0x184060807d8cfa) (w 0x22740a880cc8103 0x7a048c003014e 0x221a00fc11d02ba 0x12d4182801f042a)) (q (w 0x20404882d508ce 0x474061873f00b2 0x18400e820d0806 0xce200fc0250c1e) (w 0xa54622815f03b2 0x14e41688a6f059e 0x1f4444e82850996 0x1a3400f84f504ba))) (q (q (w 0x16601980a70186 0x311c07281310e35 0x1cfc22b85fb10ca 0x7fc32540618186) (w 0xa9c03987770e52 0x9fc140814500c2 0x2f4c57f87cf0966 0x16416a846714c2)) (q (w 0x29c061873f0d1a 0xce00f803301ba 0xecc28689bf154d 0x1d841b681c90266) (w 0x3f45f98a6f03f6 0x204440f881d0996 0x30c373868d0f82 0x234a02cc033014e)))) (q (q (q (w 0x2fcc33787790132 0x29bc06a889d050a 0x19f404185c905aa 0x30c34680ab0182) (w 0xcc12e801d014e 0x764045406180b2 0x72439680350b86 0xb3c0fd87790c46)) (q (w 0x1f4443e82d114de 0x2984265853917e6 0x7c27a825d050a 0x30c39886e70d1a) (w 0xdbc2484073814e 0xf7402b84d90782 0x12403c84c50d32 0x2f4c57f808d0422))) (q (q (w 0x21e444e87cf05aa 0x1640d2806100e6 0x304315801f09ea 0x94061868d0156) (w 0xcc12e801d014e 0x126060807d0067 0x55c19c81830871 0x9c1874057850e)) (q (w 0x2b64060867d0512 0xd4413140278172 0x7e40be86b10d42 0x186283820280b3) (w 0x55c135875111f1 0x17cc23a835700c2 0x11b4072805909e6 0x2b64060867d0cce))))) (q (q (q (q (w 0x16cc2da8b850172 0x30c39882850bb6 0x2cbc0b2804c80b3 0x69c26980a1071e) (w 0x15c55b826b11f2 0x3d4279806102ae 0x164407837506ae 0x176c28b85b50b66)) (q (w 0x20340978b8509f2 0x1f04408881f0cf6 0x1cc400f84f504ba 0x30433e86670186) (w 0x9bc38680b915b2 0x100c001811d014e 0xcc00e820d0092 0xc6459c404d850a))) (q (q (w 0x8740fc80f50c46 0x16e202cc66109e6 0x1c24396851d0632 0x16416882cf0c46) (w 0x5445c285db00ae 0x30c39887d110fa 0x5a02bc1a5050a 0x1bdc00bc4d9005a)) (q (w 0x3174233813f0c46 0x133c04681f903f6 0x5ec02b84b505aa 0x13d4142804d034a) (w 0x18ac061873f003e 0x100c00180a70182 0xcc00e820d0092 0x317434c8016805b)))) (q (q (q (w 0x36403c81f903f6 0x30d425a82d5011a 0x207443c889d0f9e 0x7c27a820d005a) (w 0x7405380c10c56 0x9430780490066 0x760ba83d8802f 0xd440e826909f9)) (q (w 0x114c0f785c0803f 0x5c00c80af02e2 0xb600b8018804b 0x474019c05b1525) (w 0x13600b88008093 0x2bc0f68b2b01d5 0x54169820e80af 0x9a433c87b9003e))) (q (q (w 0x35401a838505f2 0x18ac061868d11da 0x2bc15886110182 0x71444a401f809a) (w 0x3ac595813104ea 0x2bc4768119003e 0xda402e804d004a 0xf1c0af401f809a)) (q (w 0x17d4221847b077e 0x23b407684550332 0xa4c0474059815e 0x1c416d83e50daa) (w 0xae416a82d11106 0x130c1c98819034a 0xd422483bb097a 0x24cc00f888b00b2))))))) (q (q (q (q (q (q (w 0x18ac06187310172 0x9407c8a2d0182 0x13405788ed01aa 0x2943ea4059912a) (w 0x4c42e882aa80e3 0x9dc3da818102d6 0x317410d82d304f6 0x137c00b8819121a)) (q (w 0x27dc06a80af1116 0x9402c80af11da 0x1341b4804d003e 0x1ddc0fe81e4803f) (w 0x2bc1584059986a 0xea4306850c80e7 0x20740398035003e 0x1e601680b91266))) (q (q (w 0x7f409181310f71 0x12f407787770f32 0x2e449983c707ba 0x1de438c879a80fb) (w 0x2cac09882d5113a 0x183400a825b041e 0x17401283c3160a 0x23b403c80d513ee)) (q (w 0x30c346801f015e 0x1f401680c10c56 0x1cc01a89f7004a 0x7c01680af00f2) (w 0x1e6306801e80e7 0x207c07281c30009 0x204405a80790a1a 0x23b406a805d0f82)))) (q (q (q (w 0xb405c8933015e 0x243421b83708103 0x1e44488889181e 0x137c22481c707c2) (w 0x2b8c1b780b915b2 0x5410782d50656 0x27dc01a807d0786 0x23b406a80c10c56)) (q (w 0x9403980c30d1a 0x17405a8081015e 0xb54652802d003e 0x1f41e18015041e) (w 0x2bc47680d513ee 0x7c02e80b5006a 0x30431580c30d1a 0x7e040802d004a))) (q (q (w 0x9608e8a07072d 0xb200fc017003e 0x1ad40af40738a5e 0x43203cc01f0a5a) (w 0x225203ec5750b06 0xb400f807d00f2 0x183c00fc017004a 0x1e61888860804b)) (q (w 0x1f602e80b102d9 0x940268021003d 0x1340b885f4803f 0x13613e85a6804b) (w 0x2640528c6708f1 0x28442178c968103 0x110c072815f11fe 0x246408c843f0046))))) (q (q (q (q (w 0x1a3444a810b002a 0x15e440c801f11d2 0x1e52041c02d0166 0x2cac4e588ff085e) (w 0xd425e8a110117 0x2254474868d0106 0x20e00f8819005a 0xcfc24b81f911b5)) (q (w 0xe3447f87b50796 0x444072815f05e2 0x2fc21f80230886 0x5448c868d051e) (w 0x94408588e90f2a 0x7c41f8819004a 0xb404180b30af2 0x260a00ac02d0a5e))) (q (q (w 0x23fc06a8a95066e 0x2cac0f6850318ce 0x2042bc81551396 0x220c5cd8a210ee6) (w 0x2b6435f883f1032 0xd407c8a2d17ea 0xb400a852f003e 0x24941844015804a)) (q (w 0x20e02d8172804b 0x169c13d822d018d 0xb40b880af00b6 0x121c1ad408d802a) (w 0x39426f8af714de 0x108c2c6816f0886 0x182c1fe858b064a 0x1f52047c0630166)))) (q (q (q (w 0x1a5c0458a25085a 0x2004057801f1032 0x23444a80c1002e 0x245368af68117) (w 0x2bd40b781f7144a 0x2341fe808f0882 0x18c00b88010166 0x312004c08b002a)) (q (w 0x206400f8a11144a 0x3ac48c4063811a 0x21840318307009e 0x2004045860b112e) (w 0x137c2c64063802e 0x18c1fe80090846 0x5c40080150166 0x27411340098116))) (q (q (w 0x11e43598983067e 0x35447f828f017e 0x7b4595879518ce 0x206443880151396) (w 0x200441f88830102 0x1dcc0608697002e 0x2341bf89391442 0x2600f8009006a)) (q (w 0x289421687d50181 0x23400f80171002 0x23fc01282b880c7 0x7b4595827d01aa) (w 0x542748c3718e6 0x23400b88011032 0x2bc03180090116 0x7ca004c0171002)))))) (q (q (q (q (q (w 0x2cc105401580b6 0x241398396804b 0x26004857f002e 0xb54344841b02f9) (w 0x117a01dcbd30076 0x183c00440638c46 0x2bfc0fc828a8103 0xf24228408b97a6)) (q (w 0x23e3068008811b 0x6fc0f981710059 0xffa048c00900a2 0x2b401a4097803e) (w 0x2760168295012e 0x124c04c805b0235 0x224053c0e50143 0x7c0568035169e))) (q (q (w 0x1daa044c09d005a 0x30c055c01f0dce 0x23c04e8089015b 0xf3425e40898122) (w 0x246447883d0ee2 0x1cfc268803b0485 0x2014474868d0dce 0x1fbc3df87f90fe6)) (q (w 0xee00f8009002e 0x31241d3842f0f35 0xbc409e81a30446 0x325435982b70986) (w 0x29bc2bb847b01aa 0x2bc595859b03da 0x1cc43468bf51266 0x1834060862b0186)))) (q (q (q (w 0x272c00f84dd0012 0x2274147808a813b 0x21e43e788430f32 0x272c04e808b903a) (w 0x30c3468bf51266 0x27600f80090c1a 0x25c01a85e101e5 0x2744ee80a511ca)) (q (w 0xec26e80090c1a 0x42c08d40978112 0x4ac07280af016b 0x2fd4499809d012e) (w 0xec00f80090c1a 0xc5c3c940978112 0x35462e88170f66 0x2cac0f68a6f0aee))) (q (q (w 0x22c061868d015e 0x2fd449989cb011e 0x22e00f80c30d1a 0x2763b88c5b0f65) (w 0x2fe3b28c5b0f4d 0xb4c33187550569 0x69405f814f0eb2 0x199c061868d013a)) (q (w 0x27600f80c10c56 0x16600f8c7900b1 0x7c29980f70b0d 0x27407280b4817f) (w 0x16404780af017e 0x25c06086670116 0xeea02cc0890076 0x116419d408b8372))))) (q (q (q (q (w 0x30c39f80350116 0x2430680c10c56 0x2fd449986cd004a 0x42c47b408b8076) (w 0x12dc0528131012f 0xd4004860d0156 0x24cc061803b004a 0x164045801f17ea)) (q (w 0xaa2012c0730112 0x77a01dc76113a2 0x1c202cc0c30d1a 0x1d8401d804703fa) (w 0xe5a01dc01f1016 0xce08e80170066 0x11e0728b7107d5 0xe5c08e80a5012d))) (q (q (w 0x20401283eb002e 0x1e2c2808790804b 0x11cc42240718f0e 0xa3403140738f4e) (w 0x12b417881fb03f2 0xc92031c2d30d52 0xd3402c40818166 0x45408d81330b0e)) (q (w 0xd45b884930132 0x7c01280e50102 0x2045a78035014e 0xb40728b71004a) (w 0xcc42114081811e 0xb400480b307fa 0x3032044c081004a 0x134256406380c6)))) (q (q (q (w 0x2040478a6f005a 0xdc0318c46809b 0x1cc26182f10796 0x272c5a789d10936) (w 0x1b9c01a801f096e 0xdfc47080c30e62 0x23c0268a6f095a 0x162026c0890102)) (q (w 0x4c401d8adb04fa 0x1a3406080ab052a 0x13404781c90186 0x3ac01f403b805a) (w 0x15c2558443087e 0x13401d80b3003e 0x9f4638403b805a 0x2ac14a813100b2))) (q (q (w 0x134047850d00ae 0xec01680c30dce 0x15c30684b680c7 0x1b9c026800900c6) (w 0xd400f802d0186 0x2d3c249403b8076 0x12b413e8c72809b 0xec306808114de)) (q (w 0x2b2031c02d0012 0x243068083014a 0xb403180570076 0x22b402c876080e7) (w 0x15c0398c7304fa 0xec03180090c1a 0x11c1cb402d805a 0xb416e802d002e))))))))) (q (q (q (q (q (q (q (q (w 0x162428b84948077 0xf1c2cd892b09a6 0xf414e84bf06de 0x100c00481850ada) (w 0xdfc4708bf50d7e 0x1ba200fc01f1986 0x86c00f820d121a 0x34083800f04f6)) (q (w 0x23dc06a80430d46 0x32840528b7101e2 0x9401d811d00ae 0xb40198017072e) (w 0x7c02b8640803f 0x5c01683970076 0xab4004c0090c1e 0x7e2608008802f))) (q (q (w 0x22012c22b0011 0xb94004402d845e 0xee0d980088067 0x2201ec0e90011) (w 0x38c00440478586 0x166162800880af 0x22031c2c70011 0xbc00440738462)) (q (w 0x20627b8008805f 0x22041c5970011 0x197c00440898b0a 0x23e2ae80088117) (w 0x2204bc3db0011 0x2ecc004409d8b5e 0x2ae2df8008814f 0x22056c3290011)))) (q (q (q (w 0x8a400440b58d36 0x3162e58008817f 0x22063c9e70011 0x24a400440cd8696) (w 0x3662f2800881af 0x2206dc1ad0011 0x2dc00440dd81f6 0x3861738008816f)) (q (w 0x22071c1590011 0x304400440e58e82 0x3ae541800881d3 0x22077c1050011) (w 0x17b400440f3873a 0x3de127800881eb 0x2207dc1b50011 0xbbc0044045808a))) (q (q (w 0x40e109800881ff 0x22082c3d30011 0x2a9400441098d0a 0x43e1a280088217) (w 0x22005c00b0011 0x19c004406580ca 0x4464b8800880cf 0x22089c2450011)) (q (w 0x1c004412382fe 0x60008008800f 0x34a004c0171551 0x70c3da4017802e) (w 0x34e3e58871112e 0x164a095c2090635 0x4b625388070832 0x402097c437111d))))) (q (q (q (q (w 0x13740474101837e 0xa1434b80dc826b 0x201c44e80dd8182 0x37606e8864826f) (w 0x141c01584330595 0x13542d5829105ee 0x219c3b480fd0996 0x1f1c42c885d10be)) (q (w 0x1cc4060869710ca 0xae1bf88e10186 0x13541d9815b0a0d 0x217442f88670996) (w 0x20d443287c710b2 0x1b9c06086970fee 0x3f61bf88e10186 0x7a048c091109d))) (q (q (w 0x221a09ec03d0076 0x1bc375412f825e 0x66c09784490776 0xdbc23f8487003e) (w 0x73c04c80410032 0xf401a805f0b4a 0xf41c4810f027a 0xe22037c10f027a)) (q (w 0x4f4037811d0bc6 0x462037c10f007a 0x104407f821900da 0x74c2c080f501b6) (w 0x36409a85df00be 0xbca036c4dd0076 0xaa06cc861091e 0x1834080804b05e6)))) (q (q (q (w 0x35400c803501b2 0x4c2d28057000a 0x43c037806d0b3e 0x220c1fa883e8057) (w 0x183444a844910c2 0x224206cc10f006a 0x15ca080c88f081a 0xe040eb804b052a)) (q (w 0xfa4096810106ee 0xd406c855f01fa 0x12ec06186e712a6 0x43c03680f90e3e) (w 0x167a015c06f0056 0xfd206cc05f11fa 0x1ab461783f30892 0x47430680b5112a))) (q (q (w 0xe5c284821681fb 0x3f4087811d006a 0xac08e80d9006a 0xae037810f00da) (w 0x2d3a036c05b0225 0x28401e810f0bd2 0x1be01e810f006a 0x1bc050c11d07a1)) (q (w 0xe436d406f807a 0x27dc082806f021e 0x10441e3803b01fe 0x181201cc05f01ea) (w 0x2e3c2b8892b070e 0x38402c802d08fa 0x2384281888680b3 0x33c1bf84490856)))))) (q (q (q (q (q (w 0x12c06e813706d6 0x25c06d815500b2 0xe404784d300b6 0x1b406a80570b46) (w 0x43c01a80190076 0x174a01cc06f0056 0x169401dc4df008e 0x158c2cf810f0026)) (q (w 0x166015806f0072 0xde410d816300c5 0x16c2f4811b16a2 0xa7a04bcadd011f) (w 0x1124255818f1396 0x2c4206dc0b915b2 0x223c42187b9091e 0x15c01d80db10ca))) (q (q (w 0x1b3456e809701aa 0xac08780350172 0xae01c805900de 0x12c4e58b4f05e1) (w 0x640478057096e 0xac06186e7006a 0xae087805900de 0xaa01cc0ff01b1)) (q (w 0xe408c402b85da 0x3dc015403980be 0x121c05d85ba8057 0xf42d2804108fe) (w 0x16601e806c8077 0x2d4a036c60b0055 0xd42668493010e 0x26cc08883e10132)))) (q (q (q (w 0xec02c805b0bd2 0x167a01dc03d021e 0x17c2d281130026 0x1c422583a280b3) (w 0xbc417d8a1680df 0x26746338a1110c2 0x1b9c2f4860f0c16 0xd401580590186)) (q (w 0xb2a02cc03b021e 0x10441e3860b0096 0x15a202fc05f01ea 0xf1c42e885f0a8e) (w 0x43c01a82cb05e6 0x12c2e985630336 0x137c2b1804700da 0xec015810f00be))) (q (q (w 0x17e02c805701aa 0x1b604c80a300dd 0xbc450889cb18cd 0x183c305804b0596) (w 0x15c01d810f0056 0x6ac01dc05f00b2 0x2b64036850a80b3 0xe408780350172)) (q (w 0x28401d4039823a 0x44073812080bf 0x174c02385a10362 0x46407f84df0112) (w 0x474087812500a2 0xac01d80590072 0xea008c05f00ae 0x29a008c0110092))))) (q (q (q (q (w 0x4ac083402b805a 0x3c2c84039805e 0xe40fa403b80aa 0x11e008817500a2) (w 0x46c041801302f1 0xbc083805b0576 0x175432040498022 0x12406f4051823a)) (q (w 0x1042d240498022 0x2c01586108083 0x37a005c0110092 0x131a015c011005e) (w 0x4c285811d1422 0xd4083804702f2 0x16c0418057007a 0xac06f82eb0576))) (q (q (w 0x2e08780110016 0x1a340fb82ed0195 0x20c1b389cb0186 0x2c06f82bb00b6) (w 0xac032400b8022 0x127a009c011021e 0x2c08381f100b6 0x52023c02f0022)) (q (w 0x5600881f702ea 0xb3400a8051067d 0x52404480ad00ce 0x37c009800b008e) (w 0x284416540158022 0xe41d28641003a 0x15c01e804b0056 0x16c008800b0c16)))) (q (q (q (w 0x33c430401d802a 0x35400e809d07c2 0x15c009803d0096 0x37c005860b002a) (w 0x51c054400b8022 0x43c0088065029a 0xec08340138016 0x37c0058011005e)) (q (w 0xa9c25b40158022 0x24cc16684ad16a2 0x96422d80410172 0x5240568033005a) (w 0x183c00a810f006a 0x14400580130c1a 0x52400980ad0066 0x19041ff4013802a))) (q (q (w 0x15c0ba8401039a 0x2c306860f0026 0x3dc0878011006a 0x176c1ac80608017) (w 0x1a3439884cb0bb2 0x57421c4011850a 0xdfc4a381e48027 0xeea00ec043002b)) (q (w 0xd44af84bd0962 0xc22015c419100a 0x7e40fd828b0a0e 0x1a34373802f811a) (w 0x2194539889c8067 0xee02981ca8073 0x10611a807700c5 0x11e084865d00c5))))))) (q (q (q (q (q (q (w 0x24a00ec19b0039 0xd2024c01f0336 0x12041974051840a 0x7c09981430a9e) (w 0x10a438d81ed1396 0x5340db405180a2 0x31400f823500a7 0x146005805100ab)) (q (w 0x50c2a7848100f1 0x7c00e811b0146 0x2c512860b072a 0x10200ec0511422) (w 0x14400e801f00a6 0x3134120401d8016 0x45c09980b91266 0x182c02789cb040a))) (q (q (w 0x10451280488083 0x34a00ec00b003a 0x74020c0d500ae 0x289417e401d8c16) (w 0x30405781ed0236 0x10400e80498016 0x153c00f401d8c16 0x1741e2851508de)) (q (w 0x10600e83471452 0x1c84027c2830f29 0x9d4009807a80a3 0x640288133144a) (w 0x30434b801f0336 0x17405181170c16 0x74005804111da 0x35430580d28027)))) (q (q (q (w 0x2182009c01300ae 0x4a020c8a505e6 0x184c009c01d0042 0x8602b82dc803b) (w 0x72029c2731941 0x4e2009c0130042 0x1dcc0fc82051902 0x13d42688bf3061a)) (q (w 0x1f2c52588951002 0x20fc49986970e62 0x2e406080c3057e 0x3aa00ec0130016) (w 0xc4c16688610436 0x2d345a884e303d6 0x32cc04c80a3006a 0x4c005801d11da))) (q (q (w 0x218445284b8803b 0x1f2c41f8871112a 0xbc454e88ae80b3 0x1044528275006a) (w 0xf402b80591496 0x4c005801d01aa 0x162020c049003b 0x10402b803d01aa)) (q (w 0x3b402240138026 0x74020803d0026 0x4c01086128027 0x2db200ec60f0027) (w 0xd7c33a404185c6 0x72402582f1188a 0x2e44998b510ed6 0x31a022c0c10d2e))))) (q (q (q (q (w 0x126243858f07c2 0x6405c82f115b2 0x128202cc60d012a 0x1ac221854f03ba) (w 0x34058865b030e 0x16c0fe870280b7 0x30400a866703d2 0x81408d80430c1a)) (q (w 0x7c0cd800b0162 0x7e3068012802b 0x7b44e580990099 0x2dac08f404d806a) (w 0x16e0a888450ef2 0x2d3c2498365046d 0x12dc015813116a2 0x2e406189330e62))) (q (q (w 0xd4026871b00b6 0x162015c48106de 0x1022026c035169e 0x13d438d804d1396) (w 0x5401a801f0056 0x5600e80130016 0xae058803f0045 0xfe01a8b4f0129)) (q (w 0xfc4e5801b0e35 0x24cc015801f006a 0x2c00e80150172 0x1dda00ac00b00aa) (w 0x1a45b583cd139e 0x3e4252815f0e3e 0x9ec1f084430436 0x8140068af91972)))) (q (q (q (w 0x183c05989190c1a 0x12da00dc0150026 0xd42a78525019a 0x34007806b0a26) (w 0x1dbc14e8764801b 0xdec2eb401d8ece 0x20ec419821b0892 0x23e4023884300d2)) (q (w 0x3400e81fd0ea6 0x24cc33387310e3e 0x30406180f90d7e 0xdbc021801f0172) (w 0x2bc0f684810236 0x4c307800b0036 0x2dc425b400d802a 0x103442b401b8ed6))) (q (q (w 0x183400d884710aa 0x3e4499871f0976 0x46c00780230172 0x14d400680af03da) (w 0x3600a80130c1e 0x290c55789e906a5 0xc7445c846b0556 0x945d080c90c1e)) (q (w 0x46c08a8cb907ee 0x2bc4d98389018a 0x54009800b003e 0x109c3bb401d801a) (w 0xb2c19f8b6b03fa 0x213402583e6803f 0x2445b88833108e 0x2e4499876b0036)))))) (q (q (q (q (q (w 0x12ec0608667083e 0x183c03580f90e3e 0x46c021800f0046 0x7430680af03da) (w 0x2c00a800d08de 0x18344ce400d8026 0xd41e380b91266 0x32cc1c580a301a2)) (q (w 0x4c006805d11da 0x3463b800b00aa 0x7c0208b6a801b 0x12c20380451396) (w 0x183c05c89330c1a 0x3401e80570016 0x70c3d5400f8026 0x12c17987c710ce))) (q (q (w 0x3e438f84bb0c1a 0x4c0078015806a 0x3401e805701aa 0xd7c0678866801f) (w 0x10f413e800507c2 0x15c01e80d501ae 0x6e0608697015e 0x2d3c4e584b70069)) (q (w 0xbc449984430036 0x1834307804b0172 0x3401e80570026 0x4a007c07d001e) (w 0xf402b80d5002a 0x184c006c00f001a 0x1de2006c00d0042 0x3e45684ad1816)))) (q (q (q (w 0x1fe43c0802f100d 0x11dc0fc80168027 0x30c01985c6802b 0x7600680308037) (w 0x3401e80af01c5 0x60068000803f 0x892010c2d710c1 0x6c44b4023807a)) (q (w 0x20043ca88710f96 0x2c1f5860b107e 0x9601e84928037 0x21c43e5832d0042) (w 0x2d3c41f88010f2a 0x6c000803507d6 0x50420a401b8016 0x4fc27f80088043))) (q (q (w 0x57413582670136 0xa3c13881f90042 0x2c14185c70252 0x30433e8003001a) (w 0x6a010c0f9145a 0x57400b402b8c1e 0x1df43cd879105c2 0x8400bc4ad0f1a)) (q (w 0xc005801d0043 0x7600680190c1a 0x1417882e31889 0xc3b581c90096) (w 0x12b401180c30dce 0x74001800d0c1a 0xe00d802b16a2 0x277405e85230b39))))) (q (q (q (q (w 0x3422e803d09c2 0x41c292859c803b 0x3a400e85d3005a 0x6a00ec00d08ba) (w 0x1241a040238c1a 0x1b9c5a7803507d6 0x7405c8ad90186 0xb600d802b0006)) (q (w 0x1efc3f9801308ed 0x2d44011802d072e 0xac06186e70d1a 0x101444440138016) (w 0x104c2f98247006e 0xeec0fc855f0726 0x11dc25e834f0672 0x30c3738039095a))) (q (q (w 0x8e00580f9145a 0xd45a8860d07d6 0xac001801d169e 0x1e6a009c0130036) (w 0x27c11e8787075e 0x66c10d867f12de 0xb34261808b01d6 0x183406184ad0e62)) (q (w 0x11b45a78035001a 0xfac0158b510036 0x4e00c80030026 0x1e1c3cd84d100c1) (w 0x130c01383390efa 0x1cc40fd84f50072 0x12b423b80230dce 0x64005860d0186)))) (q (q (q (w 0xd45a783eb0026 0x6c0158b510006 0x4e19681da8007 0x181200dc01f0005) (w 0x95c125854b13c2 0x5ac155812301c2 0x3ec057808104ee 0x1cc081860b0002)) (q (w 0x7600d800d0006 0x9dc555818b0641 0xc03980b30102 0x1b9c17a401f801a) (w 0x39400e801f0186 0x6c006800300e6 0x1a5449982f4803b 0x9dc02b827d0e42))) (q (q (w 0x34039800b01c6 0xc00d801d0002 0xc0298003015e 0x18ec22184688037) (w 0x38c02b80f3000a 0x1cc05981bd0102 0x1200ec00d000e 0x9dc02b827d08d2)) (q (w 0x745a780af01c6 0x3400380730c1e 0xe001801b0c1a 0xd22003c0130069) (w 0x9403c40138052 0x182c6338795013e 0x6403f80350c1e 0x3400183ad016e)))))))) (q (q (q (q (w 0x160c0c68b428037 0x4341a384fb030a 0x9c44a401d801a 0x401a84f5093a) (w 0x2dc00c801b0c1a 0x1e540068003075a 0xec007401f8c1a 0x2c075806300ae)) (q (w 0x7625682cd003a 0x127400885f305e1 0x27c09d878d0f36 0x86c33f826712de) (w 0x11dc33e81fb003a 0xd406180c1095a 0x13d4005801f00fa 0xeb405b801916a2))) (q (q (w 0x46001801b001a 0x15c59a804f04e9 0x64061868d00a2 0x2c00683ad016e) (w 0x6e305860f0006 0x2d440058001000d 0xeb405b80110036 0x6306800d0006)) (q (w 0x1f3c5de80151139 0x1e006800b10f2 0x6c5a880010041 0x341d680b70022) (w 0x2200ac0030016 0x21a43e48127010a 0x4c04f844d06fa 0xd400b800d0016)))) (q (q (q (w 0x11dc0fc81fb002a 0x6c5a88007095a 0x3400183ad016e 0x1e008800b0002) (w 0x1d7c171810b0f41 0x1c40388ad095a 0x2c00d8b510002 0x3400183ad016e)) (q (w 0xe4e5800187d6 0x12a4003c1310169 0x30c34689cb144a 0x26000800b0c16) (w 0x2c004800300e9 0x3c1718c2a8013 0x1a344e58211001f 0x14000800b0186))) (w 0x4600c8001017e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(1,145),(2,1277980),(3,1286297),(4,16107618336),(5,46),(6,115),(7,5111781285533126397464640447840285),(8,1135043459969105952),(12,1490998),(26,1753174),(30,1794203),(43,1286299),(57,12282388594),(64,100616455241842),(85,1058449278807416946),(90,1310877),(97,413),(113,100615649935474),(119,12282093682),(120,824258247879999602),(121,13356163186),(125,1017933376915955826),(131,12081004712),(177,12684034080),(264,96723215973965194959642656),(603,871585959134056323021737222176),(623,15705358563),(800,10470162465),(860,10470236193),(1147,100616052613262),(1253,1253521),(1374,13892845721),(1426,972895730301067417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x1b9c0018007096d 0x1e01a80010186 0x12009cabd0001 0x8440098131001e) (w 0x400580c30d1a 0x4400380030032 0xe004860d0c1e 0xc08e80b50d71)) (q (w 0x58c05540038002 0x32459280fb09be 0x272c0bb88f70c82 0xa6c08380ef01e6) (w 0x3c401e805704fa 0x29404080e304ee 0x4006800300e6 0x0))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h32 h48 h55 h56 h59 h61 h67 h69 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4046 u56 56),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u32 Z1199 32),(R (R Z2114 u73 73) u97 97),(R u128 Z3216 128)⟩,⟨⟨(R u1 Z423 1),Z4153,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1399 32),(R (R Z2326 u111 111) u125 125),Z3591⟩,⟨Z718,(R u32 Z1618 32),(R (R Z2619 u55 55) u59 59),Z3791⟩,⟨(R u18 Z981 18),Z1881,(R u128 Z2900 128),Z3923⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4079,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1248,(R u98 Z2160 98),Z3327⟩,⟨Z528,Z1436,Z2362,Z3637⟩,⟨(R u48 Z790 48),(R u98 Z1737 98),Z2678,Z3839⟩,⟨Z1032,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4111,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u18 Z1299 18),(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨Z588,Z1481,(R u48 Z2446 48),Z3688⟩,⟨(R u18 (R u1 Z840 1) 18),(R u67 Z1782 67),(R (R Z2722 u55 55) u61 61),Z3874⟩,⟨(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),Z2995,Z3985⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z4129 u56 56),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1344,Z2259,Z3539⟩,⟨(R Z640 u15 15),(R u32 Z1515 32),(R (R Z2538 u81 81) u97 97),Z3739⟩,⟨(R Z940 u3 3),(R u98 Z1827 98),Z2763,Z3902⟩,⟨Z1141,Z2064,(R u128 Z3110 128),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4051,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1214,(R u34 Z2122 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z471,Z4157,Z471,Z471⟩,Z1404,(R u48 Z2330 48),Z3596⟩,⟨Z723,(R (R u32 Z1629 32) u64 64),Z2636,Z3800⟩,⟨(R u82 Z997 82),(R (R Z1901 u69 69) u97 97),(R Z2908 u119 119),Z3929⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4093,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1260,Z2170,Z3337⟩,⟨(R u67 Z546 67),(R Z1445 u96 96),Z2374,Z3644⟩,⟨(R u32 Z794 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2682,Z3847⟩,⟨Z1043,(R u98 Z1948 98),Z2965,Z3950⟩⟩,⟨⟨⟨Z316,Z4116,Z316,Z316⟩,(R u18 Z1308 18),(R u48 Z2229 48),Z3489⟩,⟨Z610,(R (R Z1497 u95 95) u125 125),(R (R u48 Z2456 48) u64 64),Z3704⟩,⟨(R u82 Z907 82),(R u67 Z1792 67),Z2732,Z3880⟩,⟨(R u82 Z1103 82),(R u48 Z2013 48),Z3015,Z4005⟩⟩,⟨⟨⟨Z379,Z4141,Z379,Z379⟩,(R Z1364 u59 59),(R Z2274 u112 112),Z3546⟩,⟨(R u79 Z660 79),Z1534,(R u34 (R u18 Z2560 18) 34),Z3759⟩,⟨Z950,(R u98 Z1838 98),Z2781,Z3908⟩,⟨(R Z1155 u55 55),Z2076,(R u128 Z3116 128),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4057,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1227,(R u34 Z2132 34),(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,(R u32 Z1412 32),Z2337,Z3616⟩,⟨(R u79 Z761 79),(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),Z3808⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),Z2932,Z3934⟩⟩,⟨⟨⟨Z247,Z4101,Z247,Z247⟩,Z1274,(R Z2193 u59 59),Z3384⟩,⟨(R u79 (R u67 Z556 67) 79),Z1455,(R Z2378 u112 112),Z3670⟩,⟨(R u79 Z804 79),Z1754,Z2697,Z3858⟩,⟨Z1058,Z1962,Z2972,Z3955⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z4120 u56 56),(R u67 Z332 67),(R u67 Z332 67)⟩,(R u82 Z1323 82),(R u48 Z2236 48),Z3496⟩,⟨Z615,(R u32 Z1502 32),(R (R u48 Z2461 48) u64 64),Z3719⟩,⟨(R u82 Z914 82),(R u34 Z1802 34),(R (R Z2747 u119 119) u125 125),Z3884⟩,⟨(R u82 Z1113 82),(R u48 Z2029 48),Z3085,Z4015⟩⟩,⟨⟨⟨Z404,(R Z4145 u56 56),Z404,Z404⟩,Z1370,(R Z2297 u61 61),Z3560⟩,⟨Z694,(R u63 (R u32 Z1557 32) 63),(R u98 (R u82 Z2586 82) 98),Z3764⟩,⟨(R u67 Z960 67),Z1854,Z2788,Z3913⟩,⟨(R (R Z1179 u95 95) u119 119),Z2086,Z3195,Z4036⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4061 u56 56),Z158,Z158⟩,(R Z1234 u96 96),(R u98 Z2151 98),Z3321⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,Z1424,(R u48 Z2343 48),Z3620⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u34 Z1720 34),Z2655,Z3830⟩,⟨Z1021,(R u34 Z1922 34),(R (R Z2938 u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨Z261,Z4107,Z261,Z261⟩,Z1288,Z2211,Z3417⟩,⟨Z569,(R Z1471 u61 61),(R u63 (R u48 Z2390 48) 63),Z3682⟩,⟨(R (R Z829 u96 96) u112 112),Z1778,Z2707,Z3864⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z1984 u55 55),Z2990,Z3959⟩⟩,⟨⟨⟨Z336,Z4125,Z336,Z336⟩,(R u82 Z1332 82),Z2252,Z3505⟩,⟨Z628,Z1509,Z2512,Z3733⟩,⟨Z924,(R u34 Z1813 34),(R (R Z2752 u119 119) u125 125),Z3896⟩,⟨(R u82 Z1121 82),Z2043,(R (R Z3093 u59 59) u64 64),Z4022⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4149,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1392 u95 95) u123 123),Z2307,Z3577⟩,⟨Z704,(R u63 Z1568 63),Z2598,Z3784⟩,⟨Z970,Z1867,Z2804,Z3917⟩,⟨(R u32 Z1184 32),Z2093,(R (R Z3199 u61 61) u64 64),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4047,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R Z1205 u56 56),(R (R Z2115 u73 73) u97 97),Z3222⟩,⟨⟨(R u1 Z424 1),(R Z4154 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1400 32),(R Z2327 u125 125),Z3593⟩,⟨Z720,(R u32 Z1620 32),(R (R Z2620 u55 55) u59 59),Z3792⟩,⟨(R u18 Z983 18),Z1886,(R u128 Z2902 128),Z3924⟩⟩,⟨⟨⟨Z185,Z4081,Z185,Z185⟩,Z1254,(R u98 Z2161 98),Z3328⟩,⟨(R u79 (R u67 Z543 67) 79),Z1440,Z2363,Z3639⟩,⟨(R u32 Z791 32),(R u98 Z1739 98),Z2679,Z3840⟩,⟨Z1037,(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125),Z3945⟩⟩,⟨⟨⟨Z300,Z4112,Z300,Z300⟩,(R u18 Z1302 18),Z2223,Z3456⟩,⟨Z590,Z1490,(R u48 Z2448 48),Z3691⟩,⟨(R u18 Z891 18),Z1789,(R (R Z2724 u55 55) u61 61),Z3875⟩,⟨(R u18 Z1088 18),(R (R Z2009 u111 111) u119 119),Z2997,Z3993⟩⟩,⟨⟨⟨Z353,Z4130,Z353,Z353⟩,Z1349,Z2265,Z3540⟩,⟨(R u79 Z647 79),(R u32 Z1516 32),(R (R Z2539 u81 81) u97 97),Z3741⟩,⟨(R Z941 u3 3),(R u98 Z1828 98),Z2773,Z3904⟩,⟨(R Z1151 u55 55),Z2065,Z3113,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4053,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1215,(R u34 Z2125 34),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z472,(R Z4158 u56 56),Z472,Z472⟩,(R u32 Z1406 32),(R u48 Z2331 48),Z3613⟩,⟨(R u79 Z751 79),(R (R u32 Z1630 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3801⟩,⟨(R u82 Z998 82),(R (R Z1903 u69 69) u97 97),Z2912,Z3930⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4095 u56 56),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1262,Z2172,Z3339⟩,⟨(R u67 Z547 67),(R Z1446 u96 96),Z2375,Z3654⟩,⟨(R u48 Z795 48),Z1746,Z2694,Z3848⟩,⟨Z1046,(R u98 Z1949 98),Z2966,Z3951⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u15 15),Z4117,(R (R Z321 u3 3) u15 15),(R (R Z321 u3 3) u15 15)⟩,(R u82 Z1316 82),(R u48 Z2230 48),Z3491⟩,⟨Z612,(R (R Z1499 u95 95) u125 125),(R (R u48 Z2458 48) u64 64),Z3706⟩,⟨(R u82 Z909 82),Z1799,Z2733,Z3881⟩,⟨(R u82 Z1107 82),(R u48 Z2016 48),Z3016,(R Z4009 u56 56)⟩⟩,⟨⟨⟨Z397,Z4142,Z397,Z397⟩,(R Z1366 u59 59),(R Z2275 u112 112),Z3547⟩,⟨(R (R Z669 u69 69) u73 73),Z1535,(R u34 (R u18 Z2561 18) 34),Z3760⟩,⟨(R u67 Z951 67),(R u98 Z1839 98),Z2782,Z3910⟩,⟨Z1156,Z2077,(R Z3121 u123 123),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4058,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R Z1230 u96 96),(R u34 Z2134 34),Z3317⟩,⟨⟨Z498,(R Z4162 u56 56),Z498,Z498⟩,(R u32 Z1413 32),Z2339,Z3617⟩,⟨(R (R u79 Z772 79) u111 111),(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3813⟩,⟨(R u82 Z1010 82),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z3935⟩⟩,⟨⟨⟨Z249,Z4103,Z249,Z249⟩,(R (R Z1282 u73 73) u81 81),(R Z2195 u59 59),Z3385⟩,⟨(R u79 Z557 79),Z1464,(R Z2379 u112 112),Z3672⟩,⟨(R u79 Z805 79),Z1763,Z2699,Z3859⟩,⟨Z1064,(R Z1979 u55 55),Z2977,Z3956⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4121,(R u67 Z333 67),(R u67 Z333 67)⟩,(R u82 Z1325 82),(R u48 Z2240 48),Z3498⟩,⟨Z616,(R u32 Z1503 32),Z2488,Z3721⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1803 34),(R (R Z2748 u119 119) u125 125),Z3885⟩,⟨(R u82 Z1115 82),(R Z2034 u56 56),Z3087,Z4017⟩⟩,⟨⟨⟨Z405,(R Z4146 u56 56),Z405,Z405⟩,(R Z1388 u95 95),(R Z2299 u61 61),Z3572⟩,⟨Z695,(R u63 (R u32 Z1560 32) 63),(R u98 (R u82 Z2587 82) 98),Z3765⟩,⟨Z961,Z1855,Z2789,(R Z3914 u56 56)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2088,Z3196,Z4038⟩⟩⟩,⟨⟨⟨⟨Z159,Z4062,Z159,Z159⟩,Z1235,(R u98 Z2152 98),Z3323⟩,⟨⟨Z515,Z4166,Z515,Z515⟩,Z1428,(R u48 Z2344 48),Z3632⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2656,Z3833⟩,⟨Z1023,Z1929,Z2947,Z3939⟩⟩,⟨⟨⟨Z262,Z4108,Z262,Z262⟩,(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),Z3434⟩,⟨Z571,(R Z1472 u61 61),(R u63 Z2394 63),Z3683⟩,⟨(R u18 (R u1 Z833 1) 18),(R u67 Z1779 67),Z2710,Z3866⟩,⟨Z1076,Z1988,Z2991,Z3960⟩⟩,⟨⟨⟨(R u79 (R u67 Z343 67) 79),Z4126,(R u79 (R u67 Z343 67) 79),(R u79 (R u67 Z343 67) 79)⟩,Z1337,Z2253,Z3521⟩,⟨Z637,Z1510,Z2513,Z3735⟩,⟨Z926,(R u34 Z1815 34),Z2753,Z3898⟩,⟨Z1129,Z2044,(R (R Z3094 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4150,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1393 u95 95) u123 123),Z2320,Z3578⟩,⟨Z707,(R u63 Z1571 63),Z2604,Z3786⟩,⟨(R u18 Z971 18),Z1868,Z2805,Z3918⟩,⟨(R u32 Z1187 32),Z2096,(R (R Z3200 u61 61) u64 64),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4048,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1211,(R (R Z2116 u73 73) u97 97),(R Z3228 u125 125)⟩,⟨⟨(R u1 Z426 1),Z4155,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1401 32),(R (R Z2328 u111 111) u125 125),Z3594⟩,⟨Z721,(R u32 Z1623 32),Z2623,Z3794⟩,⟨(R u18 Z985 18),Z1892,(R u128 Z2903 128),Z3926⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4083,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1256,(R u98 Z2163 98),Z3333⟩,⟨(R u79 Z544 79),(R Z1442 u96 96),Z2364,Z3641⟩,⟨(R u48 Z792 48),(R u98 Z1740 98),Z2680,Z3841⟩,⟨Z1038,(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨Z303,Z4113,Z303,Z303⟩,(R u18 Z1303 18),(R u48 Z2224 48),Z3458⟩,⟨Z604,(R (R Z1495 u95 95) u125 125),(R u48 Z2450 48),Z3697⟩,⟨(R u18 (R Z900 u2 2) 18),(R u67 Z1790 67),(R Z2725 u61 61),Z3876⟩,⟨(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),Z2998,Z3995⟩⟩,⟨⟨⟨Z356,Z4131,Z356,Z356⟩,Z1358,Z2269,Z3542⟩,⟨(R u79 Z648 79),Z1532,(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨Z948,(R u98 Z1836 98),(R Z2776 u56 56),Z3906⟩,⟨(R Z1153 u55 55),Z2067,(R u128 Z3114 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4054,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1218,(R u34 Z2126 34),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R Z483 u2 2),Z4159,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u32 Z1407 32),(R u48 Z2332 48),Z3614⟩,⟨(R u79 Z752 79),(R (R u32 Z1631 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3803⟩,⟨(R u82 Z1000 82),Z1905,Z2921,Z3932⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4097,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1265,Z2174,Z3341⟩,⟨Z548,Z1447,(R Z2376 u112 112),Z3661⟩,⟨(R u48 (R u32 Z796 32) 48),Z1751,Z2695,Z3849⟩,⟨Z1051,Z1958,Z2969,Z3953⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u15 15),Z4118,(R (R Z322 u3 3) u15 15),(R (R Z322 u3 3) u15 15)⟩,(R u82 Z1319 82),Z2233,Z3493⟩,⟨Z613,Z1500,(R (R u48 Z2459 48) u64 64),Z3716⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),Z2736,Z3882⟩,⟨(R u82 Z1108 82),(R u48 Z2020 48),Z3017,Z4011⟩⟩,⟨⟨⟨Z399,Z4143,Z399,Z399⟩,(R Z1367 u59 59),Z2276,Z3553⟩,⟨Z671,Z1536,(R u98 (R u82 Z2577 82) 98),Z3762⟩,⟨Z952,(R u98 Z1841 98),Z2783,Z3911⟩,⟨(R Z1176 u95 95),Z2080,Z3177,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4059,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R Z1232 u96 96),(R u98 Z2145 98),Z3318⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z4163 u56 56),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1414,(R u48 Z2341 48),Z3618⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),Z3816⟩,⟨(R u82 Z1011 82),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z251,Z4104,Z251,Z251⟩,(R (R Z1285 u73 73) u81 81),(R Z2196 u59 59),Z3399⟩,⟨(R u67 Z558 67),(R Z1469 u61 61),(R u63 (R u48 Z2385 48) 63),Z3674⟩,⟨(R u79 Z808 79),(R Z1770 u3 3),Z2700,Z3860⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z1982 u55 55),Z2978,(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4122,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1328 82),(R u48 Z2241 48),Z3500⟩,⟨Z618,(R u32 Z1504 32),Z2499,Z3722⟩,⟨Z917,(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z3886⟩,⟨(R u82 Z1119 82),Z2040,Z3091,Z4018⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4147,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1389 u95 95) u123 123),(R Z2300 u61 61),Z3574⟩,⟨Z698,(R u63 (R u32 Z1562 32) 63),Z2594,Z3773⟩,⟨(R u67 Z962 67),Z1861,Z2793,Z3915⟩,⟨(R (R Z1181 u95 95) u119 119),Z2089,Z3197,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4063,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1236,(R u98 Z2154 98),Z3324⟩,⟨⟨Z516,Z4167,Z516,Z516⟩,Z1429,(R u48 Z2345 48),Z3633⟩,⟨Z777,(R u98 Z1735 98),(R Z2670 u56 56),Z3835⟩,⟨Z1025,(R u98 Z1932 98),Z2948,Z3941⟩⟩,⟨⟨⟨Z293,Z4109,Z293,Z293⟩,(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3439⟩,⟨Z584,(R Z1473 u61 61),(R u63 Z2396 63),Z3684⟩,⟨(R u18 (R u1 Z836 1) 18),Z1780,Z2719,Z3868⟩,⟨(R u18 Z1077 18),(R (R Z2005 u111 111) u119 119),Z2992,Z3981⟩⟩,⟨⟨⟨(R u79 (R u67 Z344 67) 79),Z4127,(R u79 (R u67 Z344 67) 79),(R u79 (R u67 Z344 67) 79)⟩,Z1341,Z2257,Z3536⟩,⟨Z638,(R u32 Z1512 32),Z2525,Z3737⟩,⟨Z935,Z1824,Z2761,Z3900⟩,⟨Z1130,Z2047,(R (R Z3096 u59 59) u64 64),Z4024⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4151,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1394,(R (R Z2323 u111 111) u125 125),Z3579⟩,⟨Z713,(R u32 Z1612 32),(R (R Z2615 u55 55) u59 59),Z3787⟩,⟨(R u18 Z973 18),Z1877,(R u128 Z2896 128),Z3920⟩,⟨(R u32 Z1190 32),Z2102,(R (R Z3201 u61 61) u64 64),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4049,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1212,Z2117,(R u63 Z3246 63)⟩,⟨⟨Z460,Z4156,Z460,Z460⟩,Z1403,Z2329,Z3595⟩,⟨Z722,(R (R u32 Z1628 32) u64 64),Z2630,Z3799⟩,⟨(R u18 Z986 18),(R (R Z1900 u69 69) u97 97),(R u128 Z2905 128),Z3928⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4091,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1259,Z2166,Z3335⟩,⟨(R u79 Z545 79),(R Z1443 u96 96),Z2365,Z3642⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1742 98),Z2681,Z3842⟩,⟨Z1039,(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z3949⟩⟩,⟨⟨⟨Z310,Z4114,Z310,Z310⟩,(R u18 Z1306 18),(R u48 Z2228 48),Z3488⟩,⟨Z607,(R (R Z1496 u95 95) u125 125),(R u48 Z2453 48),Z3703⟩,⟨(R u82 Z906 82),(R u67 Z1791 67),(R (R Z2726 u55 55) u61 61),Z3878⟩,⟨(R u18 Z1094 18),Z2011,Z3001,Z3997⟩⟩,⟨⟨⟨Z362,Z4132,Z362,Z362⟩,(R Z1363 u59 59),(R Z2270 u112 112),Z3543⟩,⟨Z654,Z1533,(R u34 (R u18 Z2557 18) 34),Z3758⟩,⟨(R u67 Z949 67),(R u98 Z1837 98),(R Z2779 u56 56),Z3907⟩,⟨(R Z1154 u55 55),Z2070,(R u128 Z3115 128),(R Z4030 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4055,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1224,(R u34 Z2131 34),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R Z484 u2 2),Z4160,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u32 Z1411 32),(R u48 Z2333 48),Z3615⟩,⟨(R u79 Z755 79),(R (R u32 Z1632 32) u64 64),(R Z2643 u119 119),Z3806⟩,⟨(R u82 Z1007 82),(R u34 Z1906 34),Z2922,Z3933⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4099,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1268,(R Z2191 u59 59),Z3352⟩,⟨(R u79 (R u67 Z555 67) 79),Z1452,(R Z2377 u112 112),Z3665⟩,⟨(R u48 (R u32 Z797 32) 48),Z1752,Z2696,Z3854⟩,⟨Z1053,Z1959,Z2971,Z3954⟩⟩,⟨⟨⟨(R u79 (R u67 Z331 67) 79),Z4119,(R u79 (R u67 Z331 67) 79),(R u79 (R u67 Z331 67) 79)⟩,(R u82 Z1322 82),(R u48 Z2235 48),Z3495⟩,⟨Z614,(R u32 Z1501 32),(R (R u48 Z2460 48) u64 64),Z3718⟩,⟨(R u82 Z912 82),(R u34 Z1801 34),Z2745,Z3883⟩,⟨(R u82 Z1109 82),(R u48 Z2026 48),Z3071,Z4013⟩⟩,⟨⟨⟨Z402,Z4144,Z402,Z402⟩,Z1369,Z2281,Z3559⟩,⟨Z674,Z1546,(R u98 (R u82 Z2583 82) 98),Z3763⟩,⟨(R u67 Z953 67),Z1852,Z2787,Z3912⟩,⟨(R (R Z1177 u95 95) u119 119),Z2083,Z3194,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4060,(R u67 Z139 67),(R u67 Z139 67)⟩,(R Z1233 u96 96),(R u98 Z2148 98),Z3319⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4164 u56 56),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1423,(R u48 Z2342 48),Z3619⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2647,Z3823⟩,⟨(R u82 Z1012 82),(R u34 Z1918 34),(R (R Z2935 u59 59) u61 61),Z3937⟩⟩,⟨⟨⟨Z255,Z4106,Z255,Z255⟩,(R (R Z1286 u73 73) u81 81),Z2200,Z3412⟩,⟨Z565,(R Z1470 u61 61),(R u63 (R u48 Z2388 48) 63),Z3680⟩,⟨Z814,Z1777,Z2706,Z3861⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z1983 u55 55),Z2989,Z3958⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4123,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1329 82),(R u48 Z2242 48),Z3503⟩,⟨Z625,Z1507,Z2511,Z3724⟩,⟨Z922,(R u34 Z1811 34),(R Z2751 u125 125),Z3895⟩,⟨(R u82 Z1120 82),Z2041,(R (R Z3092 u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4148,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1390 u95 95) u123 123),(R Z2302 u61 61),Z3575⟩,⟨Z701,(R u63 Z1566 63),Z2597,Z3774⟩,⟨(R u67 Z963 67),Z1866,Z2795,Z3916⟩,⟨Z1182,Z2091,(R (R Z3198 u61 61) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4064,(R u67 Z172 67),(R u67 Z172 67)⟩,Z1247,(R u98 Z2157 98),Z3325⟩,⟨Z522,Z1430,Z2361,Z3635⟩,⟨(R u32 Z789 32),(R u98 Z1736 98),(R Z2673 u56 56),Z3837⟩,⟨Z1027,(R u98 Z1936 98),Z2958,Z3943⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4110 u56 56),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u18 Z1297 18),(R (R Z2221 u111 111) u123 123),Z3441⟩,⟨Z587,Z1479,(R u63 Z2399 63),Z3686⟩,⟨(R u18 (R u1 Z838 1) 18),(R u67 Z1781 67),(R (R Z2721 u55 55) u61 61),Z3873⟩,⟨(R u18 Z1081 18),(R Z2006 u111 111),Z2994,Z3983⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4128,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1343,Z2258,Z3538⟩,⟨(R Z639 u15 15),(R u32 Z1513 32),(R (R Z2537 u81 81) u97 97),Z3738⟩,⟨(R Z938 u3 3),(R u98 Z1826 98),Z2762,Z3901⟩,⟨Z1132,(R Z2063 u112 112),(R u128 Z3109 128),Z4026⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4152,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1395 32),(R (R Z2325 u111 111) u125 125),Z3589⟩,⟨Z715,(R u32 Z1617 32),(R (R Z2616 u55 55) u59 59),Z3789⟩,⟨(R u18 Z974 18),Z1880,(R u128 Z2899 128),Z3922⟩,⟨(R u32 Z1196 32),(R (R Z2112 u73 73) u97 97),(R u128 Z3214 128),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
