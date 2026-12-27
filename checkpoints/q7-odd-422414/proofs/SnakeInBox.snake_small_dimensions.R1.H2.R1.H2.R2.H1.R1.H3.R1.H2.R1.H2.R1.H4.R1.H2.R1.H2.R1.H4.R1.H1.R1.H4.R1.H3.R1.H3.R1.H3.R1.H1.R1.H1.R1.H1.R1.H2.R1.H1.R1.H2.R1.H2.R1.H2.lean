import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2521636 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (lf 100617059360903) (lf 7047028807) (lf 7584161895)) (node (node (lf 43433863553039) (lf 11677319203) (lf 43433863553039) (lf 43433863553039)) (lf 15906349229) (lf 62127843434573) (lf 132506990739632)) (node (node (lf 47830433718291) (lf 15033172035) (lf 47830433718291) (lf 47830433718291)) (lf 3825639445) (lf 1761367) (lf 3326217)) (node (lf 86322065875085) (lf 4094124077) (lf 68725987057693) (lf 3211591))) (node (node (node (lf 4764917767) (lf 9663963152) (lf 4764917767) (lf 4764917767)) (lf 12416589993) (lf 50033081294923) (lf 1630362445917470794)) (node (node (lf 11745222791) (lf 1876131) (lf 11745222791) (lf 11745222791)) (lf 96768768688270) (lf 132505178595533) (lf 8389566549)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 31339772796967) (lf 1777753) (lf 3195173)) (node (lf 1228942) (lf 139100905906333) (lf 6376087631) (lf 3391835))) (node (node (node (lf 92918464454791) (lf 10200834072) (lf 92918464454791) (lf 92918464454791)) (lf 90067113590792198824411146) (lf 6241787981) (lf 59930564993069)) (node (node (lf 7674638247921714299016) (lf 11677769774) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524526737) (lf 8855378520966094717072) (lf 206715971502136)) (node (node (lf 119309428007061) (lf 126458870415456) (lf 119309428007061) (lf 119309428007061)) (lf 3825655833) (lf 119311441764505) (lf 3522863)) (node (lf 811043) (lf 11953940565911115726914) (lf 123709823844560) (lf 3211625))) (node (node (node (lf 11476770955) (lf 10469269532) (lf 11476770955) (lf 11476770955)) (lf 4094009387) (lf 12322848423588720623686) (lf 9298226494919463764140)) (node (node (lf 14161240211) (lf 131953610063926) (lf 14161240211) (lf 14161240211)) (lf 32439284424723) (lf 6241820755) (lf 3129438)) (node (node (lf 10537361547) (lf 138554169589866) (lf 10537361547) (lf 10537361547)) (lf 33539064487979) (lf 12765570287955624935450) (lf 3277117)) (node (lf 1026919682631073954) (lf 98530627489893313900199942) (lf 57731273482311) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 5973286921) (lf 7584161865)) (node (node (lf 9731956875) (lf 12482723875) (lf 9731956875) (lf 9731956875)) (lf 26941189349391) (lf 44535523123217) (lf 7852548179)) (node (node (lf 47832446984211) (lf 16107044931) (lf 47832446984211) (lf 47832446984211)) (lf 12416622771) (lf 52232641470487) (lf 3375377)) (node (lf 121508719730843) (lf 4094074909) (lf 139103322218701) (lf 3408207))) (node (node (node (lf 10134610055) (lf 102264245534736) (lf 10134610055) (lf 10134610055)) (lf 15637881001) (lf 58829174300683) (lf 130307900137643)) (node (node (lf 7600842263877932630150) (lf 15704809578) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3288719405) (lf 114912858284177) (lf 139104664330421)) (node (node (lf 12282159239) (lf 128657222615126) (lf 12282159239) (lf 12282159239)) (lf 1396146674501828630) (lf 53332287348809) (lf 3326245)) (node (lf 53328528777241) (lf 4094107681) (lf 53332555800609) (lf 3408225))) (node (node (node (lf 110512261243017) (lf 102264782405656) (lf 110512261243017) (lf 110512261243017)) (lf 96218878664843) (lf 14027432139) (lf 110016382146554406048989228)) (node (node (lf 1204243) (lf 131953073193006) (lf 1204243) (lf 1204243)) (lf 132503030849681) (lf 5839167571) (lf 68727329235005)) (node (node (lf 972878684850667668) (lf 15435874405) (lf 972878684850667668) (lf 972878684850667668)) (lf 3825639449) (lf 123709622493337) (lf 3424565)) (node (lf 1859747) (lf 1745101) (lf 126459139874978) (lf 3391851))) (node (node (node (lf 11476885643) (lf 102265050841116) (lf 11476885643) (lf 11476885643)) (lf 7315267629) (lf 114912858300615) (lf 62129722695729)) (node (node (lf 29139004497941) (lf 117660227125306) (lf 29139004497941) (lf 29139004497941)) (lf 92484965266054652776169490) (lf 7852499029) (lf 3219847)) (node (lf 12550627475) (lf 1414163272303001626) (lf 53332555817037) (lf 3440961)) (node (lf 56628540153895) (lf 127007486189767) (lf 1612345848116297766) (lf 3424627)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 3825541159) (lf 15638012103) (lf 132506789404841)) (node (node (lf 96216999387271) (lf 14362001443) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899384334) (lf 62128917192781) (lf 203417436569682)) (node (node (lf 10268893331) (lf 123159127523406) (lf 10268893331) (lf 10268893331)) (lf 12685090997) (lf 12617969311018801217558) (lf 3277079)) (node (lf 990895282651873420) (lf 8389107741) (lf 139103053652125) (lf 3162451))) (node (node (node (lf 13355901063) (lf 9664413712) (lf 13355901063) (lf 13355901063)) (lf 32438747504683) (lf 129206509461643) (lf 1062978719843958954)) (node (node (lf 82209907429028706310520840) (lf 16912769148) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 7583703087) (lf 132506252353741) (lf 1892535)) (node (node (lf 1253401) (lf 827482) (lf 1253401) (lf 1253401)) (lf 100617327796375) (lf 48934106505241) (lf 3162411)) (node (lf 2214797329) (lf 175925887434784) (lf 12986944728738600517664) (lf 3539297))) (node (node (node (lf 1812062219) (lf 10201284632) (lf 1812062219) (lf 1812062219)) (lf 102816082649227) (lf 14832771277) (lf 132507057873101)) (node (node (lf 3422773267) (lf 113261912113206) (lf 3422773267) (lf 3422773267)) (lf 1080961229026328744) (lf 50033618214931) (lf 1711436585662906428)) (node (node (lf 1269787) (lf 16107044965) (lf 1269787) (lf 1269787)) (lf 466969) (lf 1008925627771322520) (lf 3473719)) (node (lf 1417379) (lf 1630279) (lf 860261) (lf 3244397))) (node (node (node (lf 86321394720907) (lf 10469720092) (lf 86321394720907) (lf 86321394720907)) (lf 11879686315) (lf 114363102478534) (lf 1657386792527921200)) (node (node (lf 117108525670547) (lf 15369453626) (lf 117108525670547) (lf 117108525670547)) (lf 102816619585683) (lf 14295916693) (lf 3326211)) (node (lf 18143888236565) (lf 103916399583387) (lf 51133398294557) (lf 3547567)) (node (lf 56628540137479) (lf 118211393151111) (lf 128108608643239) (lf 3252619)))) (node (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 14027399305) (lf 59930565173323)) (node (node (lf 113811198713999) (lf 15033172003) (lf 113811198713999) (lf 113811198713999)) (lf 97318524477583) (lf 53331750363153) (lf 2007157)) (node (node (lf 12282175639) (lf 128656685744206) (lf 12282175639) (lf 12282175639)) (lf 16443220149) (lf 119311441649815) (lf 3244315)) (node (lf 10335993998) (lf 103916399599773) (lf 6510338139) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 128652524994576) (lf 22541666230281) (lf 22541666230281)) (lf 32438747488267) (lf 5436448843) (lf 68727060930667)) (node (node (lf 114908697059465) (lf 113261375242286) (lf 114908697059465) (lf 114908697059465)) (lf 3288670225) (lf 123709085524113) (lf 7852597305)) (node (node (lf 84628054252200188107210760) (lf 16107044954) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 828762948696850582) (lf 6510288969) (lf 3408175)) (node (lf 1335331) (lf 581699) (lf 123709823844560) (lf 3359079))) (node (node (node (lf 5033385995) (lf 126454038577176) (lf 5033385995) (lf 5033385995)) (lf 6862972516324592599178) (lf 14832738445) (lf 139104396091597)) (node (node (lf 12013707411) (lf 12214640694) (lf 12013707411) (lf 12013707411)) (lf 3691421747) (lf 14363033811) (lf 139104597278908)) (node (node (lf 50031738707987) (lf 128658296356966) (lf 50031738707987) (lf 50031738707987)) (lf 101717040857240) (lf 51133398278219) (lf 3391803)) (node (lf 1876137) (lf 56630687948871) (lf 1908965) (lf 3375473))) (node (node (node (lf 918828891648401546) (lf 126454307012636) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685025453) (lf 114363102445710) (lf 132507057856689)) (node (node (lf 954862087250813074) (lf 138550948364346) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639475) (lf 16443482325) (lf 3482023)) (node (lf 51131384602653) (lf 103366643761306) (lf 68725987057749) (lf 3260741)) (node (lf 100617059377319) (lf 1035945575462789254) (lf 127008828350631) (lf 3449251))))) (node (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (lf 127005875364007) (lf 5973352521) (lf 62129454243881)) (node (node (lf 43433863536651) (lf 11678277678) (lf 43433863536651) (lf 43433863536651)) (lf 15906218125) (lf 44535523155985) (lf 132506990543024)) (node (node (lf 30238247673863) (lf 1876035) (lf 30238247673863) (lf 30238247673863)) (lf 7852204085) (lf 52232775721043) (lf 3293453)) (node (lf 121506572230805) (lf 4094124061) (lf 68725718491165) (lf 3260743))) (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 58829040082955) (lf 1630362445917470762)) (node (node (lf 13892706439) (lf 15435874339) (lf 13892706439) (lf 13892706439)) (lf 96768768655502) (lf 114912858316945) (lf 8389566549)) (node (node (lf 12282159251) (lf 14362124374) (lf 12282159251) (lf 12282159251)) (lf 31339772796951) (lf 53332287348821) (lf 3227941)) (node (lf 10335993998) (lf 851282596235411612) (lf 6376054863) (lf 3490139))) (node (node (node (lf 110511187370119) (lf 10939990040) (lf 110511187370119) (lf 110511187370119)) (lf 90068884478223274941366282) (lf 7315529805) (lf 68727060930637)) (node (node (lf 936845489248256140) (lf 15369355310) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030849709) (lf 8855446076609772716176) (lf 206715971371064)) (node (node (lf 119309428007049) (lf 128657893703776) (lf 119309428007049) (lf 119309428007049)) (lf 466999) (lf 123709622509769) (lf 3211569)) (node (lf 1368227) (lf 1679561) (lf 1859683) (lf 3309929))) (node (node (node (lf 10403045515) (lf 10940022812) (lf 10403045515) (lf 10403045515)) (lf 7315234859) (lf 12322848423588720623630) (lf 9298240007367613317292)) (node (node (lf 7748434236364146507923) (lf 138550679928886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 7852433491) (lf 3162371)) (node (node (lf 12550643867) (lf 138554572243056) (lf 12550643867) (lf 12550643867)) (lf 33539064487963) (lf 12765570287405265141786) (lf 3350935)) (node (lf 1368103) (lf 98531217785703672605851654) (lf 57731273482279) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 8486322021408760414342) (lf 7047028745) (lf 7584161833)) (node (node (lf 96216999387275) (lf 12483584058) (lf 96216999387275) (lf 96216999387275)) (lf 25841409253391) (lf 62128917192783) (lf 7852548147)) (node (node (lf 47832446984199) (lf 16912449603) (lf 47832446984199) (lf 47832446984199)) (lf 12685058227) (lf 47834326425623) (lf 3490065)) (node (lf 846763051944411276) (lf 8389107765) (lf 123709890863261) (lf 3457359))) (node (node (node (lf 11208351879) (lf 9664225296) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 58829979607051) (lf 129207851638955)) (node (node (lf 1187857) (lf 16107044899) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 132506252353743) (lf 138554908639412)) (node (node (lf 14429642887) (lf 131955757547606) (lf 14429642887) (lf 14429642887)) (lf 1396146674501730326) (lf 6510288983) (lf 3162407)) (node (lf 2214830097) (lf 4094042145) (lf 53332555735073) (lf 3440993))) (node (node (node (lf 900812294115631238) (lf 10201096216) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361732267) (lf 14832738507) (lf 110016824868412175078228012)) (node (node (lf 1812127763) (lf 138550143057966) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 6107603027) (lf 68726792364093)) (node (node (lf 7969822186296669536392) (lf 15436914790) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 466997) (lf 123709622395033) (lf 3359031)) (node (lf 368681) (lf 1876173) (lf 128658163130530) (lf 3441003))) (node (node (node (lf 13624369291) (lf 10469531676) (lf 13624369291) (lf 13624369291)) (lf 4094009357) (lf 114912858300559) (lf 62129722499121)) (node (node (lf 46731190542357) (lf 12482986042) (lf 46731190542357) (lf 46731190542357)) (lf 102816619602099) (lf 14564368595) (lf 3227907)) (node (lf 12550627467) (lf 1414163272302936090) (lf 68725987057755) (lf 3473729)) (node (lf 30239724199943) (lf 113812943986823) (lf 1612345848116068390) (lf 3473779)))) (node (node (node (node (lf 89070240874630) (lf 3408255) (lf 89070240874630) (lf 89070240874630)) (lf 3825606697) (lf 13490512009) (lf 1049465172316979368)) (node (node (lf 113809185431687) (lf 14362632278) (lf 113809185431687) (lf 113809185431687)) (lf 1360112928808026126) (lf 53331750395921) (lf 203417436569650)) (node (node (lf 100615582834835) (lf 13825253454) (lf 100615582834835) (lf 100615582834835)) (lf 12416622741) (lf 12617996333166656798742) (lf 3293463)) (node (lf 8117414155484147122316) (lf 95509714816837451367415836) (lf 1135030266232471756) (lf 3293523))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 25841543503883) (lf 113263389532298) (lf 129758144315562)) (node (node (lf 82209907429036952849072140) (lf 100067235512366) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688721) (lf 123709085556881) (lf 1761463)) (node (node (lf 48930482233367) (lf 1876058) (lf 48930482233367) (lf 48930482233367)) (lf 12282388647) (lf 5973401625) (lf 3244331)) (node (lf 53328528744465) (lf 175925887369248) (lf 12986944728738600452128) (lf 3162467))) (node (node (node (lf 2885804043) (lf 123155503644696) (lf 2885804043) (lf 2885804043)) (lf 129205167055019) (lf 15906513101) (lf 132507057873069)) (node (node (lf 5570453523) (lf 117659958689846) (lf 5570453523) (lf 5570453523)) (lf 1080961228892078224) (lf 6107586579) (lf 1711436585126035516)) (node (node (lf 50029725442067) (lf 16108003440) (lf 50029725442067) (lf 50029725442067)) (lf 101717107974297) (lf 52233044189267) (lf 3506487)) (node (lf 1482915) (lf 47834058006599) (lf 893029) (lf 3309933))) (node (node (node (lf 112709673787531) (lf 123155772080156) (lf 112709673787531) (lf 112709673787531)) (lf 12684992683) (lf 936862535504150670) (lf 1657386792527724592)) (node (node (lf 117110136283283) (lf 126456320278586) (lf 117110136283283) (lf 117110136283283)) (lf 819754100241744018) (lf 14832836821) (lf 3350935)) (node (lf 33537319477275) (lf 846779546229620890) (lf 68725718605901) (lf 3178821)) (node (lf 88858040197222780681601030) (lf 127007486173319) (lf 15638257863) (lf 3375481)))) (node (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (lf 11879653543) (lf 15638143177) (lf 59930565173291)) (node (node (lf 11745222795) (lf 15033720928) (lf 11745222795) (lf 11745222795)) (lf 96218744414351) (lf 62127843385361) (lf 1024117)) (node (node (lf 14429659287) (lf 131955220676686) (lf 14429659287) (lf 14429659287)) (lf 16443154581) (lf 118211661586583) (lf 3375389)) (node (lf 10335993998) (lf 139100906021037) (lf 6510338135) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 131951059927056) (lf 40133852274697) (lf 40133852274697)) (lf 58827831894059) (lf 6241755211) (lf 62129722712141)) (node (node (lf 114910844559501) (lf 117659421818926) (lf 114910844559501) (lf 114910844559501)) (lf 7583703081) (lf 132505178546321) (lf 7852466233)) (node (node (lf 119307280507029) (lf 16912449626) (lf 119307280507029) (lf 119307280507029)) (lf 1515577) (lf 53332287234073) (lf 3440943)) (node (lf 319523) (lf 614467) (lf 15101296856) (lf 3424615))) (node (node (node (lf 5033517067) (lf 128653061865496) (lf 5033517067) (lf 5033517067)) (lf 8633859947400709554314) (lf 15906480269) (lf 139104396091565)) (node (node (lf 10403111059) (lf 15369420854) (lf 10403111059) (lf 10403111059)) (lf 32439150206995) (lf 14228807826) (lf 139104060407996)) (node (node (lf 50031738707979) (lf 131956831289446) (lf 50031738707979) (lf 50031738707979)) (lf 833265998702641304) (lf 51133398212635) (lf 3440955)) (node (lf 1482925) (lf 47834057990151) (lf 1941733) (lf 3408241))) (node (node (node (lf 918828892453707914) (lf 128653330300956) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686285) (lf 113813011087502) (lf 132507057660081)) (node (node (lf 954862087519248530) (lf 13825065027) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094074931) (lf 14832803989) (lf 3514795)) (node (lf 51131384569869) (lf 102816283967642) (lf 53332555767837) (lf 3293509)) (node (lf 96218610196615) (lf 1646665) (lf 15503777959) (lf 3473785))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3391869) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338427527) (lf 7047094345) (lf 7047274569)) (node (node (lf 43433863536647) (lf 12214255651) (lf 43433863536647) (lf 43433863536647)) (lf 1433647) (lf 53331750412361) (lf 132506722107568)) (node (node (lf 47830433718279) (lf 15435874371) (lf 47830433718279) (lf 47830433718279)) (lf 7852236853) (lf 48934106587159) (lf 3211535)) (node (lf 103914386186381) (lf 8389107771) (lf 139103322218709) (lf 3342663))) (node (node (node (lf 9597689991) (lf 95667175669776) (lf 9597689991) (lf 9597689991)) (lf 15637815465) (lf 58829979639883) (lf 1630362445917274154)) (node (node (lf 113811198697607) (lf 15436374118) (lf 113811198697607) (lf 113811198697607)) (lf 96218677297294) (lf 123709085573321) (lf 8389566517)) (node (node (lf 14429642899) (lf 15369683030) (lf 14429642899) (lf 14429642899)) (lf 30239992635415) (lf 5973401685) (lf 3260709)) (node (lf 18143888220177) (lf 1135011022027194524) (lf 1843297) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 95667712540696) (lf 92919001391241) (lf 92919001391241)) (lf 90068884532266470469812234) (lf 5436448781) (lf 68727060930605)) (node (node (lf 936845489248256136) (lf 126455514972206) (lf 936845489248256136) (lf 936845489248256136)) (lf 97318524493969) (lf 1728595) (lf 206715166064696)) (node (node (lf 828746454143238280) (lf 131956428636256) (lf 828746454143238280) (lf 828746454143238280)) (lf 3825655849) (lf 123709622509721) (lf 3326259)) (node (lf 1400995) (lf 1745097) (lf 7181492323) (lf 3342697))) (node (node (node (lf 11476787339) (lf 95667980976156) (lf 11476787339) (lf 11476787339)) (lf 4094042157) (lf 12322848423588720590862) (lf 1974385)) (node (node (lf 15944596496403) (lf 12482797626) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 6241853525) (lf 3187075)) (node (lf 102814874558611) (lf 32439015923739) (lf 1810525) (lf 3375425)) (node (lf 30239724216359) (lf 98531217821732469624815622) (lf 57731273252903) (lf 3359091)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (lf 1384489) (lf 14027399367) (lf 108807456308923179341512744)) (node (node (lf 113809185431691) (lf 13825064995) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899417126) (lf 53331750412305) (lf 7852417075)) (node (node (lf 10256632912558071889926) (lf 117661569302606) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12148170901) (lf 12617996333166656897094) (lf 3522833)) (node (lf 990878240020267148) (lf 4094009373) (lf 139103322218653) (lf 3490127))) (node (node (node (lf 13355835527) (lf 113259361976336) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 129206509478091) (lf 129758144512202)) (node (node (lf 44532435656719) (lf 16107462768) (lf 44532435656719) (lf 44532435656719)) (lf 62125695688745) (lf 123709085573265) (lf 134705476960436)) (node (node (lf 14429905047) (lf 138552827412566) (lf 14429905047) (lf 14429905047)) (lf 1396146124410372118) (lf 53332287348761) (lf 3211559)) (node (lf 53328528777233) (lf 3825606689) (lf 53332287299617) (lf 3490145))) (node (node (node (lf 900812294652502150) (lf 113259898847256) (lf 900812294652502150) (lf 900812294652502150)) (lf 102815948431499) (lf 15906480331) (lf 110016824881924623227781164)) (node (node (lf 3422740499) (lf 102266795671606) (lf 3422740499) (lf 3422740499)) (lf 132503030800529) (lf 5704933395) (lf 1711436585663037532)) (node (node (lf 972878684850667656) (lf 15704342629) (lf 972878684850667656) (lf 972878684850667656)) (lf 3825541145) (lf 1008925627905638600) (lf 3408183)) (node (lf 10773348927599370633250) (lf 1876181) (lf 1876069) (lf 3457387))) (node (node (node (lf 13624500363) (lf 113260167282716) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 114912858267791) (lf 62129454063665)) (node (node (lf 86321931657363) (lf 123157785346106) (lf 86321931657363) (lf 86321931657363)) (lf 100617462112403) (lf 14832804051) (lf 3285391)) (node (lf 837755303000948874) (lf 1414162721943142426) (lf 53332555816989) (lf 3506497)) (node (lf 56628540203047) (lf 118210990497927) (lf 1612345298024710182) (lf 3506547)))) (node (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 14564335817) (lf 1080992018976014504)) (node (node (lf 11745239183) (lf 737315) (lf 11745239183) (lf 11745239183)) (lf 97318524510375) (lf 62127843418129) (lf 203417436438578)) (node (node (lf 118207768879251) (lf 15369617486) (lf 118207768879251) (lf 118207768879251)) (lf 16443187381) (lf 12617996332616565440534) (lf 3424537)) (node (lf 990895282651824268) (lf 103916399665309) (lf 1008927826794610844) (lf 3359063))) (node (node (node (lf 1122313) (lf 15369109520) (lf 1122313) (lf 1122313)) (lf 58827026571307) (lf 128656552321162) (lf 129207784521898)) (node (node (lf 82209907429036952849072136) (lf 102266258800686) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288702993) (lf 132505178579089) (lf 15436791990)) (node (node (lf 48932092911641) (lf 15435874394) (lf 48932092911641) (lf 48932092911641)) (lf 12282388631) (lf 6510288981) (lf 3309867)) (node (lf 6509830169) (lf 175925618933792) (lf 12986944728738332016672) (lf 3309923))) (node (node (node (lf 5033287691) (lf 10201374744) (lf 5033287691) (lf 5033287691)) (lf 129204361715851) (lf 14027432077) (lf 139104127639757)) (node (node (lf 10134659219) (lf 12214550582) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 102157552558725185994768402) (lf 139104597410012)) (node (node (lf 50029725442059) (lf 16912449637) (lf 50029725442059) (lf 50029725442059)) (lf 101717107875993) (lf 52233044189259) (lf 3522871)) (node (lf 1417385) (lf 56630151028807) (lf 958565) (lf 3342701))) (node (node (node (lf 112710479093899) (lf 10469810204) (lf 112710479093899) (lf 112710479093899)) (lf 11611234445) (lf 936862535504150670) (lf 1657386792259289136)) (node (node (lf 99516339658901) (lf 128655343566906) (lf 99516339658901) (lf 99516339658901)) (lf 837768498751226002) (lf 16443449557) (lf 3416479)) (node (lf 51129505521691) (lf 103366643826858) (lf 51133398229021) (lf 3195205)) (node (lf 88859811084653856798556166) (lf 963883583378350214) (lf 15638257831) (lf 3408249)))) (node (node (node (node (lf 4764852231) (lf 83572547584016) (lf 4764852231) (lf 4764852231)) (lf 12416524455) (lf 14564270217) (lf 59930564976683)) (node (node (lf 13892706443) (lf 1876003) (lf 13892706443) (lf 13892706443)) (lf 792729753094504590) (lf 62128917192721) (lf 958549)) (node (node (lf 100615582834823) (lf 138552290541646) (lf 100615582834823) (lf 100615582834823)) (lf 9002857885867424759956) (lf 14430036119) (lf 3490077)) (node (lf 1261718) (lf 139100906021021) (lf 6510338127) (lf 3539287))) (node (node (node (lf 9740205152083657170950) (lf 138548129792016) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 58827026554891) (lf 7315497035) (lf 62129722712109)) (node (node (lf 792713258540826760) (lf 11677679662) (lf 792713258540826760) (lf 792713258540826760)) (lf 7583703057) (lf 132506252353681) (lf 7047159865)) (node (node (lf 101715094462601) (lf 15033213024) (lf 101715094462601) (lf 101715094462601)) (lf 3825655861) (lf 6510288921) (lf 3457327)) (node (lf 352291) (lf 680003) (lf 15101296848) (lf 3457383))) (node (node (node (lf 9597722763) (lf 131951596797976) (lf 9597722763) (lf 9597722763)) (lf 8633913990596238000266) (lf 1695823) (lf 9298240007368016167116)) (node (node (lf 12013723795) (lf 126456051843126) (lf 12013723795) (lf 12013723795)) (lf 3959857203) (lf 1744981) (lf 1139544861982818492)) (node (node (lf 10404224881745549475850) (lf 138553901154406) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 101717040758936) (lf 12765570287955625001034) (lf 3506491)) (node (lf 1876141) (lf 56630151012359) (lf 2007269) (lf 3441009))) (node (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (lf 15906250925) (lf 1712209) (lf 132506789224625)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 7852171315) (lf 16443416725) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 68725987057741) (lf 3342661)) (node (lf 127005338443943) (lf 5436416071) (lf 1044962122311188646) (lf 3539321))))) (node (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (lf 6715398561535624495238) (lf 7047159881) (lf 7047274537)) (node (node (lf 9961593089371192508422) (lf 12215148598) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 26941189349415) (lf 62127843434569) (lf 1085497268139327664)) (node (node (lf 47832447000599) (lf 15704342595) (lf 47832447000599) (lf 47832447000599)) (lf 93091568025198314593337364) (lf 52232775720983) (lf 3293455)) (node (lf 121506572230797) (lf 68723570860061) (lf 123709890928797) (lf 3359055))) (node (node (node (lf 13355786375) (lf 100065222246416) (lf 13355786375) (lf 13355786375)) (lf 12416524425) (lf 50033081278475) (lf 1630361895557480490)) (node (node (lf 13892968591) (lf 15704342563) (lf 13892968591) (lf 13892968591)) (lf 1450033) (lf 132505178595529) (lf 7852433461)) (node (node (lf 118209782145171) (lf 126458199326806) (lf 118209782145171) (lf 118209782145171)) (lf 1396146674501828646) (lf 48934106603545) (lf 3309861)) (node (lf 2214830105) (lf 4094107697) (lf 53332555800657) (lf 3375457))) (node (node (node (lf 110511187435657) (lf 100065759117336) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 7315628109) (lf 62129722466349)) (node (node (lf 936845489248239752) (lf 128654538260526) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030849705) (lf 50033618231379) (lf 2072701)) (node (node (lf 972861642219094152) (lf 138553498501216) (lf 972861642219094152) (lf 972861642219094152)) (lf 3825655833) (lf 119311441666201) (lf 3391797)) (node (lf 1466531) (lf 1876169) (lf 106993846205060452603936802) (lf 3359083))) (node (node (node (lf 13624270987) (lf 100066027552796) (lf 13624270987) (lf 13624270987)) (lf 3288702989) (lf 12322848423038629232654) (lf 62129722695761)) (node (node (lf 46732801122323) (lf 113262180548666) (lf 46732801122323) (lf 46732801122323)) (lf 3959840787) (lf 5973385237) (lf 3195139)) (node (lf 102814874558603) (lf 1414163272303001642) (lf 53332555817045) (lf 3408193)) (node (lf 56628003282983) (lf 118211393167559) (lf 1612345848116297798) (lf 3391859)))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (lf 3288670247) (lf 14564270279) (lf 132506789404873)) (node (node (lf 9731956871) (lf 13825761358) (lf 9731956871) (lf 9731956871)) (lf 1360113478899417102) (lf 62127843434513) (lf 6644457523)) (node (node (lf 10256777027746147745798) (lf 13825163342) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 16443154611) (lf 12617996333166656897046) (lf 3162391)) (node (lf 990895282651873428) (lf 8389107757) (lf 139103053717661) (lf 3539279))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 113813212455051) (lf 129758144512170)) (node (node (lf 44533509398541) (lf 16912449571) (lf 44533509398541) (lf 44533509398541)) (lf 3288719377) (lf 132505178595473) (lf 1892567)) (node (node (lf 7896026202252887867526) (lf 15033172058) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12416639155) (lf 5973401673) (lf 3309863)) (node (lf 6509830173) (lf 175925887434800) (lf 12986944728738600517712) (lf 3514795))) (node (node (node (lf 1138699) (lf 117657945423896) (lf 1138699) (lf 1138699)) (lf 129205167038635) (lf 13758980237) (lf 139104396091627)) (node (node (lf 5570224147) (lf 12214362166) (lf 5570224147) (lf 5570224147)) (lf 797232803100295312) (lf 6107619411) (lf 1711436585663037500)) (node (node (lf 972878684850651272) (lf 15705350250) (lf 972878684850651272) (lf 972878684850651272)) (lf 466985) (lf 977398781112287384) (lf 3424567)) (node (lf 1384611) (lf 125358554317000) (lf 827491) (lf 3178861))) (node (node (node (lf 9887797121271134789642) (lf 117658213859356) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315234829) (lf 113813078204559) (lf 1657386792527921232)) (node (node (lf 99516071190675) (lf 12483076154) (lf 99516071190675) (lf 99516071190675)) (lf 102816485367955) (lf 16443416787) (lf 3293443)) (node (lf 1286173) (lf 103916399648923) (lf 68725718605909) (lf 3522881)) (node (lf 56628003266567) (lf 127008023109831) (lf 15638257891) (lf 3539315)))) (node (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (lf 3825541129) (lf 15638077641) (lf 1925227)) (node (node (lf 13892722831) (lf 1335386) (lf 13892722831) (lf 13892722831)) (lf 97318524510351) (lf 62128917192777) (lf 203416228479026)) (node (node (lf 10268893319) (lf 126457662455886) (lf 10268893319) (lf 10268893319)) (lf 12685058197) (lf 14564384967) (lf 3490073)) (node (lf 10403111055) (lf 139100906021045) (lf 1135028616360984732) (lf 3408215))) (node (node (node (lf 13745036271623) (lf 126453501706256) (lf 13745036271623) (lf 13745036271623)) (lf 58827831877675) (lf 1679437) (lf 1941613)) (node (node (lf 114908697059469) (lf 11677491246) (lf 114908697059469) (lf 114908697059469)) (lf 7583703085) (lf 132506252353737) (lf 7852597337)) (node (node (lf 84628054252200188107210772) (lf 15704342618) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12282290327) (lf 53332287332377) (lf 3359023)) (node (lf 6509830161) (lf 1441184869865881632) (lf 123709890961617) (lf 3342691))) (node (node (node (lf 2885902347) (lf 15369175064) (lf 2885902347) (lf 2885902347)) (lf 129205167022219) (lf 15906611405) (lf 139104127639725)) (node (node (lf 10403094675) (lf 123157516910646) (lf 10403094675) (lf 10403094675)) (lf 32439284441139) (lf 118211795902611) (lf 139104597409980)) (node (node (lf 50031738724379) (lf 16913309820) (lf 50031738724379) (lf 50031738724379)) (lf 101717040857256) (lf 52233044189211) (lf 3359035)) (node (lf 1482921) (lf 56630687899719) (lf 1876195) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 15369207836) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 114363102478478) (lf 132507057856721)) (node (node (lf 117108525703317) (lf 131953878499386) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 14564368533) (lf 3449251)) (node (lf 51129505521685) (lf 103366643826842) (lf 68725718605853) (lf 3227973)) (node (lf 88859811120682653817520134) (lf 1035941177416278150) (lf 15504007335) (lf 3424633)))) (node (node (node (node (lf 2617434119) (lf 85771570872336) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 1663051) (lf 58830516477995)) (node (node (lf 113811198697611) (lf 1335397) (lf 113811198697611) (lf 113811198697611)) (lf 96768768688294) (lf 123709085573325) (lf 958517)) (node (node (lf 118207768879239) (lf 14362034262) (lf 118207768879239) (lf 118207768879239)) (lf 1499191) (lf 972895731106496662) (lf 3178789)) (node (lf 1261710) (lf 139100905971869) (lf 6376087639) (lf 3359067))) (node (node (node (lf 84122371432583) (lf 85772107743256) (lf 84122371432583) (lf 84122371432583)) (lf 58827831861259) (lf 5167996941) (lf 68726792478765)) (node (node (lf 936828446616682632) (lf 123156980039726) (lf 936828446616682632) (lf 936828446616682632)) (lf 91882494582086001678942224) (lf 8265082710607389065360) (lf 206715971502168)) (node (node (lf 119309428007063) (lf 15369764960) (lf 119309428007063) (lf 119309428007063)) (lf 3825655849) (lf 123709622509781) (lf 3506479)) (node (lf 417827) (lf 811075) (lf 15101264080) (lf 3178857))) (node (node (node (lf 10403029131) (lf 138548666662936) (lf 10403029131) (lf 10403029131)) (lf 3288703019) (lf 44535523139655) (lf 8855504637150434525356)) (node (node (lf 12013756563) (lf 128655075131446) (lf 12013756563) (lf 12013756563)) (lf 3557187603) (lf 5973385299) (lf 1139544861982818492)) (node (node (lf 10537361555) (lf 131957099724906) (lf 10537361555) (lf 10537361555)) (lf 1531963) (lf 12765570287955625000986) (lf 3522875)) (node (lf 1876149) (lf 56630687883271) (lf 1892455) (lf 3457393))) (node (node (node (lf 25839664226315) (lf 138548935098396) (lf 25839664226315) (lf 25839664226315)) (lf 12684992653) (lf 53331750412365) (lf 132506990739664)) (node (node (lf 30238247673875) (lf 737347) (lf 30238247673875) (lf 30238247673875)) (lf 4094107701) (lf 9003002018649834406036) (lf 3383707)) (node (lf 85837127663781805736280076) (lf 4094124085) (lf 53332555702301) (lf 3162439)) (node (lf 100616656707719) (lf 5973286983) (lf 1908841) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x259641982b3117d 0x20924b3c5d30c95 0x11824b4c2bd0562 0x179a4b5c48b0b3a) (w 0x17a24b6c3b9077e 0xf3a4b7c1bb0382 0x103423b4971882a 0x25a433a497388f6)) (q (w 0x1ee640887b892eb 0x25024bbc7f90e75 0x20443b249798c02 0x251429e885c92f7) (w 0x1dbe37e876e92fb 0x1fda4bfc15106ed 0x260e3b489818ff2 0x1f724c2c3b50d82))) (q (q (w 0xed24c3c7f70ff2 0x151c1e74989857a 0x263640887369317 0x263e3fb87f90f55) (w 0x1afa4c8c6c30b6a 0x203c37049938c02 0x20443f949958dfe 0x1bdc3fb86c2932f)) (q (w 0x266e40887a69333 0x1e9c4cec811101d 0x26862da899f8dc2 0x1d5a4d1c7b90fe5) (w 0x127441b49a59022 0x1be43de49a792b6 0x1fca4d5c5ed1353 0x26b6370899d933a)))) (q (q (q (w 0x1cda4d7c7f30d81 0x265c3a549b192f6 0x26ce2248970932f 0x20443ec49b588f2) (w 0x19d44dcc80f136f 0x12a41e749bb8dc2 0x10bc1e744a38946 0x12a63f887d0885f)) (q (w 0x1dda4dec64b0e46 0x12a61e0864b0952 0xa92325c7af0e15 0x7b4146470b84a6) (w 0x27064c687d8937f 0x21f24e1c2b10769 0x1b824e2c9390ada 0x1bf440d49c79032))) (q (q (w 0xe0c43e49c98dc2 0x27361e884789397 0xa8a4e7c1170341 0x166c48f49d1814e) (w 0x167c49749d38b32 0x274e4e989d59242 0x25d24dac9b508f5 0x8ec14749758c02)) (q (w 0x276635e867493af 0x1e9c3ec83b50b6a 0x12b423c49db8eca 0x277e09681a293bb) (w 0xeba4f0c343064d 0xa344d889e3870a 0x19c24f3c2b113cb 0xf3a156c2ad0c16))))) (q (q (q (q (w 0x27a620683f70942 0x27ae15080670c65 0x1b5a4bfc37d12fd 0x1d924f6c27304ee) (w 0x193c33f49ef934a 0x27ce327862c93e3 0x1ea24fac54b0b7d 0x16fa3d4c805100e)) (q (w 0x46c0ce49f78956 0x27ee08d81a093f3 0x234a4fec9f91175 0x27fe0ce81190236) (w 0x4a500c0a7033d 0x281604d8a039126 0x281e2a2811b028d 0x282645980a711a1))) (q (q (w 0x221c505c09b0025 0x282c4654a0d9166 0x1bfc4014a0b9162 0x1eb63d787ac941f) (w 0x1f843c54a118eda 0x284e25b85be8f17 0x1d3a3c6c7af0f19 0x201c3b34a158dee)) (q (w 0x28661d98a17900a 0x1e9c3cfc8110f3d 0x1d7637d875c9437 0x1e8a50ec8070eb1) (w 0x225c009475d8eba 0x28864fc89d2943f 0x24b2511c79f1005 0x4a512c93b0b3e)))) (q (q (q (w 0x226c0094a279162 0x222e44580129453 0x1df2515c15f02c2 0x28b639483c10de6) (w 0x16242c284a5079d 0x11c2517c5bb0b7e 0x20543704a3187de 0x162424f85bc902b)) (q (w 0x28bc2a58549079e 0x27264e487549467 0x28d62c48585079d 0x243a4c5c5411315) (w 0x247a51bc8bd014e 0x243251cc5a10b46 0x16844928a3b9466 0x2744874a3d8b3e))) (q (q (w 0x1be439e4a3f943e 0x290e3b582911483 0x2916514809d1221 0x224c486809d0025) (w 0x2482523ca450b36 0x46c523859d0b46 0x291e0cf819d0222 0x22fa524c98d1005)) (q (w 0xf3a525c911014e 0x167c46a4a4d893e 0x167c4994a4f91a6 0x22840094a51924a) (w 0x24ca529c3cf1143 0x24ea52ac93f0b32 0x1d2a52bc9470b32 0x260c3614a599022)))))) (q (q (q (q (q (w 0x297652c876494b7 0x1bec3a94a5f8656 0x176c2ee86d48df7 0x1e663fc87988ea7) (w 0x1fcc3cac8110f29 0x221e443801294c3 0x1cf4531c7e1102d 0x2996148873d8dc2)) (q (w 0x234a3a0c6fd0e81 0x14ac4694a678686 0x201c4024a6991ae 0x29b61a188d694d7) (w 0x5ac537c09d033d 0x29ce05382a094e3 0x78253ac16b0025 0xf0253bc9251126))) (q (q (w 0x177436b4a798ee6 0x22c40f04a7b8bb6 0xcdc15248b192ae 0x734379872894fb) (w 0xf04180877d0de7 0x1bd43f386948e53 0x2a0604d819e94ff 0x5a4541c1110339)) (q (w 0x224e4498a74950b 0x287a53aca110765 0xa7a543c16b02d2 0x26c0d14a8984a6) (w 0x5ac0b480129517 0x2a3e1298632951b 0x732548c0a70345 0x28743a649bd937a)))) (q (q (q (w 0xda254ac3691527 0x20443c34a9785c6 0x2a6e25b8a349533 0x1e5c3d0c8070f41) (w 0x238c54d88e0953b 0x25dc3a74a9b91b6 0x2a7e3078a3492ef 0x16f4238844b079d)) (q (w 0xa92551c49f1543 0x133c49a4aa58406 0xe141c1887e954f 0xecc4bd880e9553) (w 0x2aae1c8897b8dc2 0x2ab6479838310f1 0x2abe43283911195 0x2ac643d839112c1))) (q (q (w 0x4a559c6010bd5 0x60c07d4ab59106 0x4a55bc0d709f6 0x17144a1488f911e) (w 0x2aee18680fa9573 0x2af604f82510541 0x8224f4c9e90d09 0x105c30942098386)) (q (w 0x206255fc6830d02 0xf342a648198f5e 0x106c3424ac1878e 0x1be43ef4ac3882a) (w 0x2b1e29588ba958b 0x21cc4a38577125d 0x176c22986629593 0xf141e484c29597))))) (q (q (q (q (w 0x1fdc34d86c2959b 0x1f1a3eec7dd0dee 0x261c36247c79022 0xfcc23c47f78cde) (w 0x1bfc3ab836a959f 0xd740eb835895a3 0x7540ed835a86b3 0xd7615783b486b7)) (q (w 0xed2569c61b0d9d 0x1fa2521c2af1486 0x9dc3304ad58ff2 0x1a14340829f08a6) (w 0x78c0f68945117e 0x1b0419385ff12f2 0x1bfc37a87f30e9a 0x24fc34987e50fce))) (q (q (w 0x1a6c4a189410b8a 0x112421a4ad7928e 0x2b6e23c847b15b3 0x11e2408c8110fc9) (w 0x76c1ab4add87e2 0x1a6c3684adf83aa 0x2b8e004816c95c3 0x285e3688a170761)) (q (w 0x2b9646a81ed1269 0x11bc573c98b0a3d 0x1f9c403874c95d3 0x1b4450787e495d7) (w 0xb8c1c38693141f 0x2bbe2cc8a3e95db 0x1b12578c15f0339 0x26943f94af38fe6)))) (q (q (q (w 0x16742cc890e95eb 0x2be6092801295ef 0x176c3304afb8256 0x18e430087f695fb) (w 0xc2418883768fef 0x2c0653587f495ff 0x2a1a581c6c10d9a 0x2c160d0819f0256)) (q (w 0x1f9434982e311d6 0x14f436187f30dfe 0x2c263b283b0960f 0x2c2e1d889ef06d1) (w 0x6dc5214b0d85c6 0xa4c4bb8326961f 0x96a588c2e30476 0x2a341bb837b04e6))) (q (q (w 0x24ba589c09d0146 0x2c5e4888b158b42 0x1b8a58cc89b1626 0x1438f8b1b8ffe) (w 0x8d411e8b1d839a 0x2c4458c88ec846b 0x2c6616a828500fa 0xf0429b869d0d85)) (q (w 0x43c11e86270846 0x1dcc3738711000a 0x1e0c37286e90dda 0x841f0877f0f02) (w 0x17b42e883b90802 0x1d3c3dd832b0bd2 0x1bd437b87f30f92 0x1cdc39c873b0dfe))))))) (q (q (q (q (q (q (w 0x108e2e2859b0b3a 0x1ba647380971051 0x1bb6543808f1061 0x16742cc86e906f6) (w 0x2c7e2cc88ea8f07 0xa4c1178b0f0f05 0x1f458882e50846 0x108e58c82d5037e)) (q (w 0xb8c48c8b1311e9 0x108c4a188a90b3a 0x1b0a211c2d5050a 0x177c56b47838a7a) (w 0x1bdc39d8291054e 0x1f421183270e9e 0x2c3e235868495af 0x1b9438f869f0399))) (q (q (w 0x138c10a84d50f22 0x1a4c2f483bd0baa 0xbcc06485c50d2e 0xdec1bc81c70616) (w 0xc7c48780a3150e 0x1ef43a686f50fce 0x8bc0de87510df2 0x16742cc829104be)) (q (w 0x1cec1498ad70b36 0x108c193874f0dee 0x166449b4b1180fa 0x8ec5888b1e9633) (w 0x1bdc39d82931632 0x1f421183270e9e 0x201c3f3442395ae 0x292e58a8a4a95af)))) (q (q (q (w 0x292c2cc859d146d 0xca2211c4231497 0x292a575c69315d6 0xca2211c42303da) (w 0x1fcc3a686c30a0e 0x1f943f386ff0dea 0xca44cb86c28a0f 0x141c34a85090a06)) (q (w 0x250435789d48a07 0x1abc49a45078846 0x108c28389d30b32 0x141e34d892c8847) (w 0x108c284c6b311a9 0x274a3f3c9d30b32 0x108c3f388d70d66 0x1f9e1788b128847))) (q (q (w 0x265e523834710a5 0x108c4e986b314d9 0x291e20e804a93ab 0xeca211c3430845) (w 0xce24d8c28f1362 0x274a588c1e305aa 0x166421185098a12 0x1b8c002442393aa)) (q (w 0x10341fc46e38dca 0x20264cc88088dcb 0x11e24ccca6b0fb5 0x1a6c34a49d58062) (w 0x2c5617183669627 0x1b9623d86e508ed 0x1ce258fc27104b9 0xa8a590c759100e))))) (q (q (q (q (w 0xca258fc2a5163e 0x7141524b2385c6 0x2c7e58f8b258386 0x22ca593c9ef06d5) (w 0x2bdc58b4b298686 0x21441a38b0695ef 0x1a6c35988d513f6 0x24dc49a85c50b32)) (q (w 0xda2583c6af0b32 0x1d6c1c286d10aae 0x1fa437f86f71006 0x155e17186930fca) (w 0xdec092830b05e5 0x58c11781a306f2 0x226c2aa8ac90c4e 0x171434d855711da))) (q (q (w 0x24bc35789411286 0x295c58386b311ae 0x2baa2aac42313a6 0x68c07e812b132e) (w 0x10d23adc6b311ae 0xfc423d84790942 0x25143ad8a8d02d6 0x1f2c2aa86cd0c72)) (q (w 0x1fa437f86f71006 0x23b444d86930fca 0x250c2e2869b0aae 0x235c49786af1282) (w 0x295c57b8b070d66 0x2b6a2aac42313a6 0x1d6e546816b07e2 0x49423d806d1451)))) (q (q (q (w 0x68c1bd851d0256 0x23b42aa82d50eb6 0x24bc2e2869b0aae 0x226c4a188d71282) (w 0x108c52b8af7160e 0x108e4e986af0d66 0xdb22aac4a7079d 0x7b4149455785c6)) (q (w 0x1bf637e875e8eb7 0x1d7e2c083870da1 0x287c3e5c12b0341 0x1a6c3af887102be) (w 0x200c2cc89d314ae 0x1d5e03487570dfe 0x21423f4c341109d 0x274c08d8997868e))) (q (q (w 0x1d5c0d180fd0652 0x1bd43a682e30b32 0x1d6c49a47578eb2 0x1abc56dc07d146e) (w 0x1ce4117859d0b32 0x1d5e3ab87590dea 0x274a3c1c3470f05 0x28c57c47578eae)) (q (w 0x2bdc0cf819d00ca 0x155c0a889d3038a 0x2c123abc22f0eae 0x2be62cc8a870146) (w 0x2b6c19580fd0345 0x1fcc37f87370e96 0x288442883470f06 0x94c45e81ed15f2)))))) (q (q (q (q (q (w 0x2bdc49a88eb0d36 0x1d5c4e986af14ae 0x8bc2ce85990846 0x17b239bc5990a12) (w 0x175c2e4475783da 0x26944014a218392 0x2ba44fd4adb86d2 0x1a543c184c510a2)) (q (w 0x1bfc37a87e50fea 0xb8c34d8803100a 0x1f962cc8af911d6 0x287c574c0a30341) (w 0x1f943af887102be 0x2bec34d8af911d6 0x2bec0ce8599112e 0x18bc31a844d0862))) (q (q (w 0x225c28486af0b92 0x274c52a8a5715ee 0x1cde21185990e6e 0x2bec522843108f5) (w 0x226c28e812b024a 0x1ac31a475f88ba 0x2b6c36847e580d2 0x57c5648873070e)) (q (w 0x2a3447682e31452 0x295e0a889471136 0x1cdc211875f0341 0x295c05189d315ee) (w 0x1a6c3af819d0fca 0x1acc35788d71442 0x251c21189d315ee 0x19c31a44238e6e)))) (q (q (q (w 0x1a6c281473780ca 0xed252bc2e30a07 0x18043624adb8686 0x2c16327862e95f3) (w 0xa4c4b2822f128a 0x1d3c37b873b0522 0x108c45f81ed064e 0x1e1e4db878692cb)) (q (w 0x6724dbc6f90ed5 0x2c1e57b89d30ebe 0x180415386851271 0x1cec36282910bfe) (w 0x1d3c37f86f70fe6 0x2bec0ce4b178e96 0x10c45838599112e 0xa92583c9d315ee))) (q (q (w 0x2c2a595c1e3045e 0x1d642ab4b0b8706 0x2cb612982a08eb3 0xed43efc9b70fbd) (w 0x2a3417188ec936f 0x29c04b80a312ca 0x235c51081a100fa 0x2bec35789410d66)) (q (w 0x274c583806b1136 0x274c3598a6d15ee 0x38457388509137 0x29542848a1f068e) (w 0x274c21680a308de 0x226c2cc8b0700d6 0x274c57d81a115ee 0x2c5a4b2cb0700d6))))) (q (q (q (q (w 0xb8c28f83270a42 0x287c0f688eb01c2 0x142449a8a37150e 0x1abc051846b08de) (w 0x2bec0d0807d12ca 0x226c2cc859d112e 0x2bdc4e98b0700d6 0x1a641be86d888df)) (q (w 0x226e32786d4912f 0x1a5a4b2c2e31615 0x1ac42e44ae785c6 0x2c5e0e485c8960f) (w 0x28c0538a8704b1 0x7140348afb0342 0x67404e8afa965f 0x16640e28b2f033e))) (q (q (w 0x18b432b863515ee 0x29544e986af162e 0x962597c42308de 0x1a405180a7151a) (w 0x1d7c598c19d0342 0x18d40e28af7165e 0x1abc58b862d0cae 0x108c2378a5513a6)) (q (w 0x1d7e0e28b3088df 0x1b6258bc4f50d59 0xd9a597c5650d32 0x1f843e64b319526) (w 0x1f8610d82a08f9b 0xa9410d802f0415 0xc3c3564b338542 0x2c7c03482a4966b)))) (q (q (q (w 0x2ce628e81a0966f 0x1b6c36a83190d59 0x10d41e4844b089a 0x1ac237842314aa) (w 0x235c2cc85088847 0x108e211819e8a13 0x2bda3e4c8070f91 0x108e59c842308f6)) (q (w 0x1b6a52ac4a708f1 0x108c4e94b398c6e 0x2cee37e83668847 0xa3a59ec60f0cfd) (w 0x78c2fe49c19382 0x25042cc8934967f 0x2d0e092819c9683 0x2a1c4754b4593a6))) (q (q (w 0x2d1e0048599168a 0x2d1c4768a8d0339 0x274c09280110012 0x28c5778a44951b) (w 0x108c577caf708ba 0x2bde11d8a8d951a 0x11bc57b8b191285 0x2bde31b867e88df)) (q (w 0x1d6258cc2a70d09 0x14243ad87390dea 0x1f45a281511682 0x274c35786b30846) (w 0x1b6a237ca8d08de 0x11bc577450989f2 0x1ffc3c8446f8846 0xf0426a87730deb)))))))) (q (q (q (q (q (q (q (w 0x108c2378a4a8e73 0x11be34d891c8847 0x2ad23acc4ab0b71 0x273a3adc0a3014e) (w 0x104411647918146 0xabc41d422d8826 0xa1415889cf9192 0x273e4b489ce93a7)) (q (w 0x68a525c6390da5 0x19ca546c0a3005e 0x1fe43dd4aef8c72 0x2d06096819c8f77) (w 0x11da5a2c4f3079d 0x76c1694b47814e 0x2d2e27685ba9693 0xa342f4861b0ce1))) (q (q (w 0x1a0c11286128c37 0x13d41e74b4d8cfe 0x2d4627a85ba969f 0xf3a5a9c06b0869) (w 0xa325aac53f0a86 0x12ac341497792ee 0x2d6620783ce96af 0x17a25adcb550b7d)) (q (w 0x14cc36149a39346 0x2a4c1944b5d8d36 0x2d7e52c87d89527 0x1f6439d87bd0c35) (w 0x1d4437f86f70df2 0x1804195874b0e9e 0x136a30dc1ed068e 0xacc30d46f789da)))) (q (q (q (w 0x1be612a82a48c37 0x293237fc7cd0c49 0x2924369473b894a 0x1d2e11d8639051e) (w 0x11ce256809708e5 0x280a3a7c0a708f5 0x4a524ca1f0b3e 0x168449948439086)) (q (w 0xb8c5494a4d922a 0x2c6c3b94a938aae 0xdc3b9c3c1000a 0x4e407580e50076) (w 0x2c7201dc1a5026e 0x4a075c2d705c2 0x168444741cf839e 0x12dc1e742d7943e))) (q (q (w 0x2c6e044819e85c3 0x2d8646a85a111a1 0x2d8e42685a110a1 0x2d962df84510b75) (w 0x2d9e1e183c90a9e 0x28e4487859f1219 0x2dae06d81a096d3 0x28b40e64b6d833e)) (q (w 0x2bd657a8af8945b 0x2dbe2de84150b75 0x23aa5b8c4f50da9 0x21ba5b9c8e90b3e) (w 0x24d25bac91f02ae 0x22f25bbc9270b3e 0x21425bcc8bb0b3e 0xfe25bdc84f0b3e))))) (q (q (q (q (w 0x167c49c422d845a 0x29d42d84b7d9256 0x2dfe24e85b494eb 0x2e061948a5d0769) (w 0x28825c1c6d91195 0x12cc2de45f98bf2 0x1b844ce86c2970b 0x16c25c3c69b133b)) (q (w 0x1e844094b89933e 0x2e36370855d1717 0x17225c7c5990ad6 0x109c3b945c98d5e) (w 0xe441d84b918842 0x296e52d83b09727 0x1a5a330c4570cc1 0x13fa5cac62706ca))) (q (q (w 0x1afa28dc51b0a32 0x18825cbc5ff0d32 0x104c0264b998c72 0xe144714b9b804e) (w 0x13442638772973b 0x152c2a483ce898f 0x2e7e2ff868489a3 0xd441da86c5054e)) (q (w 0xb8625882e09743 0x1a1433f827d0cc1 0xf3c22986308cc3 0xdd25d1c4151366) (w 0xa925d2c30f0632 0x18c23b47e18fc2 0x286c2d84ba780d6 0x89c0254a1b8abe)))) (q (q (q (w 0x2eae04b81a09753 0x1e6a5d6c0890331 0x122c33746fb8df6 0x2ec624285b4975f) (w 0x206637088190f35 0x2e225d9c8130dc1 0xe744324bb58b02 0x2ede2b5856d1196)) (q (w 0x5225c1c56b1706 0x2e225dcc84501fa 0x15945c14bbb8ad6 0x201440388129707) (w 0x204e36688058dc2 0x21123bec77d0781 0xa0c0ca4bbd8292 0x2efe40186ce8507))) (q (q (w 0x179c3708a630f79 0x21123dec8c90c02 0x27423d4a638242 0x203c4cd85ae9783) (w 0x1e6e3d7879a901f 0xdb44cdc6fd1035 0x261c3374bc38dc2 0x1dc43aa49879326)) (q (w 0x1b84194881b0eab 0x2f1e0838347178b 0x11c25e4c1b51711 0xda25e5c477005a) (w 0x11f42de4bcd870e 0x11c45e583f8979f 0x2f4e245867297a3 0x1b825eac9ad1325)))))) (q (q (q (q (q (w 0x18042f349b99372 0x1dde3bb83c097af 0x19bc4ccc9990d99 0x2f6e0db882497b3) (w 0x17025eec42d17a1 0x1dec1e04bdf88fa 0x12a613484a88ef7 0x1b825f0c98f0d7d)) (q (w 0x23c009480f901e 0x58457d81a102be 0x6dc4fe8865104a 0x220e2808883035e) (w 0x1b823d1c7af0f45 0x2f54464499b9336 0x1ef63de88c495f7 0x10ca57dcafb1189))) (q (q (w 0x2f8e317862d00da 0x298a4cdc99b06d1 0x232a531cb2906a2 0x15942b58be58daa) (w 0x1b845c5855e97cf 0x2fa627985be9717 0xf642304beb8b7a 0x2fbe23e85b497db)) (q (w 0xed25f8c0630341 0x12b44ba4bf38682 0x36455d4bf588fa 0xbd60e382f481b3) (w 0x1ab2103c1c3040d 0x7242e546ad8bba 0xbce0e382f28b97 0x97212cc1c504b1)))) (q (q (q (w 0x71412d425d838a 0x82e0e1820a84b7 0x197a355c5dd0d55 0x176430a465f8bb6) (w 0x198e2ed86628c2b 0x184a32ec5db0cb9 0x2743ad46138bb2 0x2aee2ee8b168eb7)) (q (w 0x2cd2583c1c9160d 0x7242e44b178bba 0x90e0de82428b93 0xf92306c5d10c19) (w 0x6f412243e58772 0xba60df82e8848b 0x19320f9c1bb03e5 0x174c324464d8ba6))) (q (q (w 0x13561de84d48c93 0x7da120c1bd0481 0x6ec0fa41f78376 0xf8e1dc83e283eb) (w 0x171a1f0c3b907c1 0x26c37c45c78382 0x2c965928b328df3 0x8d2599c5870b75)) (q (w 0xeec5c84235837a 0x2e462cc8bba966b 0x286a263c3bd098d 0xf0c55145998b32) (w 0x1f9e00887e69437 0x12377c6ef0009 0x1b9c00246f18de2 0x1637580048dcf))))) (q (q (q (q (w 0x732375c71f0399 0x1c8c0e6471f8e42 0x1c8e39281cc8e43 0xc1a0e6c7270399) (w 0x1d2418347258e8e 0x1c9e3ba83c0860f 0x1b821e0c7790781 0x205c37047479036)) (q (w 0x1c9640387248dc3 0xc1a38ac7f90e29 0x1ebc38b43078ff2 0x1c763d7871c8e2f) (w 0x1eca386c7710e19 0x1ffc3bf47498ffe 0x1c3e3ff870e8ee3 0x1cc2395c7ff0e55))) (q (q (w 0x200437347318ffe 0x1c7e400871e8dcf 0x12393c8010e4d 0x1fc439040058fe2) (w 0x1dd63f887768e43 0xf02391c7d70e45 0x1e9438143c18fae 0x1c1e3d287068e07)) (q (w 0x1e4a389c7a50e25 0x1e9437747778f4a 0x1de63d2877a8ddf 0x1d12380c7630e01) (w 0x1d8c37847458ec6 0x70e0e180128de3 0x4a0e9c1d30025 0x6e400941c98392)))) (q (q (q (w 0x7160e280128373 0x4a0e3c1c70025 0x227c00941d183a2 0x1dee45280128ec7) (w 0x4a3bfc8ad0025 0x22a4009479390c6 0x4e41180128f4b 0x782005c00b03c1)) (q (w 0x440f0400f801e 0x173c1df85c68023 0x171e2eb85ca83c3 0x286a2e5c4ef162d) (w 0x29c3f347af8796 0x14bc29287788f67 0x11f425989748faf 0x1fc61e884708fcf))) (q (q (w 0x1a123fcc42517d9 0x2bf413e81d50c26 0x20060ab8bcc8fff 0x19c436783a70d81) (w 0x26545628a6b0fe6 0x71a403c6e11766 0xec240bc00f0016 0x100c516481b8706)) (q (w 0x18143038a2c9047 0x227e014812e90c7 0x96a452c06904b5 0x22a61bd837704e6) (w 0x157a456c9950ec9 0x19ca4bac6d112fe 0x1f7c339497f9372 0x1b0c530850e9373))))))) (q (q (q (q (q (q (w 0x2a8e32c8b4c9437 0x1f458bc151033d 0x1e2c3d184630ac2 0x2eee21286e1138e) (w 0x11c45e6c0670869 0x9f457e4bed88f2 0x197a5fbc67f0d0a 0xdda5fcc6d90502)) (q (w 0x25a43394bfb82c6 0x1bca5fec47d095a 0x1740c64bff871e 0xed2600c161033e) (w 0xc5c07c4c03915a 0x6740c6819101aa 0x301e37887b6980b 0x96a604c58b1709))) (q (q (w 0x8543794c0b80ca 0x303e3b283b2981b 0x30461da89830d89 0x1a0c33f82a70bfe) (w 0x440058ab49827 0xd1c4ce4c15801e 0x25fe31c897e982f 0x1b4260cc4ab0b79)) (q (w 0x2fd455787db14d6 0x18e4463863717c6 0x1594464860117b2 0x1614465869b0b0e) (w 0x288446288c3079e 0xf742324bf588fa 0x30762698b349837 0x307e2d0855f0ac2)))) (q (q (q (w 0x2abe55788050da1 0x2fd425588b90b42 0x1a6c45e85870aca 0x230c1e785851196) (w 0x230c5f483ce97eb 0x288e511855e97d3 0x2aba5f4cbf517d1 0x232c34d85870aca)) (q (w 0x2abe46183cf0b0a 0x286a5fac6af16f1 0x2fd45574a1b820e 0x5a41794aaf97d2) (w 0xec25f4c37906ea 0x288c3684bf5915a 0x1b32511c38702ae 0x29ac2ae86910c32))) (q (q (w 0x29ac1c886d28c33 0x1dbc1db47db8fb6 0x1a342af43b7901a 0x2f62400c6d11002) (w 0x28843008be30c6e 0x1b42406c69b118a 0x1a6c2bb83911432 0x9dc3314a198356)) (q (w 0x298c1a88bbc9843 0x2abc2dd4a638676 0x308e31b866e977b 0x158a612c02b0385) (w 0x1b8c613c46300a2 0x40408286eb166a 0xadc15d86091172 0xebc3378bfd0a1e))))) (q (q (q (q (w 0x1e843c6879b0d3e 0x271c4ce87650fb2 0x22dc46089951766 0xd4423e84cf1102) (w 0x286e1a38a1a820b 0x286c57d86b11165 0xdf431b810497fb 0x1a6c46586d90daa)) (q (w 0x2abc26e8beb17fa 0x211427a85211192 0x14fc45d84cf0a92 0x41646183cf177a) (w 0x2ff636c837d17e9 0x232a614c3d31669 0x20940d88b8717fa 0x21141a88beb097a))) (q (q (w 0x2ef4290854909ea 0x41455788c3079e 0x2ef63278be2820b 0x1fcc1d888970d85) (w 0x2ff63ce87950ede 0x9b432487790fa5 0x30b635788c49857 0x30be38f87c10c19)) (q (w 0x682603cc0703c1 0x41445e4c31811e 0x16ec29f8b78820b 0x2abc46183cf020a) (w 0x288e2bb8a22820b 0x28b2557c0fd0341 0x672619c6450c86 0x30de0a88c3581fa)))) (q (q (q (w 0x1a025fccbf90da9 0xe144bd4c398ca6 0x15dc0ab88009877 0x30f63ef86749003) (w 0x168445e4c3f876a 0x30f41d94c419172 0x1a6434d8be4987b 0x310e5b2810497cb)) (q (w 0x1ab2622c3190db5 0xb541bb43198632 0x4ec0c64c4782a2 0x35c07c4c49833a) (w 0x3122625c1950322 0x26b435f4c4982c6 0x1a6c328867f0bfe 0x143c1918694935b))) (q (q (w 0x2e1c459879915aa 0x1a6c57d86b1102a 0x313e2128b8c989b 0x26b42de88c70aca) (w 0x4142678c4d0962 0x211460b88b2935b 0x26b445d85450d66 0x26b645c869b0a42)) (q (w 0xc6636a83190db5 0x232c2c485bd08a6 0x22f408283c9135a 0x112c31649ad9886) (w 0x1884131864c982f 0x230c60a4c438c4e 0x15945db86da982b 0x313606586f0976f)))))) (q (q (q (q (q (w 0x1094312856300ae 0x2cd461386f098a3 0x15a4628877c984f 0x143c2ae83d307b6) (w 0x1e643d087c90a1a 0x137421288151766 0x196432783cf118e 0x22dc46088c30c6e)) (q (w 0x2ee42874c539102 0x26743cc833b06a2 0xc645f284fd102a 0x133c629856517ce) (w 0xf925dcc8bf1172 0x118c4b583e5803a 0x97c1b54c558916 0x1b640e688b506fa))) (q (q (w 0x230434c869f1706 0x1a4262bc5651102 0x156c0f08c570ab2 0x1e043da8c55084a) (w 0x182c30487270ef2 0x230433786730c02 0x122c2b38569116e 0x205456a87470dfa)) (q (w 0x26543ec89c70f1a 0x13f4531899c98af 0x2f965f3831917ca 0x15942808c570c6e) (w 0x2f962b28be498b3 0x183262dc48b101d 0x267435f8c5d8432 0x20544c085c50d12)))) (q (q (q (w 0x1dd43e087d11886 0x109462784cb0e4e 0x309a62fcbb30f92 0x1df435888b30212) (w 0xf641e983db118a 0x22ec267850d0a1e 0x22dc460848b18b2 0x1e642b385691102)) (q (w 0x1e345d987a1102a 0x17143104c27938e 0x18dc32788c7084a 0x1abc5f288c518b3) (w 0x309c4648bb91176 0x22e445f8bb30f92 0x17fc59486c49773 0x193c5a6867f0d62))) (q (q (w 0x121423f8c5f118e 0x26043d685af08fa 0x23044618815138e 0x316c46488cb116e) (w 0x22e445f8bb917cb 0xec25dcc8cb117a 0x1b6c27e837d14c6 0x309e2b28be70632)) (q (w 0x118c23085c507c9 0x193c46384250c42 0x309c31b8c571192 0x271c3b787c90f1a) (w 0x1c9c3c087471766 0x23042b485a90b4e 0x14ac29c8ac7116e 0x16441e74c618a6a))))) (q (q (q (q (w 0x318e36d858f8b1e 0xdf4531831b0dad 0xb2c60a83b3076a 0x1a0c41282a7059a) (w 0x298e2d9847d091a 0x122c632c8830b65 0x1f460d8c1e98cf 0x16b44fe89fb02a2)) (q (w 0x319c4648c5914c6 0x1e343d686af118a 0x271c3b787a10f92 0x220446087471766) (w 0x14d429585391172 0x22e4630853d108a 0x19ba60dcac7117a 0x188462a896b0bc2))) (q (q (w 0x26543e4878d0fb2 0x2ee22f0cbb3138e 0x2ee646588bf1836 0x203a60dc6f30fa9) (w 0x22fc464848b0a42 0x307e57388b4901f 0x1ed45c188b303c2 0x1df427a86b118a2)) (q (w 0x15341ed88c50ef2 0x143428786010c12 0x315c3378501099e 0x148444088b71182) (w 0x22fc2b385690916 0x2b544e387a30f36 0x2b145d987c9102a 0x315e45c88c90dc2)))) (q (q (q (w 0x18dc5f384f50631 0x203c2b288bf18ae 0x2f92407c8cb1172 0xe7c36b4be58a42) (w 0x1afc0d7869910ca 0xb3416585ff182a 0x123441286830cfe 0x1eb44c085af08fa)) (q (w 0x232c4e388151712 0x2dc62798b7097cf 0x2ee445c8be5117d 0x31646164be5917a) (w 0x22ec2678c52985b 0x314e5d987c9185a 0x314c62bcb710631 0x203c5f285650a42))) (q (q (w 0x22f445c88bf1772 0x2e542b1480f9196 0x11843c083e49773 0x14e42d3872708c6) (w 0x121423f8c5e87cb 0x84c3604be58b5e 0x782629c60b0cea 0xbfc34986c10c02)) (q (w 0x1ed462981cd05f6 0x1b4432286430ef2 0x2b1429c85350d9a 0x316c56a898114d6) (w 0x1a6c40a8bb30dc2 0x18e43664c538916 0x15ac34d8c5318bf 0x2112629cbb314d6))))))))) (q (q (q (q (q (q (q (q (w 0x15641f24c699106 0xd2c348899d099e 0x1ed40e681e10d3e 0x182c30482b70ef2) (w 0x122c33786730c02 0x205456a89c70f1a 0x159c2b486e1158a 0x169422e880e98d7)) (q (w 0x230445b888118a6 0x271c3d68c6698db 0x316c563853d108a 0x314c63088ca98b7) (w 0x316c46088b71102 0x18dc6354c618a42 0x159463683c50632 0x220462988cb18b6))) (q (q (w 0x732629c8c1116e 0x19d434f8c67841e 0x18042e289930bd2 0x122c2f08c550c7a) (w 0x2b1440a89810f76 0x14462645e18dc2 0x1784267850f0ac6 0x10944b58463003a)) (q (w 0x1df43c08c6118a6 0x15a42b387270ef2 0x1e8c63683fb18b6 0x122c4e3878d0f36) (w 0x178644088b71182 0x14f44228883158d 0x298e3278a6292d7 0x1b34368826d0c91)))) (q (q (q (w 0x298c465869b189b 0x16cc23f87750fa2 0x232445b88c112d6 0x2ecc53587470ede) (w 0x14d429c8ac70a42 0x1f44324496b918e 0x27f60a889fc8c93 0x1582531c6af1699)) (q (w 0x21144b5842513fa 0x1e8c2f0852b0a7a 0x2f9a4b5c9c70f5a 0x2bda4fec8cb0c9e) (w 0x1a6c35f86cd0bfe 0x29ac40a898113fa 0x1eb42d7847d1766 0x18fc0e649fd938e))) (q (q (w 0x1b3436882ff0432 0x1a6c5c387790d7e 0x231c6278be50996 0x16bc242847f13fa) (w 0x1eb44c08a6b12d6 0x23044e388151766 0x17844648881116e 0x27f60da8c6892d7)) (q (w 0x3164463842507c9 0x15a445b88c10c9e 0x14ac2b588cb0ace 0x15ac61388ca87cb) (w 0xf942d48ac70a42 0x2ecc3c6876f0f92 0x23244b589c70e8e 0x30b446543e58bc2))))) (q (q (q (q (w 0x203c1e2831895ef 0x232c2d2845d101f 0x31444634af795ee 0x220445b86370c9e) (w 0xf6c1e9877d101e 0x22ec267850f0a1a 0x1e6c3d187c915ee 0x22dc46089c71766)) (q (w 0x15a42b285a508ba 0x25ac2b588cb0ace 0xf4e1f285e11192 0xf96208840d0cfd) (w 0x178634184170d01 0xf6c289801908cd 0x110421d8460901f 0x2bde1a781cc92d7))) (q (q (w 0x1f0435f8c5d0d85 0x34c26a47c18e4e 0x7825f2c6930d22 0xf4c45e4be78f6a) (w 0x19d422384a887a7 0x1882254c6010cde 0x16c2613c4470876 0x28442d847a98f52)) (q (w 0x1f4c6264c2d8762 0x1a6c62f4c4d8ef2 0xdec1cd825a98a3 0x315623e867e98a7) (w 0xde462cc30b05e5 0x27c262ec37b18b7 0xed262fc4150836 0x59c1bc4c618eca)))) (q (q (q (w 0x45455a4c6984ae 0x11744d64115823e 0x16f208fc3d3117e 0x2dbc08f4c6b85c2) (w 0x1b42636c3d3117e 0x29ac34a855f06c6 0x20545d98ad50f42 0x22f42678c6d0aca)) (q (w 0x22d4465869b1176 0x31c61ec850c98df 0xb545b7856512e9 0x47c45e84cf0d2a) (w 0x31bc45d83d3117e 0x29ac3d0881515aa 0x25d6465869b1766 0x18d4316824f0cc5))) (q (q (w 0x1204321866e98df 0x31ac29f85ba98e7 0x26b42a18a1298eb 0x22fc4ba845d18ef) (w 0x183c5fb4c7987a6 0x7843484c7b8786 0x16fc23e880c98fb 0x159462888c70d5e)) (q (w 0x47c1e1854318da 0x31e44648bb314d6 0x22fc4ba88cb08ba 0x2dbc4d6411f87a6) (w 0x25d61ed8b34901b 0x3f428785150a4a 0x15740a88153033a 0x2ecc3cc87a10abe)))))) (q (q (q (q (q (w 0x220446084cf102a 0x308c5f149ad87f6 0x1b845dd8ac5118e 0x2314510847d0c02) (w 0x31dc35785bf1192 0x22f44d688bb0a86 0x28d42c4858d10ca 0x1174461880d0aca)) (q (w 0x47e1e988bf023e 0x5340a780d501f5 0x267444b83b087a7 0x18d422b8c20901b) (w 0x1ccc12148978c5a 0x267c2d949ad8e42 0x308603e819e9777 0x25c2611c6510c59))) (q (q (w 0x19fa4b8c4f308a2 0xe141d84c6d8ca2 0x31e61c283b298ef 0x31fe32b839b0db5) (w 0x320637587310481 0x320e40a8ad50d21 0x321632b83a10db5 0x321e1e283c90209)) (q (w 0x30561cf83a11829 0x2ee411f84d30de1 0x159c5db877d116a 0x220445b88c10ad2) (w 0x322631086370c4e 0x219260ec4cb1839 0x32162b2856d190a 0x31c2645c1510339)))) (q (q (q (w 0xb846364c71899e 0x323640c8c7098db 0x15b436c8c1510c9 0xa0436c4c8f8aca) (w 0x324e31b86d69923 0x200264ac65b0dad 0x25c0cf4801870e 0x157a64cc151192f)) (q (w 0x1e6c3d1850f186e 0x327632883ce9937 0x327e238840f17a1 0x326e2678c9b138d) (w 0x962650c42d079d 0x4945784ca384ee 0xafc38f8742994b 0x24c0468ab4857f))) (q (q (w 0x143401083e28e87 0x195418c4ca78a1e 0x19423b4ca9879e 0x308e2168c229957) (w 0x2b1c45d8c9b1179 0x263e4c785b0958f 0x326e3c084910e4d 0x18f4338825f0c45)) (q (w 0x17a43bc8211039a 0x124434e869f0d8a 0x232457d8601092e 0x171444088b71182) (w 0x1eec4ca87f30fb2 0x23145d987c9102a 0x32be3938780995b 0x326e2d98c9b07c1))))) (q (q (q (q (w 0x1652658c9fd1711 0x32c445f4cb3878a 0xadc15d86f2996b 0x12443be83b5196f) (w 0x220445b88c10b66 0x220c59486c10d3e 0x26543b287a70fe6 0x211429a85390d66)) (q (w 0x231446486010a7a 0x110c6324cb98d5e 0x1e9c40186cd189a 0x265433288b71182) (w 0x313646586170d36 0x11a61f3846914c5 0x11a428f84c51719 0x22f420f8431022a))) (q (q (w 0x1484626864f0c5a 0x14f442285350a72 0x172445f8cb51972 0x45608f88b91186) (w 0x17a401188831935 0x230446487bd0c02 0x1714280811f116e 0x20543dd89950f4e)) (q (w 0x14f442285350a72 0x11a635788c51962 0x298e30381e90bd1 0xc862f483210d81) (w 0x11f434282a70769 0x17fc35e88830b66 0x1e9c3b286930642 0x11a429e88450fe6)))) (q (q (q (w 0x205456a8cb10f76 0x1abc46285c5132a 0x2092190c6b31166 0x11ec257807d0162) (w 0x10e421f825f08e2 0xf43108623083e 0x1c9c38f87010c82 0x8c1f087810f0a)) (q (w 0x1adc2f385e907a2 0x11a453183210d3e 0x32c429c85350a7a 0x2ecc38487bb0f92) (w 0x231c2e28995102a 0x1abc45988c5022a 0x22dc46085010d66 0x22fc08f88b91102))) (q (q (w 0x2d12058c8bf158e 0x10c423b41158896 0x10fe3a18ab50643 0x1552234c44d0cfd) (w 0xf0c5ee45558942 0x317c5b883ce8c83 0x2f3423c47858c9e 0x1532441c3ef1462)) (q (w 0x67a2a6c3c30792 0x2b1e23d8ab580d6 0x2fda3ffc44d0ffd 0x1ffc5a6446988d2) (w 0x2d1629585b48fff 0x1f025e6c4050bcd 0x1fcc2da86bf080a 0x8fc31347c18f4e))))))) (q (q (q (q (q (q (w 0x232c2b588bc97bb 0x22ea626c8bf0162 0x1d0c56e4c658d5e 0x145c27f443f887e) (w 0x135c0788afb0d32 0x11e421683e7079e 0x230c21f809708ee 0x2c42b688650aca)) (q (w 0x16d423e811f1172 0x26543d38b7f104a 0x22fa21fc8bf1192 0x10fc46344ff995a) (w 0x26543d385b509fe 0x96221fc8bb117e 0x2edc316862f0862 0x1bc227fc64f190a))) (q (q (w 0x179c3ea84d30046 0x19345dc823f0bd2 0x19fc13188b50bfe 0x19643108627176e) (w 0x22dc2388bed083e 0x22f42b486c71102 0x1d0e46385c50cca 0xb5428d815f01c5)) (q (w 0x1a5c26b80f10d32 0x156423b875b0d22 0x196431083cf083e 0x179c2ff867f0c6e) (w 0x11f43a183d107ce 0x1f2456b87bb0b6a 0x2ecc40a87a70f46 0x231c2e28995138e)))) (q (q (q (w 0x2314510843f09fe 0x219445d88c318ca 0x313445f88bd0ada 0x47c45c80b10aca) (w 0x169c29c84a881e3 0x13fc46489950fb2 0x185c35788c51442 0x159c36388b71182)) (q (w 0x22e405888bf117a 0x17143de43e7823e 0x18042f4443f918a 0x29e43b883e10046) (w 0x2304464843f07fe 0x2c42b38569116e 0x1eec2e2811f117e 0x22ca21fc8c5102a))) (q (q (w 0x13142778b83183e 0x211408d851f0d66 0x128425383cf0a7a 0x148445e88c30e86) (w 0x310a262c8c70b8a 0x1f4c35b86910ab2 0xf442f384070ef2 0x1eec21f8665098a)) (q (w 0x20543d187c915ae 0x23142e289c71766 0x3c41f388c70d5e 0x22e445b88c11176) (w 0x15a462686c7023e 0x22fc05888bd0ace 0x158c64c896881e3 0x1e9c3b7879f0766))))) (q (q (q (q (w 0x1fcc35f43e78f62 0x1dc440c8ca6887f 0x47c45b88c114f2 0x125c2da44c5899e) (w 0x1b641be83e7098a 0x15a42b2811f1172 0x133c45f80b10ace 0x2f842da43e7989a)) (q (w 0x1a6426284970c12 0x15a4238841f07ce 0x3c445f80b10ace 0x177c08f88b9117a) (w 0x1dc465343e79192 0x1ac459444c594f2 0x131430484ef8d8a 0x15a42b385df0f2a))) (q (q (w 0x230445b811f0162 0x3c426787a71192 0x16d43d58981117a 0xf9e45f83e708fa) (w 0x143228dc37d0765 0x133c1f383d11032 0x146a1f3c8bd01e2 0x1fbc340876f054e)) (q (w 0x1a6460a86910c22 0x193c44d85c30db6 0x21942b283e709fe 0x133c45f80b10ada) (w 0x47c45c88bd01e2 0x25c23c43e7989a 0x11f441283d10ab3 0x1e6c2da8b7f0a1a)))) (q (q (q (w 0x23244ca89c70f4e 0x22e41f38a2109fe 0x22fc0588c4d023e 0xf9e45e80f1099e) (w 0x1e6c2da84970989 0x23244ca89c70f4e 0x13fe08f88b71182 0xc623a1c09708ed)) (q (w 0x2c623dec3c90cb2 0x1b64647851b0c22 0x1e543b787c10d32 0x2fb41e8850d0f3a) (w 0x159445b88c10f7a 0x159c2ef84ff0cca 0x133c1f380b10ad2 0x22fc62680f1117a))) (q (q (w 0x13ba27fc11f1172 0x260428684c50802 0x16d43d387ab0f2a 0x177c45b88c108fa) (w 0x159c2b4811f09fe 0x3c426788bf0162 0x10ac37844c5917a 0xf5c066877d1912)) (q (w 0x143c28686970042 0x1e6c3d187c915ae 0x23142e289c71766 0x23041f388c7098a) (w 0x15a46268881116e 0x133c45f80b10ace 0x3c429588bd01e2 0x11f44d040f1917e)))))) (q (q (q (q (q (w 0xf9e1a586f287af 0xed2262c3c90cbd 0x1d942da86c50cda 0x20544ca87ad1302) (w 0xfac23c44ef938e 0x146e267850e89ff 0x2aba336c15f0335 0x22ec267850f012e)) (q (w 0x133c286479d93fa 0x2c42d4879c8f57 0x47c45c88bf01e2 0x2f6c45e89c70f36) (w 0x2bea058c8bf01e2 0x1a6c52d40f18d36 0x321c39d85bc8f3b 0x230c08f88b90162))) (q (q (w 0x2096091819c8f83 0x22cc34d84cf1435 0x22f43ad815f104a 0x134442285211196) (w 0x103c23c8b551176 0x1f042c581050b7e 0x22e40588c870e76 0x1eaa3adc8c3023e)) (q (w 0x2d3407848659032 0x2c4643873b07de 0x1484461811f1172 0x3c443288ba81e3) (w 0xf0c3d7845707a2 0x16fc2de85210b2e 0x22e40588c870e76 0x232c45e88c3023e)))) (q (q (q (w 0x1d741b540f18eb6 0x1d7651a85bc8eb7 0x2e323d7ca351951 0x133c20f87c10aca) (w 0x150c20788bb08e2 0x22e4643873b0f5e 0x2c407888c3023e 0x1cec3ae80f08f83)) (q (w 0x47c45c88c3190e 0x103c5f640f18162 0x1f0407883c310cb 0x22e40588c870e76) (w 0x3c645e88c3023e 0xf0c2078c5f17d9 0xba43a2877c8f83 0x1cec07885be85d3))) (q (q (w 0x230c08f88b9190e 0x28d42dd40b18162 0x47e37e836a81e3 0x18523a2c1190341) (w 0x157a440c41b044a 0x29b436048b582ae 0x238c1ce88669173 0x1ca245fc56b0ada)) (q (w 0x84c133844509ce 0x221a133c17f02fa 0x8bc147444582be 0xe442c08a7489cf) (w 0x230626785988e53 0xdea462c11b108d 0x1a40e248c784a6 0x29a429e88c49197))))) (q (q (q (q (w 0x22b44f148c58b4a 0x2b761c888e293fb 0x2bee304860b1865 0xdea222c1610889) (w 0x14f45c44b1984ae 0x2dfe21288d49653 0x2e0e29e83511859 0x2e361a5838b0761)) (q (w 0x2ede15482ab0dd5 0x2ee62c58587079d 0xec25edc4430c99 0x7321a4c37f0692) (w 0xdea5f0c2a90556 0x303a60ac3790616 0x221a607c9950706 0x307e46d8011001e))) (q (q (w 0x162c2c48add10cd 0x30b634d869095bb 0x1bca621c48d104d 0x2c60f4c4d869e) (w 0x319604882a2983f 0xde2642c2c90541 0x19f41514c8784a6 0x323e16182a09913)) (q (w 0xa92644c5f51911 0x1b6264cc7e10416 0xd443614c9b8616 0x32b60b1819e9953) (w 0x153a658c0a708f1 0x2a742864cb596de 0x29c0d04cb98ac6 0x5ac0b488869977)))) (q (q (q (w 0x18bc2268432997b 0x236c60f4cbf8c6a 0x330625685bc983f 0x11dc23c844b16b1) (w 0x30c1118b9a96b3 0x10443094cc3817e 0x180460845f38be6 0x17ec1054c118562)) (q (w 0x331e10f820a998b 0xdd2664c1fd053d 0x1a0a665c37901be 0x115c5a64ccd84f2) (w 0x282404a8c42999f 0x9fc03c4a099166 0xa92621c18d031e 0x24c23c4cd183c6))) (q (q (w 0xb8c349409387e2 0x3356253847099a7 0x335e06e8029038d 0x33660ea82c3157d) (w 0x19c42f482870c45 0x336e56289a90f9a 0x2706577823b1381 0x202a66ecb99128d)) (q (w 0x112425f480b99b6 0x336e18583a4897f 0x2e022abc22f0aad 0x297c1da4b818682) (w 0x337e06e81c694bf 0x326410581d504b9 0x338664c8069163e 0x2b663a78ad908f1)))))))) (q (q (q (q (q (q (q (w 0xa92671c25118b9 0x3262672c1c50386 0x11e423b83ef00da 0x297e1a08a5e87df) (w 0x287a563c09d158d 0x20c2673c12b024a 0xac41578939095e 0x33ae171832699d3)) (q (w 0xdaa676c1b510a1 0x6ac1d94b219642 0x6c44c44cef8706 0x18d4651862c99e3) (w 0x2e061578b809947 0x33ce42781251085 0x2c7267ac1ed0ef5 0x1a4267bc1ef03ce))) (q (q (w 0x26941b44cf98b8a 0x33f6159882899f7 0x18ca67fc2e30d29 0x28843184d018c6e) (w 0xee465783e09a07 0x130e22884c2995f 0x2fca682c7410519 0x29641934bf38562)) (q (w 0xa1c1b34d078eca 0xdf44d84d09864e 0xabc63c4d0b845e 0x4a40918a029a1b) (w 0x314e62983769a1f 0xdea273c4e706f5 0x4ba685c3771a16 0x32a2688c007001a)))) (q (q (q (w 0x8e458e4ca98a66 0x2c043674b1d8462 0x34560f689409a27 0x11e21f5c3eb14a9) (w 0x29562538bf70822 0xfe25fbc1e30519 0x11f45cf4d17894e 0x6c40838a5e973f)) (q (w 0x44408b8a1e94bf 0x3dc39d85be9a33 0x346e68c84230292 0x134439d858b0b79) (w 0x346e2118d1b0a92 0xa4468ec07d0341 0xe441d98765131a 0x346468d88710356))) (q (q (w 0x297c4288a331276 0x167c5b48a510846 0x25c68c81a094bf 0x36c4ea8a1e9a3f) (w 0x12b45d58b69033e 0x108c52f8831012e 0x2e6a52fc59f16d2 0x1a1406284790456)) (q (w 0x20c45be80971a3e 0xa9c15782b119d2 0x8ae2cf8b6914be 0x2b3a52fc0d70339) (w 0x4542de4b9b8146 0x347e01781a099d3 0x348611d85c50c45 0x20c406e82af1a15))))) (q (q (q (q (w 0x28c04b8a3f033a 0x342e656816300fa 0xe34119807f1361 0xf8c3c0871f0dce) (w 0x4e4346840b0a22 0x260438a86c30d8a 0xb643b287690f2a 0xabc5c083b505ca)) (q (w 0x1fe29981070686 0x8ce2df8beb16b1 0x108c04b84ad1982 0x2dcc6858870871b) (w 0xca45bd82e300fe 0x24c451c80fd1a32 0x7940f588ff112a 0xabc1da876514b2))) (q (q (w 0x29445b4838d1062 0x167c11581ed0686 0x2dcc4b2887080ff 0x28fc0a88a8702be) (w 0x1fc0d0819d0146 0x167c1a18b691472 0x21c468d885080ff 0x20c403f81ab0362)) (q (w 0x167c5288b69071a 0x8ae051819e80ff 0x293a1f1ca1f02da 0x1d94677407f80fe) (w 0x2dcc0f18291131a 0x48c06f8a870672 0x1f40518a3f104a 0x2922205cb691472)))) (q (q (q (w 0x102a288c1290246 0x28fc0af8871055e 0x14440d0819d0146 0x28e41c6883100fe) (w 0x1fe2cf8b6914a2 0x68404b82af1061 0x2c72205cb690a22 0xb744d881ef03ce)) (q (w 0x6ac58583831486 0x23fc44a89310816 0x54403e807f0676 0x2dcc06480971062) (w 0x28fc0af8871150e 0x2da40d080a31472 0x2ddc2cf8511033a 0x1e0634d893a8817))) (q (q (w 0x28d2205c6b10815 0x28fe211897110ca 0x12ac39d865f16e1 0x2d9c1ad8a3f0b7a) (w 0x29442118a33145e 0x1f74577435b96d2 0x11f42558b7d0566 0x108c2dd85bd0a42)) (q (w 0x2da41c688310676 0x202462847dd94a2 0x17cc55048098d36 0x2df4330841b0452) (w 0x14844b884f31012 0x29445b4833b0846 0x24dc49d87dd0aca 0x2bbc3ed88708453)))))) (q (q (q (q (q (w 0x2df42c382b30c72 0x16fc23e84ab0e76 0x24ec3ee85650452 0x20c4211893706b6) (w 0x8a65288b69071a 0x2b143668afb0ce9 0xd6e3fa87fb14d6 0x1b0457d89990ce5)) (q (w 0x140c34d82d906b6 0x167c47f88951262 0x1cec5be84dd0566 0x20c4211847d0956) (w 0x24ec5288b69071a 0x139a1adc5650b3e 0x2dcc3fe8a870e82 0x1a6c52b82d50d86))) (q (q (w 0x167c15984e78a06 0x14842cf84e68a07 0x1a0c5618c9c89cf 0x2df427382a70be7) (w 0x2d6403e80a30a06 0xd6c2df8beb0a42 0xe34418833b0846 0x167c49d8a5116d2)) (q (w 0x127c268835886b7 0x108c1ad85bb0b7a 0xd6e5288b69149e 0x8a41ad8a3306b1) (w 0x2da452884230816 0x1baa03fc07f0b3e 0x39433986e30c8e 0x4dc24a803701d2)))) (q (q (q (w 0xfe201bc03b0272 0x1db44c4403b8822 0x24c429980370e2e 0x2abc02788ff112a) (w 0x167c5b4807f013a 0x262201bc2b3034a 0x69401b87e30ede 0x103c217403786a2)) (q (w 0x16fc2de847709e6 0x39621184ab08f2 0x1da438a85330271 0x2dcc5578cef069a) (w 0x694003819f150e 0x2df401b80390566 0x167c03f809d01ca 0x11ca01bca5116d2))) (q (q (w 0xdc41884ad1986 0x4c40cf806b00be 0x1fc04e859f0846 0x103c1fc403796d2) (w 0x2da404e8ab48073 0x26944018ae081cb 0x2dcc1c382e306d2 0x4640a88a87149e)) (q (w 0x16ec2b281a1033e 0x274519893b000e 0x2da4211849f09a2 0x2144072847714a2) (w 0x1fc04e859f006e 0x5840cf403796d2 0x27401b887101cb 0xde2cf8b6900fe))))) (q (q (q (q (w 0xfe403fc5fb0549 0x346408b8ac700d2 0x28e451b819f0342 0x12942cf803716f2) (w 0xfe2074cb690846 0x2b1c0348d11154a 0x4de0cf81a1000e 0xdf45bb8af506d5)) (q (w 0x22040ca85fd068e 0x161c2dd852109ee 0x18ac5b983e300f2 0x2b6411782530496) (w 0xc415282a30e9e 0x144450f8a4f005e 0x5440748b7b026e 0x2de40d0819f01b6))) (q (q (w 0x12b451c8037146e 0x29442cf873b093e 0x108c2558b7d094a 0xc450f40e996d2) (w 0x36c0748479174e 0x167c51b81a1033e 0xde5b480371472 0x18d2074c5c50d25)) (q (w 0x119209bc62f089a 0x123c33a413987b2 0x92e68a88d68453 0x6721acc39110e5) (w 0x2cec3a3435b82c6 0x1cd2205c38507c7 0xa7a217c2410dde 0x70c007800b038a)))) (q (q (q (w 0x222a239c00f0016 0x1256478800f0016 0x139e007800b143d 0x45c281c0a10341) (w 0x123c34188e08c8f 0x26c150471588fa 0x15b446a471784a2 0xa7c0318c248fb7)) (q (w 0x4424a47dd8542 0x1fd61798372892b 0x15942bb86db11c5 0x202612881c48ff7) (w 0x1f72440c16b06f1 0x4423949999996 0x26664cc837888e7 0x6ac2bb83b71495))) (q (q (w 0x13e435643b78722 0x28fe36d8a378dae 0x2bf2521cd130d81 0x295e340868508a6) (w 0x2bd608881690345 0x2bf604d80a103a5 0x712585c2f106ed 0xa7c15182490142)) (q (w 0x263c3614b1d8586 0x2cee08c819c931f 0xcbc317828106e9 0xdd2197c24f160e) (w 0x28dc63f4b598622 0x2fa232bc39b0cae 0x14243564a378736 0x2dce32d8cd88a13))))))) (q (q (q (q (q (q (w 0x1aaa184c30916b1 0x127448d45098a12 0x15b443f46ab891a 0x5a45144b598ad6) (w 0x2afa5bbc8ed02d6 0x425c0c1dd0ca6 0x682612c16911e2 0x14f441f4c7f825a)) (q (w 0x33be29e8850993b 0x21a2685c2e10d09 0x1a02689c8ed0ada 0x10942304d158c9e) (w 0x348e59b819e9a37 0x2c92692c42508c5 0x11540ca4d2780d2 0x2d0a694c58b0b7a))) (q (q (w 0x26c0094b4382d2 0x1662695c0a1012a 0x160449d45998ad6 0x2572696cb5910e2) (w 0x1a6c34f88af10c6 0x1a6c41e4d2f8ba2 0x67c03283789a63 0x2d942cb4d3382d6)) (q (w 0x335c1bb4d358b76 0x3743fa4cd7833e 0x171446e4d3786e6 0x335e6998cd69a73) (w 0x131e2138421098d 0xdd269dc4570cbd 0x94c65f4d3d872e 0x350612986349a7f)))) (q (q (q (w 0x350e1e183c50b2d 0x2dba564cd2d1591 0x34ec36c4d439a86 0x14842dd4d3b8dae) (w 0x8141514d458aca 0x341e68383ae9a8f 0x352625984b9079d 0x352e014802f0545)) (q (w 0x163c2288a350b29 0x1104411459589f2 0x19bc132821305fe 0x208e33886cf0d9a) (w 0x9726a6c48b0b65 0x19c26a7c2a300ca 0x354e1588d518c02 0x31ea6aac047028d))) (q (q (w 0xf263dc3c505c2 0x16d42328409002e 0x226a00bc48d016a 0x1b6a01ec64f188a) (w 0x118a204c6d70b2a 0x168421289c70f1a 0x311603e82a08b2b 0x1b5a6abc2e10b71)) (q (w 0x6d45fa4d598c9e 0x356e212856097eb 0x18526aec4bb079d 0x8ec3114d5f8836) (w 0x286e2998a1a9ac3 0x11da6b1c5650db5 0x1b7a6b2c4ad0132 0x300a6b3c58f0742))))) (q (q (q (q (w 0x1b826b4c1b50682 0x21224d5c5c51356 0x1acc4274d6b8a66 0x14cc4234d6d908e) (w 0x29c04a84c09adf 0x105e20b86149ae3 0x214a30ac5331085 0x213a6b9c52b0a66)) (q (w 0x13026bac9210a7a 0x35d26bbc3c50792 0x1acc5014d759ae6 0x35ee032829e9af3) (w 0xf242c2865f0dbd 0x35fe20c804a9afb 0x27aa1f7c09f07dd 0x35ec15149eb84aa))) (q (q (w 0xf0c2688a129af7 0x89410f82a29b03 0x360e0b48d78843f 0x25ca52ac3c314a9) (w 0xdea6c2c3c3086a 0x48c17881a30536 0x144c1ec8aa69b0f 0x94466f4d898a1e)) (q (w 0x19ca6c5c37706f2 0x234259cc5651672 0x18ca6c6c8e10916 0x53a6c7c28f045e) (w 0x45c4434d9181ea 0x175c5834d938222 0x17262eb85c8960f 0x1bda01bc501006d)))) (q (q (q (w 0x4b468746f781c2 0x33160198cc49a1f 0x108a6c9c1191b25 0x4440b4a3d947a) (w 0x146e2cf851a902f 0x2dca6cac1171861 0x16843fc4b7383ba 0x31c62d08c708ff3)) (q (w 0xcba3e0c4150f81 0x76c32b432f83ba 0x32362d08c8c8caf 0x10ba1f7c00707dd) (w 0x6bc394442f837a 0x2e060ea8b808e53 0x203a6b3c1dd1acd 0x174c619480f8b46))) (q (q (w 0x32e62cf8cb89867 0x33da57dc5d115f5 0x17444314cf78376 0x34be34e8d2e90c7) (w 0x1eaa00bc59d002d 0x16746a647ab8b3e 0x33660ee8cd89a9b 0x313a671c00d19c5)) (q (w 0x6d45c14c4f8b42 0x365e0538ad89707 0x197a1dbc2bd076d 0x23c424a4d9984ee) (w 0x366e1c88a16892b 0x28b26cecd1102d9 0x17142f44d9f84da 0x2b8e0038ae29b43)))))) (q (q (q (q (q (w 0x20f26d1c02303e5 0x21b26d2c91d091a 0x9726d3c81f091a 0x18a40368da984ee) (w 0xa7c6bd8da89b57 0x36b622484329b53 0x345e5a38d170e9d 0x175c1e585db17c5)) (q (w 0x17642ed86809b5f 0x24741ec895c9b63 0x75c35882089b67 0x80c0fc8abe9b6b) (w 0x36e60af88249b6f 0x36ee6cb8d8507f1 0x7126dec0690fb9 0x18044ae4dbf8246))) (q (q (w 0x370e04d80e49b83 0x9626e2c0950341 0x18bc6e3c62d00da 0xfae05183ea9b93) (w 0x372e091812919c9 0x2e9c0368a7d1521 0x68253ecb47014e 0x123c4884dcd9b96)) (q (w 0xbd419c4dcf9066 0x374e1c38ae09ba3 0x373614b82551b99 0x198e31781370cc5) (w 0x33926eac60112b1 0x10c43724dd78022 0x48c0d14dd9800e 0x24bc28d89209bb7)))) (q (q (q (w 0x377e21286269bbb 0x18b26f0c1f90671 0xdda6f1c68308d6 0x82419c4de581b6) (w 0x1b6a104c00901b6 0x133c3484de78cb6 0x196c2848c949bd3 0x37ae2c58b54992b)) (q (w 0x289a6f6c69b12ad 0x2c00780110d36 0x440e44def9bda 0x37c62eb800b001e) (w 0x70a6f9c2eb102d 0x1a6c4b14df58022 0x37e61308c809bef 0x234a391c7230ec1))) (q (q (w 0x17145eb47619ade 0x37ee30086c09adf 0x2bba6fec2531331 0xbac1b94dff958a) (w 0x2441524e01872a 0x380e65b877c8123 0x172e2e586f70db1 0x2fa2702c5330a35)) (q (w 0x13143564e078612 0xc54262cd3b147e 0x59c7004e099a76 0x382e17883749c03) (w 0x3836262827d147d 0x383e331827d0c5d 0x2b82708c2eb0989 0x202c3674805900a))))) (q (q (q (q (w 0x202e31c869b0c02 0x119a709c39706ed 0xa3a70ac9c70f1a 0x216c681822f1642) (w 0x21241c381570e96 0x210c40e8b430566 0x1f404e809710ba 0x215c5e58477169a)) (q (w 0x20fc5a388451462 0x2d5408a84570b16 0x21445b18b7b0a86 0x1d2e2db856510ae) (w 0x108a70bc6af16f5 0x1d2c2df4e198b7e 0x150c517474b8846 0x2dec3a5885f146a))) (q (q (w 0x30f23a5c42310ae 0x18040d58391057a 0x161c40e885f107e 0x1cec2568a3510ba) (w 0x1d2c23e84a50956 0x108c42b8e1710b2 0x4ac679474b96c6 0x4a44214c3d8a02)) (q (w 0x444214cf38246 0x215c0058857001e 0x3c00587a49c2f 0x71270dc94f0022) (w 0x223a70ec0110016 0x2454008800f0016 0x38862e289349c3f 0x388e4888425125d)))) (q (q (q (w 0x38960f1822f053d 0x389e466823b11bd 0x108c4768b291091 0x28a42b68a1e9653) (w 0x2c5144e298f26 0x2072715c00f0022 0x33aa716c1ad0352 0x349446849c99392)) (q (w 0x3c0094d2591be 0x38ae49f8e2a9c5f 0x3c008800b0ef5 0x7b46754e319296) (w 0x18dc20f86249c67 0x341668287469c6b 0x354a71bc4af0d09 0xeca4dbc2b1136e))) (q (q (w 0x15c1214e398562 0x732121c36706d2 0x38ee2ea82110606 0x12a67fc4cf19fd) (w 0x256205cc4190172 0x119423183d9084a 0x38fe4f189609c7b 0x2494437858b09a1)) (q (w 0xd0c6014e418a8a 0x391604a8c849c87 0x13fe39d80a309fd 0x27823adc75b0ac1) (w 0x343c0ce4e478eaa 0x32ee08c8cba9c93 0x73435d82690d9d 0x16a43bc8b8d0762)))))))))) (w 0x1dbc5358ae10afa 0x14e429a87471766 0x1c97 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,3925385817382702699704222881551757502893400078),(27,778327),(28,1035947225669755014),(29,1049465171377447046),(30,1139543212648267957),(63,1040440927074992270),(72,788223404419457159),(73,968388282986668167),(88,11677712430),(92,941344690694856838),(108,116560246309013),(114,10537255051),(116,1666395640982986802),(117,16616688732438838669006218255830958086),(120,1139536065151566024),(130,1013422079767593006),(138,1026942225639629000),(143,1950091627960025114),(155,129207784546474),(156,100949106390486919353589774),(220,80273610948643),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(230,14905419600110310195234),(231,92918531571846),(232,95117554827398),(233,99515601338502),(240,194620672491619),(249,10846928735012546469894),(250,10847144907794660253702),(251,10847144912192706764806),(259,819750800968704134),(260,569508035411287266775788642451),(261,1035927981128999046),(271,128104850071694),(276,13577312602188029493265),(277,13892796551),(278,569517102945257209550647640198),(281,8412728729037709107342),(282,2170465435547780508135207559380998),(288,10994520702001000833034),(289,777516413555760094553181634604),(290,10994736881380184383498),(293,8486511180284925698087),(300,837765199746654346),(301,1053937981860438154),(302,1053944578930204810),(307,212523165492200682788326650029407069528578917757329434),(321,8744747586222053105812),(342,1657386792527454249),(351,2271877479334687806636249575604240),(363,927821796849270879),(368,1085492869623087313),(372,16617053857906804222975521130776256530),(377,100067639189650),(378,102266662445202),(387,127243722429311588778786836),(388,102816753819818),(396,139104060408020),(400,1058460275534053515),(407,1058448729185902765),(420,1441184319908610073),(428,1008892086827352125),(429,12550643862),(430,1441182670238515217),(454,125358218289247),(475,37783101309053011734274065),(480,14794739153262386675778),(489,65289816507438526236926088),(491,941305654743334944),(496,12027664488512367419398),(497,423371354281492522),(498,132506990485703),(499,15089887043596184780834),(501,132505044328583),(503,7933036814229268979851),(516,9335115476167445512380),(517,563001634427650090),(523,131957033410728),(529,1835103),(535,163425616307353245215308726278),(543,226507180802136),(546,819741454247182390),(564,9298244509318241714379),(567,138552290484302),(569,8412526042313250930856),(586,837768498281513018),(593,1026937277300465809),(596,500916249433730844048614312445708524388418),(607,8265082710607321956496),(609,8855446083207178027152),(610,9335133493863080427692),(611,2028466291749516073564784185065478),(616,1026944424662892697),(618,12470404365078758055954),(627,8412526040113757700186),(631,4169401061505166147616),(639,8412728724089839624327),(641,11745280135),(643,138552827355222),(644,134706013634740),(648,963870935705796703),(653,1540281106246066198),(678,123159866687693),(682,1085492868750647503),(683,1414224295198384154),(684,114363102445713),(711,1139536064882999453),(714,481935193277063182),(716,37782510941183411468107802),(739,1917155),(740,1859799),(741,1139526716819398811),(752,132506990485680),(761,72846451628436077546176688),(764,15235342503),(774,13282160193960348811304),(777,128108541313192),(778,5608467799828595417175),(780,69293514628534381390640472835958202450),(781,279806791444447636461499629585),(800,8671005660219488985293),(803,11745304711),(804,14610325769466728251436),(805,3514641),(806,13429788193594314162220),(811,139103993028781),(814,1135039063399416012),(815,1080994218401956012),(816,76171219020335037466517712),(817,9298240006267967209642),(822,86321730314382),(853,1080977166776803345),(854,16443408564),(880,3473502),(881,14351864145614343323654),(882,8486466158039661658246),(883,14499438098204019736582),(884,837748151007264784),(885,14315123789751604543522),(886,842258352066740240),(887,14942159955973048975366),(888,15089733908562725388294),(889,15089887040847405711394),(890,3187027),(891,14832787611),(892,129204361674891),(893,2810167),(894,3547451),(895,1914089222441615402),(896,3350793),(897,3318029),(899,3318031),(901,1058448728514674830),(902,3547409),(903,3186967),(905,3318039),(906,71333338764784021524627473),(907,102816149790859),(910,3514653),(911,14499591230488700059682),(912,14647165183078376472610),(913,11695686131284848214050),(914,126034796609696959604080660),(915,14499591248083033849922),(916,4612122919274195320861),(917,3186983),(920,3186987),(923,129207784038539),(924,2028463815567242959403672777801746),(925,1026944424327389391),(926,2482270),(928,3547439),(929,114363102478481),(930,12282175630),(931,3539038),(932,3187043),(933,121506236194840),(935,113813011087535),(937,16980418780),(938,3547447),(939,13208332681418425950255),(940,1085491220020134095),(941,232760536037143348928926007322),(942,1139536065151500488),(943,113810997600406),(944,963870386016690230),(945,80273610948709),(951,3547457),(952,3187015),(953,2028448957264014187361744988487686),(954,14647165200672710262850),(955,3318099),(956,14942313105852063088706),(957,1035908187906162790),(958,15052993570294320398402),(959,1080944184179867760),(960,16912392282),(961,1693417238075727897),(962,9335137998015148269772),(963,3023183),(965,3481935),(966,3514703),(968,13892788359),(969,702641815480746012),(970,3383639),(972,3449175),(973,3514711),(974,562998335959924768),(975,3383643),(976,3416411),(977,3514715),(978,1053922586415644778),(980,14056855885013754511392),(981,1540281106246066246),(982,3514721),(983,9335110972568891982024),(985,8634008574435555172495),(988,3383655),(989,3449191),(990,139104395952333),(992,1139543211440201929),(995,3383659),(996,3416427),(997,14429569159),(998,3481963),(1003,14942313108601580388418),(1005,819708464736944157),(1006,792729753094414482),(1007,3023169),(1008,96218677321870),(1010,129207784136843),(1011,111229477380744087111344231),(1012,963853888912826423),(1016,114363102478407),(1018,56826413423925238221193362),(1019,37783101309059610951942200),(1020,100949254004974105169363023),(1021,71333560152741101678542877),(1023,623994626214575619725585899720),(1024,940939013525403954273120116765),(1026,68725785722940),(1027,4612208498113818460254),(1028,842269349062525062),(1029,37783101309059611622866991),(1030,96723400612515231983665184),(1031,103375480398456633684475911),(1032,3383667),(1033,563013732344250460),(1034,3440734),(1035,1026919683100868776),(1036,2809950),(1037,1441184320109936669),(1041,34714767393885933500583382057903757640672481845282),(1042,12282183827),(1057,684627416971264024),(1073,259998541189180248672323338274),(1074,8634053621978312048841),(1088,103366643761291),(1089,8634116676221453066444),(1091,819735405792378934),(1093,837749804301860922),(1095,927821796849270862),(1097,7896048721899956518998),(1099,9298240006267967611082),(1101,1139544862318485724),(1103,7896026202252887867535),(1104,125903880405126),(1106,1053937981860438171),(1108,8633918497494601515146),(1110,2629726),(1112,1135006073687965820),(1114,104575551798932480008347677),(1116,13872960449809457414240),(1119,57128644878783260614418486),(1120,29319845736440270485192730),(1122,819738151819616310),(1123,1058448728716075162),(1125,94018647244934),(1202,2176968032515577323546),(1203,13429788191944845393964),(1204,95667176218673),(1205,12322848430735546228806),(1206,196819561537603),(1207,196819561537571),(1208,125359158403281),(1209,113813011112078),(1210,16617195862012337906097615703833329682),(1211,1400645875545751590),(1212,1035951067181686880),(1213,51681073430560),(1214,1080987066072694873),(1215,4612194984015461744688),(1216,3449209),(1217,3088705),(1218,522474735138111520),(1219,35063018219430845698736208),(1220,1441214006923886609),(1221,1026940026482163865),(1222,3383599),(1223,35062427860563494133235744),(1224,35062427860561294573109280),(1225,1693417239149863000),(1226,3383390),(1227,83568923975735),(1228,846779546095444138),(1229,423371354281492506),(1230,63777983365176),(1231,2891870),(1232,436900846807679008),(1233,1697914241036337190),(1234,3383611),(1235,8855473062466563088465),(1236,3481959),(1237,481941791286280230),(1238,2150183021712667094620374800023562),(1239,226507180802104),(1240,2213825487468602064910),(1241,1026940026280878283),(1242,8412692695292820635790),(1243,4169450606046721990688),(1244,1445717610041311280),(1245,508963938806399024),(1246,2515288693821595256373964144181282),(1247,11142297321521979711530),(1248,309519165923712734181814820878),(1249,1441214006924009504),(1250,1080949679992873053),(1251,3506270),(1252,423370804324392998),(1253,1080949679992578107),(1254,114363101986887),(1255,131953073455153),(1256,113811266068646),(1257,131951059410991),(1258,936862532081139847),(1259,11142315338119512449038),(1260,13577312593941759467568),(1261,124523528821368309623947296),(1262,1013423728900579470),(1263,118209782169742),(1264,170427993702438),(1265,1441220604195176496),(1266,37781108830985830002933798),(1267,37783101092860987563130918),(1268,596757225119620152176533700742),(1269,1062978716488294539),(1270,139104596893867),(1271,2629947),(1272,1139543212648366288),(1273,1139543212648317130),(1274,123709018415257),(1275,132506252411087),(1276,14429667481),(1277,14429659278),(1278,563001634427699248),(1279,84672663699510),(1280,13892968602),(1281,963850593868234838),(1282,7895994673756424421462),(1283,1013428123927216264),(1284,6715258910908740976686),(1285,9297816617319285096494),(1286,6715272446999947296814),(1287,1670904189016571964),(1288,2892097),(1289,132506252411081),(1290,3449143),(1291,4612208486565724749856),(1292,562999984421838865),(1293,4280068011299847987225),(1294,3416379),(1295,80273610948698),(1296,1884387),(1297,37783211930970660580843549),(1298,138552827412575),(1299,1134987379708313724),(1300,1008886590141939808),(1301,837755852756664378),(1302,2028448957264014187371642338213922),(1303,1139536065151566031),(1304,1040449725382910154),(1305,1139536065151492249),(1306,1139536065151606984),(1307,9334894774494990540970),(1308,14362075215),(1309,76472970819350481026596942),(1310,1139528363737342043),(1311,139104060145844),(1312,3481903),(1313,4612208495364770594872),(1314,8264798949191549976654),(1315,977373487780929670),(1316,963850593868234847),(1317,14020088508102268911676),(1318,15369617503),(1319,117659958763574),(1320,15369683039),(1321,7822338331537795268742),(1322,9298244509316563935374),(1323,9298244509318241452204),(1324,3383607),(1325,522465939313590304),(1326,2629943),(1327,10067550355),(1328,3088727),(1329,1612345298024587305),(1330,423364756406321166),(1331,117659958689849),(1332,1008923976489705526),(1333,3416445),(1334,123157516910649),(1335,13892796555),(1336,13893066891),(1337,113811266068650),(1338,29319919527920163138961440),(1339,963869287847886934),(1340,14315123807345938333762),(1341,16980418748),(1342,936862534228893835),(1343,229255959691314),(1344,11745312907),(1345,10336018579),(1346,12550611091),(1347,102814740168794),(1348,1058448728581857446),(1349,96217603424395),(1350,113810661916807),(1351,1062978718233223343),(1352,113811198787734),(1353,2176968032516248387606),(1354,1400652473420890138),(1355,1414163272303042586),(1356,3383631),(1357,68010231755555856700014646),(1358,2842967),(1359,76473450470734545377042653),(1360,68917073707744516361486534),(1361,76473450457222095885148360),(1362,1040432130981970062),(1363,126450683011155),(1364,138548934582331),(1365,563001633689305117),(1366,1035930179346415677),(1367,1163287),(1368,1135035759427665981),(1369,1612350795918393382),(1370,13624262795),(1371,121508115734677),(1372,1053965465020031072),(1373,16443449524),(1374,932347939015483531),(1375,8892393619499202773160),(1376,125909115543766),(1377,132505715417264),(1378,3481969),(1379,13893157003),(1380,138553498763357),(1381,1135039063399211180),(1382,1080987070167130256),(1383,1040445877024571527),(1384,1860019635412615194),(1385,114852565071884586276323371),(1386,3449203),(1387,3416435),(1388,8634008580482332213386),(1389,175925551824928),(1390,8302030241399103266870),(1391,12416630957),(1392,208915598639164),(1393,102265051635847),(1394,1035927975893524519),(1395,1666385743700254775),(1396,13892763783),(1397,4280086008654115258390),(1398,37783211948985607302602781),(1399,13577366650333239574576),(1400,10537320595),(1401,226506375364664),(1402,102814606057614),(1403,14905419602859626168354),(1404,1693415589211209784),(1405,309519165997612314212440637474),(1406,99517547561103),(1407,102816753819802),(1408,3121529),(1409,4612208495364770857016),(1410,1139543212648317098),(1411,1859767),(1412,226503422312480),(1413,846779546565034131),(1414,2213875032013177880602),(1415,8892375592454631850127),(1416,828762946816860199),(1417,203418040418354),(1418,1414163272303042602),(1419,1163291),(1420,1058448728715903115),(1421,10335953035),(1422,1085463729074913426),(1423,8633913992245169733770),(1424,1364623676401860634),(1425,1396148323836420118),(1426,8486322025257252348046),(1427,1445688469694529562),(1428,8264979098121628237856),(1429,96216797241383),(1430,1058448728581857422),(1431,139100838338653),(1432,1400652473420890154),(1433,123709555384477),(1434,2028466290842674116885172300431366),(1435,8633913992245169840270),(1436,111230510303786039700488240),(1437,12282183833),(1438,1085497268072218825),(1439,1044962122311188519),(1440,14429905050),(1441,14429937811),(1442,12986944728738264907808),(1443,114363102478511),(1444,1080963428250878096),(1445,123709555384531),(1446,8892393619499203035336),(1447,1103507267595632840),(1448,134705275699413),(1449,128656552321179),(1450,1026944424662982860),(1451,1085497267669557424),(1452,1134992874514653275),(1453,1026944424528707788),(1454,1693422185206972441),(1455,3023159),(1456,113261912252470),(1457,113259898986520),(1458,15101264077),(1459,123709421101208),(1460,14362984543),(1461,10403078286),(1462,1204366),(1463,15101296841),(1464,139104060383445),(1465,1139543212312354989),(1466,963856087936098331),(1467,1008891537675518010),(1468,117659421892654),(1469,117657945497624),(1470,131955757547615),(1471,819713961355730998),(1472,1085496718249033901),(1473,436900847075950617),(1474,123709823754385),(1475,68725785690168),(1476,436900847076180000),(1477,423388948615282714),(1478,175930249486368),(1479,563003285842837578),(1480,563003285842886688),(1481,1441220603993653277),(1482,916185040805901156987932467227),(1483,206724629602392),(1484,13356005721448725102666),(1485,127007553347719),(1486,1135007165749616694),(1487,132502963167313),(1488,113650834045464181846835225),(1489,71032804635589902595661994),(1490,134702725243050),(1491,114363102093451),(1492,900821639964467334),(1493,13892763793),(1494,84672462856331),(1495,13577312604388730871887),(1496,106389051217824415813804064),(1497,3407966),(1498,4612122919274195189789),(1499,14315123789751940145186),(1500,1026944424931295389),(1501,436900847076114464),(1502,9335137998015013961932),(1503,1855551773738893372),(1504,113813011087499),(1505,423370803921633306),(1506,423369154989801494),(1507,423386197420032025),(1508,436900847076179993),(1509,114363102478471),(1510,13208332681419164295238),(1511,15101296721),(1512,8486466158589753508040),(1513,13577312604388260962352),(1514,522479686094930008),(1515,1612350795918622790),(1516,37783212016548400826384464),(1517,13429788193594314203180),(1518,13355924648406880313355),(1519,123709823844433),(1520,14905419600110645796898),(1521,1062978719843991756),(1522,111838108835818465202454612),(1523,222108463186019),(1524,846779546498138282),(1525,15101239504),(1526,1053956675907190982),(1527,12987449133546267672608),(1528,10403102859),(1529,11806425144171730042905),(1530,436900844928434201),(1531,1360178899908419626),(1532,9335151511563212128460),(1533,103366643826845),(1534,12655605966222662238240),(1535,123617277192007761833295906),(1536,120956816359563),(1537,51680804995104),(1538,8117522241875204046988),(1539,262474119589653374185372729350),(1540,123708816728209),(1541,1053937981860438159),(1542,123616539322239865447612450),(1543,423370803787333661),(1544,4169428079802247929888),(1545,8892393607395178643488),(1546,102816485294234),(1547,1062978719844114637),(1548,132506252443855),(1549,13466573562360965169186),(1550,247615513981987629636415406086),(1551,819754099772031030),(1552,1261583),(1553,1085496717980852429),(1554,6641602578040726118458),(1555,1630361895557636173),(1556,16617195862012337906097615151594356742),(1557,2271899778577775247328590166507581),(1558,203418040549458),(1559,2271889873848535090615370251567138),(1560,10067517575),(1561,2535581007851665260734022372622370),(1562,1261591),(1563,221207),(1564,1085496718383251629),(1565,563001634427633696),(1566,968357492902936600),(1567,4169432579003828797472),(1568,113261375381550),(1569,66498447057536491931697290),(1570,96768768688143),(1571,103366642786331),(1572,8117544776366216650892),(1573,66498742345067553988214924),(1574,15089887043596721684514),(1575,481935743771099215),(1576,1711436585461702748),(1577,76473192009122789901680778),(1578,132506990739537),(1579,139104060408025),(1580,103916064104594),(1581,6899902037117254189202),(1582,842273197286178962),(1583,1139543212648243401),(1584,226503153811488),(1585,9335115476166841434269),(1586,792729752825897095),(1587,122105197364106410166902818),(1588,1058449279075721355),(1589,1085492869623152852),(1590,72846451646456524242059469),(1591,76171182131347189529133243),(1592,12618036867212637823055),(1593,13577366650333038239821),(1594,1085492869623152855),(1595,1441220604195176480),(1596,1441220604195110944),(1597,76171219020334487710736585),(1598,13652184952591946137682),(1599,14429905038),(1600,2028384577127457100133599765872650),(1601,63778251849810),(1602,1085463728873414798),(1603,1058449279075868826),(1604,8892380109248801398926),(1605,1228827),(1606,463920795304517711),(1607,1085463729074946190),(1608,1139544862049927341),(1609,139104597016685),(1610,1139543209493823661),(1611,13892796561),(1612,8486322025257252274310),(1613,1139544860908757171),(1614,702645111263797276),(1615,8486479672687237652682),(1616,8670996651920655474888),(1617,8670987639222433071242),(1618,14429692051),(1619,6937391252185562137352696987500616),(1620,206715971362841),(1621,936862535503929483),(1622,12550643854),(1623,247614002861602096447494873094),(1624,114363102445743),(1625,1008927826257715356),(1626,8302025744398694383768),(1627,15089945614031377539106),(1628,27506309415048039130251290),(1629,113811735830681),(1630,842273196279382070),(1631,1058470171071824010),(1632,123709823770769),(1633,7674741834561635860620),(1634,109413622153383),(1635,1049465169229701254),(1636,1040428282691272873),(1637,103366643761299),(1638,1085497266528559277),(1639,72846267160997539205456072),(1640,96218677100583),(1641,1666395640378646583),(1642,1085481323207401670),(1643,103366643630231),(1644,1085497268004839597),(1645,1135011021960085660),(1646,896344759033901351275193958474),(1647,98416425255046),(1648,579425458483194356600140841094),(1649,842273197621723275),(1650,788210208669253766),(1651,118207634554970),(1652,8412728726838685819080),(1653,1396148323836420134),(1654,83569394008097),(1655,83569394008153),(1656,1441214006923829265),(1657,824242304827080728),(1658,69518621698681120282239015),(1659,2089335797133173826439968242941962),(1660,1666395640982986834),(1661,1860019635412680730),(1662,6862837375892594237487),(1663,13651113082135461191735),(1664,129206173646957),(1665,1062978720112394410),(1666,423364756406353958),(1667,2213861520664204541990),(1668,6369444156507045711141828766867503),(1669,8892375604000980631728),(1670,11806479189566281744401),(1671,100615448510550),(1672,963870386017198219),(1673,8264979100320718872634),(1674,1139543212648366256),(1675,72846267097939447437975686),(1676,84122774093914),(1677,100949253964441708053258310),(1678,1228815),(1679,11208343687),(1680,13355929156956256165935),(1681,1053944579131490446),(1682,6774904225824438227951665614864398),(1683,69519950030899164897984651),(1684,1013422628717961364),(1685,96217066496016),(1686,138548934877277),(1687,76170812664974430263853100),(1688,138548129734672),(1689,12617998475),(1690,1135030815652741276),(1691,56826413423925238221193367),(1692,1035927977034801206),(1693,9335151511563211866284),(1694,1139513522210095274),(1695,8670987641421523443850),(1696,1058470170803527855),(1697,138553566240924),(1698,15100256345),(1699,1040428282691043463),(1700,1026944424327389329),(1701,96768768532615),(1702,12987016787981905813536),(1703,70729023428980979902275750),(1704,1657386792527913008),(1705,1657386792527913007),(1706,7969898747490334834833),(1707,8892357587952868196564),(1708,1139544862318485692),(1709,104576031423286146071388186),(1710,8892357580805304320145),(1711,131957033476264),(1712,13355929156955920621615),(1713,139104060145757),(1714,1013423729169260689),(1715,9335151509361906786461),(1716,436900844592824345),(1717,837753099548024890),(1718,83568655515672),(1719,1612350796187099206),(1720,8855378519866314449039),(1721,123155503587415),(1722,123159664853081),(1723,1080981022584717456),(1724,824239005419749462),(1725,96768768655499),(1726,626471413208890032881357258924),(1727,941344690761965702),(1728,1085492869622997145),(1729,6899906527520594378838),(1730,1053956125748215946),(1731,6899906538517656977555),(1732,103371643502711450154688534),(1733,6936818041062713122950),(1734,8855364996965891448886),(1735,91282607302564259926761486),(1736,7969822201690302128264),(1737,84122774093878),(1738,10268844167),(1739,1053956125547159690),(1740,1080994218401956011),(1741,4612208486565456117789),(1742,529894558580072327507948527762),(1743,18112759891526742782501747786997104674),(1744,1612347497450889254),(1745,10847005300604660940839),(1746,9298086833846011830353),(1747,7600761199081552486428),(1748,8744810635517526139046),(1749,130305752514731),(1750,114912791191690),(1751,15772459214),(1752,16175112368),(1753,9298194954321929101383),(1754,824258249289425030),(1755,72846488521905530851418279),(1756,12282208403),(1757,579425459516324614717687545990),(1758,792729752087707787),(1759,824252750187544710),(1760,1135033558256984169),(1761,11745337483),(1762,11745280145),(1763,71335294344893546842390699),(1764,8707921672960638042284),(1765,824254949210833034),(1766,1058446529625710763),(1767,8265069165717538734161),(1768,56221839838157080735432850),(1769,1711436584052023325),(1770,1053968764226060393),(1771,564555066033151200969620537478),(1772,8671005660219421343883),(1773,100615649910926),(1774,12618581870388051640342),(1775,13355924648408021327914),(1776,6789226075725204103318),(1777,72846488553454369823391887),(1778,846779546229465235),(1779,1139543211641372845),(1780,1666395640378908759),(1781,8412728729038313152669),(1782,16913309813),(1783,1135006073687965813),(1784,124806650757288),(1785,8412557571359201657000),(1786,68915413320611904489603206),(1787,138554572185712),(1788,2028392006581302911773276692037642),(1789,1693417239149862968),(1790,1058449279075877039),(1791,15680295474736128458800),(1792,6899906541816393212043),(1793,2292159898610742275262896285294626),(1794,1540281106178449430),(1795,846779546699481258),(1796,9335133493863080468652),(1797,846779546565165203),(1798,9335133493863080427697),(1799,9298240006267967250602),(1800,626470204061502302892074623148),(1801,1139513522210095258),(1802,423381800648753166),(1803,810742502202212376),(1804,14497218655),(1805,1053941280395296874),(1806,8412526040113959207050),(1807,927840490828922958),(1808,126451018653786),(1809,1008919573410086987),(1810,96768767647783),(1811,8633913996085943459883),(1812,8264843986837359870045),(1813,1008905284121591904),(1814,684626314707345437),(1815,564555065922452710034360025104),(1816,1035926881885814886),(1817,11437445228900892729391),(1818,1630433370859986986),(1819,1085495067438088337),(1820,1441214007192444960),(1821,14905496164052754554914),(1822,6774904233074746505169469876854798),(1823,96723363782084074471358512),(1824,8302030247994227081244),(1825,51680737886240),(1826,132502896590993),(1827,238047958810662),(1828,100615649837142),(1829,20771215915288456343106812842388815906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521636,get4 s2521636 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521636 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ffa726c5790ef1 0x1a6c5ea4bff8716 0x39460b08a029c9f 0x39440cf4e538c8e) (w 0x19c42488d9e9ca3 0x335c0ce4e558cea 0x266272bc16319af 0x15e43be4e598502)) (q (w 0x14e45d84e5b8afa 0x39362be8e4c9763 0xa34147801b03ed 0x7de17783768037) (w 0x7c12181cb03e9 0x296459182e319d6 0x7c0fa4e5d934a 0x14d434e86be83eb))) (q (q (w 0xdfc6264e559caa 0xac41d989c30702 0x397e0b18c96989b 0x1b3a730c1651405) (w 0x2a0a731c6710d72 0x1cac00d4e6582be 0x13a44c94e678dd6 0x14d43958b890036)) (q (w 0x1d1c3be86eb0e82 0xecc11d8c4d0702 0x6e4e1834f0696 0x39a61cd839714ed) (w 0x1ce2669c50719a5 0x30ca2a9c55309c2 0x2540cf4739869e 0x2f5c6d185e89cd7)))) (q (q (q (w 0x9541504da38c02 0x39be3e686229cdb 0x2fda738c33b19d5 0x27c5014e73845e) (w 0x39de0b08b1a9ceb 0x192273cc0a11405 0x39bc37046498e42 0x47c3a34e7b8c72)) (q (w 0xb1c1618a76823f 0x2d341f284789cfb 0x3a062b5891e9cff 0x1bbc39787351cb9) (w 0x12b42df4e5d80ae 0x3a162c38d489d07 0x3a262df8e878b76 0x1d62745cc0909a2))) (q (q (w 0x1e7450b85210aca 0x2a42746c6c70a0e 0x2c8c1b480fd02a2 0x3a3e1718a59134a) (w 0xd9c065801f1cb9 0x26945918ceb06d2 0xb8c1d8876514b2 0x3a4615e82289cbb)) (q (w 0x6ac4278e6510dd 0x26c4178a030362 0x280a749c0950142 0x2c940178e9580d2) (w 0x19b2691c0db1a46 0x3a3c5b44e978222 0xe141d88765132a 0x12344174e8f91a6))))) (q (q (q (q (w 0x23a45338e8e9d33 0x2a4c32387e89d1f 0x348c3f2822f1406 0x3f4592815101b6) (w 0x234c74981a1033e 0x1fa65108e8f11d2 0x29ac1b38ad319a5 0x1d943b389a51022)) (q (w 0x224447e8e5d0762 0x1b1c28382e3070a 0x2a545914a938686 0x2a560cf80fd02a2) (w 0xd0c5498e930342 0x177c1718385050a 0x1fa647488d30fd2 0x36c1508d4b1d29))) (q (q (w 0x1b4c30e85609527 0x213c729886e95a7 0x67c06d81b10356 0xa72691ce930342) (w 0x35d44d04e5383c6 0x247a72ec9210846 0x127c2684e8f8aee 0xe7c1d08a769d2b)) (q (w 0x3a763088d149d37 0x380a74fc4d10b75 0xac6634e038922 0x1cae39586ea9d43) (w 0x3a8e46982e311d1 0x2812752c2a712f5 0x28160ce819f0222 0x97c37586e3002a)))) (q (q (q (w 0xec41b3833f067a 0x1bf40a8815b02b2 0x1d1c4bd899b0ede 0x248c47e891f147a) (w 0x24b446988e91122 0xda2753cea30fd2 0x29647518b23186e 0xd041d88765134a)) (q (w 0x23a44698ea7109e 0x63c0a8899a9d4f 0x3aa648f80f5147a 0xebc3b28b1719f5) (w 0xb8c754884f0682 0xb041628e9b14ee 0x348c4178095054e 0x3a5c3238e50858b))) (q (q (w 0xa8411783e299f7 0x3712728c91f147a 0x39444278341152a 0x20bc04a82c505c6) (w 0x234c4748ea71a46 0x280a162c7e9125a 0x33ec502809b02be 0x58473c4a958c8e)) (q (w 0x3f40ce81a102be 0xed43b28a591646 0x33ee4278341054e 0x226a65accb50b75) (w 0x2a4c0cf4e518d32 0x57c73c4a938342 0x2f0a73cc19d0342 0x247c1178e9b82b6)))))) (q (q (q (q (q (w 0x83c37586e3053e 0x3fc0818ceb03c6 0x1d1c5e28d690eaa 0x248c47e84231242) (w 0x3a9e17183411122 0x39e40af80d5031d 0x2a4c050809b1406 0x234c54a8cfb1cf3)) (q (w 0x33ee47482c506fa 0x2ec754c4f70329 0x24842dd85bd1a92 0x249454a884f036a) (w 0x2545498d23105e 0xdf467d8d23105e 0x2dd454b40bb858a 0x3522162c765134a))) (q (q (w 0x33ee2dd85bd0a92 0xb141d84eab9242 0x108c51c8a3a858b 0x191c50281511336) (w 0xd044b24a05924a 0xb8c502884f16ea 0xe0c3f4892d11a6 0x281647480bb10de)) (q (w 0x28e66758e2506cd 0x6bc4178eab109d 0x24945028d23034e 0x266a05dc0bb10de) (w 0x27d46ce4a0585c6 0x371425c819f01b6 0x1fa44968925146a 0x300a51dc0950176)))) (q (q (q (w 0x24840da8423054e 0x300e54a884f0b1a 0x3a9a5fac34117e9 0x108c5fa837f0702) (w 0x300c54a884f1242 0x163454a884f0682 0x1fa449688d311d2 0x6bc16240bb8176)) (q (w 0x21bc1c188d31242 0xb1653388e90176 0x2dd441781ab1619 0x234c53382c51476) (w 0x23a405d886f0706 0x25cc26184768177 0x130e2b68bba858b 0x2e1a3f4c2b11875))) (q (q (w 0x224449188fd1c96 0x24b44fe8921070a 0x24b44fe82ab0846 0x2ec45d8a670846) (w 0xb8c683497391d2 0x16fa4fec1ed070a 0x20bc25e8beb0be6 0xa9c15882af1256)) (q (w 0x8e437845f3924a 0xd9c0f580cb0f6e 0x33ac5918a9703c2 0x224447e8cd305c6) (w 0x1d9452c89a51022 0x185c2f989e313fa 0xe144b988bb11a6 0x299c47480bb125a))))) (q (q (q (q (w 0x1bc622b83ce8be7 0x16fc4fec6831586 0x20bc25e8beb18d6 0x279415382af1477) (w 0x24940f689e71256 0x2796494823b125a 0x278c3b289a51629 0x31aa4f3c23b070a)) (q (w 0x12f43418beb0de2 0xabc495882f18f6 0x249c4f382a70562 0x299c2f9892913ca) (w 0x25cc45d88d3124a 0x17ce47480bb125a 0xc9a378cb31064d 0x24a24b9c34503ca))) (q (q (w 0x2d5c49549e58476 0x16ba4f3c6370c72 0x3a044024b0d8a72 0x2cc62b586d0962b) (w 0x38ca1f1c23b07c5 0x23a25abc7470eaa 0x272621188d31392 0x1dbc1b38287075d)) (q (w 0xb8c5d98747143a 0x22ec46988e91392 0x272653384230176 0x135437782391d35) (w 0x1a4c34b869d019e 0x1dde3bb8bb315ae 0x39745f98bdb0c49 0x1bbc09881b500b2)))) (q (q (q (w 0x8ec5e180cb021e 0x1d243ea877703c2 0x73437586f30e26 0x1d54675897303d6) (w 0x1d1c5e287c90ede 0x23f45ab82e31766 0x22ec46988911246 0x108c2f986c70176)) (q (w 0x27241bf83811242 0x27823bbca6711d2 0x27260f68d5316be 0x247a4bbc97713c1) (w 0x1a7c3494b5782b6 0x2d7e3da81cd03c2 0x12f45bac64f0d05 0xac4157892b105e))) (q (q (w 0x1bc44f28bf5854e 0x7b417186f19a0e 0x193c4e4892a93cb 0x16f24e4c6db0c6e) (w 0x24ac4178c03897a 0xa3463dc2b1055e 0x29044e489290476 0x163417189e10ea2)) (q (w 0x27941be838310de 0x1bbc5af49c983da 0xd9c06582390462 0x2694408832906d2) (w 0x2fd41d7876514b2 0x224449188fd1252 0x1bc40f281eb1392 0x1a1454f85bc8de3))))))) (q (q (q (q (q (q (w 0xabc495882f097a 0x1d941d782a70562 0x1bc411d8367134a 0x272449389251d46) (w 0x22ec2f9877714ce 0x1bc647488d30176 0x1b0c09980cb021d 0x1fcc57583b506da)) (q (w 0x1fbc408876f0dfa 0x1c4c3a481e10d26 0x7ac0f281cd0dd6 0x1a64448892312ee) (w 0x2b145e7867293cb 0x3a7c42747518ea2 0x7ac0e686ef01fe 0x1d444f089730652))) (q (q (w 0x195449589e50472 0x1b6c36c86370c9e 0x248c47e892917ea 0x16344e48891124a) (w 0x25de63d89768ea3 0x2f0c0658b570ddd 0x272644888fd178a 0x24ac4f2cc1916d1)) (q (w 0x2aec2dd4a9f8b1a 0x2d5e2c686da95d7 0x153c27b82830cbd 0x2dbc2dd845309a2) (w 0x2a7c3328b570b7a 0x27242c68617124a 0x25dc0f581e5039a 0x163475187510476)))) (q (q (q (w 0xe041c1837f10de 0x248c53386f106fa 0x22ec46988e91122 0x2ee3bb85f30176) (w 0x280a141c4f313f9 0x17ce0cc8bad011e 0x24841c284231629 0x18ca378c8e9125a)) (q (w 0x35723a8c27104fa 0x29c25f4777896a 0xc5418886d6897f 0x35d41eb8ba092ef) (w 0x26543f98765109e 0x1a5a1ebc4231242 0x178420449c98b8a 0x373405d49fd8d06))) (q (q (w 0x87c04a84be953f 0x2dd468a8abf0bc2 0x193c582862d153e 0x2ec58386b1124a) (w 0x243422f89a0897f 0x26ac2f48d170d7a 0x18840f18201083e 0x171405d86371b52)) (q (w 0x20543dd8bb30f92 0x102254fc9271252 0x1a0c2f081d70746 0xec41538a9f157e) (w 0x2a544378383181e 0x12fc4ca83d70eca 0x23a449286b116e6 0x1bc449084230176))))) (q (q (q (q (w 0x15b448f43d79256 0x2a7e4ca89da897f 0x368a58ac1131405 0xaec15b837f0e56) (w 0x1eec1da83b10b8a 0x249c4ca88150eca 0x2ec18f88911246 0xd3c4de4b5791d2)) (q (w 0xdfc1da8d510922 0x1d943ec89db0702 0x248c60cc99512f6 0x31ee30b88e91122) (w 0xaf441780951525 0x249c63d82a71527 0x1b1c49084230d62 0x395263dc0bb1176))) (q (q (w 0x334e4bd89db092e 0x1c7c39685c51b45 0xc7c4488923056e 0x1eec1a5834f0176) (w 0x1fcc6698423102a 0x26541a7834b0fb2 0x23f44938b570c02 0x248421188911246)) (q (w 0x2ec63d89290d62 0xf5e45d83d70de2 0x2c125abc8ad1385 0xa140ed8a211b8e) (w 0x31ee1eb86f10c9e 0x1b412c82731929 0x31ec5108b050c5a 0x1bc432783d7050a)))) (q (q (q (w 0x2cf625d8b3c98f7 0x31ee05d86b118f5 0x1b1c30b82b11831 0x249c47489231122) (w 0x1bc41eb8c7b1256 0x16c260cc4231242 0x1a7429a8c8309c2 0x125c3db877d03c2)) (q (w 0x1e9c4ed8c4d0922 0x30642ef89950eca 0x185c63d892b0562 0x23a4448892311fa) (w 0x30661eb89210846 0xd3c60dcc1b0c99 0x25ec1da838106fe 0x1dd2626c9950eca))) (q (q (w 0x179c48684dd07aa 0x12bc25a83cf0fa2 0x1784417864d0bfe 0xabc15486810d06) (w 0x18dc21e8c4d054e 0x19942e28d610c4e 0x2244492892311fa 0x1f24493823b0d8e)) (q (w 0x108c40a87bb1766 0x125c00d4c4d91d2 0x24ac15889db0922 0x26543b287f3189a) (w 0xc7c448892311fa 0x23a449084230176 0x1ac405d401b9252 0x11d200dc01b189b)))))) (q (q (q (q (q (w 0x306400d4475883e 0x193200dc3d70de2 0x189c379843d0faa 0x18044dd43d79ac2) (w 0x275a4ddc9270de3 0x18c5014c199a3a 0x36e44ff81a11b2a 0x318a63dc119063e)) (q (w 0x1d0460c4b3d967a 0x2ecc3e486269833 0x31ec4174c638b8a 0x6d40db886f109e) (w 0x248405d801b035e 0x213c26889f68037 0x12ac3208e8d06a2 0x23a41c2801b124a))) (q (q (w 0x111c134864898f7 0xd3c28388050d9e 0x1d944018b8d0762 0x248c3328c3b132a) (w 0x23a449683851122 0x35145ea4cd38c2e 0x334c4958507100a 0x23a449683850036)) (q (w 0xf542f34cd3924e 0x24340e688630ef2 0x1a444f3863f09c2 0x20142e286cf184e) (w 0x2e341d8834f0a0e 0x200c3e48ad70f76 0x2ecc40a82a70eca 0x334c4948c3b132a)))) (q (q (q (w 0x224449188fd124e 0x23a449683850036 0x6a1eac0bb0d62 0x29ac570856513ca) (w 0x279e47483850ece 0x213c65dccbb16d1 0xe144f383b106a2 0x264a4f3c0bb11d2)) (q (w 0x29ac4c08ae11a8a 0x3712669c7670ed2 0xd44417884f0232 0x334c63c83b1057a) (w 0x6c28389e71256 0x2ec474892d070a 0x1afa4f3c92707aa 0x218c2a985e707fe))) (q (q (w 0x34c16e8c270c7e 0x3a457086cf09c2 0x2044535898119f2 0x1d9c3b487b90f8e) (w 0x22ea16ec5c50eca 0x154e05d86b113ce 0x2e0231fcc7b16d1 0x1f1e6e4862f04e2)) (q (w 0x24ac1588cd318f1 0xe1400d89270c7e 0xf542a988e9125a 0x18fe05d86b10a0e) (w 0x343449582a71475 0x171416e880b18f2 0x2244492892311fa 0x1ac449342dd870a))))) (q (q (q (q (w 0x18fc49482dd1017 0x24b42a983d50a0e 0xb7605d88e90036 0x54458b809b1c91) (w 0x12ac73f43d58176 0x193c32a84c08aa7 0x16f45b78e8b0c7f 0x213c2c686db1466)) (q (w 0xdf41c1835110de 0x195649283b3076a 0x27ac25584b10865 0x279e32786830c5a) (w 0xa9c4f38a931255 0x6c4ca87650caa 0x2ec16e8b0711d2 0x21bc54a884e93cf))) (q (q (w 0x27ae1da8c0f06a2 0xe0c437858d1cf1 0xf744d54a9386fa 0x1b8c05381e3121a) (w 0xb9c37582a1053e 0xd2c117823f046e 0xec41b58369069e 0x28744f582a71526)) (q (w 0x224449188fd1766 0xf544ca87651016 0x279c49488e90036 0x195211fc0bb05ba) (w 0xb7400d8bf5115a 0x1956474823f1176 0x1f41a88745109d 0x2ec47489d7076a)))) (q (q (q (w 0xabc51d892a93cf 0x1d044f382a70562 0x24a44ca87650e8e 0x22ec00d89250caa) (w 0x29c2a9423f847e 0x6c358892516d2 0x2cac2f445538176 0x1d944d287b906d6)) (q (w 0x2d4436f46558762 0xe0c437858d196a 0x1a2c32a47b986fa 0x26944c083690d82) (w 0xd441d887650ed2 0xf54053884f0f72 0x6c4748b691976 0x2ec35889270c02))) (q (q (w 0xb7411f85531256 0x1d9458b8ad087ab 0x8ec4d883b300fa 0x1ac458387c68aa7) (w 0x1a0c15385531252 0x2da41ea88bb0956 0x247c51e87b90176 0x23a400d82dd047e)) (q (w 0x9cc28489ec8cab 0x372431787c783b6 0xac42a98929160e 0x28f43dc86551256) (w 0x6c05d88e9123e 0xf5445d823f05ba 0x2d1c53e843487ab 0x195632786590956)))))))) (q (q (q (q (q (q (q (w 0xaf44c487df1aa1 0x1ee41c6882e8f73 0x1ac449386551256 0xf5431b80bb124a) (w 0x28f4427835116d2 0x6c16e823f123e 0x27a415385528cab 0xfac1f484110706)) (q (w 0x163451a858510de 0x12ac4948bed13ca 0x2da4492864f0cb2 0x24ac4db880a87d3) (w 0xd4432a88bb07d2 0x23a448f8a3d109e 0x8fc16e801b0176 0x213a11fc3d50c6e))) (q (q (w 0x20bc2a482dd8362 0x249460185bb18d6 0x23a41c2880487ab 0x6c1ea83e98aca) (w 0x275a2a9c92d047e 0x213a32ac23b1642 0x21bc25b81a713ea 0x24941ea858d146a)) (q (w 0xf5611f801b0aa6 0x213c0b081a710dd 0x6840cf8cfb1a1e 0x24946918e93105e) (w 0x11f462689ba8aa7 0xf54495801b0b7a 0x2ec2a988bb0562 0xf54495823f0036)))) (q (q (q (w 0xfa649683e907ab 0x27d22a9cdff0ed5 0x213c417876b8972 0x28d443781a70356) (w 0x24941f483d50b1a 0x2da21eac23f0036 0x16f449284d1093e 0x12b45b443e98b76)) (q (w 0xfa442781b1105e 0x6ac43743e98b7a 0x280c4178db90f73 0x6845748063012e) (w 0x2da418f811913fe 0x61c66189b48fbf 0x3a0c04b8587192e 0x69c417886f095a))) (q (q (w 0x2da43ef884f0362 0x2ec49283d507d2 0x21fa00dc23f0036 0x204147423f8d36) (w 0xfa65c888d487ab 0x16c23efc2af15b5 0x9cc1d2480b8a56 0x16c24c4c37706f6)) (q (w 0x285a4cfc99f1592 0xef428a49b58d36 0x2946a349b78772 0x279615c83b49377) (w 0x1c8c1c949e7867e 0x1c8e04f87e08727 0x1d5a4f4c39110d9 0x94c04849eb87b2))))) (q (q (q (q (w 0x27b605282a48123 0x2d1251dc52b1711 0x36945a24a7d9b4e 0x2a4e4058a7d0b02) (w 0x1aac416848b1075 0x2b4624688368d57 0x2c5e4ca876506b9 0x15ac590c48d121d)) (q (w 0xa825a2c5b10b6a 0x211a160c2470582 0x20c25a3c34306a2 0xac44bd4b51891a) (w 0x2fd60078e1c9703 0x2992626cca10c59 0x122c4d04a6583da 0xabc04089b098f7))) (q (q (w 0x32d61cd8de69943 0x202e405856d14f9 0xabc53ec343104d 0x2f4a65dc3b30762) (w 0x15ac4184bd38562 0xe444b14cc3907a 0x1de45f04cd390fa 0x15fc2bd877c99f3)) (q (w 0x15fe1c486f28af7 0x21b267cc34b19f1 0x21ea683c90f02ae 0x1afa68bc87d16ea) (w 0x7326a3c5d50ba2 0x1de41a5834f0702 0x357624c835d12f6 0xf9e2bd83e70761)))) (q (q (q (w 0x1b3436884431855 0x1e8421c85609857 0x36762b48bb31776 0x6426d1c1671cc1) (w 0x270c6694da980ee 0x36c44a94dc78762 0x2c0088e2e9b9b 0x36a61d08da89bcf)) (q (w 0x63a6ffc0f50289 0xa4a70ec0f5073e 0xac4721473d8e7a 0x38be57d86749c4b) (w 0x572181c3030d9d 0x157a002c0050e32 0x207a0aec561183a 0x74a38cc1af036e))) (q (q (w 0x12145864e33822e 0xd0c29586c4961b 0x2e3e2678b8e9c93 0x392e27984fb028d) (w 0x66272ac3d90bd9 0x398608b8e5d811e 0x29da73cc1b712f5 0xd0c4684e7f872a)) (q (w 0x3a361a18c1e9d03 0x3c00580110f25 0x273c5d6877e9d27 0xe841cf84949d37) (w 0x3a7e0b08bac892b 0x377a607c1af181d 0x443bf4ea38476 0x21b2753c00f0016)))))) (q (q (q (q (q (w 0x133c34b4eab835e 0x24245164ead85c6 0x24da516c8ab12a2 0x3422757c9610ad6) (w 0x56c3774d0985c6 0x18e45ec415b82b2 0x3ac61388bf497b3 0x7b46d04eb3844a)) (q (w 0x17145bf86269d6b 0x23cc6fd88f696ff 0x23dc11d895e9d6f 0x33f667e88f69d73) (w 0x21e275dc5db1b91 0x6d442e4d219a42 0x139e00884e69d7b 0x256a753c9531d4d))) (q (q (w 0x14f44264ebf87b2 0x139e49984e69d83 0x3b04246853d1039 0x379a761c5b10b66) (w 0x6cc40f4de7906a 0x146a0d9ce2d107e 0x14f442f4e2d8f36 0x267e2d2899e9d8b)) (q (w 0x2472763c53d1091 0x3692764c86d0b02 0x3b2e2da85b10ad6 0x3b364b1858110f9) (w 0x3b2c761856b1d89 0x3b04245897c9d9f 0x3b062d285b10b66 0x1b42768c16306f1)))) (q (q (q (w 0x1afa769c92d0a0e 0x20544c088130cce 0x3b5e3278dc89dab 0x330c49d8cef1689) (w 0x15425a2cec31d9e 0x2e1c4b145518792 0x16d42458ec899df 0x264c43c4ec38b62)) (q (w 0x8ec4b0423f847e 0x14dc3be4ec991f2 0x252a767c491092e 0x3a9c6f98def1326) (w 0x34c44c94ed985d6 0x18d276dc9a71076 0x2c6fa4edd84ae 0x26545794df5801e))) (q (q (w 0x243c2b6886c95e7 0x3b863008af29dbf 0x16ba689cd1311d5 0x15ac4e387ad1daa) (w 0x217c42e88510d36 0x38be71786729dab 0x2e22771c49d15dd 0x26543d38ec31d9a)) (q (w 0x3b3631c88129d87 0x29ba749c8771d25 0x22455a4ee582c2 0x3b9e0948c30956b) (w 0x2f406184190099 0x1dec770877e9dd3 0x3bb60b0819c9dd7 0x2d4a777c09d0345))))) (q (q (q (q (w 0x9405c4ef18896 0x30f608d8c3c8173 0x38ea679c11919e5 0xe7424a4e3b8376) (w 0x4e62d18138892b 0x31b22d1c5a11a35 0x3746f24c6d8796 0x2ec62ce8bb09a37)) (q (w 0x325255fcdb1157d 0x6f46404c9583b6 0x37960de8df89903 0x8226c3c1691b0d) (w 0x174c324420981be 0x306e2e98c1a8c93 0x3aa2cfc59f1c79 0xf1427f40eb837e))) (q (q (w 0x37e62d08e1489ff 0x36022cdc59b1525 0x16745864a93878e 0x2c362d08d5a8b3b) (w 0x572141cdb10505 0x1234231415d8b42 0x36060948dbe9ab7 0x246c48b846f1325)) (q (w 0x36fe24e8eda9327 0x38561dc87ab11f9 0x24e271ec1c706f5 0x9dc5fa4edb9aa2) (w 0x38a44608a029de7 0x5ac0a885a5150e 0x3486690887a9183 0x186277ac1e30671)))) (q (q (q (w 0x4e230cc7a115ae 0x20e277bc6750f0e 0x3be611d8eb90566 0x153a77dce771451) (w 0x130477ec5bf17d6 0x4a45744eff96ce 0x35ae6b588e89e03 0x21a240cc8191c09)) (q (w 0x3baa781c8eb0aee 0x36d419c4f058c2a 0x2e1c6e04db58616 0x3aa42dd4f0795e6) (w 0x2b244024ea98b0e 0x15246354f09928e 0x219477e4f0b8b76 0x123c09c48658b7e))) (q (q (w 0x21965b388649e1b 0x198a4dbc9b711f9 0x55c49a4f0f8502 0xbc40e34f1190f2) (w 0x3c1e7838cee9e27 0x23a6474852b11d9 0x3c56493853310b1 0x26aa78bc69b10bd)) (q (w 0x24b44b0895d1b66 0x3c6e04f8dd89e33 0x35fe2df8d7f029d 0x3c764a3852b1259) (w 0x3c7e2f48023195d 0x37bc36086011c61 0x16c6404f219d4e 0x327664e88729e47))))))) (q (q (q (q (q (q (w 0x208a792c29708ed 0x2e4449c48239866 0x374e2bb8dd29e4f 0x354276dcedb1269) (w 0x353c14f4c939926 0x29dc2958e2a9a9f 0x24ac29589449c57 0x26046df89a09e53)) (q (w 0x393c4794dbf902a 0x35ea795c8f911ee 0x22c7364f2d83f2 0x3cc60e286629e5f) (w 0x304213ac2751dd1 0x1dfc4218ee986a2 0xd447834f338ef6 0x3b562d28d751daa))) (q (q (w 0x3b0a79ac3511085 0x2092761c167174e 0x5ac0cf4f3782d2 0x361c19c4f398136) (w 0x34aa6c3c2f10246 0x6d44214f3b836e 0x3cdc79d819f02d6 0x3cf60da88489e6f)) (q (w 0x3b52782cf351e09 0xd447704ed58d66 0x68279fc93510a2 0x361c7a0c1191e76) (w 0x1dec7278a269e87 0x23403684769c9f 0xdf44c98ec306f2 0x36fc63d87f308fa)))) (q (q (q (w 0x2364ca89a11702 0xdf419c8e731c15 0x3c1c5c087410676 0xbc405882b10e8e) (w 0x3b540468e4f0226 0x59c59d408d8162 0x59e4ca87f3047e 0x6bc0b38a851c9d)) (q (w 0x25ea046ced5011a 0x396c7268bff17c2 0x58c59d41679712 0x18140b381af10fa) (w 0xd3c1a587f30d7e 0x256c6fb8cef132a 0x22ac484895112c6 0x23676a80b1011a))) (q (q (w 0x3b644bd837d06e5 0x2e9c39182c1054e 0x11f40458993157a 0x26846df8c7b0fe6) (w 0x52a391c251132a 0x103c2098e3101de 0x11e41e883f91566 0x2640f181f90582)) (q (w 0xcec23e89930672 0x36fc63d87f30f76 0x265440a8f071342 0x393c359811305e2) (w 0x1c8e76a808d0e46 0x1c8c4c9ca851e81 0x3d0a391c08d1daa 0x258c7938cef0676))))) (q (q (q (q (w 0x23676a808d0e46 0x270c5c687391aa5 0x3c7444888fd124e 0x14d429585a50d66) (w 0x26543ec87650a72 0x2ffc3be47238162 0x201445189051b7f 0x18046e0860b0c86)) (q (w 0xac433a86730ba2 0x14d439185a90b5a 0x26543ec80b10a72 0x382e3598f288e47) (w 0x1c8e04685a50e46 0x180440387390d81 0x23f44938507171a 0x1fcc3598f1d1122))) (q (q (w 0x14ac2d289950eca 0x382c4c985390a6a 0x3b542d2808d0e46 0x6840318e4e811b) (w 0x8fc08c8db9033a 0x2cea391c2b1181e 0x8c439cc36b02a2 0x1afc2be857910c6)) (q (w 0x256c6fb83850da2 0x1c8c455890912c6 0x3b547958f070696 0x265440187f30162) (w 0x1c8e04687470dfa 0x14ac727c6b30035 0x1c8e04687231ce7 0x30ec34d866b0d9d)))) (q (q (q (w 0x25ea761c95d070a 0x1df40e68cb70702 0x25bc5ea84e90ef2 0x351c761860112da) (w 0xd3c1a58491092e 0x2e243f988030f76 0x265440a8f071342 0x3b666dc8f409d87)) (q (w 0x3b0c3f981af047e 0x2343918f2b132a 0x98c39c423f9daa 0x15e435f86cf10c6) (w 0x200c37e834b0afa 0x1d1c78388050fe6 0x256c48488ab132a 0x1c8e4b183851bee))) (q (q (w 0x1ce62b587a91661 0x234795823f0e45 0x2360468e731daa 0x3cda11fce770efd) (w 0x25c0d147239326 0x354c31b86dc8f53 0x1f6434c856506fa 0x26545ea8b8912f6)) (q (w 0xd445ab46dd8562 0x23405886dd10b2 0x1b743598d748dbb 0xe7472b46dd8b4a) (w 0x6bc0da883f1327 0x384236ec08d0dba 0xde41bb8257049a 0x2e025abc08d049b)))))) (q (q (q (q (q (w 0x2d5e0588b5706fa 0xde41bb82f10389 0x384659d86dc9bef 0x23060b186b31181) (w 0x2c52761ce1102d2 0x26345fb41218242 0xecc1aa87650672 0xdf41cd822f17ea)) (q (w 0x37dc1bd8e13124a 0x4846bc82f10d66 0x2c4158808d16ae 0x1b76761852b0dba) (w 0x14ac36e816b1b05 0x58c3c946dd9d86 0x2d5e0b58b1582d2 0x1b7636e81af1c22))) (q (q (w 0x4b449588191271 0x1b7442e819d01fa 0x9341be8e789033 0x345d68e9b1076) (w 0x206408c808d0dba 0x20664e28b82849b 0xe7440c8a8510b9 0x9343bf8df706fa)) (q (w 0x1dfa126c6dd011a 0x93440cc16b02d2 0x38b479f424d8dba 0x6c6ba86dd938e) (w 0x3f412685a5025a 0x25a454f4bf78232 0x68c044809d0d56 0xd2c2e98d9e92d3)))) (q (q (q (w 0x12444b6896f069e 0x276c3dd89c31aa6 0x20545c087650fb2 0x2a7e30082b1132a) (w 0x20724b4cbf712d1 0x6dc0da8b3b1636 0x1a745ea496992d2 0x1bc424b8a9f0a6a)) (q (w 0x2fde0588a9f8562 0x25a45fb88250ef5 0x360e59d884297ef 0x25a45fb81b5104a) (w 0x1de457b89c292d3 0xe041bf8567092e 0x2e244d08d9d0eca 0x54449a89951702))) (q (q (w 0x23cc4a489051146 0x9340588969153e 0x20fa54fc24d1ce6 0x68457bc1610232) (w 0x2a7c5fbc1b5035e 0x210a6cfc96900c6 0xda2708c0db0232 0x1bf437482911622)) (q (w 0xcec1d4848b0e82 0xac477086f10e8e 0x21e2588c07d036e 0x684588877b02be) (w 0x6d470881af02a2 0x2a7c0588e731b3e 0x35724b4c24d12d2 0x159c73b883b13a6))))) (q (q (q (q (w 0x26845c48441138a 0x1d944a889091156 0x25f254fc939132a 0x169418f852b13fe) (w 0x93447b80b1153e 0xc045f04b1192d2 0x303c0be87790762 0x271429a85390706)) (q (w 0x22ac0b08a9f10fa 0x1c6c3b289511212 0x54449c8d9d132a 0x25a458888f70162) (w 0x20943bf417d849a 0x2e240af89c48603 0x1dfc1808a9f9ce6 0x5f64b4824d02fa))) (q (q (w 0x21f441d8db9047d 0x25a40be81af036e 0xcc4752829c82fb 0x9446c5837b06fa) (w 0x8fc36e801a847f 0x277c07e81191aea 0x5f42d2809b0346 0x31ec76f8b88847f)) (q (w 0x2acc6078878849b 0xa9415081e3054e 0x11dc23c806d07a2 0x16941268d13013e) (w 0x11f45c488150f76 0x9b46a8409f9342 0x1df465b86f312f6 0x2f541a7834b09d2)))) (q (q (q (w 0x18044b6896f1dc2 0x351c40a87bb0fb2 0x6a126c9950fe6 0x58404f852b18fe) (w 0x93204fc06302d6 0x26845c48491092e 0x8fc04f817c849b 0x4419d8de0813f)) (q (w 0x384c1be839b0762 0x24941788df70242 0x1acc090ca03109e 0x1d94126852b0a7a) (w 0x125c1f3423f932a 0x26845c48765056e 0x249a14ec99512f6 0x83414e852b0d66))) (q (q (w 0xe741cd8bf510f2 0x37dc1bd8e1306fa 0x25244a5877b05e2 0x8fe11f88a3120a) (w 0x2a4214ece730499 0x11e41e8851301fa 0x11f44d389170132 0x271c4d08c7b0f36)) (q (w 0x2a4448b43018036 0x39cc180812718f6 0x23411f829d0ef6 0xdea046c09f02fa) (w 0x2fba093c25305e2 0xf443cf84790f4e 0x1b9420f8cb90ac6 0x9342958d78847f))))))))) (q (q (q (q (q (q (q (q (w 0x23404f81690ef6 0x264553823e813f 0x268463d89a7122e 0x2347398151126a) (w 0x5f404f829d124e 0x6d46c1408d8d66 0x37da11fca81013f 0x209411f424d873a)) (q (w 0x20fa11fc08d02fa 0x3d040b081af036a 0x3d04782429d801a 0x291c0a2430182fa) (w 0x2540d983318292 0x36e419c81a103f2 0xc0406f80db01ae 0xa742958ee10676))) (q (q (w 0x6ce0be808d047e 0x1dec0d78db910f1 0xa743918e4f0366 0x2360be808d047e) (w 0xf6423e8cb11235 0x3ca428989a107a2 0x277c3cd80fd1256 0x169404d89c70346)) (q (w 0x382c4d041b392b6 0x68c54880950d56 0x16940d9877f0246 0x5fa0d9c08d02fa) (w 0x303c261871b015e 0x371441d8383132a 0xe0c5c1885d0232 0x23dc43e8939138a)))) (q (q (q (w 0x2be0a8816b02c2 0x2bc3bf8169153d 0x2be046817d0366 0x3af40d78ed910f9) (w 0x2360be808d015e 0x1bca057c3030761 0x26c4ef417d8702 0x4642f98e9882ff)) (q (w 0x2e242958d75121a 0x342d28a6f1776 0x1eac04e89cc8367 0x32343cd847d10da) (w 0x21bc29589c71342 0x214211fc56d10f2 0x2745d081a30232 0x243c61a8d88853b))) (q (q (w 0x1fcc3cd847d053a 0x14ac4e389a10eca 0x6cc11f891f132a 0x18427e81928367) (w 0xde41bb830f0d5a 0x3b2c2b2839d0db2 0xa764ca87a71712 0xa740468ee50365)) (q (w 0x6cc59d8d751cee 0x139a14ec5a5011a 0x1c5c3f08e010586 0x22f2180c2510136) (w 0x20c41a88301162e 0x39dc59d829d10a2 0x6ce359808d0366 0xa760df81c10d2d))))) (q (q (q (q (w 0x1a4c269844305d1 0x141c1c586191026 0x2b545d98ed31e3a 0x23f44ca8803102a) (w 0x1b465543019246 0x22e0458c848607 0xc021f3caff1b69 0x14e449389290b8a)) (q (w 0x2e245dd852b0a6a 0x280a274c5a51592 0x13f62d28e291476 0x13f41788c5309d1) (w 0xba227ec35f063e 0x320c34b83fd0d3e 0x1714267850d0192 0x3abc496895d144e))) (q (q (w 0x38546a385670ad2 0x1e6c5c489a11722 0x205456a8981138e 0x17141808bba8be7) (w 0x3c7449389290ad6 0x17cc29585350a72 0x17ce2d2831f0603 0x17ca30cc4cf1391)) (q (w 0x1acc1af84fd049a 0x33e41d844fd8366 0x14341be83fd12f6 0x24b44578df7099e) (w 0x38546a385670ad2 0x1e6c5c489a11722 0x1d9440a8981138e 0x30ac5dd45f3932a)))) (q (q (q (w 0x248c28386dd8ad6 0x14d429c8f1d11fa 0x2c42d285f30a56 0x345a2f9c9951006) (w 0x15b423e897b054e 0x35d238dcb891342 0x37dc1be871b150a 0x17cc58281c5049a)) (q (w 0x23433284fd0c2e 0x16940d986b31442 0x49c1298e3c89fb 0xc062d28300824f) (w 0x7e45f6833b0459 0x11f443683b1058e 0x32341be8e930ede 0x37dc70987471342))) (q (q (w 0x1ef4178886f10f2 0x2e242b28e290ada 0xd7c1808b730b4a 0x6cc0468127063e) (w 0x49c180824d09fa 0x13f418f835f0366 0x14f44568120845b 0xc7c180822d0a56)) (q (w 0x6cc27e812706be 0xed413283b08243 0x1d942b4890b1a5e 0x2e245c88af3133a) (w 0x1acc090422d932a 0xd3c30281668243 0x1a6c5c38b8d0d7e 0x26543b288151302)))))) (q (q (q (q (q (w 0xc641e28b4c82cf 0x59c49d8c530c9e 0x2e244d0856508fa 0x22f4359891f0a56) (w 0x225449888ff011a 0x287c49a82f11266 0xba2126c1210366 0x15e435f86930c0a)) (q (w 0xce2174c69b171a 0x21440fc83550226 0x2dcc7098ba10022 0x309c23e82e91276) (w 0xd7c18f8b891342 0x324499893111fe 0x2b544c085c505e2 0x1f244ca8765102a))) (q (q (w 0x247a174c9351766 0x24dc174852b0d66 0x287c046824d024e 0x2f02090c1210366) (w 0x318c1e88db3083e 0x3b24757895d0f56 0x2132093c9c70f36 0x21620d9cc711676)) (q (w 0x2fb40d9824d9676 0x2e843d583d10f7a 0x15943cd89950eca 0x49c4e389a108fa) (w 0x2e445c488151302 0x484058801b0a56 0x156c08f4127811a 0x35843138c1b04da)))) (q (q (q (w 0x25741a5834f0b8a 0x3b241168eaf115e 0x2e445d987c911f2 0x49a0d9cb890ad2) (w 0x1cdc0d141278d66 0x1e6c28d80fd1442 0x1acc00d852b138e 0x2a2a093c121024e)) (q (w 0x271c3cd851b01fa 0x2792116c01b0a56 0x5fc11642e9869e 0x2222093c1270242) (w 0x5fe0de81bf1786 0xf3a0dfc2af13ad 0x2e5c4f8422d9546 0x26042b2847d1136))) (q (q (w 0xbc640a8b891342 0x432180c2c71e59 0xff453c870f1742 0x13f628d87ab0042) (w 0x156e70a847d1a8e 0x6fe42d81bf1039 0x3b5c58282731929 0x1a6c1c287388be7)) (q (w 0x1d945d08d828e37 0x268423e89950fe6 0x11345a647238a56 0x2fb423883c30796) (w 0x11f418f84fc8e73 0x385439180c91a8e 0x1fcc3cd85670ad2 0x271c5c489a10eca))))) (q (q (q (q (w 0x6c295808d132a 0x289a093c121024e 0xa8a27ec88b0e36 0x1c6e16381f91bc6) (w 0x1d4c3de80110866 0x1c8e327862d007a 0x22b61e484a10459 0x1b764ca88030db9)) (q (w 0x1b7a093c6b3024d 0xbd617a830f0616 0x179c23883d9121d 0x24d433f85ff0076) (w 0x318c311841f0c6e 0x1f2423e823b0b8a 0x2ecc4d089370f76 0x59c49d82f1102a))) (q (q (w 0x24d444a893111fe 0x218a185c52b11d6 0x2e3435f86cf04d2 0x15e434d83851876) (w 0x265440187f30eca 0x22f64d08b890882 0x17a424c87791c75 0x22c431883115e6)) (q (w 0x1324311822f046e 0xbd434b86930c6e 0x225449888ff05aa 0x205456a87bb0a56) (w 0x17144758bb30f92 0xf6439c890e8117 0xce40f189ab07a2 0xbdc1a9808b0232)))) (q (q (q (w 0x2e84273893710a2 0x22f449d8b7305e2 0x1fcc2b2844108fa 0x26545c489a10eca) (w 0x23ac49a889511fe 0x2c450f83010a56 0x22e046801b0616 0xbd616381f9053d)) (q (w 0x10d41ec8bd1121d 0x13643de89ab078a 0x3bc19c80e303c6 0xbd400882ed06a6) (w 0x97449b88510226 0x24ec5b982f11742 0x1d943f9856508fa 0x26545c489a1117a))) (q (q (w 0x24d4499889511fe 0x3400d852b11d6 0x3be3298cd881c7 0xc2c05880e30115) (w 0x484093808d0036 0x1d9440640e38d66 0x71c6294113932a 0x49e1878c9a8243)) (q (w 0xbb620784130295 0x287c178cb91144d 0x13a448f42f582d2 0x1acc17a852b1b46) (w 0x5ac1af80e3063e 0x59c49d42f581c6 0x6cc6a388ff126a 0x5fc73989950fe6))))))) (q (q (q (q (q (q (w 0x23433282f50162 0x3c620b3c0e302a2 0xbd404586e51722 0xa940f1806b001a) (w 0x38c034816700c6 0x59e17a8e730d66 0x267a0bfc4fd143d 0x59c0bfc17f02be)) (q (w 0xbd473980e305ea 0x280c267859882cf 0x267a0d9ca1f144e 0x1f940a881b302ca) (w 0x248c36e41b39442 0x14e448f850711fa 0x6cc78e852b0a6a 0x185c33285a50d66))) (q (q (w 0x6ce0718167011a 0x59c51087e501c5 0x39cc07181b302fe 0x230407141678366) (w 0x35e20bfc0e302d2 0x5fc29580e302d6 0x22a0bfc0e302d2 0x38c0bf816d047e)) (q (w 0x1ce2045cb890d66 0x1e6c23e850d07a2 0x271c4d084cf111e 0x287c3bd8d79191a) (w 0x234071808b02c2 0x4b45f88d788117 0x22c0d9c52b0036 0x2c2045c17f01c6)))) (q (q (q (w 0x18dc0538c0f1a42 0x1a1433f8d85054e 0x8fe39c803b07f2 0x6c18585670ab5) (w 0x2c8441842f58882 0x974722880b0603 0x8fc17a80b116e6 0x1e6c3e48d1308fa)) (q (w 0x26843b287a70fe6 0x26544e38bb31712 0x57c35985a50036 0x340b3808d063e) (w 0x38c0458e730192 0x25dc19c408b82fe 0x2afc2b0829509ce 0x2f8c3d3871b0f3e))) (q (q (w 0x14ac2b2844b0b62 0x6c06f80db0e46 0x336420f86b3038a 0x2c142f987e50c5a) (w 0x38c0a8808b0c9e 0x5fc04681671442 0x1ac03186e48117 0x59e235843281c7)) (q (w 0x5fe0db81b51039 0x67404f81191636 0x2c5204fc08b104a 0x2fda11fc16b035e) (w 0x2eac44742f580c6 0x6d464680131c22 0x6cc3bd8a1f036e 0x21b20d9c2f5047e))))) (q (q (q (q (w 0x21e440f8c8d012e 0x6840d781b710e2 0x6cc29580db02be 0x22c11f8e4f0116) (w 0x17146ef408b813e 0x6ce19d8ef4813f 0x2da4003851115d1 0x8040528b1e85eb)) (q (w 0x126623780e88617 0x132649a85a1122d 0x246a17ac6b305e9 0x20c226cc9390b42) (w 0x16843c044e98b42 0x77475d446f88de 0x29c67244fd8bae 0x108c51a85b88a23))) (q (q (w 0x16664088b128ab7 0x255c6f68639130d 0x67a36ec601129e 0x27417a871b81c6) (w 0x20940b4801a8e47 0x1c8c01b82f51406 0x1acc5b442f58d66 0x150c11642f585ea)) (q (w 0x1764234422d8a7e 0x12ac11644698ffe 0x1c8e2de8422845b 0x1e062ec85db0cfd) (w 0x12ac3c0822d0ab5 0xcd41bd422d8846 0xdf450780e88ab7 0x1ffe1bd837905aa)))) (q (q (q (w 0x202e47385a111d5 0x203649d85a11239 0x20b2190c09d0641 0x1ac417a44e989d2) (w 0x21b42d0887085eb 0xe442378a5a917b 0x25a62298c569183 0x267e2dd898796aa)) (q (w 0x1b764a586dd12a5 0xa3c339822f1a01 0x1fbc3f58741158a 0x269e2168b548fd7) (w 0x28c45a6865116a9 0x27263ac8543134e 0x253c7908b0118a1 0x7640ee895312ae))) (q (q (w 0x18045ec49cd83be 0x255c6f6894b129e 0x2304406495792a6 0x277e0f689e09183) (w 0x30c24f2c1ab1039 0x69c4604a0f8256 0x28ee17a8b609183 0x22f22d0c5a1126d)) (q (w 0x28d45aa858b1182 0x1d2c1a38521149a 0x1c8c51d84230a8a 0x16862d089188e47) (w 0x3712460c2d913c1 0x1bdc0ce4a3b8236 0x108c39185be948f 0x296e299884c8e47)))))) (q (q (q (q (q (w 0x207a391c72316d1 0x256a54fc1a70362 0x2c0a4efc8e113be 0x21ec43c86390c02) (w 0x1a6c50b839119a6 0x2fac28b8aa09547 0x145e39184230b7e 0x1d2c1a387811399)) (q (w 0x16fc2de85450aca 0x145c1e588db1106 0x145e39182f50846 0x3394548816919c1) (w 0x32c41f783f10a32 0x108a4e6c2f5014e 0x1b123aec5170eba 0x230c1a381ed1346))) (q (q (w 0x14842a289cd0e96 0x171430085bf0b7a 0x220c116894b12a6 0x1d741e588db129e) (w 0x1c8c17a84230a2e 0x24e42bb8aa2845b 0x20ec0d5887d12c6 0x279441f451790fa)) (q (w 0x20ec0d8885c8ebb 0x20f46cd881e9107 0x4ac28f48c39a62 0x31324e6c3f11347) (w 0x16f4510872308ae 0x269c518853f16aa 0x2eaa4d3c4230e46 0x146604b84790a32)))) (q (q (q (w 0x1dbc28c8cf11069 0xd1c4a58af90ffa 0x1e0442b8ea70d5e 0x77c0ec81dd11b6) (w 0x38642908545134e 0x1c8c11682f50846 0x14660e88f30845b 0x11dc5e5809d1405)) (q (w 0x3bf42de8a85022a 0x294470c87230846 0x8b401b82f50176 0xb5c1f689a2845b) (w 0x2da42a183c509b6 0x150c2df43ed8846 0x108c1168b690e47 0x8b439184229347))) (q (q (w 0xabc0d889b08e47 0x3741be837b045e 0x5a4417819d19ae 0x29241c68b7900fa) (w 0x103c1908cb108f2 0x2dec2df84ff10ca 0x108c4fa87230176 0xdc11683c705ea)) (q (w 0xe444da422d9346 0x13fe0e48518871b 0x2fc062827b00f5 0x14661c88a4a84f7) (w 0x4a391c9df1191 0x3a4441c48c98362 0x209c74888e09347 0x75466249a791a2))))) (q (q (q (q (w 0x24b24d8cb1f04ba 0x21bc494892b0a32 0x52411380b88a33 0x16dc08d89fb140e) (w 0x147a113c22d0846 0x26d609581a1005a 0x5ac0cf80650ffd 0x202c5a189b505ae)) (q (w 0x11bc45e84ed15da 0x28d45dc83cf101a 0x159417a8b61149a 0x8b422884230b6e) (w 0x1abc26485a10b8a 0x291c28f47ff96d2 0x277e11684230b6e 0xbd404d8d271501))) (q (q (w 0x310430d8b6293cb 0x4941f689e50236 0x136427489df01fa 0x1ffc25b84b9081a) (w 0x16845b486af0992 0x8b421182f516c2 0xaf42a98cf087db 0x108a25bc22d08fa)) (q (w 0x15142dd45538b76 0x136429087f68c37 0x108c1a38c750b76 0x29345b4822d08fa) (w 0x1fde40682f516c2 0xb5a30dc61b0845 0x1ffe5b481250256 0x186c5b1899f0fed)))) (q (q (q (w 0x8b421186af0992 0xfb452685a116d2 0x12b4255851687db 0x145e116842307da) (w 0xaf461f8aa31b81 0x2d1c54f85171186 0x12b4255847d05ea 0x4c4116842307da)) (q (w 0x148436e8b548b43 0x12ac357849f08fa 0x2cca36ec22d0846 0xedc5bd886f09a2) (w 0x247c5288423096e 0x13d451743b7806e 0x2ee42dd44b797f2 0x108c252849f16aa))) (q (q (w 0x28bc28b44f5845a 0x23841a18b5509ea 0x12ac24f82f512a6 0x1abc116842307da) (w 0x1684113874a8a2f 0x255c39d84f509f6 0x11f436e85bb0aca 0x8b421183ed0956)) (q (w 0x6ac61f44f58d5e 0x3a347498601057a 0x7744a588350b1a 0x28bc2dd81df03b2) (w 0x108c256847d05ea 0x1d4c5aa45a1845a 0x8b424f85a10b6e 0xfb428b84f50846)))))))) (q (q (q (q (q (q (q (w 0x2d5451744f58d5e 0x293c1a183b68a2f 0x2df4494849f05ea 0x1cec256882f0956) (w 0xdc21183ed14a2 0xede27a8a25045a 0x1cec1db8a35096d 0x12ac24f84f514a2)) (q (w 0x8b421183ed094a 0xfb61288c98876f 0x6c445e8e8509d1 0xe142378a17034e) (w 0x20342b2822d0846 0x2d841a3880b149a 0x155a25bc74b05ea 0x170c0ce8ba302a2))) (q (q (w 0x2044591869301fa 0x1ff43f987550dfa 0x154c290853f0d86 0x108c1a3846f05c6) (w 0x2d8c25b83b7045a 0xbd45b08a4d16d2 0x5ac58d44b79016 0x1f9439b819e89eb)) (q (w 0x13b44da82d70aaf 0x2c0c30084d905c2 0x17242648be30c6e 0x16dc2288b430d5e) (w 0xedc11684230aca 0x2d841a38a4d16d2 0x1ffc68e42d785ea 0x95c3a082b3051e)))) (q (q (q (w 0x13642748c41045e 0x114c54786330ffa 0x26cc36182e11a92 0x108c290853f16aa) (w 0x29345b483b7045a 0x11bc16b855308de 0x20345b18b61068e 0x68a16bc4b705ea)) (q (w 0x12de095846f8146 0x10c40d0812509fd 0x13b444b89cd08d6 0x12ac1db85bb0e76) (w 0x127c5aa822d0846 0x294a264c423045a 0x1d7c21881250256 0xf342ed86630c5a))) (q (q (w 0xedc2e484c903ba 0xb5c25284ab093e 0x2ec264c22d0846 0x38ba26cc2f5006e) (w 0x1a4c4c682d90fb2 0x170c15987eb051e 0xdec6378105045e 0x337c03e846b014e)) (q (w 0x280c0b4819d033e 0x29c4252849f08fa 0x2df451282f511a6 0x12b441788fd1122) (w 0x1364492873b09ba 0xedc16b84230956 0xdc2648507045a 0x6942bb8d9a820b))))) (q (q (q (q (w 0x4140518cad10de 0x234c42783470a0e 0x20bc512891f05ea 0x136401b84c9095a) (w 0x41611682d70846 0xb8463a84fb044d 0x225a113c423045a 0x172430d8b650866)) (q (w 0xedc0d0819d00c6 0x89c08d84230a8a 0x89e0828b69149a 0x51c0a6831301f5) (w 0x147c37b861a85af 0x46c4fd819d08da 0x108c082822d0a8a 0x29c427f44c9844e))) (q (q (w 0x1e4426480bb150a 0x12ac1db810505ea 0xdc1168423044e 0x89e1df8c06820b) (w 0x414211899f0459 0x277c2ab87fe8993 0x132451a85c9081a 0xedc082822d0846)) (q (w 0x5b2264ca4d16d2 0x1d7c0cf812506e2 0x18b4317846b0862 0x17740ee85db0dae) (w 0x16dc2c68a2f0bae 0x13240828423045a 0x127c28b43b7876e 0x4141db8753045a)))) (q (q (q (w 0x3c21dbc4230992 0x132411684a5124a 0xdc1db81050846 0x33c415e89b888d7) (w 0x11ac62b8637068e 0x20bc51a8a3d109e 0x2494469891f16fa 0x11f417a8037076e)) (q (w 0x129425684ab020a 0xde11684230992 0x21a2082ca9f0eb9 0x2652116c849034e) (w 0x2c3449d42f5806e 0x20b21dbc961123a 0x20c2211c911036e 0x6dc41c446b836e))) (q (q (w 0x21440d38870893f 0x13660da885a8993 0x164a274ca131771 0x250a28bc3c3078a) (w 0x6c4419449f893e 0x28a20bfc17f10a6 0x7b439e4553836a 0x114466745a1806e)) (q (w 0x198e0db88368c37 0x1b76487848b1271 0x3a4239ec4251731 0x12e42df474b8c02) (w 0x136626c89428ebb 0x8ec0ab83830eb5 0xdc4a188731c46 0x178632785e08ebf)))))) (q (q (q (q (q (w 0x20c23f5c3c31965 0x6bc43847f78356 0x1ffe15883ae8ffb 0xed2405c5431469) (w 0x13d440e480d968e 0x22f60d381ab1086 0x1e4c0b58b1b153d 0x41245ec8bd107e)) (q (w 0x22f409581a1011e 0x27a448e48bd9686 0x20dc0f688269187 0x255e1028c649297) (w 0x16fa4cac16313f1 0xdf44cc499f8a8a 0x23824dac3b1054e 0xed24dcc95b03da))) (q (q (w 0x3aac48849b5936a 0x277e01b8b8a939b 0x29ec32784091699 0x263e01b898e93cb) (w 0x16d2286c0370a19 0xdc2d845b5806e 0x158601b85608b63 0x15722afc0370abd)) (q (w 0xdc2d9455d806e 0x16be01b85ae8b67 0x1452289c0370a25 0xdc2874515806e) (w 0x158e01b85628a1f 0x118a4edc03713b5 0xdc2324463806e 0x118601b846088cb)))) (q (q (q (w 0x2aaa233c03708cd 0xdc5c449e9806e 0x28f601b8a74944b 0x2f12524c037170d) (w 0xdc5e34a4b806e 0x288e01b8a22949b 0x201a4cec0371339 0xdc3a34807806e)) (q (w 0x205601b88148e8f 0x271a527c0371765 0xdc37049c7806e 0x286e01b8a1a8dc3) (w 0x2002528c0371785 0xdc4b54801806e 0x2c601b80b092d7 0x30ea53ac037194d))) (q (q (w 0xdc4d04a9f806e 0x102e01b840a9343 0x22d2394c0370e51 0xdc4d548b5806e) (w 0x2a8601b8c829357 0x2f224c8c0371321 0xdc6b44aa3806e 0x2bb601b8bba9557)) (q (w 0x349257cc03717a9 0xdc4094b01806e 0x201601b88049027 0x1d6a4cdc0371335) (w 0xdc721475b806e 0x2c4601b8e7a9607 0xf8a569c03715a5 0xdc4bf43e3806e))))) (q (q (q (q (w 0x1fa601b87e892ff 0x130a4bdc03712f5 0xdc63144c3806e 0x2c8601b8d04962b) (w 0x47a532c03714c9 0xdc760411f806e 0x2d8601b8c0e9667 0x2e025b1c0371c49)) (q (w 0xdc5024b69806e 0x2de601b8f06940b 0x33ba5bdc0371dc1 0xdc7664b7d806e) (w 0x2e0e01b8f089703 0x356a5c3c0371b11 0xdc7754b89806e 0x2d1601b8b449717))) (q (q (w 0x2ed2579c03715e5 0xdc4db4b97806e 0x22e01b808a936f 0x23258bc037162d) (w 0xdc63d408d806e 0x13be01b84ee9747 0x44a378c0370de1 0x1e8c4e34037806e)) (q (w 0x2ece15080b08227 0xb825dac79b0a25 0x55c3ad4bbb8bae 0x2f0633e85be8eb7) (w 0x2f0e150802b0415 0x19de258867717c5 0x2f1614f8ea10541 0x2f1e212859f1251)))) (q (q (q (w 0x2f2649a8139123d 0x14de29b853b0ef9 0x16ca5eac2830b7d 0xa325ecc47f0ad2) (w 0x2ffc0574bef8422 0x3332057ce5b0de6 0x16046cd4bf18cb6 0x8ec63c896697eb)) (q (w 0x2fbe5f78e6697ef 0x73419e837f075d 0x7ac11882390dde 0x1d04148828f03ca) (w 0x1eb42d74bf98ede 0x31a603c52b138e 0x2fa063c14712e2 0x26c6474187830e))) (q (q (w 0x16ec55b8146981f 0x2c660b58b18956f 0x36f2618ca6b149d 0x1dbc3a34c3b801a) (w 0x1c40b0818c987f 0x313611d8a509883 0xfde28f86af07ed 0x59a631c3911c71)) (q (w 0x9943794c658892 0xec41078bfe98df 0x1e842ae4c71876a 0x1e1c2314c7b8f2e) (w 0x133c4ef478795de 0x321626785629907 0x375a647c44b0865 0x96a007c00f0016))))))) (q (w 0x9c418184351e4a 0x196c13986de84e3 0x329e14f80b09937 0x273a5e1cbc3053d) (w 0x23da655c2a714e6 0x107c6424cb385c6 0x33163d18b0c9973 0x667c4d30ac5)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,1026919682631073927),(7,8412526041763293757582),(8,1026919682631073939),(9,657604719695413264),(11,3925385817382702699704222881551757502893400078),(13,14362820694),(27,1139531657909829664),(28,1035947225669755014),(29,1049465171377447046),(30,1139543212648267957),(63,1040440927074992270),(69,126456119214177),(70,1080990366688133217),(72,8670811983992216232071),(73,968388282986668167),(79,13355924651156800397354),(87,34714232175999839273933637430877191182432638091296),(88,1425454),(92,114910240563337),(93,117660227911766),(99,4624936612328326437093035213947016),(108,116560246309013),(113,8486466158036507517062),(114,10537255051),(116,1666395640982986802),(117,2028404386284037923462673126735878),(119,1085496718249025709),(120,1139536065151566024),(130,85772108693537),(137,347),(138,1026942225639629000),(143,32989308600346),(144,626468388938715869480406302854),(147,139102986346675),(155,129207784546474),(156,12322888959833724805134),(173,122407096840672632358789126),(174,7017961338679986557122570189225990),(179,941364485930737802),(190,123616354679162591376637986),(191,123155504037921),(195,66800826086393288456257672),(217,824256598410469415),(220,80273610948643),(223,747786511497275891038583717902),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(230,14905419600110310195234),(231,92918531571846),(232,95117554827398),(233,99515601338502),(240,194620672491619),(249,10846928735012546469894),(250,10847144907794660253719),(251,846779546430816403),(259,819750800968704134),(260,69520023853914703256576147),(261,1035927981128999046),(271,128104850071694),(275,32040297801453765893636102),(276,13577312602188029493265),(277,13892796551),(278,837755302798901281),(281,8412728729037709107342),(282,2170465435547780508135207559380998),(287,842258351462817825),(288,10994520702001000833034),(289,777516413555760094553181634604),(290,10994736881380184383498),(293,8486511180284925698087),(294,1035928529944756248),(300,837765199746654346),(301,1053937981860438154),(302,1053944578930204810),(307,212523165492200682788326650029407069528578917757329434),(312,8634013089031708352683),(314,435807186179695350994978324614),(317,62871669594184056575180936),(321,1085489020795486384),(334,24830951459),(342,1657386792527454249),(351,2271877479334687806636249575604240),(352,842269349196734606),(354,72543814313632103021019278),(363,65289816381322892860866696),(366,963853888912629777),(368,1085492869623087313),(372,175924612169745),(374,7416487435122425118868),(376,623965910684152492540360851488),(377,100067639189650),(378,413),(384,927820694585819217),(385,114363102224523),(387,127243722429311588778786836),(388,102816753819818),(389,70729798237272470224715911),(396,139104060408020),(400,129206576603275),(407,1058448729185902765),(408,55616786497414924738887814),(420,1441184319908610073),(428,1008892086827352125),(429,12550643862),(430,1441182670238515217),(454,563000534714548253),(457,2515266397298923014271456770277404),(475,104581381609634144050708506),(480,14794739153262386675778),(489,65289816507438526236926088),(490,11142189231282564972561),(491,33067857343278268256500813882572209388418291269666),(496,12027664488512367419398),(497,481918149437308975),(498,132506990485703),(499,467997858884264306003884032134),(500,6715177846115918069792),(501,132505044328583),(502,69520134529876093897367686),(503,7933036814229268979851),(507,65289927305010855409795206),(516,9335115476167445512380),(517,68723436568618),(523,131957033410728),(529,1008919575892967457),(535,163425616307353245215308726278),(543,226507180802136),(546,819741454247182390),(560,1504246261309063238),(561,1504246261309063182),(562,1504246261309030414),(563,1504245711217672206),(564,76171219020333936612565192),(565,79171347496993),(567,113809789468807),(569,8412526042313250930856),(570,936862535235256395),(586,1139514620849135674),(588,111834936401166702297595954),(591,1053965467771551777),(593,1026937277300465809),(596,500916249433730844048614312445708524388418),(603,118211392782471),(607,963823652813062173),(609,436899197002973213),(610,9335133493863080427692),(611,2028466291749516073564784185065478),(612,85772108251169),(616,1026944424662892697),(618,12470404365078758055954),(620,1053965468308422689),(627,98967590600794),(628,8892357587952935305373),(631,508960090112852000),(634,12550545547),(638,129207985717422),(639,9298240006262598221958),(641,11745280135),(643,138552827355222),(644,134706013634740),(646,1540279456911474758),(647,1540279456911474710),(648,932341339932147846),(649,1540279456911376406),(650,1540278906820018198),(651,138553499295945),(652,940910601039015845912944279638),(653,1540281106246066198),(667,123314123386405014953541657),(678,123159866687693),(680,1008925627301560472),(681,8264798946442770391065),(682,1085492868750647503),(683,15772434571),(684,114363102445713),(685,842273747041992855),(686,1558296054712647754),(687,1558296054712647706),(688,1558296054712582170),(689,1558295504352788506),(701,123314123386407213708361757),(703,123616354679154344234074141),(711,1139536064882999453),(714,481935193277063182),(716,227057540415538),(717,871585957584304634248542478368),(718,1585320401323024457),(719,827014676888993628745944915982),(720,463901001343385614),(721,12322906976431257542726),(727,1585320401323098192),(728,1585320401323098144),(729,1585320401323032608),(730,1585320401054597152),(739,1917155),(740,1859799),(741,1139526716819398811),(752,1139543212648112304),(761,9335137998015013798062),(764,15235342503),(774,13282160193960348811304),(777,128108541313192),(778,5608467799828595417175),(780,13651072556336153288754),(781,8892366596801457397960),(799,76473302905777058850865296),(800,8671005660219488985293),(803,11745304711),(804,277331515939561726010775109666),(805,3514641),(806,13429788193594314162220),(810,32340979549718945017839630),(811,139103993028781),(814,1135039063399416012),(815,1080994218401956012),(816,76171219020335037466517712),(817,1035907085978312737),(822,86321730314382),(827,72846451650959024357777614),(853,1080977169931051089),(854,16443408564),(878,1080977166776877137),(880,424),(881,14351864145614343323654),(882,8486466158039661658246),(883,14499438098204019736582),(884,837748151007264784),(885,14315123789751604543522),(886,842258352066740240),(887,14942159955973048975366),(888,62129319837744),(889,15089887040847405711394),(890,3187027),(891,14832787611),(892,129204361674891),(893,2810167),(894,3547451),(895,1914089222441615402),(896,3350793),(897,3318029),(899,3318031),(901,1058448728514674830),(902,3547409),(903,3186967),(905,3318039),(906,71333338764784021524627473),(907,102816149790859),(908,85771571437601),(909,8486466158035635101830),(910,3514653),(911,14499591230488700059682),(912,14647165183078376472610),(913,93700606493217123155705906),(914,126034796609696959604080660),(915,14499591248083033849922),(916,563003285641232413),(917,10884029392041627942946),(920,3186987),(923,129207784038539),(924,8892384612298606108870),(925,1026944424327389391),(926,109412398870107956041179215),(928,3547439),(929,114363102478481),(930,12282175630),(931,432),(932,3187043),(933,1657386792192172049),(935,113813011087535),(936,129206173704365),(937,16980418780),(938,3547447),(939,13208332681418425950255),(940,1085491220020134095),(941,27808651491857247890653213),(942,123709555286161),(943,4746638506657526256267359355887663),(944,963870386016690230),(945,80273610948709),(949,123708548259985),(951,3547457),(952,3187015),(953,2028448957264014187361744988487686),(954,14647165200672710262850),(955,1085492868750647441),(956,14942313105852063088706),(957,1035908187906162790),(958,15052993570294320398402),(959,1080944184179867760),(960,16175112400),(961,1693417238075727897),(962,9335137998015148269772),(963,309519165923712745178675937294),(965,3481935),(966,3514703),(968,13892788359),(969,702641815480746012),(970,3383639),(972,3449175),(973,3514711),(974,562998335959924768),(975,3383643),(976,3416411),(977,3514715),(978,1053922586415644778),(980,113809789468817),(981,1540281106246066246),(982,3514721),(983,9335110972568891982024),(985,8634008574435555172495),(988,963856087935885329),(989,3449191),(990,139104395952333),(992,1139543211440201929),(995,139104060022955),(996,3416427),(997,14429569159),(998,3481963),(1003,14942313108601580388418),(1005,819708464736944157),(1006,792729753094414482),(1007,1441182120482701329),(1008,96218677321870),(1010,129207784136843),(1011,111229477380744087111344231),(1012,563012079788089376),(1013,123160135016604),(1016,114363102478407),(1018,56826413423925238221193362),(1019,79170877267997),(1020,100949254004974105169363023),(1021,71333560152741101678542877),(1022,85768417263649),(1023,1441214007192518703),(1024,114860719424487787185266717),(1026,8389361724),(1027,563013732679909480),(1028,842269349062525062),(1029,9335079445721964552407),(1030,1441251946517626912),(1031,103375480398456633684475911),(1032,3383667),(1033,68727262249052),(1034,420),(1035,1026919683100868776),(1036,1080966725309087856),(1037,1441184320109936669),(1041,2329668603827925542803029412029136331589442111276283396130),(1042,12282183827),(1057,684627416971264024),(1073,259998541189180248672323338274),(1074,8634089654073933029528),(1088,103366643761291),(1089,1080947483117223969),(1091,819735405792378934),(1093,837749804301860922),(1095,927821796849270862),(1097,7896048721899956518998),(1099,9298240006267967611082),(1101,1139544862318485724),(1103,7896026202252887867535),(1104,125903880405126),(1106,1053937981860438171),(1108,8633918497494601515146),(1110,76473450457222095818039496),(1112,1135006073687965820),(1114,12765561280206010277917),(1116,13872960449809457414240),(1118,968376734692081697),(1119,57128644878783260614418486),(1120,170427993727014),(1121,1135020366264647741),(1122,819738151819616310),(1123,1058448728716075162),(1124,5387097863744825597977),(1125,94018647244934),(1140,1008923976758140986),(1189,8486322008206566809616),(1195,1040428282691068039),(1202,2176968032515577323546),(1203,13429788191944845393964),(1204,1139531666568126669),(1205,1504253408134668358),(1206,196819561537603),(1207,196819561537571),(1208,125359158403281),(1209,1396146124410445865),(1210,16617195862012337906097615703833329682),(1211,139104060121269),(1212,1035951067181686880),(1213,4026925088),(1214,1080987066072694873),(1215,563012083009585200),(1216,3449209),(1217,3088705),(1218,522474735138111520),(1219,76472970819353783857504465),(1220,9298001285247925452954),(1221,1026940026482163865),(1222,3383599),(1223,4280081524847911829536),(1224,4280081522648351703072),(1225,16980074653),(1226,118210050629785),(1227,83568923975735),(1228,846779546095444138),(1229,32989308665882),(1230,7785349176),(1231,123709488234649),(1232,53332220182560),(1233,111229809129352856005836879),(1234,3383611),(1235,111230030769542853118722102),(1236,3481959),(1237,58830784872486),(1238,2150183021712667094620374800023562),(1239,226507180802104),(1240,579416089308092343225110610058),(1241,1026940026280878283),(1242,11806758476523107713056),(1243,188030850195478),(1244,8855473083357954695207),(1245,1040445325188653191),(1246,2515288693821595256373964144181282),(1247,11142297321521979711530),(1248,309519165923712734181814820878),(1249,1441214006924009504),(1250,1080949679992873053),(1251,428),(1252,596758131740184380453814927567),(1253,1080949679992578107),(1254,1008919576698273825),(1255,131953073455153),(1256,113811266068646),(1257,131951059410991),(1258,936862532081139847),(1259,11142315338119512449038),(1260,13577312593941759467568),(1261,15200626076826246447136),(1262,1013423728900579470),(1263,50583642456090),(1264,170427993702438),(1265,1441220604195176496),(1266,9335137998015282348220),(1267,1441182120080048145),(1268,68722698223645),(1269,108202661326189092844003375),(1270,932341341542989959),(1271,2629947),(1272,1139543212648366288),(1273,1139543212648317130),(1274,123709018415257),(1275,132506252411087),(1276,14429667481),(1277,14429659278),(1278,9335137998564903846064),(1279,84672663699510),(1280,13892968602),(1281,963850593868234838),(1282,32989308706842),(1283,1013428123927216264),(1284,6715258910908740976686),(1285,9297816617319285096494),(1286,6715272446999947296814),(1287,14429593735),(1288,2892097),(1289,132506252411081),(1290,3449143),(1291,4612208486565724749856),(1292,562999984421838865),(1293,522465391034163225),(1294,3416379),(1295,80273610948698),(1296,1884387),(1297,4612208486017445355549),(1298,53332488683552),(1299,1134987379708313724),(1300,1008886590141939808),(1301,837755852756664378),(1302,594245071879327059109264850984),(1303,1139536065151566031),(1304,1040449725382910154),(1305,1139536065151492249),(1306,1139536065151606984),(1307,9334894774494990540970),(1308,6369444191570174142607773384761394),(1309,118209245290641),(1310,3579082729847909646368),(1311,139104060145844),(1312,3481903),(1313,4612208495364770594872),(1314,8264798949191549976654),(1315,14832787606),(1316,8389328952),(1317,30790016974870),(1318,47832447205401),(1319,416),(1320,32438948806682),(1321,7822338331537795268742),(1322,9298244509316563935374),(1323,9298244509318241452204),(1324,3383607),(1325,927825092095434830),(1326,2629943),(1327,10067550355),(1328,3088727),(1329,1612345298024587305),(1330,463901001410535438),(1331,117659958689849),(1332,1008923976489705526),(1333,3416445),(1334,123157516910649),(1335,13892796555),(1336,13893066891),(1337,113811266068650),(1338,846849518089030855946956030024),(1339,963869287847886934),(1340,14315123807345938333762),(1341,16980418748),(1342,100065222270992),(1343,229255959691314),(1344,11745312907),(1345,10336018579),(1346,12550611091),(1347,102814740168794),(1348,1058448728581857446),(1349,96217603424395),(1350,113810661916807),(1351,1062978718233223343),(1352,113811198787734),(1353,132506252288153),(1354,963866538062061654),(1355,1414163272303042586),(1356,3383631),(1357,68010231755555856700014646),(1358,2842967),(1359,68723436552224),(1360,7785431122),(1361,53332488683545),(1362,1040432130981970062),(1363,126450683011155),(1364,138548934582331),(1365,53330005327897),(1366,1035930179346415677),(1367,1163287),(1368,1135035759427665981),(1369,1612350795918393382),(1370,13624287371),(1371,68010047157495888950247560),(1372,1053965465020031072),(1373,16443449524),(1374,932347939015483531),(1375,1085497268004847784),(1376,125909115543766),(1377,132505715417264),(1378,3481969),(1379,13893157003),(1380,138553498763357),(1381,1135039063399211180),(1382,1080987070167130256),(1383,1040445877024571527),(1384,8486150848334338334799),(1385,7708172341677700124820318760296474),(1386,3449203),(1387,3416435),(1388,8634008580482332213386),(1389,175925551824928),(1390,8302030241399103266870),(1391,12416630957),(1392,208915598639164),(1393,102265051635847),(1394,1035927975893524519),(1395,1666385743700254775),(1396,13892763783),(1397,134705275699380),(1398,53332488618016),(1399,13577366650333239574576),(1400,10537320595),(1401,6980042808),(1402,102814606057614),(1403,6752206471942394576920),(1404,63779258556504),(1405,309519165997612314212440637474),(1406,99517547561103),(1407,102816753819802),(1408,827014676003959742973000204302),(1409,3691380768),(1410,1139543212648317098),(1411,1859767),(1412,226503422312480),(1413,846779546565034131),(1414,12765628834750780792858),(1415,8892375592454631850127),(1416,563012083009732650),(1417,203418040418354),(1418,58830784905258),(1419,30789479956497),(1420,129205167079563),(1421,10335953035),(1422,1085463729074913426),(1423,8633913992245169733770),(1424,26391433527334),(1425,1396148323836420118),(1426,8486322025257252348046),(1427,1445688469694529562),(1428,8264979098121628237856),(1429,96216797241383),(1430,1058448728581857422),(1431,139100838338653),(1432,14020088509750865256508),(1433,106394327491067840591265824),(1434,2028466290842674116885172300431366),(1435,8633913992245169840270),(1436,111230510303786039700488240),(1437,12282183833),(1438,626470506366937860168507170961),(1439,1044962122311188519),(1440,14429905050),(1441,14429937811),(1442,106394770212925612774662176),(1443,12215058489),(1444,1080963428250878096),(1445,123709555384531),(1446,8892393619499203035336),(1447,1103507267595632840),(1448,648571678695759951),(1449,128656552321179),(1450,1026944424662982860),(1451,102814740168732),(1452,1134992874514653275),(1453,1026944424528707788),(1454,1693422185206972441),(1455,8195009587544643838644278230581282),(1456,53330273763357),(1457,62126098341920),(1458,15101264077),(1459,123709421101208),(1460,62126433886240),(1461,10403078286),(1462,1204366),(1463,15101296841),(1464,139104060383445),(1465,1139543212312354989),(1466,1139543212648169648),(1467,1008891537675518010),(1468,1135039062928457784),(1469,62129319903288),(1470,1135039055009611832),(1471,109414501771908560867213354),(1472,563013732679901276),(1473,1135030261869445180),(1474,123709823754385),(1475,12618608822715979259926),(1476,12322861933837510909966),(1477,72544035336753077767831608),(1478,175930249486368),(1479,563003285842878538),(1480,563003285842886688),(1481,1441220603993653277),(1482,916185040805901156987932467227),(1483,563003285641101341),(1484,13356005721448725102666),(1485,127007553347719),(1486,1135007165749616694),(1487,132502963167313),(1488,113650834045464181846835225),(1489,508960090113040416),(1490,134702725243050),(1491,114363102093451),(1492,900821639964467334),(1493,13892763793),(1494,84672462856331),(1495,13577312604388730871887),(1496,1585320400450560032),(1497,96768432914478),(1498,1932092624492609558),(1499,14315123789751940145186),(1500,1026944424931295389),(1501,1085492319867273425),(1502,9335137998015013961932),(1503,1855551773738893372),(1504,1085495618402189489),(1505,8486322025807343861928),(1506,8597218666330316988586),(1507,6774904233079173723743311811403790),(1508,100953792403915246131601422),(1509,114363102478471),(1510,13208332681419164295238),(1511,15101296721),(1512,8486466158589753508040),(1513,13577312604388260962351),(1514,1085491220087177392),(1515,1612350795918622790),(1516,12986944727088460570656),(1517,13429788193594314203180),(1518,13355924648406880313355),(1519,123709823844433),(1520,14905419600110645796898),(1521,1062978719843991756),(1522,111838108835818465202454612),(1523,222108463186019),(1524,846779546498138282),(1525,15101239504),(1526,1053956675907190982),(1527,411078048925822023393198867443441444667426),(1528,1139543210836074669),(1529,11806425144171730042905),(1530,4612208489314235187229),(1531,60486364449180741083376461566812971040),(1532,71946493676244855658828510660783128590),(1533,103366643826845),(1534,12655605966222662238240),(1535,15089999657227509891106),(1536,120956816359563),(1537,132506252443793),(1538,8117522241875204046988),(1539,53332488675408),(1540,123708816728209),(1541,1053937981860438159),(1542,123616539322239865447612450),(1543,1085463729074946187),(1544,4169428079802247929888),(1545,8892393607395178643488),(1546,102816485294234),(1547,1062978719844114637),(1548,15975555966604409176111),(1549,307042983687456028022492430370),(1550,247615513981987629636415406086),(1551,819754099772031030),(1552,1261583),(1553,1085496717980852429),(1554,6641602578040726118458),(1555,1630361895557636173),(1556,16617195862012337906097615151594356742),(1557,517249969260297448407461202620828797698114),(1558,203418040549458),(1559,2271889873848535090615370251567138),(1560,381),(1561,2535581007851665260734022372622370),(1562,1261591),(1563,221207),(1564,1085496718383251629),(1565,96768768565387),(1566,118207634554904),(1567,321),(1568,990878239617589387),(1569,66498447057536491931697290),(1570,96768768688143),(1571,103366642786331),(1572,8117544776366216650892),(1573,66498742345067553988214924),(1574,481917599077490714),(1575,481935743771099215),(1576,1711436585461702748),(1577,76473192009122789901680778),(1578,132506990739537),(1579,139104060408025),(1580,103916064104594),(1581,6899902037117254189202),(1582,842273197286178962),(1583,1139543212648243401),(1584,226503153811488),(1585,11806479219253095694365),(1586,114912589373578),(1587,122105197364106410166902818),(1588,1058449279075721355),(1589,1085492869623152852),(1590,8892389116998885998797),(1591,123616354679158742884614178),(1592,1012731670813146644380528164896),(1593,13577366650333038239821),(1594,1085492869623152855),(1595,1441220604195176480),(1596,1441220604195110944),(1597,1544785255830536266),(1598,13652184952591946137682),(1599,14429905038),(1600,247605539200129040543652315146),(1601,50583642497050),(1602,1558295504688332826),(1603,1058449279075868826),(1604,8892380109248801398926),(1605,1228827),(1606,463920795304517711),(1607,121509860958346),(1608,1139544862049927341),(1609,111230510556028851861643312),(1610,139104395690157),(1611,13892796561),(1612,8486322025257252274310),(1613,9335151512112028033195),(1614,1008892088639234076),(1615,8486479672687237652682),(1616,2914855805465093472273),(1617,8670987639222433071242),(1618,14429692051),(1619,96768433111086),(1620,206715971362841),(1621,1080977721432080433),(1622,12550643854),(1623,247614002861602096447494873094),(1624,114363102445743),(1625,1080966172666945587),(1626,1139543211641364653),(1627,15089945614031377539106),(1628,1558357077608030234),(1629,11806735941475158581280),(1630,842273196279382070),(1631,1058470171071824010),(1632,123709823770769),(1633,1134986277444886544),(1634,15827788350986566361114),(1635,1049465169229701254),(1636,1040428282691272873),(1637,103366643761299),(1638,1085497266528559277),(1639,1558295503815524371),(1640,96218677100583),(1641,1135039057962598461),(1642,1085481323207401670),(1643,12617998490),(1644,1085497268004839597),(1645,1135011021960085660),(1646,896344759033901351275193958474),(1647,98416425255046),(1649,842273197621723275),(1650,788210208669253766),(1651,118207634554970),(1652,8412728726838685819080),(1653,1396148323836420134),(1654,83569394008097),(1657,100615448510488),(1658,69518621698681120282239015),(1659,2089335797133173826439968242941962),(1661,1026944424863801489),(1662,8855274904080005603375),(1663,13651113082135461191735),(1665,1062978720112394410),(1667,927827290380263451),(1668,777520038636113978410867761199),(1669,8892375604000980631728),(1670,11806479189566281744401),(1671,100615448510550),(1672,963870386017198219),(1674,1139543212648366256),(1676,84122774093914),(1677,103366643605651),(1678,1228815),(1679,11208343687),(1681,963866533296349201),(1683,69519950030899164897984651),(1684,1013422628717961364),(1685,96217066496016),(1686,138548934877277),(1688,138548129734672),(1689,12617998475),(1690,1135030815652741276),(1691,56826413423925238221193367),(1692,1035927977034801206),(1693,9335151511563211866284),(1694,1139513522210095274),(1695,8670987641421523443850),(1696,1058470170803527855),(1697,138553566240924),(1698,15100256345),(1699,25233760344),(1700,1026944424327389329),(1701,96768768532615),(1702,12987016787981905813536),(1703,8633913992795529773222),(1704,1657386792527913008),(1705,1657386792527913007),(1706,7969898747490334834833),(1707,8892357587952868196564),(1708,1139544862318485692),(1711,131957033476264),(1713,139104060145757),(1714,1013423729169260689),(1715,9335151509361906786461),(1717,963872585039945786),(1718,83568655515672),(1719,1612350796187099206),(1720,8855378519866314449039),(1721,123155503587415),(1722,123159664853081),(1723,1080981022584717456),(1724,824239005419749462),(1725,96768768655499),(1726,626471413208890032881357258924),(1727,557138306461838821665126088838),(1728,100616790794378),(1730,1053956125748215946),(1731,842274297670394003),(1734,8855364996965891448886),(1735,91282607302564259926761486),(1736,7969822201690302128264),(1737,84122774093878),(1738,10268844167),(1739,1053956125547159690),(1740,1080994218401956011),(1744,1612347497450889254),(1746,9298086833846011830353),(1747,7600761199081552486428),(1748,9335043388333347782801),(1749,130305752514731),(1750,114912791191690),(1751,15772459214),(1752,16175112368),(1753,9298194954321929101383),(1755,72846488521905530851418279),(1756,12282208403),(1757,579425459516324614717687545990),(1759,2535548813854562320350263904632866),(1761,11745337483),(1762,11745280145),(1763,96723363809133159824875552),(1764,8707921672960638042284),(1765,824254949210833034),(1766,15369371760),(1767,8265069165717538734161),(1768,56221839838157080735432850),(1769,1711436583984914461),(1770,1053968764226060393),(1772,8671005660219421343883),(1773,100615649910926),(1774,12618581870388051640342),(1775,13355924648408021327914),(1778,247606446115881703097323814922),(1779,810742502202146832),(1780,1666395640378908759),(1781,8412728729038313152669),(1783,1135006073687965813),(1784,124806650757288),(1785,8412557571359201657000),(1786,1026919682631073959),(1787,6936818045460759527558),(1788,409871001766641678),(1789,1693417239149862968),(1790,1058449279075877039),(1791,6789217056979600720008),(1793,18777373921608059924081185396179214370),(1794,1540281106178449430),(1795,846779546699481258),(1796,9335133493863080468652),(1798,9335133493863080427697),(1799,9298240006267967250602),(1803,810742502202212376),(1805,1053941280395296874),(1806,9335043392731394293913),(1807,927840490828922958),(1808,126451018653786),(1809,1008919573410086987),(1811,8633913996085943459883),(1812,8264843986837359870045),(1813,8265105214309727010905),(1816,1035926881885814886),(1817,815235655328219274),(1818,1630433370859986986),(1819,1085495067438088337),(1820,1441214007192444960),(1821,1819518574713471015),(1823,96723363782084074471358512),(1824,8302030247994227081244),(1826,132502896590993),(1827,238047958810662),(1828,1693410641006223415),(1829,995412625906122888),(1830,122408351372412926619615298),(1831,12483747926),(1832,1139543212648267893),(1833,792729753094307879),(1834,13208332681419566997542),(1835,12617998493),(1836,8744598960837414461610),(1837,123315045737123898500644930),(1838,84672462856327),(1839,113812004118673),(1840,84672664182919),(1841,940945655644488539370343047216),(1842,10537345171),(1843,411078048925814595148352666896638757109794),(1844,9335016375533689962582),(1845,11745312913),(1846,1058442681200525451),(1847,1914089222441812010),(1848,1396217593270296614),(1849,102266863099993),(1850,64685169089639385337479254),(1851,10537279627),(1854,8892294512816187367510),(1855,64684505060910222651138134),(1856,113261912113209),(1857,123709555335313),(1859,8412728726288996737169),(1860,1026944424595398801),(1861,1026944420635943057),(1862,819754099772031033),(1863,963839045975851037),(1864,1657386792259280913),(1865,810742502202245148),(1866,8412728726838752960665),(1867,86321931640974),(1870,9335137998015349260457),(1871,86321730297995),(1873,109411734719758510718410799),(1875,1080962878159519856),(1876,1013427026764472460),(1878,13651032017342168522807),(1880,1026919682966642856),(1881,1049464069583937707),(1882,13208350699117684908079),(1883,113647882516860699668856888),(1884,8855491099955487432747),(1887,8855473044873370263623),(1890,1134990677303369817),(1891,837753100084912186),(1895,1010193227901060130431339872281),(1896,103366643761309),(1901,13577884628611884597296),(1902,1058470170803527819),(1905,111225787599529899735777297),(1906,13892821131),(1907,12282110087),(1908,4169428079801643827225),(1910,10537320587),(1911,113809789468811),(1912,128657693171867),(1913,1067478468093370536),(1915,279805884750227058823260405774),(1916,594281947880267333963476230187),(1917,8264848490437457002592),(1918,1013427577862815896),(1919,72543851175594503158562960),(1920,13893034119),(1921,837755300987248698),(1925,1085492869623152793),(1926,100949475365900790123339790),(1927,76171182140359338062487722),(1928,1035913683047768091),(1929,842273747645841542),(1930,1035945572240769113),(1931,138548666605592),(1933,8671005660219421614219),(1934,1135030265761988697),(1935,487301631484064890391735115939970007236679),(1937,247610677356250354299502420008),(1940,1080987070233444441),(1943,1058442681200550027),(1945,4868347803239040392869647495847968),(1946,684627416971264057),(1948,12550791307),(1949,788210208736026657),(1950,837753100084658209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521636 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef2670c5890b79 0x35242de4cef8b12 0x33e62c685ba99e3 0x3c2680c4cf0a29) (w 0x3ec0a34d058eba 0x3c650980f081f7 0x3182689c2c7001d 0x133c2af4c6185ea)) (q (w 0x2e9e5d38eee9a2f 0x3486476881b10e5 0x1c6a584c2f51611 0x193c204471b800e) (w 0x1c6e04e871a9a4b 0x2f8a697c00715b1 0x1f626adc62d0892 0x21326aec67505ea))) (q (q (w 0x133c53a4d6186a2 0x35a615e867294eb 0x1b846308ac513b1 0x360e1588c6093b3) (w 0x293a5e3cbc708c5 0x10943c34a7f94fe 0x36263c586e08f0f 0x1d4420f8d8b88c6)) (q (w 0x94c3ee87e105a6 0x5a40b58a030142 0x5ec2b047518036 0x1c343d083b30166) (w 0x118c3c787890ede 0x5443a88929084a 0x348c495848f0156 0x321c00d816310de)))) (q (q (q (w 0x1cc4122828f0162 0xbfc13582170dd6 0xed405980b506fa 0x1dbc3a0870d0766) (w 0x19941af88911246 0x24a4213801b091e 0x318c4b3417b884a 0x1c8438187d100de)) (q (w 0x9bc1da82ff039a 0xed432582190166 0x1cfc4c687650766 0x18dc54788bb1b1e) (w 0x5ec3f182290ce6 0x6c24788911246 0x24a42138421083e 0x316458c406f884a))) (q (q (w 0x2cec0ce81171406 0x213c0b18a851cae 0x1bc0d581b110de 0x1be00d84251252) (w 0x1a0a059c48f1b15 0xe44402417b895e 0x1594496886f042f 0xf144928a351772)) (q (w 0x17c461c8a768453 0x94c73e829f1992 0x12f45ea8c0284d7 0x39dc5428a0284df) (w 0x13d450144219b2a 0x24b227aca851b2a 0x148452445f19492 0x213a381c5bb0c97))))) (q (q (q (q (w 0x13d600d81a709ea 0x2d1c290839d0be1 0x23c6878a031a36 0x32b458d835b1d12) (w 0x21bc00d89251d16 0x1bfc37045f189ea 0x6c0b185f08dff 0x213a2f8c4f510de)) (q (w 0x17c449081b50842 0x13d600d84f510de 0x13d441781b71241 0x1c860b1801a8be3) (w 0x20bc3dc8117033a 0x13d441782dd09ea 0x1cfe6bb8c0485bb 0x1d465498bb91e15))) (q (q (w 0x247c037c06f0165 0x243415787511256 0x280c03e809d1176 0x21bc5428cad1a46) (w 0x6c0d881ab109e 0x13d441785f105ba 0xacc03740b3924a 0x129448f890d0102)) (q (w 0x22ec2df85bb1772 0x24ac745882f152a 0x6a037c9250ea2 0x39042de84551892) (w 0x5bc492806f09a2 0xb7659d80ba80df 0x62c157837d1479 0x148409d8c010aca)))) (q (q (q (w 0x1bc49088bb0166 0x17454a8421105e 0x2a140ce81171406 0x1fd20c5c2dd033e) (w 0xcec1be80351b22 0x1c341ae83b3016a 0x24b201ac2af0ede 0x6441ce891f0ad6)) (q (w 0xd43d840b58aca 0x62c05a80b30b66 0x174032890d091a 0x45c03e8a03013a) (w 0x2cec0ce819f105e 0x22ec16e8a850842 0x1c840378921152a 0x1be2b585b0806b))) (q (q (w 0x39fa05ac31506ad 0x1844342418b8732 0x1086076818c85bb 0x3ee1e2841501f5) (w 0xfd220ac035109d 0x1f3437043f5805a 0x18e417a8bbe89eb 0x3654449819e8be3)) (q (w 0xbd43d3470d95ea 0x1e2676785b28e43 0x60018001021d 0x22ec46980b316c5) (w 0x21bc1a084148007 0x234c05989e918c2 0x105624e85b2821f 0x1e3e67d876b1469)))))) (q (q (q (q (q (w 0x16d23d8c2531369 0x3f46e247b98916 0x377c34785628fc7 0x1f8c19547f5884a) (w 0xaf44178815142a 0x299c0598765076a 0x224e17a88d30006 0x1ec24b3c20513d9)) (q (w 0x3a3c28c47b1987e 0x21bc492878f125a 0x24b42c08518931b 0x299c1d8451990de) (w 0x28f63b280b306fa 0x1de42bd849115d9 0x14e41c481cd0de6 0xec415d82b70a6a))) (q (q (w 0x248c5338b0309de 0x234c05988fd1122 0x1e263c48aa28923 0x14ee24b853b0b69) (w 0x662248c7650921 0x292c07e8163012a 0xaec15b839305f6 0x213c1a08aab0762)) (q (w 0x248c248886f006a 0xd7c46980b31122 0x1b1c3b280bb0006 0x127459c84148333) (w 0x2cc0cc882f057a 0x66651e87d90f4e 0x2ba20ac2bd1dc5 0xaec15b87890a76)))) (q (q (q (w 0x213c1a08aab18e2 0x24b428c8639006a 0x23f444889230332 0x224c33288d30166) (w 0x200c3d387650c2e 0x2cc15e8b02815f 0xd44c6419991a6 0x19944698341109e)) (q (w 0xc04a82a28923 0x3184153889303c6 0x24840cc882f0922 0x200c30b80b3015e) (w 0xdf44bd40af85ea 0xa7c15380b30333 0x224c0f180bb04a6 0x124600180af1252))) (q (q (w 0x75c0ed809105a5 0x332c5f480631406 0xa7c3858665190e 0x224c0f180bb04a6) (w 0x124400180af1252 0x1a1423685fc8007 0x39f430881fd0546 0x19ec138409194ee)) (q (w 0x9441ba40af8546 0x8144f08a0305aa 0x27b473a427183c6 0x2cc5814491854a) (w 0xe5c5d286d68a33 0x146628c88d28a77 0x2bca3c4c2531609 0x35d4449c9a1173e))))) (q (q (q (q (w 0x2ba4c6c0b31242 0x1e24053874f0bf6 0xc5436c8ef10cb2 0xe5c4bb830915fe) (w 0x24ac3c48adf0122 0xc72057c0bb0006 0xe5c17786a901e6 0x1a042aa865b0122)) (q (w 0x8142fa8a030d0a 0x2bc4e88abd124a 0xa9c05d80031256 0x183c68540918a32) (w 0x355a057ca350b0a 0xdc36c85210d52 0x1d941d8837d015e 0x85461740f385ea))) (q (q (w 0x1de463389e08613 0x2bb4311847f0d16 0x1b6436b85650c6e 0x2bcc36085350d32) (w 0x3cc4908bb10612 0x23f4448892305ee 0x177c153892b124a 0x1d1c3aa87f30f4e)) (q (w 0x9941be86e10f9a 0x2cc17a87650762 0x17f420683f481e7 0x18440fe82dd0546) (w 0xc740798a76863b 0x1d944da822f048e 0x2cc048890d05ea 0x24ac3c4892911a6)))) (q (q (q (w 0x146415380bb0006 0x18dc4fe409194ce 0x26d41be822f0c46 0x1b843b287cd0762) (w 0x24449385c505ea 0x2cc28c82a714ce 0x24ac3c48929124a 0x290a048c0bb0006)) (q (w 0x19e44cc837d14ce 0xc49580bb0bfe 0x1cdc0b340f38c6e 0x4dc31a867b165a) (w 0x34fa0b3c2530c5e 0x332c3f282710922 0x29ac367837d190e 0xed43b2876714b2))) (q (q (w 0x234c05982a714ce 0x2ec129862f0c6e 0x3cc0b3868484e3 0x2ec129862f04e2) (w 0x295a079c0031256 0x2c0a0b3c6811cb2 0xfd60598271854e 0x260c4da449191a6)) (q (w 0x59c2ff8a670d82 0x24ac05d80b30922 0x5a43ee41678006 0x24b407981668a33) (w 0x299c17a89ae82cf 0x295c345c5ff0bf7 0x59c12384910f13 0x24ac05d850701e6))))))) (q (q (q (q (q (q (w 0x3ce048892d0006 0x2ec12982470f11 0x295a0b3c0031256 0x2f0c5e281d50f62) (w 0x24ac05d80b302ce 0x234c1fa8a670006 0x24b434d80f30122 0x3a3c50b40918122)) (q (w 0xdf40c58a6710de 0x24b428384911332 0x288413581d70166 0x171c12980031256) (w 0x14ea079c0bb0122 0x9ac12980f30c9e 0x2ec04885c71442 0x1582048c0031256))) (q (q (w 0x13543bc81510aea 0xb5417284df06f6 0x1f0c37a86930d22 0x1b04203860d0f7e) (w 0x107c47e89230d86 0x24841148bba81e7 0x1a6444d85650b66 0x26043d68a6701e6)) (q (w 0x1da43b6879f1022 0x21bc23e83b30eca 0xdf41ce89f1054e 0x2fa410686111d3a) (w 0x2cc29d8a3714ee 0x28842ef85c311a6 0x171c32780bb0c66 0x1782079c0031256)))) (q (q (q (w 0x59e2048777059e 0x19fc15385ff1309 0x299c0b3818b8d06 0x13e434c89250166) (w 0x24ac32786d70db6 0x193c51f41678006 0x16ca106c5c703ae 0x1eb42558921097e)) (q (w 0x3284437876d121a 0x8341be839d0766 0xb344f8882f08fa 0x28842e380b30c22) (w 0xe5c0b3420d854e 0x3a720b3c0bb14ee 0x24445d8167041a 0x8bc51080031256))) (q (q (w 0x171c05d80f3049e 0x8361a3899c81e7 0x35d2114c3431611 0x2cc4908991006a) (w 0x3cc28388d30686 0x2c5c417426b90de 0x9aa25fc0b3097a 0x11f425f892117ea)) (q (w 0x22ec001892b0166 0x234c1a1892d0122 0x43a135c0f30a0e 0x1a2c087c685054e) (w 0xc495850704d6 0x15ea079c0f3125a 0xec401a886f0afe 0xaa45338d751762))))) (q (q (q (q (w 0x23f444889230556 0x12f449088bb0166 0x234c58180031256 0x2bb417a87a70eca) (w 0x24ac25e89211342 0x24423e80b30006 0xa4c59f8926806b 0x18d433b822f0b42)) (q (w 0x20448f84251252 0x9ae20f890d105e 0xabc4f38aab002d 0x10ec1ff877d0e02) (w 0x248457689a109ca 0x118c23283d104d6 0x1e3401a882f0102 0x1d9438487a70e82))) (q (q (w 0x243417a8747138e 0x234c05988fd1246 0x24445d80031256 0x1f7a00bc47d01e6) (w 0x1d94257882f0166 0x24445d88d305ea 0x5e001892b002e 0x27c4127822502cd)) (q (w 0x24ac05d8b0516ea 0xd604880f30006 0x17fc079c5070bf5 0xc495810f821e) (w 0xd600b8035125a 0x1882087c10f1259 0x15942128c4f0d12 0xe5c35486d9123e)))) (q (q (q (w 0x183c53b83cf0bf6 0x196c75a892705ba 0x1a0c2ff86370cb2 0x234c05d83f50d0a) (w 0x5c001892b124a 0x1b843e689a91252 0x24445d890d006a 0x5c001892b021e)) (q (w 0x24ac2488684806b 0x1b5a087c0170006 0x62c34c85071cd2 0x25c38641678166) (w 0x1b6441780af131a 0x29dc1cb86a9162e 0x22ec49280b30cb6 0x299c0b3867901e6))) (q (q (w 0xd400b80910176 0x24ac08786110bfe 0xbd43f9418b8006 0x59c32c80f284d7) (w 0x183c0c583cf14ce 0x24ac49280bb0c22 0x43c2ff80170006 0x299403e84788007)) (q (w 0x20ba05dc8bb11a6 0xf4405d82af0ab2 0xd437089a90bd6 0x234c0f6810f0bfe) (w 0x22ec00b8003124e 0x109437f40038122 0xddc4528374802f 0xe641ca8472806b)))))) (q (q (q (q (q (w 0x133c21285628123 0x2ee46a88d111be 0x33f2079cc310da5 0x43e14882931df2) (w 0x23320b3c22f1a05 0xdf41178371023e 0x36243fc418b82a2 0x1d943f98ba087eb)) (q (w 0x121c240877c8877 0x12fe28d88d48923 0x13560538cbd033d 0x17f433e821f082d) (w 0x238c6b1856089bf 0x62c4e383850f46 0x23341178151023e 0x23546cb82530c52))) (q (q (w 0xbc4f68a01000e 0x29c018847b083e 0x2bb20c5c0a70342 0x1fc64c45078b02) (w 0x1b44d8407f814e 0x29c23c847700fe 0x26c40348a808a77 0x62c26a80a700fe)) (q (w 0x112456384348aff 0x29c29d857f08f6 0x280226ac18b09aa 0x10c4443853b96d6) (w 0x62c053807f08f6 0x29c5b5457f89aa 0x13542bf8255110e 0x62e053819f0316)))) (q (q (q (w 0x13560ab8383023d 0x1f9400181130175 0xa9459285f70d5e 0x67c0d0815100d2) (w 0x15fe5b688870316 0x23341c18b270765 0x33122f5c15110ce 0x5c31b89c70ff6)) (q (w 0x1c2c1b888df11aa 0x62c46881a70bd6 0x45c423819f02a2 0xa941178d4b054e) (w 0xbe433857f005e 0x6822bfc2bd12f5 0xe0c4bd402f805e 0x219c2fdc1ab0bd7))) (q (q (w 0x5a44668095104e 0xbc050809b110e 0x3c46778b548c1f 0x184415e88e08c23) (w 0x16f233bc8db0d6a 0x107c0b346898506 0x158408f863711be 0x15dc1c386d3161a)) (q (w 0x1e8c401867711c6 0x54446889c705ea 0x1a6c511467791aa 0x2dbc31f8c568d17) (w 0x22d42b285bb0b7a 0x18fe46a84cf0176 0x133c34588e30226 0x183c33b86af0006))))) (q (q (q (q (w 0x5440b488cd11aa 0x26c44388670316 0xbc04a88270142 0x18fc54e8e048c1f) (w 0x2ed44e3463f82ae 0x238a348c3d90cef 0x18fe31f84cf0d16 0x2352354c3871009)) (q (w 0x18fe0ce80fd0c7e 0x271c38a878d1601 0x237c46a80170c6e 0xdec463822f052e) (w 0x62c468863f119a 0x254413807d10ce 0xc6c9884719be 0x221c307819d024a))) (q (q (w 0xbe01780a10136 0x2a7a0c5c79b138d 0xe14402460f857a 0x163447185650c7f) (w 0x11540c646ff805e 0x1bfc380cc430b7a 0x674050888701aa 0xbc0cf8a811cd6)) (q (w 0x62c70246ff919a 0x4ac386c0030e13 0x23540d0884701fa 0x1bfc22280a10c8e) (w 0x1c3442346ff805e 0x364c09288d50e1b 0x674050888701fa 0x1bfc0b18cad1502)))) (q (q (q (w 0x1c24423402f805e 0x1c26222819c8dff 0x219c38ac56d1905 0x6723c4c151088a) (w 0x1e24540879f9b26 0x235401788d70c8e 0x67405087888f63 0x1ec437f80fd0342)) (q (w 0x1bfe01788d711aa 0x209c0d684c311a9 0x6846e288671412 0x27fc08d8647088a) (w 0xc01788d7050a 0x1ec63ed8a248f13 0x1e24423853d0352 0x2832017c02f11ae))) (q (q (w 0x1e260cf819d024a 0x1e24222802f10cd 0xbe37f8003050a 0xbc3c4c0a10f95) (w 0x3ca017c6ff0006 0x1a6c40940f3870a 0x1eac2678c7a8dff 0x25842bb887a8f7f)) (q (w 0x13d627a86268f87 0xb460e881cf05a1 0x1922313c4ad0e85 0x95c62d4447888e) (w 0x1d5473847439632 0xb0e16180b08f97 0x1f6e34d83850be1 0x2afa3fccad7149d)))))))) (q (q (q (q (q (q (q (w 0x29423fdc1d50cb6 0xac414648a585c6 0x1bee37d8b22851b 0x22d65918a5d18ed) (w 0x27c245dc09713f5 0x1c2a469cb75044a 0x86e12982a10436 0x3192150c39d1da1)) (q (w 0x152c3d7492780ce 0xe745fd49778a92 0x220612b8880930b 0x2432141c9710505) (w 0x243c48c89170c32 0x264655c8940931b 0x34024ccc2b115dd 0x162421a49af87b2))) (q (q (w 0x133c07489369363 0x273c4bd40e98d2a 0x1aac6e789448d2b 0x27461c8881e936b) (w 0xf3a4f3c2530c5d 0x27b625c84ad122a 0x14ea4fec48f08c9 0x954552453b814e)) (q (w 0x29c0968dcb1e36 0x38e00380e29413 0x7e623981f91a9d 0x112623d844908f1) (w 0x28bc2de87c11469 0x1e02239c4ab0f02 0x186449c47c18956 0xbca506c95f12b6)))) (q (q (q (w 0x76c51b4a2f824e 0xf3c5618d56946f 0x366451b865e947b 0x290e29585b08cbf) (w 0x4740ff83550671 0x294668d81a2823b 0x3ae252ec5db1de5 0xf246364a678562)) (q (w 0x27b625989ec951f 0x16f254acaf719e5 0x9246074a9d8b1a 0xa0e6d882828493) (w 0x2d32330c7810cc1 0x29ec2044aa38f02 0x272625589c88813 0x26b230dc3c30c35))) (q (q (w 0x174418449ad837a 0x3ee20c80fa8613 0x36ea32ec65f0cb9 0x46c1fb465f814e) (w 0xc76163831c954b 0x24ba3a1c00d0e85 0x98c5fb475f8ebe 0x186e1e5861a84c7)) (q (w 0x2c22dbc5b7130d 0x270c153898794e6 0x3f428749c3876a 0x2af6295898e9573) (w 0x2afe1cd83971be1 0x263a561c2a90611 0x55c439498f868e 0x15d42b88778958f))))) (q (q (q (q (w 0x15d65e38bc88ae3 0x20c449c8f0d1269 0x20441d4aef923e 0x2bfe6c48f0c95ef) (w 0x2a9a592c2af1065 0x3a653f8ad701d2 0x86a553cf3d11d9 0x49c40b421b8e6e)) (q (w 0x86e10d8d3e8e6f 0x356c3418eb30cfd 0x212209bc1370ca2 0x324436a481786a2) (w 0x25144bc88b88dab 0x2c9e1a188cc9173 0x2ef259cc34311c1 0x1c845994b3f826e))) (q (q (w 0x2cce1a18c768e43 0x2aa4434839111f1 0x18b452e86349553 0x189c6748e8294bb) (w 0xc0a5a6cd43095a 0x150c2dc4b6b8956 0x36ac3404b6d9546 0x29ce0538b2d14e6)) (q (w 0xa56315829509bd 0xa5415285f70c5d 0x32243a78a730cf6 0x246a14ac0a71962) (w 0x6ac4194a739d7e 0x23da5cfc71910e6 0x940d04ba18916 0x354446e4ba5822e)))) (q (q (q (w 0x121472d4bb591c2 0x26b25ddc5b10b6a 0xda41b3805704be 0x99e201826684bf) (w 0x17c24d6c4fb029d 0x3f45254bbf8d36 0x33e45b78b4e9787 0x2d547434b4f8b1a)) (q (w 0x286a5e3cc0916b6 0x180477b4a1b899e 0x2fd613c8c949793 0x19d256dcadb11bd) (w 0x44c5864bf78c02 0x3006212846297f7 0x51a607c3d91add 0x28d2189c14d0626))) (q (q (w 0x21b2617c58d10ee 0x8ec48c4c318706 0x24d41ec8bd69873 0x316615785fa9893) (w 0x47a62dc5330875 0x7845504c658476 0x31b66c4857498cf 0x247c6248e21126d)) (q (w 0x247c65488509893 0x31ee3e6862098e3 0x24aa644c48f1ad1 0xac43394a0d941a) (w 0x1b540ed8aea9923 0x11f464f85be8dab 0x28343138cab0ce6 0x20543708ad5158a)))))) (q (q (q (q (q (w 0xdd416a8ef10d66 0x18dc13b839b06f2 0x76c51f86d50d62 0x28fa575c6570736) (w 0x243251fc39b03b6 0x3072650c90f1906 0x2534453895903de 0x277c58685610522)) (q (w 0x123c24386ed0562 0x2c463687a30e82 0x1f40a889c70e8e 0x24e2376c6b30342) (w 0x1bb44958ca99906 0xcd4199829f1942 0x5441ba85650d66 0x28fc13e827706f2))) (q (q (w 0x2bac32b86d50736 0x320c6238a7e84ef 0x1ac413b427d899e 0x16fa13bc39b192a) (w 0x179a199cd5f082e 0x15b418043359e3e 0xc0651289a11b4e 0x16821cdc351107d)) (q (w 0x188232bc2390106 0x214a21cc4390886 0x21ca36ac83f035e 0x1bb636a81b5034e) (w 0x2bae47a85c511e5 0x2682623cd3911bd 0xcc6974ca18a56 0x32ae05382a51932)))) (q (q (q (w 0x16f2662c23b137d 0x4444654cc99772 0x37147358e450c8e 0x2dd446982ce9197) (w 0x193c60b8bbc91a7 0x12b425589d2977b 0x33a634d8cfe982f 0x1c407c83170321)) (q (w 0x4a42374191801a 0x13ae275814699fb 0x25144a1899119b9 0x1cde3a9873699bb) (w 0x173c4988de91245 0x3a452749238baa 0x20dc30c883881d3 0x3182680c8311263))) (q (q (w 0x1e6c2874d03939e 0x275601489d49a17 0x13aa691c3531bfd 0x1c18544eb89e2) (w 0x33ec22c84d08617 0x19ac07944598b7e 0x321a079ca9f15da 0x2d22643c8c719b6)) (q (w 0x27644d04b4983ae 0x139436649d98562 0x2ffc3be86a3133a 0xbd44018765075e) (w 0xbd43ec86710c12 0x1d94282859889cb 0x1af44114599916a 0x1e4a35ec34b069e))))) (q (q (q (q (w 0x1bfa366c1230252 0xbd43d385af0cce 0x199c5ff86ce8b5f 0x199e10c886110ea) (w 0x1b3c33982ff18dd 0xbe617c8b5e9047 0x208c31c864515f6 0x182472d8e4d0cce)) (q (w 0x21d457c86bf0432 0x15e434d886b10c2 0xbd440187f30fb2 0x1af2333c81515aa) (w 0x1f6440186670a72 0x21ac430887505ea 0x17c2333c5790d36 0x2b545f281e117fe))) (q (q (w 0x1b046fd860b102a 0x1ed437a82f50fe6 0x14e472d8e4d14f2 0x15f43338a490a56) (w 0x218443a8b590af2 0x21cc34d86c710d6 0x2bec17d8b5e8af3 0x1a6c3608dfb0c16)) (q (w 0x190c3bc86bd0c8a 0x1bfc3ec880315aa 0x21d417a8815100a 0x1a6c5c0886b10c2) (w 0x14e417a87f30be3 0x199e2bc88730a6a 0x199c17a85af087d 0x10fe34d88730af2)))) (q (q (q (w 0x78455084cb10e1 0x191457d86f30f6e 0x21d440286ff05fe 0x1a6c5c0886b10c2) (w 0x2be436186bf0432 0x19d22bcc26b0d36 0x182420186c1074e 0x17c426e8d348b5f)) (q (w 0x20143ec87f30b5e 0x1b1c2bc852105ea 0x1df22bcc43f0d36 0x2ffc438856f0ae6) (w 0x1b2c40386090c16 0x16be435886110ea 0xd2c438856f15f5 0x16ec2908a490d7e))) (q (q (w 0x21ac43085af0d9e 0xbd440187f30aca 0x10fe34d843f0af2 0x15e61cd8b5d107d) (w 0x16ea2d7cf0f0c5d 0x32122f8c5bd1d2a 0x3002333c42502ae 0xaf441c46cb8102)) (q (w 0x1ed43508c668deb 0x109c21286ef166a 0x7046ef88a6884f 0x2fec48846a1837a) (w 0x1abc00d48239286 0x3aa403b8d7c96b3 0x16f46048d49169e 0x383c6fe40778b1a))))))) (q (q (q (q (q (q (w 0x1df25a7c2530b5e 0x28944d08567090a 0x271c3d68bd90a6e 0xaac1a68c60890b) (w 0x14de34489f6869b 0x3252344cbd50b79 0x99a469c8d317e2 0x2e5c2838b090e3a)) (q (w 0x137a283c581138e 0x259c567847b0c56 0x2944dd83f3040a 0x137e22189bc814b) (w 0x31da4b3c3470655 0x178469249bd86a2 0x130e0d784c296bb 0x2b6623d806d15b1))) (q (q (w 0xfe4372806d1b09 0x2e065ff822887f3 0x2f5610082030115 0x18d25aecb5d16e9) (w 0x2c3a2fcc74f0bf2 0x2cb46a0802b198e 0x1e140784b0f9512 0xa0c2744b2d99de)) (q (w 0x19e633c8bc496eb 0x2f161a88533006d 0x19661e186591545 0x19da5ecc6b91611) (w 0x274c4eb4be58a66 0xb7c266869697e3 0x1f3c3e886e30eea 0x854334864d1836)))) (q (q (q (w 0x100402a801d04d2 0x1d046d082931642 0x2b5c37089a90e8e 0x171427a843d149e) (w 0x5d40b98ae0803b 0x1ebc78b8af882e7 0x28c442c821590ae 0x2d542a18521085a)) (q (w 0xb7e426853f10ae 0x1b844d487f117ad 0x14fc42b884d0e76 0xbfc13088628803) (w 0x1f3435f86cf0c46 0x1b8427087f31006 0x292437f8aa105ea 0x2a8c42f86370d36))) (q (q (w 0x215c4258841115a 0x10f642c85c5086e 0x2fdc1538287194d 0x2f5c11781e307fa) (w 0x26a419a84f50bd2 0x1b8434e841f0fb2 0x180457c840105ea 0x21642e2843d10ba)) (q (w 0x150c290850110aa 0x213439d8b55086e 0x1abc42d853f10ae 0x10f630d89c88803) (w 0x28c421e82df10b9 0x213439d8401085a 0xb7e29f885716aa 0x14fc2a185210429))))) (q (q (q (q (w 0x19445b6421590b2 0x85442e82e10c36 0x85629f885716aa 0x217c34d826b0d7d) (w 0x17fc2a185210f5e 0x215c29f8b55151e 0x132c3a48c7c84d7 0x1a6c1368afb0dd6)) (q (w 0x1bfc2b78dbe8803 0x212c42082ff0802 0x86440a8ad510aa 0x1de417c44018c12) (w 0x1b3c2b7864515f6 0x212c42084010da2 0xbd4401869b10aa 0x182410c881515aa))) (q (q (w 0xbd43f986bf10a2 0x10dc290869b1492 0x177c30b885716aa 0x856135885d042a) (w 0x14fc10a87af10bd 0x16f210ac54310ae 0x1a6c42f8a350b6e 0x215c2a1852115f2)) (q (w 0x866357885910ba 0x18dc2e2842518f5 0x216455188510dc2 0x1abc16f854310b6) (w 0x215c29f821905c2 0x13a441f4215842a 0x215c2b286d10722 0x200c2dd885f042a)))) (q (q (q (w 0x217c34d821505ea 0x9ae6c485a28433 0x85442b80f10431 0xb7e2808d6c8433) (w 0x3714735816b1879 0x1c04d83ec85f3 0x100661e819c87db 0xb7c18f86af07da)) (q (w 0x10b65a38c6087db 0xaf41f68163117a 0xb7c18f82f9103a 0x10b216fc21910ba) (w 0x1acc10c885d0562 0x58c45e82df108a 0x317216fcc3d033a 0x67c0ce8065025a))) (q (q (w 0xb7c0b5800d05f3 0xfb61c18a0485bf 0x67c0a88161107e 0x31fc16f8849108e) (w 0x29943578858887b 0x21144e78b41108e 0x1f4044809b00c6 0x10062008219087a)) (q (w 0x5442808a051ad9 0x215c682885f070a 0x100416f8849042a 0x16341c2885e887b) (w 0x17ec2dd8a05107e 0x10f440e82bd1ada 0xb7c424840102a2 0x86442e82150a02)))))) (q (q (q (q (q (w 0xdf41d38c928433 0x10062e2873c85bf 0x193c62f8b710a9d 0x20fc0ab8bfa887b) (w 0x21442de85650b1a 0x213410c843d10b6 0x1bf451c44cb90ba 0x712266c2e30eaa)) (q (w 0x210a274c16102be 0xeac59045a382be 0xf6c23245e9823e 0x16a42ae8b35010a) (w 0x148e29485ad0a46 0x14a62b3856914f1 0x283c73b8ca51085 0x1b54267884f0b5b))) (q (q (w 0x644620464d82fe 0x1e8c291850e8323 0x271c064878d0f36 0x213c07e808f1086) (w 0x21042d6819d033e 0x39dc735884510aa 0x68455c884e8a47 0x277c3cd85a90b5a)) (q (w 0x57c421808f138e 0x1934291815102c2 0x148e0bf88530daa 0x210c0188cb908f5) (w 0x6840a8815f109e 0x1e8c73b8c970b5a 0x148c4268097138e 0x3422291c17f0daa)))) (q (q (q (w 0x21422d4c3ab075a 0x45c07d464d8a46 0x217408388e08ca3 0x133c29988508da3) (w 0x377236ac5130a2a 0x8d237fc853020e 0x12a39ec2e505b2 0x147c0a582ed004e)) (q (w 0xbb61e884748297 0x11da23ac4ab0a6d 0xf342cb44778956 0x14de5a68cc10796) (w 0xf743ba8bcd04d5 0x13d4120842f0e66 0x90640a87bb084a 0x20f2217ccdf0339))) (q (q (w 0x1cce15e86f5177e 0x121c33a83ad15e5 0x1d2617a87d90c12 0xd2c1a78c331cc5) (w 0xd146194775875e 0x1df465b8774868b 0x1ebe083864c8eeb 0x257a3e7c1b70025)) (q (w 0x1a6c55047d19baa 0x190c40947f1899e 0xcf412f45738ae6 0x246a109c21305c6) (w 0x2cbc512425f95ee 0x23da19ec53d041a 0x8ec44548459396 0x1f403182930f4a))))) (q (q (q (q (w 0x3a42425c19d0342 0xe0c584486392f2 0x27260af8b9e915b 0x272e0d0819d012e) (w 0x251a4e7ca151029 0x388c66e4a319d8a 0x29e62b58aec9473 0x2c22547c57717f5)) (q (w 0x6ac5814ab9834e 0x32f41538d2b15ef 0x202435987dd19ca 0x5ac3c4816916ae) (w 0x1f740e28c5c8fbb 0x2bee5a18789063e 0x2c221c6c3430719 0x1acc4434b2f8682))) (q (q (w 0x1e263c48afb1686 0x1e263c487dd1501 0x15dc1c38ad306d5 0x95464c436b82ae) (w 0x2a2a1c3c0070136 0x273c67547dd82c2 0x2b4e4e7832a9517 0xdda57dc2e31495)) (q (w 0x2d060ed825d024e 0x2db637085c51cdd 0x1f3400b8e210c45 0x14ac4974b718dc2) (w 0x2fde3a08746979b 0x23ca5fdce470e8d 0x3682604c8f51356 0x3ad44664c1b8c02)))) (q (q (q (w 0x380a619c8f511e6 0x15945124c41892e 0x148e0da852298bf 0x3bea633ca0f1451) (w 0xb8c6264c6f941e 0x1c266c98708989b 0x292237bc6f70a3d 0x31f64718c7b968e)) (q (w 0x1e8c3d6859d02b9 0x16242a6415d938e 0x16760ab8c828a9b 0x202c46b852118bd) (w 0x202c46b81af11b6 0x85c4714c9391b6 0x324e43385651926 0x2e5c5a3854511ad))) (q (q (w 0x326643385211492 0x209a3d8c5210f61 0x196265bc1a5170a 0x326447088e30962) (w 0x1e2405885211dd2 0x86465b86af11ba 0x324c46d8b550a8a 0x2d1c01b4cc790ce)) (q (w 0x337629088db1316 0x2da43ec869905bd 0x238460882f515f2 0x32644718cdd0f7a) (w 0x237466388d7035e 0x324c3c480b10d5e 0x1ec216fc8670a42 0x2c223d8c867035e))))))))) (q (q (q (q (q (q (q (q (w 0x151410c8b47196e 0xe0c3d888d70b12 0x238c16f88cd10ce 0x2d1c0d78b089823) (w 0x236c5aa898b11ae 0xb7c46688670706 0x14840d78b9685bf 0x2e5e16f8c1110ce)) (q (w 0x151410c81a71931 0xb7c6088b9711ae 0xf0c2a842df90ce 0x2e5e5d188e08aa3) (w 0x211c608c78f104d 0x324e46d81a70356 0x1134644847111a1 0x315c470863708a6))) (q (q (w 0x1e3c51a882719de 0x1f6446d854b09a2 0x1e6c3d583d105ea 0x23540018521138e) (w 0x113616f87b111ae 0xa9c15e828311c1 0xbd43b2880d178a 0x1ec446b8c93108e)) (q (w 0xb7c001844d10ce 0x2da460188e08507 0x11362ce83830aca 0x6840ce808f1979) (w 0x3714058844d119a 0x324c07e8283104e 0x14844e3879b0a36 0x1ec446b88d50006)))) (q (q (q (w 0x12fa141c86705be 0xc4e3879b0a42 0x322c641444d85be 0x3f446a857708e3) (w 0xa0c4718867089a 0x332216fc2df0006 0x152c5dc84d112d2 0xf02226c2df11b6)) (q (w 0x109c388855d0ade 0x2c4c01080cd021a 0x2364267851b0f56 0xc09888cf110a) (w 0x1e6c26884370a8a 0x205456a89c70f46 0x152c5dc85f111a2 0x1a6c35f860915f2))) (q (q (w 0xbd43f9844d11c6 0xb7c3a888e10a42 0x3012098c8d511b6 0x1e21e0c3cf08aa) (w 0x66c13f805d016e 0x23420c6c18d031e 0x11146428c2915d2 0x3f4080818d02a2)) (q (w 0x1e8c286850f0042 0xc4e384cf0f36 0xf2426e853f09ee 0x211c290888511b2) (w 0xb7c2de813111aa 0x63e0c5851a831b 0x9fe07e812b0006 0x153c21bc5c90c59))))) (q (q (q (q (w 0x2c4159865511be 0x26cc0d0807d0142 0x209c5b783cf08a6 0x63463588e119e2) (w 0x58c46681510b7a 0x4c446a844504fe 0x9fe29082df11b6 0x312c18d86df1739)) (q (w 0x233413f837d1a52 0x1154229813102c6 0x2dbc46d818d079e 0x6341e082df0b7a) (w 0xb7c46d8b6f0b7a 0x163463e418d8262 0xb7c2908131031a 0x1df40be83b28263))) (q (q (w 0x31820bec4971882 0x1ae43be8381181a 0x63634e869f17b2 0x140420686f713fd) (w 0x9fe08d88db12e2 0x28d443381a911ad 0x1d72159c8db0b1e 0x219c0d288270506)) (q (w 0xacc0da88d70b1a 0x304446b41a5908e 0xace46d81af0356 0x6dc46b43c1834a) (w 0x10361e088670b1a 0x3a7c6aa80ed110d 0x115673b8d92889b 0x113646d858f089a)))) (q (q (q (w 0x398408b81831aa9 0x113646d858f089a 0x61e730808f030d 0x66c05f80711b25) (w 0x12fc044879e897f 0x11344b88187088a 0x209c46d858f008e 0x6941e08867081a)) (q (w 0x11142108886830f 0x67c05b8089011e 0x6966ca8444816f 0x88405a40b7816e) (w 0x6146c981450db2 0x2fc25f80710302 0x1c2205bc0b7018a 0x2de05b8089011e))) (q (q (w 0x11146d48e1d183d 0x2de05b803f008a 0xacc4334181830e 0xa0c68241818302) (w 0x236c43381a911ae 0x33e20c2c181108e 0x6d40d4c8d70262 0x6060c28181108e)) (q (w 0x60441381b70351 0x235c14185ba830b 0x209c0c28867035a 0xeba0c0c1870302) (w 0x31c3b28185854e 0x5040a1845905ea 0x236c67d8971027e 0x30fc1d740c78676)))))) (q (q (q (q (q (w 0xe4419d82a7027f 0x506433818111c6 0x22405e805f1635 0x34d467d8e4b1b26) (w 0x69c42388db018e 0x209c0c088e30722 0x219c0d788d70356 0x54464140bd8282)) (q (w 0x2a940cd80030283 0xfc02280b9027a 0x16fc69a84ed017a 0x15943b58391018e) (w 0x2d3447188d519f6 0x209c0c081a7108e 0x219c0d788d70356 0x5040cf40bd91b6))) (q (q (w 0x2fac55280b90006 0x15943b584f309da 0x6045a688d519f6 0x11446d81af11ae) (w 0x211c0d58827007e 0x34d2063c867034e 0x6bc46b80c70262 0x512063c18110ce)) (q (w 0x23c6c9888714be 0x209c0d388470112 0x31c05e88670356 0x25c44d68d48827b) (w 0x50c22c80be8287 0x33ec05e80c7027a 0x6ac46b8847104e 0x236c43381af034e)))) (q (q (q (w 0x31e6c98144817b 0x4f605e81a5033d 0x50e044808f110d 0x69609e818781da) (w 0x61c09e8089018d 0x238a063c0bd027a 0x148419d81811492 0x115405e40c7818e)) (q (w 0x61c0d28146830f 0x2a0a063c0bd018e 0xfc05e8143088a 0xc441ab403f818e) (w 0xfe01f813c818f 0x6dc46b81310b75 0x50e01f8827027b 0xebc466837d18d1))) (q (q (w 0x237c17a876513c6 0x370c45980810f0e 0x23440a78d930676 0x235415e814708fa) (w 0x152c4fa84a50832 0x235c3a88bb911c2 0x60447188db036e 0x50c01f8827017a)) (q (w 0x111453788868287 0x60c09e414f8f22 0xfc4138d93033a 0x322209ec0bd0286) (w 0x18cc17a86370fb2 0x1e1c46f806500ce 0x16fc470847d11aa 0x6dc15788d70ea2))))) (q (q (q (q (w 0x2040c088e311b6 0x370c459803f104e 0x67c0a1819d0276 0x234409e80bd02c2) (w 0x2f40a180ed029e 0x3a240d88826807f 0xfc42380bd11b6 0x6d446b40bd8262)) (q (w 0xfe01f8847017a 0x2f646d81311d11 0x1c3209dc6990d85 0x67c07e84450256) (w 0x4f646a807d0342 0x131c2878101084d 0xc3b083db15fe 0x211c467888511b2))) (q (q (w 0x1e3423284630f36 0x288444b4101938e 0x118c20f81010d5e 0x209c4e3878d1602) (w 0x23541fd847d017a 0xb844708cf911c6 0x2ee425288d10b0e 0x4f42df88db0b76)) (q (w 0x370c74b88868203 0x1f404088b30c8e 0x2c4c0688426827b 0x2bfc1ed84cf1906) (w 0xc09e846308ca 0x4043c68ad504fe 0x238446889c7102a 0xb841fd84a511aa)))) (q (q (q (w 0x15945dc858708fa 0x33e42dd85bf11c6 0x236c467888511b2 0x2f609880bd104e) (w 0x2c41a18d09075d 0x34637e87550ede 0x292c17188e91339 0xc641d087ea8203)) (q (w 0x4f61e2865b192a 0x23a428282e314fd 0xc7c001899d0202 0x23a2080c1dd01e2) (w 0x17fc3a38af301a2 0x326c1be8e450d02 0x34632d82cb0dbe 0x50e603875f11d9))) (q (q (w 0x39144ab809504e9 0x50c0588cd91196 0x1a0c23e80d10aca 0x359c5cf82cb02f6) (w 0xc7c001865b03aa 0x40434c81dd01e2 0x3460ee80f1027a 0xf3c20d8bf50d0d)) (q (w 0x7744b884f30a9a 0x17fc57941018cb6 0x1b7c13c8681027b 0x3442908abb0202) (w 0x18ba068c65b03b6 0x9cc68a87fb0bde 0x28fc0688c9504f2 0x16241e740d18cb6))))))) (q (q (q (q (q (q (w 0x13c45d28aa48203 0x46c4c58149029a 0x12d425d86ed0eee 0x7745cf817b199a) (w 0xd5c13c83a10cb6 0x4a0a1c1d503b6 0x18440a1414f8356 0x34464a81dd063e)) (q (w 0x6bc47640d18686 0x191c058414390d2 0x60e2678a7e82f7 0x61e43688ad11cd) (w 0x21ec47a815712c9 0xdf458441a5926e 0x3c441f688788353 0x32541be82288443))) (q (q (w 0x2b1c497427381a2 0x1b044c183b084eb 0x2ea4725427f8686 0x8d2141c4fb0292) (w 0x2ae400042b387ba 0x1cc41ba824506fa 0x2f845db822f0e26 0x347453285a10552)) (q (w 0xb5416c80fd11ea 0x7b44f0832b19d6 0x1d541a1894d12b2 0x1cf44f040018e8e) (w 0x17440f685c514c6 0xaac1d742cb9d6a 0xdd411a837d067e 0x8bc16a82d905ca)))) (q (q (q (w 0xee41ee82ca8623 0x17140f68ddf0bda 0x20543dd87470eaa 0x1c8a165c6e10f9a) (w 0xac431b847d0d06 0xa3c5b88c01054e 0x1d0418f82351a3a 0x7ac4b986e10f16)) (q (w 0x3f43a38755064e 0x333a18cc3431496 0x5dc586415382a6 0xe241838b0902e2) (w 0xd0c40a83190d3e 0x293c3d0842502a6 0x5ac0b4877a82a7 0x8bc188837b002a))) (q (q (w 0x5c616a8949120a 0x15741be81751611 0x377c0a8868f06ee 0x23cc16a81710fea) (w 0x2524110834302a6 0x421282cb120a 0x1e843a3876f02de 0x1b843e686a1149e)) (q (w 0x298c15989aa8003 0x54e2e281ed1bbe 0x5c619481f5064d 0x5de0588c4d129d) (w 0x63a0fac52b16f5 0x4d65918997026a 0x4d2110c1b51bb9 0x4d605987af139e))))) (q (q (q (q (w 0x56464b89751221 0x14542af855d02a2 0x24f444c879b0f46 0x24bc267817f138e) (w 0x193429685310a4e 0xace2c685650166 0x1934159818b0441 0x1ac44a042218b1a)) (q (w 0x5fc5d58911191a 0x3f409981b5125e 0x2a9c09a803f0442 0x264c2c680b30c9a) (w 0x4d65e18e9e8267 0xb8c09a8ca518cd 0xfa09ac1b50682 0x2a9c09a82218d66))) (q (q (w 0x4cc326817f1326 0x2cd442641338b1a 0x174434e855d1082 0x1e8c084810b020e) (w 0x271c0c78af3133a 0x17c0cd4135899e 0xace13d80bf1a22 0xc7c15980970269)) (q (w 0x16fc2908efd07f6 0x215c0d38876826b 0x2d1c20e81348567 0x2cc08286ed0b7e) (w 0x1b342384135863e 0x17c0cf43078112 0x209202fc27b017e 0xc1c0d388430282)))) (q (q (q (w 0xfc773805f0112 0x10746a480b3026a 0x41437682b31a0a 0x28d42648d0516aa) (w 0x16142c481050566 0x17e09985650dda 0x4ce6f381ad1d25 0x2c6462e8c0b033d)) (q (w 0x73a09ac16b19c6 0x76408089f50ca2 0x6ac74941418b0a 0xbcc09a41ad9bce) (w 0x2a140a0816b1676 0x4d60d68b9f00be 0x1f64171867311ed 0x2c44e982f51496))) (q (q (w 0x34ec36b86f90c6e 0x9ec07e80fa84f7 0xc1e1d1847d001a 0xc460888ab70339) (w 0x60435683070282 0x4d419d8355043a 0x27d4549804907a6 0x6b40ec81010a96)) (q (w 0x1265cf858500be 0x4d61038afd1cd9 0xcec0638d3b04f6 0x31e0e981d705a6) (w 0x4d60e981d70269 0x34ec09a834304f5 0xb4c0638d7f062e 0x35fa063c1d303ae)))))) (q (q (q (q (q (w 0x4d60eb83150636 0x3f423e8a93018d 0x4d408c81810222 0x27d420c8313022e) (w 0x16140ef81010a96 0x31e02f8b9f0092 0x74c06383971a65 0x106418981170222)) (q (w 0x77c080854b13ea 0x2e7c2c2805f0092 0x76c18881d08093 0x4d60048650818f) (w 0x3407d811915bd 0x10641e98135018e 0x774080854b13ea 0x161402f804903b6))) (q (q (w 0x6bc43c4049973e 0xfc1f440c79282 0x4c446b852101f7 0x1b640938aba8203) (w 0x235c16f88bf130a 0xdb2093c5650262 0x43411b82e702b2 0x14a43bc870f039a)) (q (w 0x1e1401083fd11be 0xc470818f0f56 0xd3c1a5898b02fa 0x221446c8b4706a2) (w 0x159c4d088db119e 0x287440a87990ad2 0x233417a8765149e 0x28945c888e3024e)))) (q (q (q (w 0xfc290813111ae 0x10140c6413591aa 0x236409a8af3133a 0x15a44d088cf110a) (w 0x2e444718127119a 0x148409888d7144a 0x2da093c8d5007e 0x4c42a882df0b22)) (q (w 0x1ef447040b7824e 0x268405b8827093a 0x4c446b803f0a42 0x238c09382df0b22) (w 0x3ec46b40b78202 0x11140d140fb91c6 0x8bc66883268203 0x285454b88a50752))) (q (q (w 0xb8c5278a1d102a 0x28479d8a28824f 0x133c62741318136 0x23445cb88d6826b) (w 0xd1c5244141807e 0x566083818f1276 0x1a6c524832314fd 0x214442f84cf031e)) (q (w 0x56407d417d908e 0xc6ba80fb82fa 0x5f60838b2282b3 0xda0c0ca690281) (w 0x5ac671418d98be 0x2c1028b1c840f 0x6dc514421d8012 0x814152427b8026))))) (q (q (q (q (w 0xd4458b42df8142 0xc1e0e48d3e85cf 0x5a4665829b14a1 0x2bd41598b088623) (w 0xb545fd42b38536 0x3a346fa82b306f6 0xc441be8397092a 0x81c1af81c302d2)) (q (w 0xbc0fe820503c6 0x2afc58242b38d62 0x27f4418431585a6 0x133c285890f1272) (w 0x2a6440883290d2e 0xd0c1d7876514b2 0xb1c10d85c300fa 0x231c1be82d5062a))) (q (q (w 0x94c15381691996 0x29c1838095014e 0x2a24129870b05be 0xacc358802f040e) (w 0x34ac57b87928437 0x10bc1bd43078142 0xa5c150830702d2 0xa860508207054e)) (q (w 0x5a40cb83310c29 0xc3c0eb899d06ee 0x34ec26286990636 0xc1e584837d1c12) (w 0x32143d28425111d 0x5440b48a87061f 0x223c09a8a1e862b 0x2d0417785650f4a)))) (q (q (q (w 0xc52177c39706ee 0x28440441138226 0x315c2dc89b4862b 0x18dc23e85650d06) (w 0x133c00b8595189e 0x6ac1ce8870802f 0x20c418e8307098a 0x1ac4103800309ce)) (q (w 0x29c04a80a10b8e 0xe74542883e862f 0xc1c26281ab0362 0x20e470d8307863a) (w 0x171c35882070006 0xc6605380950142 0x5c41683071c3d 0xbbc18a83170632))) (q (q (w 0xa8414f822f0686 0x44c04a807d0b8e 0xc10380a1014e 0xd0c1d840178d62) (w 0x29ec6898e0c8543 0x5c13882a285df 0xc159802f0436 0xb2419942718d62)) (q (w 0x75c08286ed0bfa 0x44c17781170062 0x67c0d0816306e2 0xa942e386b1040e) (w 0x86c00b82710546 0x1ac400182b3005e 0x19f4112841684e3 0x8965cd83f30bfa)))))))) (q (q (q (q (q (q (w 0x365c1e8818b0da9 0x2bd40b481a301fa 0xa8c13882251012 0x86c2e38017054a) (w 0xc103802f0566 0x89200bc0b10d62 0x14ec28889bb040a 0x81e35882070b8e)) (q (w 0x1fc2fb8295169d 0x29c129870b05be 0x144203fc2070d62 0x44c66b42078a76) (w 0xa7c12986b10006 0x26c050801700fe 0x282c50c8d2a8437 0x332c112ca8716ae))) (q (q (w 0xa9c14b80a106f2 0x67210dc0170436 0x9c61bd8c5d01ba 0x1ac413881690449) (w 0x28400b829f054e 0x9c61a1813e844b 0x5fc6d88b750e01 0x2a1406a81051106)) (q (w 0x9c43998b09033a 0x1ac401783150686 0x894129829706e2 0x26c00b821b06fa) (w 0x24464340d5812a 0x86e5a785191b62 0x3a9c70d8bbf1161 0x86c0898a57182a)))) (q (q (q (w 0x34fc089421b86fa 0x17dc2fa821b06f2 0xa6c0fe809b0142 0x35410180030532) (w 0xfa06ac01700fe 0x86e09f897b0686 0x5ac1b882df19c9 0x67a112c19f02d2)) (q (w 0x1c5c10281138226 0x86e10d82a70546 0x220418882df0385 0x86a138c2530e16) (w 0x894138800300fe 0x81418881c28437 0x2bd471942059e72 0xf4409e85fc852b))) (q (q (w 0x2d1c6ba813d8cee 0x9c42e38003052a 0xcca14ac2a504a2 0x1b541e885fd1782) (w 0x1e645a3813d0a42 0x44a09ec003102a 0xc14a813d022e 0xa8c0eb82710b8e)) (q (w 0x68407e82a504a2 0x32b443b4113840a 0x3e458800f0722 0x68468d8031039d) (w 0x87c3f085fd04a2 0x86c089800f03fa 0x1fc11282710b8e 0x1ac4007c01701aa))))) (q (q (q (q (w 0x15dc68b40178162 0x2f8c1fa894e80ff 0x176c1e585d7122a 0x2e455b40d59266) (w 0x2c4c1b188f08173 0x24cc2678c8304fa 0x201440a837d15aa 0x7740ec88b11bde)) (q (w 0x37ea089c56503be 0x1e24478413d8686 0x7740ec82cf070a 0x254c5518db1097a) (w 0x201440a8981027a 0x1abc46d8e311bde 0xf1c08989250d66 0x7740ec88b10bb6))) (q (q (w 0x23c2089c56503be 0x1ad40ee8cff002e 0x1c0a09ec31f0a02 0x7740ec81df1d1a) (w 0x77c18f81131162 0x37ea089c1dd03b2 0x2b14292852f0d7a 0x1b8457c898114d6)) (q (w 0x38c453b8815149e 0x236c35886b31bde 0x240c44e85cd0226 0x77c0ee81d91162) (w 0x1ac406a8e308227 0x11f40ee81d903be 0x1f042ed85d90cfe 0x253a06ac11312a6)))) (q (q (q (w 0x24cc5f1813d0d96 0x1b8456a878b1bde 0x7641e585d7102a 0x20d423e81df03ba) (w 0x176c2ec867f097a 0x44c4a987c1122a 0x2c206ac0d511b6 0x24cc0a9813d8f12)) (q (w 0x34c16c82e311e2 0x253c2e28aa10d26 0x1eec56a87c91b5e 0x38c46f78815149e) (w 0x249435986af11b6 0x254c3e0891501aa 0x7740ec81df0226 0x2c2069c9030b9a))) (q (q (w 0x236c47887890002 0x2c3435986af02ae 0x293c26787a1124a 0x15941e38c2f189e) (w 0x253c06989330ea6 0x19d415e883481ab 0xf445f6847d13da 0x38c42e2860117ae)) (q (w 0x7740ec81df0d5e 0x20543dd83cd0796 0x1f044a986e1158a 0x44e4a780d5122a) (w 0x20d402482bd0765 0x133c2ae841f0c4e 0x1dbc3d0811314ee 0x1f044a98747149e)))))) (q (q (q (q (w 0x7640ef80d5122a 0x1b5c1be858d03ba 0x1d4c2b285db0bba 0x3a3206ac0d31266) (w 0x2da409f805f1676 0x279c1b880b10562 0x1f043ad895311e2 0x18bc5f1841f045e)) (q (w 0x175c0ef80d514ba 0x30bc1e581dd03b2 0x177436b837d078e 0x24cc3a985650bb6) (w 0x280427e40d381a6 0x176c1e585d717c6 0xe8c0c48a0081ab 0x177436b81dd03be))) (q (q (w 0x20d2089c7530bb6 0x67c735807d1712 0x24fc0898915084a 0x253c370878b01a6) (w 0xe8c0c4893301aa 0x177436b81dd03be 0x3732089c7530bb6 0x1f44eb82a70562)) (q (w 0x1d0408980b1033e 0x62406a894f0e8e 0x7740ef88f10746 0x1d4c2ed85dd0dae) (w 0xdf47468b0881ab 0x1b5c1ce8877035e 0x34c49f85db0bba 0x7740ef81d901aa)))) (q (q (q (w 0x1acc7158a248227 0x6bc3a985650226 0x177436b839d10ee 0x354069893f0bb6) (w 0x3560ee81df03b2 0x24ca089c63916d9 0x175c52e841f171e 0x35445880d3127e)) (q (w 0x54e0ee81d903be 0x34c49f8a791265 0x77c0ee80d51162 0x2f4448a418983b2) (w 0x17145cc841f0916 0xf1c4a98153129e 0x38c445880d3127e 0x35452787c914ee))) (q (q (w 0x11f40ee81d903be 0x204c17f834482a7 0x169c29a8dfb15c2 0x293c57c898114d6) (w 0x240c44e8def102a 0x7740ec80d51162 0x1e044a9849703be 0x38c4069893f08fa)) (w 0x236c0ef81dd03b2 0x7f60c486b30d5e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4746653352264193002140896990715933),(1,14362787926),(2,163425615864559321056148537350),(5,1026919682631073927),(7,69823362131481580149243950),(8,1026919682631073939),(9,657604719695413264),(11,1040449174217523246),(13,14362820694),(14,168798166894700920821188868643951332343842),(23,12215246902),(26,8633923006042299809964),(27,1139531657909829664),(28,1035947225669755014),(29,1049465171377447046),(30,1139543212648267957),(31,12214255649),(36,1139532212229767201),(47,139103053217825),(55,12987070831177367224352),(59,626470204061682467768225734801),(63,12765709898994048802842),(69,126456119214177),(70,1080990366688133217),(72,68915745429563624255717533),(73,968388282986668167),(79,13355924651156800397354),(82,1058472919918043271),(87,76473450461725696653500592),(88,1425454),(89,14362001441),(90,134702591033512),(91,14564114486),(92,4564077014091612789087757596278927),(93,104580717400733504317603866),(94,123707273224246),(99,1035951070067343393),(104,1139543208486166561),(105,1876193),(106,2072805),(108,116560246309013),(113,1035945575932190859),(114,10537255051),(116,1053968764427231282),(117,2028404386284037923462673126735878),(119,1085496718249025709),(120,1139543212178546904),(121,4612194978517769216032),(125,9298167919531904401495),(128,6715321990444676595766),(130,85772108693537),(135,747788327911460538984306098190),(137,563012083009773610),(138,1026942225639629000),(142,824256599686324359),(143,32989308600346),(144,626468388938715869480406302854),(147,6456999969384713953306),(152,1008902533597487137),(153,54408008319310177917214753),(154,481935743771140175),(155,72846451628441024945823924),(156,12322888959833724805134),(157,206724628414520),(158,14429937710),(159,4026990640),(160,8855446074959027961910),(161,1008908581581832225),(165,4381532852081048213366829793575056),(167,5387097863744825597981),(169,1080990369775796305),(172,1135030265762463896),(173,122407096840672632358789126),(174,247617327702812490298950893574),(179,1062978720112394283),(184,767611684168065468537604784168),(185,1711436580092354587),(187,8634107646472209489946),(189,10268762158),(190,11437373171306854801433),(191,123155504037921),(192,8855446079358685855798),(193,63777782030386),(194,175933739204664),(195,7600896313666168094752),(196,15368585248),(197,343),(198,1139464037944721440),(199,50033685356566),(200,66498742205441671552966795),(204,12683968544),(210,70729023338871046418128928),(212,12684034080),(214,6641602578040793202721),(217,824256598410469415),(220,80273610948643),(223,747786511497275891038583717902),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(230,14905419600110310195234),(231,92918531571846),(232,95117554827398),(233,99515601338502),(240,194620672491619),(249,10846928735012546469894),(250,508963389251969080),(251,846779546430816403),(252,579424854020289055635369484460),(254,15369691168),(259,113811198656646),(260,69520023853914703256576147),(261,1035927981128999046),(262,63777580441625),(265,6368939089060312379136007819632686),(266,1013429227599626264),(267,8389361693),(268,123709487775768),(270,72846304054463144421294215),(272,14428848161),(275,32040297801453765893636102),(276,4026982432),(277,13892796551),(278,837755302798901281),(281,8412728729037709107342),(282,2170465435547780508135207559380998),(287,842258351462817825),(288,80076315231497168894443141128726043989931039884722186),(289,777516413555760094553181634604),(290,10994736881380184383498),(292,132502896615563),(293,8486511180284925698087),(294,1035928529944756248),(300,837765199746654346),(301,1053937981860438154),(302,1053944578930204810),(303,8855364976076176875535),(305,7383589410300383433029353218596896),(307,25942769225122153660669548427196984680334556897306),(309,481935193277063238),(311,132506252083345),(313,139104395567159),(314,1008892084880891931),(315,1139534413333717165),(317,8264798949741574537249),(319,522474735406604320),(321,547234787217611050929297162374),(326,1360149213027319846),(334,24830951459),(336,175925887426592),(342,1657386792527454249),(351,2271877479334687806636249575604240),(352,842269349196734606),(353,132503030833198),(354,72543814313632103021019278),(357,3948067152568544321583),(360,8855234388181939994758),(363,65289816381322892860866696),(366,1085494517749383337),(367,127005338452103),(368,1085492869623087313),(371,25840670941201),(372,175924612169745),(374,936862531476611143),(376,623965910684152492540360851488),(377,100067639189650),(378,413),(380,968376734557814923),(384,7600761199081552543776),(385,114363102224523),(388,277330306866150144393750085666),(389,8634008573885799587975),(391,7018293141066930305647749385347098),(393,972877035583225992),(400,129206576603275),(407,1058448729185902765),(408,55616786497414924738887814),(410,59485062437019639940397353020015870024),(414,9334899231356983967769),(420,1441184319908610073),(422,25841274978329),(428,1008892086827352125),(429,12550643862),(430,1441182670238515217),(437,940939013525403961419945697309),(451,1058472368484507787),(454,563000534647439389),(457,2515266397298923014271456770277404),(461,85772107980828),(475,104581381609634144050708506),(490,11142189231282564972561),(491,33067857343278268256500813882572209388418291269666),(496,12027664488512367419398),(497,481918149437308975),(498,132506990485703),(499,467997858884264306003884032134),(501,132505044328583),(503,7933036814229268979851),(506,3948067152569081397327),(507,65289927305010855409795206),(508,579425459516324627913773269126),(512,109412398870107956376723535),(516,1139540462124204220),(517,68723436568618),(522,13577366650333239713809),(529,1008919575892967457),(534,100065759068192),(535,98416626581638),(539,129758144422090),(540,1630361895557537869),(541,15201202598601981952025),(542,9335137998014410047640),(543,85770296500252),(547,277331515939638287204440408098),(548,113813212414094),(560,1504246261309063238),(561,1504246261309063182),(562,1504246261309030414),(563,1504245711217672206),(564,76171219020333936612565192),(565,79171347496993),(567,113809789468807),(569,139104395993295),(570,132506252337328),(571,1085491219147604110),(578,1010189298781438891347935494169),(584,123314603015258981840576578),(588,111834936401166702297595954),(591,1053965467771551777),(593,1026937277300465809),(596,500916249433730844048614312445708524388418),(603,118211392782471),(609,53332421509149),(610,9335133493863080427692),(612,85772108251169),(613,5132006768333451525835748721254424),(614,130872714015360478022664247),(616,1026944424662892697),(618,50031738830877),(620,1053965468308422689),(623,2515288693821595278891962281033762),(626,20771479613849797588214764032659619874),(628,94018781536390),(629,959382729375531144),(631,508960090112852000),(634,58830449360938),(639,9298240006262598221958),(641,11745280135),(643,20771215915279992792381778674554478618),(644,134706013634740),(646,1540279456911474758),(647,1540279456911474710),(648,932341339932147846),(649,1540279456911376406),(651,138553499295945),(653,1540281106246066198),(657,1008889885925007393),(660,117269494288334069109948482),(667,1135030815048302737),(669,13892968595),(678,1139532216323981517),(681,8264798946442770391065),(682,1085492868750647503),(683,15772434571),(684,114363102445713),(685,842273747041992855),(686,1558296054712647754),(688,1558296054712582170),(689,1558295504352788506),(696,122407429003680743806222365),(697,563013732679770189),(698,100953940049993599566864398),(700,13872654188542725644316),(701,123314123386407213708361757),(703,62126433763345),(711,1139536064882999453),(716,6510962994683817036793285074894880),(717,871585957584304634248542478368),(719,827014676888993628745944915982),(720,463901001343385614),(721,5792975780659187466264),(724,94912114086816708009779233),(726,968360241749172248),(727,9298240006267967348906),(728,1585320401323098144),(729,1585320401323032608),(730,1585320401054597152),(731,9335079445721696100561),(740,1859799),(741,1139526716819398811),(752,1139543212648112304),(756,2176927492972508094490),(757,32438814507037),(760,1026944424864243865),(761,9335137998015013798062),(764,8670902070828774801575),(765,32438814482449),(774,13282160193960348811304),(775,563012079787966481),(777,128108541313192),(778,5608467799828595417175),(780,13651072556336153288754),(781,132506587996365),(787,123708951314577),(799,8389361723),(800,8671005660219488985293),(803,11745304711),(804,277331515939561726010775109666),(805,14563647544),(806,123155503128600),(811,3800385095994014294027),(812,1139543212312625357),(814,8855504637148823773366),(815,70730646913613844569997446),(816,9298244509318241820880),(817,1035907085978312737),(819,104576031409772597604737053),(822,86321730314382),(828,72846525437937515333279914),(836,132506252345520),(837,562999986703786013),(840,463919145969901590),(842,1080959577744703520),(852,68725651234845),(853,1080977169931051089),(869,100949253950924861789822993),(870,824244503850336284),(872,8855256894083166822423),(874,1540314641283465238),(878,1080977166776877137),(880,424),(881,14351864145614343323654),(882,8486466158039661658246),(883,14499438098204019736582),(884,837748151007264784),(885,14315123789751604543522),(886,123155772538913),(887,14942159955973048975366),(888,62129319837744),(889,15089887040847405711394),(890,1053921485226065969),(892,129204361674891),(893,1544767111539646486),(894,3547451),(895,846818694612989590738297348151),(899,3318031),(903,3186967),(906,436899197472710682),(908,85771571437601),(909,126458200187019),(910,3514653),(911,14499591230488700059682),(912,8855364980473217122336),(914,126034796609696959604080660),(915,14499591248083033849922),(916,563003285641232413),(917,10884029392041627942946),(923,1139531664017686696),(924,8892384612298606108870),(925,1026944424327389391),(927,4868323061667661309640852731199628),(928,3547439),(929,1058448728984338571),(930,12282175630),(931,432),(932,508955141706686497),(933,1657386792192172049),(935,113813011087535),(936,1085492869622636697),(938,3547447),(939,13208332681418425950255),(940,1085491220020134095),(945,80273610948709),(949,123708548259985),(951,3547457),(952,3187015),(953,2028448957264014187361744988487686),(954,34714767659307675080390828503549783776222511530018),(956,14942313105852063088706),(957,1035908187906162790),(958,15052993570294320398402),(959,1080944184179867760),(960,16175112400),(961,1693417238075727897),(962,9335137998015148269772),(964,14429937839),(965,3481935),(966,3514703),(967,1139536065151049873),(968,13892788359),(969,702641815480746012),(970,3383639),(972,3449175),(973,3514711),(974,562998335959924768),(977,3514715),(978,1053922586415644778),(980,113809789468817),(981,1540281106246066246),(982,3514721),(983,8264825939997686505495),(985,8634008574435555172495),(988,12987016787981637378080),(989,3449191),(990,139104395952333),(991,3394610785512998912070),(993,9298212941231439978587),(995,139104060022955),(996,3416427),(997,1950160347436867622),(998,3481963),(999,5387097863744826122273),(1000,1080992568865276009),(1003,14942313108601580388418),(1005,68727060914235),(1006,96217804750987),(1007,1441182120482701329),(1009,11745239063),(1010,129207784136843),(1011,111229477380744087111344231),(1012,563012079788089376),(1016,68726054150231),(1019,79170877267997),(1020,371),(1022,85768417263649),(1023,1441214007192518703),(1024,114860719424487787185266717),(1026,8389361724),(1027,563013732679909480),(1028,842269349062525062),(1029,9335079445721964552407),(1031,103375480398456633684475911),(1032,3383667),(1034,420),(1035,102264782405689),(1036,1080966725309087856),(1037,1441184320109936669),(1041,70730425516595134570651674),(1042,12282183827),(1057,684627416971264024),(1058,1080966175620202557),(1061,747786512751681557483191918630),(1073,111229661915688235847770129),(1074,8634089654073933029528),(1088,129205234262155),(1089,1080947483117223969),(1091,819735405792378934),(1093,837749804301860922),(1095,927821796849270862),(1097,8892123330394641072160),(1101,1139544862318485724),(1103,7896026202252887867535),(1104,125903880405126),(1106,32439284351002),(1108,8633918497494601515146),(1112,1135006073687965820),(1114,4611951761595419590678),(1116,113647882516881594819444832),(1117,118211392774289),(1118,968376734692081697),(1120,170427993727014),(1121,1135020366264647741),(1122,819738151819616310),(1124,5387097863744825597977),(1125,132502896451729),(1129,9335137998013805740176),(1140,1008923976758140986),(1169,24832032869),(1171,14027415695),(1176,916146359717779701518425276432),(1189,8486322008206566809616),(1195,1040428282691068039),(1203,1396146123604959254),(1205,1504253408134668358),(1206,196819561537603),(1207,196819561537571),(1208,125359158403281),(1209,1396146124410445865),(1211,9335110972568892022937),(1212,1035951067181686880),(1213,4026925088),(1214,1080987066072694873),(1215,563012083009585200),(1216,3449209),(1219,113811266027566),(1220,9298001285247925452954),(1221,1026940026482163865),(1222,111834272426525270594928690),(1223,35062427851554093640450073),(1224,1053968771675086944),(1225,16980074653),(1226,118210050629785),(1227,83568923975735),(1228,13577366650333239574575),(1229,32989308665882),(1230,7785349176),(1231,123709488234649),(1232,53332220182560),(1233,111229809129352856005836879),(1234,3383611),(1235,111230030769542853118722102),(1236,3481959),(1237,58830784872486),(1239,12618036867212570648598),(1240,9335106467319728660618),(1242,1080987069696835665),(1243,188030850195478),(1244,8855473083357954695207),(1246,1441220604194979865),(1247,11142297321521979711530),(1248,309519165923712734181814820878),(1249,11806848545763050848288),(1250,1080949679992873053),(1251,428),(1252,1008891538548326433),(1253,1008920126051999777),(1254,1008919576698273825),(1256,702640715096104976),(1257,131951059410991),(1258,114363102060679),(1259,11142315338119512449038),(1260,508960089575907360),(1261,15200626076826246447136),(1262,1013423728900579470),(1263,50583642456090),(1264,170427993702438),(1265,1441220604195176496),(1266,9335137998015282348220),(1267,1062978719843836079),(1268,68722698223645),(1269,108202661326189092844003375),(1271,2629947),(1272,1139543212648366288),(1273,1139543212648317130),(1275,132506252411087),(1276,14429667481),(1277,14429659278),(1280,13892968602),(1281,963850593868234838),(1282,32989308706842),(1283,1013428123927216264),(1284,1058459724167897239),(1285,9297816617319285096494),(1286,111834493805477350249201714),(1287,14429593735),(1288,2892097),(1289,132506252411081),(1290,3449143),(1291,4612208486565724749856),(1293,522467590392963097),(1294,3416379),(1295,80273610948698),(1296,1884387),(1297,4612208486017445355549),(1298,53332488683552),(1299,1134987379708313724),(1300,1008886590141939808),(1301,837755852756664378),(1302,594245071879327059109264850984),(1303,1139531664219070610),(1304,1135030261601239129),(1305,1139536065151492249),(1306,1139536065151606984),(1307,1139513522277163178),(1308,7342856270845887814182774099501152),(1309,118209245290641),(1310,72846193360509895997751472),(1312,3481903),(1313,1585320401323089952),(1314,8264798949191549976654),(1315,14832787606),(1316,8389328952),(1317,30790016974870),(1318,47832447205401),(1319,416),(1320,846779544618819726),(1321,7822338331537795268742),(1322,9298244509316563935374),(1324,3383607),(1325,927825092095434830),(1328,3088727),(1329,1612345298024587305),(1330,463901001410535438),(1331,8855491099951259574315),(1332,1008923976489705526),(1333,3416445),(1334,123157516910649),(1336,13893066891),(1337,8855473096552094556231),(1338,846849518089044367295929499720),(1340,563003285842821152),(1342,100065222270992),(1344,11745312907),(1345,10336018579),(1346,12550611091),(1347,102814740168794),(1349,32439351566374),(1350,113810661916807),(1351,4612167953620597448730),(1352,113811198787734),(1353,132506252288153),(1354,824243954093621272),(1355,1414163272303042586),(1357,68010231755555856700014646),(1358,139103322112157),(1359,68723436552224),(1360,7785431122),(1361,1085497268005109960),(1362,65289927305010855409819782),(1363,1008908581313396769),(1364,138550948626493),(1365,53330005327897),(1366,1035930179346415677),(1367,1163287),(1368,1135035759427665981),(1369,1612350795918393382),(1370,13624287371),(1371,68010047157495888950247560),(1374,4280081524847844720672),(1376,125909115543766),(1377,277330306866150144393750110242),(1378,3481969),(1380,138553498763357),(1381,1135039063399211180),(1382,1080987070167130256),(1383,1040445877024571527),(1384,8486150848334338334799),(1385,30790016876566),(1386,3449203),(1387,3416435),(1388,8634008580482332450958),(1389,11806970149549589790752),(1390,8302030241399103266870),(1392,208915598639164),(1393,102265051635847),(1394,1035927975893524519),(1395,1666385743700254775),(1396,13892763783),(1397,1053968769124950074),(1398,53332488618016),(1399,827016490278277024780626026510),(1400,10537320595),(1401,6980042808),(1404,63779258556504),(1405,32439351566358),(1407,4169428079254035374094),(1408,827014676003959742973000204302),(1409,3691380768),(1410,1139543212648317098),(1411,1859767),(1412,4026990624),(1413,846779546565034131),(1414,12765628834750780792858),(1415,4888642615820090189410923829395631),(1416,563012083009732650),(1418,58830784905258),(1419,30789479956497),(1420,129205167079563),(1421,10335953035),(1423,8633913992245169733770),(1424,26391433527334),(1425,1396148323836420118),(1426,1008885487811043375),(1427,102266795671609),(1428,8264979098121628237856),(1429,96216797241383),(1430,1139543212648333537),(1431,32989040082969),(1432,14020088509750865256508),(1433,1441220604195168288),(1434,2028466290842674116885172300431366),(1435,8633913992245169840270),(1436,131953610063929),(1437,12282183833),(1438,626470506366937860168507170961),(1439,76473450479740095229968564),(1441,14429937811),(1442,106394770212925612774662176),(1443,12215058489),(1444,131953543487632),(1445,123709555384531),(1447,9298240006267967332527),(1448,648571678695759951),(1449,128656552321179),(1450,1026944424662982860),(1451,102814740168732),(1452,15503671382),(1453,1026944424528707788),(1454,9335137998015148032176),(1455,8195009587544643838644278230581282),(1456,53330273763357),(1457,62126098341920),(1458,15101264077),(1459,123709421101208),(1460,62126433886240),(1461,1085491219147350155),(1462,59380809392170),(1463,15101296841),(1465,1139543212312354989),(1466,8892357587952934977693),(1467,1008891537675518010),(1468,1135039062928457784),(1469,62129319903288),(1470,1135039055009611832),(1471,109414501771908560867213354),(1472,123617277192004462493057056),(1473,1135030261869445180),(1474,123709823754385),(1475,12618608822715979259926),(1477,72544035336753077767831608),(1478,175930249486368),(1480,563003285842886688),(1481,1441220603993653277),(1482,916185040805901156987932467227),(1484,13356005721448725102666),(1485,127007553347719),(1487,123155772473377),(1488,8855274878243026100282),(1489,508960090113040416),(1491,114363102052491),(1493,13892763793),(1494,84672462856331),(1495,13577312604388730871887),(1496,1585320400450560032),(1497,96768432914478),(1498,111230030877629241759285296),(1499,14315123789751940145186),(1500,1026944424931295389),(1501,8276094665860160089353458796740640),(1502,9335137998015014084814),(1503,68727060914236),(1506,1139531657842524185),(1507,1026944424528289937),(1508,34155954825249611701420046),(1509,114363102478471),(1510,123151342837847),(1511,15101296721),(1513,13577312604388260962351),(1514,100617059360865),(1515,1612350795918622790),(1517,13429788193594314203180),(1518,13355924648406880313355),(1519,123709823844433),(1520,14905419600110645796898),(1521,1062978719843991756),(1522,47833453633558),(1523,222108463186019),(1524,846779546498138282),(1525,15101239504),(1527,411078048925822023393198867443441444667426),(1528,91282754466637057448337422),(1529,11806425144171730042905),(1531,303),(1532,71946493676244855658828510660783128590),(1534,12655605966222662238240),(1535,15089999657227509891106),(1536,12322906976431257542670),(1537,132506252443793),(1538,8117522241875204046988),(1539,53332488675408),(1540,8634112156669644849190),(1541,1053937981860438159),(1543,13208377722364716834895),(1545,8892393607395178643488),(1546,102816485294234),(1547,1013424829015400495),(1548,15975555966604409176111),(1549,1612350796187099174),(1550,247615513981987629636415406086),(1552,1261583),(1553,1085496717980852429),(1554,6641602578040726118458),(1555,1630361895557636173),(1557,517249969260297448407461202620828797698114),(1558,203418040549458),(1560,927827290380279867),(1561,886435798775119776134115835951),(1562,1261591),(1563,221207),(1564,8634004010904221769771),(1565,96768768565387),(1566,118207634554904),(1567,321),(1568,2292159902540046377448017102250018),(1569,66498447057536491931697290),(1570,96768768688143),(1571,1053968768856514614),(1572,108207494967681376829784143),(1574,481917599413035034),(1576,1711436585461702748),(1577,76473192009122789901680778),(1578,132506990739537),(1579,139104060408025),(1580,32438747373585),(1581,15201202598601914843161),(1582,842273197286178962),(1584,3758489632),(1585,11806479219253095694365),(1586,481918149437284378),(1588,1058449279075721355),(1589,1085492869623152852),(1590,8634112172063478898702),(1591,8265109705263225643104),(1592,1693471117836976218),(1593,13577366650333038239821),(1594,1085492869623152855),(1595,1441220604195176480),(1596,1441220604195110944),(1597,100065759699032),(1599,14429905038),(1600,247605539200129040543652315146),(1601,50583642497050),(1602,1558295504688332826),(1604,1657386792527716369),(1605,1228827),(1606,463920795304517711),(1607,121509860958346),(1608,1657386792527724591),(1610,139104395690157),(1611,13892796561),(1614,1008892088639234076),(1615,8486479672687237652682),(1616,53332153073696),(1617,8670987639222433071242),(1618,14429692051),(1619,96768433111086),(1620,1080925489394802714),(1621,8634112168222034092202),(1623,247614002861602096447494873094),(1624,114363102445743),(1625,1080966172666945587),(1626,1139543211641364653),(1628,1558357077608030234),(1629,11806735941475158581280),(1630,842273196279382070),(1631,1058470171071824010),(1632,123709823770769),(1633,1134986277444886544),(1634,91277847448039477437923375),(1641,1135039057962598461),(1642,1085481323207401670),(1645,1135011021960085660),(1647,98416425255046),(1648,139103322112205),(1650,788210208669253766),(1651,118207634554970),(1652,13651153614532107526199),(1653,1396148323836420134),(1654,83569394008097),(1655,139104395993293),(1657,100615448510488),(1658,69518621698681120282239015),(1659,2089335797133173826439968242941962),(1660,139103322177693),(1661,1026944424863801489),(1662,113811735658631),(1664,111834272426486779701772304),(1665,1080959577744670752),(1666,1139536065151565969),(1667,927827290380263451),(1669,1932092624492707862),(1670,11806479189566281744401),(1671,100615448510550),(1672,963870386017198219),(1675,1558296054712688666),(1676,84122774093914),(1677,103366643605651),(1678,1228815),(1679,11208343687),(1680,96722330548270654896406560),(1681,6752323568832181616776),(1682,76473450479740094089068732),(1683,69519950030899164897984651),(1685,96217066496016),(1686,138548934877277),(1688,138548129734672),(1691,56826413423925238221193367),(1694,1139513522210095274),(1695,8670987641421523443850),(1697,138553566240924),(1698,15100256345),(1699,25233760344),(1700,1026944424327389329),(1701,96768768532615),(1702,12987016787981905813536),(1703,8633913992795529773222),(1704,1657386792527913008),(1705,1657386792527913007),(1708,1139544862318485692),(1710,62129386946608),(1712,113259898847289),(1714,1013423729169260689),(1717,963872585039945786),(1718,83568655515672),(1720,8855378519866314449039),(1721,123155503587415),(1722,123159664853081),(1723,1080981022584717456),(1724,824239005419749462),(1725,96768768655499),(1728,100616790794378),(1729,62126165450784),(1731,842274297670394003),(1732,335),(1734,8855364996965891448886),(1737,84122774093878),(1738,10268844167),(1744,1612347497450889254),(1746,9298086833846011830353),(1747,7600761199081552486428),(1750,114912791191690),(1753,9298194954321929101383),(1755,72846488521905530851418279),(1756,12282208403),(1761,11745337483),(1762,11745280145),(1763,96723363809133159824875552),(1764,8707921672960638042284),(1765,824254949210833034),(1768,56221839838157080735432850),(1769,1711436583984914461),(1772,8671005660219421343883),(1773,100615649910926),(1774,12618581870388051640342),(1778,247606446115881703097323814922),(1779,810742502202146832),(1781,8412728729038313152669),(1783,1135006073687965813),(1785,8412557571359201657000),(1787,6936818045460759527558),(1788,409871001766641678),(1789,1693417239149862968),(1794,1540281106178449430),(1795,846779546699481258),(1803,810742502202212376),(1805,1053941280395296874),(1809,1008919573410086987),(1811,8633913996085943459883),(1812,8264843986837359870045),(1813,8265105214309727010905),(1816,1035926881885814886),(1818,1630433370859986986),(1819,1085495067438088337),(1820,1441214007192444960),(1821,1819518574713471015),(1823,96723363782084074471358512),(1826,132502896590993),(1828,1693410641006223415),(1830,122408351372412926619615298),(1831,12483747926),(1832,1139543212648267893),(1833,792729753094307879),(1834,13208332681419566997542),(1835,12617998493),(1838,84672462856327),(1839,113812004118673),(1842,10537345171),(1843,411078048925814595148352666896638757109794),(1845,11745312913),(1849,102266863099993),(1851,10537279627),(1856,113261912113209),(1860,1026944424595398801),(1862,819754099772031033),(1865,810742502202245148),(1871,86321730297995),(1873,109411734719758510718410799),(1876,1013427026764472460),(1878,13651032017342168522807),(1880,1026919682966642856),(1883,113647882516860699668856888),(1884,8855491099955487432747),(1891,837753100084912186),(1901,13577884628611884597296),(1902,1058470170803527819),(1906,13892821131),(1907,12282110087),(1910,10537320587),(1911,113809789468811),(1918,1013427577862815896),(1919,72543851175594503158562960),(1920,13893034119),(1921,837755300987248698),(1929,842273747645841542),(1930,1035945572240769113),(1934,1135030265761988697),(1937,247610677356250354299502420008),(1940,1080987070233444441),(1943,1058442681200550027),(1945,4868347803239040392869647495847968),(1946,684627416971264057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521636 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54c52486b11d19 0x11f43c080d51162 0x7640ee81df1c56 0x54e0c481fd01a6) (w 0x236c71583431339 0x34c35886af1bde 0x77c0ee81d901aa 0x3b408881488313)) (q (w 0x365404588a106ae 0x21dc42b8de71cee 0x2b040d781b5036e 0x24fc0ee81d903be) (w 0x3b60c4815301a6 0x23c40a88be302ed 0x26544fc87910c8e 0x215c2ed83cb0bae))) (q (q (w 0x236c40a89810f06 0x37bc069893f0d66 0x7740ef80d501da 0x18c529417783b2) (w 0x32944fd89f902ee 0x215c1e683cb078e 0x236c40a89810f06 0x37bc069893f0d66)) (q (w 0x7640ee81df01aa 0x3094450417781da 0x46c0ce8d950112 0x4cc2c086a913f6) (w 0x1e0c42b817710ee 0x236c6f788151302 0x34c49f80ed0d66 0x7740ec80d51162)))) (q (q (q (w 0x2c2069c15303be 0x3b60a880d59cd6 0x13ba099c37d027d 0x2bb20a9c3430a56) (w 0x34c3c741779882 0x143c53086c48313 0x7766c188f683b3 0x2f1a0efcad90549)) (q (w 0x1a6c78e41fd81a6 0x4da102c6c10d8a 0xf3a09bcc2301a6 0x34c519421b81a6) (w 0x8960698a34843f 0x1cea138c0d31315 0x34c5aa427d81a6 0xa5e06982e0852b))) (q (q (w 0x4214cc0d309a1 0x34c005401181a6 0xa6e06987848017 0x31aa14fc0d318e9) (w 0x34c4b842b381a6 0xbbe069858e85c3 0x1552183c0d31a91 0x34c08a431181a6)) (q (w 0xc560698df2822b 0x2cf218bc0d31b6d 0x34c67d431981a6 0xc7606985b68637) (w 0x37aa199c0d31015 0x34c5dc434581a6 0xe260698d2486c7 0x3a221cbc0d31a09))))) (q (q (q (q (w 0x34c078439d81a6 0x246069809081e3 0x2d6a1d0c0d30ea1 0x34c05743a381a6) (w 0xf060698eb0815f 0x7e21e3c0d30945 0x34c4bb41f981a6 0xf360698b3e8797)) (q (w 0x17c2119c0d30465 0x34c03b43cf81a6 0xf4e0698a3c80ef 0x2dd21eec0d31659) (w 0x34c5ae43e981a6 0x34e069821c87db 0xf241e183630565 0xace0838966843b))) (q (q (w 0xf0e1de83bf1859 0x119a1e4c81515aa 0x13d43c6822f188a 0xefc1dd83b9138e) (w 0x11840568b02881b 0xee44e3878d08ce 0xa9c164882b0776 0x2abc19540ad881a)) (q (w 0x119c03e828b0686 0x1d1c27a878d0eaa 0xefc1dd83b9138e 0x23ec056c0ad0162) (w 0x27dc2958900881b 0x1abc47e850d0a42 0xef41dc89c70f36 0x84c63c440d881a)))) (q (q (q (w 0xfb2109c38518ee 0xed415082a706fa 0x394413f44178686 0x17842ff837d05de) (w 0x9fe327868107da 0x1fe41de83bf15cd 0xa6c2a68c568833 0x2b5c1e1890b0c9e)) (q (w 0xee4290850d0f2e 0x23fa14dc8fd077a 0x23f41dd83b90f7e 0x240220ec5650d5e) (w 0x4ea210c52b07ba 0x10743ca889b0fe6 0xee41a184210a1a 0x241c35788fd077a))) (q (q (w 0x157447f413b881a 0x24042dd841d8aca 0x1e6c3d1850d0a56 0x4ec48583c30fda) (w 0xee435788fd0536 0x103448383bd0776 0xdf472b886a8277 0x20ac630813f0356)) (q (w 0x19e434282a70592 0x1064472825313ce 0x94e09d8a21063e 0x118214dc41911c9) (w 0x19ec58788fb1b12 0x28841dd83b913ce 0xc7c129829b08fa 0x26a437042538276)))))) (q (q (q (q (q (w 0x94c45b81ed0bda 0x4ec48283bf0772 0xf9455142538686 0x94c05689068537) (w 0xd0c0db83b4815b 0xa9c1e1c7470ede 0x2404257882b0d02 0x179c2ff867f0956)) (q (w 0x18dc1dc88150f76 0xefc37087cd0c42 0x4ec4828253120e 0x2b605688fb0776) (w 0x1a643d1841d0db1 0xefc1dd8aa1138e 0xf244858133077a 0x2b448482b10686))) (q (q (w 0x1eec5eb4133916e 0x24241df83b9102a 0x26da09dc905015a 0x23fa129c1330fc6) (w 0x3f454881510ac6 0x4cc1de83bb136e 0x1abc4e387a30f36 0x1abc12941338276)) (q (w 0x23ec230848f1056 0x24241dd83b90266 0x1e6c3c6813b015a 0x1acc46740ad938e) (w 0x1ac44674133815a 0x31a46fb40ad815a 0x94e6c484668277 0x1eec28686b712d9)))) (q (q (q (w 0x271c55088150f36 0x2b4482813311fa 0x2b61de83bf0772 0xc22099c39503ed) (w 0x7de36286c30d3e 0x28921cac5c91609 0xf0c41d43b98a7a 0xeac0bb43bb91c2)) (q (w 0xaec1c9856d015a 0xbec3794177856e 0x292c584834d0552 0x6d41a08aab090a) (w 0x2e1414a434d815a 0xefe0d3881a877b 0x1b721e1c1b106b9 0xf2651289a10ada))) (q (q (w 0x258c4708b3311ed 0x38e459c8b08881b 0x360a20cc2f50eca 0x86a20ec91b1d02) (w 0x10863b5831b15ba 0x122c4d384dd0496 0x1bcc37886010922 0x98458188d911ba)) (q (w 0xa4414781bb0422 0xbfc3708a41158a 0x2d1c20e82b10832 0x1082108c0ad1b06) (w 0x121c3bc88d709ba 0x1bc40e684810916 0x2ed446e826d069e 0x1b84562888511b2))))) (q (q (q (q (w 0x2b45a382ff0562 0x8440408a7d16c6 0x84620e84191b06 0x2b404280830dc5) (w 0xd841ba88f68107 0x2edc0418293045e 0x2c0c16a80cd05f6 0x26e459c832b064e)) (q (w 0x8444a888ab11c2 0x290440a8a15083a 0x20e20c837d0dc2 0x2c12042cbbd0079) (w 0x25ac3b9421184ae 0x37e42ae856300a2 0x133c2978525166a 0x395445142fb815a))) (q (q (w 0x16d2210c1bb0382 0x2141e644278a56 0x2c18a8d3c810b 0xc564228b088017) (w 0x2df21e6c7c50c19 0x2fdc4eb44459672 0x257a22ac95f089b 0x62405444598b8a)) (q (w 0x11860068009043e 0x232233c54b06c5 0x320c49544718d62 0x2a0c0a889390d66) (w 0x13540b38c6c890f 0x151423e892708a6 0x1ac42dd85bd1ae2 0x87c2308b6f1236)))) (q (q (q (w 0x121c2b2857712c6 0x11c44a281a100fa 0x206447b81111272 0x2a0c0af887d0012) (w 0x2a94209851e82cf 0x2812209c545140e 0x23dc0b388e1108a 0x2a0c0a8881902be)) (q (w 0xd041e141678012 0x11861a883be8787 0x36e417a876510fa 0xefa243c16710ba) (w 0x381442e43bf8682 0x1b4449c89c70f36 0xc7c0b38ca51256 0x12546dc88e0892b))) (q (q (w 0xbd43b283be892b 0x125443e816710ba 0xaca1dfc48711c2 0xd4458442b383da) (w 0x59c42e837706fa 0x10bc1df88f702d2 0x23dc0b4800d0012 0x59c42e81a7077e)) (q (w 0x381449c442f90fa 0x59c24ac85d090f 0xd6c092892b01fa 0x23dc21789c70f36) (w 0x119c1e74167877e 0x16ec2c3827c877f 0xefe1df83cf8b7e 0x8d2217cce10745))))))) (q (q (q (q (q (q (w 0x2b43eb4235815a 0x128e05686ee88cf 0x1de2252c0ad0951 0x2b43be44a9815a) (w 0x12ee0568726896b 0x1b9a25fc0ad0dc5 0x2b467b44c7815a 0x13560568e4c89a3)) (q (w 0x15ea075c0ad01d5 0x2b461544e7815a 0x56e056815a89db 0x2fe2002c0ad0009) (w 0x2b424844f3815a 0x13ee05685708923 0x2eea133c0ad04cd 0x2b424244fd815a))) (q (q (w 0x139605684e4890b 0x72282c0ad0a0d 0x2b4120401d815a 0x141e05685288483) (w 0x21f2056c0ad0ee9 0x1694291450d8356 0x146637f89208a2b 0x82a007c789001d)) (q (w 0xaf453e420b83aa 0x1d1c3b7897b0762 0x148e2c08a168763 0x258446f8b3311e9) (w 0xf5615783d48a4b 0x24b4293c48d1941 0x271c3468d0a8a53 0xd1c083820d1496)))) (q (q (q (w 0x1b0c3468328841b 0x28450543298686 0x58455445318162 0x31dc41e454b82d6) (w 0x153e1a8885e8a9b 0x2f722a8c1290a05 0xb6c39245558852 0xdfc1a586a701ce)) (q (w 0x1cb426384bb0e3e 0x191c3bf40e783e6 0x6c42e89f902c2 0x12fc064810901fe) (w 0x23dc422837f0dd6 0xda207fc8ab12a2 0x1baa0f9c36700ae 0x347c28842db897e))) (q (q (w 0x3b943c882068977 0x2c8c1d48366840f 0x20543a38a150dfa 0x745b6455f85c6) (w 0x15be07e89ae803b 0x82e12e820b163d 0x14161c8850512f5 0x2382129c3d904a5)) (q (w 0x178c34945719966 0x2784595836c8af7 0x2a5c4f782a086db 0x3b1c4c788488b0b) (w 0x162618486c08b0f 0x15942b5803d11f1 0xb7616682dc807b 0xdfc1c0820f057d))))) (q (q (q (q (w 0x163e1508b0313c2 0x28a22c8cca518dd 0xd7c5a18b771636 0xccc1de4595941e) (w 0xd146024333872e 0x8e407543bd8a7e 0x1bf41b4811f0462 0x192c28f453f8e8e)) (q (w 0xa140548197005a 0x21fc21f887c832f 0x16760f68a8a887f 0x11364a1844d11d9) (w 0x136a2dac545156d 0x6dc4a344db89d6 0xd0c26d8197107a 0x2400386b3007e))) (q (q (w 0x23c32380b10256 0x4ac0ce80a3004a 0x29943578940832f 0x20cc15786b3007e) (w 0x198a26dc0b100fa 0x1f453285b78d5e 0xb2c24f45b9807e 0x34412c83950b6e)) (q (w 0x108c00385b913a6 0x1acc01f846b0162 0x2e7c4ca819709b6 0x9404786470b6a) (w 0x346095819d0146 0x2d40ca845b0dbd 0x348c1cf82ef028a 0x15145cf819701ea)))) (q (q (q (w 0x75c189854704e2 0x94047812b01a2 0x20dc0db8940816b 0x4ac05a81a081a3) (w 0x147c52385ba816b 0x115c21b40f58256 0x65614a8543022a 0xa3c1178007197d)) (q (w 0x1d040ca829f13a6 0x6560bf807d0e8e 0x20c441c82cb106d 0x1acc0d8803f105a) (w 0x2c410c80f5032a 0x28401680a302fe 0x1abc51080b5011e 0x2c2016c12b0342))) (q (q (w 0x7ac4f040b5963e 0x25cc2ef8b5f0946 0x32fc000887a81eb 0x14846a380f51442) (w 0xbd43f987fd0a02 0x205456a87470eaa 0x11c55240018162 0x11e08d802d028e)) (q (w 0x8bc11882390001 0x22941718c4d037a 0x2c40b680c902a2 0x46c6e281430442) (w 0x38404b8047139a 0x1bb45cf816d01ae 0x6376811b0342 0x21cc1c18a050441)))))) (q (q (q (q (q (w 0x6740a181510002 0x682000c6ed0236 0x2e7c08d80010112 0x11e2c880018dda) (w 0x4c43d28c4d0161 0x68465281511456 0x1acc01f802d033a 0x145467340f58002)) (q (w 0x71465f41478236 0x2a9426b81958392 0x65e1e2802d0a82 0x65c110c51519d9) (w 0x39dc023814701ea 0x46c11040f58002 0x1f2c0a44197808e 0x14543a3854101ee))) (q (q (w 0x28ac50f80b103da 0x66c33685110ef6 0x25c0cb8e9f0d5e 0xfc016804701ea) (w 0x51a023c0010d66 0x13207acbab1cee 0x13605f80c30446 0x13205fc1610321)) (q (w 0x17c2c9851708a2 0x51c0448071017e 0x212a038c02d0236 0x1d043578cbf19ea) (w 0xb40e281c90e8e 0xfc6528dc50162 0x1c474f80f50d66 0x42c88001008e)))) (q (q (q (w 0xb4652827a808f 0x11c0bf811b1dda 0x1f3c52240018002 0x11e22e81a11396) (w 0x1c6153868313a5 0x20f205fc1b11051 0x2fc2b281b10c7e 0x58403a83bc81eb)) (q (w 0x151410a88c90a8a 0xb42c58ca50b82 0x3de2a2810480eb 0x1d41d141478b7e) (w 0x2e44fd4075828e 0x86461e854513f2 0x4c0e981cf0362 0x1cfa05ccca5005a))) (q (q (w 0x33e407a89f9053e 0x27e402e8219077a 0x2e40b08ee501ca 0x11b4209405d80ea) (w 0x5b407080d70a3e 0x46c4fd819d00c6 0x1d402e80f7020a 0xd5a02ec001005a)) (q (w 0x52402286b303a6 0x2a9427884eb09ae 0xb425684b9060e 0x15142df811b0a8a) (w 0x1d672280b0808b 0x2aa40d3880510fd 0x10bc2de8565068a 0x2e602282190b7e))))) (q (q (q (q (w 0x73c0d3839d1d25 0x38601681d303a2 0x38607081250341 0x3d609284d707ed) (w 0x2b2c4e086311c35 0x73c513877f0562 0x71444581d303a2 0x25405880f50392)) (q (w 0xc1c1cb80e100fa 0x12f4256847d005a 0x36b414a82190972 0x11405c84ad0966) (w 0x349a05cc05d0002 0x2246e28e6b0d5e 0xac409f40e18d66 0xfc0d3834110fa))) (q (q (w 0x39dc5548219097a 0x12cc14a83970d66 0x17405c80e10162 0x2d2c55240e18002) (w 0x12e4183829501c2 0x174000802d0966 0xa54039804c81c3 0xb44cf85bf0a86)) (q (w 0x12b4070404d8112 0x402e80b9009a 0x1360b3877e8003 0x17650283a915f5) (w 0x1b3a039c0990161 0x2c204cc69b070a 0x27ec70b40b98592 0x74c0e781d10362)))) (q (q (q (w 0x2d0c3c480130152 0x22f2070c02d0002 0x384000804503fa 0x3840b582f881c3) (w 0x30f2070c0011686 0x29c41ad8e5f1192 0xb40008b4301c2 0x1e4c022814e81eb)) (q (w 0x38453880f5117a 0x1160008b43005a 0x46c2ca823f0339 0x401686ed173e) (w 0x6d42c8402d808a 0xb44ca864d02fe 0x287a000c001008a 0x1e24058802d869a))) (q (q (w 0x3f45a181b90ec6 0x1acc44389950b5a 0x4ac5a18e5f111e 0x1162ca8e7706b6) (w 0x30f40f6834115a5 0x2c40d0877b01fa 0x221c28880970d5e 0xb461e40e1941e)) (q (w 0x6e43b181a101fa 0x2ccc513402d994a 0x8ec3bf87a5160a 0x29942d087650562) (w 0x7140e4800105ea 0x1f401640f58ef6 0x3294447888b01ea 0x38444380b10d5e)))))))) (q (q (q (q (q (q (q (w 0x1acc5078ca51cee 0xcac1538e52805b 0xd0455580fd0eaa 0x2542d681a10e8e) (w 0x221c0e2802d1476 0x283c65285911cee 0x1e92016c0450d66 0x1160ce81111cee)) (q (w 0x1140b0815f0f49 0x127c0d7887b1b2a 0x2c2022c5a509b2 0x16427a40e18a76) (w 0x1ca4497405780ae 0x2c202cc8711276 0x11f460940f5848e 0x51e1c2879c81ef))) (q (q (w 0x143a0a4c5e51281 0x260450a87990652 0x6460f1832a829f 0xff453a87710a0d) (w 0x28944d0879b0f56 0x5940994197938e 0x5966468b508267 0x293c56b85711419)) (q (w 0x85624b89a08337 0x287417a87650425 0x8863f48213949e 0x288a03fc17300fd) (w 0x133c3454173899e 0x8fe39581708447 0x91e1498a670521 0xc6428481d7059d)))) (q (q (q (w 0x193c64a83ed1ab2 0x9c6171858e84b3 0x161213dc38f0b11 0x2ccc48e4295870a) (w 0x23e2164c8e711a2 0x1ba165cb271492 0x7da037c8ed11d2 0x392421382cf880a)) (q (w 0xd0c44a892f179a 0xaf424e89da85df 0xc1e2958b5885f3 0xc4e59384ef11d9) (w 0xc662e885d30ce1 0x16ca194c23b17dd 0x20121a6c47f0afa 0x23e44348aa90b02))) (q (q (w 0x2a7c58188e286af 0xe562518734871f 0x1fcc29c838b04f5 0x222417a82cb1612) (w 0x9ee47c869b164e 0xe041bf82bb047d 0x2c2418d8b46873f 0x219c47083830762)) (q (w 0x9ec581431b817a 0x9c213dc8ed119a 0x9c647188af12aa 0xe8e2e885d3175d) (w 0x13f21cfc39f0541 0xd345d884b50a6a 0xc261848af2869b 0xef60dd828d1155))))) (q (q (q (q (w 0x13921e2c7e91239 0x18e41d48481055a 0x23e41588bbf1332 0x23bc47388f511ee) (w 0x23e21fbc2f50fb2 0xff647a88f7177e 0x3212209c823125d 0x250c217c92f1c46)) (q (w 0x114661f8416886f 0x5da22dca210109 0xa8475b85350d3e 0x233459383131606) (w 0x29644d2836c82ef 0x14d429c84a48627 0x14d4252436d8fb2 0x122c5d18d4d1762))) (q (q (w 0x5dc47543a38746 0x1d94477888911ee 0x2c20bbc2f50fe6 0x228c19441df83be) (w 0xe7a194c9591292 0xb8c581834316c6 0x256c4a488a311ba 0x205450a82f50eca)) (q (w 0x14e46138cae873f 0x26846508aed09ba 0xf1e22e847d078e 0x1acc0f18e550035) (w 0x14e4276446b8672 0x15ac53c8b910a6a 0x188a236c2f51006 0xe7211bc23704d2)))) (q (q (q (w 0xae4579883d0a42 0x3c8c31042698c0e 0x368431b860716da 0x23bc6a781e3062e) (w 0x7e417b828511ea 0x171411d83d683f3 0x21ec43c886110ea 0x19d413684de85ef)) (q (w 0xd2c1a783a71aa2 0x210442c83d78c02 0x11fe1a8885d10aa 0x21e4240c3cb19f1) (w 0x218443a83d6892f 0x125c240849f908a 0x2be224bc61708fe 0x18ec36f84670d32))) (q (q (w 0x6c0e6858d0c6e 0x210442c839b1aa2 0x216c42e821910aa 0x1f4433a895e894b) (w 0x10e431d866e8967 0x7342338e4e8973 0x2c9c1a786430c8a 0x1fcc3608807171a)) (q (w 0x2be417a86010eca 0x23bc44488f311ee 0x12a43e944d78d36 0x10e42018bdb0a6a) (w 0x360a201caed144a 0x2a8a21ccb6907ae 0x104632789f10822 0x2c201bc521006d)))))) (q (q (q (q (q (w 0x14845bd430b8616 0x2954234847689b3 0x174c36744698956 0xdb457644db8baa) (w 0x94a1b6c2f51746 0x14bc3a444dd884a 0x217a26fc0010166 0x62447c44eb8742)) (q (w 0x19d2276c8291092 0x148423e8b7b075a 0x18042c68cf90b7a 0xaee15d83b4875b) (w 0xaea277cba111cd 0x84c4b042bb867e 0x102c4ae4213929a 0x229c58888ae867f))) (q (q (w 0x21220e0c1bd0382 0x2dbc26044f1841a 0x1144a144f58b7a 0x13f620f8b14808b) (w 0x7210ac5390429 0xf7c11a45098226 0x180c17282d90a12 0x7b4619832d1812)) (q (w 0x2334479888911de 0x20543dd8a1511ea 0x23ac4d788e68a13 0x19820c5c18b11e6) (w 0x131c38245158836 0x3ab2263c019010e 0x131a113c10b044e 0x2cda28bc0510196)))) (q (q (q (w 0x2804053853b0976 0x11b634d846c8977 0x147e756815b17cd 0x1be475806f11f1) (w 0x280465580690975 0x14ec1c3851080d3 0x2bb451d89b48a5f 0x85419a453b8e42)) (q (w 0x171430085690ace 0x245c489890f1236 0x245a10ac8150f76 0xdac43e43358932) (w 0x353427786dd12c6 0x1eb43d18d2d15da 0x200c3a386fd138e 0xd1c0be436b85ea))) (q (q (w 0x2b242d8417d90a2 0x21421a3c9c70f5a 0x1b0224cc83f1002 0xb8c34d8ceb0af6) (w 0x836299820c8a83 0x150e2978ae31401 0x12b466080970465 0x24ec247826a8a8f)) (q (w 0x258c41e891d1b66 0xd14509836284d7 0x35ac278429f853e 0x45c02182d6868b) (w 0xb5e1a2801a8087 0x119c52483230a35 0x15cc0c181e10f6a 0x23e4475869b0fe2))))) (q (q (q (q (w 0x60e4e3879b11ee 0x2c212ac2550161 0x7ec05842018402 0x28605080b083f7) (w 0x2c2054c2850151 0xb1c05842a38546 0x96e142825a858f 0x2c2152c2a50161)) (q (w 0x80c058425184a2 0x26e04d80b08407 0x2c204ac0950161 0x2cdc05840a7814e) (w 0xd8e3a780b08647 0x1f9a233c6f90161 0xa1465144f1850a 0xfbe1f780b08acf))) (q (q (w 0x314a2b4cce50161 0x2dcc0584571850a 0x15ee69f80b08ae7 0x2c22becd2b0161) (w 0x35ec05845819aca 0x162e54880b08b13 0x2c22c7cdcb0161 0x352c0584317862e)) (q (w 0x164e65880b08b23 0x2c2104c2850411 0x197c05845ad9b8a 0x16de1428dc88b6b) (w 0x302a160c2c10161 0xa142f945b9850a 0x170e54080b08b83 0xf9a090c2850241)))) (q (q (q (w 0x3bc05843e7850a 0x171e79780b081df 0x22a22e4cd870161 0x255c05845cd850a) (w 0x176661d80b08baf 0x2c2124c2490161 0x280405840918122 0xd614280348bb7)) (q (w 0x2c2017c02f0161 0xa1416845dd9476 0x178650480b085a3 0x340a2f1c2850d29) (w 0xa1446945e5850a 0x29605280b08bdb 0x2c22f8ccab0161 0x370c05845f39196))) (q (q (w 0x18265a780b08beb 0x2c2306cad90161 0x133405845f98bf2 0x18465ea80b0899b) (w 0x2c2311c8090161 0xe1c0584127824e 0x34e06980b0870f 0x2c216fc2df0161)) (q (w 0x3c05845118a22 0x18b63ee80b0801f 0x2c2098c1310161 0x3fc05846319a9e) (w 0x82e10580b081ff 0x2c2281c5030161 0x81c05845518aa2 0x14ee29d80b0840f))))))) (q (q (q (q (q (q (w 0x2c212cc28504b1 0x12ec05841f983f2 0x12ee29780b0850b 0x2c2034c0690161) (w 0x150c05843138626 0x2ce00080b28163 0x9e06280270075 0x1dea01dc09d1bb1)) (q (w 0x17d444540c59cca 0x32fa297c17b1cca 0x227c0cf45438392 0x131a31fc001033a) (w 0x126442f44c780aa 0x190e19185da8933 0x2922322c48f0d95 0x2cc1b646479a8a))) (q (q (w 0x5dc476464b83ea 0x7b405382a282ef 0x1d5415389e103c6 0xc7c3a38b03073e) (w 0x16440d0465185c6 0x19563b283b5054e 0x5de18f865102ed 0x23b447981f511ed)) (q (w 0x107c6428eda83eb 0xeac31786350c6e 0x5444528a97045e 0x1e8c37e80fd033a) (w 0x271c3a38a4b0fb2 0x2cc1a18a2105ea 0x2cc0fa863585c6 0x5de363834302ee)))) (q (q (q (w 0x31840f182a70545 0x196e3a3875519d6 0x239a32fc0a70686 0x23cc47b84ef0c96) (w 0x13be1a188ef11da 0x1754419836d1059 0x26d40b38dfb057a 0x329c0508095038a)) (q (w 0xe7c1c382a70cb6 0x185c18f80831606 0xbd43f983430d8e 0x1d1c3aa89e103c6) (w 0x185c277863505c6 0x16c20bbc1770d8e 0xb1c76383c1007a 0x1db43d6827f040e))) (q (q (w 0x162a01ec8eb082e 0xf4058427f82a2 0x1ad40008b0511da 0xc7c0bb8a210b82) (w 0xc4c07e827e807b 0x296401e82e31646 0x41a184170eca 0x170418f86b5014e)) (q (w 0x5dc04281771442 0x1774414403d9442 0xc17c8ec716c6 0x7d417a8b7b0166) (w 0x2c9c47b88f311da 0xbd432a40b1863e 0x4c42b441778142 0x9fe208859283eb))))) (q (q (q (q (w 0x3de29580f7084d 0x5ec38c8e6503e9 0xc4e0da864d0be6 0x27c42b2847d180d) (w 0x2bcc34c85ff1136 0x11e21b6c52b133a 0x12bc04b83c18822 0x109e32880b08823)) (q (w 0x251c48e83a312b9 0xe143d387d912c6 0xd0c0588b0905ea 0x109e01e8617084e) (w 0x144c0da814915e5 0x3f43268d750656 0x29c25d81a102f6 0xd0c0598001063e))) (q (q (w 0x271c3cd87470eaa 0x2cc2958b788293 0x92c67541b58686 0x1d1c3aa8149036a) (w 0xf40588343063e 0x6d42134149884e 0x1a9405641b5807a 0x137c63983850d46)) (q (w 0x24444bc89471172 0x6d444c893d128a 0x1d943ec87f31006 0x109c18f80b105ea) (w 0x1a02056c149007a 0x7ec1b186130c52 0x162c27483eb0066 0xa8c0f1832b01fa)))) (q (q (q (w 0xa9c3aa8aa9130e 0xf458187471612 0x5260538343015a 0x1a6c2a08b311269) (w 0x29644088a6b1302 0xe143b287670ed2 0x16744ae41b59666 0x1ba0fdc34311f2)) (q (w 0x1e9c554806f805a 0x2c5c41482f51612 0xf40a481fb036a 0xb447441498686) (w 0x181c4148af3036b 0x2aa41a68b810572 0x2c0c17a8b090f4e 0x23bc47988f911ce))) (q (q (w 0x14a20fdc3431112 0x196c1388531194a 0xbd43b28343063e 0x2aa4138c7470eaa) (w 0x2b4332891d1612 0xf40a481fb0686 0xd341c28228869b 0xd3601e814903f6)) (q (w 0x2784001810b01d5 0x195c0f6802d0656 0xb244aa895d107a 0x1d943aa8aa9070a) (w 0x1d1c58482a90556 0xd3458b8b0305ea 0xd0c01e831f03f6 0x26042a040eb8292)))))) (q (q (q (q (q (w 0x1d943b48a591022 0x23b44a089471666 0x3ae01e834301d6 0xd940d1807d0b41) (w 0xe1c189414982a2 0x17a41b0853e83f7 0xcac07e810b0292 0x2bcc3aa860713c2)) (q (w 0x25544ae81ed0e8e 0xb261a180b311f2 0x14fa1a6c3431491 0xcac07e810b0292) (w 0x1d1c3aa81ed13c2 0x5261a1813f0556 0x14ac01e834d0591 0x2b407581fb0166))) (q (q (w 0x39945cf41fb863e 0x5ec2f98a290593 0x12bc0198558869b 0x35448882a309d2) (w 0x1a4403a80b9012a 0x1ebc0bf86ed1aea 0x418f8387069a 0xe140a489410166)) (q (w 0x23b449e8941128e 0xf407580b303f6 0xe5c4144033815a 0x23dc5bd82bd0a42) (w 0xbd45818765082e 0x2b6255827e807b 0xc7c4798b270079 0x163401b403d8066)))) (q (q (q (w 0x1364556403799f2 0x21f415e881f072e 0x2c0c584881b006e 0x1d9401e80330686) (w 0xe8421e403d85ea 0x116a075ccf9053e 0xf6019803d015a 0xc5201bc343006d)) (q (w 0xde01b834316c6 0xcc01b8a210b81 0x16445154037807a 0xf641485ad01aa) (w 0x31dc41e80950cb5 0xa9c15e8aa9007a 0x10341a18b031612 0xbd43b28037063e))) (q (q (w 0x2ac03c8ea8815b 0xf403cc3e907a6 0x1e415f403d843a 0x22bc4aa895d04d2) (w 0x87401e8c7706fe 0xa9c1be8aa904ca 0x3bc1a18b031612 0xc7c1c380ad0cca)) (q (w 0xbd43b280370066 0x300a03ccb63007b 0x3be41480ad87d2 0x31dc056c0ad1079) (w 0x2c241538aa901de 0x10341a18b171606 0xbd43b2803d00f2 0xce01b8033063e))))) (q (q (q (q (w 0x29c01bc2330b79 0x186c2cb403d8956 0x1e625585bd17d6 0x1ad20a4c17b0efd) (w 0xcc0fdc001063e 0x23e434d8eb68067 0x9a625680368467 0x9ba13fc0fd1a39)) (q (w 0xe1454f8cbb054e 0xcac07e85ac84df 0xaf4151882903c6 0x1d1c3aa8c61054e) (w 0x17542e78692857f 0x914066839486c7 0x14c00c81bd04c2 0x26fc67583270656))) (q (q (w 0xac43ff81ed14ca 0xaf404a88288033 0x20a2122cc61057e 0x5443d442bf805a) (w 0x20a451580d486cb 0x2a9c0a181b702f6 0x544093438791da 0x2aa2093c0a70bb6)) (q (w 0x2b921cac97b077e 0xf4e0f581cd02b6 0x33ac1c081e90de5 0x12141a08b2f0692) (w 0x1d1c3aa82f50eca 0xb8c40a8ad506c6 0x3160bd80c483d3 0xd2647989eb11cd)))) (q (q (q (w 0x65a213cb170a99 0x2c9c122443d8a56 0x8fa122c8f7063e 0xe041bf820f0376) (w 0x1d545848c6119d6 0x205456a83630e8e 0x1442107c34305c6 0x3812052c0e1014a)) (q (w 0x83c12240e18df6 0x916019823f8bbe 0x119c2d689c903e9 0x78c07e8c3502f6) (w 0x29344f08a4b0c9a 0x1d1c3aa80b30686 0x17e4233445b85c6 0x176c052806b04aa))) (q (q (w 0x91422d838680d7 0xb5c2408182814b 0x2cc00085df0c2e 0xcc12288ef014a) (w 0x20a40c4818284ab 0x95411688690356 0x2cc2ef861711de 0x9560528033048a)) (q (w 0x140c0af84e90a85 0xd0c52580fd186a 0x1ae2fa82e300d6 0x2aa402483cb0b75) (w 0x16b40a881051336 0xd0c52580fd186a 0x914019806b05c6 0x16ea035c255014a))))))))) (q (q (q (q (q (q (q (q (w 0x2961e581890092 0x35468880db02d9 0x36e00081050b5a 0x3de0018a1101ed) (w 0x1cd40b881cb0485 0x3da0afc4a30e5e 0xc7c32784170d5e 0x27e40bd8a2a81ef)) (q (w 0x72e2b588ea82e3 0x90e47681710b0e 0x90c00181cb1579 0x72e18f8b2711da) (w 0x72c554852310d1 0x2c9c07b88f90d36 0x1ac019831f11da 0x5ec7328a2681ef))) (q (q (w 0x16640a341cb8bea 0x7c065815e8487 0x33ac59181f30376 0x16143b28a59134a) (w 0x83c07b415f8542 0x13a207bc0330bbe 0x2e403a80d50bae 0x17d4189834d02fe)) (q (w 0x2e7c2f986ec83e7 0xcc07b81f3048b 0x286c47540f780d6 0x23e442480030d36) (w 0xc7c07583a1053e 0x1aa0f9c0f700d6 0xe3212ac0f707ba 0x21a412a88f91e06)))) (q (q (q (w 0x41c070425583e6 0x22d2070c4eb1276 0xc0708295186e 0x3ac1d0829f168e) (w 0xd0c0af4295863e 0x177c30b83dd1552 0x95414a82e30066 0x20a20afc06b01ee)) (q (w 0x8b443485f30356 0x7ce0af806b03e6 0x41c0ce85030b45 0x31c2083c5f501fa) (w 0x2d1c070869b19d2 0x296456b87f3063e 0x2d1c0838b230e9a 0x20f2070c31f0742))) (q (q (w 0x21c2083c87f0356 0x61426642558fee 0x33a43f781858ede 0x17cc08382550686) (w 0xf740708aa901b6 0x57c00080b303e6 0x1ae035831f01ee 0x1ac06dcb6311ed)) (q (w 0x25144e983ba81c3 0x3dc016831481ef 0x1ac5b18343063e 0x258c0c6894481ef) (w 0x2d8c07b8f29028e 0x3de070806b0686 0x103467c831d1539 0x51e17a83150eca))))) (q (q (q (q (w 0x21743688bfd090d 0x163467c84810a42 0x2d8c1a1831f062a 0x258c121840c82bf) (w 0x2d8c0a3800302be 0xb8c035831f0686 0x292070c0f701c2 0x320c47540a58902)) (q (w 0x324414785ab0a2e 0xe4c136826117a6 0x1d040a783050c16 0x4fc4ce8af30fb2) (w 0x6bc17a8747102a 0x23b41588a49036e 0x222447788f711d2 0x384059800100d6))) (q (q (w 0xa2c27940f78686 0x5444cd88a50756 0x33ac1b181bb033a 0x1d5456a80fd0212) (w 0x2cc3a388151496 0x1ac07b814785c6 0x60a07bc34301c2 0x177c30b82d7014a)) (q (w 0x38405980010066 0xd0c0a388ef01ee 0x9ea070c0e100d6 0xcc2ef831f08a2) (w 0xb3c65040f78cca 0xb40018f1d040a 0x2aa44a388af107a 0xa8459987df0552)))) (q (q (q (w 0xc7c1a18b03082e 0x1d94332806b0bbe 0xcc07b82f50fe6 0x1144070403381c2) (w 0xa9c0778aa881ef 0x2c0c58b8b0901df 0x1ac18f8b2701ee 0x2aa207bc03301c2)) (q (w 0x2ccc3ef82a7015a 0x1d9458184170542 0x1ac01980f705ea 0x12bc2ac403381c2) (w 0x23a41b682ca815b 0x2cc0008b2711da 0x42c0f5832c81ef 0x60e1a1814682bf))) (q (q (w 0x384035831f01ee 0x1fc47c40f78066 0x200c3d188eb10d2 0xbd44e383a1014a) (w 0x2cc00080e105ae 0x1aa070c0f70066 0xce07080330306 0x3ca4154837f0611)) (q (w 0x360c5818b091156 0x1014579406b8686 0x1ac4a28f291942 0xd0c18f80031b06) (w 0x386158867080d7 0x17207bc3c51235 0xc7c034418382a2 0xe8c4ac41f38066)))))) (q (q (q (q (q (w 0x1e9c4a1895f1232 0xa121c2f50fb2 0xb6a13dc53b1486 0x7c406782b706fe) (w 0x2c8c6308b090376 0xd8c3a3875519d6 0xaec40a8ad505c6 0x1aec067c2f50eca)) (q (w 0x1e9c10a87b90aaa 0x2b54349869705ea 0x293c3e482e3102a 0x54c18f839f0b8a) (w 0x2ec411b8a2c82a7 0x2c0c48d8a630d3e 0x1e9c13d8c2702a6 0x293c3e487bb05ea))) (q (q (w 0x1714349869709c6 0x205456a831f073e 0x1554067415385c6 0x29b44a28911042b) (w 0xe7c2e2869702a6 0x205456a831f0486 0x54e1718a4f0f92 0x54a121c02d1369)) (q (w 0x2c401986c703e6 0x64c5a480f882a7 0x1841518acd058a 0x78c09283ef00da) (w 0xc419683f90416 0x162c10380d501fa 0xd9c0a8837d1552 0x17c4117860d114a)))) (q (q (q (w 0x1bf43aa831f014e 0x2c417180330e8e 0x72c42f406182a6 0x247449d836b03d2) (w 0x3e6019821312ba 0x3cc66180ed1409 0x70407c8415070a 0x18410982f50fb2)) (q (w 0x3b6058803302a6 0x24e41b5824314f1 0x3b40cd89631236 0x54c0308213063e) (w 0x84c51c80b10066 0x1f24058815300c2 0x60a030c033149e 0x2c60d0819f01fa))) (q (q (w 0x1f404a89b50ae9 0x271c3c6898d0162 0xb8c000881515aa 0xc7c030838700d2) (w 0xe2c6f240618066 0x3b622c895a80d3 0x3ce4ae860f106d 0x1f2419a83430429)) (q (w 0x2b542e28697149e 0x1b7a07cc2e3102a 0x118c2b2866b0332 0x90402b8053161a) (w 0x1a4c27184d30d32 0x271c3d1878d0d2e 0x18dc04f881515aa 0x1094310863b0c7a))))) (q (q (q (q (w 0x12420a9ca4f0f92 0x2c342b1846309c2 0x3204379805700a6 0x188431e815305b2) (w 0x7cc473809f084a 0x1f244e387a30f1a 0x23cc4778889149e 0xaec47588f515d6)) (q (w 0xcc17a876511ee 0x1a42bf882880a7 0x107c02d88e70b02 0x23e40898b990802) (w 0x23dc47582bb00a6 0x23bc4798aeb11ea 0x293c3e482f50eca 0x1da029c0610066))) (q (q (w 0x2c240d286f506fa 0x1d9418f834315b6 0xf8202bc03305ea 0x33c0f883ff0aaa) (w 0xd0c60d8bd716f6 0x1f243dd86eb0ee2 0x1d9415d8363149e 0x2b542e2869705ea)) (q (w 0xe041bf82e3102a 0x225404f888c80d3 0x31244c640cf837a 0x8a403485010c32) (w 0x1eec18f839f019e 0x293c3e4881515aa 0x7cc02b82e30066 0x3fa02bc06100a6)))) (q (q (q (w 0x27842aa8b2303e2 0x8dc53183430542 0x257c581891b01da 0xbd43b2805712b6) (w 0x20543dd87470eaa 0xb8c0198a4f0f92 0xe7a02bc1f300a6 0x7cc109831f01f2)) (q (w 0x1034029803300ae 0xbd43b2831f00ae 0x410f834480a7 0x1a609380578166) (w 0xf6430c83251811 0x23d4475818b11ce 0x24c2067c03311e6 0x2542ba8aef091e))) (q (q (w 0x3b64c680b100fa 0x66c03480cf05c6 0x2b544e3878d063e 0x40308033102a) (w 0x8ca030c0530166 0xbd43f9831f164e 0x2bfc41c406180c2 0x66a034c91912b2)) (q (w 0x18417181f301da 0xc7c02980010166 0x205456a89c70f1a 0x180447b40538066) (w 0x1eec18f88f31866 0x1860298033102a 0xcc0298b6312bd 0x33141d38cea819f))))))) (q (q (q (q (q (q (w 0x3b617183e303da 0x256c15d83d30519 0xef41bf838101da 0x33c11d8c4d07c6) (w 0xc7c03082e306c6 0x1d543a082f50eca 0x14c40a8ad50e8e 0x1a5c17e8aa080c3)) (q (w 0x424146850b046a 0x7b43ab86030216 0x30cc47a88f70a12 0xc7c47788f315d6) (w 0x2b543dd87470e82 0x33e0298033102a 0x257c4ac83430031 0x1d543a082f50eca))) (q (q (w 0x6602980330e8e 0x3e66268c370abd 0x33c00c80ff8476 0x6602980610166) (w 0xb8c11d80ed067d 0x1862ef820e80a7 0x12067c23f0031 0x143c40780510212)) (q (w 0x16ec23e85211802 0x15742b281750b7a 0x23ac21284cf190a 0x23d41c3805711ce) (w 0x1e6c3c680b31112 0x1601989c70f46 0x25409882c902fd 0x34645788a1e81db)))) (q (q (q (w 0x44e059817d04aa 0xb8c61a83431495 0x42430f8226824f 0x229402e8c8500b6) (w 0xa7475689c70f46 0x205456a80b3099e 0x16c0a8812680b7 0x1763a387550226)) (q (w 0x2c4050809b012a 0x33c00c85df000a 0x4c607680b0824f 0x2f7c4bf4153870e) (w 0x31441d585210aca 0x200c18f83fd0596 0x23d4067815305ea 0x49c47c88f70066))) (q (q (w 0x642ef805c824f 0x2c4050809b012a 0xef2067c127019e 0x36c0674127837a) (w 0x257c1588ada81b7 0xac461089d682eb 0x274a0bec7470e82 0x21f4581806b005a)) (q (w 0x5d4626815102fa 0x177c18f84190706 0x2c0a035c2f50eca 0x2d8c43e807713a6) (w 0xc7c20c837d0706 0xcc067801900d6 0x8844b0406b81b6 0x2b54171836312be))))) (q (q (q (q (w 0x56c49d417d902a 0xaec14681cd03d6 0x102c1bf838112c6 0x5f411d8c4d07c6) (w 0xb8c1b1806b024e 0x1d0417a876501b6 0x33c40a8ad50e8e 0x2f4c263406b8066)) (q (w 0x8d431e828f0c4a 0x1a7c08581090726 0x1ffc361814f0c16 0xc7c59388e91c92) (w 0x1fcc3ec8765102a 0x1f243a3874105ea 0xcc47a88ef149e 0x28aa06dc8ed0562))) (q (q (w 0x6dc06d410b9b2a 0x2cc00088ed035e 0x62416b40db8d8e 0x23ac47386451052) (w 0x23d447b80db00ae 0x1ac00089c70f1a 0xcc3a38741024e 0x79416d4057819e)) (q (w 0xa341bf83810212 0x16a028c0510abe 0x205456a89370a3e 0x1444eb405b8166) (w 0x16c11d8c4d07c6 0x2b541b187410562 0x1d54171815f102a 0x14605980330e8e)))) (q (q (q (w 0x1444af8eb901f1 0x642ef812700ae 0xcc06787470e82 0x1104272401980d6) (w 0x18e45938c51055a 0x23dc47c82b11332 0x1f6418f88ef11ea 0x49c00c82f51006)) (q (w 0x33c01987470e82 0x1d941a18e3e80a3 0x14400c803305ea 0x33c028806b01fe) (w 0x1bf403580510b52 0x6606787470eaa 0x14607e81910645 0x204247861d08c5))) (q (q (w 0x52202bc3d51912 0x67a02dc1670bea 0xcc07681a100a2 0x17d41d680c480a3) (w 0x20e40d5887a80d7 0x20dc1fa882c819f 0x21b41fa887881b7 0x36e05980db0356)) (q (w 0x41477f858d16dd 0x6c442f40f98002 0x16c28640ff907a 0x41a02dc8831076) (w 0x114c36d41098396 0x5262c68a9d09ea 0x57e42e81a710f9 0x38dc25780270ab1)))))) (q (q (q (q (q (w 0x12d42498aec804f 0x21a417486f309ce 0x17740b882d91052 0x3b1c29a853913c2) (w 0x18c444981e311d2 0x1d943aa82a704ca 0xbd43a38b031612 0x2224019801904e6)) (q (w 0x23b418f8b2711de 0x12c414c417d870e 0x2c320c1c0f10d12 0x118c0aa848909f6) (w 0x1f4473842911d6 0x13c12e8bb3130e 0x60c4248103097e 0xae41c986eb039a))) (q (q (w 0xb6407e85ad1052 0x78c193832b05ca 0x1e8c15382650c62 0x2c0c58487550f1a) (w 0x1b1c3a389c7000a 0x23bc444801904e6 0xc7c593803311ea 0xa9c318400582fa)) (q (w 0xcc4f08b0303c6 0xb8c3a3875504e6 0x4c4027c019000a 0x11f454e4103800a) (w 0x17144c6859f019e 0x44c756805d0bbe 0x1f4050809b012a 0x2c43aa878d15aa)))) (q (q (q (w 0xb8c3a389c7102a 0x13c01e80b30002 0x6401980050206 0xf62c68c02800b) (w 0x23cc1c981ed1181 0x2292027c88911de 0x33ac07e82871916 0x2c24363804f1646)) (q (w 0xaa43a387550686 0x5bc0028b030556 0x20a40da8892809f 0xbbc001405d91da) (w 0x2c401688308163 0xa1c0e688a502b6 0x33ac1b181bb03d6 0x177c02e837f05c6))) (q (q (w 0x2c5c332831f009e 0xbd43f989c70f5a 0x205456a87470eaa 0x2c0c15582a9054e) (w 0xd0c00c8b09000a 0x8d42018b6c809f 0x1bcc302802109ce 0x30cc60480cd05b2)) (q (w 0x23bc47a8aeb10d2 0x33ac19589e11112 0xcc18f8aad03da 0xd0c58480190cca) (w 0x20543dd87470eaa 0xaac1548a4f0f92 0xc1c449405d9606 0x1b1c0278d2100ba))))) (q (q (q (q (w 0x6417a87650686 0x13e0028b03054e 0x632013c097004d 0xf44056405d8a56) (w 0x6dc3ab83491052 0x30d2058c8f315d6 0x6dc414814f0216 0x23b4553814311d2)) (q (w 0x33640a80b30002 0x13c1a18147009e 0xccc001404f800a 0x23cc27688290566) (w 0x13c00286c7063e 0x1634601894a8207 0x199418f82f719d6 0x1f243a387550d8e))) (q (q (w 0x40c40d837f149e 0x1d941a18b09162e 0xaa43a3875505ea 0xcc0278b030556) (w 0x300a081c0050032 0x20c2057c829015e 0x22940ad8871007a 0x6ec0f58287039a)) (q (w 0x1d541718ceb06c6 0xdfc40a8ad50e8e 0xaac08180af1036 0x2c243b282a70552) (w 0x1417a8b03162e 0xf61a18019009e 0x300c057c0bf1091 0x13b2081c58d0742)))) (q (q (q (w 0x40c43481a70356 0x51c00241038d8e 0x64027803d0206 0x17d406240058686) (w 0x3b1c0b88356807b 0xc7c16588ed11d2 0x197c48e404f800a 0xe14554894704e2)) (q (w 0x64332804f0452 0xafc1ab404f800a 0xb2c47687df11d2 0x13c0298005063e) (w 0xbd43b2831f0a4a 0x143a387550e82 0x2c41c3404f8066 0x13c059801911da))) (q (q (w 0x2c601988150f76 0x2c40298153009d 0x143a387410eaa 0x13e019804f008a) (w 0x2aa415383e90b75 0xb2c1508b030a42 0x14e00c8005063e 0x2c617a8765009e)) (q (w 0x13ac14f8a4d0005 0xc7c11483851552 0x31617180050032 0x13e0fd804f0162) (w 0x2672058c10901fd 0x14bc7638b290d92 0xc7c59382a11552 0x1447c82f50eca)))))))) (q (q (q (q (q (q (w 0xd0c028410391da 0x12f405c868880a3 0x952085c0b10213 0x14c08140db81b6) (w 0x13c03082f50eca 0x2aa40378828809f 0x1e9c3b282a10fbe 0x14e027800505ea)) (q (w 0x5441a18c351645 0x14943a38755189a 0xcc00282f50eca 0xce029804f063e) (w 0xa8458187df01dd 0x1400c82f50eca 0xcc0628033009e 0x6ac1d088688067))) (q (q (w 0x42405f88291092 0xe141a18184809f 0x1d54028810b009e 0x6400280330e8e) (w 0x1465ff83cc809f 0xd0c0a380cd0065 0x2012029c033009e 0xb5c1d08aa91e06)) (q (w 0x14c01980010032 0xd0c0a3800511f2 0x216a002c04f0066 0x68200cc8390362) (w 0x1401785e1014e 0xf441e385928067 0x18042f388270046 0x237c62382f91836)))) (q (q (q (w 0x236447088d711ba 0x20543dd82f5000a 0x8e0198a4f0f92 0x179c0f183d103bd) (w 0x26444a189791836 0xc2c04689451282 0x20543dd80a70046 0x1401740238066)) (q (w 0x8c027c6b1005f 0x29a40cb88d48047 0x1abc46c88d70006 0x177c22e80050d62) (w 0x1862f081a080a7 0x271c3d18b951909 0x293c3e4881515aa 0x29c63f406f899e))) (q (q (w 0x1860768060817f 0x3160028023007e 0x414280e30b85 0x31601180c5019b) (w 0x80c03080ed0c85 0x14011803f018a 0x18623088708047 0xf4431086690bcd)) (q (w 0x160403989dd083e 0x1eec3e482bd104e 0x171440a8a4f0bd6 0x237c05e886711ba) (w 0x8c00288cd11c2 0x1ce35980238066 0x162c062c3370549 0x1b942da80e300da))))) (q (q (q (q (w 0x8c053830b00e6 0x13c01980cd0066 0x188431b829a8047 0x12ac23b8479083e) (w 0x24bc037894280e7 0x107c04588ed1322 0x2fc185801b0dca 0x2e9a066c0a7017f)) (q (w 0x196421a8b6b018a 0xcc06684ab08ee 0x316053802f0046 0x3140198469017d) (w 0x1ac4053802f0046 0x12ac01b4023805e 0x360c3ec83d68067 0x236444282f50832))) (q (q (w 0x233401f88e10fd2 0x8c00288dd000a 0x1fa421c40378c2e 0x2fe09481a0814f) (w 0x270c3f483d716d1 0x714445877b0efe 0x49c17a87d90eca 0x31601187470e82)) (q (w 0x248c06281230341 0x205456a86b30076 0xdc05f8617006e 0x37c6a9824c817f) (w 0x18bc0e3863702ce 0x28841a88cf30672 0x8bc14881e30676 0x1342062c741051e)))) (q (q (q (w 0x3142f240cd8192 0x28c04b809d13a6 0x1d1c3ec80bf00fa 0x2fe011803705ea) (w 0x48c6798e05143d 0x13fa062c0fd0252 0x1dfc3bd816d075a 0x95465c856681bf)) (q (w 0x37c51080b31b72 0x2ba40ce804702a2 0x1e6c05980c51756 0xbd43ec89c70f46) (w 0x401d80370046 0x15458a4037817e 0x1c1c46b82f9010e 0x1d040e6821f13ae))) (q (q (w 0xdfc1c088e3168e 0xbd43a381ef03ce 0x1fa41588d831642 0x389c46e88df0832) (w 0x221446c803f11c2 0x8c22e8005119a 0x11f41764047806e 0x1bc45eb823b162a)) (q (w 0x25044c889430562 0x1eec01b88ed128a 0x256202ac023102a 0x253447a895f014e) (w 0x1d0409382f50fb2 0x185479940878e8e 0x2fe40b81dc814f 0xd3c1a884a510bd)))))) (q (q (q (q (w 0x17ac1be837f0702 0xac45b48d830fd2 0x2fc24a82f50fb2 0xdc0d080fd0232) (w 0x15400d89c70f36 0x8c02386b3011a 0x23cc066888a80ab 0x9844eb823d11de)) (q (w 0x17942f1808705fe 0x27408789d3051e 0xdc02a807d012e 0x15601187470e82) (w 0x21e6c181b30519 0x15602a8f01008d 0x2fe03e809717e1 0x1e94062cab50c4d))) (q (q (w 0x6843a281230032 0x33c6dc87a4819b 0x250c0668097013a 0x37e515822c819b) (w 0x5fc5148e7710e5 0x3942998b8a81c7 0x41406286cc81cb 0xe0c54a80e301ca)) (q (w 0x54406f8c650752 0x6843a2819f0246 0x8c04680cd0166 0x31601b804700aa) (w 0x222c0d58db910d1 0x25c04e80bf1052 0x1d0404680cd018a 0xdc02380550e8e)))) (q (q (q (w 0xde0238f010046 0x16c2023c0050201 0x15b40ab84c304ce 0x1c741c18b611036) (w 0xbd43b289c70f5a 0x2fe1e088e280ab 0x23144d08b9108fa 0xdc02a8867008e)) (q (w 0x235446c8885119a 0x9bc05f40c5800a 0xdc06288d70956 0x1417a8765119a) (w 0xd9465d40bf8046 0x11c433838318ca 0xbd43b28005119a 0x46c00140478046))) (q (q (w 0x10ec1e888470a26 0x23144d0847d08f2 0x3f44e3879b05ea 0x31401988d6818b) (w 0xdc05f88df008e 0x8e42684047800a 0xe04064828f0522 0x32ec44382af06fe)) (q (w 0x1f404b809d104e 0x1d1c3b28741008e 0x237446c88cd05ea 0x9a023c023000a) (w 0x1044016838f054e 0xdf44f288e2804f 0x2fe4138cbb1a1a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(1,14362787926),(2,1523767),(5,76471457997162163891142791),(7,1040434330475003950),(8,98967590600851),(9,657604719695413264),(11,1040449174217523246),(12,1053925885352951841),(13,14362820694),(14,2515283741154743727621145616498722),(17,13893058606),(19,40047760308797574368721948951708131360),(22,123159732002961),(23,12483739694),(25,132506252337294),(26,8633923006042299793455),(27,131956832067770),(28,1035947225669755014),(29,1058472370632253579),(30,1035914236226486318),(31,12214255649),(33,65289816583986525561307271),(34,128657893703713),(35,8486434621296055730208),(36,1139532212229767201),(38,131950657454192),(39,15503671342),(40,2535578530763325079249585648762914),(41,1040454673117954080),(42,30226724568576032986365981),(43,911224825362320089969479507985),(44,9298167905234092490800),(45,1080943082922688545),(46,1139464037877612576),(47,139103053217825),(48,1441237648705806361),(52,579425459220892948674533580814),(53,7464553201325229488255295994314785),(55,3948044634570944495675),(56,1062963870932803631),(57,896341434709762798066277900386),(58,132502560841774),(59,76473413581746696365514897),(60,9298244507118748688540),(63,114860718573288765645922333),(65,8855473096556791848992),(66,1139543212648317134),(67,747771098652333547634081218592),(69,126456119214177),(70,1080990366688133217),(72,6973711529760827613230),(73,968388282986668167),(74,9731956782),(76,208915598770235),(77,9597706286),(79,13355924651156800397354),(80,9597673518),(82,1139539913441746977),(83,4868347803239040392869647428739104),(84,7600707155339020124207),(86,132505044304017),(87,837753103238774817),(88,1134986279256440865),(89,704545),(90,8633913987295756763182),(91,14564114486),(92,132503030603822),(93,104580717400733504317603866),(94,123707273224246),(95,435601477419110023553010793379486476132384),(99,1035951070067343393),(103,1053928084376207393),(104,1035951069262037025),(105,8892371074009248358446),(106,10335952942),(108,116560246309013),(109,69520835389040259769172001),(111,6862886936934072401953),(112,1657386792527921199),(115,38091501563654387629563847918265568835384834605062),(116,1053968764427231282),(117,1139543212648308893),(118,123154899255329),(120,139104395993304),(121,76170812786576019994140704),(122,102815948431406),(123,76171182000661426742878240),(124,76473413541203851942690849),(125,9298167919531904401495),(127,1134990678645768225),(130,85772108693537),(131,1134992877669023777),(132,132506251829294),(138,121510599155912),(142,824256599686324359),(143,32989308600346),(144,626468388938625793089275478063),(147,166042362306595),(153,102816485187731),(154,481935743771140175),(155,1085496717980836020),(156,12322888959833724805134),(157,71031328720404924974973062),(158,14429937710),(159,4026990640),(160,8855446074959027961910),(161,1008908581581832225),(164,76473413541203854358716560),(165,4381532852081048213366829793575056),(167,1896063827473522710),(172,1135030265762463896),(174,247617327702812490298950893574),(175,1080949682677350433),(178,43525129972303382662750287),(179,16107331696),(185,4612208486017780899869),(186,96722921060268090038018080),(187,74220793348128),(189,10268762158),(191,123155504037921),(192,8855446079358685855798),(195,7600896313666168094752),(196,139103321661585),(199,50033685356566),(202,1058459171928752262),(204,12683968544),(212,12684034080),(214,6641602578040793202721),(220,80273610948643),(223,747786511497275891038583717902),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(231,92918531571846),(232,95117554827398),(233,99515601338502),(236,3837319131933054533654),(240,194620672491619),(250,8264798946442770497569),(251,7626463340372683356005723508408354),(252,33070466706073300909543417334423620261645973307436),(254,123709487816849),(256,100616522227758),(258,13873086573695344640056),(260,69520023853911403849211951),(262,5838921753),(264,9335137998015013806219),(267,8389361693),(268,123709487775768),(269,14228750536),(270,132506252320925),(271,139103322103961),(273,562999987039330333),(274,139103322218696),(277,13892796551),(290,1085490665967960097),(291,91282754872004453815599118),(292,132502762119214),(293,8486511180284925698087),(296,102815813951534),(297,463918595677175822),(298,85771571380257),(300,76473450479741741946871855),(301,1053936882281431087),(302,1053944578930204810),(303,8855364976076176875535),(305,7383589410300383433029353218596896),(308,123708950847630),(309,623994323835438630902432620631),(311,792354471225129714368131751968),(313,139104395567159),(314,1008892084880891931),(315,1139534413333717165),(318,123709286916303),(319,188431),(321,547234787217611050929297162374),(331,132506252378321),(332,123709622419609),(335,132506252402845),(336,175925887426592),(337,96768164479022),(338,93469629595694),(352,842268247806033966),(353,132503030833198),(355,132503030800430),(360,8855234372788240302127),(365,247603725516224686323537100806),(366,1085494517749325969),(367,127005002620974),(368,14832836817),(371,25840670941201),(372,175924612169745),(375,511843170424443065965026483183512531075104),(376,623965910684152492540360851488),(377,100067639189650),(378,413),(380,1855545175393435665),(381,471006293115869146025130747952271028535302),(384,7600761199081552543776),(385,114363102224523),(391,7018293141066930305647749385347098),(392,132505379938511),(395,8892393593657189785646),(396,202317723639856),(397,72543851202602897320099872),(400,129206576603275),(401,8633913987296629211182),(404,411099983824577139094696388581190034382892),(407,1058448729185902765),(408,55616786497414924738887814),(409,139103322169489),(414,9334899231356983967769),(419,9298167905234562252832),(428,1008892086827352125),(429,12550643862),(430,1441182670238515217),(438,9335137998006355943480),(452,9335137998013873062076),(458,76170628602902195019841568),(459,139103322177681),(461,85772107980828),(462,123709554925713),(464,132506251927705),(472,819734304602423328),(475,104581381609634144050708506),(476,53332488224793),(479,123708950945945),(481,1441182120482643985),(484,8855364950236042887197),(485,1139539913442271385),(487,123709555335325),(490,1360130521329647633),(491,7464233777429623068103405361111074),(494,139104396075233),(498,132506990485703),(499,467997858884264295008499187759),(501,132505044328583),(502,1139543212648005808),(507,5111761502068839273082253641793569),(516,1139540462124204220),(520,9335137998015282405521),(521,8634085146068742012954),(523,11807055750386759950368),(524,1080963970153963552),(526,8855364996964616101920),(528,1612415116274950179),(529,1008919575892967457),(531,96723363376734269283360800),(534,100065759068192),(535,104580348465810799044780058),(539,104580717481811492354056218),(540,7464233777429623068103404421398560),(541,15201202598601981952025),(542,30831298185886983338442784),(543,138554572505116),(546,1135039059707428952),(547,277331515939638287204440408098),(548,113813212414094),(550,70730425426523139070091278),(554,72544182757539843632652302),(560,175925820104729),(562,1504246261309030414),(563,129203757473838),(564,76171219020333937753448590),(565,7261563207419252185562502124027983),(566,37783064411066215242096672),(567,113809789468807),(568,131953677353057),(569,139104395993295),(570,132506252337328),(571,1085491219147604110),(575,911196412949403649302826819641),(587,500937685811348322398969535926438419963932),(588,940939013525975945514750271512),(591,61149356044971853850873273382905258012),(593,1823976541990764550),(596,1824012830304206920),(601,111230030895670028413829168),(603,118211392782471),(604,111234531356220838533414989),(609,53332421509149),(610,9335133493863080427692),(612,85772108251169),(613,5132006768333451525835748721254424),(618,14942425704640249831496),(619,8855473085557850456096),(621,208915598712892),(622,3948067152569081389070),(628,94018781536390),(629,9298244504365405536280),(630,8301872570873602572304),(632,111229477380744083017621551),(634,8855450586256848289936),(638,111607611711530),(639,9298240006262598221958),(642,37782621648639761320222746),(643,14315123814493904920648),(648,932325396476641326),(650,76171219020328989414260937),(652,103371422682249705900671031),(653,1540281106246066198),(659,436896997912608785),(667,1135030815048302737),(675,15101190289),(677,138548868112445),(679,138548666662969),(680,12282028078),(681,8264798946442770391065),(683,15772434571),(685,842273747041992855),(688,1558296054712582170),(691,8670987639222432776239),(692,657603620183785518),(695,12618253046592022700111),(696,76473192009122788559372335),(697,1139543212312338478),(698,100953940049993599566864398),(700,13872654188542725644316),(701,8670987641421523140654),(702,80273945772048),(703,62126433763345),(708,96768164454446),(711,824241754467287086),(714,1008924526581522528),(717,871585957584304634248542478368),(726,10067517486),(727,9298240006267967348906),(728,1585320401323098144),(729,1585320401323032608),(730,70730646913613842086936622),(731,8707921672960638025775),(732,1053936882281472047),(736,9335137998015013797935),(737,10335903790),(739,1058442679187234862),(740,842274297670164526),(741,1139526716819398811),(742,8633918497493259206703),(748,96767426256942),(750,118207768829998),(753,1080943079433035808),(754,1080943079164600352),(757,32438814507037),(758,9335137998013805494319),(761,132501419991086),(762,10537230382),(765,32438814482449),(772,9298240006267967332398),(776,100616521916462),(778,5608467799828595417175),(780,13651072556336153288754),(785,842267148361449518),(787,123708951314577),(790,86321730248750),(799,819739804778512417),(800,8671005660219488985293),(802,100949475383917387656323089),(803,123703447494712),(804,277331515939561726010775109666),(806,123155503128600),(814,8855504637148823773366),(819,104576031409772597604737053),(822,86321730314382),(836,132506252345520),(852,68725651234845),(853,1080977169931051089),(874,1540314641283465238),(880,424),(882,8486466158039661658246),(884,837748151007264784),(886,123155772538913),(889,15089887040847405711394),(894,3547451),(903,3186967),(906,436899197472710682),(909,126458200187019),(923,1139531664017686696),(924,8892384612298606108870),(928,3547439),(929,1058448728984338571),(930,12282175630),(931,432),(933,1657386792192172049),(938,3547447),(940,1085491220020134095),(945,80273610948709),(951,3547457),(957,1035908187906162790),(959,1080944184179867760),(965,3481935),(966,3514703),(968,13892788359),(973,3514711),(977,3514715),(978,1053922586415644778),(981,1540281106246066246),(982,3514721),(985,8634008574435555172495),(989,3449191),(990,139104395952333),(993,9298212941231439978587),(995,139104060022955),(996,3416427),(998,3481963),(1005,68727060914235),(1007,1441182120482701329),(1010,129207784136843),(1012,563012079788089376),(1026,8389361724),(1034,420),(1035,102264782405689),(1036,1080966725309087856),(1037,1441184320109936669),(1042,12282183827),(1057,684627416971264024),(1073,111229661915688235847770129),(1074,8634089654073933029528),(1088,129205234262155),(1089,1080947483117223969),(1093,837749804301860922),(1095,927821796849270862),(1097,8892123330394641072160),(1117,118211392774289),(1120,170427993727014),(1121,1135020366264647741),(1169,24832032869),(1189,8486322008206566809616),(1207,196819561537571),(1212,1035951067181686880),(1213,4026925088),(1214,1080987066072694873),(1220,9298001285247925452954),(1222,111834272426525270594928690),(1224,1053968771675086944),(1225,16980074653),(1227,83568923975735),(1230,7785349176),(1232,53332220182560),(1233,111229809129352856005836879),(1235,111230030769542853118722102),(1236,3481959),(1237,58830784872486),(1239,12618036867212570648598),(1240,9335106467319728660618),(1242,1080987069696835665),(1246,1441220604194979865),(1250,1080949679992873053),(1251,428),(1253,1008920126051999777),(1254,1008919576698273825),(1256,702640715096104976),(1257,131951059410991),(1258,114363102060679),(1259,11142315338119512449038),(1260,508960089575907360),(1263,50583642456090),(1264,170427993702438),(1265,1441220604195176496),(1268,68722698223645),(1273,1139543212648317130),(1275,132506252411087),(1281,963850593868234838),(1287,14429593735),(1295,80273610948698),(1296,1884387),(1298,53332488683552),(1299,1134987379708313724),(1300,1008886590141939808),(1301,837755852756664378),(1303,1139531664219070610),(1304,1135030261601239129),(1307,1139513522277163178),(1312,3481903),(1313,1585320401323089952),(1316,8389328952),(1319,416),(1320,846779544618819726),(1325,927825092095434830),(1332,1008923976489705526),(1334,123157516910649),(1336,13893066891),(1337,8855473096552094556231),(1342,100065222270992),(1346,12550611091),(1347,102814740168794),(1350,113810661916807),(1351,4612167953620597448730),(1353,132506252288153),(1357,68010231755555856700014646),(1358,139103322112157),(1359,68723436552224),(1360,7785431122),(1361,1085497268005109960),(1363,1008908581313396769),(1364,138550948626493),(1366,1035930179346415677),(1368,1135035759427665981),(1369,1612350795918393382),(1377,277330306866150144393750110242),(1378,3481969),(1380,138553498763357),(1383,1040445877024571527),(1384,8486150848334338334799),(1386,3449203),(1392,208915598639164),(1393,102265051635847),(1397,1053968769124950074),(1398,53332488618016),(1408,827014676003959742973000204302),(1409,3691380768),(1410,1139543212648317098),(1411,1859767),(1412,4026990624),(1413,846779546565034131),(1414,12765628834750780792858),(1419,30789479956497),(1420,129205167079563),(1421,10335953035),(1424,26391433527334),(1426,1008885487811043375),(1428,8264979098121628237856),(1431,32989040082969),(1436,131953610063929),(1437,12282183833),(1441,14429937811),(1442,106394770212925612774662176),(1443,12215058489),(1444,131953543487632),(1449,128656552321179),(1451,102814740168732),(1457,62126098341920),(1458,15101264077),(1459,123709421101208),(1460,62126433886240),(1467,1008891537675518010),(1469,62129319903288),(1471,109414501771908560867213354),(1473,1135030261869445180),(1475,12618608822715979259926),(1478,175930249486368),(1481,1441220603993653277),(1485,127007553347719),(1487,123155772473377),(1489,508960090113040416),(1491,114363102052491),(1494,84672462856331),(1496,1585320400450560032),(1503,68727060914236),(1506,1139531657842524185),(1508,34155954825249611701420046),(1509,114363102478471),(1510,123151342837847),(1511,15101296721),(1515,1612350795918622790),(1520,14905419600110645796898),(1522,47833453633558),(1524,846779546498138282),(1525,15101239504),(1529,11806425144171730042905),(1537,132506252443793),(1543,13208377722364716834895),(1546,102816485294234),(1547,1013424829015400495),(1548,15975555966604409176111),(1549,1612350796187099174),(1550,247615513981987629636415406086),(1560,927827290380279867),(1564,8634004010904221769771),(1567,321),(1569,66498447057536491931697290),(1578,132506990739537),(1579,139104060408025),(1580,32438747373585),(1581,15201202598601914843161),(1582,842273197286178962),(1584,3758489632),(1585,11806479219253095694365),(1586,481918149437284378),(1590,8634112172063478898702),(1595,1441220604195176480),(1596,1441220604195110944),(1597,100065759699032),(1601,50583642497050),(1602,1558295504688332826),(1606,463920795304517711),(1607,121509860958346),(1610,139104395690157),(1611,13892796561),(1614,1008892088639234076),(1615,8486479672687237652682),(1616,53332153073696),(1619,96768433111086),(1620,1080925489394802714),(1626,1139543211641364653),(1629,11806735941475158581280),(1630,842273196279382070),(1631,1058470171071824010),(1633,1134986277444886544),(1641,1135039057962598461),(1642,1085481323207401670),(1645,1135011021960085660),(1647,98416425255046),(1655,139104395993293),(1657,100615448510488),(1660,139103322177693),(1662,113811735658631),(1664,111834272426486779701772304),(1667,927827290380263451),(1670,11806479189566281744401),(1671,100615448510550),(1672,963870386017198219),(1675,1558296054712688666),(1677,103366643605651),(1680,96722330548270654896406560),(1681,6752323568832181616776),(1686,138548934877277),(1688,138548129734672),(1691,56826413423925238221193367),(1697,138553566240924),(1702,12987016787981905813536),(1704,1657386792527913008),(1705,1657386792527913007),(1710,62129386946608),(1712,113259898847289),(1718,83568655515672),(1721,123155503587415),(1722,123159664853081),(1723,1080981022584717456),(1724,824239005419749462),(1728,100616790794378),(1729,62126165450784),(1734,8855364996965891448886),(1737,84122774093878),(1738,10268844167),(1746,9298086833846011830353),(1747,7600761199081552486428),(1756,12282208403),(1763,96723363809133159824875552),(1768,56221839838157080735432850),(1769,1711436583984914461),(1773,100615649910926),(1774,12618581870388051640342),(1783,1135006073687965813),(1787,6936818045460759527558),(1795,846779546699481258),(1811,8633913996085943459883),(1812,8264843986837359870045),(1816,1035926881885814886),(1818,1630433370859986986),(1821,1819518574713471015),(1823,96723363782084074471358512),(1831,12483747926),(1838,84672462856327),(1843,411078048925814595148352666896638757109794),(1849,102266863099993),(1851,10537279627),(1873,109411734719758510718410799),(1902,1058470170803527819),(1907,12282110087),(1911,113809789468811),(1918,1013427577862815896),(1920,13893034119),(1929,842273747645841542),(1930,1035945572240769113),(1934,1135030265761988697),(1940,1080987070233444441),(1946,684627416971264057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521636 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16940138a69068d 0x9bc46b40278822 0x12bc04988e3004e 0xbd43b280bf0822) (w 0x38d4551402787d6 0x2d4c23d40939796 0x328400184b707e2 0x12ac12540bf8146)) (q (w 0x209c1578b21017e 0x24c23e84af0942 0xfac0138e2711be 0x233452780470f92) (w 0x9e01b8023000a 0x2c5c1578395102d 0x222c09181a10dd2 0x23b4255832108e6))) (q (q (w 0xdc011845d0116 0xaa42234047804e 0x2e3404c8805069e 0x251c1c28c7718f2) (w 0x185c3328a210b82 0x1d9401180939132 0xdc04582f51006 0xdc0198027008e)) (q (w 0x2fe04580268133 0x34344a38b070b81 0x316c42140c59066 0xa7c6dc80cd8036) (w 0x12ac03c80e38742 0x27405f80c508e6 0x1d940238099012e 0x8c013803705ea)))) (q (q (q (w 0x23d45758072808f 0x87c5544073806e 0x2c5c157881712f6 0x1cc04e86e901c6) (w 0x117404588ed0956 0x293c3e482f5006e 0x1ce0138023008e 0x8ec35984fd0dc9)) (q (w 0x2e9a04cc9431282 0x1d644d886d501fa 0xf44359801b0072 0x11a423b8479043e) (w 0x1e6c01b80990956 0x11c039808b138e 0x113204cc023004e 0x2c5c40f40bf964a))) (q (q (w 0xbd43b2835108c2 0x1ce42a28038818b 0x38c06281bf13ee 0x25c04e80bf0956) (w 0x1cc045809900fa 0xdc17a87470e82 0xe60118047004e 0x9e01c8f01004d)) (q (w 0x23b46dc847300f1 0xfc01b808b1116 0x9c000803b000a 0x28a409189ca8073) (w 0x3cd409f40479e02 0x1e407f8db9070a 0x190404b8299054e 0xcc4fb847508e6))))) (q (q (q (q (w 0xe404580470956 0x401b803b1e02 0xce0028027007e 0x16f464f85150229) (w 0x11c25589f708e6 0xcc780871b0116 0xdc0138001007e 0x110c1314027800a)) (q (w 0x1a4c35c80e11aba 0xd843db87d503c2 0x1d0456a8e670de6 0xe041a787650fb2) (w 0xbd43a3881506fe 0xce1588b691b06 0x1a2201bc053004d 0x23842f584ab054e))) (q (q (w 0x2f4433838316d2 0xdc0118005119a 0x2144111883e8047 0x1ac4011403790be) (w 0x28ac59d4023804e 0x1401f8aa70286 0x11e358803e8073 0x8e00280270046)) (q (w 0x2f4433838316d1 0x36e43f48a26804f 0x9c47040539cee 0x211a013c005119a) (w 0xbe429e88270bba 0x23840c082f50282 0x3582039c023000a 0x2344da8b7b1b2a)))) (q (q (q (w 0x1ac4650852b122e 0x1cc359801b0046 0x1e42458ca080f3 0x1e603986b30036) (w 0x1c10080a10169 0x217204cc6b1011a 0x5dc4da83511b2a 0x1844233877f1942)) (q (w 0x6c04c807902ce 0x1ce01180730d66 0x235a03cc1190b59 0x1b1204cc0050d66) (w 0x1e46b9885306a2 0x1e643189791066 0x244400288d70d62 0x6c17a87f30fb2))) (q (q (w 0x1cc01189450132 0x1cc6c689d880e7 0x26600288e10046 0x30e4473409d8d66) (w 0x122c4ec40b58046 0x26d4773847081c7 0x26404e801b1942 0xf5c01940998046)) (q (w 0xd4442981191832 0xac444c893d11ae 0x1f646c187470fd2 0x23b44a28b6905ea) (w 0xce00280730132 0x2b143f980791c9d 0x1446b86e105ea 0x238a039c0231222)))))) (q (q (q (q (q (w 0xe0c4d38ae1072e 0x18043ec88030aca 0x237417a831b10ce 0x233447080bd016e) (w 0x1e60118033000a 0x2a7c4bd83d718c1 0x27635980788133 0x239c479874b1051)) (q (w 0x2b1404c40e58046 0x1b844d4860112de 0x119c06480128133 0x2acc00f81e305f6) (w 0x20c41ec89af191a 0x154404c82bd105a 0x1e8c3cd878b0c2e 0x26a4300896f138e))) (q (q (w 0xf7c073401f8dc2 0x12e4136849b0856 0x25ec33a806f17ae 0xba42e28c1b1aa2) (w 0x20b448c890f057a 0x2b145278023000a 0x25bc3a3876f0f9a 0x1be37089a90c02)) (q (w 0x7c0378c0f1345 0x26a456280230c02 0x216200fc5ad0dc2 0x25ec1a88aad007a) (w 0x7c41b82bd18c2 0x1b8456285ad01ca 0x243c52d851a803f 0xf6478a8b86807b)))) (q (q (q (w 0x464037c6d5007a 0x6c491801f01fa 0x20543cd8ad5013a 0x7e03c8023138e) (w 0x162415180a10efd 0xcec6e8409982ce 0x2641538b4918c2 0x68204cc1670b5a)) (q (w 0x26410081c30136 0x1acc00d89af01fa 0x256c4e3879b1272 0x1e400f81671236) (w 0x30c42bf401f8046 0xca04cc023105a 0x303c24f4027804e 0xe0c24b8076813b))) (q (q (w 0x239c07b8c310fd2 0x360c01186e1158a 0xcc00f8b6906fa 0x135c1a884ec80ef) (w 0x62479a40e78066 0x3b9c6dc8e7700a6 0x14c04e8aac80a7 0x1dc07387e90706)) (q (w 0x2da46c186b30036 0xcc055801f00f2 0x14e37089a9158a 0x22400d856f0341) (w 0x256c49c877f0d66 0x1e6c02981671236 0x1e47738023138e 0x3cc13583d680a7))))) (q (q (q (q (w 0xca203bc6e1158a 0x2a7424b84f509e2 0xbfc00280770b1a 0x274c56283191b06) (w 0x8c3708a41024e 0x2da41c083830fd2 0x7c03c86b30036 0x191443840778066)) (q (w 0x207c556849f0132 0x3943f4838300ee 0x2da46c18ac50f16 0x52203bc01f0dc2) (w 0x258c562849f06fa 0x31842f185fb0c2e 0x97c22a8a9f0dc2 0x1dc47b895b1076))) (q (q (w 0x8c019805313a6 0x17646c9401f803e 0xa9c5a385ad01aa 0xe0c4bd8b090762) (w 0x233447080bd10ce 0x7a019c033000a 0x9c019801f8d62 0x118442e401f803e)) (q (w 0x39dc044887d0e8a 0x20a402b88f4804f 0x16da019c02311ce 0x672029c62f0f8e) (w 0x7140ea833b0412 0x155c2db82051b02 0x354c31b80530c5e 0x288417a87d90fe6)))) (q (q (q (w 0x25e40008005007e 0x3b9c04680731282 0x14e002801f007e 0x1f407682b11791) (w 0x5fc06889b50e8a 0xfc05980230846 0x193203bc005003e 0x306407e811917ca)) (q (w 0x1cc3a383d90562 0xe402289111282 0x1dc7738053011a 0x8c002803f0166) (w 0xcdc2334039803e 0x14e04a85ad0b1e 0xe5c2908b870079 0xcdc191403d8166))) (q (q (w 0x16b406a809500a6 0x14e002801f007e 0xa3c039c22f197d 0x2cec3a2807d00c6) (w 0x155c219856680ef 0x7c000802316ce 0x28843708a4100ee 0x1400f803f0046)) (q (w 0x14c01c80778562 0x12cc60c80de80f3 0x16f407e847d033a 0x3b9c0c4805f007a) (w 0x2b143a38005007e 0x8c4e3879b0dc2 0x32416d403d803e 0x7bc1a582310472))))))) (q (q (q (q (q (q (w 0x91c14787a503ce 0x1f403189591c7e 0x46459d87451832 0x49c002801f007e) (w 0x216c1a88e3e8133 0xe142a58a26813b 0x1f40cf815118ca 0x27460c89d70246)) (q (w 0x49c01e83f70132 0x2b1452087650632 0x8c37082f50e8e 0x1400f803f1dce) (w 0x1e402980390562 0x14e05280f8807b 0x54404d8073023d 0x2c41c28b3b0e8a))) (q (q (w 0x17d427f407380a6 0x14c03981051b72 0x28843708ac501ca 0x154401e80390046) (w 0x14e002801f007e 0x33c06d8049179d 0x1b8456280f900d6 0x1f45df806880d7)) (q (w 0x62039c0b30e8a 0x2c41c28073177e 0x1b8456280e500d6 0x1400f803f0046) (w 0x14e01e803900a6 0x1a2035c03900ee 0x4643a28c1900fa 0x3e43ed80fe80d3)))) (q (q (q (w 0x1e2c01980690032 0x1b843a38ac51482 0x8c002803f0166 0x14c03589d3003e) (w 0xfc3588039007a 0x9a019c005003e 0x23dc773877f187e 0x1400f803f02ce)) (q (w 0x11f454e8962804f 0x1d9419d846513c6 0x1b8417a8dd10f16 0x1dfc01580251a46) (w 0x6ac031894510fa 0x46459d8745036e 0x220c41d825f13a6 0x2cc539802700b6))) (q (q (w 0x59c011891b11ee 0x1ac4002801f007e 0x1400f803f0066 0x9e26a8be0803f) (w 0x2a7c5c6838515c2 0x211c29e88928067 0x7c00288d7168e 0x2aa408f8b288073)) (q (w 0x68c0a880851592 0x171c6c081c50cda 0x1d41178a210046 0xa8c2f980390402) (w 0xf600f80b9012a 0x9742ec83370345 0x14e00f82a30ae6 0x2e0a02dc4e901a9))))) (q (q (q (q (w 0x14c02d8aa90116 0xa8c01c8201007a 0x1d404a85f30172 0x8c0424039803e) (w 0x1924367403d803e 0x1a6c5c6834f056a 0x20cc1d986a90b06 0x226443989471a42)) (q (w 0x1e9c401859b11da 0x199401182f50eca 0x28a2029caa9003e 0x5ec6dc805b8116) (w 0x393a034c1190c5a 0x14e017806900a6 0x23b44a389bd10a5 0x8c3b287a7168a))) (q (q (w 0xf402982f500d7 0xf601c8a210c2e 0x14e48c85271071 0x1ce0118e730601) (w 0xda403ac2d508d5 0x348413a83830676 0x244443989411322 0x464034807311da)) (q (w 0x1bf417a8765005e 0x8c37089a90e8e 0x28412e82a480ef 0xc5a03cc0070402) (w 0x18841538ca70c6e 0x27c2128c61045e 0x214c497894306a2 0x22c48889411322)))) (q (q (q (w 0x7c2b9807700f2 0x1b843e68039005e 0x2e0a01ec03d0046 0x1ac0348aa900e6) (w 0xe401782f5007a 0x237c7138b7e805f 0x2ec401988e30b82 0x1d943d388030f9a)) (q (w 0x234446e82f50dc2 0x233444288d911ae 0x8c510801f000a 0x21ec230885a8073) (w 0x316443d403d91ea 0x316443640699072 0xcec03a4073905a 0x17141c1881b06ce))) (q (q (w 0x1cc1ea8837103e 0xbd43b280690476 0x26a43a386fd0e82 0x22a03ac0230dc2) (w 0x250a03bc0391dce 0x24bc04989911d46 0x1d9400f88ed1222 0x1b843e682f51006)) (q (w 0x4dc21940798046 0x2a40128d230ace 0x46459d81610e8a 0x7c2e0806b0b36) (w 0xe4359801b1442 0x8c4e387ad05ea 0x23ca035c07900ee 0x24e01188e702ca)))))) (q (q (q (q (q (w 0x319415383a71125 0x7c59d81511832 0x20b204cc1290e8e 0x2b4204ec84d05ce) (w 0x26404e40ab82ca 0x14ac65080930156 0x1dc03580530116 0xe4359801b00f2)) (q (w 0x13c017c023005e 0x3214065810c8073 0xf6c22f843b0e1e 0x1eac0c7847d0a0e) (w 0x6c5348ca11486 0x1e8c3cd88d9003e 0xbd43d38bb1138e 0x1401188d111ae))) (q (q (w 0xdf412c8b00809f 0x209c65d8081091a 0xcc471804f005a 0x200c3c588671762) (w 0x1b8402a87650f4e 0x235c46888d505ea 0x14466888511b2 0xe400f802f0046)) (q (w 0x341c618811e8067 0xca01cc023016a 0x332017c02f0d62 0xe8414f8db91cee) (w 0xce773801f097a 0x62400d81350079 0x300c2b2833307ba 0x2b8447c404f803e)))) (q (q (q (w 0x239c475804f1552 0x7c60185650046 0x132c027806080ab 0x8c1ee81890072) (w 0x12f42df81090cca 0xbd43b2880300aa 0xa9c3414039803e 0x165c554845712f6)) (q (w 0xbd40198beb0072 0x12f42df80b71806 0xce0178005003e 0x200c6e98a9b0b7d) (w 0x235417a88670b76 0x1446680bd016e 0x323201cc01f0cca 0x287c447877b0c2a))) (q (q (w 0x36e42a885f50036 0x7c01183a1053e 0xa0c2dd404f805e 0x2a4c34482970a92) (w 0x126440b40558232 0x2c24153835100aa 0x15440428aa912f6 0x1d1c37e80330046)) (q (w 0x271c3d1804f1442 0xbc01c82f51006 0xcec1984061803e 0xa9c16380d718c2) (w 0x5ec04d805502da 0x7c08c8b3b0e8a 0xa9c15a81f880d7 0x205c4798aeb18c2))))) (q (q (q (q (w 0x1f344d4801f1052 0x35840c340778dc2 0x14cc64640798046 0x206c556883f10e2) (w 0x1e417a87651612 0xe6c33388508127 0x1acc00d809306a2 0x18401e857300ee)) (q (w 0xcc03580790eca 0x7c17a89c70f46 0xf60178039009e 0xd4440b80371ad9) (w 0x1ac01e8aa91612 0xe40198005009e 0xbc01c86b1005e 0x20a440b835c806f))) (q (q (w 0xbd43b28426807b 0x13ac686881c809f 0xbd43b2804f06a2 0x31b413f8b86809f) (w 0x2a7467c847d0a42 0x27401e804f01d6 0xcc00f80230742 0x271c3cd82f50eca)) (q (w 0xbc01c86b30036 0x5cc41e403d806e 0x20a44188d31103e 0x13e554897b055e) (w 0x23cc47a808109b9 0x8c473882911d6 0x4641ea881c80c3 0x1a406280750476)))) (q (q (q (w 0x13c2e0806100e6 0x2884359801b007a 0xdc019801f0046 0x1d1c3a0802f0072) (w 0x6e01780390d62 0x15f41d081b11085 0x36e42fa856903ea 0x1401f8551003e)) (q (w 0xbc122801e805f 0x35c1a981448067 0xb1c0b681ad0096 0x1d1402a809b0586) (w 0x41408c8b3b1526 0x154401780330212 0x1400d803f003e 0x2fc29580aa805f))) (q (q (w 0x4e4129841f0ace 0x16c047842301a2 0x2cec3a2816100fa 0xfc0118db90166) (w 0x28844e3878d000a 0x3b9c73b85528067 0x6a01bc17f0c9a 0xcc01cc005008e)) (q (w 0xfc0178db9006e 0x2672019c0050036 0x7440e781d31bde 0x39dc02f85211e6a) (w 0xfc6dc8c03073a 0xcc1d080050036 0x68403180a9003e 0x1e6c03780fd033a)))))))) (q (q (q (q (q (q (q (w 0xcc1d0802f138e 0x8c00080b3003e 0xeac632403d8036 0x23c057801913ae) (w 0x5442198567007a 0x6840ce807d00c6 0x1e6c3a0806f01fa 0x2cc51089c70e8e)) (q (w 0x8741d080230002 0xbc00d8033003e 0x1400d803f0d62 0x107c2b380448033) (w 0x31c0458253085e 0x8c4e680b31442 0x1f40a88b9f1dce 0x1bb459d874500c6))) (q (q (w 0x1e8c01c8005007e 0x64017801b138e 0x320c402893a8067 0x300c0c485651552) (w 0x1d140a880630152 0x2cc00f80231676 0xbc002801b007e 0x3bf2011c0330032)) (q (w 0x12f402f802f9a86 0x41400f80011806 0xcc00c801b0046 0x4a4571819c803f) (w 0x6400f8005007e 0x661af80058036 0x1200dc2eb0009 0x95c002401f849e)))) (q (q (q (w 0xce0b580048047 0x1201cc36f0009 0x5a4002403d82c6 0x11e1ba8004808b) (w 0x12025c3790009 0xdec002404f86ee 0x17e1b9800480ab 0x12030c0f50009)) (q (w 0xe64002406384a2 0x1ae1b8800480d3 0x12039ca850009 0x1ecc0024075950e) (w 0x1e665e800480ef 0x12049c5710009 0x2c2c0024099865e 0x6600c8b768137))) (q (q (w 0x1204ecd370009 0x2d0c00240ab8af6 0x2c61608004815f 0x1205ac1210009) (w 0x37dc00240b987ce 0x3162e48004817f 0x12063cb570009 0x206400240c99312)) (q (w 0x3362e680048197 0x12067cedd0009 0x2fa400240d19c0e 0x36e58c800481af) (w 0x1206fc55b0009 0xd400240918122 0x39668d8004806b 0x12073c7430009))))) (q (q (q (q (w 0x220400240eb8cba 0x3be528800481db 0x12079cc5d0009 0x9dc00240f5946e) (w 0x3e6304800481ef 0x1207fccb50009 0x264c0024101982a 0x42631180048207)) (q (w 0x12085c13d0009 0x29c4002400f801e 0x5e00b8004821b 0x12087c35b0009) (w 0x4cc00241139e26 0x47e09d8004822b 0x12090c2110009 0x1654002400b8016))) (q (q (w 0x258c282887c800b 0x4c64558951128a 0x2364471850510cd 0xd644a34133910a) (w 0x235404f88d0826b 0x1f94055409f91ba 0xf245d1886c8157 0x14e0298928826f)) (q (w 0x243c4188527123d 0x4ee08586b48273 0x223a09ec56d1619 0x5440638075151e) (w 0x68a09fc0450066 0x21ba050c1290142 0x24a448f890d027a 0x243c38a886c8283)))) (q (q (q (w 0x179c35b8aa08287 0x17144d484cf191a 0xf6449789430dc2 0x1bb20a3c9211282) (w 0x38a468b4037806e 0xcc01e815100ea 0x36544184149808a 0x16d20a9c48d10a2)) (q (w 0x280a0aac10b1e02 0xe441d941578292 0x56e05e886711c6 0x238204fc09f11bd) (w 0x58646f88e3177e 0x21320adcc3f02b5 0x1f0a0b1c8c3165e 0x5966418c85084a))) (q (q (w 0x24ec43889971725 0x271c3d1816302ca 0xb4a0b1c7470ede 0x3072048c09100d2) (w 0x277c1fd890d1122 0x15941128d170ac2 0x26a0b4c9c70f46 0x314082833b0352)) (q (w 0x18c6c08109021e 0x4ec05080d51676 0x170c089406380aa 0x18e09d80a100c6) (w 0xcc2a885110155 0xcc0aa409b808a 0x1d41878a028143 0x271c3d185510157)))))) (q (q (q (q (q (w 0xcc022809b0142 0x4ec510806302a2 0xa840b040638216 0x16204dc04b06fa) (w 0x2b2468b4059979a 0x184007405980b2 0x76c00740a180c6 0x24404e819c818b)) (q (w 0x329a048c1d501aa 0x3e406b82790bee 0x3e6085801701ea 0x4264a383591705) (w 0x3e603180a101f1 0x3e417a87650135 0x284085801701ea 0x1cc082409b80c6))) (q (q (w 0x26c06a85c303a2 0xb7c08580170122 0x18c06280630142 0x18416f81d08123) (w 0x26e022803300c6 0x3e0318091001e 0x12a048c0950161 0x1840398b470352)) (q (w 0x41204ac10b002e 0x674039809d00d2 0x24406981d1012a 0x75403082490136) (w 0x42c031801703b6 0x3e03186b1001e 0x2924360840700a1 0xd0c3b287f30542)))) (q (q (q (w 0x1b84520828e802f 0x18623688d480a3 0x5a031c5af01ad 0x1f402840178d36) (w 0xc441f2847900d3 0x323c27c82a70436 0x1b6c36b83ed0896 0x4844f9822f00d6)) (q (w 0x28840078b050c9e 0x7600e89aa8123 0x7b400e82891605 0xb9401084a2812b) (w 0x2f841a189e10656 0x1d0446080950522 0x7411e87470eaa 0x146a00ec1ed1356))) (q (q (w 0x1312010c93b1e3a 0x9a00dc0350036 0x1b041d3880509b6 0x271c3d68bb11586) (w 0x2e3417a88030fe6 0x9e34d87470ede 0x17442e980e112a1 0x26e21880ce812b)) (q (w 0x1f644a084391289 0x39404340a185ea 0xdf4023822f038a 0x21e089800f16d2) (w 0x3ca00dc0f70035 0xa405440b1838a 0x2d2062c19f033a 0x33e007819f0112))))) (q (q (q (q (w 0x223c261848b0195 0x33c0198075018e 0x160578005141e 0x210a067c12b1cb9) (w 0xcc03c80cb17e6 0x31400740d3808a 0x2a466f81a281ab 0x8bc03440e1801e)) (q (w 0x96a034c04b01de 0x33407982f303b6 0x3c07080cc81df 0x3d6032819e81c3) (w 0x4d207cc08f033d 0x1eb45b488c31a9a 0x42e56489c70262 0x20fa043c0870efd))) (q (q (w 0xd0442f885d18c6 0x71c02f41219b8e 0xdf40868131838a 0x25144e28ca8826b) (w 0x5566418a028277 0x1bb458d80730161 0x67c0148103173e 0x8bc0794103833a)) (q (w 0x5220b0c2b100a2 0x1bb44e38d950f46 0x526059803d173e 0x10746c180e314d9) (w 0x274c002896282d7 0x1dfc630802701ce 0x177c0b589451672 0x1d040938083083a)))) (q (q (q (w 0x1aaa002c00f0e8e 0x25143bf89a11636 0x3c002816b1e52 0x140b58166800b) (w 0x3ca40fb4005801e 0xed441d82a9019e 0x23842ef8bb10fbe 0x1fcc45589451672)) (q (w 0x20c20e87ad0ede 0x271c3a382f502d6 0x10b2002c00f000a 0x4c40b382b100e6) (w 0x3c20c837d021a 0x360c49c4027800a 0xc6b98b47031e 0x11bc25b80fd022e))) (q (q (w 0x160078005004e 0x24e44e2801502b9 0x107404a89450efe 0x49c17a87d902d6) (w 0x32a013c7470e82 0x29b2041c07916c6 0x16ca065cd8313b2 0x1eb40658945138a)) (q (w 0x127453e40cb938e 0x360c2168a6d1b2a 0x22ec4be416b8562 0x27142f28003144a) (w 0x5ac4a28b390276 0x11401380830196 0x140a88033007a 0x10f44864005801e))))))) (q (q (q (q (q (q (w 0x2342ef80e3121e 0x9e17a87d9012a 0x214c41981191759 0x24444a1835100ae) (w 0xdf405f80ed004e 0x2da43c687410fb2 0x271c3a382f51b06 0x9e002800f0d66)) (q (w 0x1401384711289 0x2da41be80be804f 0xc0c02540cb801e 0x35d46ee89a108fa) (w 0x32c77780fd0232 0x2da43cd837d0d66 0x14013800f138e 0x2342ef843c8197))) (q (q (w 0x25444a289391256 0x9c22e80cb0d66 0x8bc0254027800a 0x1f42f1805106fa) (w 0x4a40d18e5d13a6 0x9e002800f004e 0x276202dc6b100b5 0x4dc6ba8d95136a)) (q (w 0x248421780a0811b 0x49c04a86b1011a 0x1e8c3a087d90d8e 0x271c3a382f50216) (w 0x16c0a8800f0d66 0xf40028033008a 0x27140ae408d804e 0x254445589451272)))) (q (q (q (w 0xf40a8808d1236 0xcc022805b002a 0x16c7808005004e 0x140138033008a) (w 0x35d40888160800b 0x2cc0078815029e 0x1f40ce80fd0002 0x140a4803f033e)) (q (w 0x9c7948444804f 0x140a480010206 0x209459d8036804f 0x160028149004e) (w 0x1c2013c3911b4d 0xe444f486d30c6e 0x2b24576847d1b4e 0x2c201bc2f51006))) (q (q (w 0x2e4c64e407181ce 0xb45648a251462 0x271c3d68b47168a 0x2c2016c7470ede) (w 0x3ea046c0f301ea 0x35d40018b4706da 0x2340398005015e 0x3fc16e8736812b)) (q (w 0x334070847d0aca 0x2544d08a2501f6 0x2bc6ba8003001a 0x3c0468073000a) (w 0x25604680af0d6a 0x25446b820d10a5 0x23403980af0006 0xa4c157894a811b))))) (q (q (q (q (w 0x1f4357809580a2 0x8bc09580cf0346 0x1d1c3a0800901e6 0x17bc62a8ca08143) (w 0x2be00280850c9e 0x1c0ac8d950189 0x2140578a208197 0x3c05080030196)) (q (w 0x3c077808d000a 0x32e0468009000e 0x20cc6ca8d750a31 0x1d1c3cd874107aa) (w 0x3cc11780a1138e 0x24440468009001e 0x2d12046c0cb11ae 0x1ac404540cb9676))) (q (q (w 0x2c1c04240e1811a 0x271c3d680cb01c7 0x1407081291cba 0x33c08f40cb811a) (w 0x29241be88331aea 0x214c1a88b09162e 0x38c4a381091676 0x234002800f0196)) (q (w 0x22c0a389108197 0x20ba067c6b10d66 0x123441b88310c32 0x205456a898d00a6) (w 0x2b544c68575028e 0x1acc4e388150f1a 0x3340d182d500fa 0x33c00381291cba)))) (q (q (q (w 0x3692029c00f0d62 0x17a067caed100a 0x32c029405f8352 0x2d1c0d44053811a) (w 0xe22046c11101ca 0x17b465d84a706fa 0x1dbc04681a3012e 0x14c038800f0e8e)) (q (w 0x252c19340cb800a 0x13c15783a705aa 0x1dbc65d837d00d2 0x238a027c7470eaa) (w 0x13c46c88d700c2 0x4940d180970d5e 0x1c430b8665001e 0x13e065800500a6))) (q (q (w 0x20c2030c19900d1 0x25c419883d08da 0x23403081a3055e 0x13c40a8ad51246) (w 0x199400780710196 0x8ac30b8053000a 0x14740d1404f80a6 0x11ea034c097015a)) (q (w 0x16e4777806d0a3a 0xdf464a804b04b6 0xee2036c0691976 0x2c5c419881d1986) (w 0x1b4034811b168e 0x1400787470ede 0x1a60ce8053009e 0x1b60078cdf0125)))))) (q (q (q (q (q (w 0x6740278053021a 0x2b606e80cc8127 0x1dbc00781351975 0x32e0298c970e8e) (w 0x32c0888d7518f5 0x271c3cd80fd0042 0x8604980690006 0x4c4034c2af0331)) (q (w 0x3402049c00f0026 0x840ce40cb855e 0x1c00480ee8043 0x86007804f0042) (w 0x48c02d86b10075 0x22c592403b825a 0x15411786b100a2 0x68c089807d012e))) (q (q (w 0xee007803b1dde 0x28a450f852d05e1 0x3c6878cf3016a 0x14c01d810d0246) (w 0x8467e819d0042 0x2c343d2402180a6 0x271c51387a3010a 0x38a43b181b90a0a)) (q (w 0x31c00c888f0392 0xf4019815100ea 0x9c6d2403b808a 0x16cc0168d95019e) (w 0x1abc0488ac90212 0xec01e89c70f5a 0x235a013c0050042 0x1d1c3b780af082e)))) (q (q (q (w 0x13e00280270006 0x16464182a905dd 0x13c56481090266 0x14332800f0bbe) (w 0x1eb43d1803d02a2 0xc17a87f3138e 0x21c2027c021004e 0x225449d80538a0a)) (q (w 0x1665648c83125e 0x2b54491804f0122 0x140138003102a 0x9e010803d02a2) (w 0x35d45a3805d0a31 0x13e00189c70f36 0x159464181390825 0x32ec1be8035145e))) (q (q (w 0x1dbc139804f1b2a 0x1e8c00180bb0e8e 0x36542cd404f938e 0x2ec02781630212) (w 0x1e8c3d686af0006 0xf40a8800f138e 0x14010803b008a 0x210400e405d804e)) (q (w 0x21642a885b10b2 0x219c46a813d11bd 0xcf2045c8d711a2 0x2d1c0428b0906fa) (w 0xc340a540858d8e 0x35c06885cb03ae 0xc041be8521006a 0xf40428d951976))))) (q (q (q (q (w 0x96c09587470ede 0x744a040858066 0x21444c893d1286 0x22c01d86c704e6) (w 0x54401e89c70f46 0xdc6ca802c810b 0x21456483b70826 0xf44e387a30076)) (q (w 0x594029402d82a2 0x10840278ac9076e 0xc49184370286 0x1e8c3dd8ad5005a) (w 0x9c02e89c7102a 0x544002800f0076 0x9e0108045007a 0x35d478e8d95006d))) (q (q (w 0x16c0848a250d66 0x1400780e31592 0x84022803d0066 0x1acc013402d804e) (w 0x1140198156806f 0x50c29681528077 0x16cc2d881411906 0x271c3d687a30826)) (q (w 0x10416680c0809f 0x11f42d38301011e 0x271c3d181411942 0x250c21789208083) (w 0x1ef403d804080a7 0x34b407f825b0016 0xec027856500a6 0xb401b89c70f46)))) (q (q (q (w 0x544002800f004e 0x9e010803d0066 0x7451380910f49 0x6e43578e310a0a) (w 0x1d8c0e781d303a2 0x3c03c80c70032 0x1140198151000a 0x16cc08440198042)) (q (w 0x11f43d680911592 0x11ec23c89c7086a 0x28c35783f10892 0x8401e80330032) (w 0x663598005004e 0x1024257837d1975 0x3c048864f159e 0x11ea00ec0a307d6))) (q (q (w 0x2b3c1f984a1086a 0x1dbc019801d0d6a 0x248c02c80a30e8e 0x20543d18ad50076) (w 0x5440028003138e 0x640138021007a 0x1d47148154800b 0x9c00c80051e02)) (q (w 0x544019803d008a 0x2240bf40058042 0x7603280f28033 0x40c0ac81110162) (w 0x40cf819d0052 0x6402d4021800a 0xa401088251676 0x524002819d033e))))))))) (q (q (q (q (q (q (q (w 0x3e40624005800a 0x740774019800e 0x2dc0a78814803b 0x3f400183970a42) (w 0x672010c005033a 0x152013c071011a 0x2c6c0ce81131b02 0x21c0cc80ec805b)) (q (w 0x38c4e987470e82 0x71402a4037801e 0x37c0d1403b8226 0x336c140863300ce) (w 0xec01180db01da 0x68a01bc02d006e 0xdc00681230152 0x9e0078027005a))) (q (q (w 0x9c087808d00e1 0x8e01180de806f 0x43c01b8db90076 0x274c0304027804e) (w 0x1464b800f08e6 0x18c3298cda806f 0x40402a80d70c5e 0x10411780948083)) (q (w 0x3c3a38741006e 0x1f43578a21192e 0x59a01bc1250346 0x3c5a384731b06) (w 0x208400b4041800a 0x2c5c1558827107a 0x177c5a380611b06 0x2b5449186b505ea)))) (q (q (q (w 0x325c0078041102a 0x5e0138071006e 0x1c400b808d021d 0xde583809a802f) (w 0x11cc020c9d300a1 0x8bc03e80b90192 0x1546ed8db90246 0xdc08980bf0076)) (q (w 0x3c0138c97002e 0x252c1954017800a 0x1f24357809f0786 0x1d1c527876f0eaa) (w 0x68c11780fd168e 0x5c199801d01e6 0x9e0028219001e 0x7140e983a50139))) (q (q (w 0xde58d819d03a2 0x1d1c0ad876f0241 0x274441e403b93a6 0x2d1c027cb171612) (w 0x9c007803700a7 0x360c0fe883a804f 0x2f414f8341162e 0x3c0028219004e)) (q (w 0x9c097819c804f 0x34056819c804f 0x9e00b8027001e 0x714421835100bd) (w 0x213a01bc0270226 0x25ea02cc82f05ce 0x1541be82d50196 0x3f40d180650096))))) (q (q (q (q (w 0x2b54358805900de 0x3c4e388150f36 0xd4440e404b9636 0x15e402789e9055e) (w 0x13c2a782f50fe6 0x1acc025803680b7 0x9c4128017004e 0x325c0868092804f)) (q (w 0x305c3444037804e 0x3c21682a713a6 0x12e0028027192e 0x12c01b80771bb5) (w 0x3a00bc017004e 0x352013c0170142 0xde00b80f9000e 0x2174267853303b1))) (q (q (w 0x17f42ff8d5d1272 0x12ac60b862b0d6a 0xc44ea847b08fa 0x28c546846f01fa) (w 0x1400780f3006e 0x9c00180170012 0x1c00780ef168e 0x62003c0170012)) (q (w 0x5c003812908de 0x1c400e4007801e 0x67c039819d022e 0x1c004c00f1676) (w 0x5e02b8b38800f 0x6646a820d10a1 0xa401680010041 0x86003819d033e)))) (q (q (q (w 0x9e02682b100a1 0xb340088115005d 0x8401384bd0d12 0x15431f822f003e) (w 0x1f4000800f005a 0x1458d8cdf0012 0x1c0ce819f0052 0x3c58d8cdf019a)) (q (w 0x260ce819f0052 0x3c054802301cd 0x240ce819f0052 0x3354314867e8023) (w 0x27dc77e840f0836 0x71403980410956 0x43466f8055045e 0x4002800f0022))) (q (q (w 0x6740cf802900fa 0x3442008c009000e 0x2a4032800101be 0x67c004819d0052) (w 0x7200fc007001e 0x2a4006801f1676 0x6740cf8029001e 0x9f2006c0110012)) (q (w 0x21941708c4309ee 0x1408283cf16ce 0x3408680090002 0x4c2003c011000e) (w 0xefc0e881d3074a 0x434036800700e6 0x67c0148011001a 0x11a003c005033a)))))) (q (q (q (q (q (w 0x7440e281d3074a 0x11401e8033038e 0xcc0ca4009800e 0x62006c007008a) (w 0xc1cb8521031e 0x68407e8ee7141e 0x1062008c005011e 0x2fac2cb401d99a6)) (q (w 0x7e60184bd16ce 0x2d1c0088d83003a 0x3c0068ee7141e 0x360028007007a) (w 0xcc06381a71085 0x5e41d7401d808a 0x1d1c64182b10ede 0x7c059815f087e))) (q (q (w 0x3b9c0088b470992 0x3c0068001003a 0x1c01e8151000a 0x4c03480468003) (w 0xcc00781c7038a 0x1792006c007008a 0x414002800f07ba 0x2d1c0008007007a)) (q (w 0xf408285e48023 0x11fc2f2401f968e 0x38c17a87d90bc6 0x3c36380110d62) (w 0x1c01e81050c2e 0x41402940118002 0x162011c03d0043 0x8c013c6b300b6)))) (q (q (q (w 0x3c00081050022 0xa000c007007a 0x34c0908a0f0176 0x271c3a387a30ede) (w 0x2472008c151007a 0x59468b886d0aee 0x289a011c0b30992 0x11401987a5027e)) (q (w 0x300c0758c568053 0xc00c8c830aca 0x3b9c055400396ce 0xe5c4e387a30006) (w 0x11401981510666 0xe0028001000e 0x3bf41db8a0f027d 0x12f45588d430aca))) (q (q (w 0x8c0088b091806 0x5445a389c70f46 0x3b9c0044011807a 0x1400780030022) (w 0x28ba001c001000e 0x2c3413980350aca 0x20b4418882706fa 0x7c58b8b091072)) (q (w 0x5445a389c70f46 0x4140078001008a 0x46003803d0006 0x3c42182e70025) (w 0xf408280450066 0x5a45e24013800e 0x140a8881d1062 0x1c40a8ad51246))))) (q (q (q (q (w 0x120c34e84a88033 0x15d41308e3b0912 0x3a404083d50522 0xcec19c82d5131a) (w 0x641578b170766 0x2b5435980591246 0x20543c6876f0e82 0x7fc35889c70e8e)) (q (w 0x4c00a81290016 0x1400880f704b6 0x41400780010066 0x6003803d0006) (w 0xf40108105004d 0x1c00780030002 0x35dc02184c08003 0x3c45b285bf001a))) (q (q (w 0xf40c483cb014a 0x140008007008a 0xe9c581815a8007 0x1d1c3b7804f1976) (w 0xd0c3238c82801b 0x2cc01f810704aa 0x152406c4011801a 0x560a681450672)) (q (w 0xd4c02780990359 0x4400a833b06aa 0x36540d080250056 0x3c0018009022e) (w 0x4003803d02a2 0x5c53e4003800a 0x274c0ba841d18c2 0x1d043b789c70f1a)))) (q (q (q (w 0x4617a87d90e8e 0x140788cef0531 0x315c22984f4802f 0x4402485bb0b7a) (w 0x3c0018007007a 0x400b80050312 0x2a408e800a8023 0x3dc3a2803900d6)) (q (w 0x62400b80110036 0x40038033001e 0x21b2005c003000a 0x41c12a807f02ca) (w 0x365400680118166 0xbd43d188030052 0x3601e8151138e 0x4200bcd950051))) (q (q (w 0xbd402787a31006 0xac00a833b138e 0x1d1400b80a9004a 0xc005800d0232) (w 0x544002800f0002 0x6003803d0066 0x20c35880a71af1 0xe0228033003a)) (q (w 0x4144e98f010859 0x11cc00180a304d2 0x14003803d001e 0x3c0400940038002) (w 0x14dc082803a8017 0x151c00f400d807a 0x1400784ff1e02 0x400380450066))))))) (q (q (w 0x113c06140118006 0x189c25682d1086a 0x1400780971dce 0x400380450066) (w 0x3c008800d0016 0xc0008007000a 0xfc478086b48017 0x240518b9b08f2)) (q (w 0x1400584ab0006 0x15dc10b40038002 0xcc10f8045144e 0xc3c88075018e) (w 0x38001000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h32 h55 h57 h59 h60 h61 h79 h80 h95 h96 h97 h109 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521636 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,Z960,(R u34 Z1802 34),(R u60 Z2652 60)⟩,⟨⟨Z310,Z3981,Z310,Z310⟩,(R u82 Z1120 82),Z2014,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z516,Z4085,Z516,Z516⟩,(R u18 Z1302 18),Z2170,Z3359⟩,⟨Z702,(R u32 Z1502 32),Z2345,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3898,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1007 82),Z1854,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u79 Z343 79),Z4004,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1179 u95 95) u119 119),Z2040,(R u57 Z2971 57)⟩,⟨⟨Z548,Z4115,Z548,Z548⟩,Z1343,Z2223,Z3489⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1546,(R u63 Z2396 63),Z3735⟩⟩,⟨⟨⟨Z173,Z3920,Z173,Z173⟩,Z1044,(R u34 Z1916 34),Z2763⟩,⟨⟨Z402,Z4026,Z402,Z402⟩,Z1211,Z2060,(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨Z607,Z4135,Z607,Z607⟩,(R u32 Z1400 32),Z2253,Z3543⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2487 u80 80) u128 128),Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3941,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1081 18),(R Z1979 u55 55),Z2804⟩,⟨⟨(R u65 Z450 65),Z4046,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1247,(R u34 Z2122 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u79 Z646 79),Z4161,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1452,(R Z2300 u61 61),Z3602⟩,⟨(R u82 (R Z916 u66 66) 82),Z1768,Z2597,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,Z966,(R u34 Z1814 34),(R u60 Z2664 60)⟩,⟨⟨(R u79 Z328 79),Z3985,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1132,Z2018,(R u57 Z2920 57)⟩,⟨⟨Z528,Z4095,Z528,Z528⟩,(R u82 Z1316 82),Z2183,Z3392⟩,⟨Z707,(R u32 Z1512 32),Z2369,Z3682⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3902,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1011 82),Z1868,Z2736⟩,⟨⟨Z349,Z4008,Z349,Z349⟩,(R u32 Z1184 32),Z2044,Z3010⟩,⟨⟨(R u79 Z555 79),Z4119,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1364 u31 31) u59 59),Z2228,Z3496⟩,⟨Z790,(R u32 Z1618 32),Z2448,Z3759⟩⟩,⟨⟨⟨Z187,Z3924,Z187,Z187⟩,Z1052,(R u98 Z1932 98),Z2776⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,Z1218,(R u57 Z2067 57),Z3196⟩,⟨⟨(R Z614 u80 80),Z4141,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u32 Z1406 32),Z2262,Z3566⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),(R (R Z2538 u97 97) u121 121),Z3803⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3945,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1089 18),Z1985,Z2872⟩,⟨⟨Z471,Z4054,Z471,Z471⟩,Z1256,(R u34 Z2134 34),Z3320⟩,⟨(R u79 Z656 79),(R (R Z1470 u31 31) u61 61),Z2331,Z3616⟩,⟨Z926,Z1778,(R (R Z2616 u55 55) u59 59),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z972 18),(R u98 Z1828 98),Z2680⟩,⟨⟨Z332,Z3995,Z332,Z332⟩,(R (R Z1154 u31 31) u55 55),Z2025,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u79 Z539 79),Z4105,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u82 Z1325 82),(R Z2194 u59 59),Z3427⟩,⟨(R Z721 u80 80),(R u32 Z1516 32),Z2375,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3908 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,Z1894,(R Z2749 u119 119)⟩,⟨⟨Z376,Z4016,Z376,Z376⟩,(R u32 Z1191 32),Z2051,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z565,(R Z4125 u109 109),Z565,Z565⟩,Z1381,Z2232,Z3517⟩,⟨(R u32 Z794 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2458 u64 64),Z3764⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3930 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1063,(R u98 Z1942 98),Z2782⟩,⟨⟨(R u1 Z423 1),Z4038,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1230 u96 96),Z2077,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z618,Z4145,Z618,Z618⟩,(R u60 (R u32 Z1413 32) 60),(R Z2275 u124 124),Z3577⟩,⟨(R u82 Z902 82),Z1746,(R u34 (R u18 Z2557 18) 34),Z3813⟩⟩,⟨⟨⟨Z275,(R Z3951 u109 109),Z275,Z275⟩,(R u82 Z1103 82),(R (R Z2005 u111 111) u119 119),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z492,Z4058,Z492,Z492⟩,Z1273,(R u98 Z2152 98),Z3327⟩,⟨Z672,Z1481,Z2336,Z3620⟩,⟨Z937,Z1790,Z2624,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),(R u98 Z1838 98),Z2706⟩,⟨⟨Z336,Z3999,Z336,Z336⟩,Z1161,Z2029,Z2965⟩,⟨⟨(R u79 Z544 79),Z4109,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u82 Z1332 82),Z2205,Z3445⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1534,(R u63 Z2385 63),Z3719⟩⟩,⟨⟨⟨Z158,Z3913,Z158,Z158⟩,Z1037,(R u34 Z1906 34),Z2755⟩,⟨⟨Z386,Z4022,Z386,Z386⟩,(R u32 Z1199 32),Z2055,(R u60 Z3086 60)⟩,⟨⟨Z590,(R Z4129 u109 109),Z590,Z590⟩,(R Z1388 u95 95),(R u60 Z2240 60),Z3538⟩,⟨Z830,(R u34 (R u1 Z1663 1) 34),(R (R Z2482 u111 111) u128 128),Z3784⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3934,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1070,(R u98 Z1949 98),Z2793⟩,⟨⟨(R u65 Z440 65),Z4042,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1239 57),(R (R (R Z2111 u97 97) u109 109) u121 121),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z637,Z4153,Z637,Z637⟩,(R (R Z1443 u96 96) u124 124),Z2281,Z3591⟩,⟨(R u82 Z909 82),Z1763,(R u98 (R u82 Z2583 82) 98),Z3826⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3955,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),Z2898⟩,⟨⟨(R Z509 u66 66),Z4064,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1290 18),(R u98 Z2160 98),Z3335⟩,⟨Z687,(R (R Z1497 u95 95) u125 125),Z2341,Z3637⟩,⟨Z948,(R Z1796 u97 97),Z2636,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,Z961,(R u34 Z1810 34),Z2654⟩,⟨⟨Z316,Z3982,Z316,Z316⟩,(R u82 Z1121 82),Z2015,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z520,Z4088,Z520,Z520⟩,(R u18 Z1303 18),Z2171,Z3378⟩,⟨Z704,(R u32 Z1503 32),Z2349,Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3899,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1008 82),Z1862,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u79 Z344 79),Z4005,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1180 u95 95) u119 119),Z2041,(R u60 Z2977 60)⟩,⟨⟨(R u79 Z550 79),Z4116,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1344,Z2224,Z3491⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1547 u96 96),(R u63 Z2399 63),Z3739⟩⟩,⟨⟨⟨Z176,Z3921,Z176,Z176⟩,Z1046,(R u34 Z1917 34),Z2767⟩,⟨⟨(R Z403 u80 80),Z4027,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1212,Z2063,(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨Z611,Z4136,Z611,Z611⟩,(R u60 (R u32 Z1401 32) 60),Z2254,Z3546⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),Z2488,Z3799⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3942,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1083 18),(R Z1982 u55 55),Z2805⟩,⟨⟨Z455,Z4049,Z455,Z455⟩,(R u57 Z1248 57),(R u34 Z2125 34),Z3317⟩,⟨⟨(R u79 Z647 79),Z4164,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1453,(R Z2302 u61 61),Z3613⟩,⟨Z917,Z1769,Z2598,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,Z967,(R u34 Z1815 34),(R u60 Z2665 60)⟩,⟨⟨Z329,Z3986,Z329,Z329⟩,Z1141,Z2019,(R u57 Z2921 57)⟩,⟨⟨Z532,Z4101,Z532,Z532⟩,(R u82 Z1319 82),Z2185,Z3397⟩,⟨(R Z718 u80 80),(R u32 Z1513 32),Z2370,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3904,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1012 82),Z1872,Z2745⟩,⟨⟨Z353,Z4009,Z353,Z353⟩,(R u32 Z1187 32),Z2045,(R (R Z3013 u121 121) u124 124)⟩,⟨⟨(R u79 Z556 79),Z4120,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1366 u31 31) u59 59),(R u60 Z2229 60),Z3498⟩,⟨(R u32 Z791 32),(R u32 Z1620 32),Z2450,Z3760⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3926,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1053,(R u98 Z1936 98),Z2778⟩,⟨⟨(R u1 Z417 1),Z4033,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1224,(R u57 Z2070 57),Z3197⟩,⟨⟨Z615,Z4142,Z615,Z615⟩,(R u60 (R u32 Z1407 32) 60),Z2267,Z3572⟩,⟨(R u18 Z890 18),(R u98 Z1740 98),(R (R Z2539 u97 97) u121 121),Z3805⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3947,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1093 18),Z1988,Z2875⟩,⟨⟨Z472,(R Z4055 u109 109),Z472,Z472⟩,Z1262,(R u98 Z2145 98),Z3321⟩,⟨(R u79 Z658 79),(R (R Z1471 u31 31) u61 61),Z2332,Z3617⟩,⟨Z934,Z1779,(R (R Z2619 u55 55) u59 59),Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3882,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z981 18),(R u98 Z1829 98),(R Z2697 u124 124)⟩,⟨⟨Z333,Z3996,Z333,Z333⟩,(R (R Z1155 u31 31) u55 55),Z2026,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z541,Z4106,Z541,Z541⟩,(R u82 Z1328 82),(R Z2195 u59 59),Z3428⟩,⟨Z722,Z1525,(R Z2376 u109 109),Z3704⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1026,(R (R Z1900 u97 97) u109 109),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z377,Z4017,Z377,Z377⟩,Z1192,Z2052,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z572,(R Z4126 u109 109),Z572,Z572⟩,(R u123 Z1382 123),(R u60 Z2233 60),Z3521⟩,⟨Z795,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2459 u64 64),Z3765⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3931,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1064,(R u98 Z1943 98),Z2783⟩,⟨⟨(R u1 Z426 1),Z4039,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1234 u96 96),(R u57 Z2083 57),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z625,Z4146,Z625,Z625⟩,Z1423,Z2277,Z3578⟩,⟨(R u82 Z903 82),Z1751,(R u34 (R u18 Z2560 18) 34),Z3816⟩⟩,⟨⟨⟨Z277,Z3952,Z277,Z277⟩,(R u82 Z1107 82),(R Z2006 u111 111),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z495,Z4059,Z495,Z495⟩,(R Z1285 u121 121),(R u98 Z2154 98),Z3328⟩,⟨Z674,(R Z1494 u95 95),Z2337,Z3632⟩,⟨Z938,Z1791,(R u123 Z2628 123),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z997 82),(R u98 Z1839 98),Z2707⟩,⟨⟨(R u79 Z340 79),Z4000,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1167,Z2030,(R u60 (R u57 Z2966 57) 60)⟩,⟨⟨(R u79 Z545 79),Z4110,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u82 Z1334 82),Z2211,Z3451⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1535,(R u63 Z2388 63),Z3722⟩⟩,⟨⟨⟨Z159,Z3914,Z159,Z159⟩,Z1038,(R u34 Z1910 34),Z2756⟩,⟨⟨Z395,Z4023,Z395,Z395⟩,(R u32 Z1200 32),Z2056,(R u60 Z3087 60)⟩,⟨⟨Z595,(R Z4132 u109 109),Z595,Z595⟩,Z1394,Z2241,Z3539⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3787⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3935,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1072,(R u98 Z1950 98),Z2794⟩,⟨⟨(R u65 Z443 65),Z4043,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1241,(R (R (R Z2115 u97 97) u109 109) u121 121),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z638,Z4154,Z638,Z638⟩,(R Z1444 u124 124),Z2285,Z3593⟩,⟨(R u82 Z910 82),Z1764,(R u98 (R u82 Z2586 82) 98),Z3827⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3956,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),Z2901⟩,⟨⟨(R Z510 u66 66),Z4079,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1293 18),(R u98 Z2161 98),Z3337⟩,⟨Z691,(R (R Z1499 u95 95) u125 125),Z2342,Z3639⟩,⟨Z949,Z1799,(R u123 Z2640 123),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3874,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z962,(R u34 Z1811 34),(R u60 Z2655 60)⟩,⟨⟨Z319,Z3983,Z319,Z319⟩,Z1129,Z2016,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z521,Z4091,Z521,Z521⟩,(R u18 Z1306 18),Z2174,Z3384⟩,⟨Z705,(R u32 Z1504 32),Z2367,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3900,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1009 82),Z1866,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z345,Z4006,Z345,Z345⟩,(R (R Z1181 u95 95) u119 119),Z2042,(R u60 Z2978 60)⟩,⟨⟨(R u79 Z551 79),Z4117,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1355,(R u60 Z2226 60),Z3493⟩,⟨Z788,(R Z1552 u96 96),Z2435,Z3756⟩⟩,⟨⟨⟨Z184,Z3922,Z184,Z184⟩,Z1048,(R u34 Z1918 34),Z2768⟩,⟨⟨(R Z404 u80 80),Z4028,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1214,Z2064,(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨(R Z612 u80 80),Z4137,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u60 Z1403 60),Z2256,Z3561⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),(R u57 Z2499 57),Z3800⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3943,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1087 18),(R Z1983 u55 55),Z2859⟩,⟨⟨Z460,Z4051,Z460,Z460⟩,(R u57 Z1251 57),(R u34 Z2128 34),Z3318⟩,⟨Z650,Z1464,Z2329,Z3614⟩,⟨Z922,Z1770,Z2604,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,Z970,(R u98 Z1826 98),Z2670⟩,⟨⟨Z330,Z3993,Z330,Z330⟩,(R (R Z1151 u31 31) u55 55),Z2020,(R u57 Z2922 57)⟩,⟨⟨(R Z533 u15 15),Z4103,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u82 Z1322 82),(R Z2191 u59 59),Z3399⟩,⟨(R Z719 u80 80),(R u32 Z1514 32),Z2371,Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3906,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,Z1881,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z362,Z4010,Z362,Z362⟩,Z1189,Z2046,(R (R Z3015 u121 121) u124 124)⟩,⟨⟨(R u79 Z557 79),Z4123,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1367 u31 31) u59 59),Z2230,Z3500⟩,⟨Z792,(R u32 Z1623 32),Z2453,Z3762⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3928,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1057,(R u98 Z1937 98),Z2779⟩,⟨⟨(R u1 Z420 1),Z4034,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1227,(R u57 Z2074 57),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z616 u80 80),Z4143,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u32 Z1411 32),(R Z2270 u124 124),Z3574⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),Z2541,Z3806⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3949,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),Z1991,Z2878⟩,⟨⟨Z486,Z4056,Z486,Z486⟩,Z1264,(R u98 Z2148 98),Z3324⟩,⟨(R Z669 u109 109),(R (R Z1473 u31 31) u61 61),Z2333,Z3618⟩,⟨Z935,Z1781,(R (R Z2620 u55 55) u59 59),Z3840⟩⟩⟩,⟨⟨⟨⟨Z88,Z3883,Z88,Z88⟩,(R u18 Z983 18),(R u98 Z1836 98),(R Z2699 u124 124)⟩,⟨⟨(R u79 Z334 79),(R Z3997 u109 109),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1156,Z2027,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z542,Z4107,Z542,Z542⟩,(R u82 Z1329 82),(R Z2196 u59 59),Z3434⟩,⟨(R Z723 u80 80),Z1532,(R Z2377 u109 109),Z3716⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,Z1027,(R (R Z1903 u97 97) u109 109),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z378,Z4018,Z378,Z378⟩,(R u32 Z1196 32),Z2053,(R (R u123 (R Z3068 u121 121) 123) u124 124)⟩,⟨⟨Z584,(R Z4127 u109 109),Z584,Z584⟩,(R u123 Z1383 123),(R u60 Z2235 60),Z3524⟩,⟨(R u32 Z796 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2460 u64 64),Z3773⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3932,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1065,(R u98 Z1944 98),Z2787⟩,⟨⟨(R u65 Z434 65),(R Z4040 u109 109),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,Z2086,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z627,Z4151,Z627,Z627⟩,Z1428,Z2278,Z3579⟩,⟨(R u82 Z906 82),Z1752,(R u34 (R u18 Z2561 18) 34),Z3817⟩⟩,⟨⟨⟨Z282,Z3953,Z282,Z282⟩,(R u82 Z1108 82),(R Z2007 u119 119),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z497,Z4060,Z497,Z497⟩,(R Z1286 u121 121),(R u98 Z2157 98),Z3331⟩,⟨Z675,(R (R Z1495 u95 95) u125 125),Z2338,Z3633⟩,⟨Z940,(R Z1794 u97 97),(R u123 Z2629 123),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3895,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z998 82),(R u98 Z1840 98),Z2710⟩,⟨⟨(R u79 Z341 79),Z4002,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1176 u95 95),Z2031,(R u60 (R u57 Z2968 57) 60)⟩,⟨⟨Z546,Z4113,Z546,Z546⟩,Z1337,(R u123 Z2216 123),Z3456⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1536,(R u63 Z2390 63),Z3724⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3917,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1039,(R u34 Z1911 34),Z2757⟩,⟨⟨(R Z400 u80 80),(R Z4024 u109 109),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u32 Z1202 32),Z2057,(R u60 Z3091 60)⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,(R u32 Z1395 32),(R u60 Z2242 60),Z3540⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3789⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3936,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1074,Z1958,Z2800⟩,⟨⟨(R u65 Z446 65),Z4044,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1242 57),Z2117,(R Z3228 u125 125)⟩,⟨⟨(R Z639 u15 15),Z4157,(R Z639 u15 15),(R Z639 u15 15)⟩,(R (R Z1445 u96 96) u124 124),(R Z2297 u61 61),Z3595⟩,⟨(R u82 Z912 82),Z1765,(R u98 (R u82 Z2587 82) 98),Z3828⟩⟩,⟨⟨⟨Z300,Z3957,Z300,Z300⟩,(R u82 Z1115 82),Z2011,Z2904⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,(R u18 Z1297 18),(R u98 Z2163 98),Z3339⟩,⟨Z694,Z1500,Z2343,Z3641⟩,⟨Z950,(R u34 Z1800 34),(R Z2643 u119 119),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,Z964,(R u34 Z1813 34),(R u60 Z2656 60)⟩,⟨⟨(R Z322 u15 15),Z3984,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1130,Z2017,(R Z2911 u128 128)⟩,⟨⟨Z522,Z4093,Z522,Z522⟩,Z1311,Z2177,Z3388⟩,⟨Z706,Z1510,Z2368,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1010 82),Z1867,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u79 Z346 79),Z4007,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1182,Z2043,(R u60 Z2981 60)⟩,⟨⟨Z554,Z4118,Z554,Z554⟩,(R (R Z1363 u31 31) u59 59),Z2227,Z3495⟩,⟨(R u32 Z789 32),(R u32 Z1617 32),Z2446,Z3758⟩⟩,⟨⟨⟨Z185,Z3923,Z185,Z185⟩,Z1051,(R u34 Z1922 34),Z2769⟩,⟨⟨(R Z405 u80 80),Z4029,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1215,Z2065,Z3177⟩,⟨⟨(R Z613 u80 80),Z4140,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u60 Z1404 60),Z2258,Z3564⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1737 98),Z2511,Z3801⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3944,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1088 18),(R Z1984 u55 55),Z2871⟩,⟨⟨Z469,Z4053,Z469,Z469⟩,(R u57 Z1254 57),(R u34 Z2132 34),Z3319⟩,⟨Z652,(R (R Z1469 u31 31) u61 61),Z2330,Z3615⟩,⟨Z924,Z1777,(R (R Z2615 u55 55) u59 59),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z971 18),(R u98 Z1827 98),Z2679⟩,⟨⟨(R u79 Z331 79),Z3994,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1153 u31 31) u55 55),Z2021,(R u57 Z2932 57)⟩,⟨⟨(R Z534 u15 15),(R Z4104 u109 109),(R Z534 u15 15),(R Z534 u15 15)⟩,(R u82 Z1323 82),(R Z2193 u59 59),Z3422⟩,⟨(R Z720 u80 80),(R u32 Z1515 32),Z2374,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3907,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,Z1882,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z369,Z4015,Z369,Z369⟩,(R u32 Z1190 32),Z2047,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z562,(R Z4124 u109 109),Z562,Z562⟩,(R u123 Z1371 123),(R u60 Z2231 60),Z3505⟩,⟨(R u32 Z793 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2456 u64 64),Z3763⟩⟩,⟨⟨⟨Z194,Z3929,Z194,Z194⟩,Z1058,(R u98 Z1938 98),Z2781⟩,⟨⟨(R u1 Z421 1),Z4036,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1229 u96 96),(R u57 Z2076 57),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z617 u80 80),Z4144,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u60 (R u32 Z1412 32) 60),(R Z2273 u124 124),Z3575⟩,⟨(R u82 Z901 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2551 18) 34),Z3810⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3950,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1095 18),Z1997,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z488,Z4057,Z488,Z488⟩,Z1267,(R u98 Z2151 98),Z3325⟩,⟨Z671,Z1479,Z2335,Z3619⟩,⟨Z936,Z1789,(R u123 Z2622 123),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z984 18),(R u98 Z1837 98),Z2700⟩,⟨⟨(R u79 Z335 79),(R Z3998 u109 109),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1158,Z2028,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨(R u79 Z543 79),Z4108,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u82 Z1331 82),(R u123 Z2204 123),Z3437⟩,⟨(R u79 Z761 79),Z1533,(R Z2380 u109 109),Z3718⟩⟩,⟨⟨⟨Z146,Z3912,Z146,Z146⟩,Z1032,Z1905,Z2753⟩,⟨⟨Z383,Z4020,Z383,Z383⟩,(R u32 Z1197 32),Z2054,(R u60 Z3085 60)⟩,⟨⟨Z588,(R Z4128 u109 109),Z588,Z588⟩,(R u123 Z1387 123),Z2236,Z3536⟩,⟨(R u32 Z797 32),(R (R u32 Z1632 32) u64 64),Z2472,Z3774⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3933,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1069,(R u98 Z1948 98),Z2788⟩,⟨⟨(R u65 Z437 65),Z4041,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1236,Z2094,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z628,Z4152,Z628,Z628⟩,(R (R Z1442 u96 96) u124 124),Z2280,Z3589⟩,⟨(R u82 Z907 82),Z1754,(R u98 (R u82 Z2577 82) 98),Z3823⟩⟩,⟨⟨⟨Z287,Z3954,Z287,Z287⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),Z2897⟩,⟨⟨Z498,Z4061,Z498,Z498⟩,Z1288,(R u98 Z2158 98),Z3333⟩,⟨Z684,(R (R Z1496 u95 95) u125 125),Z2339,Z3635⟩,⟨Z941,(R Z1795 u97 97),(R u123 Z2635 123),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3896,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),Z1852,Z2719⟩,⟨⟨Z342,Z4003,Z342,Z342⟩,(R (R Z1177 u95 95) u119 119),Z2039,(R u60 (R u57 Z2969 57) 60)⟩,⟨⟨Z547,(R Z4114 u109 109),Z547,Z547⟩,Z1341,(R Z2218 u111 111),Z3488⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1545,(R u63 Z2394 63),Z3733⟩⟩,⟨⟨⟨Z172,Z3918,Z172,Z172⟩,Z1043,(R u34 Z1912 34),Z2762⟩,⟨⟨(R Z401 u80 80),Z4025,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1205,Z2059,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨Z601,Z4134,Z601,Z601⟩,(R u32 Z1399 32),Z2250,Z3542⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3793⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3939,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1077 18),Z1959,Z2802⟩,⟨⟨(R u65 Z449 65),Z4045,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1245 57),(R u34 Z2119 34),(R Z3229 u128 128)⟩,⟨⟨(R u79 Z645 79),Z4158,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1447,(R Z2299 u61 61),Z3596⟩,⟨(R u82 Z914 82),Z1766,Z2594,Z3829⟩⟩,⟨⟨⟨Z303,Z3960,Z303,Z303⟩,(R u82 Z1119 82),Z2013,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z515,(R Z4083 u109 109),Z515,Z515⟩,(R u18 Z1299 18),Z2166,Z3341⟩,⟨Z695,(R u32 Z1501 32),Z2344,Z3642⟩,⟨Z951,(R u34 Z1801 34),Z2647,Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
