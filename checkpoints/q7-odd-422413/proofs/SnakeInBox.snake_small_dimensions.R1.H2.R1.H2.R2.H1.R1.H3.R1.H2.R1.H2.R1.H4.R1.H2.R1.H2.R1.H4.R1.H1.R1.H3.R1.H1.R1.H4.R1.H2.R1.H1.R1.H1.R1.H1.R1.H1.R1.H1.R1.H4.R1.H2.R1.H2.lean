import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s1639783 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1135037413930598604) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1368103) (lf 3424567) (lf 1368103) (lf 1368103)) (node (lf 12953493657) (lf 15369355310) (lf 12953493657) (lf 12953493657)) (lf 14832836821)) (node (node (lf 11476787339) (lf 1085497268139327664) (lf 11476787339) (lf 11476787339)) (node (lf 837765199679471754) (lf 3514795) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 139100906021045) (lf 1572965) (lf 139100906021045) (lf 139100906021045)) (lf 14832722075)) (node (node (lf 12013756563) (lf 139104933028053) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 3449251) (lf 132504104607919) (lf 132504104607919)) (node (lf 126458200129735) (lf 16242221170) (lf 126458200129735) (lf 126458200129735)) (lf 860261)) (node (node (lf 1288046537603203086) (lf 3326211) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 16443154611) (lf 15435874334) (lf 16443154611) (lf 16443154611)) (lf 183623811153934) (lf 132506789404841))) (node (node (node (lf 1204363) (lf 16040943847) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 3391803) (lf 7046766631) (lf 7046766631)) (node (lf 16711688345) (lf 15369420854) (lf 16711688345) (lf 16711688345)) (lf 188022327492678)) (node (node (lf 112160656171146) (lf 1666395641519685682) (lf 112160656171146) (lf 112160656171146)) (node (lf 1360113478899417126) (lf 3539303) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 12953559201) (lf 1966272) (lf 12953559201) (lf 12953559201)) (lf 120960373571738)) (node (node (lf 30238650343447) (lf 136905641238745) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030800529) (lf 16644177936) (lf 132503030800529) (lf 132503030800529)) (node (lf 13490512009) (lf 16913317990) (lf 13490512009) (lf 13490512009)) (lf 2007269)) (node (node (lf 1288046537603203086) (lf 3547567) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1499191) (lf 12215148598) (lf 1499191) (lf 1499191)) (lf 132505178579089) (lf 1630362445917274154))) (node (node (node (lf 2617368583) (lf 132507192107185) (lf 2617368583) (lf 2617368583)) (node (lf 1450153) (lf 3293509) (lf 1450153) (lf 1450153)) (node (lf 1414163272303001642) (lf 16912924726) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 999917878962176150)) (node (node (lf 3154239499) (lf 134156727894194) (lf 3154239499) (lf 3154239499)) (node (lf 131403384971407) (lf 3441003) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679561) (lf 1876035) (lf 1679561) (lf 1679561)) (lf 16980353181)) (node (node (lf 819738705199775878) (lf 139104664527069) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 133603213615283) (lf 117657945423896) (lf 133603213615283) (lf 133603213615283)) (node (lf 1663051) (lf 16242311282) (lf 1663051) (lf 1663051)) (lf 1071984270166999238)) (node (node (lf 1368227) (lf 3490079) (lf 1368227) (lf 1368227)) (node (lf 1396146124410372118) (lf 1335397) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 63227757748243) (lf 1071986469458690218))) (node (node (node (lf 13356032135) (lf 1085498367919587536) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 3424599) (lf 1400875) (lf 1400875)) (node (lf 103366643761306) (lf 16644522042) (lf 103366643761306) (lf 103366643761306)) (lf 977398781112287384)) (node (node (lf 114909770817679) (lf 2007157) (lf 114909770817679) (lf 114909770817679)) (node (lf 1071953480082833550) (lf 3482023) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1876181) (lf 16913186902) (lf 1876181) (lf 1876181)) (lf 1053968771944571042)) (node (node (lf 32437673631771) (lf 139104597278908) (lf 32437673631771) (lf 32437673631771)) (node (lf 8929061901273753084066) (lf 12886179868) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14027432139) (lf 16913416306) (lf 14027432139) (lf 14027432139)) (lf 1908841)) (node (node (lf 1384611) (lf 3457327) (lf 1384611) (lf 1384611)) (node (lf 12953510057) (lf 16241680498) (lf 12953510057) (lf 12953510057)) (lf 7852433491) (lf 139104396091627)))) (node (node (node (node (lf 1138823) (lf 16175194347) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 3473719) (lf 56628540203047) (lf 56628540203047)) (node (lf 16711688373) (lf 16644423726) (lf 16711688373) (lf 16711688373)) (lf 16443449557)) (node (node (lf 11476885643) (lf 1990771) (lf 11476885643) (lf 11476885643)) (node (lf 1053937981793255562) (lf 3408231) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 139100906021021) (lf 1876160) (lf 139100906021021) (lf 139100906021021)) (lf 122060556353738)) (node (node (lf 14161240211) (lf 139104933028021) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849681) (lf 3416479) (lf 132503030849681) (lf 132503030849681)) (node (lf 1646665) (lf 2031845) (lf 1646665) (lf 1646665)) (lf 1876195)) (node (node (lf 157232243359766) (lf 3449251) (lf 157232243359766) (lf 157232243359766)) (node (lf 1548469) (lf 2031646) (lf 1548469) (lf 1548469)) (lf 183623811121166) (lf 136905372803273))) (node (node (node (lf 1335435) (lf 16040943791) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 3473723) (lf 7046832169) (lf 7046832169)) (node (lf 16711491737) (lf 126456051843126) (lf 16711491737) (lf 16711491737)) (lf 188022327394326)) (node (node (lf 1171471) (lf 1666395090623021106) (lf 1171471) (lf 1171471)) (node (lf 1360113478899417102) (lf 3309929) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 106115489988768) (lf 16241918066) (lf 106115489988768) (lf 106115489988768)) (lf 122059885199514)) (node (node (lf 47830836387863) (lf 16712114409) (lf 47830836387863) (lf 47830836387863)) (node (lf 864788446912512144) (lf 10200793112) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14564335817) (lf 16108044394) (lf 14564335817) (lf 14564335817)) (lf 1612345848116297798)) (node (node (lf 106113677893777) (lf 3408159) (lf 106113677893777) (lf 106113677893777)) (node (lf 170427993702438) (lf 12483584058) (lf 170427993702438) (lf 170427993702438)) (lf 132505178546321) (lf 1630361895557480490))) (node (node (node (lf 11208351879) (lf 132507191877809) (lf 11208351879) (lf 11208351879)) (node (lf 15637815465) (lf 3457359) (lf 15637815465) (lf 15637815465)) (node (lf 102816351084699) (lf 12886425658) (lf 102816351084699) (lf 102816351084699)) (lf 999917878962077846)) (node (node (lf 3154370575) (lf 134156727763122) (lf 3154370575) (lf 3154370575)) (node (lf 792729753094504590) (lf 3457387) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1745097) (lf 126458199326806) (lf 1745097) (lf 1745097)) (lf 1827031)) (node (node (lf 963870386017198226) (lf 139104127525053) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 133603213631667) (lf 16107372568) (lf 133603213631667) (lf 133603213631667)) (node (lf 15772262603) (lf 2031856) (lf 15772262603) (lf 15772262603)) (lf 1071984270166999206)) (node (node (lf 1400995) (lf 3522847) (lf 1400995) (lf 1400995)) (node (lf 12282388631) (lf 15436374118) (lf 12282388631) (lf 12282388631)) (lf 16309199059) (lf 1071986469458493610))) (node (node (node (lf 7305658333200028598407) (lf 1085498367919587504) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 58827831894059) (lf 3490135) (lf 58827831894059) (lf 58827831894059)) (node (lf 1548349) (lf 16912957498) (lf 1548349) (lf 1548349)) (lf 14967087315)) (node (node (lf 7674638247921714299016) (lf 139104933028083) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1450033) (lf 3391859) (lf 1450033) (lf 1450033)) (node (lf 125358554317000) (lf 15436914790) (lf 125358554317000) (lf 125358554317000)) (lf 1089997568963535010)) (node (node (lf 12550643867) (lf 139104060407996) (lf 12550643867) (lf 12550643867)) (node (lf 8929043885775664726162) (lf 12214255646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832771277) (lf 2064632) (lf 14832771277) (lf 14832771277)) (lf 1621353596925313064)) (node (node (lf 1876137) (lf 3506479) (lf 1876137) (lf 1876137)) (node (lf 16711688375) (lf 2031779) (lf 16711688375) (lf 16711688375)) (lf 14564368595) (lf 132507057873101)))) (node (node (node (node (lf 1204359) (lf 16175194343) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 3506487) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953395353) (lf 12886392886) (lf 12953395353) (lf 12953395353)) (lf 16443482325)) (node (node (lf 13624369291) (lf 1666395641519816786) (lf 13624369291) (lf 13624369291)) (node (lf 1053944578863022218) (lf 3424615) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 139101174472885) (lf 15436611686) (lf 139101174472885) (lf 139101174472885)) (lf 122060556353690)) (node (node (lf 14161436819) (lf 139104664330421) (lf 14161436819) (lf 14161436819)) (node (lf 106114751733905) (lf 100065222246416) (lf 106114751733905) (lf 106114751733905)) (node (lf 7047028807) (lf 2064613) (lf 7047028807) (lf 7047028807)) (lf 1908965)) (node (node (lf 157232243359758) (lf 3482023) (lf 157232243359758) (lf 157232243359758)) (node (lf 2007221) (lf 2064414) (lf 2007221) (lf 2007221)) (lf 183623408467982) (lf 136905372803241))) (node (node (node (lf 1335443) (lf 16040911023) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 3350935) (lf 11879653543) (lf 11879653543)) (node (lf 1116992775226982552) (lf 16107618358) (lf 1116992775226982552) (lf 1116992775226982552)) (lf 1540278906820018198)) (node (node (lf 2080514063) (lf 134706483585203) (lf 2080514063) (lf 2080514063)) (node (lf 1360112928808026126) (lf 3342697) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 680003) (lf 2031808) (lf 680003) (lf 680003)) (lf 16980353237)) (node (node (lf 47832447000599) (lf 16712114393) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 100065759117336) (lf 1466419) (lf 1466419)) (node (lf 15638077641) (lf 16644915306) (lf 15638077641) (lf 15638077641)) (lf 1612345848116297766)) (node (node (lf 88521156264080) (lf 3440927) (lf 88521156264080) (lf 88521156264080)) (node (lf 170427993702422) (lf 1573027) (lf 170427993702422) (lf 170427993702422)) (lf 114912656949392) (lf 130307900137643))) (node (node (node (lf 13355835527) (lf 132507057856721) (lf 13355835527) (lf 13355835527)) (node (lf 1384585) (lf 3490127) (lf 1384585) (lf 1384585)) (node (lf 103366643826858) (lf 15369453626) (lf 103366643826858) (lf 103366643826858)) (lf 136903762043093)) (node (node (lf 96216999387271) (lf 1099011914909499570) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071953480082866342) (lf 3506539) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1876169) (lf 16107880534) (lf 1876169) (lf 1876169)) (lf 1859683)) (node (node (lf 963870386017198214) (lf 139104597410012) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 133603213598867) (lf 16644243480) (lf 133603213598867) (lf 133603213598867)) (node (lf 128656552321162) (lf 2064624) (lf 128656552321162) (lf 128656552321162)) (lf 8781695141208057757862)) (node (node (lf 1466531) (lf 3408175) (lf 1466531) (lf 1466531)) (node (lf 12953510069) (lf 15704809578) (lf 12953510069) (lf 12953510069)) (lf 16309215443) (lf 1062978719843958954))) (node (node (node (lf 11476770955) (lf 1085498367919390896) (lf 11476770955) (lf 11476770955)) (node (lf 102816082649227) (lf 3539287) (lf 102816082649227) (lf 102816082649227)) (node (lf 106115557187765) (lf 1572931) (lf 106115557187765) (lf 106115557187765)) (lf 14967087259)) (node (node (lf 7674638256168252850312) (lf 139104664576213) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 106114751783081) (lf 3473779) (lf 106114751783081) (lf 106114751783081)) (node (lf 1630279) (lf 15705350250) (lf 1630279) (lf 1630279)) (lf 1089999767986790562)) (node (node (lf 12550627475) (lf 1958111) (lf 12550627475) (lf 12550627475)) (node (lf 1482931) (lf 1572894) (lf 1482931) (lf 1482931)) (lf 15906513101) (lf 136905372803303)) (node (node (lf 1876149) (lf 3522863) (lf 1876149) (lf 1876149)) (node (lf 16711606441) (lf 2064547) (lf 16711606441) (lf 16711606441)) (lf 14832804051) (lf 139104396091597)))) (node (node (node (node (lf 1335431) (lf 16175194287) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 3522871) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16711688361) (lf 117659958689846) (lf 16711688361) (lf 16711688361)) (lf 1761367)) (node (node (lf 13624500363) (lf 1666395641519816754) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 3457383) (lf 1433647) (lf 1433647)) (node (lf 12953559217) (lf 15705047146) (lf 12953559217) (lf 12953559217)) (lf 122060556288154)) (node (node (lf 1237015) (lf 9150688575524852891828) (lf 1237015) (lf 1237015)) (node (lf 132504104607913) (lf 12886081552) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027399367) (lf 16644882534) (lf 14027399367) (lf 14027399367)) (lf 1941733)) (node (node (lf 157232243326990) (lf 3514795) (lf 157232243326990) (lf 157232243326990)) (node (lf 16443220149) (lf 11678277678) (lf 16443220149) (lf 16443220149)) (lf 1712209) (lf 1630362445917470762))) (node (node (node (lf 89070240874630) (lf 132507192107241) (lf 89070240874630) (lf 89070240874630)) (node (lf 1384615) (lf 3547567) (lf 1384615) (lf 1384615)) (node (lf 1531963) (lf 16644489270) (lf 1531963) (lf 1531963)) (lf 999917878962176198)) (node (node (lf 3154255887) (lf 134156727894226) (lf 3154255887) (lf 3154255887)) (node (lf 96218744414351) (lf 3391851) (lf 96218744414351) (lf 96218744414351)) (node (lf 11953940565911115726914) (lf 2064576) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 16980353229)) (node (node (lf 47832447049751) (lf 136905574121688) (lf 47832447049751) (lf 47832447049751)) (node (lf 63225878470707) (lf 12886147096) (lf 63225878470707) (lf 63225878470707)) (node (lf 15638143177) (lf 16913350762) (lf 15638143177) (lf 15638143177)) (lf 1612345298024710182)) (node (node (lf 319523) (lf 3473695) (lf 319523) (lf 319523)) (node (lf 170427993604118) (lf 1335363) (lf 170427993604118) (lf 170427993604118)) (lf 1728595) (lf 1071986469458690250))) (node (node (node (lf 13355901063) (lf 132507057856689) (lf 13355901063) (lf 13355901063)) (node (lf 1908905) (lf 3539279) (lf 1908905) (lf 1908905)) (node (lf 103366643826842) (lf 16107651130) (lf 103366643826842) (lf 103366643826842)) (lf 136903762043081)) (node (node (lf 79174434898054) (lf 133605831098546) (lf 79174434898054) (lf 79174434898054)) (node (lf 1071953480082866318) (lf 3539307) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1745101) (lf 16644751446) (lf 1745101) (lf 1745101)) (lf 63229100089443)) (node (node (lf 1269787) (lf 139104597409980) (lf 1269787) (lf 1269787)) (node (lf 6863008549520194945170) (lf 16912678936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7315497035) (lf 16644980850) (lf 7315497035) (lf 7315497035)) (lf 1071984270166769830)) (node (node (lf 1859747) (lf 3440943) (lf 1859747) (lf 1859747)) (node (lf 16711606453) (lf 1966243) (lf 16711606453) (lf 16711606453)) (lf 1089988771796639890) (lf 1941613))) (node (node (node (lf 10403045515) (lf 1085498367650955440) (lf 10403045515) (lf 10403045515)) (node (lf 129205167055019) (lf 3318163) (lf 129205167055019) (lf 129205167055019)) (node (lf 139101174472891) (lf 14362869846) (lf 139101174472891) (lf 139101174472891)) (lf 14832787611)) (node (node (lf 12013723795) (lf 139104664576181) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849705) (lf 3539315) (lf 132503030849705) (lf 132503030849705)) (node (lf 6912925767) (lf 1966309) (lf 6912925767) (lf 6912925767)) (lf 1876069)) (node (node (lf 12550627467) (lf 1949918) (lf 12550627467) (lf 12550627467)) (node (lf 12685058227) (lf 14362001438) (lf 12685058227) (lf 12685058227)) (lf 15906611405) (lf 132506789404873)) (node (node (lf 125356406538402) (lf 3408183) (lf 125356406538402) (lf 125356406538402)) (node (lf 16711606425) (lf 12886327342) (lf 16711606425) (lf 16711606425)) (lf 16443416787) (lf 1080994218402152652)))))
set_option maxRecDepth 65536 in
private def p1639783 : Prog := (q (q (q (q (q (q (q (q (w 0x4ea1aec175031d 0xb0413b435f8296 0xa9e13282a686c3 0x9ba139c26904e5) (w 0x2aa1b1c2790572 0x35400743658136 0x52c0c940d580ea 0x37406b4367828e)) (q (w 0xdae0fc821886d3 0x1fa1b6c1f903dd 0xae4149436f8202 0xa56150829486e3) (w 0x98c140427b84f6 0xbb6176800e84c7 0xdba175c2eb001d 0x99413c436f820a))) (q (q (w 0x3bc133828484f3 0x72412a426784e2 0xb0414c4271838e 0x62c1b9c26d0533) (w 0xdde131826c86eb 0x9f2174c2e9001d 0x6bc09d426984d2 0xd1417e836e84fb)) (q (w 0xdd40304379823e 0x1cc03a811480c3 0x71c0e4825686f7 0xdbe1bd836f06fb) (w 0xbf61a282fd00fd 0xd16080810506de 0x8c21bdc11f022d 0x8ec127437f8476)))) (q (q (q (w 0xa061b082808703 0x58a1b0c37500cd 0x99613782650526 0x1b2149c2e7001d) (w 0x24406542e780b6 0xdd606681148197 0x45a100c1c70401 0x2b21c1c0dd01c6)) (q (w 0xb0c15d42818502 0xe1616182748577 0x26c18142898512 0x70c0dd43878632) (w 0x7e40f841bb80ee 0xe2e0fc82548713 0x6921c6c1ad04f9 0xae4159405d80ba))) (q (q (w 0x96c07382548567 0xae616182ae81cf 0x5fc0bb42c384fe 0xe460ef8218871f) (w 0xaba0eac08103a9 0x20c07542af870a 0xe4e08f8258870b 0x552152c2c10549)) (q (w 0x6dc1934025804a 0x83410581b88583 0x1e603c800e872b 0xe5e09580910219) (w 0x6e20c1c18304a9 0x25c12741b98386 0x5340a381d68733 0x69401281a28737))))) (q (q (q (q (w 0x3b41bb8066804b 0x3841168246834b 0xe76063821a845b 0x3b2069c0d30461) (w 0xa8414d439f86ee 0xa1e14782868537 0x5e0c780170321 0x93a031c04f00c5)) (q (w 0x8ec12a428f83ba 0x4be148812e8543 0x72c0e7808903b5 0x72e02f81aa8113) (w 0x862148c04f01d9 0x1dc0dc43a183ba 0x21603880848373 0x6f2123c1c9048d))) (q (q (w 0x1d406d41bd80ee 0x28603980a081b7 0x28a052c0730149 0x1c404340a380e6) (w 0x36603a80d8810f 0x7fa06bc07501ad 0x1d41b441ff838e 0xe5603b839486d3)) (q (w 0x76a116c1c90459 0xde41a241c18382 0x6130800083b7 0x2097c29f025d) (w 0x1c40074001851a 0x1de03b800e80e3 0x3a039c073001d 0xbbc007407580ea)))) (q (q (q (w 0xa36178800e84c3 0x3a14fc2f3001d 0xbdc00742ef85f2 0xbce17d800e85e3) (w 0x1fa007c2f5001d 0x2c03f4007800e 0x36006807e8017 0xe5203fc1c30379)) (q (w 0x5fc11641bd8386 0xbd608f836e845b 0x1d2079c0f306d1 0x28a17bc00b000e) (w 0x81412f40238046 0x34003829285f3 0x47c12d42938016 0x40c083829285f7))) (q (q (w 0x4c03843458602 0x4be09782aa86df 0x892000c0010559 0xb403042ab8576) (w 0x5440d14061827e 0x5bc0c842ad82de 0xa4e180829286f3 0x86a0c1c1810305)) (q (w 0x8c2180c21d029a 0x54c0f74231847e 0x80c1b5415383f6 0xdae0d9825e83f7) (w 0x4621cac20904bd 0x53c0fd43a3823e 0x8c08b43a58296 0xde60238378874f)))))) (q (q (q (q (q (w 0x240218155034d 0x2120aac02502ee 0x660e981d10032 0x2160cb81950275) (w 0xd7a0cac34505fd 0xe5217fc18102b6 0x10406d435f8366 0x6ea1cac1150232)) (q (w 0x24410d42098412 0xea60fc820303ca 0xa820adc15b0275 0xa4a150c13b03fa) (w 0x13c03343ab824a 0xe940c1813a875b 0x37c06b43a583f2 0xebe0f0839c81af))) (q (q (w 0x6921d8c13703fd 0x8fc12b43b38092 0xa5614a82b4876b 0xeaa077c28701dd) (w 0xc0a15ac259020e 0x5ec0124195832a 0x3400582e88607 0x16c08c42e98612)) (q (w 0xba600382e88757 0xede0d380430345 0x4521b0c04b06c1 0xc2417443b981a2) (w 0x464020811485d3 0x5660ac816c8613 0x6ac0d3817d02b5 0x6ae0ba823682b7)))) (q (q (q (w 0xa8a144c2890221 0xa2405642a38572 0xeee12482548513 0x72c0bb817d034d) (w 0x5f60f1821882ef 0x6520e5c13f02c5 0x13c0d24385870a 0x5d60ba822e877b)) (q (w 0xd04005800705dd 0x2c00382ea877f 0x1c405a42eb862a 0xf06005800700e6) (w 0x2dc05a801f06dd 0xbae00682ea86df 0xf02184c30906dd 0xc2408c436f801a))) (q (q (w 0x95c0c282468613 0x34176418584b6 0xbb619180070016 0x802191c2070169) (w 0x80610d821f02ba 0xf06192813f063d 0x2d21e1c0e30229 0x7fa1e2c091011e)) (q (w 0x95c051815f040e 0x3741e143c784b2 0xf260fc821a8787 0xf2e0818107000d) (w 0x36e1c180db022d 0xf3610182050371 0x7fa1e7c23b04ad 0x95c04f83d182be))))) (q (q (q (q (w 0x3941e183d384b2 0x95c1e8825887ab 0xf521ecc0e507af 0x5c02843d5823a) (w 0xe3412d40178322 0x4cc09b816c80a3 0x2e401080a4826f 0x24404783c50043)) (q (w 0xeae09183aa878b 0x86a1c8c2050721 0x1b21edc1dd040a 0x48412b43dd8362) (w 0x7e412b43df8486 0xf8e121825487c3 0x4ea1f2c0e304b1 0x26c0f343e782d6))) (q (q (w 0x1ac00e802887d3 0x4c40a4803d0076 0xa60f28200803b 0xf2c005800d001d) (w 0xee0838103067a 0x54a01ec1b306b9 0x8141d0406b8406 0x54e10283ae8293)) (q (w 0xf2217bc00d05ed 0x1402a435d8406 0x3041a2405380a6 0xbae18a82ea80ab) (w 0x87c0e2836f0525 0x8601080b4868b 0x2d60e281c70435 0x7c40f780270141)))) (q (q (q (w 0xebe09382568743 0x1c005800d05e5 0x3403b42f38686 0x1de0e180070016) (w 0x82e04f820b0611 0x5440f9820903e9 0x6141d8824683eb 0x40c03b418587ae)) (q (w 0x48408b4209820e 0x2c003800e8243 0x1ca007c33d001a 0xfa2123c00d000e) (w 0xbac04181cd0546 0x4a41b78115056a 0x3ec174807303ee 0x83c125821703b2))) (q (q (w 0xbbc0ee829f036e 0xdfc005800d000e 0x3c03b81c705ee 0x92e083810303f2) (w 0x20c1f482c301d5 0xbac1a280cf0547 0x3ec17481f7023e 0x6dc10a820f042e)) (q (w 0x1c17781dd053e 0xbdc1bf800b001a 0x7e40078077038e 0x4aa107c1070206) (w 0xe3410782170496 0xc8a107c1c703c6 0x1cc038829300aa 0x71c006800b000e))))))) (q (q (q (q (q (q (w 0xa8a02ac1070206 0x62038c0cf036e 0x47c08a4019840a 0xa7c03882eb042b) (w 0x83c02a80a70032 0x3c1bf82ef00e6 0x2c17b800d000e 0x7dc0fc82e900ee)) (q (w 0x41c07d8103038e 0x55c0bc812e80ab 0x89c0a2808b0382 0x7340e781eb0456) (w 0x6dc04d80710152 0xa0c15982a704f2 0x33c075827f0576 0x80c1c440718106))) (q (q (w 0xbac045c0710076 0xa7c1bf83bf042a 0x1d4039828d04c2 0x41c03b80fb05d2) (w 0x22c1df40738206 0x43c1b480a106fe 0x41c03b80fb05d2 0x95a03ac0a70206)) (q (w 0x1d418a808b823e 0x7240df83310676 0x41c0818073000e 0xebc1ae407380aa) (w 0xdfc1df80710076 0xcec04582eb06d2 0x7240df81c50662 0xba402a80730016)))) (q (q (q (w 0x40c083807701f6 0x1c40ba83408077 0xba4093835d001e 0xcc40df807701f6) (w 0x93c09c81990676 0xbac0848135038a 0xec00681c90116 0x95c081810700aa)) (q (w 0x15401d800d0392 0x62007c1070206 0x29c007803b83ba 0x40c083807701f6) (w 0x81c05a836e801f 0x40c00782930182 0x124168400f820e 0x29405b4055809e))) (q (q (w 0xe04380030026 0x154166804b060d 0x2ac13d81608027 0x1ce10281d280ab) (w 0xf60a3814b0079 0xcb203ac0d10461 0x19a043c32f0486 0x81c12f408b8066)) (q (w 0x2960f0835c8143 0x2de12983010719 0x93a093c23b04b1 0xd741e2412f84a2) (w 0xcd209ac097040e 0xc7c19c8337001e 0xf3c1e881268273 0x7e4101821c828b))))) (q (q (q (q (w 0x5d600982de82af 0x95a0bcc16907cd 0x2fc09a419981c6 0x6660728198826b) (w 0x6fe0ef816b043d 0x2b20e0c13d03ad 0x6520e7c06706c6 0xe7c03141d38172)) (q (w 0xcc0d24063809e 0x13416541eb809e 0x91a107c1870026 0xe9c08a42178016) (w 0x9c0f680a2843b 0x45c12d822d0352 0x6c4091805b04b2 0xbc16340a38756))) (q (q (w 0x7b60d9831e8247 0x2b2115c1fd0775 0x85c08a422d8132 0xbda118c37d05ee) (w 0xe1c1a640e181c2 0x3c614080f0848f 0x2c003800d05e1 0x2e08f8230800f)) (q (w 0xd3c1a5800f0699 0x8c60928076801b 0x92e18b809b0695 0x85a130c09b0511) (w 0x47417e427f838e 0xa260db83e88503 0x1a146c1f902a5 0x7e41d04007867e)))) (q (q (q (w 0x26c1a742938406 0x784100429f8636 0x3a41074201818e 0x83e07183d881d3) (w 0x720dfc205037d 0x4fc170401d828e 0xc4c144832a8547 0x8da144c327064a)) (q (w 0x5da020c0410086 0x862021c00900be 0x5d202fc1c5038e 0x23401440e981d2) (w 0xa601d81dd00e6 0x6fa01dc03f01e5 0x80c180403f8186 0x31c179407383f2))) (q (q (w 0x45c06882f6811b 0x346133808a8187 0x7e402840f38092 0xd620bbc37d02eb) (w 0xa820dfc351001e 0xa6c0c541c584e2 0x4c07482da838f 0x3a604180f08027)) (q (w 0x632078c03306c1 0xef4185421986e6 0xb32133c33305c2 0xdba150c2cb077a) (w 0xe52153c1070206 0x85a15ac11f0206 0x41c15a810306fa 0xb403342b5823e)))))) (q (q (q (q (q (w 0x9ae155826a8577 0x21604281b30321 0x1a20c8c241051d 0x6fc1ab406980ae) (w 0xac01981d2837f 0x18a0e9c25d06c2 0xc4c19580cf00b2 0x66c16c81170466)) (q (w 0xcbc12c81b1033a 0x3dc18280dd03da 0xb7404380e3065a 0x4f40eb83c080b3) (w 0xb74048808f03a6 0x16417681e504ba 0x6cc18f832d0652 0x164176810b059e))) (q (q (w 0x99415d4059865a 0x1c41824063805a 0xc7419283270656 0x1ec17640718642) (w 0xf7c176407d80fa 0x6c60f2819b865e 0xb720e9c3c30729 0x3dc17641e580ca)) (q (w 0x1c603880f781fa 0x20f6c05904bd 0x44037812d02e2 0x2a40c480890062) (w 0x9a414c82a506ca 0x26c14482b70562 0xcac0db810f0642 0x6192813f064e)))) (q (q (q (w 0x552008c0270085 0xda2013c23b04a2 0x37402282ed01fa 0xcb4197837f045e) (w 0x10e07e82ec8063 0x814196803100e1 0x81c0ca83cd0406 0xf1a018c3130652)) (q (w 0x10c1ca40118022 0x55412980110786 0xcb41948203004e 0xc12008c059065e) (w 0x62414e8287070a 0x8bc06980cd02de 0x9c018801106fe 0x80c196832f00b2))) (q (q (w 0xc7c09f8207079a 0x461948205064a 0x10e19680910335 0x8ec018406f8022) (w 0x2ec03783130002 0x65c18f80110442 0x4c40998143029e 0x80c102832d065e)) (q (w 0xca40f68207032a 0xcb412680308003 0x844021401183da 0x6c411040438652) (w 0xc0a037c329065a 0x1bc0fe813b0302 0x16400080110086 0x7b4101807d065e))))) (q (q (q (q (w 0x9f412a40018652 0xcb41108249029e 0x7dc0c1832900fa 0xc2000c32f0002) (w 0x7b4000824d0086 0x84c0f64001865a 0x92008c0010652 0x5e40b4817b074a)) (q (w 0xca41978059004b 0xc603e800105fe 0x89415f827303c9 0x5bc02b8239036e) (w 0x68c0ad8255064e 0x56403e805900d6 0x714195816d02ba 0xcb41978329026e))) (q (q (w 0x5741ed83250376 0xc409b816d038a 0xca4196832f0022 0x40a5807d05fe) (w 0x4401281228023 0xbfc194832f00b2 0xbb2008c07d0002 0xcb419780bf07c6)) (q (w 0x8ac10d40258652 0xc40b6815d004a 0x52c0088195040e 0xca403e800105fe) (w 0x2b2000c32f065a 0x12c031401184f6 0xc609e81d4804b 0xb7401980a10329)))) (q (q (q (w 0x882021c32900b2 0x21c127404b825e 0x78c02580c905da 0x1f40d781ad0276) (w 0xcbc0008329065a 0x78c065804a80c7 0x1f40d781ad0276 0xcbc0008329065a)) (q (w 0x4bc0be404b80c6 0x4ec0f1804b040e 0xca403e81af035a 0x12e197832d0002) (w 0x11c0278367063d 0xb7402c808301a2 0x9609f802480c7 0x11c0b7826b0575))) (q (q (w 0x9418f8193031e 0x18c18280ff059e 0x81c1928195036e 0x1cc10d83db064e) (w 0xe0419582dd00b2 0x93c11c8147065e 0x78c0b3816b058e 0x96000832d0652)) (q (w 0x944012821304bd 0x4ec0f1804b049e 0x1640d781ad00fa 0xcbc19683290002) (w 0x12e07b832c804b 0x68c147823b071d 0x72c0a88325076e 0xeb4137837102c2)))))))) (q (q (q (q (q (q (q (w 0x1640b3804b060a 0x10c19683290002 0x61c16e8025065e 0x7ec0fe802680c7) (w 0xa3c0c881dd0292 0x6341568164804f 0x9b4137829906e2 0xc12035c3ad009e)) (q (w 0xc9409f806b0096 0x40c38063004e 0x164021832d0652 0x9e16e832f004a) (w 0x69c09e815102c9 0x19402380570326 0xaf4139837100ce 0xe641764047857e))) (q (q (w 0xcbc12c80e30002 0xc941d482c080c7 0xcbc02c82f905da 0x8a2033c32d0652) (w 0x5a035c1a506f2 0x894085816f00ba 0x33c189806705da 0x11c025830500d6)) (q (w 0x164000804305ba 0x8ec19582430472 0x94013831f00c6 0x87a000c32d065e) (w 0xf5a00bc1e1040a 0x7e401140258486 0x8e0cc83c30706 0x9e1c9819f0465)))) (q (q (q (w 0x8da021c23f0242 0xc42023c117033e 0x83c0c2404b801e 0x55c04981fa80b3) (w 0x15604c805480bb 0x18e02782190759 0x1b2033c13f01e1 0x3d4179406b8146)) (q (w 0x85a037c0fb01f2 0x8ca038c08f0706 0x203ec23d02e6 0x8ec1174087837e) (w 0x24e10282008113 0xa2028c37d00a1 0xb40314029840a 0x9c08b4063827e))) (q (q (w 0x2401b4027823e 0x51c0b64005800a 0x86c10f81fd02f2 0xde14a81608013) (w 0x7d204dc0b10231 0x3941f240a38132 0x1de04980768153 0x205fc11d0771)) (q (w 0x13c0e7400d801a 0x32e03981748193 0xb5c16a800f05a5 0x87c01c82e681a3) (w 0x9c072810d012e 0xdf4153812b00de 0xd4c08f83090226 0x9e08f837d054e))))) (q (q (q (q (w 0xdf415383b3061d 0xdac09c80cd0542 0xa8a069c06f023e 0xa1414d818b03ae) (w 0x5406982db01da 0x30c06680d5012e 0xac057802706f6 0xdf409c8309013a)) (q (w 0xdac0378013023e 0x44c021800a802b 0x47c1be8071011e 0x9c00a80b8804f) (w 0xb1200ac11f0612 0xd417183b300c2 0x35400982a104ce 0x45402b801f019a))) (q (q (w 0x4e401580b10136 0x4c40a0401f841a 0x1e417d801b03fe 0x47c0898041008e) (w 0xa82013c0750016 0xb12015c13906c2 0x71c142402d805a 0x4e4015802d0522)) (q (w 0x74171806f0026 0x35400d813d0282 0x14c013837b019a 0xf5c11d81db00de) (w 0x1d40058095011e 0x7c059809d023e 0xf5c005823b011e 0x81c08f820b03b6)))) (q (q (q (w 0x1bc10681bd00ea 0x6c0ed80148037 0x2fc11f83d2802b 0x5406080bd0016) (w 0x3041ea4015823e 0x2a200dc0bd0016 0x36a00ec383033a 0xe4036800500b6)) (q (w 0x25c047821f0172 0x81c050801d06de 0x74c0ed809f00b2 0x1bc00d812b056a) (w 0x1600a811f06fa 0x5608181070015 0xa7200dc06f0025 0x20c09f818b01de))) (q (q (w 0x4e400a8195068e 0xb6a00dc01b000a 0x1409c819500ce 0x1bc00d830b059a) (w 0x54037830e8037 0xa6c0e0818a803b 0x87406680ed050a 0x25c1a98205014a)) (q (w 0x7e08f80c5011e 0x2c011801506a5 0x1409c8013003e 0x7400d806f002a) (w 0x4e00a800500d6 0x1bc1cb802306a5 0x1408f8013002a 0x3c125400585ea)))))) (q (q (q (q (q (w 0x414f8195048e 0x40c17e4013814e 0x56000800f020e 0x4ac1e180910015) (w 0x400a835b023e 0x940a283948037 0x761aa8353023e 0x403780130036)) (q (w 0x1bc00e401b8132 0x4c04c801d8002 0x4a41ba80ec803f 0x264009800104c6) (w 0x9b4045401b8036 0x12c187401b8036 0xb5a011c00100de 0x9e1ad80010212))) (q (q (w 0xcc075837700c9 0x6cc17c83470106 0xe8c00780cd00ae 0x4e40248027042a) (w 0x7c011801b009e 0x4e00980010132 0x4c172401b85c6 0x400f801b001e)) (q (w 0x6e14080008027 0xc4200fc0d10001 0xb8a011c00100de 0x4037830f009e) (w 0xb60e480e08057 0x2b401ac03305c5 0x20c075828304f2 0x1bc1878205068e)))) (q (q (q (w 0x7ac17140398002 0xc3c01c836b0272 0x334009806f001e 0x21409c40398002) (w 0xadc14380ed009a 0x11404481b503ce 0x9fc00e803b06d2 0xf3c1be815f03ee)) (q (w 0x3406e80cd024e 0x7c083806f061a 0x7600083530212 0x41c00e800b01b1) (w 0x4c037803906a6 0xeca005c00101ba 0x7c17280230066 0x334000835b0212))) (q (q (w 0x3c01a400b8016 0xcc172401d8002 0x124013401d803a 0x6c049834901d2) (w 0x2c06680130002 0x24c17e401b8046 0xc6c13080830692 0xe401182e50036)) (q (w 0x46c0668001003a 0x6e006800b01be 0x36402282090111 0xd4c1aa811f01ae) (w 0x6c06f800100de 0x3cc00f400b8016 0x8c04182e50212 0x1da00dc00106b6))))) (q (q (q (q (w 0x403780290206 0x7400d8348803b 0x96200dc0a706b6 0xbcc09d8125048a) (w 0x9c4000800f03fa 0x54c07382f2803b 0x8e00e8001001e 0x9e000812505e5)) (q (w 0xa6000836b0009 0x41400f80f305c5 0x54c1a380338106 0x4037800f061e) (w 0xcc18740398036 0x4037801b001e 0xde01b81e88067 0x20409c802b039d))) (q (q (w 0xb8c09d839b007a 0x2c009803500fa 0x81401c81fd00f6 0x3c0198347002e) (w 0xce00080c70036 0xd4130803102c5 0x8140f0801702ce 0xacc0f381b7068e)) (q (w 0x33c088828b06e2 0xc3c08d811f0632 0x4063806f001e 0x12403481a88063) (w 0x9cc00f82e302fe 0x6b414b810504b2 0xc3c09e800902c6 0x31c03d806f001e)))) (q (q (q (w 0xabc0f340098002 0x7e04181b7015a 0x59c01b81510011 0x8140f0801703a2) (w 0xc401a801f068e 0x7dc019808700fe 0x3400980c70072 0x1bc00d800f061e)) (q (w 0xe3400e40098002 0x3c013837d00a2 0x641a340178002 0x29c111801f00fe) (w 0x34009806f061e 0x6c0048001001e 0x20406482e2803b 0xf409c830f0736))) (q (q (w 0x72a018c00100de 0xc41a380830022 0x74043803d0272 0x59c00b806f061e) (w 0x24000800f0026 0x5bc03140118036 0xf411b82e30272 0xf341a3801d010e)) (q (w 0xb240a68011040a 0xc3c005801702d6 0x4007800900de 0xac0c640118036) (w 0xbcc11f823502de 0xa640d58139027e 0x7c056808704ee 0x4c0dc83470106))))))) (q (q (q (q (q (w 0x1bc187800d0016 0x6c000800f0012 0x79c0da80188017 0x2ec05582750572) (w 0x4c05381df043e 0x4004806f001a 0x3600582050022 0x2400d838d0045)) (q (w 0x2c102805f001a 0x394179400b8022 0x4007802704ae 0x2401a800b03ee) (w 0x26000801b001e 0x4004810706a5 0x2c00480068017 0xd540048353004a))) (q (q (w 0x241aa400b8012 0x240838006801b 0x4005800d024a 0x1a004c00906a6) (w 0x1e00081070206 0x7bc0f8815100a9 0x3600a80068017 0xd4c146802702ed)) (q (w 0x341ad80010012 0x2ac05181608023 0xafc15e826906e2 0xd41c881670176) (w 0x32c17983b50022 0xa3401381f906fa 0xd4c1ad80010012 0xd7c0024013801a)))) (q (q (q (w 0xc3c11380cf0632 0x21c1f0823900de 0xa3401382f3076a 0x241ad81f90002) (w 0x16009800d06a6 0xd400281b50015 0x2ec008839102ce 0xa34013837d0196)) (q (w 0xd6c0fc82030002 0x1600683530012 0xb41d081a106f5 0x96c06583e1018e) (w 0x7e400080a706fa 0xd6c1a9820306da 0xa4a005c009001a 0x29c000800b023e))) (q (q (w 0x341ad83530012 0x31c0e180b68017 0xd4c00482030462 0x4006835b0016) (w 0xbc11681f28023 0x8f40bc82c902b2 0xaa413480110716 0xe7403981d9039a)) (q (w 0x80c11880c700ba 0xd4c004835b03f2 0x3418783470106 0x70c0da800100de) (w 0x46002800b0376 0x4406583b50119 0x1400581c30376 0x341a9835b03f2))))) (q (q (q (w 0xe32002c0010012 0x40608207016a 0x261a98005032a 0x4ac004803f07b9) (w 0x417981010182 0x9641a98005032a 0x82004c2f301ca 0x140ca806f0006)) (q (w 0x32c00480290002 0x81c00080c1016a 0xe1a98005032a 0x140ca82070051) (w 0x6541a98003026a 0x3c0034003800a 0xe0008003000f 0xd4a003c0070001))) (w 0x65400382f3026a 0xc08f8125000a 0x6835b0002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1639783 : (runProg 5 (evenMask 217) (s1639783,get4 s1639783 0) p1639783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h44 h48 h55 h59 h61 h64 h79 h86 h92 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u62 := (R u64 (R u63 (R u48 Z3267 48) 63) 64)
  have u60 := (R u64 (R u63 (R u48 Z3270 48) 63) 64)
  have u56 := (R u64 (R u63 (R u48 Z3272 48) 63) 64)
  have u32 := (R u64 (R u63 (R u48 Z3274 48) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1639783 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z2804 u86 86),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z917,Z3575,Z917,Z917⟩,⟨(R u92 Z1432 92),Z4027,(R u92 Z1432 92),(R u92 Z1432 92)⟩,(R u98 Z2154 98)⟩,⟨⟨(R u65 Z232 65),(R Z2911 u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1070 u86 86),Z3763,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1533,(R Z4071 u32 32),Z1533,Z1533⟩,(R u109 Z2311 109)⟩,⟨⟨(R u65 Z449 65),Z3003,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1217,Z3861,Z1217,Z1217⟩,⟨(R (R Z1793 u97 97) u103 103),Z4148,(R (R Z1793 u97 97) u103 103),(R (R Z1793 u97 97) u103 103)⟩,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z3327,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u82 Z1323 82),(R Z3975 u79 79),(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2680⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z2843 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z974 18),Z3591,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u92 Z1439 92),Z4043,(R u92 Z1439 92),(R u92 Z1439 92)⟩,(R (R (R Z2191 u44 44) u47 47) u59 59)⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z2935 u59 59) u61 61),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3792,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u92 Z1644 92),(R (R Z4075 u32 32) u56 56),(R u92 Z1644 92),(R u92 Z1644 92)⟩,(R (R u109 Z2327 109) u125 125)⟩,⟨⟨Z518,Z3111,Z518,Z518⟩,⟨Z1227,(R Z3916 u60 60),Z1227,Z1227⟩,⟨(R u98 Z1829 98),(R Z4157 u62 62),(R u98 Z1829 98),(R u98 Z1829 98)⟩,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z3339,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨Z1341,Z3984,Z1341,Z1341⟩,Z2053,(R (R Z2724 u55 55) u61 61)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2889,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z3639,(R u92 (R u82 Z1007 82) 92),(R u92 (R u82 Z1007 82) 92)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z4049 u62 62),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R Z2219 u123 123)⟩,⟨⟨(R u39 Z316 39),(R (R Z2960 u123 123) u125 125),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1171,Z3805,Z1171,Z1171⟩,⟨(R u98 Z1735 98),Z4088,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R u109 Z2365 109)⟩,⟨⟨(R Z559 u79 79),Z3220,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1268,Z3929,Z1268,Z1268⟩,⟨Z1852,(R Z4162 u56 56),Z1852,Z1852⟩,(R Z2641 u123 123)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z3465,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z4003,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,Z2080,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2906 u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,Z3719,Z1023,Z1023⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4063 u60 60),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R Z2271 u112 112)⟩,⟨⟨Z388,Z2965,Z388,Z388⟩,⟨(R Z1180 u95 95),Z3830,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u98 Z1742 98),(R Z4123 u62 62),(R u98 Z1742 98),(R u98 Z1742 98)⟩,(R Z2537 u97 97)⟩,⟨⟨Z621,(R (R Z3226 u125 125) u128 128),Z621,Z621⟩,⟨Z1283,(R Z3946 u32 32),Z1283,Z1283⟩,⟨(R u98 Z1932 98),(R Z4166 u62 62),(R u98 Z1932 98),(R u98 Z1932 98)⟩,Z2647⟩,⟨⟨(R u82 Z901 82),Z3540,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u92 Z1425 92),Z4012,(R u92 Z1425 92),(R u92 Z1425 92)⟩,(R u34 Z2125 34),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z2834 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,Z3577,Z935,Z935⟩,⟨(R u92 Z1433 92),(R Z4032 u60 60),(R u92 Z1433 92),(R u92 Z1433 92)⟩,(R u98 Z2157 98)⟩,⟨⟨(R u65 Z237 65),Z2912,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1072 u86 86),Z3786,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1536,(R Z4072 u32 32),Z1536,Z1536⟩,(R (R u109 Z2323 109) u125 125)⟩,⟨⟨(R u65 Z450 65),Z3004,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1218,Z3875,Z1218,Z1218⟩,⟨Z1799,(R Z4150 u60 60),Z1799,Z1799⟩,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z3333,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u92 (R u82 Z1325 82) 92),(R (R Z3979 u60 60) u79 79),(R u92 (R u82 Z1325 82) 92),(R u92 (R u82 Z1325 82) 92)⟩,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2690⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z2847 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z983 18),Z3594,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u92 Z1440 92),Z4044,(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R (R (R Z2195 u44 44) u47 47) u59 59)⟩,⟨⟨Z300,(R (R Z2938 u59 59) u61 61),Z300,Z300⟩,⟨(R (R Z1153 u31 31) u55 55),Z3799,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z4076 u32 32),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,(R (R u109 Z2328 109) u125 125)⟩,⟨⟨Z519,(R u92 Z3112 92),Z519,Z519⟩,⟨(R Z1229 u86 86),(R Z3919 u79 79),(R Z1229 u86 86),(R Z1229 u86 86)⟩,⟨(R u98 Z1836 98),(R Z4158 u56 56),(R u98 Z1836 98),(R u98 Z1836 98)⟩,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z817,Z3462,Z817,Z817⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z3986,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩,Z2056,(R (R Z2726 u55 55) u61 61)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2895,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1009 82),Z3684,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1490,(R Z4050 u32 32),Z1490,Z1490⟩,(R Z2221 u123 123)⟩,⟨⟨(R u39 Z320 39),(R (R Z2961 u123 123) u125 125),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1176 u95 95),Z3806,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u98 Z1736 98),Z4118,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R u127 (R u109 Z2420 109) 127)⟩,⟨⟨(R Z561 u79 79),Z3223,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1274,(R Z3936 u56 56),Z1274,Z1274⟩,⟨(R u109 Z1886 109),(R (R Z4163 u56 56) u60 60),(R u109 Z1886 109),(R u109 Z1886 109)⟩,(R Z2642 u123 123)⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z3467,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u92 Z1370 92),Z4006,(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R u109 Z2096 109),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z139,(R Z2907 u128 128),Z139,Z139⟩,⟨Z1038,Z3722,Z1038,Z1038⟩,⟨Z1500,(R Z4064 u62 62),Z1500,Z1500⟩,(R u109 Z2303 109)⟩,⟨⟨Z402,Z2992,Z402,Z402⟩,⟨Z1182,Z3835,Z1182,Z1182⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z4142,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,(R Z2538 u97 97)⟩,⟨⟨(R u109 Z654 109),(R (R Z3227 u125 125) u128 128),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1285,(R Z3964 u79 79),Z1285,Z1285⟩,⟨(R u98 Z1942 98),(R (R Z4167 u60 60) u62 62),(R u98 Z1942 98),(R u98 Z1942 98)⟩,(R (R Z2673 u56 56) u60 60)⟩,⟨⟨(R u82 Z909 82),Z3542,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u92 Z1427 92),(R Z4014 u60 60),(R u92 Z1427 92),(R u92 Z1427 92)⟩,(R u98 Z2145 98),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z2837 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,Z3578,Z964,Z964⟩,⟨(R u92 Z1437 92),(R Z4035 u32 32),(R u92 Z1437 92),(R u92 Z1437 92)⟩,(R u98 Z2160 98)⟩,⟨⟨(R u65 Z238 65),(R (R Z2933 u59 59) u61 61),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1074 u86 86),Z3787,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1539,(R Z4073 u32 32),Z1539,Z1539⟩,(R (R u109 Z2325 109) u125 125)⟩,⟨⟨(R u65 Z452 65),Z3010,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1225,Z3901,Z1225,Z1225⟩,⟨(R u34 Z1802 34),(R Z4152 u62 62),(R u34 Z1802 34),(R u34 Z1802 34)⟩,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z3335,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u92 (R u82 Z1329 82) 92),(R (R Z3980 u62 62) u79 79),(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z2850 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z997 82),Z3613,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u92 Z1444 92),(R Z4046 u56 56),(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R (R Z2196 u47 47) u59 59)⟩,⟨⟨(R u39 Z309 39),Z2948,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R Z1155 u31 31) u55 55),Z3800,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z4077 u32 32) u60 60),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,(R u109 Z2361 109)⟩,⟨⟨Z522,(R u92 Z3113 92),Z522,Z522⟩,⟨Z1235,Z3923,Z1235,Z1235⟩,⟨(R u98 Z1837 98),(R Z4160 u60 60),(R u98 Z1837 98),(R u98 Z1837 98)⟩,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R (R Z825 u79 79) u112 112),Z3463,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z3988 u32 32),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩,(R (R Z2059 u103 103) u112 112),Z2736⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2897,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z3686,(R u92 (R u82 Z1010 82) 92),(R u92 (R u82 Z1010 82) 92)⟩,⟨(R (R Z1495 u95 95) u125 125),Z4058,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2252⟩,⟨⟨Z332,(R Z2963 u125 125),Z332,Z332⟩,⟨(R Z1177 u95 95),Z3808,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u98 Z1737 98),(R Z4120 u56 56),(R u98 Z1737 98),(R u98 Z1737 98)⟩,Z2488⟩,⟨⟨(R Z563 u79 79),(R (R Z3224 u125 125) u128 128),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1280,(R Z3938 u60 60),Z1280,Z1280⟩,⟨(R (R Z1901 u97 97) u103 103),(R (R Z4164 u56 56) u62 62),(R (R Z1901 u97 97) u103 103),(R (R Z1901 u97 97) u103 103)⟩,Z2643⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z3538,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u92 Z1421 92),Z4008,(R u92 Z1421 92),(R u92 Z1421 92)⟩,(R u109 Z2102 109),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z2909 u128 128),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1063,Z3724,Z1063,Z1063⟩,⟨Z1527,(R Z4065 u32 32),Z1527,Z1527⟩,(R u109 Z2306 109)⟩,⟨⟨Z404,Z2997,Z404,Z404⟩,⟨Z1213,Z3839,Z1213,Z1213⟩,⟨Z1746,Z4144,Z1746,Z1746⟩,(R Z2539 u97 97)⟩,⟨⟨(R u109 Z663 109),(R u127 Z3260 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R Z3966 u32 32) u79 79),(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩,(R u98 Z1943 98),Z2678⟩,⟨⟨(R u82 Z914 82),Z3543,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u92 Z1429 92),(R Z4016 u62 62),(R u92 Z1429 92),(R u92 Z1429 92)⟩,(R u98 Z2148 98),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z2841 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,Z3579,Z967,Z967⟩,⟨(R u92 Z1438 92),Z4039,(R u92 Z1438 92),(R u92 Z1438 92)⟩,Z2170⟩,⟨⟨(R u65 Z239 65),(R (R Z2934 u59 59) u61 61),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,Z3789,Z1129,Z1129⟩,⟨(R u92 Z1643 92),(R Z4074 u32 32),(R u92 Z1643 92),(R u92 Z1643 92)⟩,(R (R u109 Z2326 109) u125 125)⟩,⟨⟨Z512,Z3015,Z512,Z512⟩,⟨Z1226,(R Z3903 u32 32),Z1226,Z1226⟩,⟨(R u98 Z1826 98),(R Z4156 u60 60),(R u98 Z1826 98),(R u98 Z1826 98)⟩,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z3337,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1332 82),Z3982,(R u82 Z1332 82),(R u82 Z1332 82)⟩,Z2011,(R (R Z2722 u55 55) u61 61)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2886,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u92 (R u82 Z998 82) 92),Z3620,(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,⟨Z1447,(R Z4048 u60 60),Z1447,Z1447⟩,(R Z2217 u123 123)⟩,⟨⟨(R u39 Z310 39),(R (R Z2959 u123 123) u125 125),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1167,Z3803,Z1167,Z1167⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z4078 u32 32) u62 62),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,(R u109 Z2363 109)⟩,⟨⟨Z531,(R (R Z3118 u123 123) u128 128),Z531,Z531⟩,⟨Z1248,(R Z3925 u32 32),Z1248,Z1248⟩,⟨(R u98 Z1839 98),(R Z4161 u62 62),(R u98 Z1839 98),(R u98 Z1839 98)⟩,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z3464,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z3991,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩,Z2064,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2898,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z3688,(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4061 u56 56),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2257⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z2964 u123 123) u125 125),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R Z1179 u95 95),Z3809,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u98 Z1739 98),(R Z4122 u60 60),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2499⟩,⟨⟨Z618,(R (R Z3225 u125 125) u128 128),Z618,Z618⟩,⟨Z1282,(R Z3939 u62 62),Z1282,Z1282⟩,⟨(R u34 Z1911 34),(R Z4165 u60 60),(R u34 Z1911 34),(R u34 Z1911 34)⟩,(R Z2645 u123 123)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z3539,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u92 Z1424 92),(R Z4010 u56 56),(R u92 Z1424 92),(R u92 Z1424 92)⟩,(R Z2114 u97 97),Z2753⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z2910 u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1064,Z3756,Z1064,Z1064⟩,⟨Z1530,(R Z4068 u32 32),Z1530,Z1530⟩,(R u109 Z2309 109)⟩,⟨⟨(R u65 Z446 65),Z2998,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1215,Z3841,Z1215,Z1215⟩,⟨(R u39 Z1763 39),(R Z4146 u56 56),(R u39 Z1763 39),(R u39 Z1763 39)⟩,Z2541⟩,⟨⟨(R u109 Z664 109),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u82 Z1319 82),(R Z3970 u79 79),(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u98 Z1948 98),Z2679⟩,⟨⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z3574,(R (R u82 (R Z916 u66 66) 82) u86 86),(R (R u82 (R Z916 u66 66) 82) u86 86)⟩,⟨(R u92 Z1430 92),(R Z4019 u32 32),(R u92 Z1430 92),(R u92 Z1430 92)⟩,(R u98 Z2151 98),(R Z2802 u86 86)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1639783 ok1639783)
